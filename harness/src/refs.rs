//! The reference implementations of FIPS 205 the verifier is checked against,
//! none of them sharing code with it or with each other:
//!
//! - RustCrypto's `slh-dsa`, in process;
//! - OpenSSL's libcrypto, built from source (build.rs), through its C API;
//! - Cloudflare's circl, through `pqsign serve` (tools/pqsign).
//!
//! Each signs (with a given randomizer, so the three must give the same
//! bytes) and verifies pure SLH-DSA (Algorithm 22 and 24) with a context.
//! Everleaf's Solidity library, a fourth, runs in the EVM (evm.rs).

use std::ffi::{c_char, c_int, c_uint, c_void};
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};
use std::ptr;

use slh_dsa::{Sha2_128s, Signature, SigningKey, VerifyingKey};

pub const N: usize = 16;
pub const SIG_LEN: usize = 7856;

/// A key from a 48-byte seed: SK.seed || SK.prf || PK.seed, as FIPS 205's
/// slh_keygen_internal takes them (and circl reads them).
pub struct Key {
    pub seed: [u8; 48],
    pub pk: [u8; 32],
    sk: SigningKey<Sha2_128s>,
}

impl Key {
    pub fn new(seed: [u8; 48]) -> Self {
        let sk =
            SigningKey::<Sha2_128s>::slh_keygen_internal(&seed[..16], &seed[16..32], &seed[32..]);
        let vk: &VerifyingKey<Sha2_128s> = sk.as_ref();
        let pk: [u8; 32] = vk.to_vec().try_into().expect("32-byte public key");
        Key { seed, pk, sk }
    }

    /// SK.seed || SK.prf || PK.seed || PK.root, OpenSSL's "priv".
    fn full_sk(&self) -> [u8; 64] {
        let mut b = [0u8; 64];
        b[..48].copy_from_slice(&self.seed);
        b[48..].copy_from_slice(&self.pk[16..]);
        b
    }
}

// ---- RustCrypto ----

pub fn rc_sign(key: &Key, msg: &[u8], ctx: &[u8], rand: &[u8; N]) -> Vec<u8> {
    key.sk
        .try_sign_with_context(msg, ctx, Some(rand))
        .expect("context of 255 bytes or less")
        .to_vec()
}

pub fn rc_verify(pk: &[u8], msg: &[u8], ctx: &[u8], sig: &[u8]) -> bool {
    let Ok(vk) = VerifyingKey::<Sha2_128s>::try_from(pk) else {
        return false;
    };
    let Ok(sig) = Signature::<Sha2_128s>::try_from(sig) else {
        return false;
    };
    vk.try_verify_with_context(msg, ctx, &sig).is_ok()
}

/// slh_verify_internal over M' itself, for verifyInternal.
pub fn rc_verify_internal(pk: &[u8], m_prime: &[u8], sig: &[u8]) -> bool {
    let Ok(vk) = VerifyingKey::<Sha2_128s>::try_from(pk) else {
        return false;
    };
    let Ok(sig) = Signature::<Sha2_128s>::try_from(sig) else {
        return false;
    };
    vk.slh_verify_internal(&[m_prime], &sig).is_ok()
}

// ---- OpenSSL ----

#[repr(C)]
struct OsslParam {
    key: *const c_char,
    data_type: c_uint,
    data: *mut c_void,
    data_size: usize,
    return_size: usize,
}

const OSSL_PARAM_OCTET_STRING: c_uint = 5;
const OSSL_PARAM_UNMODIFIED: usize = usize::MAX;
// OSSL_KEYMGMT_SELECT_ALL_PARAMETERS (0x84) | PUBLIC_KEY (0x02) [| PRIVATE_KEY (0x01)]
const EVP_PKEY_PUBLIC_KEY: c_int = 0x86;
const EVP_PKEY_KEYPAIR: c_int = 0x87;

// libcrypto, built and linked by build.rs
unsafe extern "C" {
    fn OpenSSL_version(t: c_int) -> *const c_char;
    fn EVP_PKEY_CTX_new_from_name(
        libctx: *mut c_void,
        name: *const c_char,
        propq: *const c_char,
    ) -> *mut c_void;
    fn EVP_PKEY_CTX_new_from_pkey(
        libctx: *mut c_void,
        pkey: *mut c_void,
        propq: *const c_char,
    ) -> *mut c_void;
    fn EVP_PKEY_CTX_free(ctx: *mut c_void);
    fn EVP_PKEY_fromdata_init(ctx: *mut c_void) -> c_int;
    fn EVP_PKEY_fromdata(
        ctx: *mut c_void,
        pkey: *mut *mut c_void,
        selection: c_int,
        params: *mut OsslParam,
    ) -> c_int;
    fn EVP_PKEY_free(pkey: *mut c_void);
    fn EVP_SIGNATURE_fetch(
        libctx: *mut c_void,
        alg: *const c_char,
        props: *const c_char,
    ) -> *mut c_void;
    fn EVP_SIGNATURE_free(sig: *mut c_void);
    fn EVP_PKEY_verify_message_init(
        ctx: *mut c_void,
        alg: *mut c_void,
        params: *const OsslParam,
    ) -> c_int;
    fn EVP_PKEY_verify(
        ctx: *mut c_void,
        sig: *const u8,
        siglen: usize,
        tbs: *const u8,
        tbslen: usize,
    ) -> c_int;
    fn EVP_PKEY_sign_message_init(
        ctx: *mut c_void,
        alg: *mut c_void,
        params: *const OsslParam,
    ) -> c_int;
    fn EVP_PKEY_sign(
        ctx: *mut c_void,
        sig: *mut u8,
        siglen: *mut usize,
        tbs: *const u8,
        tbslen: usize,
    ) -> c_int;
    fn ERR_clear_error();
}

const ALG: &std::ffi::CStr = c"SLH-DSA-SHA2-128s";

fn octets(key: &'static std::ffi::CStr, data: &[u8]) -> OsslParam {
    OsslParam {
        key: key.as_ptr(),
        data_type: OSSL_PARAM_OCTET_STRING,
        // OpenSSL only reads it
        data: if data.is_empty() {
            c"".as_ptr() as *mut c_void
        } else {
            data.as_ptr() as *mut c_void
        },
        data_size: data.len(),
        return_size: OSSL_PARAM_UNMODIFIED,
    }
}

fn end() -> OsslParam {
    OsslParam {
        key: ptr::null(),
        data_type: 0,
        data: ptr::null_mut(),
        data_size: 0,
        return_size: 0,
    }
}

/// An OpenSSL key, freed on drop.
struct Pkey(*mut c_void);

impl Pkey {
    fn from(field: &'static std::ffi::CStr, bytes: &[u8], selection: c_int) -> Option<Pkey> {
        unsafe {
            let ctx = EVP_PKEY_CTX_new_from_name(ptr::null_mut(), ALG.as_ptr(), ptr::null());
            assert!(
                !ctx.is_null(),
                "OpenSSL has no {ALG:?} (needs 3.5 or later)"
            );
            let mut params = [octets(field, bytes), end()];
            let mut pkey = ptr::null_mut();
            let ok = EVP_PKEY_fromdata_init(ctx) == 1
                && EVP_PKEY_fromdata(ctx, &mut pkey, selection, params.as_mut_ptr()) == 1;
            EVP_PKEY_CTX_free(ctx);
            if ok {
                Some(Pkey(pkey))
            } else {
                ERR_clear_error();
                None
            }
        }
    }
}

impl Drop for Pkey {
    fn drop(&mut self) {
        unsafe { EVP_PKEY_free(self.0) }
    }
}

pub fn ossl_sign(key: &Key, msg: &[u8], ctx: &[u8], rand: &[u8; N]) -> Vec<u8> {
    let pkey = Pkey::from(c"priv", &key.full_sk(), EVP_PKEY_KEYPAIR)
        .expect("OpenSSL refused the private key");
    unsafe {
        let pctx = EVP_PKEY_CTX_new_from_pkey(ptr::null_mut(), pkey.0, ptr::null());
        let alg = EVP_SIGNATURE_fetch(ptr::null_mut(), ALG.as_ptr(), ptr::null());
        assert!(!pctx.is_null() && !alg.is_null());
        let params = [
            octets(c"context-string", ctx),
            octets(c"test-entropy", rand),
            end(),
        ];
        assert_eq!(
            EVP_PKEY_sign_message_init(pctx, alg, params.as_ptr()),
            1,
            "OpenSSL sign init"
        );
        let mut sig = vec![0u8; SIG_LEN];
        let mut len = sig.len();
        assert_eq!(
            EVP_PKEY_sign(pctx, sig.as_mut_ptr(), &mut len, msg.as_ptr(), msg.len()),
            1,
            "OpenSSL sign"
        );
        assert_eq!(len, SIG_LEN);
        EVP_SIGNATURE_free(alg);
        EVP_PKEY_CTX_free(pctx);
        sig
    }
}

pub fn ossl_verify(pk: &[u8], msg: &[u8], ctx: &[u8], sig: &[u8]) -> bool {
    if pk.len() != 32 || ctx.len() > 255 {
        return false;
    }
    let Some(pkey) = Pkey::from(c"pub", pk, EVP_PKEY_PUBLIC_KEY) else {
        return false;
    };
    unsafe {
        let pctx = EVP_PKEY_CTX_new_from_pkey(ptr::null_mut(), pkey.0, ptr::null());
        let alg = EVP_SIGNATURE_fetch(ptr::null_mut(), ALG.as_ptr(), ptr::null());
        assert!(!pctx.is_null() && !alg.is_null());
        let params = [octets(c"context-string", ctx), end()];
        let ok = EVP_PKEY_verify_message_init(pctx, alg, params.as_ptr()) == 1
            && EVP_PKEY_verify(pctx, sig.as_ptr(), sig.len(), msg.as_ptr(), msg.len()) == 1;
        ERR_clear_error();
        EVP_SIGNATURE_free(alg);
        EVP_PKEY_CTX_free(pctx);
        ok
    }
}

/// The OpenSSL linked in, for the report.
pub fn ossl_version() -> String {
    unsafe { std::ffi::CStr::from_ptr(OpenSSL_version(0)) }
        .to_string_lossy()
        .into_owned()
}

// ---- circl ----

/// One `pqsign serve` process (circl), for one thread.
pub struct Circl {
    child: Child,
    to: ChildStdin,
    from: BufReader<ChildStdout>,
    line: String,
}

impl Circl {
    pub fn spawn(bin: &str) -> Circl {
        let mut child = Command::new(bin)
            .arg("serve")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap_or_else(|e| panic!("can't start {bin} (make tools): {e}"));
        let to = child.stdin.take().unwrap();
        let from = BufReader::new(child.stdout.take().unwrap());
        Circl {
            child,
            to,
            from,
            line: String::new(),
        }
    }

    fn ask(&mut self, req: &str) -> &str {
        self.to
            .write_all(req.as_bytes())
            .and_then(|_| self.to.write_all(b"\n"))
            .expect("pqsign serve");
        self.line.clear();
        self.from.read_line(&mut self.line).expect("pqsign serve");
        assert!(!self.line.is_empty(), "pqsign serve exited");
        self.line.trim_end()
    }

    pub fn pk(&mut self, seed: &[u8; 48]) -> Vec<u8> {
        let r = self.ask(&format!("pk 0x{}", hex::encode(seed))).to_owned();
        hex::decode(r.trim_start_matches("0x")).unwrap()
    }

    pub fn sign(&mut self, seed: &[u8; 48], msg: &[u8], ctx: &[u8], rand: &[u8; N]) -> Vec<u8> {
        let req = format!(
            "sign 0x{} 0x{} 0x{} 0x{}",
            hex::encode(seed),
            hex::encode(msg),
            hex::encode(ctx),
            hex::encode(rand)
        );
        let r = self.ask(&req).to_owned();
        hex::decode(r.trim_start_matches("0x")).unwrap()
    }

    pub fn verify(&mut self, pk: &[u8], msg: &[u8], ctx: &[u8], sig: &[u8]) -> bool {
        if pk.len() != 32 {
            return false;
        }
        let req = format!(
            "verify 0x{} 0x{} 0x{} 0x{}",
            hex::encode(pk),
            hex::encode(msg),
            hex::encode(ctx),
            hex::encode(sig)
        );
        match self.ask(&req) {
            "1" => true,
            "0" => false,
            r => panic!("pqsign serve: {r}"),
        }
    }
}

impl Drop for Circl {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
