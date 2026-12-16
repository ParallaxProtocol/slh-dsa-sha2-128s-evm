// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

import {Base} from "./utils/Base.sol";
import {VmSafe} from "forge-std/Vm.sol";
import {SlhDsaSha2} from "./vendor/everleaf/SlhDsaSha2.sol";
import {VerifierCode} from "../script/VerifierCode.sol";

/// slh_verify_internal (FIPS 205 Algorithm 20) over any M', SLH-DSA-SHA2-128s.
/// verify fixes M' to the key's context and a 32-byte digest, so NIST's
/// vectors reach the verification only through this, which the verifier
/// exposes (ISlhDsaSha2_128sVerifier) and the reference below does too.
interface ISlhDsaInternal {
    function verifyInternal(bytes32 pk, bytes calldata mPrime, bytes calldata sig) external view returns (bool);
}

/// The reference: Everleaf's pq-verifiers library (test/vendor/everleaf,
/// MIT, ACVP-tested by its authors), behind the verifier's interface as the
/// first verifier built on it had it. The Yul verifier must answer as it
/// does.
contract EverleafVerifier is ISlhDsaInternal {
    function verify(bytes calldata key, bytes32 hash, bytes calldata signature) external view returns (bytes4) {
        if (key.length < 32 || key.length > 287 || signature.length != 7856) return 0xffffffff;
        bytes calldata ctx = key[32:];
        bytes memory mPrime = abi.encodePacked(uint8(0), uint8(ctx.length), ctx, hash);
        return SlhDsaSha2.verifyInternal(SlhDsaSha2.sha2_128s(), bytes32(key), mPrime, signature)
            ? bytes4(0x024ad318)
            : bytes4(0xffffffff);
    }

    function verifyInternal(bytes32 pk, bytes calldata mPrime, bytes calldata sig) external view returns (bool) {
        return SlhDsaSha2.verifyInternal(SlhDsaSha2.sha2_128s(), pk, mPrime, sig);
    }
}

/// The SLH-DSA-SHA2-128s verifier. Keys carry CONTEXT unless a test says
/// otherwise (test/Contexts.t.sol tries others).
contract VerifierTest is Base {
    bytes4 constant MAGIC = 0x024ad318;
    bytes4 constant INVALID = 0xffffffff;

    bytes seed = hex"070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707070707";

    /// validKey takes exactly the lengths verify does, 32 to 287 bytes.
    function test_ValidKey() public view {
        uint256[7] memory len = [uint256(0), 31, 32, 51, 287, 288, 1000];
        for (uint256 i; i < len.length; ++i) {
            assertEq(slh.validKey(new bytes(len[i])), len[i] >= 32 && len[i] <= 287, vm.toString(len[i]));
        }
    }

    /// The verifier's build is pinned: its gas bound was measured on this
    /// exact code, and projects pin it by this hash. A change must come with
    /// a new worst case (make test-copies) and this hash, together.
    function test_BuildPinned() public view {
        assertEq(
            keccak256(address(slh).code),
            0xdd5833af7ae42b0a91c722d7f566c84f48cf295d68c70a3ee440567e72f59b15,
            "the verifier's bytecode changed"
        );
    }

    string constant ACVP = "testdata/acvp-sha2-128s.json.gz";
    string constant SPHINCS = "testdata/sphincs-sha2-128s.json.gz";

    /// A case of script/vectors.py: slh_verify_internal over mPrime, which
    /// the extractor computed for the case's kind (0 internal: the message;
    /// 1 pure: 0x00 || |ctx| || ctx || M; 2 preHash: 0x01 || |ctx| || ctx ||
    /// OID || PH(M)).
    struct Vector {
        string id;
        uint8 kind;
        bytes32 pk;
        bytes mPrime;
        bytes signature;
        bool valid;
    }

    /// Every SLH-DSA-SHA2-128s verification case of NIST's ACVP sample
    /// vectors (ACVP-Server v1.1.0.37, .38, .40, .44 and .44's -tr1 sets,
    /// testdata/extract_acvp.py): sigVer's valid and invalid cases (R, FORS
    /// or hypertree changed, message changed, signature a byte short or
    /// long) and sigGen's signatures, for the internal interface, pure
    /// SLH-DSA with a context, and HashSLH-DSA over each of the 12 pre-hash
    /// functions, all through Algorithm 20.
    function test_ACVP() public {
        _runVectors(ISlhDsaInternal(address(slh)), ACVP, [uint256(135), 112, 152], [uint256(81), 64, 104]);
    }

    function test_ACVP_Reference() public {
        _runVectors(new EverleafVerifier(), ACVP, [uint256(135), 112, 152], [uint256(81), 64, 104]);
    }

    /// The SPHINCS+ team's KATs (testdata/extract_sphincs.py): 100 by their
    /// reference's FIPS 205 branch, which must verify, and 25 each by
    /// SPHINCS+ 3.1 and round 3, which must not: valid SPHINCS+, but FIPS 205
    /// reads the FORS indices' bits in the other order.
    function test_SphincsKATs() public {
        _runVectors(ISlhDsaInternal(address(slh)), SPHINCS, [uint256(50), 100, 0], [uint256(0), 100, 0]);
    }

    function test_SphincsKATs_Reference() public {
        _runVectors(new EverleafVerifier(), SPHINCS, [uint256(50), 100, 0], [uint256(0), 100, 0]);
    }

    /// Runs every case of `file` through `impl`, which must answer each as
    /// the case says. `kinds` and `valids` are how many cases of each kind
    /// there are, and how many of them valid: any other count means the
    /// file or the script lost or gained some.
    function _runVectors(ISlhDsaInternal impl, string memory file, uint256[3] memory kinds, uint256[3] memory valids)
        internal
    {
        uint256 n = abi.decode(_vectors(file, "count", ""), (uint256));
        assertEq(n, kinds[0] + kinds[1] + kinds[2], "vector count");
        uint256[3] memory seenKinds;
        uint256[3] memory seenValid;
        for (uint256 from; from < n; from += 20) {
            uint256 to = from + 20 < n ? from + 20 : n;
            Vector[] memory vs = abi.decode(_vectors(file, vm.toString(from), vm.toString(to)), (Vector[]));
            assertEq(vs.length, to - from);
            for (uint256 i; i < vs.length; ++i) {
                Vector memory v = vs[i];
                assertEq(impl.verifyInternal(v.pk, v.mPrime, v.signature), v.valid, v.id);
                seenKinds[v.kind]++;
                if (v.valid) seenValid[v.kind]++;
            }
        }
        for (uint256 k; k < 3; ++k) {
            assertEq(seenKinds[k], kinds[k], "cases of a kind");
            assertEq(seenValid[k], valids[k], "valid cases of a kind");
        }
    }

    /// One answer of script/vectors.py: the count, or cases from to to - 1.
    function _vectors(string memory file, string memory from, string memory to) internal returns (bytes memory) {
        string[] memory cmd = new string[](bytes(to).length == 0 ? 5 : 6);
        cmd[0] = "python3";
        cmd[1] = "-I";
        cmd[2] = "script/vectors.py";
        cmd[3] = file;
        cmd[4] = from;
        if (bytes(to).length != 0) cmd[5] = to;
        return vm.ffi(cmd);
    }

    /// circl's signatures with the build's context verify; anything else
    /// returns INVALID without reverting.
    function test_CirclSignatures() public {
        bytes memory pk = slhKey(seed);
        for (uint256 i; i < 3; ++i) {
            bytes32 d = keccak256(abi.encode(i));
            bytes memory sig = slhSign(seed, d);
            assertEq(sig.length, 7856);
            assertEq(slh.verify(pk, d, sig), MAGIC);
            assertEq(slh.verify(pk, keccak256(abi.encode(i + 100)), sig), INVALID, "other digest");
        }
    }

    function test_Malformed() public {
        bytes memory pk = slhKey(seed);
        bytes32 d = keccak256("m");
        bytes memory sig = slhSign(seed, d);
        assertEq(slh.verify(pk, d, sig), MAGIC);
        assertEq(slh.verify(pk, d, ""), INVALID, "empty");
        assertEq(slh.verify(pk, d, _trunc(sig, 7855)), INVALID, "7855 bytes");
        assertEq(slh.verify(pk, d, bytes.concat(sig, hex"00")), INVALID, "7857 bytes");
        assertEq(slh.verify(_trunc(pk, 31), d, sig), INVALID, "31-byte key");
        assertEq(slh.verify(_trunc(pk, 32), d, sig), INVALID, "no context");
        assertEq(slh.verify(_trunc(pk, 50), d, sig), INVALID, "context cut short");
        assertEq(slh.verify(bytes.concat(pk, hex"00"), d, sig), INVALID, "context a byte longer");
        assertEq(slh.verify(bytes.concat(pk, new bytes(237)), d, sig), INVALID, "288-byte key");
        assertEq(slh.verify(bytes.concat(new bytes(32), CONTEXT), d, sig), INVALID, "zero key");
        // A bit flipped in R, in FORS, at each hypertree layer, at the end.
        uint256[9] memory offs = [uint256(0), 16, 2927, 2928, 2928 + 704, 2928 + 704 * 3, 2928 + 704 * 6, 7000, 7855];
        for (uint256 i; i < offs.length; ++i) {
            bytes memory bad = bytes.concat(sig);
            bad[offs[i]] = bad[offs[i]] ^ 0x01;
            assertEq(slh.verify(pk, d, bad), INVALID, string.concat("flip at ", vm.toString(offs[i])));
        }
    }

    /// verify decodes strictly: an argument not wholly inside the calldata is
    /// refused, never read past the calldata's end (where the EVM reads
    /// zeros), and never reverts. The key (seed 0x07..07 00000054) was chosen
    /// so the signature's last byte is 0: cut that byte off and a lax decoder
    /// would read it back as 0 and accept.
    function test_MalformedEncoding() public {
        bytes memory s =
            hex"070707070707070707070707070707070707070707070707070707070707070707070707070707070707070700000054";
        bytes memory pk = slhKey(s);
        bytes32 d = 0x5b4fa3a2fd2ca866c950066dae81154ab850feb39808b722e91caea3d425ac3f;
        bytes memory sig = slhSign(s, d);
        assertEq(uint8(sig[7855]), 0, "the signature's last byte");
        bytes memory data = abi.encodeCall(slh.verify, (pk, d, sig));
        // selector, key offset, hash, signature offset, key length and its
        // 51 bytes padded to 64, signature length, 7,856 bytes and 16 of
        // padding.
        assertEq(data.length, 4 + 32 * 3 + 32 + 64 + 32 + 7856 + 16);
        assertEq(_answer(address(slh), data), MAGIC, "well formed");
        assertEq(_answer(address(slh), _cut(data, 16)), MAGIC, "without the padding");
        assertEq(_answer(address(slh), _cut(data, 17)), INVALID, "signature cut short by its zero byte");
        assertEq(_answer(address(slh), _cut(data, 7856 + 16)), INVALID, "no signature data");
        bytes memory bad = bytes.concat(data);
        _word(bad, 4 + 64, data.length); // signature offset past the end
        assertEq(_answer(address(slh), bad), INVALID, "signature offset past the end");
        bad = bytes.concat(data);
        _word(bad, 4 + 64, type(uint256).max - 31); // offset that wraps around
        assertEq(_answer(address(slh), bad), INVALID, "signature offset wrapping");
        bad = bytes.concat(data);
        _word(bad, 4, type(uint256).max); // key offset
        assertEq(_answer(address(slh), bad), INVALID, "key offset 2^256 - 1");
        bad = bytes.concat(data);
        _word(bad, 4 + 32 * 3, type(uint256).max); // key length
        assertEq(_answer(address(slh), bad), INVALID, "key length 2^256 - 1");
        bad = bytes.concat(data);
        _word(bad, 4 + 32 * 3, 288); // a context of 256 bytes
        assertEq(_answer(address(slh), bad), INVALID, "key length 288");
        bad = bytes.concat(data);
        _word(bad, 4 + 32 * 3, 31);
        assertEq(_answer(address(slh), bad), INVALID, "key length 31");
        bad = bytes.concat(data);
        _word(bad, 4 + 32 * 3 + 32 + 64, type(uint256).max); // signature length
        assertEq(_answer(address(slh), bad), INVALID, "signature length 2^256 - 1");
        assertEq(_answer(address(slh), abi.encodePacked(slh.verify.selector)), INVALID, "selector alone");
        // verifyInternal decodes the same way.
        bytes memory mPrime = _mPrime(d);
        bytes memory idata = abi.encodeCall(slh.verifyInternal, (bytes32(pk), mPrime, sig));
        (bool ok, bytes memory ret) = address(slh).staticcall(idata);
        assertTrue(ok && abi.decode(ret, (bool)), "verifyInternal, well formed");
        (ok, ret) = address(slh).staticcall(_cut(idata, 17));
        assertTrue(ok && !abi.decode(ret, (bool)), "verifyInternal, signature cut short");
        // Anything else reverts: an unknown selector, or value sent.
        (ok,) = address(slh).staticcall(abi.encodeWithSignature("verify(bytes32,bytes)", d, sig));
        assertFalse(ok, "unknown selector");
        vm.deal(address(this), 1);
        (ok,) = address(slh).call{value: 1}(data);
        assertFalse(ok, "value sent");
    }

    function _cut(bytes memory b, uint256 n) internal pure returns (bytes memory) {
        return _trunc(b, b.length - n);
    }

    function _word(bytes memory b, uint256 at, uint256 v) internal pure {
        assembly ("memory-safe") {
            mstore(add(add(b, 0x20), at), v)
        }
    }

    /// A signature under another context is refused under a key carrying
    /// CONTEXT, and accepted under one carrying its own.
    function test_OtherContextRefused() public {
        bytes memory pk = slhPk(seed);
        bytes memory key = slhKey(seed);
        bytes32 d = keccak256("ctx");
        bytes memory v2 = slhSignCtx(seed, abi.encodePacked(d), "parallax/account/v2", bytes16(0));
        assertEq(slh.verify(key, d, v2), INVALID, "v2 context");
        assertEq(slh.verify(bytes.concat(pk, "parallax/account/v2"), d, v2), MAGIC, "v2 context, v2 key");
        bytes memory none = slhSignCtx(seed, abi.encodePacked(d), "", bytes16(0));
        assertEq(slh.verify(key, d, none), INVALID, "empty context");
        assertEq(slh.verify(pk, d, none), MAGIC, "empty context, bare key");
    }

    /// forge-config: default.fuzz.runs = 32
    /// forge-config: ci.fuzz.runs = 256
    function testFuzz_Mutations(uint16 at, uint8 bit) public {
        // One signature, many single-bit mutations: none verifies.
        bytes memory pk = slhKey(seed);
        bytes32 d = keccak256("fuzz");
        bytes memory sig = slhSign(seed, d);
        uint256 i = bound(at, 0, 7855);
        sig[i] = sig[i] ^ bytes1(uint8(1) << (bit % 8));
        assertEq(slh.verify(pk, d, sig), INVALID);
    }

    /// OpenSSL's signatures with the build's context, a third signer beside
    /// circl and the Everleaf reference (testdata/openssl-sha2-128s.json,
    /// made by testdata/gen_openssl.py): the valid
    /// ones accepted, the others (another context, no context, another
    /// digest) refused.
    function test_OpenSSLVectors() public {
        string memory json = vm.readFile("testdata/openssl-sha2-128s.json");
        uint256 n = vm.parseJsonUint(json, ".count");
        assertGt(n, 0);
        uint256 valid;
        for (uint256 i; i < n; ++i) {
            string memory p = string.concat(".vectors[", vm.toString(i), "]");
            bytes memory pk = bytes.concat(vm.parseJsonBytes(json, string.concat(p, ".pk")), CONTEXT);
            bytes32 d = vm.parseJsonBytes32(json, string.concat(p, ".digest"));
            bytes memory sig = vm.parseJsonBytes(json, string.concat(p, ".signature"));
            bool want = vm.parseJsonBool(json, string.concat(p, ".valid"));
            string memory note = vm.parseJsonString(json, string.concat(p, ".note"));
            assertEq(slh.verify(pk, d, sig), want ? MAGIC : INVALID, note);
            if (want) valid++;
        }
        assertGt(valid, 0);
        assertLt(valid, n);
    }

    // ---- Every byte of the signature, every bit of the key and digest ----
    //
    // A verifier that never reads some signature bytes, or compares only part
    // of the root, would still accept these, and a sample of mutations would
    // likely miss it. SLH-DSA-SHA2-128s lays the 7,856 bytes out as R (16),
    // FORS (14 trees of 13 nodes of 16 bytes: 2,912), then 7 hypertree
    // layers of a WOTS+ signature (35 x 16) and an authentication path
    // (9 x 16): 704 bytes each. Split by section so the runs go in parallel.

    uint256 constant FORS_END = 16 + 2912;
    uint256 constant LAYER = 704;

    function test_EveryByte_R_ForsFirstHalf() public {
        _flipEveryByte(0, 1472);
    }

    function test_EveryByte_ForsSecondHalf() public {
        _flipEveryByte(1472, FORS_END);
    }

    function test_EveryByte_Layer0() public {
        _flipEveryByte(FORS_END, FORS_END + LAYER);
    }

    function test_EveryByte_Layer1() public {
        _flipEveryByte(FORS_END + LAYER, FORS_END + 2 * LAYER);
    }

    function test_EveryByte_Layer2() public {
        _flipEveryByte(FORS_END + 2 * LAYER, FORS_END + 3 * LAYER);
    }

    function test_EveryByte_Layer3() public {
        _flipEveryByte(FORS_END + 3 * LAYER, FORS_END + 4 * LAYER);
    }

    function test_EveryByte_Layer4() public {
        _flipEveryByte(FORS_END + 4 * LAYER, FORS_END + 5 * LAYER);
    }

    function test_EveryByte_Layer5() public {
        _flipEveryByte(FORS_END + 5 * LAYER, FORS_END + 6 * LAYER);
    }

    function test_EveryByte_Layer6() public {
        _flipEveryByte(FORS_END + 6 * LAYER, 7856);
        assertEq(FORS_END + 7 * LAYER, 7856, "layout");
    }

    /// Flips one bit of each byte in [from, to), a different bit from one
    /// byte to the next, and checks each signature is refused.
    function _flipEveryByte(uint256 from, uint256 to) internal {
        bytes memory pk = slhKey(seed);
        bytes32 d = keccak256("every byte");
        bytes memory sig = slhSign(seed, d);
        assertEq(slh.verify(pk, d, sig), MAGIC);
        // About a million gas a verify: past the per-test limit unmetered.
        vm.pauseGasMetering();
        for (uint256 i = from; i < to; ++i) {
            bytes1 bit = bytes1(uint8(1) << (i % 8));
            sig[i] ^= bit;
            if (slh.verify(pk, d, sig) != INVALID) {
                fail(string.concat("accepted with byte ", vm.toString(i), " changed"));
            }
            sig[i] ^= bit;
        }
        vm.resumeGasMetering();
        assertEq(slh.verify(pk, d, sig), MAGIC, "signature restored");
    }

    /// Each of the key's 408 bits: PK.seed, PK.root and the context. PK.root
    /// is hashed into H_msg as well as compared with the computed root, so a
    /// flip changes the whole computation: this can't show the comparison
    /// covers every bit, which test_RootComparedInFull does.
    function test_EveryKeyBit() public {
        bytes memory pk = slhKey(seed);
        bytes32 d = keccak256("every key bit");
        bytes memory sig = slhSign(seed, d);
        assertEq(slh.verify(pk, d, sig), MAGIC);
        vm.pauseGasMetering();
        assertEq(pk.length, 51);
        for (uint256 i; i < 51 * 8; ++i) {
            bytes1 bit = bytes1(uint8(1) << (i % 8));
            pk[i / 8] ^= bit;
            if (slh.verify(pk, d, sig) != INVALID) {
                fail(string.concat("accepted with key bit ", vm.toString(i), " flipped"));
            }
            pk[i / 8] ^= bit;
        }
        vm.resumeGasMetering();
    }

    /// Each of the digest's 256 bits.
    function test_EveryDigestBit() public {
        bytes memory pk = slhKey(seed);
        bytes32 d = keccak256("every digest bit");
        bytes memory sig = slhSign(seed, d);
        assertEq(slh.verify(pk, d, sig), MAGIC);
        vm.pauseGasMetering();
        for (uint256 i; i < 256; ++i) {
            if (slh.verify(pk, d ^ bytes32(uint256(1) << i), sig) != INVALID) {
                fail(string.concat("accepted with digest bit ", vm.toString(i), " flipped"));
            }
        }
        vm.resumeGasMetering();
    }

    // ---- The digest's bits ----
    //
    // Of the usual pitfalls of SLH-DSA-SHA2, the compressed address ADRSc,
    // the padded PK.seed block and SHA-256 (not SHA-512) for H_msg and
    // PRF_msg at category 1 are in every hash: mishandled, no signature
    // verifies, and every valid vector here fails. Pulling md, idx_tree and idx_leaf out of H_msg's output depends
    // on its bits, so a wrong mask or bit offset can pass most signatures.
    // These vectors are signed with randomizers chosen so the digest lands on
    // the cases such a mistake gets wrong. The extraction below is written
    // from FIPS 205 (Algorithms 4, 11 and 20), not from the verifier's code,
    // and checks that each vector really is the case it claims to be.

    /// M' for a digest under CONTEXT.
    function _mPrime(bytes32 d) internal pure returns (bytes memory) {
        return abi.encodePacked(uint8(0), uint8(CONTEXT.length), CONTEXT, d);
    }

    /// R = PRF_msg(SK.prf, opt_rand, M') = HMAC-SHA-256 truncated to 16
    /// bytes (FIPS 205 §11.2.1). circl's 48-byte seed is SK.seed || SK.prf || PK.seed.
    function _prfMsg(bytes memory s, bytes16 optRand, bytes32 d) internal pure returns (bytes16) {
        bytes memory k = new bytes(64);
        for (uint256 i; i < 16; ++i) {
            k[i] = s[16 + i];
        }
        bytes memory ki = new bytes(64);
        bytes memory ko = new bytes(64);
        for (uint256 i; i < 64; ++i) {
            ki[i] = k[i] ^ 0x36;
            ko[i] = k[i] ^ 0x5c;
        }
        return bytes16(sha256(abi.encodePacked(ko, sha256(abi.encodePacked(ki, optRand, _mPrime(d))))));
    }

    struct Digest {
        uint256[14] fors; // md as 14 indices of a = 12 bits
        uint256 idxTree; // 54 bits
        uint256 idxLeaf; // 9 bits
        uint256 treeDropped; // the 2 bits of the 7-byte field idx_tree drops
        uint256 leafDropped; // the 7 bits of the 2-byte field idx_leaf drops
    }

    /// H_msg(R, PK.seed, PK.root, M') = MGF1-SHA-256(R || PK.seed ||
    /// SHA-256(R || PK.seed || PK.root || M'), 30), split as Algorithm 20:
    /// md (21 bytes), then 7 bytes for idx_tree, 2 for idx_leaf.
    function _digest(bytes16 r, bytes memory pk, bytes32 d) internal pure returns (Digest memory g) {
        bytes16 pkSeed = bytes16(bytes32(pk));
        bytes32 inner = sha256(abi.encodePacked(r, pk, _mPrime(d)));
        uint256 x = uint256(sha256(abi.encodePacked(r, pkSeed, inner, uint32(0))));
        // The first 30 of the block's 32 bytes, as one big-endian number.
        x >>= 16;
        uint256 tree7 = (x >> 16) & ((1 << 56) - 1);
        uint256 leaf2 = x & 0xffff;
        uint256 md = x >> 72; // 168 bits
        for (uint256 i; i < 14; ++i) {
            g.fors[i] = (md >> (168 - 12 * (i + 1))) & 0xfff;
        }
        g.idxTree = tree7 & ((1 << 54) - 1);
        g.treeDropped = tree7 >> 54;
        g.idxLeaf = leaf2 & 0x1ff;
        g.leafDropped = leaf2 >> 9;
    }

    /// The leaf index the signature uses at hypertree layer `layer`.
    function _leafAt(Digest memory g, uint256 layer) internal pure returns (uint256) {
        return layer == 0 ? g.idxLeaf : (g.idxTree >> (9 * (layer - 1))) & 0x1ff;
    }

    /// Each vector: its randomizer (found by search; fixed here so the
    /// vectors don't change) and the case it lands on, checked before it is
    /// verified. All are with the test key and the digest keccak256("pitfall").
    function test_DigestEdgeVectors() public {
        bytes memory pk = slhPk(seed);
        bytes32 d = keccak256("pitfall");
        uint128[12] memory optRand = [uint128(2), 7, 17147, 10680, 321, 125, 7038, 4732, 3308, 521, 4541, 6827];
        string[12] memory name = [
            "idx_tree: both dropped bits set, top bit set",
            "idx_tree: no dropped bit set, top bit set",
            "idx_leaf 0, every dropped bit set",
            "idx_leaf 511, no dropped bit set",
            "top layer's leaf 0",
            "top layer's leaf 511",
            "FORS tree 0, index 0",
            "FORS tree 0, index 4095",
            "FORS tree 1 (across a byte boundary), index 0",
            "FORS tree 1 (across a byte boundary), index 4095",
            "FORS tree 13, index 0",
            "FORS tree 13, index 4095"
        ];
        for (uint256 i; i < 12; ++i) {
            bytes16 o = bytes16(optRand[i]);
            Digest memory g = _digest(_prfMsg(seed, o, d), pk, d);
            bool hit;
            if (i == 0) hit = g.treeDropped == 3 && g.idxTree >> 53 == 1;
            else if (i == 1) hit = g.treeDropped == 0 && g.idxTree >> 53 == 1;
            else if (i == 2) hit = g.idxLeaf == 0 && g.leafDropped == 0x7f;
            else if (i == 3) hit = g.idxLeaf == 511 && g.leafDropped == 0;
            else if (i == 4) hit = _leafAt(g, 6) == 0;
            else if (i == 5) hit = _leafAt(g, 6) == 511;
            else hit = g.fors[i < 8 ? 0 : i < 10 ? 1 : 13] == (i % 2 == 0 ? 0 : 4095);
            assertTrue(hit, string.concat("not the case: ", name[i]));
            assertEq(slh.verify(bytes.concat(pk, CONTEXT), d, _signWith(d, o)), MAGIC, name[i]);
        }
    }

    function _signWith(bytes32 d, bytes16 optRand) internal returns (bytes memory sig) {
        string[] memory cmd = new string[](5);
        cmd[0] = PQSIGN;
        cmd[1] = "sign";
        cmd[2] = vm.toString(seed);
        cmd[3] = vm.toString(abi.encodePacked(d));
        cmd[4] = vm.toString(abi.encodePacked(optRand));
        sig = vm.ffi(cmd);
        assertEq(sig.length, 7856);
        assertEq(bytes16(bytes32(sig)), _prfMsg(seed, optRand, d), "R isn't PRF_msg(SK.prf, opt_rand, M')");
    }

    /// The computed root is compared with all 128 bits of PK.root: on the
    /// verifier's copy that XORs the last calldata word into the computed
    /// root before comparing (script/gen-test-copies.sh), a valid signature
    /// passes with nothing XORed and fails with any one bit.
    function test_RootComparedInFull() public {
        address copy =
            VerifierCode.deployCreation(vm.parseJsonBytes(vm.readFile("test/utils/VerifierCopies.json"), ".rootDelta"));
        bytes memory pk = slhKey(seed);
        bytes32 d = keccak256("root");
        bytes memory data = abi.encodeCall(slh.verify, (pk, d, slhSign(seed, d)));
        assertEq(_answer(copy, bytes.concat(data, bytes32(0))), MAGIC, "valid signature refused");
        vm.pauseGasMetering();
        for (uint256 i; i < 128; ++i) {
            if (_answer(copy, bytes.concat(data, bytes32(uint256(1) << i))) != INVALID) {
                fail(string.concat("root accepted with bit ", vm.toString(i), " different"));
            }
        }
        vm.resumeGasMetering();
    }

    function _answer(address v, bytes memory data) internal view returns (bytes4) {
        (bool ok, bytes memory ret) = v.staticcall(data);
        assertTrue(ok, "reverted");
        assertEq(ret.length, 32);
        return bytes4(ret);
    }

    // ---- Against circl, over random keys ----

    /// A random key, digest and randomizer: circl's signature is accepted,
    /// and refused under another key and for another digest. The other tests
    /// sign with one key; this one varies PK.seed and PK.root, the tree and
    /// leaf indices and every chain length.
    /// forge-config: default.fuzz.runs = 16
    /// forge-config: ci.fuzz.runs = 256
    function testFuzz_RandomKeysAgreeWithCircl(bytes32 s0, bytes16 s1, bytes32 d, bytes16 r) public {
        bytes memory s = abi.encodePacked(s0, s1);
        bytes memory pk = slhKey(s);
        string[] memory cmd = new string[](5);
        cmd[0] = PQSIGN;
        cmd[1] = "sign";
        cmd[2] = vm.toString(s);
        cmd[3] = vm.toString(abi.encodePacked(d));
        cmd[4] = vm.toString(abi.encodePacked(r));
        bytes memory sig = vm.ffi(cmd);
        assertEq(sig.length, 7856);
        assertEq(slh.verify(pk, d, sig), MAGIC, "circl's signature refused");
        assertEq(slh.verify(slhKey(abi.encodePacked(~s0, s1)), d, sig), INVALID, "another key");
        assertEq(slh.verify(pk, ~d, sig), INVALID, "another digest");
    }

    /// The verifier answers as the reference (Everleaf's library) does, for
    /// circl's signature under a random key, digest and randomizer, changed
    /// or not: one bit of the signature, the key (its context too) or the
    /// digest flipped at `at` (unchanged when `at` is past all three).
    /// forge-config: default.fuzz.runs = 16
    /// forge-config: ci.fuzz.runs = 256
    function testFuzz_MatchesReference(bytes32 s0, bytes16 s1, bytes32 d, bytes16 r, uint16 at, uint8 bit) public {
        EverleafVerifier ref = new EverleafVerifier();
        bytes memory s = abi.encodePacked(s0, s1);
        bytes memory pk = slhKey(s);
        string[] memory cmd = new string[](5);
        cmd[0] = PQSIGN;
        cmd[1] = "sign";
        cmd[2] = vm.toString(s);
        cmd[3] = vm.toString(abi.encodePacked(d));
        cmd[4] = vm.toString(abi.encodePacked(r));
        bytes memory sig = vm.ffi(cmd);
        bytes1 m = bytes1(uint8(1) << (bit % 8));
        uint256 p = uint256(at) % 9000;
        if (p < 7856) sig[p] ^= m;
        else if (p < 7856 + 51) pk[p - 7856] ^= m;
        else if (p < 7856 + 83) d ^= bytes32(uint256(uint8(m)) << (8 * (31 - (p - 7856 - 51))));
        bytes4 got = slh.verify(pk, d, sig);
        assertEq(got, ref.verify(pk, d, sig), "differs from the reference");
        assertEq(got, p < 7856 + 83 ? INVALID : MAGIC);
    }

    // ---- Stateless ----

    /// verify calls nothing but the SHA-256 precompile (0x02), touches no
    /// storage, and answers the same whatever the block and transaction.
    /// script/check_opcodes.py refuses the opcodes that could read state;
    /// this checks what one verification actually does.
    function test_StatelessAndPrecompileOnly() public {
        bytes memory pk = slhKey(seed);
        bytes32 d = keccak256("stateless");
        bytes memory sig = slhSign(seed, d);
        bytes memory bad = bytes.concat(sig);
        bad[100] ^= 0x01;
        for (uint256 round; round < 2; ++round) {
            if (round == 1) {
                vm.roll(block.number + 1_000_003);
                vm.warp(block.timestamp + 86_400 * 365);
                vm.chainId(2110);
                vm.coinbase(address(0xC0FFEE));
                vm.difficulty(7);
                vm.txGasPrice(123 gwei);
            }
            vm.startStateDiffRecording();
            bytes4 good = slh.verify(pk, d, sig);
            bytes4 refused = slh.verify(pk, d, bad);
            VmSafe.AccountAccess[] memory acc = vm.stopAndReturnStateDiff();
            assertEq(good, MAGIC);
            assertEq(refused, INVALID);
            uint256 precompileCalls;
            for (uint256 i; i < acc.length; ++i) {
                assertEq(acc[i].storageAccesses.length, 0, "storage touched");
                if (acc[i].kind == VmSafe.AccountAccessKind.Resume) continue;
                assertEq(uint8(acc[i].kind), uint8(VmSafe.AccountAccessKind.StaticCall), "not a STATICCALL");
                if (acc[i].account == address(2)) {
                    assertEq(acc[i].accessor, address(slh), "precompile called by another");
                    precompileCalls++;
                } else {
                    assertEq(acc[i].account, address(slh), "called another contract");
                }
            }
            assertGt(precompileCalls, 1000, "hashes not through 0x02");
        }
    }

    /// The verifier's own cost over random signatures: a cold call with the
    /// calldata already encoded (what the caller spends encoding it isn't the
    /// verifier's). Every one below VERIFY_GAS_BOUND.
    function test_Gas() public {
        bytes memory pk = slhKey(seed);
        uint256 total;
        uint256 worst;
        uint256 n = 32;
        for (uint256 i; i < n; ++i) {
            bytes32 d = keccak256(abi.encode("gas", i));
            bytes memory data = abi.encodeCall(slh.verify, (pk, d, slhSign(seed, d)));
            vm.cool(address(slh));
            uint256 g = gasleft();
            (bool ok, bytes memory ret) = address(slh).staticcall(data);
            g -= gasleft();
            assertTrue(ok && bytes4(ret) == MAGIC, "refused");
            total += g;
            if (g > worst) worst = g;
        }
        emit log_named_uint("verify gas, average", total / n);
        emit log_named_uint("verify gas, worst of sample", worst);
        assertLt(worst, slh.VERIFY_GAS_BOUND(), "a random signature exceeded VERIFY_GAS_BOUND");
    }

    function _trunc(bytes memory b, uint256 n) internal pure returns (bytes memory out) {
        out = new bytes(n);
        for (uint256 i; i < n; ++i) {
            out[i] = b[i];
        }
    }
}
