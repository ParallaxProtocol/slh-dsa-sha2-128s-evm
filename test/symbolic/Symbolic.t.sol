// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

import {Test} from "forge-std/Test.sol";
import {EverleafVerifier} from "../Verifier.t.sol";

/// halmos's cheatcodes for symbolic values.
interface SVM {
    function createBytes(uint256 len, string memory name) external returns (bytes memory);
}

/// Symbolic checks of the verifier's deployed code, run by halmos through
/// script/halmos_sha256.py (make symbolic), which hashes a concrete input
/// with the real SHA-256 and leaves a symbolic input's hash uninterpreted:
/// a check that passes holds for every hash function that agrees with
/// SHA-256 on the concrete inputs it hashes.
///
/// Every call is a STATICCALL, so a path that wrote storage, logged, sent
/// value or created a contract would revert, and fail its check. Every byte
/// of calldata a check doesn't set is symbolic: junk between and after the
/// arguments, padding, and for the refusals the arguments themselves.
/// Offsets are concrete (halmos can't read calldata at a symbolic one),
/// so each layout is its own check; lengths are symbolic. A refusal check
/// rules out the lengths the verifier must take: were it to take any other,
/// it would copy a symbolic length, which halmos stops at with an error,
/// and the check fails.
///
/// Acceptance can't be checked over a symbolic signature: a symbolic WOTS+
/// digit picks the chain's entry point, 16 ways for each of 35 chains a
/// layer. The top layer's 704 bytes are the exception, as no digit depends
/// on them: there the verifier must answer exactly as the Everleaf
/// reference does, over the same signature, whatever those bytes are. So
/// it accepts only when the root it computes, from those bytes as FIPS 205
/// says, is PK.root.
contract SymbolicTest is Test {
    SVM internal constant svm = SVM(0xF3993A62377BCd56AE39D773740A5390411E8BC9);

    bytes4 internal constant VERIFY = 0x024ad318;
    bytes4 internal constant VERIFY_INTERNAL = 0xcc085617;
    bytes4 internal constant VALID_KEY = 0xd8e8010e;
    bytes4 internal constant GAS_BOUND = 0x9b0b11a2;
    bytes4 internal constant INVALID = 0xffffffff;
    bytes internal constant CONTEXT = "parallax/account/v1";
    uint256 internal constant SIG = 7856;
    uint256 internal constant TOP = SIG - 704;

    address internal verifier;
    EverleafVerifier internal everleaf;

    function setUp() public {
        bytes memory code = vm.getCode("out/SlhDsaSha2_128sVerifier.yul/SlhDsaSha2_128sVerifier.json");
        address d;
        assembly ("memory-safe") {
            d := create(0, add(code, 0x20), mload(code))
        }
        require(d != address(0), "verifier deployment failed");
        verifier = d;
        everleaf = new EverleafVerifier();
    }

    // ---- The top layer symbolic: the verifier answers as Everleaf does.

    /// The abi.encode layout.
    function check_verify_canonical() public {
        _verifyTop(0, 0x60, 0xc0, 4 + 0xc0 + 32 + SIG + 16);
    }

    /// The signature first, at an odd offset; junk before the key; the key
    /// ends the calldata, unpadded.
    function check_verify_keyLast() public {
        uint256 kRel = 0x61 + 32 + SIG + 5;
        _verifyTop(1, kRel, 0x61, 4 + kRel + 32 + 51);
    }

    /// Junk between the head and the key, the signature right after the key
    /// with no padding, and junk after it.
    function check_verify_spread() public {
        _verifyTop(2, 0x200, 0x200 + 32 + 51, 4 + 0x200 + 32 + 51 + 32 + SIG + 100);
    }

    function check_verifyInternal_canonical() public {
        _internalTop(0, 0x60, 0xc0, 4 + 0xc0 + 32 + SIG + 16);
    }

    function check_verifyInternal_swapped() public {
        uint256 mRel = 0x63 + 32 + SIG;
        _internalTop(1, mRel, 0x63, 4 + mRel + 32 + 53 + 7);
    }

    function _verifyTop(uint256 n, uint256 kRel, uint256 sRel, uint256 len) internal {
        (bytes memory key, bytes32 hash, bytes memory sig) = _signed(n);
        bytes memory cd = svm.createBytes(len, "calldata");
        _put(cd, 0, abi.encodePacked(VERIFY, kRel, hash, sRel));
        _put(cd, 4 + kRel, abi.encodePacked(key.length, key));
        _put(cd, 4 + sRel, abi.encodePacked(SIG, sig));
        (bool ok, bytes memory ret) = verifier.staticcall(cd);
        assert(ok && ret.length == 32);
        assert(bytes32(ret) == bytes32(everleaf.verify(key, hash, sig)));
    }

    function _internalTop(uint256 n, uint256 mRel, uint256 sRel, uint256 len) internal {
        (bytes memory key, bytes32 hash, bytes memory sig) = _signed(n);
        bytes memory mPrime = abi.encodePacked(uint8(0), uint8(CONTEXT.length), CONTEXT, hash);
        bytes memory cd = svm.createBytes(len, "calldata");
        _put(cd, 0, abi.encodePacked(VERIFY_INTERNAL, bytes32(key), mRel, sRel));
        _put(cd, 4 + mRel, abi.encodePacked(mPrime.length, mPrime));
        _put(cd, 4 + sRel, abi.encodePacked(SIG, sig));
        (bool ok, bytes memory ret) = verifier.staticcall(cd);
        assert(ok && ret.length == 32);
        assert(uint256(bytes32(ret)) == (everleaf.verifyInternal(bytes32(key), mPrime, sig) ? 1 : 0));
    }

    /// Signature n of a few, made by circl (tools/bin/pqsign) under
    /// CONTEXT, its top layer symbolic.
    function _signed(uint256 n) internal returns (bytes memory key, bytes32 hash, bytes memory sig) {
        string[3] memory seeds = [
            "0x111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111111",
            "0x070707070707070707070707070707070707070707070707070707070707070707070707070707070707070700000054",
            "0xa5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5"
        ];
        string[3] memory hashes = [
            "0x7285038dcafb8637ccb52661397cbd6b9212fa53f737e9f2c1bd4aba25bc0668",
            "0x5b4fa3a2fd2ca866c950066dae81154ab850feb39808b722e91caea3d425ac3f",
            "0x0000000000000000000000000000000000000000000000000000000000000000"
        ];
        string[] memory cmd = new string[](3);
        cmd[0] = "tools/bin/pqsign";
        cmd[1] = "pk";
        cmd[2] = seeds[n];
        key = bytes.concat(vm.ffi(cmd), CONTEXT);
        cmd = new string[](4);
        cmd[0] = "tools/bin/pqsign";
        cmd[1] = "sign";
        cmd[2] = seeds[n];
        cmd[3] = hashes[n];
        sig = vm.ffi(cmd);
        require(key.length == 51 && sig.length == SIG, "pqsign failed: build tools/bin/pqsign (make tools)");
        hash = [
            bytes32(0x7285038dcafb8637ccb52661397cbd6b9212fa53f737e9f2c1bd4aba25bc0668),
            0x5b4fa3a2fd2ca866c950066dae81154ab850feb39808b722e91caea3d425ac3f,
            0
        ][n];
        bytes memory top = svm.createBytes(SIG - TOP, "top");
        _put(sig, TOP, top);
    }

    // ---- Refusals: lengths symbolic, everything but the offsets symbolic.

    function check_verifyRefuses_canonical(uint256 kLen, uint256 sLen) public {
        _verifyRefuses(0x60, 0xc0, 4 + 0xc0 + 32 + SIG + 16, kLen, sLen);
    }

    function check_verifyRefuses_keyLast(uint256 kLen, uint256 sLen) public {
        uint256 kRel = 0x61 + 32 + SIG + 5;
        _verifyRefuses(kRel, 0x61, 4 + kRel + 32 + 51, kLen, sLen);
    }

    /// Calldata too short for any signature.
    function check_verifyRefuses_short(uint256 kLen, uint256 sLen) public {
        _verifyRefuses(0x60, 0xa0, 4 + 0xa0 + 32 + 200, kLen, sLen);
    }

    /// Offsets of 2^32 and more, one wrapping past 2^256 to the head.
    function check_verifyRefuses_farOffsets(uint256 kLen, uint256 sLen) public {
        _verifyRefuses(1 << 32, 0x60, 4 + 0x60 + 32 + SIG, kLen, sLen);
        _verifyRefuses(0x60, type(uint256).max - 3, 4 + 0x60 + 32 + SIG, kLen, sLen);
        _verifyRefuses(type(uint256).max, 0x60, 4 + 0x60 + 32 + SIG, kLen, sLen);
    }

    function check_verifyInternalRefuses_canonical(uint256 mLen, uint256 sLen) public {
        _internalRefuses(0x60, 0xc0, 4 + 0xc0 + 32 + SIG + 16, mLen, sLen);
    }

    function check_verifyInternalRefuses_farOffsets(uint256 mLen, uint256 sLen) public {
        _internalRefuses(1 << 32, 0x60, 4 + 0x60 + 32 + SIG, mLen, sLen);
        _internalRefuses(0x60, type(uint256).max - 3, 4 + 0x60 + 32 + SIG, mLen, sLen);
    }

    /// A key is taken only if it's 32 to 287 bytes; the signature only if
    /// it's 7,856; each only if it lies within the calldata. Otherwise the
    /// answer is 0xffffffff.
    function _verifyRefuses(uint256 kRel, uint256 sRel, uint256 len, uint256 kLen, uint256 sLen) internal {
        bytes memory cd = svm.createBytes(len, "calldata");
        _put(cd, 0, abi.encodePacked(VERIFY));
        _word(cd, 4, kRel);
        _word(cd, 0x44, sRel);
        _wordAt(cd, kRel, kLen);
        _wordAt(cd, sRel, sLen);
        vm.assume(!(kLen >= 32 && kLen <= 287 && sLen == SIG && _within(kRel, kLen, len) && _within(sRel, SIG, len)));
        (bool ok, bytes memory ret) = verifier.staticcall(cd);
        assert(ok && ret.length == 32 && bytes32(ret) == bytes32(INVALID));
    }

    function _internalRefuses(uint256 mRel, uint256 sRel, uint256 len, uint256 mLen, uint256 sLen) internal {
        bytes memory cd = svm.createBytes(len, "calldata");
        _put(cd, 0, abi.encodePacked(VERIFY_INTERNAL));
        _word(cd, 0x24, mRel);
        _word(cd, 0x44, sRel);
        _wordAt(cd, mRel, mLen);
        _wordAt(cd, sRel, sLen);
        vm.assume(!(mLen < 0x10000 && sLen == SIG && _within(mRel, mLen, len) && _within(sRel, SIG, len)));
        (bool ok, bytes memory ret) = verifier.staticcall(cd);
        assert(ok && ret.length == 32 && bytes32(ret) == bytes32(0));
    }

    // ---- validKey, VERIFY_GAS_BOUND, and everything else.

    function check_validKey(uint256 kLen) public {
        _validKey(0x20, 4 + 0x20 + 32 + 300, kLen);
        _validKey(0x41, 4 + 0x41 + 32 + 40, kLen);
        _validKey(1 << 32, 400, kLen);
        _validKey(type(uint256).max - 3, 400, kLen);
    }

    function _validKey(uint256 kRel, uint256 len, uint256 kLen) internal {
        bytes memory cd = svm.createBytes(len, "calldata");
        _put(cd, 0, abi.encodePacked(VALID_KEY));
        _word(cd, 4, kRel);
        _wordAt(cd, kRel, kLen);
        (bool ok, bytes memory ret) = verifier.staticcall(cd);
        bool want = kLen >= 32 && kLen <= 287 && _within(kRel, kLen, len);
        assert(ok && ret.length == 32 && uint256(bytes32(ret)) == (want ? 1 : 0));
    }

    function check_gasBound() public {
        for (uint256 len = 4; len <= 40; len += 36) {
            bytes memory cd = svm.createBytes(len, "calldata");
            _put(cd, 0, abi.encodePacked(GAS_BOUND));
            (bool ok, bytes memory ret) = verifier.staticcall(cd);
            assert(ok && ret.length == 32 && uint256(bytes32(ret)) == 950000);
        }
    }

    /// Any other selector, or calldata shorter than a selector, reverts
    /// with nothing.
    function check_unknownReverts_short() public {
        _unknownReverts(0);
        _unknownReverts(1);
        _unknownReverts(2);
        _unknownReverts(3);
    }

    function check_unknownReverts() public {
        _unknownReverts(4);
        _unknownReverts(36);
        _unknownReverts(100);
    }

    function _unknownReverts(uint256 len) internal {
        bytes memory cd = svm.createBytes(len, "calldata");
        bytes4 sel = bytes4(bytes.concat(cd, new bytes(4)));
        if (sel == VERIFY || sel == VERIFY_INTERNAL || sel == VALID_KEY || sel == GAS_BOUND) return;
        (bool ok, bytes memory ret) = verifier.staticcall(cd);
        assert(!ok && ret.length == 0);
    }

    /// A call with value reverts, whatever its calldata.
    function check_valueReverts(uint256 value) public {
        vm.assume(value > 0 && value < 1 << 128);
        vm.deal(address(this), value);
        for (uint256 len = 0; len <= 200; len += 100) {
            bytes memory cd = svm.createBytes(len, "calldata");
            (bool ok, bytes memory ret) = verifier.call{value: value}(cd);
            assert(!ok && ret.length == 0);
        }
    }

    // ---- Helpers.

    /// Whether `n` bytes at relative offset `rel` (its length word first)
    /// lie within `len` bytes of calldata.
    function _within(uint256 rel, uint256 n, uint256 len) internal pure returns (bool) {
        return rel < 1 << 32 && 4 + rel + 32 <= len && n <= len - (4 + rel + 32);
    }

    /// The word at relative offset `rel`, if it lies within the calldata.
    function _wordAt(bytes memory cd, uint256 rel, uint256 v) internal pure {
        if (rel < 1 << 32 && 4 + rel + 32 <= cd.length) _word(cd, 4 + rel, v);
    }

    function _word(bytes memory b, uint256 at, uint256 v) internal pure {
        _put(b, at, abi.encode(v));
    }

    function _put(bytes memory b, uint256 at, bytes memory src) internal pure {
        require(at + src.length <= b.length, "out of bounds");
        uint256 i;
        for (; i + 32 <= src.length; i += 32) {
            assembly ("memory-safe") {
                mstore(add(add(b, 0x20), add(at, i)), mload(add(add(src, 0x20), i)))
            }
        }
        for (; i < src.length; ++i) {
            b[at + i] = src[i];
        }
    }
}
