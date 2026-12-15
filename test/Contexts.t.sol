// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

import {Base} from "./utils/Base.sol";
import {ISlhDsaSha2_128sVerifier} from "../src/interfaces/ISlhDsaSha2_128sVerifier.sol";
import {VerifierCode} from "../script/VerifierCode.sol";

/// Keys carrying other contexts: an empty one, a 31-byte one, whose M'
/// prefix takes two words, and the longest, 255 bytes. One verifier accepts
/// circl's signatures under each key's own context and no other, and
/// VERIFY_GAS_BOUND holds for the longest.
contract ContextsTest is Base {
    bytes4 constant MAGIC = 0x024ad318;
    bytes4 constant INVALID = 0xffffffff;

    bytes seed = hex"0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b";

    function _ctx255() internal pure returns (bytes memory c) {
        c = new bytes(255);
        for (uint256 i; i < 255; ++i) {
            c[i] = bytes1(uint8(i));
        }
    }

    function _contexts() internal pure returns (bytes[4] memory ctx) {
        ctx = [CONTEXT, bytes(""), bytes("a context of thirty-one bytes.."), _ctx255()];
        assert(ctx[2].length == 31);
    }

    /// A signature under each context is accepted under the key carrying
    /// that context, and refused under each key carrying another, and for
    /// another digest.
    function test_EachKeyAcceptsOnlyItsContext() public {
        bytes[4] memory ctx = _contexts();
        bytes memory pk = slhPk(seed);
        bytes32 d = keccak256("contexts");
        for (uint256 j; j < 4; ++j) {
            bytes memory sig = slhSignCtx(seed, abi.encodePacked(d), ctx[j], bytes16(uint128(j)));
            for (uint256 i; i < 4; ++i) {
                assertEq(
                    slh.verify(bytes.concat(pk, ctx[i]), d, sig),
                    i == j ? MAGIC : INVALID,
                    string.concat("key with context ", vm.toString(i), ", signed under context ", vm.toString(j))
                );
            }
            assertEq(slh.verify(bytes.concat(pk, ctx[j]), ~d, sig), INVALID, "another digest");
            // verify under a context is verifyInternal over its M'.
            bytes memory mPrime = abi.encodePacked(uint8(0), uint8(ctx[j].length), ctx[j], d);
            assertTrue(slh.verifyInternal(bytes32(pk), mPrime, sig), "verifyInternal");
        }
    }

    /// Random keys, digests and randomizers on the longest context, whose
    /// prefix spans nine words.
    /// forge-config: default.fuzz.runs = 16
    /// forge-config: ci.fuzz.runs = 128
    function testFuzz_LongestContext(bytes32 s0, bytes16 s1, bytes32 d, bytes16 r) public {
        bytes memory s = abi.encodePacked(s0, s1);
        bytes memory key = bytes.concat(slhPk(s), _ctx255());
        bytes memory sig = slhSignCtx(s, abi.encodePacked(d), _ctx255(), r);
        assertEq(slh.verify(key, d, sig), MAGIC, "circl's signature refused");
        key[32 + uint256(uint8(r[1]))] ^= 0x01;
        assertEq(slh.verify(key, d, sig), INVALID, "changed context accepted");
        key[32 + uint256(uint8(r[1]))] ^= 0x01;
        sig[uint256(uint8(r[0])) * 30] ^= 0x01;
        assertEq(slh.verify(key, d, sig), INVALID, "changed signature accepted");
    }

    /// A longer context makes H_msg's input longer, and copies more: verify
    /// costs most with the longest. VERIFY_GAS_BOUND is measured on it
    /// (test/VerifierGas.t.sol); a short context costs less.
    function test_LongerContextCostsMore() public {
        ISlhDsaSha2_128sVerifier w = ISlhDsaSha2_128sVerifier(
            VerifierCode.deployCreation(vm.parseJsonBytes(vm.readFile("test/utils/VerifierCopies.json"), ".worstCase"))
        );
        bytes memory pk = slhPk(seed);
        bytes32 d = keccak256(abi.encode("worst", uint256(0)));
        bytes memory sig = slhSign(seed, d);
        uint256[4] memory cost;
        bytes[4] memory ctx = _contexts();
        for (uint256 i; i < 4; ++i) {
            vm.cool(address(w));
            uint256 g = gasleft();
            w.verify(bytes.concat(pk, ctx[i]), d, sig);
            cost[i] = g - gasleft();
            emit log_named_uint(
                string.concat("worst-case verify gas, context bytes ", vm.toString(ctx[i].length)), cost[i]
            );
        }
        assertGt(cost[3], cost[0], "255 bytes over 19");
        assertGt(cost[3], cost[2], "255 bytes over 31");
        assertLe(cost[3], slh.VERIFY_GAS_BOUND(), "VERIFY_GAS_BOUND below the longest context's worst case");
    }
}
