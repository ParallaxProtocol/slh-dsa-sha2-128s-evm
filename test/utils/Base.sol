// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

import {Test} from "forge-std/Test.sol";
import {ISlhDsaSha2_128sVerifier} from "../../src/interfaces/ISlhDsaSha2_128sVerifier.sol";
import {VerifierCode} from "../../script/VerifierCode.sol";

/// Deploys the verifier and signs with circl through tools/pqsign (vm.ffi).
/// pqsign's "sign" signs under CONTEXT; slhKey is the verifier's key for it.
abstract contract Base is Test {
    string internal constant PQSIGN = "tools/bin/pqsign";
    bytes internal constant CONTEXT = "parallax/account/v1";

    ISlhDsaSha2_128sVerifier internal slh;

    function setUp() public virtual {
        slh = ISlhDsaSha2_128sVerifier(VerifierCode.deploy(vm));
    }

    function slhPk(bytes memory seed) internal returns (bytes memory) {
        string[] memory cmd = new string[](3);
        cmd[0] = PQSIGN;
        cmd[1] = "pk";
        cmd[2] = vm.toString(seed);
        bytes memory out = vm.ffi(cmd);
        require(out.length == 32, "pqsign pk failed: build tools/bin/pqsign (make tools)");
        return out;
    }

    /// The verifier's key for `seed` under CONTEXT: PK.seed || PK.root || CONTEXT.
    function slhKey(bytes memory seed) internal returns (bytes memory) {
        return bytes.concat(slhPk(seed), CONTEXT);
    }

    function slhSign(bytes memory seed, bytes32 digest) internal returns (bytes memory) {
        string[] memory cmd = new string[](4);
        cmd[0] = PQSIGN;
        cmd[1] = "sign";
        cmd[2] = vm.toString(seed);
        cmd[3] = vm.toString(abi.encodePacked(digest));
        bytes memory out = vm.ffi(cmd);
        require(out.length == 7856, "pqsign sign failed: build tools/bin/pqsign (make tools)");
        return out;
    }

    /// circl's signature of `message` under `context`, with randomizer `optRand`.
    function slhSignCtx(bytes memory seed, bytes memory message, bytes memory context, bytes16 optRand)
        internal
        returns (bytes memory out)
    {
        string[] memory cmd = new string[](6);
        cmd[0] = PQSIGN;
        cmd[1] = "sign-ctx";
        cmd[2] = vm.toString(seed);
        cmd[3] = vm.toString(message);
        cmd[4] = context.length == 0 ? "0x" : vm.toString(context);
        cmd[5] = vm.toString(abi.encodePacked(optRand));
        out = vm.ffi(cmd);
        require(out.length == 7856, "pqsign sign-ctx failed: build tools/bin/pqsign (make tools)");
    }
}
