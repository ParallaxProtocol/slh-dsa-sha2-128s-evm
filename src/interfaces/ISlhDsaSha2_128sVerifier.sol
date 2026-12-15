// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

import {IERC7913SignatureVerifier, IValidKey} from "./IERC7913.sol";

/// @notice The SLH-DSA-SHA2-128s verifier (src/SlhDsaSha2_128sVerifier.yul).
///         A key is PK.seed || PK.root || ctx: the 32-byte public key, then
///         the signing context, 0 to 255 bytes. verify checks pure SLH-DSA
///         over M' = 0x00 || len(ctx) || ctx || hash.
interface ISlhDsaSha2_128sVerifier is IERC7913SignatureVerifier, IValidKey {
    /// @return The worst-case gas of verify, measured with every WOTS+ chain
    ///         forced to its full length and the longest key
    ///         (test/VerifierGas.t.sol).
    function VERIFY_GAS_BOUND() external pure returns (uint256);

    /// @notice slh_verify_internal (FIPS 205 Algorithm 20) over any M', for
    ///         testing against NIST's vectors. Not domain-separated and not
    ///         bounded by VERIFY_GAS_BOUND: never use it to authorise
    ///         anything. Accounts call only verify.
    /// @return Whether `signature` (7,856 bytes) verifies for `mPrime` under `pk`.
    function verifyInternal(bytes32 pk, bytes calldata mPrime, bytes calldata signature) external view returns (bool);
}
