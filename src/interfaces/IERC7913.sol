// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

/// @notice ERC-7913 signature verifier, plus a validKey() extension so a
///         caller can check a key before storing it.
interface IERC7913SignatureVerifier {
    /// @return 0x024ad318 (this function's selector) if `signature` is valid
    ///         for `hash` under `key`, anything else otherwise.
    function verify(bytes calldata key, bytes32 hash, bytes calldata signature) external view returns (bytes4);
}

interface IValidKey {
    /// @return Whether verify takes `key`'s length: it checks no more, so a
    ///         key that passes may still match no signature.
    function validKey(bytes calldata key) external pure returns (bool);
}
