//! OpenSSL, one of the references, built from source at the version
//! openssl-src pins and linked statically: the harness doesn't depend on the
//! system's OpenSSL, which needs to be 3.5 or later for SLH-DSA.
fn main() {
    let artifacts = openssl_src::Build::new().build();
    println!(
        "cargo:rustc-link-search=native={}",
        artifacts.lib_dir().display()
    );
    println!("cargo:rustc-link-lib=static=crypto");
    println!("cargo:rerun-if-changed=build.rs");
}
