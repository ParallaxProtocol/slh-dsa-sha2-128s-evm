// Command pqsign makes SLH-DSA-SHA2-128s keys and signatures for the
// Foundry tests (vm.ffi), with circl and the context the verifier source is
// built with (sign), or any context (sign-ctx). The verifier is checked
// against this second implementation of FIPS 205.
//
//	pqsign pk   <seed: 48 bytes hex>                      → 0x<32-byte public key>
//	pqsign sign <seed> <digest: 32 bytes hex> [<16 bytes>] → 0x<7,856-byte signature>
//	pqsign sign-ctx <seed> <message hex> <context hex> <16 bytes> → 0x<signature>
//	pqsign serve
//
// serve reads requests from stdin, one a line, and answers each on its own
// line of stdout, for the differential harness (harness/), which would spend
// most of its time starting processes otherwise. Every argument is 0x-hex,
// and may be empty ("0x"):
//
//	pk <seed: 48 bytes> → 0x<public key>
//	sign <seed: 48 bytes> <message> <context> <16 bytes> → 0x<signature>
//	verify <public key: 32 bytes> <message> <context> <signature> → 1 or 0
//
// verify answers 0 for a context over 255 bytes or a signature of the wrong
// length, as FIPS 205's slh_verify does.
package main

import (
	"bufio"
	"bytes"
	"encoding/hex"
	"fmt"
	"os"
	"strings"

	"github.com/cloudflare/circl/sign/slhdsa"
)

const context = "parallax/account/v1"

func decode(s string, n int) []byte {
	b, err := hex.DecodeString(strings.TrimPrefix(s, "0x"))
	if err != nil || (n >= 0 && len(b) != n) {
		fail("bad hex argument %q (want %d bytes)", s, n)
	}
	return b
}

func fail(f string, a ...any) {
	fmt.Fprintf(os.Stderr, "pqsign: "+f+"\n", a...)
	os.Exit(1)
}

func key(seed []byte) (slhdsa.PublicKey, slhdsa.PrivateKey) {
	pub, priv, err := slhdsa.GenerateKey(bytes.NewReader(seed), slhdsa.SHA2_128s)
	if err != nil {
		fail("keygen: %v", err)
	}
	return pub, priv
}

func serve() {
	in := bufio.NewScanner(os.Stdin)
	in.Buffer(make([]byte, 1<<20), 1<<20)
	out := bufio.NewWriter(os.Stdout)
	for in.Scan() {
		f := strings.Fields(in.Text())
		switch {
		case len(f) == 2 && f[0] == "pk":
			pub, _ := key(decode(f[1], 48))
			pk, _ := pub.MarshalBinary()
			fmt.Fprintf(out, "0x%x\n", pk)
		case len(f) == 5 && f[0] == "sign":
			_, priv := key(decode(f[1], 48))
			sig, err := slhdsa.SignRandomized(&priv, bytes.NewReader(decode(f[4], 16)),
				slhdsa.NewMessage(decode(f[2], -1)), decode(f[3], -1))
			if err != nil {
				fail("sign: %v", err)
			}
			fmt.Fprintf(out, "0x%x\n", sig)
		case len(f) == 5 && f[0] == "verify":
			pub := slhdsa.PublicKey{ID: slhdsa.SHA2_128s}
			if err := pub.UnmarshalBinary(decode(f[1], 32)); err != nil {
				fail("public key: %v", err)
			}
			ok := slhdsa.Verify(&pub, slhdsa.NewMessage(decode(f[2], -1)), decode(f[4], -1), decode(f[3], -1))
			if ok {
				fmt.Fprintln(out, "1")
			} else {
				fmt.Fprintln(out, "0")
			}
		default:
			fail("serve: bad request %q", in.Text())
		}
		if err := out.Flush(); err != nil {
			fail("serve: %v", err)
		}
	}
	if err := in.Err(); err != nil {
		fail("serve: %v", err)
	}
}

func main() {
	if len(os.Args) == 2 && os.Args[1] == "serve" {
		serve()
		return
	}
	if len(os.Args) < 3 {
		fail("usage: pqsign pk|sign|sign-ctx <seed> ...")
	}
	seed := decode(os.Args[2], 48)
	pub, priv := key(seed)
	switch os.Args[1] {
	case "pk":
		pk, _ := pub.MarshalBinary()
		fmt.Printf("0x%x", pk)
	case "sign":
		if len(os.Args) < 4 {
			fail("sign needs a digest")
		}
		digest := decode(os.Args[3], 32)
		opt := make([]byte, 16)
		if len(os.Args) > 4 {
			opt = decode(os.Args[4], 16)
		}
		sig, err := slhdsa.SignRandomized(&priv, bytes.NewReader(opt), slhdsa.NewMessage(digest), []byte(context))
		if err != nil {
			fail("sign: %v", err)
		}
		fmt.Printf("0x%x", sig)
	case "sign-ctx":
		if len(os.Args) < 6 {
			fail("sign-ctx needs a message, a context and a randomizer")
		}
		sig, err := slhdsa.SignRandomized(&priv, bytes.NewReader(decode(os.Args[5], 16)),
			slhdsa.NewMessage(decode(os.Args[3], -1)), decode(os.Args[4], -1))
		if err != nil {
			fail("sign: %v", err)
		}
		fmt.Printf("0x%x", sig)
	default:
		fail("unknown command %q", os.Args[1])
	}
}
