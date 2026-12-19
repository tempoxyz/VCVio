/-
Copyright (c) 2026 Tempo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
public import HashSig.SLHDSA.Codec
public import HashSig.SLHDSA.External
public import HashSig.SLHDSA.GeneralScheme

/-!
# Raw-Byte FIPS 205 SLH-DSA Verification Specification

Composes the strict wire decoders (`SLHDSA.decodePublicKey`, `SLHDSA.decodeSignature`)
with `SLHDSA.verifyInternal` (FIPS 205 Algorithm 20) and `SLHDSA.External.encodePureMessage`
(FIPS 205 Algorithm 24) so verification theorems quantify over raw byte lists and include
exact public-key and signature length rejection.
-/

@[expose] public section

namespace SLHDSA.Concrete

open SLHDSA

/-- Complete byte-level FIPS 205 Algorithm 20 (`slh_verify_internal`):
rejects any public key whose length differs from `2 * n`, any signature whose length differs
from `(1 + k(1 + a) + h + d * len) * n`, and any invalid FORS / hypertree root. -/
def slhVerifyInternalBytes (vp : ValidatedParams) (prims : Primitives vp.params)
    [DecidableEq prims.Y]
    (codec : CoreWireCodec vp.params prims.core)
    (pkBytes msg sigBytes : List Byte) : Bool :=
  match SLHDSA.decodePublicKey codec pkBytes, SLHDSA.decodeSignature vp codec sigBytes with
  | .ok pk, .ok sig => SLHDSA.GeneralScheme.verifyInternal vp prims msg sig pk
  | _, _ => false

/-- Complete byte-level FIPS 205 Algorithm 24 (`slh_verify`):
rejects any context with `context.length > 255` before delegating to `slhVerifyInternalBytes`. -/
def slhVerifyPureBytes (vp : ValidatedParams) (prims : Primitives vp.params)
    [DecidableEq prims.Y]
    (codec : CoreWireCodec vp.params prims.core)
    (pkBytes msg context sigBytes : List Byte) : Bool :=
  match SLHDSA.External.encodePureMessage context msg with
  | .ok framed => slhVerifyInternalBytes vp prims codec pkBytes framed sigBytes
  | .error _ => false

theorem slhVerifyInternalBytes_false_of_decodePublicKey_error
    (vp : ValidatedParams) (prims : Primitives vp.params) [DecidableEq prims.Y]
    (codec : CoreWireCodec vp.params prims.core)
    (pkBytes msg sigBytes : List Byte) (err : CodecError)
    (hpk : SLHDSA.decodePublicKey codec pkBytes = .error err) :
    slhVerifyInternalBytes vp prims codec pkBytes msg sigBytes = false := by
  simp [slhVerifyInternalBytes, hpk]

theorem slhVerifyInternalBytes_false_of_decodeSignature_error
    (vp : ValidatedParams) (prims : Primitives vp.params) [DecidableEq prims.Y]
    (codec : CoreWireCodec vp.params prims.core)
    (pkBytes msg sigBytes : List Byte) (err : CodecError)
    (hsig : SLHDSA.decodeSignature vp codec sigBytes = .error err) :
    slhVerifyInternalBytes vp prims codec pkBytes msg sigBytes = false := by
  unfold slhVerifyInternalBytes
  rw [hsig]
  cases SLHDSA.decodePublicKey codec pkBytes <;> rfl

theorem slhVerifyInternalBytes_eq_verifyInternal
    (vp : ValidatedParams) (prims : Primitives vp.params) [DecidableEq prims.Y]
    (codec : CoreWireCodec vp.params prims.core)
    (pkBytes msg sigBytes : List Byte)
    (pk : PublicKeyCore prims.core) (sig : SignatureCore vp.params prims.core)
    (hpk : SLHDSA.decodePublicKey codec pkBytes = .ok pk)
    (hsig : SLHDSA.decodeSignature vp codec sigBytes = .ok sig) :
    slhVerifyInternalBytes vp prims codec pkBytes msg sigBytes =
      SLHDSA.GeneralScheme.verifyInternal vp prims msg sig pk := by
  simp [slhVerifyInternalBytes, hpk, hsig]

theorem slhVerifyPureBytes_false_of_long_context
    (vp : ValidatedParams) (prims : Primitives vp.params) [DecidableEq prims.Y]
    (codec : CoreWireCodec vp.params prims.core)
    (pkBytes msg context sigBytes : List Byte)
    (hlong : context.length > 255) :
    slhVerifyPureBytes vp prims codec pkBytes msg context sigBytes = false := by
  unfold slhVerifyPureBytes SLHDSA.External.encodePureMessage
    SLHDSA.External.encodeMessage SLHDSA.External.requireContext
  have hgt : ¬ context.length ≤ 255 := by omega
  simp [hgt]

end SLHDSA.Concrete
