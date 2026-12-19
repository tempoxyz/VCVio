/-
Copyright (c) 2026 Tempo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
public import LatticeCrypto.MLDSA.Signature
import all LatticeCrypto.MLDSA.Concrete.Encoding
public import LatticeCrypto.MLDSA.Concrete.Encoding
public import LatticeCrypto.MLDSA.Concrete.NTT
public import VCVio.Algorithms.Keccak

/-!
# Pure-Lean Byte-Level FIPS 204 ML-DSA Verification Specification

Closes two specification gaps in `MLDSA.fipsVerify` and `Extern.MLDSA.Sampling`:

1. `pkDecodeChecked` enforces `bytes.size = p.publicKeyBytes` (FIPS 204 Algorithm 23),
   whereas `pkDecode` silently zero-pads short inputs and truncates long inputs.
2. `pureShakePrimitives` instantiates `MLDSA.Primitives` purely over
   `VCVio.Algorithms.Keccak.{shake128, shake256}` with zero `@[extern]` C FFI and zero `panic!`.
3. `mldsaVerifyInternalBytes` composes `pkDecodeChecked`, `sigDecode` (including
   `hintBitUnpack` and exact signature byte length), and `MLDSA.fipsVerify`
   (including `‖z‖∞ < γ₁ - β`, `hintWeight(h) ≤ ω`, and `c̃' = c̃`) over raw byte arrays.
-/

@[expose] public section

namespace MLDSA.Concrete

open MLDSA VCVio.Algorithms.Keccak

/-! ## Checked Public-Key Decoding (FIPS 204 Algorithm 23) -/

/-- Checked `pkDecode`: rejects any public-key byte array whose length differs from
`p.publicKeyBytes = 32 + 320 * p.k`. -/
def pkDecodeChecked (p : Params) (bytes : ByteArray) :
    Option (Bytes 32 × Vector Power2High p.k) :=
  if bytes.size = p.publicKeyBytes then
    some (pkDecode p bytes)
  else
    none

theorem pkDecodeChecked_none_of_ne (p : Params) (bytes : ByteArray)
    (hne : bytes.size ≠ p.publicKeyBytes) :
    pkDecodeChecked p bytes = none := by
  simp [pkDecodeChecked, hne]

theorem pkDecodeChecked_eq_some (p : Params) (bytes : ByteArray)
    (hlen : bytes.size = p.publicKeyBytes) :
    pkDecodeChecked p bytes = some (pkDecode p bytes) := by
  simp [pkDecodeChecked, hlen]

/-! ## Pure-Lean SHAKE128 / SHAKE256 Primitives (Zero FFI, Zero `panic!`) -/

def pureNonceLE (nonce : Nat) : ByteArray :=
  ByteArray.mk #[nonce.toUInt8, (nonce / 256).toUInt8]

/-- Pure-Lean `SHAKE256` output of exact length `outLen` as a `Vector Byte outLen`. -/
def pureShake256Vec (input : ByteArray) (outLen : Nat) : Vector Byte outLen :=
  byteArrayToVector (shake256 input outLen) 0 outLen

/-- Pure-Lean `ExpandSeed` (FIPS 204 Algorithm 6 line 1). -/
def pureExpandSeed (p : Params) (seed : Bytes 32) : Bytes 32 × Bytes 64 × Bytes 32 :=
  let input := vectorToByteArray seed |>.push p.k.toUInt8 |>.push p.l.toUInt8
  let out := shake256 input 128
  (byteArrayToVector out 0 32, byteArrayToVector out 32 64, byteArrayToVector out 96 32)

/-- Pure-Lean total `RejNTTPoly` loop over a `SHAKE128` byte stream (no `panic!`). -/
def pureRejUniformAux (stream : ByteArray) :
    Nat → Array Coeff → Nat → Array Coeff
  | 0, coeffs, _ => coeffs
  | fuel + 1, coeffs, pos =>
    if coeffs.size < ringDegree ∧ pos + 3 ≤ stream.size then
      let b0 := (getByteD stream pos).toNat
      let b1 := (getByteD stream (pos + 1)).toNat
      let b2 := (getByteD stream (pos + 2)).toNat
      let t := (b0 + Nat.shiftLeft b1 8 + Nat.shiftLeft b2 16) &&& 0x7FFFFF
      let coeffs := if t < modulus then coeffs.push (t : Coeff) else coeffs
      pureRejUniformAux stream fuel coeffs (pos + 3)
    else
      coeffs

/-- Pure-Lean `RejNTTPoly` (FIPS 204 Algorithm 30) over `VCVio.Algorithms.Keccak.shake128`. -/
def pureRejNTTPoly (input : ByteArray) (streamBytes : Nat := 1008) : Tq :=
  let stream := shake128 input streamBytes
  let coeffs := pureRejUniformAux stream stream.size (Array.mkEmpty ringDegree) 0
  ⟨Vector.ofFn fun i => coeffs.getD i.val 0⟩

/-- Pure-Lean `ExpandA` (FIPS 204 Algorithm 32) over `VCVio.Algorithms.Keccak.shake128`. -/
def pureExpandA (p : Params) (rho : Bytes 32) : TqMatrix p.k p.l :=
  let rhoBytes := vectorToByteArray rho
  Vector.ofFn fun row =>
    Vector.ofFn fun col =>
      pureRejNTTPoly (rhoBytes ++ pureNonceLE (row.val * 256 + col.val))

/-- Pure-Lean `SampleInBall` loop (FIPS 204 Algorithm 29). -/
def pureSampleInBallLoop (stream : ByteArray) (tau : Nat) :
    Nat → Nat → Nat → Nat → Array Coeff → Array Coeff
  | 0, _, _, _, coeffs => coeffs
  | fuel + 1, i, pos, signBits, coeffs =>
    if i < ringDegree ∧ pos < stream.size then
      let j := (getByteD stream pos).toNat
      if j ≤ i then
        let c_j := coeffs.getD j 0
        let sign : Coeff := if signBits % 2 = 1 then (-1 : Coeff) else (1 : Coeff)
        let coeffs := (coeffs.set! i c_j).set! j sign
        pureSampleInBallLoop stream tau fuel (i + 1) (pos + 1) (signBits / 2) coeffs
      else
        pureSampleInBallLoop stream tau fuel i (pos + 1) signBits coeffs
    else
      coeffs

def pureSampleInBall (p : Params) (cTilde : CommitHashBytes p) (streamBytes : Nat := 272) :
    ChallengePoly :=
  let stream := shake256 (vectorToByteArray cTilde) streamBytes
  let signBits := (List.range 8).foldl
    (fun acc k => acc + (getByteD stream k).toNat * 2 ^ (8 * k)) 0
  let init : Array Coeff := Array.replicate ringDegree 0
  let coeffs := pureSampleInBallLoop stream p.tau streamBytes (ringDegree - p.tau) 8 signBits init
  Vector.ofFn fun i => coeffs.getD i.val 0

/-- Pure-Lean `ExpandMask` (FIPS 204 Algorithm 34) over `VCVio.Algorithms.Keccak.shake256`. -/
def pureExpandMask (p : Params) (rhoDoublePrime : Bytes 64) (kappa : Nat) : RqVec p.l :=
  let seed := vectorToByteArray rhoDoublePrime
  let zLen := polyZPackedBytes p
  Vector.ofFn fun r =>
    polyZUnpack p (shake256 (seed ++ pureNonceLE (kappa + r.val)) zLen)

/-- Pure-Lean `ExpandS` nibble loop (FIPS 204 Algorithm 33). -/
def pureRejEtaAux (eta : Nat) (stream : ByteArray) :
    Nat → Array Coeff → Nat → Array Coeff
  | 0, coeffs, _ => coeffs
  | fuel + 1, coeffs, pos =>
    if coeffs.size < ringDegree ∧ pos < stream.size then
      let byte := (getByteD stream pos).toNat
      let t0 := byte &&& 0x0F
      let t1 := Nat.shiftRight byte 4
      let pushNibble (cs : Array Coeff) (t : Nat) : Array Coeff :=
        if cs.size < ringDegree then
          if eta = 2 then
            if t < 15 then cs.push (Int.cast ((2 : ℤ) - ((t % 5 : Nat) : ℤ))) else cs
          else if eta = 4 then
            if t < 9 then cs.push (Int.cast ((4 : ℤ) - (t : ℤ))) else cs
          else cs
        else cs
      let coeffs := pushNibble (pushNibble coeffs t0) t1
      pureRejEtaAux eta stream fuel coeffs (pos + 1)
    else
      coeffs

def pureRejBoundedPoly (eta : Nat) (input : ByteArray) (streamBytes : Nat := 544) : Rq :=
  let stream := shake256 input streamBytes
  let coeffs := pureRejEtaAux eta stream stream.size (Array.mkEmpty ringDegree) 0
  Vector.ofFn fun i => coeffs.getD i.val 0

def pureExpandS (p : Params) (rhoPrime : Bytes 64) : RqVec p.l × RqVec p.k :=
  let seed := vectorToByteArray rhoPrime
  let s1 := Vector.ofFn fun r => pureRejBoundedPoly p.eta (seed ++ pureNonceLE r.val)
  let s2 := Vector.ofFn fun r => pureRejBoundedPoly p.eta (seed ++ pureNonceLE (p.l + r.val))
  (s1, s2)

/-- Pure-Lean `MLDSA.Primitives` bundle backed exclusively by `VCVio.Algorithms.Keccak`
(zero `@[extern]` C FFI, zero `panic!`). -/
def pureShakePrimitives (p : Params) : MLDSA.Primitives p where
  High := High
  Power2High := Power2High
  Hint := Hint
  expandSeed := pureExpandSeed p
  expandA := pureExpandA p
  expandS := pureExpandS p
  expandMask := pureExpandMask p
  sampleInBall := pureSampleInBall p
  hashMessage := fun tr msg =>
    pureShake256Vec (vectorToByteArray tr ++ ByteArray.mk msg.toArray) 64
  hashPrivateSeed := fun key rnd mu =>
    pureShake256Vec (vectorToByteArray key ++ vectorToByteArray rnd ++ vectorToByteArray mu) 64
  hashCommitment := fun mu w1Bytes =>
    pureShake256Vec (vectorToByteArray mu ++ ByteArray.mk w1Bytes.toArray) (p.lambda / 4)
  hashPublicKey := fun rho t1 =>
    pureShake256Vec (pkEncode p rho t1) 64
  highBits := highBits p
  highBitsShift := highBitsShift p
  lowBits := lowBits p
  makeHint := makeHint p
  useHint := useHint p
  power2Round := power2Round
  power2RoundShift := power2RoundShift
  w1Encode := w1Encode p
  hintWeight := fun h => h.toList.foldl (fun acc hi => acc + hintWeight hi) 0

/-! ## Raw-Byte FIPS 204 Algorithm 8 (`ML-DSA.Verify_internal`) -/

/-- Complete byte-level FIPS 204 Algorithm 8 (`ML-DSA.Verify_internal`) over `pureShakePrimitives`:
rejects malformed public-key lengths, malformed signature lengths, malformed hints
(non-monotonic cuts, count `> ω`, non-strictly-increasing indices, non-zero trailing bytes),
`‖z‖∞ ≥ γ₁ - β`, and mismatched commitment hashes `c̃' ≠ c̃`. -/
def mldsaVerifyInternalBytes (p : Params)
    (pkBytes : ByteArray) (msg : List Byte) (sigBytes : ByteArray) : Bool :=
  match pkDecodeChecked p pkBytes, sigDecode p sigBytes with
  | some (rho, t1), some (cTilde, z, h) =>
      let pk : PublicKey p (pureShakePrimitives p) := { rho := rho, t1 := t1 }
      let sig : FIPSSignature p (pureShakePrimitives p) := { cTilde := cTilde, z := z, h := h }
      MLDSA.fipsVerify p (pureShakePrimitives p) concreteNTTRingOps pk msg sig
  | _, _ => false

theorem mldsaVerifyInternalBytes_false_of_bad_pk_len (p : Params)
    (pkBytes : ByteArray) (msg : List Byte) (sigBytes : ByteArray)
    (hne : pkBytes.size ≠ p.publicKeyBytes) :
    mldsaVerifyInternalBytes p pkBytes msg sigBytes = false := by
  simp [mldsaVerifyInternalBytes, pkDecodeChecked, hne]

theorem mldsaVerifyInternalBytes_false_of_bad_sig_len (p : Params)
    (pkBytes : ByteArray) (msg : List Byte) (sigBytes : ByteArray)
    (hne : sigBytes.size ≠ p.lambda / 4 + p.l * polyZPackedBytes p + (p.omega + p.k)) :
    mldsaVerifyInternalBytes p pkBytes msg sigBytes = false := by
  unfold mldsaVerifyInternalBytes sigDecode
  dsimp only
  simp [hne]
  cases pkDecodeChecked p pkBytes <;> rfl

theorem mldsaVerifyInternalBytes_false_of_sigDecode_none (p : Params)
    (pkBytes : ByteArray) (msg : List Byte) (sigBytes : ByteArray)
    (hnone : sigDecode p sigBytes = none) :
    mldsaVerifyInternalBytes p pkBytes msg sigBytes = false := by
  unfold mldsaVerifyInternalBytes
  rw [hnone]
  cases pkDecodeChecked p pkBytes <;> rfl

theorem mldsaVerifyInternalBytes_eq_fipsVerify (p : Params)
    (pkBytes : ByteArray) (msg : List Byte) (sigBytes : ByteArray)
    (rho : Bytes 32) (t1 : Vector Power2High p.k)
    (cTilde : CommitHashBytes p) (z : RqVec p.l) (h : Vector Hint p.k)
    (hpk : pkDecodeChecked p pkBytes = some (rho, t1))
    (hsig : sigDecode p sigBytes = some (cTilde, z, h)) :
    mldsaVerifyInternalBytes p pkBytes msg sigBytes =
      MLDSA.fipsVerify p (pureShakePrimitives p) concreteNTTRingOps
        { rho := rho, t1 := t1 } msg { cTilde := cTilde, z := z, h := h } := by
  simp [mldsaVerifyInternalBytes, hpk, hsig]

end MLDSA.Concrete
