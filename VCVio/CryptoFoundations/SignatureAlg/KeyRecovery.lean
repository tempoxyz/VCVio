/-
Copyright (c) 2026 0xalpharush. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 0xalpharush
-/

module

public import VCVio.CryptoFoundations.SignatureAlg.SigningOracle
public import VCVio.EvalDist.ProbabilityBounds

/-!
# Key-recovery non-interference from unforgeability

A key-recovery adversary receives a public key and a signing oracle, and outputs a candidate secret
key `sk'`. It wins when signing a challenge message `m*` with `sk'` verifies under `pk`, while
`m*` was never queried to the signing oracle.

This file proves the tight zero-loss reduction: for every `SignatureAlg` and every runtime,
key-recovery advantage is bounded by EUF-CMA advantage.
-/

public section

open OracleSpec OracleComp ENNReal

namespace SignatureAlg

variable {ι : Type} {spec : OracleSpec ι} {M PK SK S : Type}

/-- An adversary attempting to recover a working secret key using the signing oracle. -/
structure KeyRecoveryAdversary (_sigAlg : SignatureAlg (OracleComp spec) M PK SK S) where
  /-- Given the honest public key, query the signing oracle and output a candidate secret key. -/
  main : PK → OracleComp (spec + (M →ₒ S)) SK

open scoped Classical in
/-- Key-recovery experiment against a fixed challenge message `m*`. The adversary wins if it
never queried `m*` and `sk'` produces a signature on `m*` that verifies under `pk`. -/
@[expose] noncomputable def keyRecoveryExperiment
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (mStar : M) (adv : KeyRecoveryAdversary sigAlg) : OracleComp spec Bool := do
  let (pk, sk) ← sigAlg.keygen
  let (sk', log) ← sigAlg.runWithSigningOracle pk sk (adv.main pk)
  let σ ← sigAlg.sign pk sk' mStar
  let verified ← sigAlg.verify pk mStar σ
  return !log.wasQueried mStar && verified

/-- Key-recovery advantage under a `ProbCompRuntime`. -/
@[expose] noncomputable def keyRecoveryAdvantage
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (rt : ProbCompRuntime (OracleComp spec)) (mStar : M)
    (adv : KeyRecoveryAdversary sigAlg) : ℝ≥0∞ :=
  rt.evalDist (keyRecoveryExperiment mStar adv) {true}

/-- Reduction turning a key-recovery adversary into a standard EUF-CMA forger: run `adv`, sign
`m*` locally with the recovered `sk'`, and output `(m*, σ)`. -/
@[expose] def keyRecoveryToForger {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (mStar : M) (adv : KeyRecoveryAdversary sigAlg) :
    UnforgeableAdversary sigAlg where
  main pk := do
    let sk' ← adv.main pk
    let σ ← liftM (sigAlg.sign pk sk' mStar)
    return (mStar, σ)

/-- The key-recovery experiment equals the EUF-CMA experiment of `keyRecoveryToForger`. -/
theorem keyRecoveryExperiment_eq_unforgeableExperiment
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (mStar : M) (adv : KeyRecoveryAdversary sigAlg) :
    keyRecoveryExperiment mStar adv =
      unforgeableExperiment (keyRecoveryToForger mStar adv) := by
  unfold keyRecoveryExperiment unforgeableExperiment keyRecoveryToForger
  congr 1; funext ⟨pk, sk⟩
  have hrun :
      sigAlg.runWithSigningOracle pk sk
        (do let sk' ← adv.main pk; let σ ← liftM (sigAlg.sign pk sk' mStar); return (mStar, σ)) =
      (do let (sk', log) ← sigAlg.runWithSigningOracle pk sk (adv.main pk)
          let σ ← sigAlg.sign pk sk' mStar
          return ((mStar, σ), log)) := by
    rw [runWithSigningOracle_bind]
    congr 1; funext ⟨sk', log⟩
    rw [runWithSigningOracle_liftM_bind]
    simp only [runWithSigningOracle, simulateQ_pure, WriterT.run_pure, map_bind, map_pure,
      Prod.map, id_eq]
    congr 1; funext σ
    exact congrArg (fun l => pure ((mStar, σ), l)) (List.append_nil log)
  simp only [hrun, bind_assoc, pure_bind]

/-- **Key-recovery non-interference (tight zero-loss bound):** for every `SignatureAlg` and
runtime, key-recovery advantage is at most EUF-CMA unforgeability advantage. -/
theorem keyRecoveryAdvantage_le_unforgeableAdvantage
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (rt : ProbCompRuntime (OracleComp spec)) (mStar : M)
    (adv : KeyRecoveryAdversary sigAlg) :
    keyRecoveryAdvantage rt mStar adv ≤
      unforgeableAdvantage rt (keyRecoveryToForger mStar adv) := by
  unfold keyRecoveryAdvantage unforgeableAdvantage
  rw [keyRecoveryExperiment_eq_unforgeableExperiment]

end SignatureAlg
