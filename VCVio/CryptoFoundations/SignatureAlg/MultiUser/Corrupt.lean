/-
Copyright (c) 2026 0xalpharush. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: 0xalpharush
-/

module

public import VCVio.CryptoFoundations.SignatureAlg.MultiUser.Basic
public import VCVio.OracleComp.SimSemantics.StateT.UntilBad

/-!
# Multi-user strong unforgeability with adaptive corruptions

The multi-user game of `VCVio.CryptoFoundations.SignatureAlg.MultiUser.Basic` with one more
oracle: `Corrupt j` returns user `j`'s secret key, or `none` for a user that does not exist. The
attacker may corrupt users at any time, in any order, depending on everything it has seen. It wins
with a fresh valid signature under the key of a user it never corrupted.

## Main definitions

* `SignatureAlg.MultiUser.corrImpl alg n keys hide`: the oracles of the game on the key list
  `keys`, with the signing log and the list of corrupted users as state. A corruption of user
  `hide` is answered with `none`; the real game has `hide = none`.
* `SignatureAlg.MultiUser.corrAdvantage alg n adv`: the probability of a fresh valid signature
  under the key of an uncorrupted user.
* `SignatureAlg.MultiUser.reduceC alg n i fallback adv`: plants its challenge key as user `i`,
  as `reduce` does. It answers corruptions of other users with their keys and answers corruptions
  of user `i` with `none`.

## Main statements

* `SignatureAlg.MultiUser.mu_corr_suf_le_sum`:
  `Adv_MU-corr(adv) ≤ ∑ i < n, Adv_SUF(reduceC alg n i fallback adv)`.
* `SignatureAlg.MultiUser.reduceC_queryBound`: each reduction makes at most as many signing
  queries as the forger.

The reduction for user `i` departs from the game only when user `i` is corrupted.
Once corrupted, a forgery under user `i`'s key cannot win. The two runs are identical until bad
(`QueryImpl.AgreeUntilBad.prEvent_simulateQ_run_and_not_bad_eq`), with bad meaning that user `i`
is corrupted. The loss is the factor `n` of `mu_suf_le_sum`, for every scheme.
-/

public section

open OracleComp OracleSpec ENNReal MeasureTheory

namespace SignatureAlg.MultiUser

variable {M PK SK S : Type}

/-- The oracles of the multi-user game with corruptions: sampling, signing by user `i`, and
corrupting user `j`. -/
abbrev corrSpec (M S SK : Type) := unifSpec + ((ℕ × M →ₒ Option S) + (ℕ →ₒ Option SK))

/-- The state of the game: the signing log and the corrupted users, in order. -/
abbrev CState (M S : Type) := QueryLog (ℕ × M →ₒ Option S) × List ℕ

/-- A forger against `n` users with adaptive corruptions. -/
structure CorrAdversary (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) where
  /-- The forger, run on the list of the users' public keys. -/
  main : List PK → OracleComp (corrSpec M S SK) ((ℕ × M) × Option S)

/-! ## The game -/

/-- A signing request `(i, m)` of the game: user `i` signs `m`, and the answer is logged. -/
@[expose, simps -isSimp]
noncomputable def corrSign (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (keys : List (PK × SK)) :
    QueryImpl (ℕ × M →ₒ Option S) (StateT (CState M S) ProbComp) where
  toFun im := StateT.mk fun st => do
    let s ← (muAlg alg n).sign [] keys im
    pure (s, (st.1 ++ [(⟨im, s⟩ : (_ : ℕ × M) × Option S)], st.2))

/-- A corruption of user `j`: the user is recorded as corrupted and its secret key returned,
except for user `hide`, whose corruption returns `none`. -/
@[expose, simps -isSimp]
def corrCorrupt (keys : List (PK × SK)) (hide : Option ℕ) :
    QueryImpl (ℕ →ₒ Option SK) (StateT (CState M S) ProbComp) where
  toFun j := StateT.mk fun st =>
    pure (if hide = some j then none else (keys[j]?).map Prod.snd, (st.1, st.2 ++ [j]))

/-- The oracles of the game on the key list `keys`, with user `hide`'s corruption answered by
`none`. -/
@[expose]
noncomputable def corrImpl (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (keys : List (PK × SK)) (hide : Option ℕ) :
    QueryImpl (corrSpec M S SK) (StateT (CState M S) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CState M S) ProbComp) +
    (corrSign alg n keys + corrCorrupt (M := M) (S := S) keys hide)

theorem corrImpl_inl (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (keys : List (PK × SK))
    (hide : Option ℕ) (t : ℕ) (st : CState M S) :
    (corrImpl alg n keys hide (.inl t)).run st =
      (liftM (unifSpec.query t) : ProbComp _) >>= fun u => pure (u, st) := by
  simp [corrImpl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply]

theorem corrImpl_sign (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (keys : List (PK × SK))
    (hide : Option ℕ) (im : ℕ × M) (st : CState M S) :
    (corrImpl alg n keys hide (.inr (.inl im))).run st =
      (muAlg alg n).sign [] keys im >>= fun s =>
        pure (s, (st.1 ++ [(⟨im, s⟩ : (_ : ℕ × M) × Option S)], st.2)) := by
  simp only [corrImpl, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl, corrSign_apply]
  rfl

theorem corrImpl_corr (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (keys : List (PK × SK))
    (hide : Option ℕ) (j : ℕ) (st : CState M S) :
    (corrImpl alg n keys hide (.inr (.inr j))).run st =
      pure (if hide = some j then none else (keys[j]?).map Prod.snd, (st.1, st.2 ++ [j])) := by
  simp only [corrImpl, QueryImpl.add_apply_inr, corrCorrupt_apply]
  rfl

open scoped Classical in
/-- One run of the game on `keys`, returning the forged user and whether the forger won.
Winning requires a valid, fresh signature under an uncorrupted user. -/
@[expose]
noncomputable def corrBody (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (hide : Option ℕ)
    (adv : CorrAdversary alg n) (keys : List (PK × SK)) : ProbComp (ℕ × Bool) := do
  let z ← (simulateQ (corrImpl alg n keys hide) (adv.main (keys.map Prod.fst))).run ([], [])
  let v ← (muAlg alg n).verify (keys.map Prod.fst) z.1.1 z.1.2
  return (z.1.1.1, decide (z.1.1.1 ∉ z.2.2) &&
    !signingLogContains z.2.1 z.1.1 z.1.2 && v)

/-- **Multi-user SUF-CMA with adaptive corruptions**: the probability that the forger outputs a
valid signature under the key of a user it never corrupted, not returned by that user's signing
oracle. -/
@[expose]
noncomputable def corrAdvantage (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (adv : CorrAdversary alg n) : ℝ≥0∞ :=
  Pr{let x ← genKeys alg n >>= corrBody alg n none adv}[x.2 = true]

/-! ## The reduction for user `i` -/

/-- How the reduction answers a corruption of user `j`: another user's secret key is the one the
reduction drew; the challenge user and users that do not exist give `none`. -/
@[expose, simps -isSimp]
def corruptR (before after : List (PK × SK)) :
    QueryImpl (ℕ →ₒ Option SK) (OracleComp (unifSpec + (M →ₒ S))) where
  toFun j := pure (match (others before after)[j]? with
    | some (some (_, sk)) => some sk
    | _ => none)

/-- How the reduction for user `i` answers: sampling and signing as `implR`, corruptions by
`corruptR`. -/
@[expose]
def implC (alg : SignatureAlg ProbComp M PK SK S) (before after : List (PK × SK)) :
    QueryImpl (corrSpec M S SK) (OracleComp (unifSpec + (M →ₒ S))) :=
  unifSpec.passthrough + (signR alg before after + corruptR (M := M) (S := S) before after)

theorem implC_inl (alg : SignatureAlg ProbComp M PK SK S) (before after : List (PK × SK))
    (t : ℕ) :
    implC alg before after (.inl t) =
      (liftM (liftM (unifSpec.query t) : ProbComp (unifSpec.Range t)) :
        OracleComp (unifSpec + (M →ₒ S)) (unifSpec.Range t)) := by
  simp only [implC, QueryImpl.passthrough_add, QueryImpl.add_apply_inl,
    QueryImpl.liftTarget_apply, QueryImpl.id'_apply]

theorem implC_sign (alg : SignatureAlg ProbComp M PK SK S) (before after : List (PK × SK))
    (im : ℕ × M) : implC alg before after (.inr (.inl im)) = signR alg before after im := by
  simp only [implC, QueryImpl.passthrough_add, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]

theorem implC_corr (alg : SignatureAlg ProbComp M PK SK S) (before after : List (PK × SK))
    (j : ℕ) :
    implC alg before after (.inr (.inr j)) = corruptR (M := M) (S := S) before after j := by
  simp only [implC, QueryImpl.passthrough_add, QueryImpl.add_apply_inr]

/-- **The reduction for user `i`** of an `n`-user forger with corruptions.
It plants the challenge
key as user `i`, draws the other `n - 1` keys, and runs the forger under `implC`. It outputs the
forgery, using `fallback` on `none`. -/
@[expose]
noncomputable def reduceC (alg : SignatureAlg ProbComp M PK SK S) (n i : ℕ) (fallback : S)
    (adv : CorrAdversary alg n) : StrongUnforgeableAdversary alg where
  main pk := do
    let before ← liftM (genKeys alg i)
    let after ← liftM (genKeys alg (n - 1 - i))
    let out ← simulateQ (implC alg before after)
      (adv.main (before.map Prod.fst ++ pk :: after.map Prod.fst))
    return (out.1.2, out.2.getD fallback)

/-- **Simulation.** Running the reduction's simulation of user `i = before.length` against the
challenge signing oracle matches the game on the full key list with user `i`'s corruption hidden.
Its output log is the multi-user log restricted to user `i`. -/
theorem run_implC (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (before after : List (PK × SK))
    (pk : PK) (sk : SK) {α : Type} (oa : OracleComp (corrSpec M S SK) α) (st : CState M S) :
    (fun z => (z.1, projLog before.length st.1 ++ z.2)) <$>
        alg.runWithSigningOracle pk sk (simulateQ (implC alg before after) oa) =
      (fun z => (z.1, projLog before.length z.2.1)) <$>
        (simulateQ (corrImpl alg n (before ++ (pk, sk) :: after) (some before.length)) oa).run
          st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, simulateQ_spec_query,
      StateT.run_bind]
    rcases t with t | ⟨j, m⟩ | j
    · rw [implC_inl, runWithSigningOracle_liftM_bind, corrImpl_inl, map_bind, bind_assoc,
        map_bind]
      refine bind_congr fun u => ?_
      rw [pure_bind]
      exact ih u st
    · have ho := others_getElem? before after pk sk j
      rw [implC_sign, corrImpl_sign, bind_assoc, map_bind]
      by_cases hj : j = before.length
      · subst hj
        rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at ho
        have hk : (before ++ (pk, sk) :: after)[before.length]? = some (pk, sk) := by simp
        simp only [signR_apply, ho, bind_map_left,
          muAlg_sign_of_getElem?_eq_some alg n [] _ _ m pk sk hk, pure_bind]
        rw [runWithSigningOracle_signingQuery_bind, map_bind]
        apply bind_congr
        intro σ
        rw [← ih (some σ)]
        simp only [Functor.map_map]
        congr 1
        funext z
        simp [projLog]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)] at ho
        cases hkj : (before ++ (pk, sk) :: after)[j]? with
        | none =>
          rw [hkj, Option.map_none] at ho
          simp only [signR_apply, ho, pure_bind,
            muAlg_sign_of_getElem?_eq_none alg n [] _ j m hkj]
          rw [← ih none]
          congr 1
          funext z
          simp [projLog]
        | some kp =>
          obtain ⟨pk', sk'⟩ := kp
          rw [hkj, Option.map_some] at ho
          simp only [signR_apply, ho, runWithSigningOracle_liftM_bind, bind_map_left,
            muAlg_sign_of_getElem?_eq_some alg n [] _ j m pk' sk' hkj, map_bind, pure_bind]
          apply bind_congr
          intro σ
          rw [← ih (some σ)]
          congr 1
          funext z
          simp [projLog, hj]
    · have ho := others_getElem? before after pk sk j
      rw [implC_corr, corrImpl_corr, pure_bind, corruptR_apply, pure_bind]
      by_cases hj : j = before.length
      · subst hj
        rw [ite_eq_left_of_eq_true _ _ (eq_self _)] at ho
        simp only [ho, ↓reduceIte]
        exact ih none (st.1, st.2 ++ [before.length])
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)] at ho
        have hne : ¬some before.length = some j := fun h => hj (Option.some_inj.mp h).symm
        cases hkj : (before ++ (pk, sk) :: after)[j]? with
        | none =>
          simp only [ho, hkj, Option.map_none, hne, ↓reduceIte]
          exact ih none (st.1, st.2 ++ [j])
        | some kp =>
          simp only [ho, hkj, Option.map_some, hne, ↓reduceIte]
          exact ih (some kp.2) (st.1, st.2 ++ [j])

/-! ## Identical until the challenge user is corrupted -/

/-- A corrupted user stays corrupted. -/
theorem corrImpl_preservesInv (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (keys : List (PK × SK)) (hide : Option ℕ) (i : ℕ) :
    (corrImpl alg n keys hide).PreservesInv fun s : CState M S => i ∈ s.2 := by
  rintro (t | im | j) s hs z hz
  · simp only [corrImpl_inl, mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hs
  · simp only [corrImpl_sign, mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hs
  · simp only [corrImpl_corr, mem_support_pure_iff] at hz
    subst hz
    simp [hs]

/-- Hiding user `i`'s corruption changes no step that leaves user `i` uncorrupted. -/
theorem corrImpl_agreeUntilBad (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (keys : List (PK × SK)) (i : ℕ) :
    QueryImpl.AgreeUntilBad (corrImpl alg n keys none) (corrImpl alg n keys (some i))
      fun s : CState M S => i ∈ s.2 := by
  rintro (t | im | j) s hs q
  · rw [corrImpl_inl, corrImpl_inl]
  · rw [corrImpl_sign, corrImpl_sign]
  · rw [corrImpl_corr, corrImpl_corr]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Ne.symm hj]

/-- **Identical until user `i` is corrupted.** A continuation that gives a win probability zero
once user `i` is corrupted has the same probability after the game and after the game with user
`i`'s corruption hidden. -/
theorem prEvent_hide (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (keys : List (PK × SK))
    (i : ℕ) {α β : Type} (oa : OracleComp (corrSpec M S SK) α)
    (g : α × CState M S → ProbComp β) (P : β → Prop)
    (hg : ∀ z, i ∈ z.2.2 → Pr{let b ← g z}[P b] = 0) :
    Pr{let b ← (simulateQ (corrImpl alg n keys none) oa).run ([], []) >>= g}[P b] =
      Pr{let b ← (simulateQ (corrImpl alg n keys (some i)) oa).run ([], []) >>= g}[P b] := by
  let : MeasurableSpace (α × CState M S) := ⊤
  let G : Set (α × CState M S) := {z | ¬i ∈ z.2.2}
  have hrestrict : 𝒟[(simulateQ (corrImpl alg n keys none) oa).run ([], [])].restrict G =
      𝒟[(simulateQ (corrImpl alg n keys (some i)) oa).run ([], [])].restrict G := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    change 𝒟[_] {z | z ∈ A ∧ ¬i ∈ z.2.2} = 𝒟[_] {z | z ∈ A ∧ ¬i ∈ z.2.2}
    rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
    exact (corrImpl_agreeUntilBad alg n keys i).prEvent_simulateQ_run_and_not_bad_eq
      (corrImpl_preservesInv alg n keys none i) (corrImpl_preservesInv alg n keys (some i) i)
      oa ([], []) (· ∈ A)
  have hind (z : α × CState M S) :
      Pr{let b ← g z}[P b] = G.indicator (fun z => Pr{let b ← g z}[P b]) z := by
    by_cases hz : i ∈ z.2.2
    · rw [Set.indicator_of_notMem (by simpa [G] using hz), hg z hz]
    · rw [Set.indicator_of_mem (by simpa [G] using hz)]
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete,
    lintegral_congr hind, lintegral_congr hind, lintegral_indicator MeasurableSet.of_discrete,
    lintegral_indicator MeasurableSet.of_discrete, hrestrict]

/-! ## The guessing bound -/

open scoped Classical in
/-- The single-user experiment of `reduceC alg n i fallback adv`, written as a run of the game
with user `i`'s corruption hidden, on the key list `before ++ (pk, sk) :: after`. -/
theorem experiment_reduceC (alg : SignatureAlg ProbComp M PK SK S) (n i : ℕ) (fallback : S)
    (adv : CorrAdversary alg n) :
    strongUnforgeableExperiment (reduceC alg n i fallback adv) = do
      let (pk, sk) ← alg.keygen
      let before ← genKeys alg i
      let after ← genKeys alg (n - 1 - i)
      let z ← (simulateQ (corrImpl alg n (before ++ (pk, sk) :: after) (some before.length))
        (adv.main (before.map Prod.fst ++ pk :: after.map Prod.fst))).run ([], [])
      let v ← alg.verify pk z.1.1.2 (z.1.2.getD fallback)
      return (!signingLogContains (projLog before.length z.2.1) z.1.1.2
        (z.1.2.getD fallback) && v) := by
  simp only [strongUnforgeableExperiment, reduceC]
  congr 1
  funext x
  obtain ⟨pk, sk⟩ := x
  simp only [runWithSigningOracle_liftM_bind, bind_assoc]
  congr 1
  funext before
  congr 1
  funext after
  have h := run_implC alg n before after pk sk
    (adv.main (before.map Prod.fst ++ pk :: after.map Prod.fst)) ([], [])
  have h0 : projLog before.length ([] : QueryLog (ℕ × M →ₒ Option S)) = [] := rfl
  rw [h0] at h
  simp only [List.nil_append, Prod.mk.eta, id_map'] at h
  rw [bind_pure_comp, runWithSigningOracle_map, h]
  simp

open scoped Classical in
/-- The game's win splits over the forged user. -/
theorem corr_le_sum (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (adv : CorrAdversary alg n) :
    corrAdvantage alg n adv ≤
      ∑ i ∈ Finset.range n, Pr{let x ← genKeys alg n >>= corrBody alg n none adv}[
        x.1 = i ∧ x.2 = true] := by
  refine le_trans ?_ (prEvent_exists_finset_le _ _ _)
  apply prEvent_mono_of_support
  intro x hx hw
  refine ⟨x.1, ?_, rfl, hw⟩
  simp only [mem_support_bind_iff, corrBody, mem_support_pure_iff] at hx
  obtain ⟨keys, hkeys, z, -, v, hv, rfl⟩ := hx
  have hlen : (keys.map Prod.fst).length = n := by
    simp [length_of_mem_support_genKeys alg n keys hkeys]
  cases v with
  | false => simp at hw
  | true => exact Finset.mem_range.mpr (lt_of_mem_support_verify alg n _ hlen _ _ hv)

open scoped Classical in
/-- Forgeries under user `i`, uncorrupted, are forgeries of the reduction for user `i`. -/
theorem pr_user_corr_le (alg : SignatureAlg ProbComp M PK SK S) (n i : ℕ) (hi : i < n)
    (fallback : S) (adv : CorrAdversary alg n) :
    Pr{let x ← genKeys alg n >>= corrBody alg n none adv}[x.1 = i ∧ x.2 = true] ≤
      Pr{let b ← strongUnforgeableExperiment (reduceC alg n i fallback adv)}[b = true] := by
  have hn : n = i + 1 + (n - 1 - i) := by omega
  have hsplit : genKeys alg n = (genKeys alg i >>= fun before => alg.keygen >>= fun kp =>
      genKeys alg (n - 1 - i) >>= fun after => pure (before ++ kp :: after)) := by
    conv_lhs => rw [hn]
    exact genKeys_split alg (n - 1 - i) i
  calc Pr{let x ← genKeys alg n >>= corrBody alg n none adv}[x.1 = i ∧ x.2 = true]
      = Pr{let x ← genKeys alg i >>= fun before => alg.keygen >>= fun kp =>
          genKeys alg (n - 1 - i) >>= fun after =>
            corrBody alg n none adv (before ++ kp :: after)}[x.1 = i ∧ x.2 = true] := by
        rw [hsplit]
        simp only [bind_assoc, pure_bind]
    _ = Pr{let x ← alg.keygen >>= fun kp => genKeys alg i >>= fun before =>
          genKeys alg (n - 1 - i) >>= fun after =>
            corrBody alg n none adv (before ++ kp :: after)}[x.1 = i ∧ x.2 = true] :=
        pr_swap _ _ _ _
    _ ≤ _ := by
        rw [experiment_reduceC]
        apply prEvent_bind_mono_of_forall_le
        rintro ⟨pk, sk⟩
        apply prEvent_bind_mono_of_forall_le_of_support
        intro before hb
        have hbl := length_of_mem_support_genKeys alg i before hb
        subst hbl
        apply prEvent_bind_mono_of_forall_le
        intro after
        have hmap : (before ++ (pk, sk) :: after).map Prod.fst =
            before.map Prod.fst ++ pk :: after.map Prod.fst := by simp
        simp only [corrBody, hmap]
        rw [prEvent_hide alg n _ before.length]
        swap
        · intro z hz
          apply prEvent_eq_zero_of_forall_mem_support
          rintro x hx ⟨h1, h2⟩
          simp only [mem_support_bind_iff, mem_support_pure_iff] at hx
          obtain ⟨v, -, rfl⟩ := hx
          simp only at h1 h2
          rw [h1] at h2
          simp [hz] at h2
        apply prEvent_bind_mono_of_forall_le
        rintro ⟨⟨⟨j, m⟩, s⟩, log, corr⟩
        by_cases hj : j = before.length
        · subst hj
          have hpk : (before.map Prod.fst ++ pk :: after.map Prod.fst)[before.length]? =
              some pk := by
            rw [List.getElem?_append_right (by simp)]
            simp
          cases s with
          | none => simp [muAlg]
          | some σ =>
            simp only [muAlg, hpk, Option.getD_some]
            apply prEvent_bind_mono_of_forall_le
            intro v
            simp only [signingLogContains]
            by_cases h1 : (⟨(before.length, m), some σ⟩ : (_ : ℕ × M) × Option S) ∈ log
            · cases v <;> simp [h1]
            · have h2 : (⟨m, σ⟩ : (_ : M) × S) ∉ projLog before.length log :=
                fun h => h1 (mem_of_mem_projLog _ log m σ h)
              cases v
              · simp [h1, h2]
              · simp [h1, h2]
                split <;> simp
        · simp [hj]

open scoped Classical in
/-- **Multi-user SUF-CMA with adaptive corruptions** (standard model, any scheme `alg`, `n` keys,
adaptive signing and corruption queries). For every forger against `n` users that may corrupt any
of them adaptively, its advantage is at most the sum over users `i < n` of the single-user SUF-CMA
advantage of `reduceC alg n i fallback adv`. Each reduction makes at most as many signing queries
as `adv` (`reduceC_queryBound`). -/
theorem mu_corr_suf_le_sum (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (fallback : S)
    (adv : CorrAdversary alg n) :
    corrAdvantage alg n adv ≤
      ∑ i ∈ Finset.range n, strongUnforgeableAdvantage ProbCompRuntime.probComp
        (reduceC alg n i fallback adv) := by
  have key := (corr_le_sum alg n adv).trans
    (Finset.sum_le_sum fun i hi => pr_user_corr_le alg n i (Finset.mem_range.mp hi) fallback adv)
  simpa only [strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    prEvent_eq_evalDist_of_discrete, Set.ofPred_eq_eq_singleton] using key

/-- Whether a query of the game is a signing query. -/
@[expose] def isSign {M : Type} : ℕ ⊕ (ℕ × M) ⊕ ℕ → Bool
  | .inr (.inl _) => true
  | _ => false

/-- **Query budget of `reduceC`**: if the forger makes at most `qs` signing queries on every list
of public keys, the reduction for user `i` makes at most `qs` signing queries. -/
theorem reduceC_queryBound (alg : SignatureAlg ProbComp M PK SK S) (n i : ℕ) (fallback : S)
    (adv : CorrAdversary alg n) (qs : ℕ)
    (h : ∀ pks, IsQueryBoundP (adv.main pks) (fun t => isSign t = true) qs) (pk : PK) :
    IsQueryBoundP ((reduceC alg n i fallback adv).main pk) (fun t => t.isRight = true) qs := by
  simp only [reduceC]
  rw [show qs = 0 + (0 + (qs + 0)) by simp]
  refine isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) fun before _ => ?_
  refine isQueryBoundP_bind (isQueryBoundP_liftM_isRight _) fun after _ => ?_
  refine isQueryBoundP_bind ?_ fun _ _ => isQueryBoundP_pure _ _ _
  apply (h _).simulateQ_of_step
  · rintro (t | ⟨j, m⟩ | j) ht
    · simp [isSign] at ht
    · rw [implC_sign, signR_apply]
      split
      · exact (isQueryBoundP_liftM_isRight _).mono (by omega)
      · simp
      · simp
    · simp [isSign] at ht
  · rintro (t | im | j) ht
    · rw [implC_inl]
      exact isQueryBoundP_liftM_isRight _
    · simp [isSign] at ht
    · rw [implC_corr, corruptR_apply]
      simp

end SignatureAlg.MultiUser
