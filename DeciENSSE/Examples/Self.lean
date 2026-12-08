import DeciENSSE.Examples.Fixtures
import DeciENSSE.Examples.Words

/-! # Examples with nonempty self-admittance

Concrete instances with nonempty `selfAdmit` exercising self-events, pre-hole completion, periodic
pumping, and mortal holes.

## Main declarations

- `SelfGuardExamples`: pending and blocking self-events.
- `NonMortalExamples`: completions of pending self-events and non-mortal short bounds.
- `PumpExamples`: periodic pumping examples with nonempty `admit` and `selfAdmit`.
- `SelfGuardMortalExamples`: mortal holes with target self-events.
- `BoundExamples`: empty-alphabet instance with nonempty `selfAdmit`.
-/

namespace DeciENSSE.Core.Words

namespace SelfGuardExamples

open TwoWordInstance

/-- The one-letter target `[false]` has a self-event at `(0, 1)`. -/
theorem pending_event : pending.SelfEvent [false] 0 1 := by decide +kernel

/-- Removing `selfAdmit` turns `([false], [false])` into a hole of `pending`. -/
theorem pending_underlying_hole : { pending with selfAdmit := ∅ }.IsHole [false] [false] := by
  decide +kernel

/-- The self-event at `(0, 1)` blocks `([false], [false])` from being a hole of `pending`. -/
theorem pending_blocked : ¬ pending.IsHole [false] [false] := by decide +kernel

/-- Appending `true` breaks the pending self-event of `[false]`. -/
theorem pending_breaks : pending.CompletesSelf [false] [true] := by
  rintro i j ⟨hij, ⟨_, hj, _⟩, _, _⟩
  have hj : j ≤ 1 := hj
  obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
  simp [Keeps, overhang]

/-- State `2` is a sink of `singletonHead`. -/
theorem singletonHead_sink (w : Word Bool) : singletonHead.runFrom 2 w = 2 := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simpa [LDFA.runFrom, singletonHead] using ih

/-- `singletonHead` reaches state `1` if and only if the word is `[false]`. -/
theorem singletonHead_accept (w : Word Bool) : singletonHead.run w = 1 ↔ w = [false] := by
  cases w with
  | nil => decide +kernel
  | cons c w =>
    cases w with
    | nil => cases c <;> decide +kernel
    | cons d w =>
      have he : singletonHead.run (c :: d :: w) = singletonHead.runFrom 2 w := by
        cases c <;> cases d <;> rfl
      rw [he, singletonHead_sink]
      simp

/-- `uniqueBlocked` satisfies `ForcedHeads`. -/
theorem uniqueBlocked_forcedHeads : uniqueBlocked.ForcedHeads := by
  intro p q hp _ γ hγ i hi
  have hq : q = 1 := (Prod.mk.inj (Finset.mem_singleton.mp hp)).2
  have hn := (singletonHead_accept γ).mp (hγ.trans hq)
  subst γ
  have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
  subst hi0
  decide +kernel

/-- Removing `selfAdmit` leaves `uniqueBlocked` with the unique hole `([], [false])`. -/
theorem uniqueBlocked_hole_iff (u t : Word Bool) :
    { uniqueBlocked with selfAdmit := ∅ }.IsHole u t ↔ u = [] ∧ t = [false] := by
  constructor
  · intro h
    have hu : u = [] := by
      have hs := uniqueBlocked.safeFrom_end h.safe
      have hz : CoreExamples.emptyHeadDFA.run u = 0 := by
        change CoreExamples.emptyHeadDFA.run u ∉ ({1} : Finset (Fin 2)) at hs
        have hne : CoreExamples.emptyHeadDFA.run u ≠ 1 := by simpa using hs
        have hb := (CoreExamples.emptyHeadDFA.run u).isLt
        apply Fin.ext
        omega
      exact (CoreExamples.emptyHead_run_eq_zero u).mp hz
    subst u
    obtain ⟨s, hs, e, he, ha, hg⟩ := h.hasHead
    have hdrop : t.drop e = [] := by simpa using ha.drop_eq.symm
    have hle : t.length ≤ e := by
      have hl := congrArg List.length hdrop
      simp only [List.length_drop, List.length_nil] at hl
      omega
    have hq : singletonHead.run (t.take e) = 1 :=
      (Prod.mk.inj (Finset.mem_singleton.mp hg)).2
    rw [List.take_of_length_le hle] at hq
    exact ⟨rfl, (singletonHead_accept t).mp hq⟩
  · rintro ⟨rfl, rfl⟩
    decide +kernel

/-- The strict self-event on `[false]` eliminates the unique hole of `uniqueBlocked`. -/
theorem uniqueBlocked_no_hole : ¬ uniqueBlocked.HasHole := by
  rintro ⟨u, t, hs, hj, he, ⟨s, hs', e, he', hh⟩, hn⟩
  obtain ⟨rfl, rfl⟩ := (uniqueBlocked_hole_iff u t).mp
    ⟨hs, hj, fun s hs e he' h => he s hs e he' ⟨h.cross, h.le_firstRej, h.admitted⟩,
      ⟨s, hs', e, he', hh.aligned, hh.head⟩,
      fun _ _ _ _ h => (Finset.notMem_empty _ h.admitted).elim⟩
  exact (by decide +kernel : ¬ uniqueBlocked.NoSelfEvent [false]) hn

/-- `uniqueBlocked` satisfies `ForcedHeads` and has a hole without `selfAdmit`, yet its self-event
at `(0, 1)` eliminates every hole. -/
theorem uniqueBlocked_nonvacuous : uniqueBlocked.ForcedHeads ∧
    { uniqueBlocked with selfAdmit := ∅ }.HasHole ∧
    uniqueBlocked.SelfEvent [false] 0 1 ∧ ¬ uniqueBlocked.HasHole :=
  ⟨uniqueBlocked_forcedHeads, ⟨[], [false], by decide +kernel⟩,
    by decide +kernel, uniqueBlocked_no_hole⟩

end SelfGuardExamples

namespace NonMortalExamples

open SelfGuardExamples

/-- Branching completion resolves the pending self-event of `pending` within length `780`. -/
theorem branching_nonvacuous :
    pending.ForcedHeads ∧ pending.IsPreHole [false] [false] ∧ pending.SelfEvent [false] 0 1 ∧
      pending.Branching (pending.A.run [false]) ∧
      ∃ u t, pending.IsHole u t ∧ u.length + t.length ≤ 780 := by
  refine ⟨pending_forcedHeads, pending_preHole, pending_event, pending_branching, ?_⟩
  simpa [TwoWordInstance.preHoleBound] using
    pending.exists_short_hole_of_branching pending_preHole pending_branching

/-- `preHole_complete` turns `([false], [false])` into the hole `([false, true], [false, true])`. -/
theorem pending_completion : pending.IsHole [false, true] [false, true] := by
  apply pending.preHole_complete pending_preHole (θ := [true])
  · refine ⟨by decide +kernel, ?_⟩
    intro s e he
    exact (Finset.notMem_empty _ he.admitted).elim
  · exact pending_breaks

/-- A thin ray with nonempty stem exercises `exists_short_hole_of_aperiodic` within length `294`. -/
theorem aperiodic_nonvacuous :
    aperiodicInstance.ForcedHeads ∧ aperiodicInstance.NonMortalCase ∧
      ∃ u t, aperiodicInstance.IsHole u t ∧ u.length + t.length ≤ 294 := by
  obtain ⟨hfh, hp, hthin, hl, hn⟩ := aperiodic_trigger
  have hfree := aperiodicInstance.aperiodic_survivorFree hp hn
  have hself := aperiodicInstance.aperiodic_selfSurvivorFree (t := []) hn
  refine ⟨hfh, ⟨[], [], hp, Or.inr ⟨hthin, _, aperiodicInstance.isRay_safe hl, hfree, hself⟩⟩, ?_⟩
  simpa [TwoWordInstance.preHoleBound] using
    aperiodicInstance.exists_short_hole_of_aperiodic hp hl hn

/-- `three_cases` accepts the mortal instance `CoreExamples.ternaryMortal`. -/
theorem mortal_nonvacuous :
    CoreExamples.ternaryMortal.ForcedHeads ∧ CoreExamples.ternaryMortal.HasMortalHole ∧
      CoreExamples.ternaryMortal.HasHole := by
  obtain ⟨hf, hm⟩ := CoreExamples.mortal_hypotheses
  exact ⟨hf, hm, (CoreExamples.ternaryMortal.three_cases hf).mpr (Or.inr hm)⟩

/-- `ternaryPending` combines branching with a blocking self-event at `([1], [1])`. -/
theorem ternary_pending_hypotheses :
    ternaryPending.ForcedHeads ∧ ternaryPending.IsPreHole [1] [1] ∧
      ternaryPending.SelfEvent [1] 0 1 ∧ ¬ ternaryPending.IsHole [1] [1] ∧
      ternaryPending.Branching (ternaryPending.A.run [1]) ∧
      ¬ (ternaryPending.A.step 0 0 ∉ ternaryPending.bad ∧
         ternaryPending.A.step 0 1 ∉ ternaryPending.bad) :=
  ⟨ternaryPending_forcedHeads, by decide +kernel, by decide +kernel,
    by decide +kernel, CoreExamples.ternary_branching, by decide +kernel⟩

/-- `exists_breaker` yields safe offset breakers of length at most `M + 6` for `ternaryPending`. -/
theorem ternary_breakerM (M : ℕ) :
    ∃ θ : Word (Fin 3), ternaryPending.SafeFrom 0 θ ∧ θ.length ≤ M + 6 ∧
      ∀ o : Word (Fin 3), o ≠ [] → o.length ≤ M → ¬ θ.IsPrefix (o ++ θ) := by
  simpa only [Fintype.card_fin] using
    ternaryPending.exists_breaker CoreExamples.ternary_branching M

/-- Branching completion yields a short hole of length at most `780` for `ternaryPending`. -/
theorem ternary_exists_short_hole :
    ∃ u t, ternaryPending.IsHole u t ∧ u.length + t.length ≤ 780 := by
  simpa [TwoWordInstance.preHoleBound] using ternaryPending.exists_short_hole_of_branching
    (u := [1]) (t := [1]) (by decide +kernel) CoreExamples.ternary_branching

end NonMortalExamples

namespace PumpExamples

open TwoWordInstance

/-- `SelfGuardExamples.pending` satisfies `PumpInvariant` on `([false], [false])` with constant
`true` continuation. -/
theorem pending_pumpInvariant :
    SelfGuardExamples.pending.PumpInvariant (fun _ => true) [false] [false] := by
  apply (SelfGuardExamples.pending.pumpInvariant_iff _ _ _).mpr
  refine ⟨SelfGuardExamples.pending_preHole, ?_, ?_⟩
  · intro s e he
    simpa [SelfGuardExamples.pending] using he.admitted
  · apply (SelfGuardExamples.pending.selfSurvivorFree_iff
      SelfGuardExamples.pending_preHole.firstRej_end).mpr
    intro i j hij hj heq
    have hi : i = 0 := by simp only [List.length_singleton] at hj; omega
    have hj' : j = 1 := by simp only [List.length_singleton] at hj; omega
    subst i j
    have h := congrFun heq 0
    simp [prepend] at h

/-- Arbitrarily long inputs of `periodicGuardInstance` shorten strictly below
`pumpCapacity 3 1 1 2 = 29`. -/
theorem periodicGuard_long_short (k : ℕ) :
    ∃ u t, NonMortalExamples.periodicGuardInstance.IsPreHole u t ∧
      NonMortalExamples.periodicGuardInstance.A.run u = 1 ∧
      NonMortalExamples.periodicGuardInstance.SurvivorFree u t (fun _ => false) ∧
      NonMortalExamples.periodicGuardInstance.SelfSurvivorFree t (fun _ => false) ∧
      u.length < 29 ∧ t.length < 29 := by
  let I := NonMortalExamples.periodicGuardInstance
  obtain ⟨hph, hsf, hself⟩ :=
    (I.pumpInvariant_iff _ _ _).mp (NonMortalExamples.periodicGuard_long k)
  have hrun : I.A.run (true :: List.replicate k false) = 1 := by
    have h := NonMortalExamples.periodicGuard_atCut k (k + 1) (by omega)
    rwa [LDFA.atCut, List.take_of_length_le (by simp)] at h
  obtain ⟨u, t, hph', hsf', hself', hrun', hu, ht⟩ :=
    I.pump NonMortalExamples.leastPeriod_nonempty hph hsf hself
  have hK : pumpBound 3 1 1 2 1 ≤ 29 := pumpBound_le_capacity (a := 3) (by decide)
  exact ⟨u, t, hph', hrun'.trans hrun, hsf', hself',
    (by simpa only [Fintype.card_fin] using hu : u.length < pumpBound 3 1 1 2 1).trans_le hK,
    (by simpa only [Fintype.card_fin] using ht : t.length < pumpBound 3 1 1 2 1).trans_le hK⟩

/-- Arbitrarily long ternary inputs shorten strictly below `pumpBound 3 1 1 2 1 = 21`. -/
theorem ternaryPump_long_short (k : ℕ) :
    ∃ u t, NonMortalExamples.ternaryPumpInstance.IsPreHole u t ∧
      NonMortalExamples.ternaryPumpInstance.A.run u = 1 ∧
      NonMortalExamples.ternaryPumpInstance.SurvivorFree u t (fun _ => 1) ∧
      NonMortalExamples.ternaryPumpInstance.SelfSurvivorFree t (fun _ => 1) ∧
      u.length < 21 ∧ t.length < 21 := by
  let I := NonMortalExamples.ternaryPumpInstance
  have hp : LeastStreamPeriod (fun _ => (1 : Fin 3)) 1 :=
    ⟨by decide, fun _ => rfl, fun _ hq _ => hq⟩
  obtain ⟨u, t, hg, hrun, hu, ht⟩ :=
    I.exists_short_pumpInvariant hp (NonMortalExamples.ternaryPump_long k)
  obtain ⟨hph, hsf, hself⟩ := (I.pumpInvariant_iff _ _ _).mp hg
  have hend : I.A.run (2 :: List.replicate k 1) = 1 := by
    have h := NonMortalExamples.ternaryPump_atCut k (k + 1) (by omega)
    rwa [LDFA.atCut, List.take_of_length_le (by simp)] at h
  exact ⟨u, t, hph, hrun.trans hend, hsf, hself,
    by simpa [I, pumpBound] using hu, by simpa [I, pumpBound] using ht⟩

end PumpExamples

namespace SelfGuardMortalExamples

/-- `MortalExamples.small` equipped with nonempty `selfAdmit = {(1, 0)}`, which does not fire on
the target `[true]` (whose strict pair of `B`-states is `(0, 1)`). -/
def small : TwoWordInstance Bool (Fin 4) (Fin 2) (Fin 2) (Fin 2) :=
  { MortalExamples.small with selfAdmit := {(1, 0)} }

/-- `small.selfAdmit` is nonempty. -/
theorem small_selfAdmit_nonempty : small.selfAdmit.Nonempty := by decide +kernel

/-- The target `[true]` has no self-event in `small`. -/
theorem small_noSelf : small.NoSelfEvent [true] := by decide +kernel

/-- `([false, true], [true])` remains a mortal hole of `small`. -/
theorem mortal_01_1 : small.IsMortalHole [false, true] [true] := by decide +kernel

/-- `small` satisfies `ForcedHeads`. -/
theorem small_forcedHeads : small.ForcedHeads := by
  intro p q hp _ γ hγ i hi
  have hq : q = 0 := (Prod.mk.inj (Finset.mem_singleton.mp hp)).2
  have hn := (CoreExamples.emptyHead_run_eq_zero γ).mp (hγ.trans hq)
  simp [hn] at hi

/-- `small` satisfies `ForcedHeads` and `HasMortalHole`. -/
theorem small_hypotheses : small.ForcedHeads ∧ small.HasMortalHole :=
  ⟨small_forcedHeads, _, _, mortal_01_1⟩

/-- Changing `selfAdmit` to `{(0, 1)}` blocks the mortal hole at `firstRej [true] = some 1`. -/
def blocked : TwoWordInstance Bool (Fin 4) (Fin 2) (Fin 2) (Fin 2) :=
  { MortalExamples.small with selfAdmit := {(0, 1)} }

/-- `blocked` fires a self-event at `(0, 1)` and eliminates the mortal hole. -/
theorem blocked_at_first_rejection :
    blocked.firstRej [true] = some 1 ∧ blocked.SelfEvent [true] 0 1 ∧
      ¬ blocked.IsMortalHole [false, true] [true] := by decide +kernel

/-- Ternary counterpart of `small` with nonempty `selfAdmit = {(1, 0)}`. -/
def ternarySmall : TwoWordInstance (Fin 3) (Fin 4) (Fin 2) (Fin 2) (Fin 2) :=
  { MortalExamples.ternarySmall with selfAdmit := {(1, 0)} }

/-- `([0, 2], [2])` is a mortal hole of `ternarySmall`. -/
theorem ternary_mortal : ternarySmall.IsMortalHole [0, 2] [2] := by decide +kernel

/-- `ternarySmall` satisfies `selfAdmit.Nonempty`, `ForcedHeads`, and `HasMortalHole`. -/
theorem ternary_hypotheses : ternarySmall.selfAdmit.Nonempty ∧
    ternarySmall.ForcedHeads ∧ ternarySmall.HasMortalHole := by
  refine ⟨by decide +kernel, ?_, _, _, ternary_mortal⟩
  intro p q hp _ γ hγ i hi
  have hq : q = 0 := (Prod.mk.inj (Finset.mem_singleton.mp hp)).2
  have hn := (CoreExamples.emptyHead_run_eq_zero γ).mp (hγ.trans hq)
  simp [hn] at hi

/-- Ternary counterpart of `blocked`, firing a self-event at `firstRej [2] = some 1`. -/
def ternaryBlocked : TwoWordInstance (Fin 3) (Fin 4) (Fin 2) (Fin 2) (Fin 2) :=
  { MortalExamples.ternarySmall with selfAdmit := {(0, 1)} }

/-- `ternaryBlocked` fires a self-event at `(0, 1)` and eliminates the mortal hole. -/
theorem ternary_blocked : ternaryBlocked.firstRej [2] = some 1 ∧
    ternaryBlocked.SelfEvent [2] 0 1 ∧
    ¬ ternaryBlocked.IsMortalHole [0, 2] [2] := by
  decide +kernel

end SelfGuardMortalExamples

namespace BoundExamples

/-- Empty-alphabet instance with nonempty `selfAdmit` satisfying `ForcedHeads` and `IsHole [] []`.
-/
theorem emptyInstance_hypotheses : emptyInstance.ForcedHeads ∧ emptyInstance.IsHole [] [] :=
  ⟨CoreExamples.smallInstance_forcedHeads CoreExamples.oneDFA ∅, by decide +kernel⟩

end BoundExamples

end DeciENSSE.Core.Words
