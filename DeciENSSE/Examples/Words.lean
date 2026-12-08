import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import DeciENSSE.Examples.Fixtures
import DeciENSSE.Core.Words.Bound
import DeciENSSE.Core.Words.Periodic

/-! # Two-word examples

Concrete instances exercising holes, periodic continuations, pumping invariants, and bounded
searches.

## Main declarations

- `NonMortalExamples.periodicGuard_long`, `NonMortalExamples.ternaryPump_long`: arbitrarily long
  inputs satisfying `PumpInvariant`.
- `MortalExamples.small`, `MortalExamples.ternarySmall`: mortal-hole fixtures.
- `BoundExamples.empty_hypotheses`: empty-alphabet hole hypotheses.
-/

namespace DeciENSSE.Core.Words

namespace NonMortalExamples

open CoreExamples

/-- Concrete safe breaker: follow the `1`-loop three times, then depart along `2`. -/
theorem ternary_breaker_word :
    ternaryBranch.SafeFrom 0 [1, 1, 1, 2] ∧
      ([1, 1, 1, 2] : Word (Fin 3)).length ≤ 7 ∧
      ∀ s e, TwoWordInstance.Cross ([1] : Word (Fin 3)) [] s e →
        ¬ TwoWordInstance.Aligned ([1] : Word (Fin 3)) [] s e →
        ¬ TwoWordInstance.Keeps ([1] : Word (Fin 3)) [] s e [1, 1, 1, 2] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro s e hc ha
  have hs : s ≤ 1 := hc.left_le
  have he : e = 0 := by have hle := hc.right_le; simp only [List.length_nil] at hle; omega
  subst e
  interval_cases s
  · unfold TwoWordInstance.Keeps TwoWordInstance.overhang
    decide +kernel
  · exact (ha (by decide +kernel)).elim

/-- `([1], [])` has a non-aligned cross comparison at `(0, 0)`. -/
theorem ternary_cross :
    TwoWordInstance.Cross ([1] : Word (Fin 3)) [] 0 0 ∧
      ¬ TwoWordInstance.Aligned ([1] : Word (Fin 3)) [] 0 0 := by
  decide +kernel

/-- Departure along letter `2` breaks periodicity of `periodicStream [1]`. -/
theorem ternary_departure :
    ¬ IsStreamPrefix ([1, 1, 1, 2] : Word (Fin 3))
      (periodicStream [1] (List.cons_ne_nil _ _)) :=
  periodic_departure_breaks (o := [1]) (l := [1])
    (by decide +kernel) (by decide +kernel) [] 3 (by decide +kernel)
    2 (by decide +kernel)

/-- Safe `false`-loop with `true` entering an unsafe sink. -/
def thinDFA : LDFA Bool (Fin 2) := ⟨0, fun q c => if q = 0 ∧ c = false then 0 else 1⟩

/-- Two-state thin instance with a `false`-loop and an unsafe sink. -/
def thinInstance : TwoWordInstance Bool (Fin 2) (Fin 1) (Fin 1) (Fin 2) :=
  smallInstance thinDFA {1}

/-- State `0` of `thinInstance` is thin. -/
theorem thin_state : thinInstance.Thin 0 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro hm
    apply hm.2
    refine ⟨{0}, by simp, ?_⟩
    intro r hr
    have hr' : r = 0 := Finset.mem_singleton.mp hr
    subst r
    exact ⟨by decide, false, by decide⟩
  · rintro ⟨_, r, _, _, a, b, hab, ha, hb⟩
    have hletter (c : Bool) (hc : thinInstance.A.step r c ∉ thinInstance.bad) : c = false := by
      cases c with
      | false => rfl
      | true => simp [thinInstance, smallInstance, thinDFA] at hc
    exact hab ((hletter a ha).trans (hletter b hb).symm)

/-- `([], [])` is a pre-hole of `thinInstance`. -/
theorem thin_preHole : thinInstance.IsPreHole [] [] := by decide +kernel

/-- The constant-`false` stream is a safe ray from state `0` of `thinInstance`. -/
theorem thin_isRay : thinInstance.IsRay 0 (periodicStream [false] (List.cons_ne_nil _ _)) := by
  refine ⟨[], [false], by decide, by decide, by decide, rfl, ?_⟩
  simp

/-- The constant-`false` continuation is survivor-free on `([], [])`. -/
theorem thin_survivorFree :
    thinInstance.SurvivorFree [] [] (periodicStream [false] (List.cons_ne_nil _ _)) := by
  intro s e he
  exact (Finset.notMem_empty _ he.admitted).elim

/-- With empty `selfAdmit`, every continuation is self-survivor-free. -/
theorem thin_selfSurvivorFree (t : Word Bool) (ξ : ℕ → Bool) :
    thinInstance.SelfSurvivorFree t ξ := by
  intro i j he
  exact (Finset.notMem_empty _ he.admitted).elim

/-- `thinInstance` satisfies `ForcedHeads` and `NonMortalCase`. -/
theorem thin_case : thinInstance.ForcedHeads ∧ thinInstance.NonMortalCase := by
  refine ⟨smallInstance_forcedHeads _ _, [], [], thin_preHole, Or.inr ?_⟩
  exact ⟨thin_state, periodicStream [false] (List.cons_ne_nil _ _),
    thinInstance.isRay_safe thin_isRay, thin_survivorFree, thin_selfSurvivorFree _ _⟩

/-- With empty `admit`, the empty continuation completes `([], [])`. -/
theorem completes_nil : thinInstance.Completes [] [] [] := by
  refine ⟨by decide, ?_⟩
  intro s e he
  exact (Finset.notMem_empty _ he.admitted).elim

/-- The constant-`false` stream has least period `1`. -/
theorem leastPeriod_nonempty : LeastStreamPeriod (fun _ => false) 1 :=
  ⟨by decide, fun _ => rfl, fun _ hq _ => hq⟩

/-- Executable branching test on `ternaryBranch`. -/
theorem ternary_branching_decide :
    @decide _ (ternaryBranch.branchingDecidable 0) = true := by
  decide +kernel

/-- Single safe state over a unary alphabet. -/
def unaryInstance : TwoWordInstance (Fin 1) (Fin 1) (Fin 1) (Fin 1) (Fin 2) :=
  smallInstance oneDFA ∅

/-- State `0` of `unaryInstance` is thin. -/
theorem unary_thin : unaryInstance.Thin 0 :=
  @of_decide_eq_true _ (unaryInstance.thinDecidable 0) (by decide +kernel)

/-- Witness inhabiting the periodic thin branch of `NonMortalCase`. -/
theorem thin_periodic_trigger :
    thinInstance.Thin 0 ∧ thinInstance.IsRay 0 (periodicStream [false] (List.cons_ne_nil _ _)) ∧
    (∃ p, 0 < p ∧ StreamPeriod (periodicStream [false] (List.cons_ne_nil _ _)) p) ∧
    (∃ u t, thinInstance.IsPreHole u t ∧ thinInstance.A.run u = 0 ∧
      thinInstance.SurvivorFree u t (periodicStream [false] (List.cons_ne_nil _ _)) ∧
      thinInstance.SelfSurvivorFree t (periodicStream [false] (List.cons_ne_nil _ _))) :=
  ⟨thin_state, thin_isRay,
    ⟨1, by decide, periodicStream_period [false] (List.cons_ne_nil _ _)⟩,
    [], [], thin_preHole, rfl, thin_survivorFree, thin_selfSurvivorFree _ _⟩

/-- Ray completion of the thin periodic pre-hole yields a short hole. -/
theorem thin_periodic_hole : ∃ u t, thinInstance.IsHole u t ∧ u.length + t.length ≤ 8 := by
  simpa using thinInstance.exists_short_hole_of_isRay (K := 1) thin_preHole thin_isRay
    thin_survivorFree (thin_selfSurvivorFree _ _) (by simp) (by simp)

/-- Positive recognition example for `preHoleGraph`. -/
theorem thin_preHole_accepted : (thinInstance.preHoleGraph {0}).Accepts [] [] :=
  thinInstance.preHoleGraph_complete {0} thin_preHole (by decide)

/-- One transient `true` step followed by a `false`-loop; all other moves enter sink `2`. -/
def aperiodicDFA : LDFA Bool (Fin 3) :=
  ⟨0, fun q c => if (q = 0 ∧ c = true) ∨ (q = 1 ∧ c = false) then 1 else 2⟩

/-- Instance whose unique safe ray has stem `[true]` and periodic tail `[false]`. -/
def aperiodicInstance : TwoWordInstance Bool (Fin 3) (Fin 1) (Fin 1) (Fin 2) :=
  smallInstance aperiodicDFA {2}

/-- State `0` of `aperiodicInstance` is thin. -/
theorem aperiodic_thin : aperiodicInstance.Thin 0 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro h
    exact h.2 (by decide +kernel : aperiodicInstance.Viable 0)
  · rintro ⟨_, r, _, _, a, b, hab, ha, hb⟩
    fin_cases r <;> cases a <;> cases b <;>
      simp_all [aperiodicInstance, smallInstance, aperiodicDFA]

/-- `prepend [true] (periodicStream [false])` is a safe ray from state `0` of `aperiodicInstance`.
-/
theorem aperiodic_isRay :
    aperiodicInstance.IsRay 0 (prepend [true] (periodicStream [false] (List.cons_ne_nil _ _))) :=
  ⟨[true], [false], by decide, by decide, by decide, rfl, rfl⟩

/-- `prepend [true] (periodicStream [false])` is not purely periodic. -/
theorem aperiodic_no_period :
    ¬ ∃ p, 0 < p ∧
      StreamPeriod (prepend [true] (periodicStream [false] (List.cons_ne_nil _ _))) p := by
  rintro ⟨p, hp, h⟩
  have he := h 0
  simp [prepend, periodicStream, Nat.mod_one, show ¬ p < 1 by omega] at he

/-- Witness inhabiting the aperiodic thin branch with `ForcedHeads`. -/
theorem aperiodic_trigger :
    aperiodicInstance.ForcedHeads ∧ aperiodicInstance.IsPreHole [] [] ∧
      aperiodicInstance.Thin (aperiodicInstance.A.run []) ∧
      aperiodicInstance.IsRay (aperiodicInstance.A.run [])
        (prepend [true] (periodicStream [false] (List.cons_ne_nil _ _))) ∧
      ¬ ∃ p, 0 < p ∧
        StreamPeriod (prepend [true] (periodicStream [false] (List.cons_ne_nil _ _))) p :=
  ⟨smallInstance_forcedHeads _ _, by decide +kernel,
    aperiodic_thin, aperiodic_isRay, aperiodic_no_period⟩

/-- `preHoleGraph` accepts the ternary safe spine `[1, 2]` with empty target. -/
theorem ternary_preHole_accepted :
    (ternaryBranch.preHoleGraph {0}).Accepts [1, 2] [] :=
  ternaryBranch.preHoleGraph_complete {0} (by decide +kernel) (by decide +kernel)

/-- Unsafe spines, premature target rejection, and wrong spine endpoints are rejected. -/
theorem ternary_preHole_rejected :
    ¬ (ternaryBranch.preHoleGraph {0}).Accepts [0] [] ∧
    ¬ (ternaryBranch.preHoleGraph {0}).Accepts [] [1] ∧
    ¬ (ternaryBranch.preHoleGraph {1}).Accepts [1, 2] [] := by
  simp only [ternaryBranch.preHoleGraph_correct]
  decide +kernel

/-- Synchronous transition `stepBoth` preserves aligned flags on equal letters and clears them on
distinct letters when the newly reached state pairs are absent from `head` and `admit`. -/
theorem ternary_stepBoth_flags :
    let I := ternaryBranch
    let p := { I.preHoleNode [] [] .spineOnly with hasAdmit := true }
    (I.stepBoth p 1 1).hasHead = true ∧ (I.stepBoth p 1 1).hasAdmit = true ∧
    (I.stepBoth p 1 2).hasHead = false ∧ (I.stepBoth p 1 2).hasAdmit = false := by
  decide +kernel

/-- Ternary instance with exactly one safe outgoing letter (`1`) at state `0`. -/
def ternaryThinInstance : TwoWordInstance (Fin 3) (Fin 2) (Fin 1) (Fin 1) (Fin 2) :=
  smallInstance ⟨0, fun q c => if q = 0 ∧ c = 1 then 0 else 1⟩ {1}

/-- Ternary witness inhabiting the periodic thin branch with `ForcedHeads`. -/
theorem ternary_periodic_trigger :
    ternaryThinInstance.ForcedHeads ∧ ternaryThinInstance.Thin 0 ∧
    ternaryThinInstance.IsRay 0 (periodicStream [1] (List.cons_ne_nil _ _)) ∧
    (∃ p, 0 < p ∧
      StreamPeriod (periodicStream ([1] : Word (Fin 3)) (List.cons_ne_nil _ _)) p) ∧
    (∃ u t, ternaryThinInstance.IsPreHole u t ∧ ternaryThinInstance.A.run u = 0 ∧
      ternaryThinInstance.SurvivorFree u t (periodicStream [1] (List.cons_ne_nil _ _))) := by
  refine ⟨smallInstance_forcedHeads _ _, ?_, ?_,
    ⟨1, by decide, periodicStream_period [1] (List.cons_ne_nil _ _)⟩, [], [], by decide +kernel,
    rfl, ?_⟩
  · exact @of_decide_eq_true _ (ternaryThinInstance.thinDecidable 0) (by decide +kernel)
  · refine ⟨[], [1], by decide, by decide, by decide, rfl, ?_⟩
    simp
  · intro s e he
    exact (Finset.notMem_empty _ he.admitted).elim

/-- Empty-alphabet instance for the pre-hole search. -/
def emptyAlphabetInstance : TwoWordInstance (Fin 0) (Fin 1) (Fin 1) (Fin 1) (Fin 2) :=
  smallInstance oneDFA ∅

/-- Both outcomes of `preHoleExistsDecidable` over the empty alphabet. -/
theorem emptyAlphabet_search :
    @decide _ (emptyAlphabetInstance.preHoleExistsDecidable {0}) = true ∧
    @decide _ (emptyAlphabetInstance.preHoleExistsDecidable ∅) = false := by
  decide +kernel

/-- Automaton where either first letter enters state `1`, after which only `false` loops safely. -/
def periodicGuardDFA : LDFA Bool (Fin 3) :=
  ⟨0, fun q c => if q = 0 ∨ (q = 1 ∧ c = false) then 1 else 2⟩

/-- Thin instance whose admittance pair `(0, 0)` distinguishes the overhangs `[false]` and
`[true]`. -/
def periodicGuardInstance : TwoWordInstance Bool (Fin 3) (Fin 1) (Fin 1) (Fin 2) :=
  { smallInstance periodicGuardDFA {2} with admit := {(0, 0)} }

/-- State `1` of `periodicGuardInstance` is thin. -/
theorem periodicGuard_thin : periodicGuardInstance.Thin 1 :=
  @of_decide_eq_true _ (periodicGuardInstance.thinDecidable 1) (by decide +kernel)

/-- The constant-`false` stream is a safe ray from state `1` of `periodicGuardInstance`. -/
theorem periodicGuard_isRay : periodicGuardInstance.IsRay 1 (fun _ => false) := by
  refine ⟨[], [false], by decide, by decide, by decide, rfl, ?_⟩
  funext i
  simp [prepend, periodicStream, Nat.mod_one]

/-- Both `([false], [])` and `([true], [])` are pre-holes of `periodicGuardInstance`. -/
theorem periodicGuard_preHoles :
    periodicGuardInstance.IsPreHole [false] [] ∧
      periodicGuardInstance.IsPreHole [true] [] := by decide +kernel

/-- `([true], [])` is survivor-free for the constant-`false` stream. -/
theorem periodicGuard_true_survivorFree :
    periodicGuardInstance.SurvivorFree [true] [] (fun _ => false) := by
  rw [periodicGuardInstance.survivorFree_iff_suffix_admit (by decide)]
  intro s hs e he _ heq
  have he' : e = 0 := by simpa using he
  subst e
  have hs' : s ≤ 1 := by simpa using hs
  interval_cases s
  · have hh := congrFun heq 0
    simp [prepend] at hh
  · decide +kernel

/-- The `[false]` overhang event survives the constant-`false` stream. -/
theorem periodicGuard_false_survivor :
    periodicGuardInstance.Event [false] [] 0 0 ∧
      TwoWordInstance.Survives [false] [] 0 0 (fun _ => false) := by
  refine ⟨by decide +kernel, ?_⟩
  apply (TwoWordInstance.survives_iff_overhang_fixed (by decide +kernel :
    TwoWordInstance.Cross [false] [] 0 0) _).mpr
  funext i
  simp [TwoWordInstance.overhang, prepend]

/-- `PeriodicSplit` with a nonempty aperiodic prefix `[true]` before the constant-`false` tail. -/
theorem periodicSplit_nonempty_prefix :
    PeriodicSplit (fun _ => false) 1 [true, false, false] 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        simp [prepend, show ¬ i + 1 + 1 < 2 by omega, show ¬ i + 1 + 1 + 1 < 2 by omega]
  · intro s hs h
    have hs' : s = 0 := by omega
    subst s
    have hh := h 0
    simp [prepend] at hh

/-- `PeriodicSplit` over a ternary alphabet with a nonempty non-periodic prefix `[2]`. -/
theorem periodicSplit_ternary_prefix :
    PeriodicSplit (fun _ => (0 : Fin 3)) 1 [2, 0, 0] 1 := by
  refine ⟨by decide, ?_, ?_⟩
  · intro i
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        simp [prepend, show ¬ i + 1 + 1 < 2 by omega, show ¬ i + 1 + 1 + 1 < 2 by omega]
  · intro s hs h
    have hs' : s = 0 := by omega
    subst s
    have hh := h 0
    simp [prepend] at hh

/-- `periodicGuardInstance.A` remains in state `1` along any repetition of `false`. -/
theorem periodicGuard_runFrom_one (k : ℕ) :
    periodicGuardInstance.A.runFrom 1 (List.replicate k false) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change periodicGuardInstance.A.runFrom (periodicGuardInstance.A.step 1 false) _ = 1
    rw [show periodicGuardInstance.A.step 1 false = 1 by decide]
    exact ih

/-- Every positive cut of `true :: replicate k false` reaches state `1`. -/
theorem periodicGuard_atCut (k s : ℕ) (hs : 1 ≤ s) :
    periodicGuardInstance.A.atCut (true :: List.replicate k false) s = 1 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  change periodicGuardInstance.A.runFrom periodicGuardInstance.A.start
    ((true :: List.replicate k false).take (s + 1)) = 1
  rw [List.take_succ_cons, List.take_replicate]
  change periodicGuardInstance.A.runFrom (periodicGuardInstance.A.step 0 true) _ = 1
  rw [show periodicGuardInstance.A.step 0 true = 1 by decide]
  exact periodicGuard_runFrom_one _

/-- Arbitrarily long survivor-free pre-holes with nonempty `admit` satisfying `PumpInvariant`. -/
theorem periodicGuard_long (k : ℕ) :
    periodicGuardInstance.PumpInvariant (fun _ => false) (true :: List.replicate k false) [] := by
  refine ⟨?_, ?_, by decide, ?_, ?_, fun i j hij hj => by simp at hj; omega⟩
  · rw [TwoWordInstance.safeFrom_iff]
    intro s _
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · rw [List.take_zero]
      decide
    · change periodicGuardInstance.A.atCut _ s ∉ _
      rw [periodicGuard_atCut k s hpos]
      decide
  · intro i hi
    simp at hi
  · refine ⟨k + 1, by simp, 0, by simp, ⟨by simp, by simp, by simp⟩, ?_⟩
    rw [Fin.fin_one_eq_zero (periodicGuardInstance.A'.atCut _ _)]
    decide
  · intro s _ e he _ hsuf
    have he0 : e = 0 := by simpa using he
    subst he0
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · have h0 := congrFun hsuf 0
      simp [prepend] at h0
    · rw [periodicGuard_atCut k s hpos]
      decide

/-- Ternary counterpart of `periodicGuardInstance`: any first letter enters state `1`, after which
only letter `1` loops safely. -/
def ternaryPumpInstance : TwoWordInstance (Fin 3) (Fin 3) (Fin 1) (Fin 1) (Fin 2) :=
  { smallInstance ⟨0, fun q c => if q = 0 ∨ (q = 1 ∧ c = 1) then 1 else 2⟩ {2} with
    admit := {(0, 0)} }

/-- `ternaryPumpInstance.A` remains in state `1` along any repetition of `1`. -/
theorem ternaryPump_runFrom_one (k : ℕ) :
    ternaryPumpInstance.A.runFrom 1 (List.replicate k 1) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change ternaryPumpInstance.A.runFrom (ternaryPumpInstance.A.step 1 1) _ = 1
    rw [show ternaryPumpInstance.A.step 1 1 = 1 by decide]
    exact ih

/-- Every positive cut of `2 :: replicate k 1` reaches state `1`. -/
theorem ternaryPump_atCut (k s : ℕ) (hs : 1 ≤ s) :
    ternaryPumpInstance.A.atCut (2 :: List.replicate k 1) s = 1 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hs
  change ternaryPumpInstance.A.runFrom ternaryPumpInstance.A.start
    ((2 :: List.replicate k 1).take (s + 1)) = 1
  rw [List.take_succ_cons, List.take_replicate]
  change ternaryPumpInstance.A.runFrom (ternaryPumpInstance.A.step 0 2) _ = 1
  rw [show ternaryPumpInstance.A.step 0 2 = 1 by decide]
  exact ternaryPump_runFrom_one _

/-- Arbitrarily long ternary inputs satisfying `PumpInvariant` with nonempty `admit`. -/
theorem ternaryPump_long (k : ℕ) :
    ternaryPumpInstance.PumpInvariant (fun _ => 1) (2 :: List.replicate k 1) [] := by
  refine ⟨?_, ?_, by decide, ?_, ?_, fun i j hij hj => by simp at hj; omega⟩
  · rw [TwoWordInstance.safeFrom_iff]
    intro s _
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · rw [List.take_zero]
      decide
    · change ternaryPumpInstance.A.atCut _ s ∉ _
      rw [ternaryPump_atCut k s hpos]
      decide
  · intro i hi
    simp at hi
  · refine ⟨k + 1, by simp, 0, by simp, ⟨by simp, by simp, by simp⟩, ?_⟩
    rw [Fin.fin_one_eq_zero (ternaryPumpInstance.A'.atCut _ _)]
    decide
  · intro s _ e he _ hsuf
    have he0 : e = 0 := by simpa using he
    subst he0
    rcases Nat.eq_zero_or_pos s with rfl | hpos
    · have h0 := congrFun hsuf 0
      simp [prepend] at h0
    · rw [ternaryPump_atCut k s hpos]
      decide

end NonMortalExamples

namespace MortalExamples

/-- Safe three-state chain followed by an unsafe sink; the target rejects on `true`, `admit`
contains `(0, 0)`, and the head pair is reached after the common suffix `true`. -/
def small : TwoWordInstance Bool (Fin 4) (Fin 2) (Fin 2) (Fin 2) where
  A := ⟨0, fun q _ => ⟨min (q.val + 1) 3, by omega⟩⟩
  B := ⟨0, fun _ c => if c then 1 else 0⟩
  A' := ⟨0, fun _ _ => 1⟩
  B' := ⟨0, fun _ _ => 1⟩
  bad := {3}
  rej := {1}
  admit := {(0, 0)}
  selfAdmit := ∅
  head := {(1, 0)}

/-- `([false, true], [true])` is a mortal hole of `small`. -/
theorem mortal_01_1 : small.IsMortalHole [false, true] [true] := by decide

/-- Ternary counterpart of `small`, rejecting on letter `2`. -/
def ternarySmall : TwoWordInstance (Fin 3) (Fin 4) (Fin 2) (Fin 2) (Fin 2) where
  A := ⟨0, fun q _ => ⟨min (q.val + 1) 3, by omega⟩⟩
  B := ⟨0, fun _ c => if c = 2 then 1 else 0⟩
  A' := ⟨0, fun _ _ => 1⟩
  B' := ⟨0, fun _ _ => 1⟩
  bad := {3}
  rej := {1}
  admit := {(0, 0)}
  selfAdmit := ∅
  head := {(1, 0)}

/-- `([0, 2], [2])` is a mortal hole of `ternarySmall`. -/
theorem ternary_mortal_02_2 : ternarySmall.IsMortalHole [0, 2] [2] := by decide +kernel

end MortalExamples

namespace BoundExamples

/-- An empty-alphabet instance satisfying `ForcedHeads` and `IsHole [] []`. -/
theorem empty_hypotheses :
    let I := CoreExamples.smallInstance (CoreExamples.oneDFA (α := Fin 0)) ∅
    I.ForcedHeads ∧ I.IsHole [] [] :=
  ⟨CoreExamples.smallInstance_forcedHeads _ _, by decide +kernel⟩

end BoundExamples

end DeciENSSE.Core.Words
