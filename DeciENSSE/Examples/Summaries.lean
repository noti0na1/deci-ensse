import Mathlib.Tactic.IntervalCases
import DeciENSSE.Examples.Horn
import DeciENSSE.Core.Mixed.Summaries.Signed
import DeciENSSE.Core.Mixed.Summaries.Sat
import DeciENSSE.Core.Mixed.Summaries.Membership
import DeciENSSE.Core.Mixed.Summaries.CondI0

/-! # Examples for summaries of signed variables

Concrete exercises for the signed translation and its moves, mixed-variance satisfiability,
upper and lower summary membership, deadness and self-events, and condition (I0).

## Main declarations

- `SignedExamples`: signed moves and summaries.
- `SatMixedExamples`: satisfiability with mixed variance.
- `MembershipExamples`: closure membership, deadness, and self-events.
- `CondI0Examples`: condition (I0) search examples.
-/

namespace DeciENSSE.Core.Mixed

open Core.Words Core.Full

variable {n : ℕ} {V : Type*}

namespace SignedExamples

/-- Ternary variance with two contravariant children. -/
abbrev ternaryVariance : Fin 3 → Bool := LeafHornExamples.ternaryVariance

/-- Ternary mixed-variance constructor constraint. -/
abbrev ternaryLit : List (LitT 3 Bool) := LeafHornExamples.ternaryLit

/-- Signed translation of a copy literal at ternary mixed variance. -/
theorem ternary_le (u v : V) : signedMovesLit ternaryVariance (.le u v) =
    [.le (u, false) (v, false), .le (v, true) (u, true)] := rfl

/-- Signed translation of a lower constructor bound at ternary mixed variance. -/
theorem ternary_fLe (a : Fin 3 → V) (u : V) : signedMovesLit ternaryVariance (.fLe a u) =
    [.fLe (fun i => (a i, ternaryVariance i)) (u, false),
      .leF (u, true) (fun i => (a i, !(ternaryVariance i)))] := rfl

/-- Signed translation of an upper constructor bound at ternary mixed variance. -/
theorem ternary_leF (u : V) (a : Fin 3 → V) : signedMovesLit ternaryVariance (.leF u a) =
    [.leF (u, false) (fun i => (a i, ternaryVariance i)),
      .fLe (fun i => (a i, !(ternaryVariance i))) (u, true)] := rfl

/-- Leaf-equation literals contribute no signed moves. -/
theorem ternary_constants (u : V) :
    signedMovesLit ternaryVariance (.eqBot u) = [] ∧
      signedMovesLit ternaryVariance (.eqTop u) = [] := ⟨rfl, rfl⟩

/-- Signed translation of `ternaryLit`. -/
theorem mixed_system : signedSys ternaryVariance ternaryLit =
    [.leF (false, false) (fun i => (true, ternaryVariance i)),
      .fLe (fun i => (true, !(ternaryVariance i))) (false, true)] := rfl

/-- All six constructor moves of `signedSys ternaryVariance ternaryLit` match `TernaryMoves`. -/
theorem mixed_moves (p q : Config 3 Bool) :
    Core.Move (signedSys ternaryVariance ternaryLit) (configAssoc p) (configAssoc q) ↔
      LeafHornExamples.TernaryMoves p q :=
  move_iff_signed.symm.trans (LeafHornExamples.mixed_moves_iff p q)

/-- `ternaryLit` admits no joint parity assignment. -/
theorem mixed_no_joint : ¬ ∃ s : Bool ⊕ Unit → Bool, ∀ i : Fin 3,
    s (.inl true) = Bool.xor (s (.inl false)) (ternaryVariance i) :=
  LeafHornExamples.mixed_no_joint

/-- `ternaryLit` is nevertheless satisfiable. -/
theorem mixed_satisfiable : ∃ ρ, SatT ternaryVariance ρ ternaryLit :=
  ⟨LeafHornExamples.low, LeafHornExamples.low_solution⟩

/-- Concrete signed pop in `ternaryLit`. -/
theorem mixed_pop (i : Fin 3) :
    (true, ternaryVariance i) ∈ Automata.P (signedSys ternaryVariance ternaryLit) (false, false)
      [i] := by
  apply (mem_P_iff_moves [i]).mpr
  apply (moves_iff_signed (p := (false, false, [i])) (q := (true, ternaryVariance i, []))).mp
  exact Relation.ReflTransGen.single (.leFPop (a := fun _ => true) i
    (by simp [ternaryLit, LeafHornExamples.ternaryLit]))

/-- A nonempty one-letter upper summary yields a forbidden root at the empty prefix. -/
theorem mixed_popRoot (i : Fin 3) :
    ∃ r ∈ Automata.P (signedSys ternaryVariance ternaryLit) (false, false) [],
      ForbiddenRoot ternaryLit (r.1, r.2, []) :=
  exists_forbiddenRoot_of_P_snoc_nonempty (β := []) ⟨(true, ternaryVariance i), mixed_pop i⟩

/-- Concrete signed push in `ternaryLit`. -/
theorem mixed_push (i : Fin 3) :
    (true, !(ternaryVariance i)) ∈ Automata.Q (signedSys ternaryVariance ternaryLit) (false, true)
      [i] := by
  change (true, !(ternaryVariance i)) ∈
    Automata.Q (signedSys ternaryVariance ternaryLit) (flipV (false, false)) [i]
  rw [Q_flip, mem_map_flip]
  simpa [flipV] using mixed_pop i

/-- Upper summaries obey sign coherence. -/
theorem mixed_coherent (i : Fin 3) {r : Bool × Bool}
    (h : r ∈ Automata.P (signedSys ternaryVariance ternaryLit) (false, false) [i]) : r.2 =
      ternaryVariance i := by
  simpa using sign_coherent h

/-- Over the empty system, every nonempty word has empty upper summary. -/
theorem empty_absorption (x : Bool × Bool) (i : Fin 3) (w : List (Fin 3)) :
    Automata.P (signedSys ternaryVariance ([] : List (LitT 3 Bool))) x ([i] ++ w) = ∅ := by
  apply P_append_eq_empty (β := [i])
  rw [show [i] = [] ++ [i] from rfl, Automata.P_snoc]
  ext r
  simp [Automata.mem_pstep, signedSys]

/-- Concrete lowest-point factorization of a pop move. -/
theorem mixed_lowest_point (i : Fin 3) :
    ∃ k ≤ ([i] : List (Fin 3)).length, ∃ e ≤ ([] : List (Fin 3)).length,
      ([i] : List (Fin 3)).drop k = ([] : List (Fin 3)).drop e ∧
        (Automata.P (signedSys ternaryVariance ternaryLit) (false, false) ([i].take k) ∩
          Automata.Q (signedSys ternaryVariance ternaryLit) (true, ternaryVariance i) ([].take
            e)).Nonempty := by
  apply lowest_point_leaf.mp
  exact Relation.ReflTransGen.single (.leFPop (a := fun _ => true) i
    (by simp [ternaryLit, LeafHornExamples.ternaryLit]))

/-- Kernel evaluation of the third-child upper summary. -/
theorem third_child_P :
    Automata.P (signedSys ternaryVariance ternaryLit) (false, false) [2] = {(true, true)} := by
  decide +kernel

/-- Kernel evaluation of the third-child lower summary. -/
theorem third_child_Q :
    Automata.Q (signedSys ternaryVariance ternaryLit) (false, true) [2] = {(true, false)} := by
  decide +kernel

/-- Nullary constructors induce no signed pure moves. -/
theorem nullary_no_moves (c : Fin 0 → Bool) (p q : Config 0 Unit) :
    ¬ Core.Move (signedSys c [.fLe Fin.elim0 (), .leF () Fin.elim0])
      (configAssoc p) (configAssoc q) := by
  rw [← move_iff_signed]
  exact LeafHornExamples.nullary_no_moves c p q

end SignedExamples

namespace SatMixedExamples

open LeafHornExamples

/-- `decideSat` accepts the satisfiable mixed-variance system `ternaryLit`. -/
theorem mixed_positive :
    @decide _ (decideSat ternaryVariance ternaryLit) = true :=
  (decideSat_correct _ _).mpr DualityExamples.mixed_sat

/-- System combining `x = ⊤` with `x ≤ f(x, …, x)`. -/
def rootClash : List (LitT n Unit) := [.eqTop (), .leF () (fun _ => ())]

/-- `leastClosure c rootClash` fails `Avoids`. -/
theorem root_not_avoids (c : Fin n → Bool) : ¬ Avoids rootClash (leastClosure c rootClash) := by
  intro h
  exact h (mem_leastClosure.mpr ⟨((), false, []), .top (by simp [rootClash]), .refl⟩)
    (.leF (a := fun _ => ()) (by simp [rootClash]))

/-- Kernel evaluation rejecting `rootClash`. -/
theorem root_negative :
    @decide _ (decideSat ternaryVariance rootClash) = false := by
  decide +kernel

/-- System combining `x = ⊤` and `x = ⊥`. -/
def signClash : List (LitT n Unit) := [.eqTop (), .eqBot ()]

/-- `signClash` exhibits a `MuCollision` at the empty word. -/
theorem sign_collision (c : Fin n → Bool) : MuCollision c signClash () [] := by
  apply (muCollision_iff _ _ _ _).mpr
  exact ⟨mem_leastClosure.mpr ⟨((), false, []), .top (by simp [signClash]), .refl⟩,
    mem_leastClosure.mpr ⟨((), true, []), .bot (by simp [signClash]), .refl⟩⟩

/-- `signClash` has no forbidden roots, so `Avoids` holds vacuously. -/
theorem sign_avoids (c : Fin n → Bool) : Avoids signClash (leastClosure c signClash) := by
  intro _ _ hn
  cases hn <;> simp_all [signClash]

/-- `decideSat` rejects `signClash`. -/
theorem sign_negative (c : Fin n → Bool) :
    @decide _ (decideSat c signClash) = false := by
  rw [decide_eq_false_iff_not]
  intro hs
  obtain ⟨hp, hm⟩ := (muCollision_iff _ _ _ _).mp (sign_collision c)
  exact (sat_iff_leastClosure.mp hs).2 (.pair () []) hp hm

/-- The latched fact flag in `muDFA` remains `true` after the lower summary becomes empty. -/
theorem sticky_after_empty :
    (Automata.Q (signedSys ternaryVariance ([.eqTop ()] : List (LitT 3 Unit))) ((), false) [2] =
      ∅) ∧
    ((muDFA ternaryVariance ([.eqTop ()] : List (LitT 3 Unit)) ((), false)).run [2]).2 = true := by
  decide +kernel

/-- `decideSat` accepts an empty system over the empty variable type. -/
theorem empty_variables :
    @decide _ (decideSat ternaryVariance ([] : List (LitT 3 Empty))) = true := by
  decide +kernel

/-- `decideSat` rejects `rootClash` at arity `0`. -/
theorem nullary_root_negative :
    @decide _ (decideSat (fun i : Fin 0 => i.elim0) rootClash) = false := by
  decide +kernel

end SatMixedExamples

namespace MembershipExamples

open LeafHornExamples

/-- Forbidden-root branch of `UnitDead`. -/
theorem negative_unit : UnitDead ternaryVariance ternaryLit (false, false) [] :=
  Or.inl (reach_forbiddenRoot_iff.mp DualityExamples.negative_root_witness)

/-- Fact-conflict branch of `UnitDead`. -/
theorem positive_unit (u : List (Fin 3)) :
    UnitDead ternaryVariance DualityExamples.forced ((), false) u :=
  Or.inr ⟨[], by simpa using DualityExamples.forced_opposite u⟩

/-- The live seed `(false, false, [0])` is not unit-dead. -/
theorem live_unsupported : ¬ UnitDead ternaryVariance ternaryLit (false, false) [0] :=
  fun h => unitDead_not_live h DualityExamples.mixed_zero_live

/-- An extension beyond a non-unit-dead prefix has empty upper summary. -/
theorem P_eq_empty_of_not_unitDead_example :
    Automata.P (signedSys ternaryVariance ternaryLit) (false, false) [0, 1] = ∅ :=
  P_eq_empty_of_not_unitDead (u := [0, 1]) (J := 1) (j := 2) live_unsupported
    (by decide) (by decide)

/-- A live seed belongs to its own seed closure via the cut characterization. -/
theorem live_membership :
    (false, false, [0]) ∈ seedClosure ternaryVariance ternaryLit (false, false, [0]) := by
  apply (seedClosure_membership_of_live DualityExamples.mixed_zero_live).mpr
  refine Or.inr ⟨0, by decide, 0, by decide, List.prefix_refl _, ?_⟩
  refine ⟨(false, false), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩ <;>
    simp only [List.take_zero, Automata.P_nil, Automata.Q_nil,
      Automata.mem_up, Automata.mem_down] <;>
    exact Automata.D_refl _ _

/-- A self-event without unit-deadness in `x ≤ f(x, x, x)`. -/
theorem self_event : SelfEvent ternaryVariance DualityExamples.self ((), false) [0] 0 1 := by
  refine ⟨by decide, by decide, List.nil_prefix, ?_⟩
  decide +kernel

/-- `((), false, [0])` is not unit-dead in `DualityExamples.self`. -/
theorem self_unsupported : ¬ UnitDead ternaryVariance DualityExamples.self ((), false) [0] := by
  rw [unitDead_iff_state]
  rintro (hn | hm | ⟨e, he, hh⟩)
  · have h : ¬ ReachesForbidden ternaryVariance DualityExamples.self
        (Automata.P (signedSys ternaryVariance DualityExamples.self) ((), false) [0]) := by
      decide +kernel
    exact h hn
  · have h : ¬ ReachesFactConflict ternaryVariance DualityExamples.self
        (Automata.P (signedSys ternaryVariance DualityExamples.self) ((), false) [0]) := by
      decide +kernel
    exact h hm
  · have he' : e ≤ 1 := he
    interval_cases e <;> revert hh <;> decide +kernel

/-- `((), false, [0])` is dead in `DualityExamples.self` purely via its self-event. -/
theorem self_deadness : ¬ Live ternaryVariance DualityExamples.self ((), false, [0]) :=
  (dead_iff_unit_or_self (sat_iff_leastClosure.mp DualityExamples.self_sat)).mpr
    (Or.inr ⟨0, 1, self_event⟩)

/-- Consequent upper constructor bound with a hidden child. -/
def headSystem : List (LitT 3 (Unit ⊕ Unit)) := [.leF (.inl ()) (fun _ => .inr ())]

/-- `headSystem` has nonempty upper summary on `[1]`. -/
theorem head_nonempty :
    (Automata.P (signedSys ternaryVariance headSystem) (.inl (), false) [1]).Nonempty := by
  refine ⟨(.inr (), false), (mem_P_iff_moves _).mpr
    ((moves_iff_signed (c := ternaryVariance) (χ := headSystem) (p := (.inl (), false, [1]))
      (q := (.inr (), false, []))).mp ?_)⟩
  apply Relation.ReflTransGen.single
  exact Move.leFPop (c := ternaryVariance) (χ := headSystem)
    (a := fun _ => Sum.inr ()) 1 (by simp [headSystem])

/-- Proper prefixes of `[1]` are root-dead in `headSystem`. -/
theorem head_unit : RootDead ternaryVariance headSystem ((), false) [] :=
  head_prefix_rootDead (i := 0) head_nonempty (by decide)

/-- `targetDFA` starts inside `targetUnit` on `([], headSystem)`. -/
theorem reader_unit :
    (targetDFA ternaryVariance ([] : List (LitT 3 Unit)) headSystem ((), false)).run [] ∈
      targetUnit ternaryVariance [] headSystem := by
  apply (targetDFA_unit _ _).mpr
  refine ⟨?_, head_unit⟩
  intro hd
  apply unitDead_not_live hd
  refine ⟨configSet ternaryVariance (fun _ => Tree.top),
    (sat_iff_isSolution _).mp (by simp [SatT]), ?_⟩
  simp [configSet]

/-- Child `2` also produces a self-event in `DualityExamples.self`. -/
theorem third_child_self_event :
    SelfEvent ternaryVariance DualityExamples.self ((), false) [2] 0 1 := by
  refine ⟨by decide, by decide, List.nil_prefix, ?_⟩
  decide +kernel

/-- At arity `0`, `targetDFA` starts in `targetRej` for empty systems. -/
theorem nullary_reader_rej :
    (targetDFA (n := 0) (fun _ => false) ([] : List (LitT 0 Unit))
      ([] : List (LitT 0 (Unit ⊕ Unit))) ((), false)).run [] ∈
        targetRej (n := 0) (fun _ => false) [] [] := by
  decide +kernel

end MembershipExamples

namespace CondI0Examples

open LeafHornExamples

/-- `decideCondI0` accepts `[] ⊨ ∃ z. separate`. -/
theorem mixed_positive :
    @decide _ (decideCondI0 ternaryVariance [] ConditionsExamples.separate) = true :=
  (decideCondI0_correct _ _ _).mpr ConditionsExamples.separate_condI0

/-- Consequent forcing a visible root fact `x = ⊤`. -/
def forcedVisible : List (LitT 3 (Unit ⊕ Empty)) := [.eqTop (.inl ())]

/-- `forcedVisible` fails (I0) at the empty word. -/
theorem forced_failure : FailureI0 ternaryVariance [] forcedVisible ((), false) [] := by
  apply (failureI0_iff _ _ _ _ _).mpr
  constructor
  · exact mem_leastClosure.mpr ⟨(.inl (), false, []), .top (by simp [forcedVisible]), .refl⟩
  · intro hm
    obtain ⟨_, hf, _⟩ := mem_leastClosure.mp hm
    cases hf <;> simp_all

/-- `decideCondI0` rejects `forcedVisible`. -/
theorem forced_negative :
    @decide _ (decideCondI0 ternaryVariance [] forcedVisible) = false := by
  rw [decide_eq_false_iff_not, not_condI0_iff]
  exact ⟨((), false), [], forced_failure⟩

/-- The (I0) failure persists along child `2`. -/
theorem third_child_failure : FailureI0 ternaryVariance [] forcedVisible ((), false) [2] := by
  decide +kernel

/-- Condition (I0) holds vacuously when `X` is empty, even when `ψ` forces hidden facts. -/
theorem no_visible (c : Fin n → Bool) (ψ : List (LitT n (Empty ⊕ Unit))) :
    @decide _ (decideCondI0 c [] ψ) = true := by
  rw [decideCondI0_correct]
  intro a
  exact a.1.elim

/-- `decideCondI0` handles empty visible variables at arity `0`. -/
theorem nullary_no_visible :
    @decide _ (decideCondI0 (fun i : Fin 0 => i.elim0) []
      ([.eqTop (.inr ())] : List (LitT 0 (Empty ⊕ Unit)))) = true :=
  no_visible _ _

end CondI0Examples

end DeciENSSE.Core.Mixed
