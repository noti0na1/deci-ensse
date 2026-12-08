import Mathlib.Data.Fin.VecNotation
import DeciENSSE.Examples.Fixtures
import DeciENSSE.Core.Mixed.Horn.Leaf
import DeciENSSE.Core.Mixed.Horn.LeafHorn
import DeciENSSE.Core.Mixed.Horn.Duality
import DeciENSSE.Core.Mixed.Horn.Conditions

/-! # Examples for leaf cones and the Horn closure

Concrete leaf cones, Horn solutions, least and seed closures, and conditions (I0), (U), and (II)
of `Core.Mixed.existsEntailsT_iff_conditions` on unary and ternary systems. The ternary variance
combines covariant and contravariant edges between the same variables, admitting no joint parity
assignment while remaining handled by the signed-copy construction.

## Main declarations

- `LeafExamples`, `LeafHornExamples`: leaf cones, moves, forbidden roots, and Horn solutions.
- `DualityExamples`: closures, duality, and seed deadness.
- `ConditionsExamples`: conditions (I0), (U), and (II) and entailment.
-/

namespace DeciENSSE.Core.Mixed

open Core.Full

variable {n : ℕ}

namespace LeafExamples

/-- The third (contravariant) child flips the sign; extending past a leaf preserves membership. -/
theorem ternary_third_child (w : List (Fin 3)) :
    2 :: w ∈ leaf ![true, false, true] (Tree.node fun _ => Tree.bot) false := by
  simp

end LeafExamples

namespace LeafHornExamples

/-- Ternary variance with two contravariant children and one covariant child. -/
def ternaryVariance : Fin 3 → Bool := ![true, false, true]

/-- Single ternary literal `y ≤ f(z, z, z)` with `false` naming `y` and `true` naming `z`. -/
def ternaryLit : List (LitT 3 Bool) := [.leF false (fun _ => true)]

/-- The six literal moves induced by `ternaryLit` (two per child). -/
def TernaryMoves (p q : Config 3 Bool) : Prop := ∃ (i : Fin 3) (w : List (Fin 3)),
  (p = (false, false, i :: w) ∧ q = (true, ternaryVariance i, w)) ∨
  (p = (true, !(ternaryVariance i), w) ∧ q = (false, true, i :: w))

/-- `Move ternaryVariance ternaryLit` coincides with `TernaryMoves`. -/
theorem mixed_moves_iff (p q : Config 3 Bool) :
    Move ternaryVariance ternaryLit p q ↔ TernaryMoves p q := by
  constructor
  · intro h
    cases h with
    | copyPlus hl | copyMinus hl | fLePush _ hl | fLePop _ hl => simp [ternaryLit] at hl
    | @leFPop _ _ w i hl =>
      simp only [ternaryLit, List.mem_singleton, LitT.leF.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      exact ⟨i, w, Or.inl ⟨rfl, rfl⟩⟩
    | @leFPush _ _ w i hl =>
      simp only [ternaryLit, List.mem_singleton, LitT.leF.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      exact ⟨i, w, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨i, w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact .leFPop (a := fun _ => true) i (by simp [ternaryLit])
    · exact .leFPush (a := fun _ => true) i (by simp [ternaryLit])

/-- Clauses of `ternaryLit` are either `TernaryMoves` or right extensions. -/
theorem mixed_clause_iff (p q : Config 3 Bool) :
    Clause ternaryVariance ternaryLit p q ↔
      TernaryMoves p q ∨ ∃ v s w i, p = (v, s, w) ∧ q = (v, s, w ++ [i]) := by
  constructor
  · intro h
    cases h with
    | move hm => exact Or.inl ((mixed_moves_iff _ _).mp hm)
    | extend v s w i => exact Or.inr ⟨v, s, w, i, rfl, rfl⟩
  · rintro (hm | ⟨v, s, w, i, rfl, rfl⟩)
    · exact .move ((mixed_moves_iff _ _).mpr hm)
    · exact .extend v s w i

/-- The unique forbidden root of `ternaryLit` is `(false, false, [])`. -/
theorem mixed_forbiddenRoot_iff (p : Config 3 Bool) :
    ForbiddenRoot ternaryLit p ↔ p = (false, false, []) := by
  constructor
  · intro h
    cases h with
    | fLe hl => simp [ternaryLit] at hl
    | leF hl =>
      simp only [ternaryLit, List.mem_singleton, LitT.leF.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      rfl
  · rintro rfl
    exact .leF (a := fun _ => true) (by simp [ternaryLit])

/-- `ternaryLit` has no facts. -/
theorem mixed_no_facts (p : Config 3 Bool) : ¬ Fact ternaryLit p := by
  intro h
  cases h with
  | bot hl | top hl => simp [ternaryLit] at hl

/-- The parity equations of `ternaryLit` are inconsistent. -/
theorem mixed_no_parity : ¬ ∃ s : Bool → Bool, ∀ i : Fin 3,
    s true = Bool.xor (s false) (ternaryVariance i) := by
  rintro ⟨s, hs⟩
  have h0 := hs 0
  have h1 := hs 1
  change s true = Bool.xor (s false) true at h0
  change s true = Bool.xor (s false) false at h1
  have h := h0.symm.trans h1
  cases hy : s false <;> simp [hy] at h

/-- The parity equations remain inconsistent on the extended carrier `Bool ⊕ Unit`. -/
theorem mixed_no_joint : ¬ ∃ s : Bool ⊕ Unit → Bool, ∀ i : Fin 3,
    s (.inl true) = Bool.xor (s (.inl false)) (ternaryVariance i) := by
  rintro ⟨s, hs⟩
  exact mixed_no_parity ⟨s ∘ Sum.inl, hs⟩

/-- Constant bottom assignment. -/
def low : Bool → Tree 3 := fun _ => Tree.bot

/-- Assignment placing `f(⊥, ⊥, ⊥)` at `false` and `⊥` at `true`. -/
def branch : Bool → Tree 3 :=
  fun i => if i then Tree.bot else Tree.node fun _ => Tree.bot

/-- `low` satisfies `ternaryLit`. -/
theorem low_solution : SatT ternaryVariance low ternaryLit := by
  simp [SatT, HoldsT, ternaryLit, low]

/-- `branch` satisfies `ternaryLit`. -/
theorem branch_solution : SatT ternaryVariance branch ternaryLit := by
  simp [SatT, HoldsT, ternaryLit, branch, Function.comp_def, treeLe_refl]

/-- `low` and `branch` are distinct solutions. -/
theorem solutions_distinct : low ≠ branch := by
  intro h
  exact Tree.node_ne_bot _ (congrFun h false).symm

/-- Non-vacuity covering all five literal forms and both forbidden-root constructors. -/
theorem all_forms_isSolution (c : Fin n → Bool) :
    IsSolution c [.le 0 1, .fLe (fun _ => 0) 1, .leF 0 (fun _ => 1), .eqBot 0, .eqTop 1]
      (configSet c (fun x : Fin 2 => if x = 0 then Tree.bot else Tree.top : Fin 2 → Tree n)) := by
  apply (sat_iff_isSolution _).mp
  simp [SatT, HoldsT]

/-- The least-extension conditions hold on `low` despite the absence of joint parity. -/
theorem mixed_extension_checks :
    let ψ : List (LitT 3 (Bool ⊕ Unit)) := [.leF (.inl false) (fun _ => .inl true)]
    let S := hull ternaryVariance ψ (visibleSeeds ternaryVariance low)
    Avoids ψ S ∧ Consistent S ∧ restrict S ⊆ configSet ternaryVariance low := by
  apply (extends_iff_hull _ _).mp
  exact ⟨fun _ => Tree.bot, by simp [SatT, HoldsT, low]⟩

/-- All four constructor move forms act on child `2` with flipped signs. -/
theorem third_child_rules (w : List (Fin 3)) :
    Move ternaryVariance [.fLe (fun _ => true) false]
      (true, true, w) (false, false, 2 :: w) ∧
    Move ternaryVariance [.fLe (fun _ => true) false]
      (false, true, 2 :: w) (true, false, w) ∧
    Move ternaryVariance ternaryLit (false, false, 2 :: w) (true, true, w) ∧
    Move ternaryVariance ternaryLit (true, false, w) (false, true, 2 :: w) :=
  ⟨.fLePush (a := fun _ => true) 2 (by simp),
    .fLePop (a := fun _ => true) 2 (by simp),
    .leFPop (a := fun _ => true) 2 (by simp [ternaryLit]),
    .leFPush (a := fun _ => true) 2 (by simp [ternaryLit])⟩

/-- At arity `0`, constructor literals induce no pure moves. -/
theorem nullary_no_moves (c : Fin 0 → Bool) (p q : Config 0 Unit) :
    ¬ Move c [.fLe Fin.elim0 (), .leF () Fin.elim0] p q := by
  intro h
  cases h with
  | copyPlus hl | copyMinus hl => simp at hl
  | fLePush i _ | fLePop i _ | leFPop i _ | leFPush i _ => exact Fin.elim0 i

/-- Nullary constructor literals admit a satisfying Horn model. -/
theorem nullary_constructor_solution (c : Fin 0 → Bool) :
    IsSolution c [.fLe Fin.elim0 (), .leF () Fin.elim0]
      (configSet c (fun _ : Unit => Tree.node Fin.elim0)) := by
  apply (sat_iff_isSolution _).mp
  simp [SatT, HoldsT, treeLe_refl]

end LeafHornExamples

namespace DualityExamples

open LeafHornExamples

/-- `ternaryLit` is satisfiable. -/
theorem mixed_sat : ∃ ρ, SatT ternaryVariance ρ ternaryLit := ⟨low, low_solution⟩

/-- `ternaryLit` has empty `leastClosure`. -/
theorem mixed_leastClosure_empty : leastClosure ternaryVariance ternaryLit = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨a, ha, _⟩ := mem_leastClosure.mp hb
  exact mixed_no_facts a ha

/-- `leastClosure ternaryVariance ternaryLit` avoids forbidden roots and is consistent. -/
theorem mixed_background :
    Avoids ternaryLit (leastClosure ternaryVariance ternaryLit) ∧
      Consistent (leastClosure ternaryVariance ternaryLit) :=
  sat_iff_leastClosure.mp mixed_sat

/-- `ternaryLit` admits no joint parity assignment on `Bool ⊕ Unit`. -/
theorem no_joint_parity : ¬ ∃ s : Bool ⊕ Unit → Bool,
    ∀ i : Fin 3, s (.inl true) = Bool.xor (s (.inl false)) (ternaryVariance i) := mixed_no_joint

/-- Opposite-sign collision at `z` along children `1` and `0`. -/
theorem mixed_collision :
    Reach ternaryVariance ternaryLit (false, false, [1]) (true, false, []) ∧
    Reach ternaryVariance ternaryLit (false, false, [0]) (true, true, []) :=
  ⟨.step .refl (.move (.leFPop (a := fun _ => true) 1 (by simp [ternaryLit]))),
   .step .refl (.move (.leFPop (a := fun _ => true) 0 (by simp [ternaryLit])))⟩

/-- Return path `y⁺(1) → z⁺(ε) → y⁻(0)` in `ternaryLit`. -/
theorem mixed_return : Moves ternaryVariance ternaryLit (false, false, [1]) (false, true, [0]) := by
  have h : Move ternaryVariance ternaryLit (false, false, [1]) (true, false, []) :=
    .leFPop (a := fun _ => true) 1 (by simp [ternaryLit])
  exact (Relation.ReflTransGen.single h).tail
    (.leFPush (a := fun _ => true) 0 (by simp [ternaryLit]))

/-- Duality turns `mixed_collision` into a return to the opposite-sign configuration. -/
theorem mixed_collision_return :
    ∃ δ, Reach ternaryVariance ternaryLit (false, false, [1]) (false, true, [0] ++ δ) :=
  collision_return mixed_collision.1 mixed_collision.2

/-- Child `2` participates in both collision and opposite-sign return. -/
theorem third_child_return :
    Reach ternaryVariance ternaryLit (false, false, [2]) (true, true, []) ∧
    Moves ternaryVariance ternaryLit (false, false, [1]) (false, true, [2]) := by
  refine ⟨.step .refl (.move (.leFPop (a := fun _ => true) 2 (by simp [ternaryLit]))), ?_⟩
  have h : Move ternaryVariance ternaryLit (false, false, [1]) (true, false, []) :=
    .leFPop (a := fun _ => true) 1 (by simp [ternaryLit])
  exact (Relation.ReflTransGen.single h).tail
    (.leFPush (a := fun _ => true) 2 (by simp [ternaryLit]))

/-- `(false, false, [0])` is live, witnessed by `branch`. -/
theorem mixed_zero_live : Live ternaryVariance ternaryLit (false, false, [0]) := by
  refine ⟨configSet ternaryVariance branch, (sat_iff_isSolution _).mp branch_solution, ?_⟩
  simp [configSet, branch, ternaryVariance]

/-- `(false, false, [1])` is also individually live. -/
theorem mixed_one_live : Live ternaryVariance ternaryLit (false, false, [1]) := by
  let ρ : Bool → Tree 3 := fun i => if i then Tree.top else Tree.node fun _ => Tree.top
  have hρ : SatT ternaryVariance ρ ternaryLit := by
    simp [SatT, HoldsT, ternaryLit, ρ, Function.comp_def, treeLe_refl]
  refine ⟨configSet ternaryVariance ρ, (sat_iff_isSolution _).mp hρ, ?_⟩
  simp [configSet, ρ, ternaryVariance]

/-- Individual liveness does not imply joint liveness: `mixed_return` exhibits the conflict. -/
theorem mixed_not_jointly_live : ¬ ∃ S, IsSolution ternaryVariance ternaryLit S ∧
    (false, false, [0]) ∈ S ∧ (false, false, [1]) ∈ S := by
  rintro ⟨S, hS, hzero, hone⟩
  exact hS.consistent (.pair false [0]) hzero
    ((moves_reach mixed_return).mem_of_closed hS.closed hone)

/-- First deadness case: reaching a forbidden root directly. -/
theorem negative_root_witness :
    ∃ n, ForbiddenRoot ternaryLit n ∧ Reach ternaryVariance ternaryLit (false, false, []) n :=
  ⟨(false, false, []), .leF (a := fun _ => true) (by simp [ternaryLit]), .refl⟩

/-- Every forbidden root is dead. -/
theorem negative_root_dead : ¬ Live ternaryVariance ternaryLit (false, false, []) :=
  (dead_iff mixed_background).mpr (Or.inl negative_root_witness)

/-- Single fact `x = ⊥` illustrating the second deadness case. -/
def forced : List (LitT 3 Unit) := [.eqBot ()]

/-- `forced` is satisfiable. -/
theorem forced_sat : ∃ ρ, SatT ternaryVariance ρ forced :=
  ⟨fun _ => Tree.bot, by simp [SatT, HoldsT, forced]⟩

/-- Every word belongs to `leastClosure` at sign `true` for `forced`. -/
theorem forced_opposite (u : List (Fin 3)) :
    ((), true, u) ∈ leastClosure ternaryVariance forced := by
  apply mem_leastClosure.mpr
  exact ⟨((), true, []), .bot (by simp [forced]), by simpa using
    (reach_extend (c := ternaryVariance) (χ := forced) () true [] u)⟩

/-- Any atom opposite a forced fact is dead. -/
theorem forced_dead (u : List (Fin 3)) : ¬ Live ternaryVariance forced ((), false, u) := by
  apply (dead_iff (sat_iff_leastClosure.mp forced_sat)).mpr
  exact Or.inr (Or.inl ⟨[], by simpa using forced_opposite u⟩)

/-- Third deadness case: `x ≤ f(x, x, x)` returns `x⁺(0)` to `x⁻(0)`. -/
def self : List (LitT 3 Unit) := [.leF () (fun _ => ())]

/-- `self` is satisfiable. -/
theorem self_sat : ∃ ρ, SatT ternaryVariance ρ self :=
  ⟨fun _ => Tree.bot, by simp [SatT, HoldsT, self]⟩

/-- `self` reaches `((), true, [0])` from `((), false, [0])`. -/
theorem self_return : Reach ternaryVariance self ((), false, [0]) ((), true, [0]) :=
  .step (.step .refl (.move (.leFPop (a := fun _ => ()) 0 (by simp [self]))))
    (.extend () true [] 0)

/-- The self-returning seed `((), false, [0])` is dead. -/
theorem self_dead : ¬ Live ternaryVariance self ((), false, [0]) := by
  apply (dead_iff (sat_iff_leastClosure.mp self_sat)).mpr
  exact Or.inr (Or.inr ⟨[], by simpa using self_return⟩)

end DualityExamples

namespace ConditionsExamples

open LeafHornExamples

/-- Consequent `y ≤ f(z₀, z₁, z₂)` with distinct hidden variables for each child. -/
def separate : List (LitT 3 (Bool ⊕ Fin 3)) :=
  [.leF (.inl false) Sum.inr]

/-- The empty antecedent is satisfiable. -/
theorem empty_sat : ∃ ρ : Bool → Tree 3, SatT ternaryVariance ρ [] :=
  ⟨fun _ => Tree.bot, by simp [SatT]⟩

/-- `separate` is satisfiable. -/
theorem separate_sat : ∃ ρ, SatT ternaryVariance ρ separate :=
  ⟨fun _ => Tree.bot, by simp [SatT, HoldsT, separate]⟩

/-- `separate` has empty `leastClosure`. -/
theorem separate_leastClosure_empty : leastClosure ternaryVariance separate = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨_, hf, _⟩ := mem_leastClosure.mp hb
  cases hf <;> simp_all [separate]

/-- Condition (I0) holds for `[] ⊨ ∃ z. separate`. -/
theorem separate_condI0 : CondI0 ternaryVariance [] separate := by
  intro a ha
  change visible a ∈ leastClosure ternaryVariance separate at ha
  rw [separate_leastClosure_empty] at ha
  exact ha.elim

/-- Closed envelope showing hidden signs reached in `separate` act as sinks. -/
def envelope (S : Set (Config 3 Bool)) : Set (Config 3 (Bool ⊕ Fin 3)) :=
  {p | match p.1 with
    | .inl x => (x, p.2) ∈ S
    | .inr i => p.2.1 = ternaryVariance i}

/-- `envelope S` is closed under all clauses of `separate`. -/
theorem envelope_closed {S : Set (Config 3 Bool)} (hS : Closed ternaryVariance [] S) :
    Closed ternaryVariance separate (envelope S) := by
  intro p q hpq hp
  cases hpq with
  | extend v s w i =>
    cases v with
    | inl x => exact hS (.extend x s w i) hp
    | inr _ => exact hp
  | move hm =>
    cases hm with
    | copyPlus hl | copyMinus hl | fLePush _ hl | fLePop _ hl => simp [separate] at hl
    | leFPop _ hl =>
      simp only [separate, List.mem_singleton, LitT.leF.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      rfl
    | leFPush _ hl =>
      simp only [separate, List.mem_singleton, LitT.leF.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      simp [envelope] at hp

/-- Visible-to-visible reachability in `separate` stays inside the antecedent seed closure. -/
theorem separate_visible_reach {a b : Config 3 Bool}
    (hr : Reach ternaryVariance separate (visible a) (visible b)) :
    b ∈ seedClosure ternaryVariance [] a :=
  hr.mem_of_closed (envelope_closed (hull_closed _))
    (show visible a ∈ envelope (seedClosure ternaryVariance [] a) from
      mem_seedClosure.mpr (Or.inr .refl))

/-- Condition (II) holds for `[] ⊨ ∃ z. separate`. -/
theorem separate_condII : CondII ternaryVariance [] separate :=
  fun _ _ _ hr => separate_visible_reach hr

/-- `(false, false, [])` is live over the empty antecedent. -/
theorem empty_root_live : Live ternaryVariance ([] : List (LitT 3 Bool)) (false, false, []) := by
  refine ⟨configSet ternaryVariance (fun _ => Tree.top), (sat_iff_isSolution _).mp ?_, ?_⟩
  · simp [SatT]
  · simp [configSet]

/-- Condition (U) fails for `[] ⊨ ∃ z. separate`. -/
theorem separate_not_condU : ¬ CondU ternaryVariance [] separate := by
  intro h
  exact h (false, false, []) empty_root_live (visible (false, false, []))
    (.leF (a := Sum.inr) (by simp [separate])) .refl

/-- Semantic refutation: visible `y = ⊤` admits no hidden extension solving `separate`. -/
theorem separate_not_entails : ¬ ExistsEntailsT ternaryVariance [] separate := by
  intro h
  obtain ⟨σ, _, hσ⟩ := h (fun _ => Tree.top) (fun _ => trivial) (by simp [SatT])
  have hle := hσ (.leF (.inl false) Sum.inr) (by simp [separate])
  exact leaf_node_nil ternaryVariance σ false
    (((treeLe_iff_leaf _ _ _).mp hle).1 (by simp))

/-- Both systems are satisfiable and satisfy (I0) and (II), demonstrating that condition (U) cannot
be omitted. -/
theorem units_cannot_be_dropped :
    (∃ ρ : Bool → Tree 3, SatT ternaryVariance ρ []) ∧
    (∃ ρ, SatT ternaryVariance ρ separate) ∧
    CondI0 ternaryVariance [] separate ∧ CondII ternaryVariance [] separate ∧
    ¬ CondU ternaryVariance [] separate ∧ ¬ ExistsEntailsT ternaryVariance [] separate :=
  ⟨empty_sat, separate_sat, separate_condI0, separate_condII,
    separate_not_condU, separate_not_entails⟩

/-- `existsEntailsT_iff_conditions` instantiated on `separate`. -/
theorem separate_characterization :
    ExistsEntailsT ternaryVariance [] separate ↔
      CondI0 ternaryVariance [] separate ∧ CondU ternaryVariance [] separate ∧
      CondII ternaryVariance [] separate :=
  existsEntailsT_iff_conditions empty_sat separate_sat

/-- Two seeds of `ternaryLit` collide via `DualityExamples.mixed_return`. -/
theorem mixed_two_seed_collision :
    Reach ternaryVariance ternaryLit (false, false, [1]) (true, false, []) ∧
    Reach ternaryVariance ternaryLit (false, false, [0]) (true, true, []) ∧
    Moves ternaryVariance ternaryLit (false, false, [1]) (false, true, [0]) :=
  ⟨DualityExamples.mixed_collision.1, DualityExamples.mixed_collision.2,
    DualityExamples.mixed_return⟩

/-- Visible embedding of `ternaryLit` as a consequent over `Bool ⊕ Unit`. -/
def embedded : List (LitT 3 (Bool ⊕ Unit)) :=
  [.leF (.inl false) (fun _ => .inl true)]

/-- `embedded` is satisfiable. -/
theorem embedded_sat : ∃ ρ, SatT ternaryVariance ρ embedded :=
  ⟨fun _ => Tree.bot, by simp [SatT, HoldsT, embedded]⟩

/-- `embedded` admits no joint parity assignment. -/
theorem embedded_no_joint_parity : ¬ ∃ s : Bool ⊕ Unit → Bool,
    ∀ i : Fin 3, s (.inl true) = Bool.xor (s (.inl false)) (ternaryVariance i) := by
  rintro ⟨s, hφ⟩
  exact mixed_no_parity ⟨s ∘ Sum.inl, hφ⟩

/-- Direct semantic proof of `ternaryLit ⊨ ∃ u. embedded`. -/
theorem embedded_entails : ExistsEntailsT ternaryVariance ternaryLit embedded := by
  intro ρ _ hρ
  refine ⟨fun _ => Tree.bot, fun _ => trivial, ?_⟩
  simpa [SatT, HoldsT, embedded, ternaryLit, Function.comp_def] using hρ

/-- All three conditions hold for `ternaryLit ⊨ ∃ u. embedded` despite mixed variance. -/
theorem embedded_conditions :
    CondI0 ternaryVariance ternaryLit embedded ∧ CondU ternaryVariance ternaryLit embedded ∧
      CondII ternaryVariance ternaryLit embedded :=
  (existsEntailsT_iff_conditions DualityExamples.mixed_sat embedded_sat).mp embedded_entails

/-- Pure visible moves in `embedded` stay within the antecedent seed closure. -/
theorem embedded_pure_condition : ∀ a b : Config 3 Bool, Live ternaryVariance ternaryLit a →
    Moves ternaryVariance embedded (visible a) (visible b) →
      b ∈ seedClosure ternaryVariance ternaryLit a :=
  condII_iff_moves.mp embedded_conditions.2.2

/-- The empty-antecedent variant of `embedded` still lacks joint parity. -/
theorem embedded_empty_no_joint_parity :
    ¬ ∃ s : Bool ⊕ Unit → Bool, ∀ i : Fin 3,
      s (.inl true) = Bool.xor (s (.inl false)) (ternaryVariance i) := mixed_no_joint

/-- The empty antecedent does not entail `embedded`. -/
theorem embedded_empty_not_entails : ¬ ExistsEntailsT ternaryVariance [] embedded := by
  intro h
  obtain ⟨_, _, hσ⟩ := h (fun _ => Tree.top) (fun _ => trivial) (by simp [SatT])
  have hle := hσ (.leF (.inl false) (fun _ => .inl true)) (by simp [embedded])
  exact leaf_node_nil ternaryVariance (fun _ => Tree.top) false
    (((treeLe_iff_leaf _ _ _).mp hle).1 (by simp))

/-- Assignment realizing both non-root collision seeds `(false, false, [0])` and
`(false, false, [1])` simultaneously. -/
def collisionAssignment : Bool → Tree 3 :=
  fun i => if i then Tree.bot else
    Tree.node fun j => if j = 1 then Tree.top else Tree.bot

/-- Both collision seeds belong to `configSet ternaryVariance collisionAssignment`. -/
theorem collision_seeds :
    (false, false, [0]) ∈ configSet ternaryVariance collisionAssignment ∧
    (false, false, [1]) ∈ configSet ternaryVariance collisionAssignment := by
  simp [configSet, collisionAssignment, ternaryVariance]

/-- `embedded` has a visible return between opposite-sign atoms. -/
theorem embedded_return :
    Moves ternaryVariance embedded (visible (false, false, [1])) (visible (false, true, [0])) := by
  have h : Move ternaryVariance embedded (visible (false, false, [1])) (.inl true, false, []) :=
    Move.leFPop (c := ternaryVariance) (χ := embedded)
      (a := fun _ => .inl true) 1 (by simp [embedded])
  exact (Relation.ReflTransGen.single h).tail
    (Move.leFPush (c := ternaryVariance) (χ := embedded)
      (a := fun _ => .inl true) 0 (by simp [embedded]))

/-- Condition (II) detects the two-seed collision over the empty antecedent. -/
theorem embedded_empty_not_condII : ¬ CondII ternaryVariance [] embedded := by
  intro h
  have hS : IsSolution ternaryVariance [] (configSet ternaryVariance collisionAssignment) :=
    (sat_iff_isSolution _).mp (by simp [SatT])
  have hc := h (false, false, [1]) ⟨_, hS, collision_seeds.2⟩
    (false, true, [0]) (moves_reach embedded_return)
  exact hS.consistent (.pair false [0]) collision_seeds.1
    (seedClosure_subset hS collision_seeds.2 hc)

/-- Failure of (II) refutes `[] ⊨ ∃ u. embedded`. -/
theorem embedded_collision_not_entails : ¬ ExistsEntailsT ternaryVariance [] embedded :=
  fun h => embedded_empty_not_condII
    ((existsEntailsT_iff_conditions empty_sat embedded_sat).mp h).2.2

/-- Contradictory leaf equations `v = ⊥ ∧ v = ⊤` are unsatisfiable. -/
theorem contradictory_units {V : Type*} (v : V) :
    ¬ ∃ ρ, SatT ternaryVariance ρ [.eqBot v, .eqTop v] := by
  rintro ⟨ρ, hρ⟩
  have hb : ρ v = Tree.bot := hρ (.eqBot v) (by simp)
  have ht : ρ v = Tree.top := hρ (.eqTop v) (by simp)
  exact Tree.bot_ne_top (hb.symm.trans ht)

/-- An unsatisfiable antecedent entails every consequent. -/
theorem unsat_antecedent_entails :
    ExistsEntailsT ternaryVariance [.eqBot false, .eqTop false] separate :=
  existsEntailsT_of_unsat (contradictory_units false)

/-- A satisfiable antecedent never entails an unsatisfiable consequent. -/
theorem unsat_consequent_not_entails : ¬ ExistsEntailsT ternaryVariance ([] : List (LitT 3 Bool))
    ([.eqBot (.inr ()), .eqTop (.inr ())] : List (LitT 3 (Bool ⊕ Unit))) :=
  not_existsEntailsT_of_unsat empty_sat (contradictory_units (Sum.inr () : Bool ⊕ Unit))

/-- A satisfiable constructor system witnessing (I0), (U), and (II) at every arity and variance. -/
theorem self_conditions (c : Fin n → Bool) :
    let φ : List (LitT n Unit) := [.leF () (fun _ => ())]
    let ψ : List (LitT n (Unit ⊕ Unit)) := [.leF (.inl ()) (fun _ => .inl ())]
    (∃ ρ, SatT c ρ φ) ∧ (∃ ρ, SatT c ρ ψ) ∧
      CondI0 c φ ψ ∧ CondU c φ ψ ∧ CondII c φ ψ := by
  dsimp
  have hφ : ∃ ρ, SatT c ρ [.leF () (fun _ => ())] :=
    ⟨fun _ => Tree.bot, by simp [SatT, HoldsT]⟩
  have hψ : ∃ ρ, SatT c ρ ([.leF (.inl ()) (fun _ => .inl ())] : List (LitT n (Unit ⊕ Unit))) :=
    ⟨fun _ => Tree.bot, by simp [SatT, HoldsT]⟩
  refine ⟨hφ, hψ, (existsEntailsT_iff_conditions hφ hψ).mp ?_⟩
  intro ρ _ hρ
  refine ⟨fun _ => Tree.bot, fun _ => trivial, ?_⟩
  simpa [SatT, HoldsT, Function.comp_def] using hρ

/-- Binary arrow variance specialization of `self_conditions`. -/
theorem binary_arrow_conditions :
    let c : Fin 2 → Bool := ![true, false]
    let φ : List (LitT 2 Unit) := [.leF () (fun _ => ())]
    let ψ : List (LitT 2 (Unit ⊕ Unit)) := [.leF (.inl ()) (fun _ => .inl ())]
    CondI0 c φ ψ ∧ CondU c φ ψ ∧ CondII c φ ψ :=
  (self_conditions ![true, false]).2.2

/-- Unary contravariant specialization of `self_conditions`. -/
theorem unary_conditions :
    let c : Fin 1 → Bool := fun _ => true
    let φ : List (LitT 1 Unit) := [.leF () (fun _ => ())]
    let ψ : List (LitT 1 (Unit ⊕ Unit)) := [.leF (.inl ()) (fun _ => .inl ())]
    CondI0 c φ ψ ∧ CondU c φ ψ ∧ CondII c φ ψ :=
  (self_conditions (n := 1) (fun _ => true)).2.2

/-- Nullary specialization of `self_conditions`. -/
theorem nullary_conditions (c : Fin 0 → Bool) :
    let φ : List (LitT 0 Unit) := [.leF () (fun _ => ())]
    let ψ : List (LitT 0 (Unit ⊕ Unit)) := [.leF (.inl ()) (fun _ => .inl ())]
    CondI0 c φ ψ ∧ CondU c φ ψ ∧ CondII c φ ψ :=
  (self_conditions c).2.2

end ConditionsExamples

end DeciENSSE.Core.Mixed
