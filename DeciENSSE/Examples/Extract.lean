import Mathlib.Tactic.FinCases
import DeciENSSE.Examples.Summaries
import DeciENSSE.Core.Mixed.Extract.Decide
import DeciENSSE.Core.Words.Bound

/-! # Examples for extracted two-word instances

Extracted two-word instances and their holes, separation between `firstRej` and the naive cut
`ExtractExamples.extractRawJ` that ignores consequent forbidden roots, bounded hole search, and
arbitrary-tree decision examples (including arity `0`).

## Main declarations

- `ExtractExamples`: `extractRawJ` separation, extracted holes, and `ForcedHeads`.
- `DecideMixedExamples`: bounded entailment and bounded hole-search checks.
- `DeciderExamples`: full arbitrary-tree decision examples at positive and zero arity.
-/

namespace DeciENSSE.Core.Mixed

open Core.Words Core.Full

namespace ExtractExamples

/-- Naive first cut avoiding antecedent unit-deadness while ignoring consequent forbidden roots. -/
def extractRawJ {n : ℕ} {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z)))
    (p : X × Bool) (u : List (Fin n)) : Option ℕ :=
  (List.range (u.length + 1)).find? fun e =>
    decide (¬ TargetUnitDead c φ ((targetDFA c φ ψ p).atCut u e))

/-- `extractRawJ` returns the first prefix of `u` that is not antecedent unit-dead. -/
theorem extractRawJ_eq_some_iff {n : ℕ} {X Z : Type*}
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {c : Fin n → Bool} {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}
    (p : X × Bool) (u : List (Fin n)) (j : ℕ) :
    extractRawJ c φ ψ p u = some j ↔
      ¬ UnitDead c φ p (u.take j) ∧ j ≤ u.length ∧
        ∀ i < j, UnitDead c φ p (u.take i) := by
  classical
  simp only [extractRawJ, List.find?_range_eq_some, Bool.not_eq_true_eq_eq_false,
    decide_eq_true_eq, decide_eq_false_iff_not, not_not, List.mem_range,
    Nat.lt_succ_iff, LDFA.atCut, targetDFA_unitDead]

/-- Binary arrow variance for the raw-cut separation example. -/
def arrow : Fin 2 → Bool := ![true, false]

/-- Antecedent `x ≤ x → x` (visible `false = x`, `true = y`). -/
def antecedent : List (LitT 2 Bool) := [.leF false ![false, false]]

/-- Consequent separating `extractRawJ` from `extractedInstance.firstRej`
(hidden `false = a`, `true = c`). -/
def consequent : List (LitT 2 (Bool ⊕ Bool)) :=
  [.leF (.inl false) ![.inr false, .inl false],
   .fLe ![.inr true, .inl true] (.inr false)]

/-- Visible assignment separating `antecedent` and `consequent`. -/
def countermodel (v : Bool) : Tree 2 :=
  if v then Tree.top else Tree.node ![Tree.node ![Tree.bot, Tree.bot], Tree.bot]

/-- `countermodel` satisfies `antecedent`. -/
theorem countermodel_sat : SatT arrow countermodel antecedent := by
  simp only [SatT, antecedent, List.mem_singleton, forall_eq, HoldsT, countermodel,
    Bool.false_eq_true, ↓reduceIte]
  apply (node_treeLe_node_iff _ _ _).mpr
  intro i
  fin_cases i <;> simp [countermodel, arrow, node_treeLe_node_iff, treeLe_refl]

/-- `antecedent` is satisfiable. -/
theorem antecedent_sat : ∃ ρ, SatT arrow ρ antecedent := ⟨countermodel, countermodel_sat⟩

/-- `consequent` is satisfiable. -/
theorem consequent_sat : ∃ ρ, SatT arrow ρ consequent :=
  ⟨Sum.elim (fun _ => Tree.bot) (fun _ => Tree.top), by simp [SatT, HoldsT, consequent]⟩

/-- Closed envelope avoiding forbidden roots of `consequent` (without requiring consistency). -/
def unitEnvelope (S : Set (Config 2 Bool)) : Set (Config 2 (Bool ⊕ Bool)) :=
  {a | match a.1, a.2.1 with
    | .inl false, false => (false, false, a.2.2) ∈ S
    | .inr false, true => (false, false, 0 :: a.2.2) ∈ S
    | _, _ => True}

/-- `unitEnvelope S` is closed under all clauses of `consequent`. -/
theorem unitEnvelope_closed {S : Set (Config 2 Bool)} (hS : IsSolution arrow antecedent S) :
    Closed arrow consequent (unitEnvelope S) := by
  intro p q h hp
  cases h with
  | extend v s w i =>
    cases v with
    | inl v | inr v =>
      cases v <;> cases s <;> simp only [unitEnvelope, Set.mem_ofPred_eq] at hp ⊢
      exact hS.closed (.extend _ _ _ _) hp
  | move hm =>
    cases hm with
    | copyPlus hl | copyMinus hl => simp [consequent] at hl
    | fLePush i hl | fLePop i hl =>
      simp only [consequent, List.mem_cons, List.not_mem_nil, LitT.fLe.injEq,
        reduceCtorEq, false_or, or_false] at hl
      rcases hl with ⟨rfl, rfl⟩
      fin_cases i <;> trivial
    | leFPush _ hl =>
      simp only [consequent, List.mem_cons, List.not_mem_nil, LitT.leF.injEq,
        reduceCtorEq, or_false] at hl
      rcases hl with ⟨rfl, rfl⟩
      trivial
    | leFPop i hl =>
      simp only [consequent, List.mem_cons, List.not_mem_nil, LitT.leF.injEq,
        reduceCtorEq, or_false] at hl
      rcases hl with ⟨rfl, rfl⟩
      fin_cases i
      · exact hp
      · exact hS.closed (.move (.leFPop (a := ![false, false]) 1 (by simp [antecedent]))) hp

/-- `unitEnvelope S` avoids all forbidden roots of `consequent`. -/
theorem unitEnvelope_avoids {S : Set (Config 2 Bool)} (hS : IsSolution arrow antecedent S) :
    Avoids consequent (unitEnvelope S) := by
  intro n hn hneg
  cases hneg with
  | leF hl =>
    simp only [consequent, List.mem_cons, List.not_mem_nil, LitT.leF.injEq,
      reduceCtorEq, or_false] at hl
    rcases hl with ⟨rfl, rfl⟩
    exact hS.avoids hn (.leF (a := ![false, false]) (by simp [antecedent]))
  | fLe hl =>
    simp only [consequent, List.mem_cons, List.not_mem_nil, LitT.fLe.injEq,
      reduceCtorEq, false_or, or_false] at hl
    rcases hl with ⟨rfl, rfl⟩
    have hm : (false, true, []) ∈ S :=
      hS.closed (.move (.leFPop (a := ![false, false]) 0 (by simp [antecedent]))) hn
    exact hS.consistent (.pair false [0]) hn (hS.closed (.extend _ _ _ 0) hm)

/-- Condition (U) holds globally for `(antecedent, consequent)`. -/
theorem condU : CondU arrow antecedent consequent := by
  rintro ⟨x, s, w⟩ ⟨S, hS, ha⟩ n hn hr
  have hseed : visible (Z := Bool) (x, s, w) ∈ unitEnvelope S := by
    cases x <;> cases s <;> simp_all [visible, unitEnvelope]
  exact unitEnvelope_avoids hS (hr.mem_of_closed (unitEnvelope_closed hS) hseed) hn

/-- Source atom `(false, false, [0, 1])` is live in `antecedent`. -/
theorem source_live : Live arrow antecedent (false, false, [0, 1]) := by
  refine ⟨configSet arrow countermodel, (sat_iff_isSolution _).mp countermodel_sat, ?_⟩
  simp [configSet, countermodel, arrow]

/-- Target atom `(true, true, [])` lies outside the antecedent seed closure. -/
theorem target_not_mem_seedClosure :
    (true, true, []) ∉ seedClosure arrow antecedent (false, false, [0, 1]) := by
  intro h
  have hm := seedClosure_subset ((sat_iff_isSolution _).mp countermodel_sat)
    (show (false, false, [0, 1]) ∈ configSet arrow countermodel by
      simp [configSet, countermodel, arrow]) h
  simp [configSet, countermodel] at hm

/-- Consequent move path from `(.inl false, false, [0, 1])` to `(.inl true, true, [])`. -/
theorem head_moves :
    Moves arrow consequent (.inl false, false, [0, 1]) (.inl true, true, []) := by
  apply Relation.ReflTransGen.trans
    (Relation.ReflTransGen.single (Move.leFPop (c := arrow) (χ := consequent)
      (a := ![.inr false, .inl false]) 0 (by simp [consequent])))
  exact Relation.ReflTransGen.single (Move.fLePop (c := arrow) (χ := consequent)
    (a := ![.inr true, .inl true]) 1 (by simp [consequent]))

/-- `([], [0, 1])` is a hole of `extractedInstance arrow antecedent consequent (false, false)
(true, true)`. -/
theorem hole :
    (extractedInstance arrow antecedent consequent (false, false) (true, true)).IsHole [] [0, 1] :=
  (extractedInstance_isHole_iff _ _ antecedent_sat condU _ _).mpr
    ⟨source_live, head_moves, target_not_mem_seedClosure⟩

/-- Upper summary of `consequent` on `[0, 1]` is nonempty. -/
theorem head_upper_nonempty :
    (Automata.P (signedSys arrow consequent) (.inl false, false) [0, 1]).Nonempty :=
  ⟨(.inl true, true), (mem_P_iff_moves _).mpr (moves_iff_signed.mp head_moves)⟩

/-- Every proper prefix of `[0, 1]` is root-dead in `consequent`. -/
theorem head_prefix_supported (i : ℕ) (hi : i < 2) :
    RootDead arrow consequent (false, false) ([0, 1].take i) :=
  head_prefix_rootDead head_upper_nonempty hi

/-- The empty prefix is unit-dead in `antecedent`. -/
theorem raw_root_supported : UnitDead arrow antecedent (false, false) [] := by
  apply Or.inl
  apply reach_forbiddenRoot_iff.mp
  exact ⟨(false, false, []), .leF (a := ![false, false]) (by simp [antecedent]), .refl⟩

/-- `antecedent` has no facts. -/
theorem no_facts {a : Config 2 Bool} : ¬ Fact antecedent a := by
  intro h
  cases h <;> simp_all [antecedent]

/-- Closed set avoiding forbidden roots of `antecedent` while containing `(false, false, [0])`. -/
def rawEnvelope : Set (Config 2 Bool) :=
  {a | a.2.1 = true ∨ ∃ w, a.2.2 = 0 :: w}

/-- `rawEnvelope` is closed under all clauses of `antecedent`. -/
theorem rawEnvelope_closed : Closed arrow antecedent rawEnvelope := by
  intro p q h hp
  cases h with
  | extend _ _ _ i =>
    rcases hp with hs | ⟨v, rfl⟩
    · exact Or.inl hs
    · exact Or.inr ⟨v ++ [i], rfl⟩
  | move hm =>
    cases hm with
    | copyPlus hl | copyMinus hl | fLePush _ hl | fLePop _ hl => simp [antecedent] at hl
    | leFPush _ _ => exact Or.inl rfl
    | leFPop i hl =>
      simp only [antecedent, List.mem_singleton, LitT.leF.injEq] at hl
      rcases hl with ⟨rfl, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · simp [rawEnvelope] at hp

/-- `rawEnvelope` avoids forbidden roots of `antecedent`. -/
theorem rawEnvelope_avoids : Avoids antecedent rawEnvelope := by
  intro n hn hneg
  cases hneg with
  | fLe hl => simp [antecedent] at hl
  | leF hl =>
    simp only [antecedent, List.mem_singleton, LitT.leF.injEq] at hl
    rcases hl with ⟨rfl, rfl⟩
    simp [rawEnvelope] at hn

/-- The prefix `[0]` is not unit-dead in `antecedent`. -/
theorem raw_one_unsupported : ¬ UnitDead arrow antecedent (false, false) [0] := by
  rintro (hn | ⟨δ, hm⟩)
  · obtain ⟨n, hn, hr⟩ := reach_forbiddenRoot_iff.mpr hn
    exact rawEnvelope_avoids
      (hr.mem_of_closed rawEnvelope_closed (Or.inr ⟨[], rfl⟩)) hn
  · obtain ⟨a, ha, _⟩ := mem_leastClosure.mp hm
    exact no_facts ha

/-- The naive cut `extractRawJ` stops early at `1`. -/
theorem rawJ_one : extractRawJ arrow antecedent consequent (false, false) [0, 1] = some 1 := by
  apply (extractRawJ_eq_some_iff _ _ _).mpr
  refine ⟨raw_one_unsupported, by decide, ?_⟩
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  exact raw_root_supported

/-- The first rejected cut `firstRej` of `extractedInstance` is `2`. -/
theorem enrichedJ_two :
    (extractedInstance arrow antecedent consequent (false, false) (true, true)).firstRej [0, 1] =
      some 2 := by
  apply (TwoWordInstance.firstRej_eq_some_iff _ _ _).mpr
  refine ⟨?_, by decide, ?_⟩
  · apply (extractedInstance_rej_iff _ _ _ _).mpr
    exact ⟨fun h => unitDead_not_live h source_live,
      fun h => condU_iff.mp condU false false _ h source_live⟩
  · intro i hi hr
    exact ((extractedInstance_rej_iff _ _ _ _).mp hr).2 (head_prefix_supported i hi)

/-- The head event occurs at `(0, 2)`, past `extractRawJ = 1` and at `firstRej = 2`. -/
theorem head_at_two :
    (extractedInstance arrow antecedent consequent (false, false) (true, true)).HeadEvent
      [] [0, 1] 0 2 := by
  obtain ⟨e, he, i, hi, hh⟩ :=
    (extractedInstance_head (false, false) (true, true) [] [0, 1]).mpr head_moves
  have he0 : e = 0 := by simp at he; omega
  subst e
  have hi2 : i = 2 := by
    have hd := congrArg List.length hh.aligned.drop_eq
    simp only [List.drop_nil, List.length_nil, List.length_drop, List.length_cons] at hd
    simp at hi
    omega
  subst i
  exact hh

/-- Even under (U), the definedness of `firstRej` is necessary for `Event`: `[0]` is not unit-dead
and has reflexive summary overlap, yet `firstRej [0] = none`. -/
theorem event_premise_needed :
    ¬ UnitDead arrow antecedent (false, false) [0] ∧
    (Automata.P (signedSys arrow antecedent) (false, false) [] ∩
      Automata.Q (signedSys arrow antecedent) (false, false) []).Nonempty ∧
    ¬ ∃ e i, (extractedInstance arrow antecedent consequent (false, false) (false, false)).Event
      [0] [0] e i := by
  refine ⟨raw_one_unsupported, ?_, ?_⟩
  · refine ⟨(false, false), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩ <;>
      simp only [Automata.P_nil, Automata.Q_nil, Automata.mem_up, Automata.mem_down] <;>
      exact Automata.D_refl _ _
  · rintro ⟨e, i, ⟨_, ⟨j, hj, _⟩, _⟩⟩
    have hsome :
        ((extractedInstance arrow antecedent consequent (false, false) (false, false)).firstRej
          [0]).isSome = true := by
      rw [Option.mem_def.mp hj]
      rfl
    have hdead : RootDead arrow consequent (false, false) [0] :=
      head_prefix_supported 1 (by decide)
    exact ((extractedInstance_firstRej_isSome _ _ _).mp hsome).2 hdead

/-- Condition (I0) holds on `(antecedent, consequent)`, so only (II) fails. -/
theorem condI0 : CondI0 arrow antecedent consequent := by
  intro b hb
  obtain ⟨a, ha, _⟩ := mem_leastClosure.mp hb
  cases ha <;> simp_all [consequent]

/-- Condition (II) fails on `(antecedent, consequent)`. -/
theorem not_condII : ¬ CondII arrow antecedent consequent := by
  intro h
  exact (condII_iff_no_holes antecedent_sat condU).mp h
    (false, false) (true, true) ⟨[], [0, 1], hole⟩

/-- Existential entailment fails on `(antecedent, consequent)`. -/
theorem not_entails : ¬ ExistsEntailsT arrow antecedent consequent :=
  fun h => not_condII (condII_of_existsEntailsT h)

/-- Consequent `x ≤ y` over a ternary alphabet. -/
def ternaryConsequent : List (LitT 3 (Bool ⊕ Unit)) :=
  [.le (.inl false) (.inl true)]

/-- Condition (U) holds for `([], ternaryConsequent)`. -/
theorem ternary_condU : CondU LeafHornExamples.ternaryVariance [] ternaryConsequent := by
  intro _ _ _ hb
  cases hb <;> simp_all [ternaryConsequent]

/-- Both systems in the ternary example are satisfiable. -/
theorem ternary_satisfiable :
    (∃ ρ : Bool → Tree 3, SatT LeafHornExamples.ternaryVariance ρ []) ∧
    (∃ ρ, SatT LeafHornExamples.ternaryVariance ρ ternaryConsequent) :=
  ⟨⟨fun _ => Tree.bot, by simp [SatT]⟩,
   ⟨fun _ => Tree.bot, by simp [SatT, HoldsT, ternaryConsequent, treeLe_refl]⟩⟩

/-- `([2], [2])` is a hole of the ternary extracted instance. -/
theorem ternary_hole :
    (extractedInstance LeafHornExamples.ternaryVariance [] ternaryConsequent
      (false, false) (true, false)).IsHole [2] [2] := by
  let ρ : Bool → Tree 3 := fun v => if v then Tree.bot else Tree.top
  have hs : IsSolution LeafHornExamples.ternaryVariance []
      (configSet LeafHornExamples.ternaryVariance ρ) :=
    (sat_iff_isSolution _).mp (by simp [SatT])
  have hp : (false, false, [2]) ∈ configSet LeafHornExamples.ternaryVariance ρ := by
    simp [configSet, ρ]
  apply (extractedInstance_isHole_iff _ _ ternary_satisfiable.1 ternary_condU _ _).mpr
  refine ⟨⟨_, hs, hp⟩, Relation.ReflTransGen.single (.copyPlus (by simp [ternaryConsequent])), ?_⟩
  intro h
  have hq := seedClosure_subset hs hp h
  simp [configSet, ρ] at hq

/-- The ternary extracted instance satisfies `ForcedHeads` and `HasHole`. -/
theorem ternary_hypotheses :
    (extractedInstance LeafHornExamples.ternaryVariance [] ternaryConsequent (false, false)
      (true, false)).ForcedHeads ∧
    (extractedInstance LeafHornExamples.ternaryVariance [] ternaryConsequent (false, false)
      (true, false)).HasHole :=
  ⟨extractedInstance_forcedHeads _ _, [2], [2], ternary_hole⟩

/-- Over the empty alphabet, `firstRej [] = some 0` for empty systems. -/
theorem nullary_firstRej :
    (extractedInstance (n := 0) (fun _ => false) ([] : List (LitT 0 Unit))
      ([] : List (LitT 0 (Unit ⊕ Unit))) ((), false) ((), false)).firstRej [] = some 0 := by
  apply (TwoWordInstance.firstRej_eq_some_iff _ _ _).mpr
  exact ⟨MembershipExamples.nullary_reader_rej, by decide, by omega⟩

/-- `ForcedHeads` specializes at arity `0` without requiring an inhabited alphabet. -/
theorem nullary_forcedHeads :
    (extractedInstance (n := 0) (fun _ => false) ([] : List (LitT 0 Unit))
      ([] : List (LitT 0 (Unit ⊕ Unit))) ((), false) ((), false)).ForcedHeads :=
  extractedInstance_forcedHeads _ _

end ExtractExamples

namespace DecideMixedExamples

open LeafHornExamples ConditionsExamples

/-- A valid mixed-variance entailment without joint parity passes `BoundedEntailsAt` at every
length bound `L`. -/
theorem mixed_positive (L : ℕ) :
    (¬ ∃ s : Bool ⊕ Unit → Bool,
      ∀ i : Fin 3, s (.inl true) = Bool.xor (s (.inl false)) (ternaryVariance i)) ∧
    BoundedEntailsAt L ternaryVariance ternaryLit embedded :=
  ⟨embedded_no_joint_parity, boundedEntailsAt_of_entails L embedded_entails⟩

/-- The invalid empty-antecedent variant fails `BoundedEntailsAt L` for every complete bound `L`. -/
theorem mixed_negative (L : ℕ)
    (complete : ∀ p q, (extractedInstance ternaryVariance [] embedded p q).HasHole →
      (extractedInstance ternaryVariance [] embedded p q).BoundedHole L) :
    (¬ ∃ s : Bool ⊕ Unit → Bool, ∀ i : Fin 3,
      s (.inl true) = Bool.xor (s (.inl false)) (ternaryVariance i)) ∧
    ¬ BoundedEntailsAt L ternaryVariance [] embedded :=
  ⟨embedded_empty_no_joint_parity, fun h => embedded_empty_not_entails
    ((existsEntailsT_iff_boundedAt L ternaryVariance [] embedded complete).mpr h)⟩

/-- Explicit hole of total length `2` in `(antecedent, consequent)`. -/
theorem extracted_bounded_hole :
    (extractedInstance ExtractExamples.arrow ExtractExamples.antecedent ExtractExamples.consequent
      (false, false) (true, true)).BoundedHole 2 :=
  (TwoWordInstance.boundedHole_iff _ _).mpr
    ⟨[], [0, 1], ExtractExamples.hole, by decide⟩

/-- `BoundedEntailsAt 2` already detects failure on `(antecedent, consequent)`. -/
theorem extracted_bounded_false :
    ¬ BoundedEntailsAt 2 ExtractExamples.arrow
      ExtractExamples.antecedent ExtractExamples.consequent := by
  rintro (hn | ⟨_, _, _, hh⟩)
  · exact hn ExtractExamples.antecedent_sat
  · exact hh (false, false) (true, true) extracted_bounded_hole

/-- Kernel evaluation of `BoundedHole 4` on `SelfGuardExamples.pending`. -/
theorem transported_search_positive :
    decide (SelfGuardExamples.pending.BoundedHole 4) = true := by
  decide +kernel

/-- Kernel evaluation rejecting `SelfGuardExamples.uniqueBlocked.BoundedHole 1`. -/
theorem transported_search_negative :
    decide (SelfGuardExamples.uniqueBlocked.BoundedHole 1) = false := by
  decide +kernel

/-- `SelfGuardExamples.pending` inhabits `ForcedHeads` and `HasHole`. -/
theorem short_hypotheses_nonvacuous :
    SelfGuardExamples.pending.ForcedHeads ∧ SelfGuardExamples.pending.HasHole :=
  ⟨SelfGuardExamples.pending_hypotheses.1, SelfGuardExamples.pending_hypotheses.2.1⟩

end DecideMixedExamples

namespace DeciderExamples

open LeafHornExamples ConditionsExamples

/-- `decideExistsEntails` accepts the mixed-variance entailment without joint parity. -/
theorem decision_positive :
    @decide _ (decideExistsEntails ternaryVariance ternaryLit embedded) = true :=
  (decideExistsEntails_correct ternaryVariance ternaryLit embedded).mpr embedded_entails

/-- `decideExistsEntails` rejects the empty-antecedent variant. -/
theorem decision_negative :
    @decide _ (decideExistsEntails ternaryVariance [] embedded) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact embedded_empty_not_entails ((decideExistsEntails_correct ternaryVariance [] embedded).mp h)

/-- `decideExistsEntails` accepts a unary contravariant constructor entailment. -/
theorem unary_positive :
    @decide _ (decideExistsEntails (fun _ : Fin 1 => true)
      ([.leF () (fun _ => ())] : List (LitT 1 Unit))
      ([.leF (.inl ()) (fun _ => .inl ())] : List (LitT 1 (Unit ⊕ Unit)))) = true := by
  apply (decideExistsEntails_correct _ _ _).mpr
  intro ρ _ hρ
  refine ⟨fun _ => Tree.bot, fun _ => trivial, ?_⟩
  simpa [SatT, HoldsT, Function.comp_def] using hρ

/-- Positive nullary entailment evaluated via `decideExistsEntails_nullary_agrees`. -/
theorem nullary_positive :
    @decide _ (decideExistsEntails Fin.elim0 ([.eqBot 0, .eqTop 1] : List (LitT 0 (Fin 2)))
      ([.le (.inl 0) (.inr ()), .le (.inr ()) (.inl 1),
        .fLe Fin.elim0 (.inr ()), .leF (.inr ()) Fin.elim0,
        .eqBot (.inl 0), .eqTop (.inl 1)] : List (LitT 0 (Fin 2 ⊕ Unit)))) = true := by
  rw [decideExistsEntails_nullary_agrees]
  decide +kernel

/-- Negative nullary entailment evaluated via `decideExistsEntails_nullary_agrees`. -/
theorem nullary_negative :
    @decide _ (decideExistsEntails Fin.elim0 ([] : List (LitT 0 (Fin 2)))
      ([.le (.inl 0) (.inr ()), .le (.inr ()) (.inl 1),
        .fLe Fin.elim0 (.inr ()), .leF (.inr ()) Fin.elim0,
        .eqBot (.inl 0), .eqTop (.inl 1)] : List (LitT 0 (Fin 2 ⊕ Unit)))) = false := by
  rw [decideExistsEntails_nullary_agrees]
  decide +kernel

/-- Kernel evaluation of ternary bounded hole search with nonempty `selfAdmit`. -/
theorem ternary_search_positive :
    decide (NonMortalExamples.ternaryPending.BoundedHole 4) = true := by
  decide +kernel

/-- Kernel evaluation of empty-alphabet bounded hole search with nonempty `selfAdmit`. -/
theorem nullary_search_positive :
    decide (BoundExamples.emptyInstance.BoundedHole 0) = true := by
  decide +kernel

end DeciderExamples

end DeciENSSE.Core.Mixed
