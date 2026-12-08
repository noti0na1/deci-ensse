import Mathlib.Tactic.FinCases
import DeciENSSE.Examples.Public

/-! # Subtrees below a bound: the shift closure

For a binary covariant constructor `f`, the consequent `∃ z. x ≤ z ∧ z ≤ y ∧ z ≤ f(z, z)` of
`DeciENSSE.Examples.Public` holds if and only if `x` is top-free and every subtree of `x` lies
below `y` (`shift_iff_subtrees_full`), where `subtreeBot x p` returns the subtree at `p` or `⊥`
when `p` lies outside the domain of `x`. Top-freeness of `x` is necessary: at `x = y = ⊤`, every
subtree lies below `y`, yet no witness exists (`shift_top_counterexample`).

For top-free `x`, the *shift closure* `shiftClosure x` (the join of all subtrees of `x`) has as
constructor positions the suffix closure of the constructor positions of `x`
(`shiftClosure_positions`); it is the least witness whenever one exists
(`shiftClosure_least_witness`). Consequently, for top-free `x` and `y`, the consequent holds if
and only if every suffix of a constructor position of `x` is a constructor position of `y`
(`shift_iff_suffixes`).

The countermodel `subtreeCountermodel = f(f(⊥, f(⊥, ⊥)), ⊥)` has constructor positions `ε`, `0`,
and `01`, missing the suffix `1` (`subtreeCountermodel_suffix_failure`).

## Main declarations

- `ctorPositions`, `suffixClosure`, `subtreeBot`, `subtreeBot_positions`: constructor positions,
  suffix closure, and `⊥`-padded subtrees.
- `shiftClosure`, `shiftClosure_positions`, `shiftClosure_lub`, `shiftClosure_closed`,
  `shiftClosure_least_witness`: the shift closure as least witness.
- `shift_iff_subtrees`, `shift_iff_subtrees_full`, `shift_iff_subtrees_variance`,
  `shift_closed_iff`, `shift_iff_suffixes`: subtree and suffix characterizations.
- `shift_top_counterexample`: necessity of top-freeness of `x`.
- `subtreeCountermodel_positions`, `subtreeCountermodel_suffix_failure`, `phiThree_not_entails`,
  `phiThree_not_entails_topFree`: countermodel analysis.
-/

namespace DeciENSSE.Examples

open Core.Full

/-- Set of constructor positions of a tree `t`. -/
def ctorPositions {n : ℕ} (t : Tree n) : Set (List (Fin n)) := {w | t.fn w = some Sym.f}

/-- Suffix closure of a word language `L`. -/
def suffixClosure {α : Type*} (L : Set (List α)) : Set (List α) := {w | ∃ p, p ++ w ∈ L}

/-- Subtree at path `p`, defaulting to `⊥` when `p` lies outside the domain of `t`. -/
def subtreeBot {n : ℕ} (t : Tree n) (p : List (Fin n)) : Tree n :=
  (t.subtree p).getD Tree.bot

/-- Constructor positions of `subtreeBot t p` are words `w` with `p ++ w ∈ ctorPositions t`. -/
theorem subtreeBot_positions {n : ℕ} (t : Tree n) (p w : List (Fin n)) :
    w ∈ ctorPositions (subtreeBot t p) ↔ p ++ w ∈ ctorPositions t := by
  cases hs : t.subtree p with
  | none =>
    have hn : ¬ (t.fn p).isSome := by
      rw [← Tree.subtree_isSome_iff, hs]
      simp
    have hw : t.fn (p ++ w) ≠ some Sym.f := by
      intro h
      exact hn (t.domain_append_left p w (by simp [h]))
    simp only [subtreeBot, hs, Option.getD_none, ctorPositions, Set.mem_ofPred_eq]
    cases w <;> simp_all
  | some u =>
    simp only [subtreeBot, hs, Option.getD_some, ctorPositions, Set.mem_ofPred_eq,
      Tree.subtree_fn hs]

/-- Every subtree of a top-free tree is top-free. -/
theorem subtreeBot_topFree {n : ℕ} {t : Tree n} (ht : TopFree t) (p : List (Fin n)) :
    TopFree (subtreeBot t p) := by
  cases hs : t.subtree p with
  | none => simp [subtreeBot, hs]
  | some u =>
    intro w
    simpa only [subtreeBot, hs, Option.getD_some, Tree.subtree_fn hs] using ht (p ++ w)

/-- For a top-free tree, `AC.nonBotCone t` coincides with `ctorPositions t`. -/
theorem topFree_nonBotCone {n : ℕ} {t : Tree n} (ht : TopFree t) (w : List (Fin n)) :
    w ∈ AC.nonBotCone t ↔ w ∈ ctorPositions t := by
  induction w generalizing t with
  | nil =>
    rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩
    · simp [ctorPositions]
    · exact (ht [] rfl).elim
    · simp [ctorPositions]
  | cons i w ih =>
    rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩
    · simp [ctorPositions]
    · exact (ht [] rfl).elim
    · simpa [AC.nonBotCone_node, ctorPositions] using ih ((TopFree.node_iff a).mp ht i)

/-- Constructor positions of any tree form a prefix-closed set. -/
def constructorPrefix {n : ℕ} (t : Tree n) : Descriptive.tree (Fin n) where
  val := ctorPositions t
  property := by
    intro u i (h : t.fn (u ++ [i]) = some Sym.f)
    exact (t.child_isSome_iff u i).mp (by simp [h])

/-- The suffix closure of a prefix-closed language is prefix-closed. -/
def suffixPrefix {n : ℕ} (P : Descriptive.tree (Fin n)) : Descriptive.tree (Fin n) where
  val := suffixClosure P
  property := by
    rintro u a ⟨p, hp⟩
    exact ⟨p, Descriptive.Tree.mem_of_append (y := [a]) (by simpa [List.append_assoc] using hp)⟩

/-- Shift closure of `x`: the top-free tree whose constructor positions are
`suffixClosure (ctorPositions x)`. -/
noncomputable def shiftClosure (x : Tree 2) : Tree 2 :=
  AC.realize ⟨suffixPrefix (constructorPrefix x), ⊤, fun _ => Or.inr trivial⟩

/-- `shiftClosure x` is top-free. -/
theorem shiftClosure_topFree (x : Tree 2) : TopFree (shiftClosure x) := by
  intro w hw
  have ha : AC.topCone (shiftClosure x) w := ⟨w, List.prefix_refl w, hw⟩
  exact (AC.realize_observations _ w).2.mp ha trivial

/-- Constructor positions of `shiftClosure x` are `suffixClosure (ctorPositions x)`. -/
theorem shiftClosure_positions (x : Tree 2) :
    ctorPositions (shiftClosure x) = suffixClosure (ctorPositions x) := by
  ext w
  rw [← topFree_nonBotCone (shiftClosure_topFree x), shiftClosure, AC.nonBotCone_realize]
  rfl

/-- For top-free `x`, `shiftClosure x` is the join of all subtrees of `x` (even when `y` contains
`⊤`). -/
theorem shiftClosure_lub {x : Tree 2} (hx : TopFree x) (y : Tree 2) :
    shiftClosure x ≤ y ↔ ∀ p, subtreeBot x p ≤ y := by
  have lower (p) : subtreeBot x p ≤ shiftClosure x := by
    apply TopFree.le_of_constructor_subset (subtreeBot_topFree hx p)
    intro w hw
    change w ∈ ctorPositions (shiftClosure x)
    rw [shiftClosure_positions]
    exact ⟨p, (subtreeBot_positions x p w).mp hw⟩
  constructor
  · exact fun h p => le_trans (lower p) h
  · intro h
    apply (AC.order_iff _ _).mpr
    constructor
    · intro w hw
      have hp := (topFree_nonBotCone (shiftClosure_topFree x) w).mp hw
      rw [shiftClosure_positions] at hp
      obtain ⟨p, hp⟩ := hp
      exact ((AC.order_iff _ _).mp (h p)).1
        ((topFree_nonBotCone (subtreeBot_topFree hx p) w).mpr
          ((subtreeBot_positions x p w).mpr hp))
    · intro w _
      apply (AC.nonBotCone_dual _ w).mpr
      rintro ⟨p, _, hp⟩
      exact shiftClosure_topFree x p hp

/-- `shiftClosure x` satisfies the self-bound `shiftClosure x ≤ f(shiftClosure x, shiftClosure x)`.
-/
theorem shiftClosure_closed (x : Tree 2) :
    shiftClosure x ≤ Tree.node (fun _ => shiftClosure x) := by
  apply TopFree.le_of_constructor_subset (shiftClosure_topFree x)
  intro w hw
  cases w with
  | nil => rfl
  | cons i w =>
    change w ∈ ctorPositions (shiftClosure x)
    change i :: w ∈ ctorPositions (shiftClosure x) at hw
    rw [shiftClosure_positions] at hw ⊢
    obtain ⟨p, hp⟩ := hw
    exact ⟨p ++ [i], by simpa [List.append_assoc] using hp⟩

/-- Any witness `z` of `x ≤ z ≤ y ∧ z ≤ f(z, z)` forces every subtree of `x` below `y`. -/
theorem shift_witness_bounds {x y z : Tree 2}
    (h : x ≤ z ∧ z ≤ y ∧ z ≤ Tree.node (fun _ => z)) :
    ∀ p, subtreeBot x p ≤ y := by
  have hz := TopFree.of_le_node h.2.2
  have hx := TopFree.mono hz h.1
  have step : ∀ i w, i :: w ∈ ctorPositions z → w ∈ ctorPositions z := fun i w hw =>
    TopFree.constructor_subset_of_le ((TopFree.node_iff _).mpr (fun _ => hz)) h.2.2 (i :: w) hw
  have strip : ∀ p w, p ++ w ∈ ctorPositions z → w ∈ ctorPositions z := by
    intro p
    induction p with
    | nil => exact fun _ hw => hw
    | cons i p ih => exact fun w hw => ih w (step i (p ++ w) hw)
  intro p
  apply le_trans _ h.2.1
  apply TopFree.le_of_constructor_subset (subtreeBot_topFree hx p)
  intro w hw
  exact strip p w (TopFree.constructor_subset_of_le hz h.1 (p ++ w)
    ((subtreeBot_positions x p w).mp hw))

/-- **Subtree characterization (top-free `x`).** For top-free `x`, the consequent has a witness if
and only if every subtree of `x` lies below `y`. -/
theorem shift_iff_subtrees {x : Tree 2} (hx : TopFree x) (y : Tree 2) :
    (∃ z, x ≤ z ∧ z ≤ y ∧ z ≤ Tree.node (fun _ => z)) ↔
      ∀ p, subtreeBot x p ≤ y := by
  constructor
  · rintro ⟨_, hz⟩
    exact shift_witness_bounds hz
  · intro h
    refine ⟨shiftClosure x, ?_, (shiftClosure_lub hx y).mpr h, shiftClosure_closed x⟩
    apply TopFree.le_of_constructor_subset hx
    intro w hw
    change w ∈ ctorPositions (shiftClosure x)
    rw [shiftClosure_positions]
    exact ⟨[], hw⟩

/-- **Subtree characterization (general `x`).** The consequent has a witness if and only if `x` is
top-free and every subtree of `x` lies below `y`. -/
theorem shift_iff_subtrees_full (x y : Tree 2) :
    (∃ z, x ≤ z ∧ z ≤ y ∧ z ≤ Tree.node (fun _ => z)) ↔
      TopFree x ∧ ∀ p, subtreeBot x p ≤ y := by
  constructor
  · rintro ⟨_, hz⟩
    exact ⟨TopFree.mono (TopFree.of_le_node hz.2.2) hz.1, shift_witness_bounds hz⟩
  · rintro ⟨hx, h⟩
    exact (shift_iff_subtrees hx y).mpr h

/-- On top-free trees, `z ≤ f(z, z)` holds if and only if every subtree of `z` lies below `z`. -/
theorem shift_closed_iff {z : Tree 2} (hz : TopFree z) :
    z ≤ Tree.node (fun _ => z) ↔ ∀ p, subtreeBot z p ≤ z := by
  constructor
  · exact fun h => shift_witness_bounds ⟨le_rfl, le_rfl, h⟩
  · intro h
    obtain ⟨u, hzu, huz, hu⟩ := (shift_iff_subtrees hz z).mpr h
    rwa [le_antisymm huz hzu] at hu

/-- Subtree characterization written explicitly with `Tree.Le (fun _ => false)`. -/
theorem shift_iff_subtrees_variance {x : Tree 2} (hx : TopFree x) (y : Tree 2) :
    (∃ z, Tree.Le (fun _ => false) x z ∧ Tree.Le (fun _ => false) z y ∧
      Tree.Le (fun _ => false) z (Tree.node (fun _ => z))) ↔
    ∀ p, Tree.Le (fun _ => false) (subtreeBot x p) y := by
  simpa only [treeLe_false_iff_le] using shift_iff_subtrees hx y

/-- Whenever a witness exists, `shiftClosure x` is the least witness. -/
theorem shiftClosure_least_witness {x y : Tree 2} (hx : TopFree x)
    (he : ∃ z, x ≤ z ∧ z ≤ y ∧ z ≤ Tree.node (fun _ => z)) :
    (x ≤ shiftClosure x ∧ shiftClosure x ≤ y ∧
      shiftClosure x ≤ Tree.node (fun _ => shiftClosure x)) ∧
    ∀ z, (x ≤ z ∧ z ≤ y ∧ z ≤ Tree.node (fun _ => z)) → shiftClosure x ≤ z := by
  have lower : x ≤ shiftClosure x := by
    apply TopFree.le_of_constructor_subset hx
    intro w hw
    change w ∈ ctorPositions (shiftClosure x)
    rw [shiftClosure_positions]
    exact ⟨[], hw⟩
  refine ⟨⟨lower, (shiftClosure_lub hx y).mpr ((shift_iff_subtrees hx y).mp he),
    shiftClosure_closed x⟩, ?_⟩
  intro z hz
  exact (shiftClosure_lub hx z).mpr (shift_witness_bounds ⟨hz.1, le_rfl, hz.2.2⟩)

/-- **Suffix characterization.** For top-free `x` and `y`, the consequent has a witness if and only
if `suffixClosure (ctorPositions x) ⊆ ctorPositions y`. -/
theorem shift_iff_suffixes {x y : Tree 2} (hx : TopFree x) (hy : TopFree y) :
    (∃ z, x ≤ z ∧ z ≤ y ∧ z ≤ Tree.node (fun _ => z)) ↔
      suffixClosure (ctorPositions x) ⊆ ctorPositions y := by
  rw [shift_iff_subtrees hx, ← shiftClosure_lub hx y,
    TopFree.le_iff_constructor_subset (shiftClosure_topFree x) hy]
  change ctorPositions (shiftClosure x) ⊆ ctorPositions y ↔ _
  rw [shiftClosure_positions]

/-- Top-freeness of `x` is necessary: at `x = y = ⊤`, every subtree lies below `⊤` yet no witness
exists. -/
theorem shift_top_counterexample :
    (∀ p, subtreeBot (Tree.top : Tree 2) p ≤ Tree.top) ∧
    ¬ (∃ z : Tree 2, Tree.top ≤ z ∧ z ≤ Tree.top ∧ z ≤ Tree.node (fun _ => z)) := by
  refine ⟨fun _ => Tree.le_top _, ?_⟩
  rintro ⟨z, hz⟩
  have he : z = Tree.top := (Tree.top_le_iff _).mp hz.1
  exact TopFree.of_le_node hz.2.2 [] (he ▸ rfl)

/-- Constructor positions of `subtreeCountermodel` are `[]`, `[0]`, and `[0, 1]`. -/
theorem subtreeCountermodel_positions :
    ctorPositions subtreeCountermodel = {[], [0], [0, 1]} := by
  ext w
  rcases w with _ | ⟨i, _ | ⟨j, _ | ⟨k, w⟩⟩⟩
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals try fin_cases k
  all_goals simp [ctorPositions, subtreeCountermodel]
  all_goals cases w <;> simp

/-- The suffix `[1]` of `[0, 1]` is missing from `ctorPositions subtreeCountermodel`. -/
theorem subtreeCountermodel_suffix_failure :
    [1] ∈ suffixClosure (ctorPositions subtreeCountermodel) ∧
      [1] ∉ ctorPositions subtreeCountermodel := by
  rw [subtreeCountermodel_positions]
  exact ⟨⟨[0], by simp⟩, by simp⟩

/-- `x ≤ y ∧ x ≤ subtreeCountermodel` does not entail `subtreeBound` over `{⊥, f, ⊤}`. -/
theorem phiThree_not_entails :
    ¬ (∀ ρ : V 3 → Tree 2,
      (Tree.Le (fun _ => false) (ρ 0) (ρ 1) ∧
       Tree.Le (fun _ => false) (ρ 0) subtreeCountermodel) →
      ∃ σ : V 1 → Tree 2, ESat (fun _ => false) (join ρ σ) subtreeBound) := by
  intro H
  obtain ⟨σ, hs⟩ := H (fun _ => subtreeCountermodel) ⟨treeLe_refl _ _, treeLe_refl _ _⟩
  exact subtree_no_witness σ hs

/-- `x ≤ y ∧ x ≤ subtreeCountermodel` does not entail `subtreeBoundTopFree` over `{⊥, f}`. -/
theorem phiThree_not_entails_topFree :
    ¬ (∀ ρ : V 3 → Tree 2, (∀ v, TopFree (ρ v)) →
      (Tree.Le (fun _ => false) (ρ 0) (ρ 1) ∧
       Tree.Le (fun _ => false) (ρ 0) subtreeCountermodel) →
      ∃ σ : V 1 → Tree 2, (∀ v, TopFree (σ v)) ∧
        BFSat (join ρ σ) subtreeBoundTopFree) := by
  intro H
  obtain ⟨σ, _, hs⟩ := H (fun _ => subtreeCountermodel) (fun _ => subtreeCountermodel_topFree)
    ⟨treeLe_refl _ _, treeLe_refl _ _⟩
  exact subtree_no_witness σ hs

end DeciENSSE.Examples
