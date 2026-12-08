import DeciENSSE.Examples.Public

/-! # Necessity of both finite-satisfiability tests

Over finite trees, entailment holds if and only if the antecedent has no finite solution, or the
consequent has a finite solution and arbitrary-tree entailment holds
(`Core.Mixed.existsEntailsTFin_iff_not_satFin_or`). Two constructor fixed-point systems show that
both finite-satisfiability tests are indispensable at every positive arity and variance:

- `cycle_classes`: with no visible variables, the empty antecedent entails a hidden fixed point
  `z = f(z, …, z)` over arbitrary and regular trees, but fails over finite trees because the
  consequent has no finite solution.
- `cycleBottom_classes`: a visible fixed point does not entail `x = ⊥` over arbitrary or regular
  trees, but holds vacuously over finite trees because the antecedent has no finite solution.

The unique solution of `v = f(v, …, v)` is `(RGraph.allF n).unfold` (`cycle_unique`). Top-free
variants exhibit the same separation over `{⊥, f}`.

## Main declarations

- `cycle_at`, `cycleTopFree_at`: the fixed-point equation `v = f(v, …, v)` as two flat literals.
- `cycle_unique`, `cycle_sat_iff`, `cycle_finite_unsatisfiable`: uniqueness and non-finiteness of
  the all-constructor fixed point.
- `cycle_classes`, `cycleBottom_classes`, `cycle_classes_topFree`, `cycleBottom_classes_topFree`:
  separation across the three tree classes in both signatures.
-/

namespace DeciENSSE.Examples

/-- Constructor fixed point `v = f(v, …, v)` at variable `v`, generalizing `unaryCycle`. -/
def cycle_at {n k : ℕ} (v : V k) : EConstraint n k :=
  [.leF v (fun _ => v), .fLe (fun _ => v) v]

/-- Constructor fixed point `v = f(v, …, v)` over `{⊥, f}`. -/
def cycleTopFree_at {n k : ℕ} (v : V k) : BFConstraint n k :=
  [.leF v (fun _ => v), .fLe (fun _ => v) v]

/-- The unique constructor fixed point at any arity and variance is `(RGraph.allF n).unfold`. -/
theorem cycle_unique {n : ℕ} (c : Fin n → Bool) (t : Tree n) :
    (Tree.Le c t (Tree.node fun _ => t) ∧ Tree.Le c (Tree.node fun _ => t) t) ↔
      t = (RGraph.allF n).unfold := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have he := treeLe_antisymm hlo hhi
    ext1 w
    rw [RGraph.allF_unfold_fn]
    induction w with
    | nil => exact congrArg (fun u : Tree n => u.fn []) he
    | cons i w ih =>
      calc
        t.fn (i :: w) = t.fn w := congrArg (fun u : Tree n => u.fn (i :: w)) he
        _ = some Sym.f := ih
  · rintro rfl
    rw [← RGraph.allF_unfold_node]
    exact ⟨treeLe_refl _ _, treeLe_refl _ _⟩

/-- `cycle_at v` holds if and only if `ρ v = (RGraph.allF n).unfold`. -/
theorem cycle_sat_iff {n k : ℕ} (c : Fin n → Bool) (ρ : V k → Tree n) (v : V k) :
    ESat c ρ (cycle_at v) ↔ ρ v = (RGraph.allF n).unfold := by
  simpa [ESat, cycle_at, ELit.holds, Function.comp_def] using cycle_unique c (ρ v)

/-- At positive arity, `cycle_at v` has no finite solution at any variance. -/
theorem cycle_finite_unsatisfiable {n k : ℕ} (hn : 1 ≤ n) (c : Fin n → Bool)
    (ρ : V k → FTree n) (v : V k) : ¬ ESat c (FTree.toTree ∘ ρ) (cycle_at v) := by
  intro h
  exact Core.Mixed.allF_not_finite ⟨0, hn⟩ ⟨ρ v, (cycle_sat_iff c _ v).mp h⟩

/-- Empty antecedent entailing a hidden fixed point: holds over arbitrary and regular trees, fails
over finite trees. -/
theorem cycle_classes {n : ℕ} (hn : 1 ≤ n) (c : Fin n → Bool) :
    ExistsEntails (k := 0) (h := 1) c [] (cycle_at 0) ∧
    ExistsEntailsReg (k := 0) (h := 1) c [] (cycle_at 0) ∧
    ¬ ExistsEntailsFin (k := 0) (h := 1) c [] (cycle_at 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro _ _
    exact ⟨fun _ => (RGraph.allF n).unfold, (cycle_sat_iff _ _ _).mpr rfl⟩
  · intro _ _
    exact ⟨fun _ => RGraph.allF n, (cycle_sat_iff _ _ _).mpr rfl⟩
  · intro H
    obtain ⟨σ, hs⟩ := H Fin.elim0 (by simp [ESat])
    exact Core.Mixed.allF_not_finite ⟨0, hn⟩ ⟨σ 0, (cycle_sat_iff c _ 0).mp hs⟩

/-- Visible fixed point entailing `x = ⊥`: fails over arbitrary and regular trees, holds vacuously
over finite trees. -/
theorem cycleBottom_classes {n : ℕ} (hn : 1 ≤ n) (c : Fin n → Bool) :
    ¬ ExistsEntails (k := 1) (h := 0) c (cycle_at 0) [.eqBot (Fin.castAdd 0 0)] ∧
    ¬ ExistsEntailsReg (k := 1) (h := 0) c (cycle_at 0) [.eqBot (Fin.castAdd 0 0)] ∧
    ExistsEntailsFin (k := 1) (h := 0) c (cycle_at 0) [.eqBot (Fin.castAdd 0 0)] := by
  have hne : (RGraph.allF n).unfold ≠ Tree.bot := by
    rw [RGraph.allF_unfold_node]
    exact Tree.node_ne_bot _
  refine ⟨?_, ?_, ?_⟩
  · intro H
    obtain ⟨_, hs⟩ := H (fun _ => (RGraph.allF n).unfold) ((cycle_sat_iff _ _ _).mpr rfl)
    exact hne (hs _ (List.mem_singleton_self _))
  · intro H
    obtain ⟨_, hs⟩ := H (fun _ => RGraph.allF n) ((cycle_sat_iff _ _ _).mpr rfl)
    exact hne (hs _ (List.mem_singleton_self _))
  · intro ρ hs
    exact (cycle_finite_unsatisfiable hn c ρ 0 hs).elim

/-- Hidden fixed-point separation over `{⊥, f}` across all three tree classes. -/
theorem cycle_classes_topFree {n : ℕ} (hn : 1 ≤ n) :
    ExistsEntailsTopFree (k := 0) (h := 1) [] (cycleTopFree_at (n := n) 0) ∧
    ExistsEntailsTopFreeReg (k := 0) (h := 1) [] (cycleTopFree_at (n := n) 0) ∧
    ¬ ExistsEntailsTopFreeFin (k := 0) (h := 1) [] (cycleTopFree_at (n := n) 0) := by
  have htf : TopFree (RGraph.allF n).unfold := by
    intro w
    rw [RGraph.allF_unfold_fn]
    decide
  refine ⟨?_, ?_, ?_⟩
  · intro _ _ _
    exact ⟨fun _ => (RGraph.allF n).unfold, fun _ => htf, (cycle_sat_iff _ _ _).mpr rfl⟩
  · intro _ _ _
    exact ⟨fun _ => RGraph.allF n, fun _ => htf, (cycle_sat_iff _ _ _).mpr rfl⟩
  · intro H
    obtain ⟨σ, _, hs⟩ := H Fin.elim0 (fun v => Fin.elim0 v) (by simp [BFSat, ESat])
    exact Core.Mixed.allF_not_finite ⟨0, hn⟩ ⟨σ 0, (cycle_sat_iff (fun _ => false) _ 0).mp hs⟩

/-- Visible fixed-point separation over `{⊥, f}` across all three tree classes. -/
theorem cycleBottom_classes_topFree {n : ℕ} (hn : 1 ≤ n) :
    ¬ ExistsEntailsTopFree (k := 1) (h := 0) (cycleTopFree_at (n := n) 0)
      [.eqBot (Fin.castAdd 0 0)] ∧
    ¬ ExistsEntailsTopFreeReg (k := 1) (h := 0) (cycleTopFree_at (n := n) 0)
      [.eqBot (Fin.castAdd 0 0)] ∧
    ExistsEntailsTopFreeFin (k := 1) (h := 0) (cycleTopFree_at (n := n) 0)
      [.eqBot (Fin.castAdd 0 0)] := by
  have htf : TopFree (RGraph.allF n).unfold := by
    intro w
    rw [RGraph.allF_unfold_fn]
    decide
  have hne : (RGraph.allF n).unfold ≠ Tree.bot := by
    rw [RGraph.allF_unfold_node]
    exact Tree.node_ne_bot _
  refine ⟨?_, ?_, ?_⟩
  · intro H
    obtain ⟨_, _, hs⟩ := H (fun _ => (RGraph.allF n).unfold) (fun _ => htf)
      ((cycle_sat_iff _ _ _).mpr rfl)
    exact hne (hs _ (List.mem_singleton_self _))
  · intro H
    obtain ⟨_, _, hs⟩ := H (fun _ => RGraph.allF n) (fun _ => htf)
      ((cycle_sat_iff _ _ _).mpr rfl)
    exact hne (hs _ (List.mem_singleton_self _))
  · intro ρ _ hs
    exact (cycle_finite_unsatisfiable hn (fun _ => false) ρ 0 hs).elim

end DeciENSSE.Examples
