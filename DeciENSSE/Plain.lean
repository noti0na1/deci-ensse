import DeciENSSE.NSSE

/-! # Plain entailment in the three tree classes

Plain entailment `φ ⊨ x ≤ y` is existential entailment with no hidden variables and consequent
`x ≤ y` (`query`). Because the consequent admits the constant solution `x = y = ⊥` in every tree
class, the general transfer theorems specialize cleanly: regular and arbitrary plain entailment
coincide (`existsEntailsReg_query_iff`), and finite plain entailment holds if and only if the
antecedent has no finite solution or arbitrary plain entailment holds
(`existsEntailsFin_query_iff`). Here the antecedent is an arbitrary flat system, possibly
containing copy literals `u ≤ v`.

## Main declarations

- `satFin_toCoreFull`: finite satisfiability of a flat system in the core syntax.
- `existsEntailsReg_query_iff`, `existsEntailsFin_query_iff`: class transfer for plain entailment.
-/

namespace DeciENSSE

variable {n k : ℕ}

/-- A flat system is finitely satisfiable in the core syntax if and only if it has a solution in
`FTree n`. -/
theorem satFin_toCoreFull (c : Fin n → Bool) (φ : EConstraint n k) :
    Core.Full.SatFin c (φ.map toCoreFull) ↔ ∃ ρ : V k → FTree n, ESat c (FTree.toTree ∘ ρ) φ := by
  simp only [Core.Full.satFin_iff_exists, sat_toCoreFull]

/-- The consequent `x ≤ y` admits the finite solution `x = y = ⊥`. -/
theorem satFin_query (c : Fin n → Bool) (x y : V k) :
    Core.Full.SatFin c (splitFull (query (n := n) x y)) := by
  refine ⟨fun _ => Tree.bot, fun _ => ⟨FTree.bot, rfl⟩, ?_⟩
  have he : (fun _ : Fin k ⊕ Fin 0 => (Tree.bot : Tree n)) =
      Sum.elim (fun _ => Tree.bot) (fun _ => Tree.bot) := by
    funext v; cases v <;> rfl
  rw [he, sat_splitFull, sat_query]
  exact treeLe_refl c _

/-- **Regular plain entailment.** Regular and arbitrary plain entailment coincide. -/
theorem existsEntailsReg_query_iff (c : Fin n → Bool) (φ : EConstraint n k) (x y : V k) :
    ExistsEntailsReg c φ (query x y) ↔ ExistsEntails c φ (query x y) := by
  rw [existsEntailsReg_iff_core, existsEntails_iff_core]
  exact Core.Mixed.existsEntailsTReg_iff_existsEntailsT _ _ _

/-- **Finite plain entailment.** Finite plain entailment holds if and only if the antecedent has no
finite solution or arbitrary plain entailment holds. -/
theorem existsEntailsFin_query_iff (c : Fin n → Bool) (φ : EConstraint n k) (x y : V k) :
    ExistsEntailsFin c φ (query x y) ↔
      (¬ ∃ ρ : V k → FTree n, ESat c (FTree.toTree ∘ ρ) φ) ∨ ExistsEntails c φ (query x y) := by
  rw [existsEntailsFin_iff_core, existsEntails_iff_core,
    Core.Mixed.existsEntailsTFin_iff_not_satFin_or, satFin_toCoreFull]
  exact or_congr_right (and_iff_right (satFin_query c x y))

end DeciENSSE
