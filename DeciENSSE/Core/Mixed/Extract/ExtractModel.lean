import DeciENSSE.Core.Mixed.Extract.Extract

/-! # Countermodels from extracted holes

For a satisfiable antecedent under condition (U), any hole `(u, t)` of `extractedInstance c φ ψ p q`
yields an explicit countermodel to existential entailment. Because `(p, t)` is live in `φ` and
`(q, u) ∉ seedClosure c φ (p, t)` while `ψ` derives `(q, u)` from `(p, t)`, no Horn solution of `ψ`
restricts to `seedClosure c φ (p, t)` (`extractedInstance_hole_not_projected`), so decoding
`seedClosure c φ (p, t)` yields a model of `φ` with no hidden extension solving `ψ`
(`extractedInstance_hole_countermodel`).

## Main declarations

- `extractedInstance_hole_not_projected`: no solution of `ψ` restricts to the seed closure.
- `extractedInstance_hole_countermodel`: decoded countermodel assignment for `φ`.
-/

namespace DeciENSSE.Core.Mixed

open Core.Full

variable {n : ℕ} {X Z : Type*}
  [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
  {c : Fin n → Bool} {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}
  {p q : X × Bool} {u t : List (Fin n)}

/-- No Horn solution of `ψ` restricts on visible variables to `seedClosure c φ (p, t)`. -/
theorem extractedInstance_hole_not_projected (hφ : ∃ ρ, SatT c ρ φ) (hU : CondU c φ ψ)
    (hh : (extractedInstance c φ ψ p q).IsHole u t) :
    ¬ ∃ T, IsSolution c ψ T ∧ restrict T = seedClosure c φ (p.1, p.2, t) := by
  obtain ⟨_, hm, hn⟩ := (extractedInstance_isHole_iff p q hφ hU u t).mp hh
  rintro ⟨T, hT, he⟩
  have ha : visible (p.1, p.2, t) ∈ T := by
    change (p.1, p.2, t) ∈ restrict T
    rw [he]
    exact mem_seedClosure.mpr (Or.inr .refl)
  have hb := (moves_reach hm).mem_of_closed hT.closed ha
  apply hn
  rw [← he]
  exact hb

/-- Decoding `seedClosure c φ (p, t)` from an extracted hole yields a satisfying assignment of `φ`
admitting no hidden extension solving `ψ`. -/
theorem extractedInstance_hole_countermodel (hφ : ∃ ρ, SatT c ρ φ) (hU : CondU c φ ψ)
    (hh : (extractedInstance c φ ψ p q).IsHole u t) :
    IsSolution c φ (seedClosure c φ (p.1, p.2, t)) ∧
      ∃ ρ, SatT c ρ φ ∧ configSet c ρ = seedClosure c φ (p.1, p.2, t) ∧
        ¬ ∃ σ, SatT c (Sum.elim ρ σ) ψ := by
  have hs := isSolution_seedClosure ((extractedInstance_isHole_iff p q hφ hU u t).mp hh).1
  obtain ⟨ρ, hρ, he⟩ := isSolution_iff_assignment.mp hs
  refine ⟨hs, ρ, hρ, he, ?_⟩
  rw [← projected_configSet, he]
  exact extractedInstance_hole_not_projected hφ hU hh

end DeciENSSE.Core.Mixed
