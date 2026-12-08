import DeciENSSE.Core.Mixed.Extract.HoleBound
import DeciENSSE.Core.Mixed.Summaries.CondI0
import DeciENSSE.Core.Mixed.Unit.UnitBound
import DeciENSSE.Core.Nullary

/-! # Deciding existential entailment over arbitrary trees

Existential entailment over arbitrary trees at arbitrary arity and variance is decided by testing
satisfiability of `φ` and `ψ`, testing conditions (I0) and (U), and finally searching every
extracted instance for a hole of total length at most a limit `L` (`TwoWordInstance.BoundedHole`).
Every limit gives a sound negative answer (`boundedEntailsAt_of_entails`); setting
`L = 2 ^ extractedHoleExponent |X| |Z|` makes the test exact
(`extractedInstance_hasHole_iff_bounded`),
yielding the computable decider `decideExistsEntails`. At arity zero it agrees with the nullary
label enumeration of `DeciENSSE.Core.Nullary` (`decideExistsEntails_nullary_agrees`).

## Main declarations

- `BoundedEntailsAt`, `decideBoundedEntailsAt`: bounded decision procedure at length limit `L`.
- `boundedEntailsAt_of_entails`, `existsEntailsT_iff_boundedAt`,
  `extractedInstance_hasHole_iff_bounded`: soundness and exactness at the quartic bound.
- `decideExistsEntails`, `decideExistsEntails_correct`: computable decider and correctness.
- `decideExistsEntails_nullary_agrees`: agreement with nullary enumeration at arity zero.
-/

namespace DeciENSSE.Core.Mixed

open Core.Words Core.Full

variable {n : ℕ} {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- Specification of the bounded entailment test at length limit `L`: either `φ` is unsatisfiable,
or `ψ` is satisfiable, (I0) and (U) hold, and no extracted instance has a hole of total length at
most `L`. -/
def BoundedEntailsAt (L : ℕ) (c : Fin n → Bool)
    (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) : Prop :=
  (¬ ∃ ρ, SatT c ρ φ) ∨ ((∃ ρ, SatT c ρ ψ) ∧ CondI0 c φ ψ ∧ CondU c φ ψ ∧
    ∀ p q, ¬ (extractedInstance c φ ψ p q).BoundedHole L)

/-- Computable bounded entailment test: checks satisfiability of `φ` and `ψ`, then (I0), then (U),
and forces `limit` only when entering the bounded extracted-hole search. -/
def decideBoundedEntailsAt (limit : Thunk ℕ) (c : Fin n → Bool)
    (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    Decidable (BoundedEntailsAt limit.get c φ ψ) := by
  letI := decideSat c φ
  if hφ : ∃ ρ, SatT c ρ φ then
    letI := decideSat c ψ
    if hψ : ∃ ρ, SatT c ρ ψ then
      letI := decideCondI0 c φ ψ
      if hi : CondI0 c φ ψ then
        letI := decideCondU c φ ψ hφ
        if hu : CondU c φ ψ then
          exact decidable_of_iff
            (∀ p q, ¬ (extractedInstance c φ ψ p q).BoundedHole limit.get)
            (by simp [BoundedEntailsAt, hφ, hψ, hi, hu])
        else
          exact isFalse (by simp [BoundedEntailsAt, hφ, hu])
      else
        exact isFalse (by simp [BoundedEntailsAt, hφ, hi])
    else
      exact isFalse (by simp [BoundedEntailsAt, hφ, hψ])
  else
    exact isTrue (Or.inl hφ)

/-- Soundness at any length limit: valid entailment passes `BoundedEntailsAt L`. -/
theorem boundedEntailsAt_of_entails (L : ℕ) {c : Fin n → Bool}
    {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}
    (he : ExistsEntailsT c φ ψ) : BoundedEntailsAt L c φ ψ := by
  classical
  by_cases hφ : ∃ ρ, SatT c ρ φ
  · have hψ : ∃ ρ, SatT c ρ ψ := by
      obtain ⟨ρ, hρ⟩ := hφ
      obtain ⟨σ, _, hσ⟩ := he ρ (fun _ => trivial) hρ
      exact ⟨_, hσ⟩
    obtain ⟨hi, hu, hh⟩ := (existsEntailsT_iff_no_extracted_hole hφ hψ).mp he
    refine Or.inr ⟨hψ, hi, hu, fun p q hb => ?_⟩
    obtain ⟨u, t, ht, _⟩ := (TwoWordInstance.boundedHole_iff _ _).mp hb
    exact hh p q ⟨u, t, ht⟩
  · exact Or.inl hφ

/-- Any limit covering all shortest extracted holes makes `BoundedEntailsAt L` exact. -/
theorem existsEntailsT_iff_boundedAt (L : ℕ)
    (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z)))
    (complete : ∀ p q, (extractedInstance c φ ψ p q).HasHole →
      (extractedInstance c φ ψ p q).BoundedHole L) :
    ExistsEntailsT c φ ψ ↔ BoundedEntailsAt L c φ ψ := by
  classical
  refine ⟨boundedEntailsAt_of_entails L, ?_⟩
  rintro (hφ | ⟨hψ, hi, hu, hh⟩)
  · exact existsEntailsT_of_unsat hφ
  · by_cases hφ : ∃ ρ, SatT c ρ φ
    · exact (existsEntailsT_iff_no_extracted_hole hφ hψ).mpr
        ⟨hi, hu, fun p q h => hh p q (complete p q h)⟩
    · exact existsEntailsT_of_unsat hφ

/-- Hole existence for `extractedInstance` is equivalent to `BoundedHole` at
`2 ^ extractedHoleExponent |X| |Z|`. -/
theorem extractedInstance_hasHole_iff_bounded (c : Fin n → Bool)
    (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) (p q : X × Bool) :
    (extractedInstance c φ ψ p q).HasHole ↔ (extractedInstance c φ ψ p q).BoundedHole
      (2 ^ extractedHoleExponent (Fintype.card X) (Fintype.card Z)) := by
  rw [TwoWordInstance.boundedHole_iff]
  exact ⟨exists_short_extracted_hole p q, fun ⟨u, t, h, _⟩ => ⟨u, t, h⟩⟩

/-! ## The decider -/

/-- Computable decision procedure for full-signature existential entailment over arbitrary trees at
every arity and variance. -/
def decideExistsEntails (c : Fin n → Bool)
    (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) : Decidable (ExistsEntailsT c φ ψ) :=
  let limit : Thunk ℕ := ⟨fun _ => 2 ^ extractedHoleExponent (Fintype.card X) (Fintype.card Z)⟩
  letI := decideBoundedEntailsAt limit c φ ψ
  decidable_of_iff (BoundedEntailsAt limit.get c φ ψ)
    (existsEntailsT_iff_boundedAt _ c φ ψ fun p q =>
      (extractedInstance_hasHole_iff_bounded c φ ψ p q).mp).symm

/-- `decideExistsEntails` returns `true` if and only if `ExistsEntailsT c φ ψ` holds. -/
theorem decideExistsEntails_correct (c : Fin n → Bool)
    (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z))) :
    @decide (ExistsEntailsT c φ ψ) (decideExistsEntails c φ ψ) = true ↔
      ExistsEntailsT c φ ψ :=
  @decide_eq_true_iff _ (decideExistsEntails c φ ψ)

/-- At arity zero, `decideExistsEntails` agrees with the nullary label enumeration. -/
theorem decideExistsEntails_nullary_agrees (c : Fin 0 → Bool)
    (φ : List (LitT 0 X)) (ψ : List (LitT 0 (X ⊕ Z))) :
    @decide _ (decideExistsEntails c φ ψ) =
      @decide _ (Nullary.decideExistsEntails c φ ψ) :=
  (Nullary.decideExistsEntails_agrees c φ ψ (decideExistsEntails c φ ψ)).symm

end DeciENSSE.Core.Mixed
