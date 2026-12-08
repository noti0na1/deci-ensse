import DeciENSSE.Core.Mixed.Summaries.CondI0
import DeciENSSE.Core.Mixed.Extract.HoleBound
import DeciENSSE.Core.Mixed.Unit.UnitBound
import DeciENSSE.TopFree

/-! # Counterexample bounds in the number of variables

Let `φ` be a flat system over visible variables `X` and `ψ` a flat system over `X ⊕ Z`, with
`v = |X|`, `h = |Z|`, and `s = v + h`. Assuming `φ` is satisfiable, every failing condition among
(I0), (U), and (II) of `Core.Mixed.existsEntailsT_iff_conditions` admits a short witness whose
length depends only on `v` and `s`, independently of arity and variance:

- A failure of (I0) is a word `w` with `(p, w)` forced by `ψ` and not by `φ`, of length strictly
  below `2 ^ (2v + 2s + 2)` (`not_condI0_iff_short`), the state count of the (I0) product automaton
  (`condI0Bound_eq`).
- A failure of (U) is a word `w` with `(p, w)` live in `φ` and `RootDead c ψ p w`, of length at
  most `unitBound v h` (`Core.Mixed.not_condU_iff_short`).
- Under (U), a failure of (II) is a hole `(u, t)` of an extracted two-word instance, with
  `|u| + |t| ≤ 2 ^ E(v, h)` for the quartic exponent `E = Core.Mixed.extractedHoleExponent`
  (`exists_short_extracted_hole_of_not_condII`).

All three witness lengths (including the separator of a hole word `u♯t`) are bounded by
`2 ^ wordExponent s`, where `wordExponent s = 2^11 * (s + 1)^4` is the quartic exponent from
`Core.Mixed.unitBound_le_quartic`. When `v = 0`, all three conditions hold vacuously
(`conditions_of_isEmpty`). Over `{⊥, f}`, the top-freeness guards add one visible and one hidden
variable, shifting `s` to `s + 2` (`wordExponent_gadget`).

`DeciENSSE.Counterexamples` packages these three witnesses into counterexample words.

## Main declarations

- `card_signedSet`, `card_muState`, `condI0Bound_eq`: state count `2 ^ (2v + 2s + 2)` of the (I0)
  product automaton.
- `wordExponent`: the unified quartic exponent `2^11 * (s + 1)^4`.
- `condI0_exponent_le`, `unitBound_le_wordExponent`, `two_pow_extractedHoleExponent_succ_le`:
  comparison of all three witness bounds against `2 ^ wordExponent s`.
- `not_condI0_iff_short`, `exists_short_extracted_hole_of_not_condII`: short failures of (I0) and
  (II).
- `conditions_of_isEmpty`, `existsEntailsT_of_isEmpty`: vacuous entailment with no visible
  variables.
- `card_gadget_vars`, `wordExponent_gadget`: variable count and exponent shift for `{⊥, f}`.
-/

namespace DeciENSSE.Bounds

open Core.Mixed Core.Words Core.Full

/-! ## State count of the (I0) search -/

section States

variable (V X Z : Type*) [Fintype V] [Fintype X] [Fintype Z]

/-- There are `2 ^ (2 |V|)` subsets of signed variables over `V`. -/
theorem card_signedSet : Fintype.card (Finset (V × Bool)) = 2 ^ (2 * Fintype.card V) := by
  simp [Fintype.card_finset, Fintype.card_prod, Fintype.card_bool, Nat.mul_comm]

/-- A membership automaton for `leastClosure` over `V` has `2 ^ (2 |V| + 1)` states. -/
theorem card_muState : Fintype.card (MuState V) = 2 ^ (2 * Fintype.card V + 1) := by
  rw [Fintype.card_prod, card_signedSet, Fintype.card_bool, pow_succ]

/-- The (I0) product automaton has `2 ^ (2 |X| + 2 (|X| + |Z|) + 2)` states. -/
theorem condI0Bound_eq :
    condI0Bound X Z =
      2 ^ (2 * Fintype.card X + 2 * (Fintype.card X + Fintype.card Z) + 2) := by
  rw [condI0Bound, Fintype.card_prod, card_muState, card_muState, Fintype.card_sum, ← pow_add]
  ring_nf

end States

/-! ## Unified quartic exponent -/

/-- Unified quartic exponent `2^11 * (s + 1)^4` for the counterexample length bound in terms of the
total variable count `s = |X| + |Z|`, matching `Core.Mixed.unitBound_le_quartic` and dominating
all three failure bounds. -/
def wordExponent (s : ℕ) : ℕ := 2 ^ 11 * (s + 1) ^ 4

/-- Failures of (I0) lie within `wordExponent (v + h)`. -/
theorem condI0_exponent_le (v h : ℕ) : 2 * v + 2 * (v + h) + 2 ≤ wordExponent (v + h) := by
  unfold wordExponent
  have hpow := Nat.le_self_pow (by norm_num : 4 ≠ 0) (v + h + 1)
  omega

/-- Failures of (U) have length at most `2 ^ wordExponent (v + h)`. -/
theorem unitBound_le_wordExponent (v h : ℕ) :
    unitBound v h ≤ 2 ^ wordExponent (v + h) :=
  unitBound_le_quartic v h

/-- `extractedHoleExponent v h + 1 ≤ wordExponent (v + h)`. -/
theorem extractedHoleExponent_succ_le (v h : ℕ) :
    extractedHoleExponent v h + 1 ≤ wordExponent (v + h) := by
  unfold extractedHoleExponent wordExponent
  simp only
  have hv : v ≤ v + h := Nat.le_add_right v h
  set s := v + h
  have first : 2 * (2 * v) ^ 2 + 2 * (2 * s) ^ 2 + 7 * (2 * v) + 6 * (2 * s) + 10 ≤
      16 * (s + 1) ^ 2 := by nlinarith
  have second : (2 * v + 2 * s + 2) ^ 2 ≤ 16 * (s + 1) ^ 2 := by nlinarith
  have product := Nat.mul_le_mul first second
  have one : 1 ≤ (s + 1) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have square : 16 * (s + 1) ^ 2 * (16 * (s + 1) ^ 2) = 256 * (s + 1) ^ 4 := by ring
  omega

/-- Hole words `u♯t` of length at most `2 ^ extractedHoleExponent v h + 1` have length at most
`2 ^ wordExponent (v + h)`. -/
theorem two_pow_extractedHoleExponent_succ_le (v h : ℕ) :
    2 ^ extractedHoleExponent v h + 1 ≤ 2 ^ wordExponent (v + h) := by
  calc 2 ^ extractedHoleExponent v h + 1 ≤ 2 ^ extractedHoleExponent v h +
        2 ^ extractedHoleExponent v h := by
        have hpos := Nat.one_le_two_pow (n := extractedHoleExponent v h)
        omega
    _ = 2 ^ (extractedHoleExponent v h + 1) := by ring
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (extractedHoleExponent_succ_le v h)

/-! ## Short failures -/

section ShortFailures

variable {n : ℕ} {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
variable (c : Fin n → Bool) (φ : List (LitT n X)) (ψ : List (LitT n (X ⊕ Z)))

/-- **Short failures of (I0).** Condition (I0) fails if and only if some signed visible variable `p`
and word `w` of length strictly less than `2 ^ (2v + 2s + 2)` belong to `leastClosure c ψ` but not
to `leastClosure c φ`. -/
theorem not_condI0_iff_short :
    ¬ CondI0 c φ ψ ↔ ∃ p : X × Bool, ∃ w : List (Fin n),
      w.length < 2 ^ (2 * Fintype.card X + 2 * (Fintype.card X + Fintype.card Z) + 2) ∧
        (.inl p.1, p.2, w) ∈ leastClosure c ψ ∧ (p.1, p.2, w) ∉ leastClosure c φ := by
  rw [not_condI0_iff]
  constructor
  · rintro ⟨p, w, hw⟩
    obtain ⟨u, hu, hf⟩ := exists_short_failureI0 c φ ψ hw
    exact ⟨p, u, condI0Bound_eq X Z ▸ hu, (failureI0_iff c φ ψ p u).mp hf⟩
  · rintro ⟨p, w, -, hw⟩
    exact ⟨p, w, (failureI0_iff c φ ψ p w).mpr hw⟩

/-- **Short failures of (II).** If `φ` is satisfiable, (U) holds, and (II) fails, then some
extracted instance has a hole `(u, t)` with `|u| + |t| ≤ 2 ^ extractedHoleExponent |X| |Z|`. -/
theorem exists_short_extracted_hole_of_not_condII (hφ : ∃ ρ, SatT c ρ φ) (hU : CondU c φ ψ)
    (hII : ¬ CondII c φ ψ) :
    ∃ p q : X × Bool, ∃ u t : List (Fin n), (extractedInstance c φ ψ p q).IsHole u t ∧
      u.length + t.length ≤ 2 ^ extractedHoleExponent (Fintype.card X) (Fintype.card Z) := by
  rw [condII_iff_no_holes hφ hU] at hII
  push Not at hII
  obtain ⟨p, q, hh⟩ := hII
  obtain ⟨u, t, ht, hb⟩ := exists_short_extracted_hole p q hh
  exact ⟨p, q, u, t, ht, hb⟩

end ShortFailures

/-! ## Empty visible variable set -/

section EmptyVisible

variable {n : ℕ} {X Z : Type*} (c : Fin n → Bool) (φ : List (LitT n X))
  (ψ : List (LitT n (X ⊕ Z)))

/-- Without visible variables, conditions (I0), (U), and (II) hold vacuously. -/
theorem conditions_of_isEmpty [IsEmpty X] :
    CondI0 c φ ψ ∧ CondU c φ ψ ∧ CondII c φ ψ :=
  ⟨fun a _ => isEmptyElim a.1, fun a _ => isEmptyElim a.1, fun a _ => isEmptyElim a.1⟩

/-- Without visible variables, entailment holds between any two satisfiable systems. -/
theorem existsEntailsT_of_isEmpty [IsEmpty X] (hφ : ∃ ρ, SatT c ρ φ) (hψ : ∃ ρ, SatT c ρ ψ) :
    ExistsEntailsT c φ ψ :=
  (existsEntailsT_iff_conditions hφ hψ).mpr (conditions_of_isEmpty c φ ψ)

end EmptyVisible

/-! ## The top-free signature `{⊥, f}` -/

section Gadget

variable {X Z : Type*} [Fintype X] [Fintype Z]

/-- The top-freeness gadget adds one visible guard and one hidden guard, shifting `v` to `v + 1`
and `s` to `s + 2`. -/
theorem card_gadget_vars :
    Fintype.card (Option X) = Fintype.card X + 1 ∧
      Fintype.card (Option X) + Fintype.card (Option Z) =
        Fintype.card X + Fintype.card Z + 2 := by
  refine ⟨Fintype.card_option, ?_⟩
  simp only [Fintype.card_option]
  omega

/-- The counterexample exponent for the guarded systems is `wordExponent (|X| + |Z| + 2)`. -/
theorem wordExponent_gadget :
    wordExponent (Fintype.card (Option X) + Fintype.card (Option Z)) =
      wordExponent (Fintype.card X + Fintype.card Z + 2) := by
  rw [(card_gadget_vars (X := X) (Z := Z)).2]

end Gadget

end DeciENSSE.Bounds
