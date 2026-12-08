import Mathlib.Data.Fintype.Prod
import DeciENSSE.Core.Basic

/-! # Saturation of covariant variable inequalities

The finite relation `D` closes variable inequalities under four rules: reflexivity, explicit
inequalities (`copy`), transitivity, and decomposition of matching constructor bounds.
`mem_D_iff` shows that executable fixed-point saturation produces precisely the pairs derivable
by these rules.

`D` is the balanced (stack-height-preserving) summary of the pushdown moves of
`DeciENSSE.Core.Basic`; the powerset automata of `DeciENSSE.Core.Automata.Powerset` add
unbalanced pops and pushes, and `Core.Full.derivedPairs` applies `D` to the move rules of a
flat system.

## Main declarations

- `satStep`, `saturate`, `D`: executable fixed-point saturation.
- `Deriv`, `mem_D_iff`: inductive derivation rules and completeness of `D`.
- `D_refl`, `D_copy`, `D_trans`, `D_decomp`: closure properties of `D`.
-/

namespace DeciENSSE.Core.Automata

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- One simultaneous saturation step applying reflexivity, explicit inequalities, transitivity,
and childwise decomposition. -/
def satStep (χ : List (Lit n V)) (R : Finset (V × V)) : Finset (V × V) :=
  R ∪ Finset.univ.filter fun p => p.1 = p.2 ∨ Lit.le p.1 p.2 ∈ χ ∨
    (∃ v, (p.1, v) ∈ R ∧ (v, p.2) ∈ R) ∨
    ∃ l ∈ χ, ∃ a ∈ l.fLeArgs?, ∃ k ∈ χ, ∃ b ∈ k.leFArgs?,
      ∃ i : Fin n, (a.2, b.1) ∈ R ∧ p.1 = a.1 i ∧ p.2 = b.2 i

/-- Membership in `satStep χ R` expands into `R` and the four deduction rules. -/
@[simp] theorem mem_satStep {χ : List (Lit n V)} {R : Finset (V × V)} {p : V × V} :
    p ∈ satStep χ R ↔ p ∈ R ∨ p.1 = p.2 ∨ Lit.le p.1 p.2 ∈ χ ∨
      (∃ v, (p.1, v) ∈ R ∧ (v, p.2) ∈ R) ∨
      ∃ a b u v, ∃ i : Fin n, Lit.fLe a u ∈ χ ∧ (u, v) ∈ R ∧
        Lit.leF v b ∈ χ ∧ p.1 = a i ∧ p.2 = b i := by
  simp only [satStep, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    exists_fLeArgs_iff, exists_leFArgs_iff]
  refine or_congr_right (or_congr_right (or_congr_right (or_congr_right ?_)))
  constructor
  · rintro ⟨a, u, hl, v, b, hu, i, hd, hx, hy⟩
    exact ⟨a, b, u, v, i, hl, hd, hu, hx, hy⟩
  · rintro ⟨a, b, u, v, i, hl, hd, hu, hx, hy⟩
    exact ⟨a, u, hl, v, b, hu, i, hd, hx, hy⟩

/-- Each saturation step retains all existing pairs. -/
theorem subset_satStep (χ : List (Lit n V)) (R : Finset (V × V)) : R ⊆ satStep χ R :=
  Finset.subset_union_left

/-- Iterate `satStep` to a fixed point; terminates because each recursive step strictly
increases `R.card`. -/
def saturate (χ : List (Lit n V)) (R : Finset (V × V)) : Finset (V × V) :=
  if _h : satStep χ R ⊆ R then R else saturate χ (satStep χ R)
termination_by Fintype.card (V × V) - R.card
decreasing_by
  have hlt : R.card < (satStep χ R).card :=
    Finset.card_lt_card (ssubset_iff_subset_not_subset.mpr ⟨subset_satStep χ R, _h⟩)
  have hle := Finset.card_le_univ (satStep χ R)
  omega

/-- The finite saturated inequality relation on variables. -/
def D (χ : List (Lit n V)) : Finset (V × V) :=
  saturate χ ∅

/-- The saturated relation is closed under `satStep`. -/
theorem saturate_closed (χ : List (Lit n V)) (R : Finset (V × V)) :
    satStep χ (saturate χ R) ⊆ saturate χ R := by
  fun_induction saturate χ R with
  | case1 R h => exact h
  | case2 R _ ih => exact ih

/-- Inductive presentation of the variable inequalities derivable by saturation. -/
inductive Deriv (χ : List (Lit n V)) : V → V → Prop
  /-- Reflexivity: `x ≤ x`. -/
  | refl (x) : Deriv χ x x
  /-- Explicit literal `x ≤ y` in `χ`. -/
  | copy {x y} : Lit.le x y ∈ χ → Deriv χ x y
  /-- Transitivity: `x ≤ y` and `y ≤ z` imply `x ≤ z`. -/
  | trans {x y z} : Deriv χ x y → Deriv χ y z → Deriv χ x z
  /-- Decomposition: `f(as) ≤ u`, `u ≤ v`, and `v ≤ f(bs)` imply `as i ≤ bs i`. -/
  | decomp {as bs : Fin n → V} {u v} (i : Fin n) :
      Lit.fLe as u ∈ χ → Deriv χ u v → Lit.leF v bs ∈ χ → Deriv χ (as i) (bs i)

/-- One saturation step preserves derivability. -/
theorem satStep_sound {χ : List (Lit n V)} {R : Finset (V × V)}
    (hR : ∀ p ∈ R, Deriv χ p.1 p.2) : ∀ p ∈ satStep χ R, Deriv χ p.1 p.2 := by
  intro p hp
  rcases mem_satStep.mp hp with hp | h | h | ⟨v, h₁, h₂⟩ |
      ⟨as, bs, u, v, i, hl, hd, hu, h₁, h₂⟩
  · exact hR p hp
  · rw [h]
    exact .refl _
  · exact .copy h
  · exact .trans (hR (p.1, v) h₁) (hR (v, p.2) h₂)
  · rw [h₁, h₂]
    exact .decomp i hl (hR _ hd) hu

/-- Every pair produced by `saturate` is derivable. -/
theorem saturate_sound (χ : List (Lit n V)) (R : Finset (V × V))
    (hR : ∀ p ∈ R, Deriv χ p.1 p.2) :
    ∀ p ∈ saturate χ R, Deriv χ p.1 p.2 := by
  fun_induction saturate χ R with
  | case1 => exact hR
  | case2 R _ ih => exact ih (satStep_sound hR)

/-- A pair `(x, y)` lies in `D χ` if and only if `Deriv χ x y` holds. -/
theorem mem_D_iff {χ : List (Lit n V)} {x y : V} : (x, y) ∈ D χ ↔ Deriv χ x y := by
  constructor
  · exact saturate_sound χ ∅ (by simp) (x, y)
  · intro h
    have hc := saturate_closed χ ∅
    induction h with
    | refl x => exact hc (by simp)
    | copy h => exact hc (by simp [h])
    | trans _ _ ih₁ ih₂ =>
      exact hc (mem_satStep.mpr (Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨_, ih₁, ih₂⟩))
    | decomp i hl _ hu ih =>
      exact hc (mem_satStep.mpr (Or.inr <| Or.inr <| Or.inr <| Or.inr
        ⟨_, _, _, _, i, hl, ih, hu, rfl, rfl⟩))

/-- The saturated relation is reflexive. -/
theorem D_refl (χ : List (Lit n V)) (x : V) : (x, x) ∈ D χ :=
  mem_D_iff.mpr (.refl x)

/-- Every variable inequality in `χ` belongs to `D χ`. -/
theorem D_copy {χ : List (Lit n V)} {x y : V} (h : Lit.le x y ∈ χ) : (x, y) ∈ D χ :=
  mem_D_iff.mpr (.copy h)

/-- The saturated relation is transitive. -/
theorem D_trans {χ : List (Lit n V)} {x y z : V}
    (h : (x, y) ∈ D χ) (h' : (y, z) ∈ D χ) : (x, z) ∈ D χ :=
  mem_D_iff.mpr (.trans (mem_D_iff.mp h) (mem_D_iff.mp h'))

/-- Matching constructor bounds imply inequalities between corresponding children. -/
theorem D_decomp {χ : List (Lit n V)} {as bs : Fin n → V} {u v : V} (i : Fin n)
    (hl : Lit.fLe as u ∈ χ) (hd : (u, v) ∈ D χ) (hu : Lit.leF v bs ∈ χ) :
    (as i, bs i) ∈ D χ :=
  mem_D_iff.mpr (.decomp i hl (mem_D_iff.mp hd) hu)

end DeciENSSE.Core.Automata
