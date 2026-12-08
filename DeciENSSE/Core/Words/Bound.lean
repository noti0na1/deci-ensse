import Mathlib.Data.Fintype.Pi
import DeciENSSE.Core.Words.ThreeCases
import DeciENSSE.Core.Words.Pump

/-! # Short holes in the non-mortal cases and bounded hole search

In both non-mortal cases, a hole shortens to total length at most `pumpHoleBound` in the four
state counts, over any alphabet (including the empty alphabet). A branching pre-hole is shortened
by `preHoleGraph` and completed by a breaker; a thin pre-hole with a survivor-free safe stream is
shortened directly when the ray is not purely periodic, and by `pump` when it is. Over a finite
alphabet, holes of bounded total length are decided by finite enumeration (`BoundedHole`).

## Main declarations

- `TwoWordInstance.exists_short_hole_of_nonMortalCase`: total-length bound `pumpHoleBound` in the
  non-mortal cases.
- `TwoWordInstance.BoundedHole`, `TwoWordInstance.boundedHole_iff`: executable bounded-length hole
  search over a finite alphabet.
-/

namespace DeciENSSE.Core.Words.TwoWordInstance

variable {α : Type*} {SA SB SA' SB' : Type*}
  [Fintype SA] [Fintype SB] [Fintype SA'] [Fintype SB']
  [DecidableEq SA] [DecidableEq SB] [DecidableEq SA'] [DecidableEq SB']

/-- Every instance in a non-mortal case admits a hole `(u, t)` of total length at most
`pumpHoleBound |SA| |SB| |SA'| |SB'|` (without requiring forced target heads or a finite
alphabet). -/
theorem exists_short_hole_of_nonMortalCase (I : TwoWordInstance α SA SB SA' SB')
    (h : I.NonMortalCase) :
    ∃ u t, I.IsHole u t ∧ u.length + t.length ≤
      pumpHoleBound (Fintype.card SA) (Fintype.card SB)
        (Fintype.card SA') (Fintype.card SB') := by
  let K := max
    (preHoleBound (Fintype.card SA) (Fintype.card SB) (Fintype.card SA') (Fintype.card SB'))
    (pumpCapacity (Fintype.card SA) (Fintype.card SB) (Fintype.card SA') (Fintype.card SB'))
  obtain ⟨u, t, hp, hb | ⟨hthin, ξ, hs, hf, hg⟩⟩ := h
  · obtain ⟨v, w, hv, hlen⟩ := I.exists_short_hole_of_branching hp hb
    exact ⟨v, w, hv, by unfold pumpHoleBound; omega⟩
  · have hl := I.thin_isRay hthin hs
    by_cases hperiod : ∃ p, 0 < p ∧ StreamPeriod ξ p
    · obtain ⟨p, hp'⟩ := leastPeriod_exists hperiod
      have hcap := pumpBound_le_capacity (b := Fintype.card SB) (c := Fintype.card SA')
        (d := Fintype.card SB') (I.isRay_leastPeriod_le hl hp')
      obtain ⟨v, w, hph, hsf, hself, hrun, hv, hw⟩ := I.pump hp' hp hf hg
      obtain ⟨v', w', hh, hlen⟩ := I.exists_short_hole_of_isRay (K := K) hph (hrun ▸ hl) hsf hself
        (hv.trans_le (hcap.trans (le_max_right _ _)))
        (hw.trans_le (hcap.trans (le_max_right _ _)))
      exact ⟨v', w', hh, by unfold pumpHoleBound; omega⟩
    · obtain ⟨v, w, hv, hlen⟩ := I.exists_short_hole_of_aperiodic hp hl hperiod
      exact ⟨v, w, hv, by unfold pumpHoleBound; omega⟩

/-! ## Bounded hole search -/

/-- Existence of a hole of total length at most `L`, formulated via finite tuple quantification for
decidability over finite alphabets. -/
def BoundedHole (I : TwoWordInstance α SA SB SA' SB') (L : ℕ) : Prop :=
  ∃ n : Fin (L + 1), ∃ m : Fin (L + 1), n.val + m.val ≤ L ∧
    ∃ u : Fin n.val → α, ∃ t : Fin m.val → α,
      I.IsHole (List.ofFn u) (List.ofFn t)

/-- Finite tuple enumeration decides bounded hole existence over a finite alphabet. -/
instance instDecidableBoundedHole [Fintype α] [DecidableEq α]
    (I : TwoWordInstance α SA SB SA' SB') (L : ℕ) : Decidable (I.BoundedHole L) :=
  inferInstanceAs
    (Decidable (∃ n : Fin (L + 1), ∃ m : Fin (L + 1), n.val + m.val ≤ L ∧
      ∃ u : Fin n.val → α, ∃ t : Fin m.val → α, I.IsHole (List.ofFn u) (List.ofFn t)))

/-- `BoundedHole L` is equivalent to the existence of a hole of total length at most `L`. -/
theorem boundedHole_iff (I : TwoWordInstance α SA SB SA' SB') (L : ℕ) :
    I.BoundedHole L ↔ ∃ u t, I.IsHole u t ∧ u.length + t.length ≤ L := by
  constructor
  · rintro ⟨n, m, hlen, u, t, hh⟩
    exact ⟨List.ofFn u, List.ofFn t, hh, by simpa using hlen⟩
  · rintro ⟨u, t, hh, hlen⟩
    refine ⟨⟨u.length, by omega⟩, ⟨t.length, by omega⟩, hlen,
      (fun i => u[i]), (fun i => t[i]), ?_⟩
    simpa using hh

end DeciENSSE.Core.Words.TwoWordInstance
