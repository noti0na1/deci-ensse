import DeciENSSE.Core.Mixed.Extract.HoleBound.Transfer
import DeciENSSE.Core.Words.Bound

/-! # Short holes of extracted instances

Every extracted instance admitting a hole admits one of total length at most
`2 ^ extractedHoleExponent |X| |Z|`, where `extractedHoleExponent` is a quartic polynomial in the
visible and hidden variable counts (`exists_short_extracted_hole`). By
`TwoWordInstance.three_cases`:

- In the non-mortal cases, `exists_short_hole_of_nonMortalCase` bounds the total length by
  `pumpHoleBound` in the four state counts, which is dominated by `2 ^ extractedHoleExponent`.
- In the mortal case, extending the spine to a safe dead end yields linear tuple depth
  (`HoleBound.exists_linear_depth_hole`), and the marked descent shortens the hole within
  `2 ^ extractedHoleExponent` (`exists_short_extracted_hole_of_mortalHole`).

## Main declarations

- `extractedHoleExponent`: quartic exponent of the extracted-hole bound.
- `exists_short_deadEnd_hole`, `exists_short_extracted_hole_of_mortalHole`: shortening mortal
  extracted holes.
- `exists_short_extracted_hole`: uniform singly exponential hole bound for all extracted instances.
-/

namespace DeciENSSE.Core.Mixed

open HoleBound
open Core.Words.Marked (actionLengthBound mortal_of_deadEnd)
open Core Core.Full Core.Words

/-! ## Exponent and mortal-hole shortening -/

/-- Quartic exponent of the extracted-hole length bound for `v` visible and `h` hidden variables. -/
def extractedHoleExponent (v h : ℕ) : ℕ :=
  let m := 2 * v
  let l := 2 * (v + h)
  1 + (2 * m ^ 2 + 2 * l ^ 2 + 7 * m + 6 * l + 10) * (m + l + 2) ^ 2

private theorem length_from_bits (A M H : ℕ) :
    actionLengthBound (2 ^ M) (2 ^ A) H ≤ 2 ^ (1 + (A + M + 4 * H + 5) * (H + 1) ^ 2) := by
  have h₁ : 2 ^ A ≤ 2 ^ (A + M) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2 ^ M ≤ 2 ^ (A + M) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 1 ≤ 2 ^ (A + M) := Nat.one_le_two_pow
  have hs : 2 ^ A + 2 ^ M + 1 ≤ 2 ^ (A + M + 2) := by rw [pow_add _ (A + M) 2]; omega
  have h := Nat.mul_le_mul_right (16 ^ H) hs
  rw [show (16 : ℕ) ^ H = 2 ^ (4 * H) by rw [pow_mul]; rfl, ← pow_add] at h
  let E := A + M + 2 + 4 * H
  have hr : (2 ^ A + 2 ^ M + 1) * 16 ^ H ≤ 2 ^ E := by simpa [E, pow_mul] using h
  have hbase : 4 * ((2 ^ A + 2 ^ M + 1) * 16 ^ H) + 4 ≤ 2 ^ (A + M + 4 * H + 5) := by
    rw [show A + M + 4 * H + 5 = E + 3 by dsimp [E]; omega, pow_add]
    have hE := Nat.one_le_two_pow (n := E)
    omega
  unfold actionLengthBound
  rw [pow_add 2 1, pow_one, pow_mul]
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbase _)

/-- Evaluating `actionLengthBound` at the extracted state, action, and depth bounds is at most
`2 ^ extractedHoleExponent v h`. -/
theorem length_le_two_pow_extractedHoleExponent (v h : ℕ) :
    actionLengthBound (2 ^ stateBits v h) (2 ^ actionBits v h) (depthBound v h) ≤
      2 ^ extractedHoleExponent v h := by
  apply (length_from_bits (actionBits v h) (stateBits v h) (depthBound v h)).trans_eq
  congr 1
  simp only [extractedHoleExponent, stateBits, actionBits, depthBound]
  ring

section Mortal

variable {n : ℕ} {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
variable {c : Fin n → Bool} {φ : List (LitT n X)} {ψ : List (LitT n (X ⊕ Z))}
variable (p q : X × Bool)

/-- Every extracted hole with a mortal spine endpoint yields a short dead-end hole within
`2 ^ extractedHoleExponent |X| |Z|`. -/
theorem exists_short_deadEnd_hole {u t : Word (Fin n)}
    (h : (extractedInstance c φ ψ p q).IsHole u t)
    (hm : (extractedInstance c φ ψ p q).Mortal ((extractedInstance c φ ψ p q).A.run u)) :
    let I := extractedInstance c φ ψ p q
    ∃ u' t', I.IsHole u' t' ∧ I.Mortal (I.A.run u') ∧ (∀ a, I.A.step (I.A.run u') a ∈ I.bad) ∧
      u'.length + t'.length ≤ 2 ^ extractedHoleExponent (Fintype.card X) (Fintype.card Z) := by
  obtain ⟨θ, hh, deadEnd, depth⟩ := exists_linear_depth_hole p q h hm
  obtain ⟨u', t', hu, endEq, bound⟩ := shorten_of_depth p q hh depth
  let I := extractedInstance c φ ψ p q
  have out : ∀ a, I.A.step (I.A.run u') a ∈ I.bad := endEq ▸ deadEnd
  exact ⟨u', t', hu, mortal_of_deadEnd I (I.safeFrom_end hu.safe) out,
    out, bound.trans (length_le_two_pow_extractedHoleExponent ..)⟩

/-- Every mortal hole of an extracted instance yields a hole of total length at most
`2 ^ extractedHoleExponent |X| |Z|`. -/
theorem exists_short_extracted_hole_of_mortalHole {u t : Word (Fin n)}
    (h : (extractedInstance c φ ψ p q).IsMortalHole u t) :
    ∃ u' t', (extractedInstance c φ ψ p q).IsHole u' t' ∧
      u'.length + t'.length ≤ 2 ^ extractedHoleExponent (Fintype.card X) (Fintype.card Z) := by
  obtain ⟨u', t', hh, _, _, bound⟩ := exists_short_deadEnd_hole p q h.1 h.2
  exact ⟨u', t', hh, bound⟩

end Mortal

/-! ## Non-mortal cases and combined bound -/

private theorem pump_le {a b c d R : ℕ} (hR : 1 ≤ R)
    (ha : a ≤ R) (hb : b ≤ R) (hc : c ≤ R) (hd : d ≤ R) :
    pumpHoleBound a b c d ≤ 64 * R ^ 4 := by
  have mono : pumpHoleBound a b c d ≤ pumpHoleBound R R R R := by
    unfold pumpHoleBound TwoWordInstance.preHoleBound pumpCapacity
    gcongr
  apply mono.trans
  have h₂ : R ^ 2 ≤ R ^ 4 := Nat.pow_le_pow_right hR (by decide)
  have h₃ : R ^ 3 ≤ R ^ 4 := Nat.pow_le_pow_right hR (by decide)
  have h₁ : R ≤ R ^ 4 := by simpa using (Nat.pow_le_pow_right hR (by decide : 1 ≤ 4))
  have bound : max (12 * R * R * R * R) (pumpCapacity R R R R) ≤ 12 * R ^ 4 := by
    apply max_le
    · exact le_of_eq (by ring)
    · unfold pumpCapacity
      nlinarith only [h₂, h₃, Nat.zero_le (R ^ 4)]
  unfold pumpHoleBound TwoWordInstance.preHoleBound
  nlinarith only [h₁, bound, Nat.zero_le (R ^ 4)]

private theorem extracted_pump_le {X Z : Type*} [Fintype X] [Fintype Z] :
    pumpHoleBound (Fintype.card (Finset (X × Bool))) (Fintype.card (TargetState X Z))
        (Fintype.card (Finset ((X ⊕ Z) × Bool))) (Fintype.card (Finset ((X ⊕ Z) × Bool))) ≤
      2 ^ extractedHoleExponent (Fintype.card X) (Fintype.card Z) := by
  let a := Fintype.card (Finset (X × Bool))
  let b := Fintype.card (TargetState X Z)
  let h := Fintype.card (Finset ((X ⊕ Z) × Bool))
  let M := stateBits (Fintype.card X) (Fintype.card Z)
  have card : a * h * b = 2 ^ M := by
    simpa only [a, h, b, M, State, Fintype.card_prod] using (card_state (X := X) (Z := Z))
  have ha : 0 < a := Fintype.card_pos
  have hb : 0 < b := Fintype.card_pos
  have hh : 0 < h := Fintype.card_pos
  have mono : a * h ≤ a * h * b := Nat.le_mul_of_pos_right _ hb
  have aBound := (Nat.le_mul_of_pos_right a hh).trans mono
  have hBound := (Nat.le_mul_of_pos_left h ha).trans mono
  have bBound : b ≤ a * h * b := Nat.le_mul_of_pos_left b (Nat.mul_pos ha hh)
  rw [card] at aBound bBound hBound
  apply (pump_le Nat.one_le_two_pow aBound bBound hBound hBound).trans
  rw [show 64 * (2 ^ M) ^ 4 = 2 ^ (6 + M * 4) by rw [pow_add, pow_mul]; rfl]
  apply Nat.pow_le_pow_right (by decide)
  dsimp [M, stateBits, extractedHoleExponent]
  ring_nf
  omega

/-- Every extracted instance admitting a hole admits one of total length at most
`2 ^ extractedHoleExponent |X| |Z|` (including over the empty alphabet). -/
theorem exists_short_extracted_hole {n : ℕ} {X Z : Type*} [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] {c : Fin n → Bool} {φ : List (LitT n X)}
    {ψ : List (LitT n (X ⊕ Z))} (p q : X × Bool) (h : (extractedInstance c φ ψ p q).HasHole) :
    ∃ u t, (extractedInstance c φ ψ p q).IsHole u t ∧
      u.length + t.length ≤ 2 ^ extractedHoleExponent (Fintype.card X) (Fintype.card Z) := by
  rcases ((extractedInstance c φ ψ p q).three_cases (extractedInstance_forcedHeads p q)).mp h with
    hn | ⟨u, t, hm⟩
  · obtain ⟨u, t, ht, hl⟩ := (extractedInstance c φ ψ p q).exists_short_hole_of_nonMortalCase hn
    exact ⟨u, t, ht, hl.trans extracted_pump_le⟩
  · exact exists_short_extracted_hole_of_mortalHole p q hm

end DeciENSSE.Core.Mixed
