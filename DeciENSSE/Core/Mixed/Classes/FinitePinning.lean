import DeciENSSE.Core.Full.Pinning
import DeciENSSE.Core.Mixed.Classes.FinitePinningSigned

/-! # Finite bound pinning with variance

To lift covariant finite bound pinning (`Core.Full.finiteBoundPinning`) to arbitrary variance `c`,
we translate each ground bound into both of its signed copies (`FinitePinning.pins`) and obtain a
finite covariant solution `β` of `Full.signed c χ` satisfying all paired pins. Because `signDual`
exchanges the two copies of each pin, both `β` and `signDual β` satisfy every paired pin. Taking
the pointwise 3-way median with a normalized finite solution `δ` of `χ` yields a sign-symmetric
finite solution preserving every paired pin by the 2-of-3 monotonicity of `treeMedian`
(`FinitePinning.bound_median`), whose decoding realizes all original ground bounds finitely
(`exists_finite_sat_groundBounds`).

## Main declarations

- `FinitePinning.pin`, `FinitePinning.pins`: encoding ground bounds as pairs of signed bounds.
- `FinitePinning.bound_median`, `FinitePinning.symmetrize_pins`: 2-of-3 median preservation of
  paired signed bounds.
- `exists_finite_sat_groundBounds`: finite realization of jointly satisfiable ground bounds at any
  variance.
-/

namespace DeciENSSE.Core.Mixed

open Core.Full

variable {n : ℕ}

namespace FinitePinning

variable {V : Type*}

/-- Signed copy of a ground bound: the negative copy (`s = true`) reverses the inequality and
normalizes the bounding tree with sign `true`. -/
def pin (c : Fin n → Bool) (b : GroundBound n V) (s : Bool) : GroundBound n (V × Bool) :=
  ⟨(b.var, s), Bool.xor b.lower s, FTree.normalize c s b.tree⟩

/-- Both signed copies of every ground bound in `B`. -/
def pins (c : Fin n → Bool) (B : List (GroundBound n V)) : List (GroundBound n (V × Bool)) :=
  B.flatMap fun b => [pin c b false, pin c b true]

/-- A list of paired pins holds if and only if both signed copies of every bound in `B` hold. -/
theorem pins_iff (c : Fin n → Bool) (B : List (GroundBound n V)) (A : V × Bool → Tree n) :
    (∀ p ∈ pins c B, p.Holds (fun _ => false) A) ↔
      ∀ b ∈ B, ∀ s, (pin c b s).Holds (fun _ => false) A := by
  constructor
  · intro h b hb s
    exact h _ (List.mem_flatMap.mpr ⟨b, hb, by cases s <;> simp⟩)
  · intro h p hp
    obtain ⟨b, hb, hp⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h b hb false
    · exact h b hb true

/-- Each signed pin on `normalize c ρ` is equivalent to the original ground bound on `ρ`. -/
theorem pin_normalize_iff (c : Fin n → Bool) (b : GroundBound n V) (s : Bool) (ρ : V → Tree n) :
    (pin c b s).Holds (fun _ => false) (normalize c ρ) ↔ b.Holds c ρ := by
  obtain ⟨v, lower, g⟩ := b
  cases lower <;> cases s <;>
    simp [pin, GroundBound.Holds, normalize, treeLe_iff_normalize]

/-- Normalization preserves and reflects satisfaction of `pins c B`. -/
theorem pins_normalize_iff (c : Fin n → Bool) (B : List (GroundBound n V)) (ρ : V → Tree n) :
    (∀ p ∈ pins c B, p.Holds (fun _ => false) (normalize c ρ)) ↔ ∀ b ∈ B, b.Holds c ρ := by
  simp only [pins_iff, pin_normalize_iff, forall_const]

/-- Sign duality exchanges the two signed copies of a ground bound. -/
theorem pin_signDual_iff (c : Fin n → Bool) (b : GroundBound n V) (s : Bool)
    (A : V × Bool → Tree n) :
    (pin c b s).Holds (fun _ => false) (signDual A) ↔ (pin c b (!s)).Holds (fun _ => false) A := by
  obtain ⟨v, lower, g⟩ := b
  cases lower <;> cases s <;>
    simp only [pin, GroundBound.Holds, treeLe_false_iff_le, FTree.normalize_toTree,
      signDual, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true, normalize_true]
  all_goals exact (dual_le_iff _ _).symm.trans (by simp)

/-- Sign duality preserves satisfaction of `pins c B`. -/
theorem pins_signDual {c : Fin n → Bool} {B : List (GroundBound n V)}
    {A : V × Bool → Tree n} (h : ∀ p ∈ pins c B, p.Holds (fun _ => false) A) :
    ∀ p ∈ pins c B, p.Holds (fun _ => false) (signDual A) := by
  rw [pins_iff] at h ⊢
  intro b hb s
  exact (pin_signDual_iff c b s A).mpr (h b hb (!s))

/-- Two-of-three median bound preservation: if two inputs satisfy a covariant ground bound `b`,
then their pointwise median with any third input `D` satisfies `b`. -/
theorem bound_median (b : GroundBound n V) {A A' D : V → Tree n}
    (ha : b.Holds (fun _ => false) A) (hb : b.Holds (fun _ => false) A') :
    b.Holds (fun _ => false) (fun v => Support.Median.treeMedian (A v) (A' v) (D v)) := by
  simp only [GroundBound.Holds, treeLe_false_iff_le] at ha hb ⊢
  obtain ⟨v, lower, g⟩ := b
  cases lower with
  | false =>
    change A v ≤ g.toTree at ha
    change A' v ≤ g.toTree at hb
    change Support.Median.treeMedian (A v) (A' v) (D v) ≤ g.toTree
    simpa using Support.Median.treeMedian_mono ha hb (le_refl (D v))
  | true =>
    change g.toTree ≤ A v at ha
    change g.toTree ≤ A' v at hb
    change g.toTree ≤ Support.Median.treeMedian (A v) (A' v) (D v)
    simpa using Support.Median.treeMedian_mono ha hb (le_refl (D v))

/-- Median symmetrization preserves every paired signed pin. -/
theorem symmetrize_pins {c : Fin n → Bool} {B : List (GroundBound n V)}
    {A : V × Bool → Tree n} (D : V → Tree n)
    (h : ∀ p ∈ pins c B, p.Holds (fun _ => false) A) :
    ∀ p ∈ pins c B, p.Holds (fun _ => false) (symmetrize c A D) := fun p hp =>
  bound_median (D := normalize c D) p (h p hp) (pins_signDual h p hp)

/-- Decoding a sign-symmetric assignment satisfying `pins c B` realizes every bound in `B`. -/
theorem pins_decode {c : Fin n → Bool} {B : List (GroundBound n V)}
    {A : V × Bool → Tree n} (hf : signDual A = A)
    (h : ∀ p ∈ pins c B, p.Holds (fun _ => false) A) : ∀ b ∈ B, b.Holds c (decode c A) := by
  apply (pins_normalize_iff c B _).mp
  rwa [normalize_decode c hf]

end FinitePinning

/-- Every jointly satisfiable finite list of ground bounds admits a finite solution, provided the
unpinned system `χ` has at least one finite solution. -/
theorem exists_finite_sat_groundBounds {V : Type*} (c : Fin n → Bool)
    (χ : List (LitT n V))
    (hf : ∃ τ, (∀ v, IsFinite (τ v)) ∧ SatT c τ χ)
    (B : List (GroundBound n V))
    (hs : ∃ ρ, SatT c ρ χ ∧ ∀ b ∈ B, b.Holds c ρ) :
    ∃ τ, (∀ v, IsFinite (τ v)) ∧ SatT c τ χ ∧ ∀ b ∈ B, b.Holds c τ := by
  obtain ⟨δ, hδfin, hδ⟩ := hf
  have hf' : SatisfiableIn IsFinite (fun _ => false) (Full.signed c χ) :=
    ⟨FinitePinning.normalize c δ,
      (FinitePinning.normalize_class_iff (isFinite_normalize_iff c) δ).mpr hδfin,
      (FinitePinning.sat_normalize_iff c δ χ).mpr hδ⟩
  obtain ⟨ρ, hρ, hB⟩ := hs
  obtain ⟨β, hβfin, hβ, hβB⟩ := Full.finiteBoundPinning
    (Full.signed c χ) hf' (FinitePinning.pins c B)
    ⟨FinitePinning.normalize c ρ, (FinitePinning.sat_normalize_iff c ρ χ).mpr hρ,
      (FinitePinning.pins_normalize_iff c B ρ).mpr hB⟩
  have hfixed := FinitePinning.symmetrize_fixed c β δ
  refine ⟨FinitePinning.decode c (FinitePinning.symmetrize c β δ), ?_, ?_, ?_⟩
  · exact FinitePinning.decode_class (isFinite_normalize_iff c)
      (FinitePinning.symmetrize_finite c hβfin hδfin)
  · exact FinitePinning.sat_decode c (FinitePinning.symmetrize_sat hβ hδ) hfixed
  · exact FinitePinning.pins_decode hfixed (FinitePinning.symmetrize_pins δ hβB)

end DeciENSSE.Core.Mixed
