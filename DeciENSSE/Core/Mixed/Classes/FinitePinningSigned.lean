import DeciENSSE.Core.Full.Observations
import DeciENSSE.Core.Mixed.Horn.Leaf
import DeciENSSE.Support.Median

/-! # Finite signed symmetrization

The signed correspondence `ρ ↦ normalize c ρ` identifies tree assignments under variance `c` with
covariant assignments on `V × Bool` fixed by sign duality `signDual`. Given a signed solution `A`
of `Full.signed c χ` and any solution `D` of `χ`, the pointwise median
`symmetrize c A D = treeMedian A (signDual A) (normalize c D)` is fixed by `signDual`
(`symmetrize_fixed`), solves `Full.signed c χ` (`symmetrize_sat`), and stays finite whenever both
`A` and `D` are finite (`symmetrize_finite`).

## Main declarations

- `FinitePinning.normalize`, `FinitePinning.signDual`, `FinitePinning.decode`: correspondence
  between assignments and sign-symmetric signed assignments.
- `FinitePinning.sat_normalize_iff`, `FinitePinning.sat_decode`: satisfaction transfer.
- `FinitePinning.normalize_class_iff`, `FinitePinning.decode_class`: tree-class preservation.
- `FinitePinning.symmetrize`, `FinitePinning.symmetrize_fixed`, `FinitePinning.symmetrize_sat`,
  `FinitePinning.symmetrize_finite`: median symmetrization.
-/

namespace DeciENSSE.Core.Mixed.FinitePinning

open Core.Full

variable {n : ℕ} {V : Type*}

/-- Normalize each variable at both signs to obtain a signed covariant assignment. -/
def normalize (c : Fin n → Bool) (ρ : V → Tree n) (z : V × Bool) : Tree n :=
  Tree.normalize c z.2 (ρ z.1)

/-- Swap variable signs and dualize the corresponding trees. -/
def signDual (A : V × Bool → Tree n) (z : V × Bool) : Tree n :=
  Tree.dual (A (z.1, !z.2))

/-- Recover an assignment under variance `c` from a signed assignment by normalizing its positive
copy. -/
def decode (c : Fin n → Bool) (A : V × Bool → Tree n) (v : V) : Tree n :=
  Tree.normalize c false (A (v, false))

/-- Sign duality is involutive. -/
@[simp] theorem signDual_involutive (A : V × Bool → Tree n) :
    signDual (signDual A) = A := by
  funext z
  simp [signDual]

/-- Every normalized assignment is fixed by sign duality. -/
@[simp] theorem normalize_fixed (c : Fin n → Bool) (ρ : V → Tree n) :
    signDual (normalize c ρ) = normalize c ρ := by
  funext ⟨v, s⟩
  simp [normalize, signDual]

/-- Normalizing a decoded sign-symmetric assignment recovers it. -/
theorem normalize_decode (c : Fin n → Bool) {A : V × Bool → Tree n}
    (h : signDual A = A) : normalize c (decode c A) = A := by
  funext ⟨v, s⟩
  cases s
  · simp [normalize, decode]
  · have hh := congrFun h (v, true)
    simpa [normalize, decode, signDual] using hh

/-- Normalization preserves and reflects every tree class invariant under `Tree.normalize` (such as
`IsFinite` and `IsRegular`). -/
theorem normalize_class_iff {c : Fin n → Bool} {C : Tree n → Prop}
    (hC : ∀ s t, C (Tree.normalize c s t) ↔ C t) (ρ : V → Tree n) :
    (∀ z, C (normalize c ρ z)) ↔ ∀ v, C (ρ v) :=
  ⟨fun h v => (hC false _).mp (h (v, false)), fun h z => (hC z.2 _).mpr (h z.1)⟩

/-- Decoding preserves every tree class invariant under `Tree.normalize`. -/
theorem decode_class {c : Fin n → Bool} {C : Tree n → Prop}
    (hC : ∀ s t, C (Tree.normalize c s t) ↔ C t) {A : V × Bool → Tree n}
    (hA : ∀ z, C (A z)) (v : V) : C (decode c A v) :=
  (hC false _).mpr (hA (v, false))

/-- Satisfaction of `Full.signed c χ` decomposes over the signed translations of the literals in
`χ`. -/
@[simp] theorem sat_signed_iff (c : Fin n → Bool) (A : V × Bool → Tree n)
    (χ : List (LitT n V)) :
    SatT (fun _ => false) A (Full.signed c χ) ↔
      ∀ l ∈ χ, SatT (fun _ => false) A (Full.signedLit c l) := by
  constructor
  · intro h l hl m hm
    exact h m (List.mem_flatMap.mpr ⟨l, hl, hm⟩)
  · intro h m hm
    obtain ⟨l, hl, hm⟩ := List.mem_flatMap.mp hm
    exact h l hl m hm

/-- Normalization preserves and reflects satisfaction of a single literal. -/
theorem holds_normalize_iff (c : Fin n → Bool) (ρ : V → Tree n) (l : LitT n V) :
    SatT (fun _ => false) (normalize c ρ) (Full.signedLit c l) ↔ HoldsT c ρ l := by
  cases l <;> simp [Full.signedLit, SatT, HoldsT, normalize, treeLe_iff_normalize,
    normalize_node, ← dual_node, Function.comp_def]

/-- Normalization preserves and reflects satisfaction of a constraint list. -/
theorem sat_normalize_iff (c : Fin n → Bool) (ρ : V → Tree n)
    (χ : List (LitT n V)) :
    SatT (fun _ => false) (normalize c ρ) (Full.signed c χ) ↔ SatT c ρ χ := by
  rw [sat_signed_iff]
  simp_rw [holds_normalize_iff]
  rfl

/-- Sign duality preserves covariant solutions of `Full.signed c χ`. -/
theorem sat_signDual {c : Fin n → Bool} {A : V × Bool → Tree n}
    {χ : List (LitT n V)} (h : SatT (fun _ => false) A (Full.signed c χ)) :
    SatT (fun _ => false) (signDual A) (Full.signed c χ) := by
  rw [sat_signed_iff] at h ⊢
  intro l hl
  have hh := h l hl
  cases l <;> simpa [Full.signedLit, SatT, HoldsT, signDual, ← dual_node,
    Function.comp_def, and_comm] using hh

/-- Decoding a sign-symmetric covariant solution of `Full.signed c χ` solves `χ` under variance
`c`. -/
theorem sat_decode (c : Fin n → Bool) {A : V × Bool → Tree n}
    {χ : List (LitT n V)} (h : SatT (fun _ => false) A (Full.signed c χ))
    (hf : signDual A = A) : SatT c (decode c A) χ := by
  apply (sat_normalize_iff c _ χ).mp
  rwa [normalize_decode c hf]

/-- Covariant satisfaction of flat systems is closed under pointwise tree median. -/
theorem sat_median {A B D : V → Tree n} {χ : List (LitT n V)}
    (ha : SatT (fun _ => false) A χ) (hb : SatT (fun _ => false) B χ)
    (hd : SatT (fun _ => false) D χ) :
    SatT (fun _ => false) (fun v => Support.Median.treeMedian (A v) (B v) (D v)) χ := by
  intro l hl
  have h₁ := ha l hl
  have h₂ := hb l hl
  have h₃ := hd l hl
  cases l with
  | le u v =>
    simp only [HoldsT, treeLe_false_iff_le] at *
    exact Support.Median.treeMedian_mono h₁ h₂ h₃
  | fLe a u =>
    simp only [HoldsT, treeLe_false_iff_le] at *
    have hh := Support.Median.treeMedian_mono h₁ h₂ h₃
    simpa only [Support.Median.treeMedian_node, Function.comp_def] using hh
  | leF u a =>
    simp only [HoldsT, treeLe_false_iff_le] at *
    have hh := Support.Median.treeMedian_mono h₁ h₂ h₃
    simpa only [Support.Median.treeMedian_node, Function.comp_def] using hh
  | eqBot u =>
    change Support.Median.treeMedian (A u) (B u) (D u) = Tree.bot
    change A u = Tree.bot at h₁
    change B u = Tree.bot at h₂
    simp [h₁, h₂]
  | eqTop u =>
    change Support.Median.treeMedian (A u) (B u) (D u) = Tree.top
    change A u = Tree.top at h₁
    change B u = Tree.top at h₂
    simp [h₁, h₂]

/-- Pointwise median of a signed assignment, its sign dual, and a normalized assignment. -/
noncomputable def symmetrize (c : Fin n → Bool) (A : V × Bool → Tree n)
    (D : V → Tree n) (z : V × Bool) : Tree n :=
  Support.Median.treeMedian (A z) (signDual A z) (normalize c D z)

/-- Median symmetrization is fixed by sign duality. -/
theorem symmetrize_fixed (c : Fin n → Bool) (A : V × Bool → Tree n)
    (D : V → Tree n) : signDual (symmetrize c A D) = symmetrize c A D := by
  funext ⟨v, s⟩
  simp only [signDual, symmetrize, normalize, Support.Median.dual_treeMedian,
    dual_involutive, Bool.not_not, normalize_not]
  rw [Support.Median.treeMedian_swap]

/-- Median symmetrization preserves solutions of `Full.signed c χ` when `D` solves `χ`. -/
theorem symmetrize_sat {c : Fin n → Bool} {A : V × Bool → Tree n}
    {D : V → Tree n} {χ : List (LitT n V)}
    (ha : SatT (fun _ => false) A (Full.signed c χ)) (hd : SatT c D χ) :
    SatT (fun _ => false) (symmetrize c A D) (Full.signed c χ) :=
  sat_median ha (sat_signDual ha) ((sat_normalize_iff c _ χ).mpr hd)

/-- Median symmetrization of finite assignments yields a finite assignment. -/
theorem symmetrize_finite (c : Fin n → Bool) {A : V × Bool → Tree n}
    {D : V → Tree n} (hA : ∀ z, Full.IsFinite (A z))
    (hD : ∀ v, Full.IsFinite (D v)) (z : V × Bool) :
    Full.IsFinite (symmetrize c A D z) := by
  obtain ⟨a, ha⟩ := hA z
  obtain ⟨a', ha'⟩ := (Full.isFinite_dual_iff _).mpr (hA (z.1, !z.2))
  obtain ⟨d, hd⟩ := (Full.isFinite_normalize_iff c z.2 _).mpr (hD z.1)
  obtain ⟨m, hm⟩ := Support.Median.exists_ftree_treeMedian a a' d
  exact ⟨m, by rw [hm, ha, ha', hd]; rfl⟩

end DeciENSSE.Core.Mixed.FinitePinning
