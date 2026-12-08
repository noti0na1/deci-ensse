import DeciENSSE.Core.Full.FiniteSat
import DeciENSSE.Core.Mixed.Classes.FinitePinningSigned
import DeciENSSE.Core.Mixed.Summaries.Signed

/-! # Sign-symmetric solutions and finite satisfiability with variance

The signed translation of a system with variance is closed under the sign involution `dualLitT`,
which swaps the two signed copies of each variable, reverses inequalities, and exchanges `⊥` and
`⊤` (`FlipClosed`). Consequently, the least shape `B` and its sign dual share the same constructor
positions (`leastShape_sameShape_signDual`). Selecting `B` at paths of even signed polarity and its
sign dual elsewhere produces a sign-symmetric assignment (`select`) that solves the signed
translation (`select_sat`) and preserves depth bounds (`select_depth`). Decoding it shows that
satisfiability with variance is absence of label clashes (`sat_iff_not_labelClash`) and finite
satisfiability with variance coincides with finite covariant satisfiability of the signed
translation (`satFin_iff_signed`), decided by `satB` and `satFinB`.

## Main declarations

- `dualLitT`, `FlipClosed`, `signed_flipClosed`: sign involution on signed literals.
- `SameShape`, `mix`, `select`, `select_sat`, `select_fixed`, `select_depth`: polarity-based
  sign-symmetric selector.
- `sat_iff_not_labelClash`, `satB`, `satB_iff`: arbitrary-tree satisfiability and its executable
  test.
- `satFin_iff_signed`, `satFinB`, `satFinB_iff`: finite satisfiability and its executable test.
-/

namespace DeciENSSE.Core.Mixed.SignSelection

open Core.Full Core.Mixed.FinitePinning

variable {n : ℕ} {V : Type*}

/-! ## Sign involution on signed literals -/

/-- Reverse a signed literal, flip the signs of its variables, and exchange `⊥` and `⊤`. -/
def dualLitT : LitT n (V × Bool) → LitT n (V × Bool)
  | .le x y => .le (flipV y) (flipV x)
  | .leF x a => .fLe (flipV ∘ a) (flipV x)
  | .fLe a x => .leF (flipV x) (flipV ∘ a)
  | .eqBot x => .eqTop (flipV x)
  | .eqTop x => .eqBot (flipV x)

/-- A signed constraint system closed under `dualLitT`. -/
def FlipClosed (ψ : List (LitT n (V × Bool))) : Prop := ∀ l ∈ ψ, dualLitT l ∈ ψ

/-- Every literal translates into a pair exchanged by `dualLitT`. -/
theorem signed_flipClosed (c : Fin n → Bool) (Γ : List (LitT n V)) :
    FlipClosed (Full.signed c Γ) := by
  intro l hl
  obtain ⟨m, hm, hl⟩ := List.mem_flatMap.mp hl
  apply List.mem_flatMap.mpr
  refine ⟨m, hm, ?_⟩
  cases m <;> simp only [Full.signedLit, List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
  all_goals rcases hl with rfl | rfl <;> simp [dualLitT, flipV, Function.comp_def]

/-! ## Action of the sign involution on derivations and shape labels -/

section Exchange

variable {ψ : List (LitT n (V × Bool))}

/-- On a flip-closed system, `flipV` reverses derivations. -/
theorem derives_flip (hc : FlipClosed ψ) {u v : V × Bool} (h : Derives ψ u v) :
    Derives ψ (flipV v) (flipV u) := by
  induction h with
  | refl => exact .refl _
  | lit hl => exact .lit (hc _ hl)
  | trans _ _ ih ih' => exact ih'.trans ih
  | decomp i hl _ hu ih => exact Derives.decomp i (hc _ hu) ih (hc _ hl)

/-- On a flip-closed system, `flipV` maps lower path judgments to upper ones. -/
theorem lowerAt_flip (hc : FlipClosed ψ) {π : List (Fin n)} {x y : V × Bool}
    (h : LowerAt ψ π x y) : UpperAt ψ π (flipV y) (flipV x) := by
  induction h with
  | nil hd => exact .nil (derives_flip hc hd)
  | cons hl hd _ ih => exact .cons (derives_flip hc hd) (hc _ hl) ih

/-- On a flip-closed system, `flipV` maps upper path judgments to lower ones. -/
theorem upperAt_flip (hc : FlipClosed ψ) {π : List (Fin n)} {x y : V × Bool}
    (h : UpperAt ψ π x y) : LowerAt ψ π (flipV y) (flipV x) := by
  induction h with
  | nil hd => exact .nil (derives_flip hc hd)
  | cons hd hl _ ih => exact .cons (hc _ hl) (derives_flip hc hd) ih

/-- Lower constructor support at `z` coincides with upper constructor support at `flipV z`. -/
theorem lowerLabel_f_flip (hc : FlipClosed ψ) (z : V × Bool) (π : List (Fin n)) :
    LowerLabel ψ π .f z ↔ UpperLabel ψ π .f (flipV z) := by
  constructor
  · rintro ⟨a, y, hl, hp⟩
    exact ⟨flipV y, flipV ∘ a, hc _ hl, lowerAt_flip hc hp⟩
  · rintro ⟨y, b, hl, hp⟩
    exact ⟨flipV ∘ b, flipV y, hc _ hl, by simpa using upperAt_flip hc hp⟩

/-- Upper constructor support at `z` coincides with lower constructor support at `flipV z`. -/
theorem upperLabel_f_flip (hc : FlipClosed ψ) (z : V × Bool) (π : List (Fin n)) :
    UpperLabel ψ π .f z ↔ LowerLabel ψ π .f (flipV z) := by
  simpa using (lowerLabel_f_flip hc (flipV z) π).symm

/-- Constructor positions of `shapeLabel` are invariant under `flipV`. -/
theorem shapeLabel_f_flip (hc : FlipClosed ψ) (z : V × Bool) (π : List (Fin n)) :
    shapeLabel ψ z π = .f ↔ shapeLabel ψ (flipV z) π = .f := by
  rw [shapeLabel_eq_f_iff, shapeLabel_eq_f_iff, lowerLabel_f_flip hc z π,
    upperLabel_f_flip hc z π, and_comm]

/-- Active paths of `shapeLabel` are invariant under `flipV`. -/
theorem active_shape_flip (hc : FlipClosed ψ) (z : V × Bool) (π : List (Fin n)) :
    Support.Median.Active (shapeLabel ψ z) π ↔
      Support.Median.Active (shapeLabel ψ (flipV z)) π := by
  simp only [Support.Median.Active, shapeLabel_f_flip hc z]

/-- Constructor positions of `leastShape` agree at `z` and `flipV z`. -/
theorem leastShape_f_flip (hc : FlipClosed ψ) (z : V × Bool) (π : List (Fin n)) :
    (leastShape ψ z).fn π = some .f ↔ (leastShape ψ (flipV z)).fn π = some .f := by
  classical
  have ha := active_shape_flip hc z π
  have hf := shapeLabel_f_flip hc z π
  rw [leastShape_fn, leastShape_fn]
  split_ifs <;> simp_all

end Exchange

/-! ## Equal shapes and polarity-based mixing -/

/-- Two trees have the same shape when they share the same constructor positions (hence the same
domain). -/
def SameShape (a b : Tree n) : Prop := ∀ π, a.fn π = some .f ↔ b.fn π = some .f

/-- Trees of the same shape have identical domains. -/
theorem SameShape.domain {a b : Tree n} (h : SameShape a b) (π : List (Fin n)) :
    (a.fn π).isSome = (b.fn π).isSome := by
  apply Bool.eq_iff_iff.mpr
  cases π using List.reverseRecOn with
  | nil => simp [Tree.root_isSome]
  | append_singleton π i => simp only [Tree.child_isSome_iff, h π]

/-- Mix two same-shape trees: read `b` where `p ⊕ polarity c π = true` and `a` elsewhere. -/
def mix (c : Fin n → Bool) (p : Bool) (a b : Tree n) (h : SameShape a b) : Tree n where
  fn π := if Bool.xor p (polarity c π) then b.fn π else a.fn π
  wf := by
    refine ⟨by cases p <;> simp [a.wf.1, b.wf.1], fun π i => ?_⟩
    have hd := h.domain (π ++ [i])
    have hf := h π
    cases Bool.xor p (polarity c (π ++ [i])) <;>
      cases Bool.xor p (polarity c π) <;> simp_all [Tree.child_isSome_iff]

/-- Labeling of a mixed tree at path `π`. -/
@[simp] theorem mix_fn (c : Fin n → Bool) (p : Bool) (a b : Tree n) (h : SameShape a b)
    (π : List (Fin n)) :
    (mix c p a b h).fn π = if Bool.xor p (polarity c π) then b.fn π else a.fn π := rfl

/-- Mixing preserves the common domain. -/
theorem mix_domain (c : Fin n → Bool) (p : Bool) (a b : Tree n) (h : SameShape a b)
    (π : List (Fin n)) : ((mix c p a b h).fn π).isSome = (a.fn π).isSome := by
  simp only [mix_fn]
  split <;> simp_all [h.domain π]

/-- On a flip-closed system, `leastShape` and its sign dual have the same shape. -/
theorem leastShape_sameShape_signDual {ψ : List (LitT n (V × Bool))} (hc : FlipClosed ψ)
    (z : V × Bool) : SameShape (leastShape ψ z) (signDual (leastShape ψ) z) := fun π =>
  (leastShape_f_flip hc z π).trans
    (normalize_constructor (fun _ => false) true (leastShape ψ (flipV z)) π).symm

/-! ## Sign coherence and polarity selector -/

/-- A signed system is sign-coherent when variable inequalities preserve signs and constructor
children shift signs according to `c`. -/
def SignCoherent (c : Fin n → Bool) (ψ : List (LitT n (V × Bool))) : Prop :=
  (∀ x y, LitT.le x y ∈ ψ → x.2 = y.2) ∧
  (∀ u a, LitT.leF u a ∈ ψ → ∀ i, (a i).2 = Bool.xor u.2 (c i)) ∧
  (∀ a u, LitT.fLe a u ∈ ψ → ∀ i, (a i).2 = Bool.xor u.2 (c i))

/-- Every signed translation `Full.signed c Γ` is sign-coherent. -/
theorem signed_signCoherent (c : Fin n → Bool) (Γ : List (LitT n V)) :
    SignCoherent c (Full.signed c Γ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v h
    obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp h
    cases l <;> simp [Full.signedLit] at hl
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  · intro u a h i
    obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp h
    cases l <;> simp [Full.signedLit] at hl
    all_goals obtain ⟨rfl, rfl⟩ := hl; simp
  · intro a u h i
    obtain ⟨l, _, hl⟩ := List.mem_flatMap.mp h
    cases l <;> simp [Full.signedLit] at hl
    all_goals obtain ⟨rfl, rfl⟩ := hl; simp

/-- Polarity selector: read `B` at paths with `z.2 ⊕ polarity c π = false` and `signDual B`
elsewhere. -/
def select (c : Fin n → Bool) (B : V × Bool → Tree n)
    (h : ∀ z, SameShape (B z) (signDual B z)) (z : V × Bool) : Tree n :=
  mix c z.2 (B z) (signDual B z) (h z)

/-- Labeling of `select` at path `π`. -/
theorem select_fn (c : Fin n → Bool) (B : V × Bool → Tree n)
    (h : ∀ z, SameShape (B z) (signDual B z)) (z : V × Bool) (π : List (Fin n)) :
    (select c B h z).fn π =
      if Bool.xor z.2 (polarity c π) then (signDual B z).fn π else (B z).fn π := rfl

/-- Selection preserves the domain of `B`. -/
theorem select_domain (c : Fin n → Bool) (B : V × Bool → Tree n)
    (h : ∀ z, SameShape (B z) (signDual B z)) (z : V × Bool) (π : List (Fin n)) :
    ((select c B h z).fn π).isSome = ((B z).fn π).isSome :=
  mix_domain _ _ _ _ _ _

/-- Selection preserves any uniform depth bound on `B`. -/
theorem select_depth (c : Fin n → Bool) (B : V × Bool → Tree n)
    (h : ∀ z, SameShape (B z) (signDual B z)) {D : ℕ}
    (hB : ∀ z π, ((B z).fn π).isSome → π.length ≤ D) (z : V × Bool) (π : List (Fin n))
    (hπ : ((select c B h z).fn π).isSome) : π.length ≤ D :=
  hB z π (by rwa [select_domain] at hπ)

/-- The selected assignment is fixed by sign duality. -/
theorem select_fixed (c : Fin n → Bool) (B : V × Bool → Tree n)
    (h : ∀ z, SameShape (B z) (signDual B z)) : signDual (select c B h) = select c B h := by
  funext ⟨u, p⟩
  ext1 π
  simp only [signDual, dual_fn, select_fn, Bool.not_not]
  cases p <;> cases polarity c π <;> simp [Option.map_map, Function.comp_def]

/-- Selection preserves satisfaction of any sign-coherent system solved by both `B` and
`signDual B`. -/
theorem select_sat_of_coherent {c : Fin n → Bool} {ψ : List (LitT n (V × Bool))}
    (hψ : SignCoherent c ψ) {B : V × Bool → Tree n} (hs : Covariant.Sat B ψ)
    (hS : Covariant.Sat (signDual B) ψ)
    (h : ∀ z, SameShape (B z) (signDual B z)) : Covariant.Sat (select c B h) ψ := by
  intro l hl
  have hb := hs l hl
  have hc := hS l hl
  cases l with
  | le u v =>
    simp only [Covariant.Holds] at hb hc ⊢
    intro π r s hr hs'
    rw [select_fn, hψ.1 u v hl] at hr
    rw [select_fn] at hs'
    split at hr <;> rename_i he
    · rw [ite_eq_left he] at hs'
      exact hc π r s hr hs'
    · rw [ite_eq_right he] at hs'
      exact hb π r s hr hs'
  | eqBot u =>
    simp only [Covariant.Holds] at hb hc ⊢
    ext1 π
    simp only [select_fn, hb, hc, ite_self]
  | eqTop u =>
    simp only [Covariant.Holds] at hb hc ⊢
    ext1 π
    simp only [select_fn, hb, hc, ite_self]
  | leF u a =>
    simp only [Covariant.Holds] at hb hc ⊢
    intro π r s hr hs'
    cases π with
    | nil =>
      obtain rfl : s = .f := (Option.some.inj hs').symm
      rw [select_fn] at hr
      split at hr
      · exact hc [] _ _ hr rfl
      · exact hb [] _ _ hr rfl
    | cons i π =>
      simp only [Tree.node_fn_cons, Function.comp_apply, select_fn, hψ.2.1 u a hl i] at hs'
      rw [select_fn, polarity_cons, ← Bool.xor_assoc] at hr
      split at hr <;> rename_i he
      · rw [ite_eq_left he] at hs'
        exact hc (i :: π) _ _ hr hs'
      · rw [ite_eq_right he] at hs'
        exact hb (i :: π) _ _ hr hs'
  | fLe a u =>
    simp only [Covariant.Holds] at hb hc ⊢
    intro π r s hr hs'
    cases π with
    | nil =>
      obtain rfl : r = .f := (Option.some.inj hr).symm
      rw [select_fn] at hs'
      split at hs'
      · exact hc [] _ _ rfl hs'
      · exact hb [] _ _ rfl hs'
    | cons i π =>
      simp only [Tree.node_fn_cons, Function.comp_apply, select_fn, hψ.2.2 a u hl i] at hr
      rw [select_fn, polarity_cons, ← Bool.xor_assoc] at hs'
      split at hs' <;> rename_i he
      · rw [ite_eq_left he] at hr
        exact hc (i :: π) _ _ hr hs'
      · rw [ite_eq_right he] at hr
        exact hb (i :: π) _ _ hr hs'

/-- The selected assignment solves `Full.signed c Γ` whenever `B` does. -/
theorem select_sat {c : Fin n → Bool} {Γ : List (LitT n V)} {B : V × Bool → Tree n}
    (hs : Covariant.Sat B (Full.signed c Γ)) (h : ∀ z, SameShape (B z) (signDual B z)) :
    Covariant.Sat (select c B h) (Full.signed c Γ) :=
  select_sat_of_coherent (signed_signCoherent c Γ) hs
    ((Full.satT_covariant _ _).mp (sat_signDual ((Full.satT_covariant _ _).mpr hs))) h

/-! ## Arbitrary and finite satisfiability with variance -/

/-- Polarity selector applied to the least shape of `Full.signed c Γ`. -/
noncomputable def selectedShape (c : Fin n → Bool) (Γ : List (LitT n V)) : V × Bool → Tree n :=
  select c (leastShape (Full.signed c Γ)) (leastShape_sameShape_signDual (signed_flipClosed c Γ))

/-- Without a label clash in `Full.signed c Γ`, decoding `selectedShape` solves `Γ` under variance
`c`. -/
theorem decode_selectedShape_sat {c : Fin n → Bool} {Γ : List (LitT n V)}
    (hl : ¬ LabelClash (Full.signed c Γ)) :
    SatT c (FinitePinning.decode c (selectedShape c Γ)) Γ :=
  sat_decode c ((Full.satT_covariant _ _).mpr (select_sat (leastShape_sat hl) _))
    (select_fixed _ _ _)

/-- A system under variance `c` is satisfiable if and only if its signed translation has no label
clash. -/
theorem sat_iff_not_labelClash (c : Fin n → Bool) (Γ : List (LitT n V)) :
    (∃ ρ, SatT c ρ Γ) ↔ ¬ LabelClash (Full.signed c Γ) := by
  constructor
  · rintro ⟨ρ, hρ⟩ hl
    exact hl.unsatisfiable ⟨_, (Full.satT_covariant _ _).mp ((sat_normalize_iff c ρ Γ).mpr hρ)⟩
  · exact fun hl => ⟨_, decode_selectedShape_sat hl⟩

/-- Executable satisfiability test under variance `c`: absence of label clashes in
`Full.signed c Γ`. -/
def satB [Fintype V] [DecidableEq V] (c : Fin n → Bool) (Γ : List (LitT n V)) : Bool :=
  !labelClashB (Full.signed c Γ)

/-- `satB` decides satisfiability under variance `c`. -/
theorem satB_iff [Fintype V] [DecidableEq V] (c : Fin n → Bool) (Γ : List (LitT n V)) :
    satB c Γ = true ↔ ∃ ρ, SatT c ρ Γ := by
  rw [sat_iff_not_labelClash, satB, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, labelClashB_iff]

/-- A finite covariant solution of `Full.signed c Γ` yields a finite solution of `Γ` under variance
`c` by decoding `selectedShape`. -/
theorem finite_selected_solution [Fintype V] {c : Fin n → Bool} {Γ : List (LitT n V)}
    (hs : ∃ σ : V × Bool → FTree n, Covariant.Sat (FTree.toTree ∘ σ) (Full.signed c Γ)) :
    ∃ σ : V → FTree n, SatT c (FTree.toTree ∘ σ) Γ := by
  obtain ⟨hl, hc⟩ := satFin_iff.mp hs
  have hd (u : V) (π : List (Fin n))
      (hπ : ((FinitePinning.decode c (selectedShape c Γ) u).fn π).isSome) :
      π.length < Fintype.card (V × Bool) * Fintype.card (V × Bool) + 2 :=
    Nat.lt_succ_of_le (select_depth c _ _ (leastShape_depth hc) (u, false) π
      (by simpa [FinitePinning.decode, selectedShape] using hπ))
  choose σ hσ using fun u => Characterization.exists_ftree_of_bounded _ _ (hd u)
  have he : FTree.toTree ∘ σ = FinitePinning.decode c (selectedShape c Γ) := funext hσ
  exact ⟨σ, he ▸ decode_selectedShape_sat hl⟩

/-- A system has a finite solution under variance `c` if and only if its signed translation has a
finite covariant solution. -/
theorem satFin_iff_signed [Fintype V] (c : Fin n → Bool) (Γ : List (LitT n V)) :
    (∃ σ : V → FTree n, SatT c (FTree.toTree ∘ σ) Γ) ↔
      ∃ σ : V × Bool → FTree n, Covariant.Sat (FTree.toTree ∘ σ) (Full.signed c Γ) := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun z => (σ z.1).normalize c z.2, ?_⟩
    have he : (FTree.toTree ∘ fun z => (σ z.1).normalize c z.2) =
        FinitePinning.normalize c (FTree.toTree ∘ σ) :=
      funext fun z => by simp [FinitePinning.normalize]
    rw [he, ← Full.satT_covariant]
    exact (sat_normalize_iff c _ Γ).mpr hσ
  · exact finite_selected_solution

/-- Executable finite-satisfiability test under variance `c`, run on `Full.signed c Γ`. -/
def satFinB [Fintype V] [DecidableEq V] (c : Fin n → Bool) (Γ : List (LitT n V)) : Bool :=
  Covariant.satFinB (Full.signed c Γ)

/-- `satFinB` decides finite satisfiability under variance `c`. -/
theorem satFinB_iff [Fintype V] [DecidableEq V] (c : Fin n → Bool) (Γ : List (LitT n V)) :
    satFinB c Γ = true ↔ ∃ σ : V → FTree n, SatT c (FTree.toTree ∘ σ) Γ :=
  (Covariant.satFinB_iff _).trans (satFin_iff_signed c Γ).symm

end DeciENSSE.Core.Mixed.SignSelection
