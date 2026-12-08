import DeciENSSE.Core.Full.Closure
import DeciENSSE.Support.Median

/-! # Least shapes of flat constraints

For a covariant flat system `Γ`, the *least shape* (`leastShape Γ`) constructs a tree with the
minimal constructor domain forced by `Γ`: it places `f` only at paths with both lower and upper
constructor support (`LowerLabel` and `UpperLabel`), places `⊥` where there is upper support but
no lower constructor support, and places `⊤` everywhere else, pruned below the first leaf
(`Support.Median.prune`). Note that "least" refers to minimizing the constructor skeleton
(unconstrained positions receive `⊤`), not the subtyping order `≤`.

When `Γ` has no label clash, `leastShape Γ` solves `Γ` (`leastShape_sat`), and it serves as the
base assignment for finite and sign-symmetric solutions.

## Main declarations

- `LowerLabel`, `UpperLabel`: supported lower and upper labels along paths.
- `shapeLabel`, `leastShape`, `leastShape_sat`: the least-shape construction and its soundness.
-/

namespace DeciENSSE.Core.Full

open Support.Median

variable {n : ℕ} {V : Type*} {Γ : List (LitT n V)}

/-! ## Supported lower and upper labels -/

/-- Supported lower bounds on the label of `x` at path `π`. -/
def LowerLabel (Γ : List (LitT n V)) (π : List (Fin n)) : Sym → V → Prop
  | .top, x => ∃ y, LitT.eqTop y ∈ Γ ∧ LowerAt Γ π y x
  | .f, x => ∃ a y, LitT.fLe a y ∈ Γ ∧ LowerAt Γ π y x
  | .bot, _ => True

/-- At the root, lower constructor support coincides with `LowerF`. -/
@[simp] theorem lowerLabel_nil_f {x : V} :
    LowerLabel Γ [] .f x ↔ LowerF Γ x := by
  simp [LowerLabel, LowerF]

/-- A lower constructor literal propagates lower support one level up. -/
theorem LowerLabel.cons_fLe {π : List (Fin n)} {g : Sym} {a : Fin n → V} {x : V}
    (hl : LitT.fLe a x ∈ Γ) (i : Fin n) (h : LowerLabel Γ π g (a i)) :
    LowerLabel Γ (i :: π) g x := by
  cases g with
  | bot => trivial
  | f =>
    obtain ⟨b, y, hy, hp⟩ := h
    exact ⟨b, y, hy, .cons hl (.refl x) hp⟩
  | top =>
    obtain ⟨y, hy, hp⟩ := h
    exact ⟨y, hy, .cons hl (.refl x) hp⟩

/-- Cancel an upper path prefix from a lower label judgment. -/
theorem LowerLabel.decompose {π π' : List (Fin n)} {g : Sym} {x y : V}
    (h : LowerLabel Γ (π ++ π') g x) (hu : UpperAt Γ π x y) :
    LowerLabel Γ π' g y := by
  cases g with
  | bot => trivial
  | f =>
    obtain ⟨a, z, hz, hp⟩ := h
    exact ⟨a, z, hz, hp.decompose_lower hu⟩
  | top =>
    obtain ⟨z, hz, hp⟩ := h
    exact ⟨z, hz, hp.decompose_lower hu⟩

/-- Supported upper bounds on the label of `x` at path `π`. -/
def UpperLabel (Γ : List (LitT n V)) (π : List (Fin n)) : Sym → V → Prop
  | .bot, x => ∃ y, LitT.eqBot y ∈ Γ ∧ UpperAt Γ π x y
  | .f, x => ∃ y b, LitT.leF y b ∈ Γ ∧ UpperAt Γ π x y
  | .top, _ => True

/-- Cancel a lower path prefix from an upper label judgment. -/
theorem UpperLabel.decompose {π π' : List (Fin n)} {g : Sym} {x y : V}
    (h : UpperLabel Γ (π ++ π') g x) (hl : LowerAt Γ π y x) :
    UpperLabel Γ π' g y := by
  cases g with
  | top => trivial
  | bot =>
    obtain ⟨z, hz, hp⟩ := h
    exact ⟨z, hz, hl.decompose_upper hp⟩
  | f =>
    obtain ⟨z, b, hz, hp⟩ := h
    exact ⟨z, b, hz, hl.decompose_upper hp⟩

/-- An upper constructor literal propagates upper support one level up. -/
theorem UpperLabel.cons_leF {π : List (Fin n)} {g : Sym} {x : V} {b : Fin n → V}
    (hl : LitT.leF x b ∈ Γ) (i : Fin n) (h : UpperLabel Γ π g (b i)) :
    UpperLabel Γ (i :: π) g x := by
  cases g with
  | top => trivial
  | bot =>
    obtain ⟨y, hy, hp⟩ := h
    exact ⟨y, hy, .cons (.refl x) hl hp⟩
  | f =>
    obtain ⟨y, c, hy, hp⟩ := h
    exact ⟨y, c, hy, .cons (.refl x) hl hp⟩

/-- At the root, upper bottom support coincides with `UpperBot`. -/
@[simp] theorem upperLabel_nil_bot {x : V} :
    UpperLabel Γ [] .bot x ↔ UpperBot Γ x := by
  simp [UpperLabel, UpperBot]

/-- At the root, upper constructor support coincides with `UpperF`. -/
@[simp] theorem upperLabel_nil_f {x : V} :
    UpperLabel Γ [] .f x ↔ UpperF Γ x := by
  simp [UpperLabel, UpperF]

/-! ## Shape labels and least-shape trees -/

open Classical in
/-- Total labeling of the least shape: `f` under two-sided constructor support, `⊥` when there is
no lower constructor support but `⊥` or `f` is supported from above, and `⊤` otherwise. -/
noncomputable def shapeLabel (Γ : List (LitT n V)) (x : V) (π : List (Fin n)) : Sym :=
  if LowerLabel Γ π .f x ∧ UpperLabel Γ π .f x then .f
  else if ¬ LowerLabel Γ π .f x ∧ (UpperLabel Γ π .bot x ∨ UpperLabel Γ π .f x) then .bot
  else .top

/-- `shapeLabel Γ x π = .f` if and only if both lower and upper constructor support hold. -/
theorem shapeLabel_eq_f_iff {π : List (Fin n)} {x : V} :
    shapeLabel Γ x π = .f ↔ LowerLabel Γ π .f x ∧ UpperLabel Γ π .f x := by
  unfold shapeLabel
  split_ifs <;> simp_all

/-- `shapeLabel Γ x π = .bot` if and only if lower constructor support fails and upper `⊥` or `f`
support holds. -/
theorem shapeLabel_eq_bot_iff {π : List (Fin n)} {x : V} :
    shapeLabel Γ x π = .bot ↔ ¬ LowerLabel Γ π .f x ∧
      (UpperLabel Γ π .bot x ∨ UpperLabel Γ π .f x) := by
  unfold shapeLabel
  split_ifs <;> simp_all

/-- Lower constructor support forces the shape label to be at least `f`. -/
theorem f_le_shapeLabel {π : List (Fin n)} {x : V}
    (h : LowerLabel Γ π .f x) : Sym.f ≤ shapeLabel Γ x π := by
  cases he : shapeLabel Γ x π with
  | bot => exact False.elim ((shapeLabel_eq_bot_iff.mp he).1 h)
  | f => exact le_rfl
  | top => exact Sym.le_top _

/-- Upper constructor support forces the shape label to be at most `f`. -/
theorem shapeLabel_le_f {π : List (Fin n)} {x : V}
    (h : UpperLabel Γ π .f x) : shapeLabel Γ x π ≤ Sym.f := by
  by_cases hl : LowerLabel Γ π .f x
  · rw [shapeLabel_eq_f_iff.mpr ⟨hl, h⟩]
  · rw [shapeLabel_eq_bot_iff.mpr ⟨hl, Or.inr h⟩]
    exact Sym.bot_le _

/-- Shape labels are monotone whenever lower constructor support transports forward from
`(x, π)` to `(y, τ)` and upper support transports backward from `(y, τ)` to `(x, π)`. -/
theorem shapeLabel_mono {π τ : List (Fin n)} {x y : V}
    (hl : LowerLabel Γ π .f x → LowerLabel Γ τ .f y)
    (hu : ∀ g, UpperLabel Γ τ g y → UpperLabel Γ π g x) :
    shapeLabel Γ x π ≤ shapeLabel Γ y τ := by
  cases he : shapeLabel Γ y τ with
  | top => exact Sym.le_top _
  | f => exact shapeLabel_le_f (hu .f (shapeLabel_eq_f_iff.mp he).2)
  | bot =>
    obtain ⟨hn, hbot⟩ := shapeLabel_eq_bot_iff.mp he
    rw [shapeLabel_eq_bot_iff.mpr ⟨fun hx => hn (hl hx), hbot.imp (hu .bot) (hu .f)⟩]

/-- The least shape of `x`, obtained by pruning `shapeLabel Γ x` below the first leaf on each
path. -/
noncomputable def leastShape (Γ : List (LitT n V)) (x : V) : Tree n :=
  prune (shapeLabel Γ x)

open Classical in
/-- `leastShape Γ x` retains `shapeLabel Γ x π` on surviving paths and is `none` elsewhere. -/
theorem leastShape_fn (Γ : List (LitT n V)) (x : V) (π : List (Fin n)) :
    (leastShape Γ x).fn π =
      if Active (shapeLabel Γ x) π then some (shapeLabel Γ x π) else none :=
  prune_fn _ _

/-- The root of `leastShape Γ x` carries `shapeLabel Γ x []`. -/
@[simp] theorem leastShape_fn_nil (Γ : List (LitT n V)) (x : V) :
    (leastShape Γ x).fn [] = some (shapeLabel Γ x []) := by
  simp [leastShape_fn]

/-- Every label present in `leastShape Γ x` equals `shapeLabel Γ x π`. -/
theorem leastShape_label_eq {π : List (Fin n)} {x : V} {a : Sym}
    (h : (leastShape Γ x).fn π = some a) : a = shapeLabel Γ x π := by
  rw [leastShape_fn] at h
  split at h
  · exact (Option.some.inj h).symm
  · contradiction

/-! ## Satisfaction by the least shape -/

/-- Without a label clash, a variable constrained to `⊥` has least shape `⊥`. -/
theorem leastShape_eq_bot (hn : ¬ LabelClash Γ) {x : V}
    (hl : LitT.eqBot x ∈ Γ) : leastShape Γ x = Tree.bot := by
  apply (Tree.root_eq_bot_iff _).mp
  rw [leastShape_fn_nil]
  congr 1
  have hu : UpperBot Γ x := ⟨x, hl, .refl x⟩
  exact shapeLabel_eq_bot_iff.mpr
    ⟨fun hf => hn ⟨x, Or.inr (Or.inr ⟨lowerLabel_nil_f.mp hf, hu⟩)⟩,
      Or.inl (upperLabel_nil_bot.mpr hu)⟩

/-- Without a label clash, a variable constrained to `⊤` has least shape `⊤`. -/
theorem leastShape_eq_top (hn : ¬ LabelClash Γ) {x : V}
    (hl : LitT.eqTop x ∈ Γ) : leastShape Γ x = Tree.top := by
  have htop : LowerTop Γ x := ⟨x, hl, .refl x⟩
  have hub : ¬ UpperLabel Γ [] .bot x :=
    fun h => hn ⟨x, Or.inl ⟨htop, upperLabel_nil_bot.mp h⟩⟩
  have huf : ¬ UpperLabel Γ [] .f x :=
    fun h => hn ⟨x, Or.inr (Or.inl ⟨htop, upperLabel_nil_f.mp h⟩)⟩
  apply (Tree.root_eq_top_iff _).mp
  simp [leastShape_fn_nil, shapeLabel, hub, huf]

/-- The least shape satisfies every constructor lower bound. -/
theorem node_le_leastShape {a : Fin n → V} {x : V} (hl : LitT.fLe a x ∈ Γ) :
    Tree.node (leastShape Γ ∘ a) ≤ leastShape Γ x := by
  intro π c d hc hd
  rw [leastShape_label_eq hd]
  cases π with
  | nil =>
    obtain rfl : c = .f := (Option.some.inj hc).symm
    exact f_le_shapeLabel ⟨a, x, hl, .nil (.refl x)⟩
  | cons i π =>
    rw [leastShape_label_eq (hc : (leastShape Γ (a i)).fn π = some c)]
    have hp : LowerAt Γ [i] (a i) x := .cons hl (.refl x) (.nil (.refl _))
    exact shapeLabel_mono (fun h => h.cons_fLe hl i)
      (fun _ h => UpperLabel.decompose (π := [i]) h hp)

/-- The least shape satisfies every constructor upper bound. -/
theorem leastShape_le_node {x : V} {b : Fin n → V} (hl : LitT.leF x b ∈ Γ) :
    leastShape Γ x ≤ Tree.node (leastShape Γ ∘ b) := by
  intro π c d hc hd
  rw [leastShape_label_eq hc]
  cases π with
  | nil =>
    obtain rfl : d = .f := (Option.some.inj hd).symm
    exact shapeLabel_le_f ⟨x, b, hl, .nil (.refl x)⟩
  | cons i π =>
    rw [leastShape_label_eq (hd : (leastShape Γ (b i)).fn π = some d)]
    have hp : UpperAt Γ [i] x (b i) := .cons (.refl x) hl (.nil (.refl _))
    exact shapeLabel_mono (fun h => LowerLabel.decompose (π := [i]) h hp)
      (fun _ h => h.cons_leF hl i)

/-- The least shape is monotone along derived variable inequalities. -/
theorem leastShape_mono {x y : V} (h : Derives Γ x y) :
    leastShape Γ x ≤ leastShape Γ y := by
  intro π a b ha hb
  rw [leastShape_label_eq ha, leastShape_label_eq hb]
  apply shapeLabel_mono
  · rintro ⟨c, z, hz, hp⟩
    exact ⟨c, z, hz, hp.trans_right h⟩
  · intro g hg
    cases g with
    | top => trivial
    | bot =>
      obtain ⟨z, hz, hp⟩ := hg
      exact ⟨z, hz, hp.trans_left h⟩
    | f =>
      obtain ⟨z, c, hz, hp⟩ := hg
      exact ⟨z, c, hz, hp.trans_left h⟩

/-- Without a label clash, the least shape is a covariant solution of `Γ`. -/
theorem leastShape_sat (hn : ¬ LabelClash Γ) : Covariant.Sat (leastShape Γ) Γ := by
  intro l hl
  cases l with
  | le x y => exact leastShape_mono (.lit hl)
  | leF x b => exact leastShape_le_node hl
  | fLe a x => exact node_le_leastShape hl
  | eqBot x => exact leastShape_eq_bot hn hl
  | eqTop x => exact leastShape_eq_top hn hl

end DeciENSSE.Core.Full
