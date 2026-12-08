import DeciENSSE.Trees.Tree

/-! # Variance normalization

A variance vector `c : Fin n → Bool` assigns covariance (`false`) or contravariance (`true`) to
each argument of the constructor. The polarity of a path is the parity of its contravariant
positions (`false` for even/positive polarity, `true` for odd/negative polarity).

Normalization with initial polarity `p` exchanges `⊥` and `⊤` at every path `π` where
`Bool.xor p (polarity c π) = true`, preserving constructor labels and the domain. It converts the
variance-parameterized order into the covariant order (`treeLe_iff_normalize` in
`DeciENSSE.Trees.Order`).

## Main declarations

- `polarity`, `polarity_append`: path polarity and its behavior under concatenation.
- `Sym.flip`, `Sym.LeP`, `Sym.leP_iff_flip`: polarized label comparison.
- `Tree.normalize`, `normalize_node`, `normalize_involutive`: tree normalization.
- `Tree.dual`, `dual_le_iff`, `normalize_true`: leaf duality exchanging `⊥` and `⊤` everywhere.
- `normalize_not`, `normalize_dual`, `subtree_normalize`: interaction with negation, duality,
  and subtrees.
-/

namespace DeciENSSE

variable {n : ℕ}

/-- Parity of the contravariant positions along a path (`false` = even, `true` = odd). -/
def polarity (c : Fin n → Bool) : List (Fin n) → Bool
  | [] => false
  | i :: π => Bool.xor (c i) (polarity c π)

/-- The empty path has even polarity. -/
@[simp] theorem polarity_nil (c : Fin n → Bool) : polarity c [] = false := rfl

/-- Prepending a direction XORs its variance with the polarity of the suffix. -/
@[simp] theorem polarity_cons (c : Fin n → Bool) (i : Fin n) (π : List (Fin n)) :
    polarity c (i :: π) = Bool.xor (c i) (polarity c π) := rfl

/-- Under an all-covariant variance, every path has even polarity. -/
@[simp] theorem polarity_false (π : List (Fin n)) : polarity (fun _ => false) π = false := by
  induction π with
  | nil => rfl
  | cons i π ih => simp [polarity, ih]

/-- Polarity is additive (XOR) under path concatenation. -/
theorem polarity_append (c : Fin n → Bool) (π ρ : List (Fin n)) :
    polarity c (π ++ ρ) = Bool.xor (polarity c π) (polarity c ρ) := by
  induction π with
  | nil => simp
  | cons i π ih => simp [ih]

namespace Sym

/-- Compare two labels in the direction selected by the polarity `p`. -/
def LeP (p : Bool) (a b : Sym) : Prop :=
  if p then b ≤ a else a ≤ b

/-- Exchange `⊥` and `⊤` when `p = true`, leaving `f` fixed. -/
def flip : Bool → Sym → Sym
  | false, a => a
  | true, bot => top
  | true, f => f
  | true, top => bot

/-- Even polarity leaves a label unchanged. -/
@[simp] theorem flip_false (a : Sym) : flip false a = a := rfl

/-- The constructor label `f` is fixed by `flip`. -/
@[simp] theorem flip_f (p : Bool) : flip p f = f := by
  cases p <;> rfl

/-- Flipping twice with the same polarity is the identity. -/
@[simp] theorem flip_involutive (p : Bool) (a : Sym) : flip p (flip p a) = a := by
  cases p <;> cases a <;> rfl

/-- A flipped label is `f` if and only if the original label is `f`. -/
@[simp] theorem flip_eq_f_iff (p : Bool) (a : Sym) : flip p a = f ↔ a = f := by
  cases p <;> cases a <;> decide

/-- Oriented comparison `LeP p` is the plain order after flipping both labels by `p`. -/
theorem leP_iff_flip (p : Bool) (a b : Sym) :
    LeP p a b ↔ flip p a ≤ flip p b := by
  cases p <;> cases a <;> cases b <;> simp [LeP, flip]

end Sym

/-- Normalize a tree with initial polarity `p`, exchanging `⊥` and `⊤` at each path `π` where
`Bool.xor p (polarity c π) = true`. -/
def Tree.normalize (c : Fin n → Bool) (p : Bool) (t : Tree n) : Tree n where
  fn π := (t.fn π).map (Sym.flip (Bool.xor p (polarity c π)))
  wf := by
    refine ⟨by simpa using t.wf.1, fun π i => ?_⟩
    simpa only [Option.isSome_map, Option.map_eq_some_iff, Sym.flip_eq_f_iff,
      exists_eq_right] using t.wf.2 π i

/-- Normalization flips the label at `π` according to `Bool.xor p (polarity c π)`. -/
@[simp] theorem normalize_fn (c : Fin n → Bool) (p : Bool) (t : Tree n) (π : List (Fin n)) :
    (Tree.normalize c p t).fn π = (t.fn π).map (Sym.flip (Bool.xor p (polarity c π))) := rfl

/-- Normalization preserves the tree domain. -/
@[simp] theorem normalize_domain (c : Fin n → Bool) (p : Bool) (t : Tree n) (π : List (Fin n)) :
    ((Tree.normalize c p t).fn π).isSome = (t.fn π).isSome := by
  simp

/-- Normalization preserves constructor positions. -/
@[simp] theorem normalize_constructor (c : Fin n → Bool) (p : Bool) (t : Tree n)
    (π : List (Fin n)) :
    (Tree.normalize c p t).fn π = some Sym.f ↔ t.fn π = some Sym.f := by
  simp only [normalize_fn, Option.map_eq_some_iff, Sym.flip_eq_f_iff, exists_eq_right]

/-- Normalizing twice with the same variance and initial polarity is the identity. -/
@[simp] theorem normalize_involutive (c : Fin n → Bool) (p : Bool) (t : Tree n) :
    Tree.normalize c p (Tree.normalize c p t) = t := by
  ext1 π
  cases h : t.fn π <;> simp [h]

/-- Normalization is injective. -/
theorem normalize_injective (c : Fin n → Bool) (p : Bool) :
    Function.Injective (Tree.normalize c p) :=
  Function.LeftInverse.injective (normalize_involutive c p)

/-- Normalization maps `⊥` to `⊤` when `p = true` and leaves it fixed when `p = false`. -/
@[simp] theorem normalize_bot (c : Fin n → Bool) (p : Bool) :
    Tree.normalize c p Tree.bot = if p then Tree.top else Tree.bot := by
  ext1 π
  cases p <;> cases π <;> simp [Sym.flip]

/-- Normalization maps `⊤` to `⊥` when `p = true` and leaves it fixed when `p = false`. -/
@[simp] theorem normalize_top (c : Fin n → Bool) (p : Bool) :
    Tree.normalize c p Tree.top = if p then Tree.bot else Tree.top := by
  ext1 π
  cases p <;> cases π <;> simp [Sym.flip]

/-- Normalizing a constructor node normalizes child `i` with polarity `Bool.xor p (c i)`. -/
@[simp] theorem normalize_node (c : Fin n → Bool) (p : Bool) (a : Fin n → Tree n) :
    Tree.normalize c p (Tree.node a) =
      Tree.node (fun i => Tree.normalize c (Bool.xor p (c i)) (a i)) := by
  ext1 π
  cases π <;> simp

/-- Under an all-covariant variance, normalization with initial polarity `false` is the
identity. -/
@[simp] theorem normalize_false_variance (t : Tree n) :
    Tree.normalize (fun _ => false) false t = t := by
  ext1 π
  cases h : t.fn π <;> simp [h]

/-- Leaf duality: exchange `⊥` and `⊤` at every path while keeping constructors fixed. -/
def Tree.dual : Tree n → Tree n :=
  Tree.normalize (fun _ => false) true

/-- Duality flips every label. -/
@[simp] theorem dual_fn (t : Tree n) (π : List (Fin n)) :
    (Tree.dual t).fn π = (t.fn π).map (Sym.flip true) := by
  simp [Tree.dual]

/-- Duality is an involution. -/
@[simp] theorem dual_involutive (t : Tree n) : Tree.dual (Tree.dual t) = t :=
  normalize_involutive _ _ _

/-- The dual of `⊥` is `⊤`. -/
@[simp] theorem dual_bot : Tree.dual (Tree.bot : Tree n) = Tree.top := by
  simp [Tree.dual]

/-- The dual of `⊤` is `⊥`. -/
@[simp] theorem dual_top : Tree.dual (Tree.top : Tree n) = Tree.bot := by
  simp [Tree.dual]

/-- The dual of a constructor node is the node of the dualized children. -/
@[simp] theorem dual_node (a : Fin n → Tree n) :
    Tree.dual (Tree.node a) = Tree.node (fun i => Tree.dual (a i)) := by
  simp [Tree.dual]

/-- Normalization with initial polarity `true` is the dual of normalization with `false`. -/
@[simp] theorem normalize_true (c : Fin n → Bool) (t : Tree n) :
    Tree.normalize c true t = Tree.dual (Tree.normalize c false t) := by
  ext1 π
  cases h : t.fn π with
  | none => simp [h]
  | some a => cases hp : polarity c π <;> simp [h, hp]

/-- Duality reverses the covariant order. -/
@[simp] theorem dual_le_iff (t u : Tree n) : Tree.dual t ≤ Tree.dual u ↔ u ≤ t := by
  constructor
  · intro h π a b ha hb
    have hh := h π (Sym.flip true b) (Sym.flip true a) (by simp [hb]) (by simp [ha])
    exact (Sym.leP_iff_flip true b a).mpr hh
  · intro h π a b ha hb
    obtain ⟨a', ha', rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨b', hb', rfl⟩ := Option.map_eq_some_iff.mp hb
    simpa using (Sym.leP_iff_flip true a' b').mp (h π b' a' hb' ha')

/-! ## Extremes, duals, and subtrees -/

/-- The dual of `t` is `⊥` if and only if `t = ⊤`. -/
@[simp] theorem dual_eq_bot_iff (t : Tree n) : Tree.dual t = Tree.bot ↔ t = Tree.top :=
  ⟨fun h => by simpa using congrArg Tree.dual h, fun h => h ▸ dual_top⟩

/-- The dual of `t` is `⊤` if and only if `t = ⊥`. -/
@[simp] theorem dual_eq_top_iff (t : Tree n) : Tree.dual t = Tree.top ↔ t = Tree.bot :=
  ⟨fun h => by simpa using congrArg Tree.dual h, fun h => h ▸ dual_bot⟩

/-- Normalization with initial polarity `false` yields `⊥` if and only if `t = ⊥`. -/
@[simp] theorem normalize_false_eq_bot_iff (c : Fin n → Bool) (t : Tree n) :
    Tree.normalize c false t = Tree.bot ↔ t = Tree.bot :=
  ⟨fun h => by simpa using congrArg (Tree.normalize c false) h, fun h => by simp [h]⟩

/-- Normalization with initial polarity `false` yields `⊤` if and only if `t = ⊤`. -/
@[simp] theorem normalize_false_eq_top_iff (c : Fin n → Bool) (t : Tree n) :
    Tree.normalize c false t = Tree.top ↔ t = Tree.top :=
  ⟨fun h => by simpa using congrArg (Tree.normalize c false) h, fun h => by simp [h]⟩

/-- Negating the initial polarity dualizes the normalized tree. -/
@[simp] theorem normalize_not (c : Fin n → Bool) (p : Bool) (t : Tree n) :
    Tree.normalize c (!p) t = Tree.dual (Tree.normalize c p t) := by
  cases p <;> simp

/-- Normalizing the dual of `t` with polarity `p` is normalizing `t` with polarity `!p`. -/
theorem normalize_dual (c : Fin n → Bool) (p : Bool) (t : Tree n) :
    Tree.normalize c p (Tree.dual t) = Tree.normalize c (!p) t := by
  ext1 π
  cases h : t.fn π with
  | none => simp [h]
  | some a =>
    cases p <;> cases hp : polarity c π <;> cases a <;> simp [h, hp, Sym.flip]

/-- Taking the subtree at `π` commutes with normalization, shifting the initial polarity by
`polarity c π` (both sides are `none` outside the domain of `t`). -/
theorem subtree_normalize (c : Fin n → Bool) (p : Bool) (t : Tree n) (π : List (Fin n)) :
    (Tree.normalize c p t).subtree π =
      (t.subtree π).map (Tree.normalize c (Bool.xor p (polarity c π))) := by
  unfold Tree.subtree
  by_cases h : (t.fn π).isSome
  · rw [dite_eq_left (by simpa using h), dite_eq_left h]
    simp only [Option.map_some, Option.some.injEq]
    ext1 ρ
    simp [polarity_append]
  · rw [dite_eq_right (by simpa using h), dite_eq_right h]
    rfl

end DeciENSSE
