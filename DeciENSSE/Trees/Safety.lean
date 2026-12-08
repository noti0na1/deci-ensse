import Mathlib.Tactic.Push
import DeciENSSE.Trees.Order

/-! # Finite witnesses to order failure

A trace follows a path through a tree and stays fixed once it hits a leaf (`⊥` or `⊤`). The
covariant order is equivalent to preserving `⊤`-prefixes and reflecting `⊥`-prefixes, so every
order failure has a finite path witness (`Safety.not_le_iff_unsafe`).

## Main declarations

- `Safety.descend`, `Safety.trace`, `Safety.trace_append`, `Safety.trace_mono`: leaf-freezing
  traces along paths.
- `Safety.HasLabel`, `Safety.trace_eq_bot_iff`, `Safety.trace_eq_top_iff`: leaf labels reached
  along a prefix.
- `Safety.not_le_iff_unsafe`: finite path witness to a covariant order failure.
- `CovPrefTop`, `CovPrefBot`, `hasLabel_dual`, `cov_le_iff_safe`: safety characterization of
  the covariant order.
-/

namespace DeciENSSE

variable {n : ℕ}

namespace Safety

/-- Follow one edge from the root, keeping a leaf (`⊥` or `⊤`) fixed. -/
def descend (t : Tree n) (i : Fin n) : Tree n :=
  if h : t.fn [] = some Sym.f then t.branch i h else t

/-- Descending from `⊥` stays at `⊥`. -/
@[simp] theorem descend_bot (i : Fin n) : descend Tree.bot i = Tree.bot := by
  simp [descend]

/-- Descending from `⊤` stays at `⊤`. -/
@[simp] theorem descend_top (i : Fin n) : descend Tree.top i = Tree.top := by
  simp [descend]

/-- Descending from a constructor node along `i` yields its `i`-th child. -/
@[simp] theorem descend_node (a : Fin n → Tree n) (i : Fin n) :
    descend (Tree.node a) i = a i := by
  ext1 w
  simp [descend, Tree.branch]

/-- The subtree at a path, or the first leaf encountered once the path leaves the domain. -/
def trace (t : Tree n) : List (Fin n) → Tree n
  | [] => t
  | i :: π => trace (descend t i) π

/-- The trace along the empty path is the tree itself. -/
@[simp] theorem trace_nil (t : Tree n) : trace t [] = t := rfl

/-- The trace along `i :: π` descends once along `i` and then follows `π`. -/
@[simp] theorem trace_cons (t : Tree n) (i : Fin n) (π : List (Fin n)) :
    trace t (i :: π) = trace (descend t i) π := rfl

/-- Every trace of `⊥` is `⊥`. -/
@[simp] theorem trace_bot (π : List (Fin n)) : trace Tree.bot π = Tree.bot := by
  induction π <;> simp_all

/-- Every trace of `⊤` is `⊤`. -/
@[simp] theorem trace_top (π : List (Fin n)) : trace Tree.top π = Tree.top := by
  induction π <;> simp_all

/-- Traces compose along concatenated paths. -/
theorem trace_append (t : Tree n) (π ρ : List (Fin n)) :
    trace t (π ++ ρ) = trace (trace t π) ρ := by
  induction π generalizing t <;> simp_all

/-- Descent is monotone in the covariant order. -/
theorem descend_mono {t u : Tree n} (h : t ≤ u) (i : Fin n) :
    descend t i ≤ descend u i := by
  rcases (Tree.le_iff_root_cases _ _).mp h with rfl | rfl | ⟨a, b, rfl, rfl, hab⟩
  · simp
  · simp
  · simpa using hab i

/-- Traces are monotone in the covariant order. -/
theorem trace_mono {t u : Tree n} (h : t ≤ u) (π : List (Fin n)) :
    trace t π ≤ trace u π := by
  induction π generalizing t u with
  | nil => exact h
  | cons i π ih => exact ih (descend_mono h i)

/-- The label `s` occurs at some prefix of `π` (possibly `π` itself). -/
def HasLabel (t : Tree n) (π : List (Fin n)) (s : Sym) : Prop :=
  ∃ τ, τ <+: π ∧ t.fn τ = some s

/-- At the empty path, a label occurs if and only if it is the root label. -/
@[simp] theorem hasLabel_nil (t : Tree n) (s : Sym) :
    HasLabel t [] s ↔ t.fn [] = some s := by
  simp [HasLabel]

private theorem hasLabel_leaf {t : Tree n} {a : Sym}
    (h₀ : t.fn [] = some a) (hcons : ∀ i τ, t.fn (i :: τ) = none)
    (π : List (Fin n)) (s : Sym) : HasLabel t π s ↔ s = a := by
  constructor
  · rintro ⟨τ, _, h⟩
    cases τ with
    | nil => exact (Option.some.inj (h₀.symm.trans h)).symm
    | cons i τ => simp [hcons] at h
  · rintro rfl
    exact ⟨[], List.nil_prefix, h₀⟩

/-- `⊥` has only the label `⊥` along every path. -/
@[simp] theorem hasLabel_bot (π : List (Fin n)) (s : Sym) :
    HasLabel Tree.bot π s ↔ s = Sym.bot :=
  hasLabel_leaf rfl Tree.bot_fn_cons π s

/-- `⊤` has only the label `⊤` along every path. -/
@[simp] theorem hasLabel_top (π : List (Fin n)) (s : Sym) :
    HasLabel Tree.top π s ↔ s = Sym.top :=
  hasLabel_leaf rfl Tree.top_fn_cons π s

/-- A leaf label occurs along `i :: π` in a constructor node if and only if it occurs along `π`
in the `i`-th child. -/
theorem hasLabel_node_cons (a : Fin n → Tree n) (i : Fin n) (π : List (Fin n))
    (s : Sym) (hs : s ≠ Sym.f) :
    HasLabel (Tree.node a) (i :: π) s ↔ HasLabel (a i) π s := by
  constructor
  · rintro ⟨τ, hp, h⟩
    cases τ with
    | nil => exact False.elim (hs (Option.some.inj h).symm)
    | cons j τ =>
      obtain ⟨ρ, he⟩ := hp
      obtain ⟨rfl, htail⟩ := List.cons.inj he
      exact ⟨τ, ⟨ρ, htail⟩, h⟩
  · rintro ⟨τ, ⟨ρ, he⟩, h⟩
    exact ⟨i :: τ, ⟨ρ, by simp [he]⟩, h⟩

/-- The trace along `π` is `⊥` if and only if some prefix of `π` is labeled `⊥`. -/
theorem trace_eq_bot_iff (t : Tree n) (π : List (Fin n)) :
    trace t π = Tree.bot ↔ HasLabel t π Sym.bot := by
  induction π generalizing t with
  | nil => simp
  | cons i π ih =>
    rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩
    · simp
    · simp
    · rw [trace_cons, descend_node, ih, hasLabel_node_cons _ _ _ _ (by decide)]

/-- The trace along `π` is `⊤` if and only if some prefix of `π` is labeled `⊤`. -/
theorem trace_eq_top_iff (t : Tree n) (π : List (Fin n)) :
    trace t π = Tree.top ↔ HasLabel t π Sym.top := by
  induction π generalizing t with
  | nil => simp
  | cons i π ih =>
    rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩
    · simp
    · simp
    · rw [trace_cons, descend_node, ih, hasLabel_node_cons _ _ _ _ (by decide)]

/-- No proper prefix of a path in the domain can carry a leaf label (`⊥` or `⊤`). -/
theorem not_hasLabel_of_label {t : Tree n} {π : List (Fin n)} {a s : Sym}
    (h : t.fn π = some a) (hs : s ≠ Sym.f) (ha : a ≠ s) : ¬ HasLabel t π s := by
  rintro ⟨τ, hp, ht⟩
  by_cases he : τ = π
  · subst τ
    exact ha (Option.some.inj (h.symm.trans ht))
  · have hf := t.label_eq_f_of_proper_prefix hp he (by simp [h])
    exact hs (Option.some.inj (ht.symm.trans hf))

/-- A failure of the covariant order is witnessed by a finite path `π` along which either `t`
avoids `⊥` while `u` reaches `⊥`, or `t` reaches `⊤` while `u` avoids `⊤`. -/
theorem not_le_iff_unsafe (t u : Tree n) :
    ¬ t ≤ u ↔ ∃ π, (trace t π ≠ Tree.bot ∧ trace u π = Tree.bot) ∨
      (trace t π = Tree.top ∧ trace u π ≠ Tree.top) := by
  constructor
  · intro h
    change ¬ (∀ π a b, t.fn π = some a → u.fn π = some b → a ≤ b) at h
    push Not at h
    obtain ⟨π, a, b, ht, hu, hab⟩ := h
    have hc : (b = Sym.bot ∧ a ≠ Sym.bot) ∨ (a = Sym.top ∧ b ≠ Sym.top) := by
      cases a <;> cases b <;> simp_all <;> exact absurd hab (by decide)
    refine ⟨π, ?_⟩
    rcases hc with ⟨rfl, ha⟩ | ⟨rfl, hb⟩
    · exact Or.inl ⟨fun hbot => not_hasLabel_of_label ht (by decide) ha
        ((trace_eq_bot_iff _ _).mp hbot),
        (trace_eq_bot_iff _ _).mpr ⟨π, List.prefix_refl _, hu⟩⟩
    · exact Or.inr ⟨(trace_eq_top_iff _ _).mpr ⟨π, List.prefix_refl _, ht⟩,
        fun htop => not_hasLabel_of_label hu (by decide) hb ((trace_eq_top_iff _ _).mp htop)⟩
  · rintro ⟨π, h⟩ hle
    have hm := trace_mono hle π
    rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hy] at hm
      exact hx ((Tree.le_bot_iff _).mp hm)
    · rw [hx] at hm
      exact hy ((Tree.top_le_iff _).mp hm)

end Safety

/-- Some prefix of `π` is labeled `⊤` in `t`. -/
abbrev CovPrefTop (π : List (Fin n)) (t : Tree n) := Safety.HasLabel t π Sym.top

/-- Some prefix of `π` is labeled `⊥` in `t`. -/
abbrev CovPrefBot (π : List (Fin n)) (t : Tree n) := Safety.HasLabel t π Sym.bot

/-- Leaf labels along paths in the dual tree are the flipped labels of the original tree. -/
theorem hasLabel_dual (t : Tree n) (π : List (Fin n)) (s : Sym) :
    Safety.HasLabel (Tree.dual t) π s ↔ Safety.HasLabel t π (Sym.flip true s) := by
  simp only [Safety.HasLabel, dual_fn]
  refine exists_congr fun τ => and_congr_right fun _ => ?_
  cases t.fn τ with
  | none => simp
  | some a => cases a <;> cases s <;> simp [Sym.flip]

/-- Safety characterization of the covariant order: `t ≤ u` if and only if every `⊤`-prefix of
`t` is a `⊤`-prefix of `u` and every `⊥`-prefix of `u` is a `⊥`-prefix of `t`. -/
theorem cov_le_iff_safe (t u : Tree n) :
    t ≤ u ↔ ∀ π, (CovPrefTop π t → CovPrefTop π u) ∧ (CovPrefBot π u → CovPrefBot π t) := by
  have h := Safety.not_le_iff_unsafe t u
  simp only [ne_eq, Safety.trace_eq_bot_iff, Safety.trace_eq_top_iff] at h
  simp only [CovPrefTop, CovPrefBot]
  rw [← not_iff_not, h]
  simp only [not_forall, not_and_or, exists_prop]
  exact exists_congr fun _ => ⟨fun h => h.symm.imp id And.symm, fun h => h.symm.imp And.symm id⟩

end DeciENSSE
