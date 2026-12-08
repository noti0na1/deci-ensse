import DeciENSSE.Tuple.Holes.Trie.Reader

/-! # Renaming the letters of a transition reader

`Reader.isHole_map` transports a hole of a transition reader `D` to a transition reader `E` along a
letter renaming `f`. Provided `f` is injective on a set `A` containing all letters of the hole,
preserves transitions on `A` and coordinate start states, maps accepted labels to accepted labels,
and reflects admitted label pairs over `A`, the image tuple is a hole of `E`. Labels are mapped by
`Reader.mapLabel`, and `Reader.Supported A` asserts that a label's entering letter lies in `A`.

The trie descent uses this lemma twice: once to partition the alphabet into ordinary letters and
markers (`Reader.transport`), and once to replace each block by its shortened block
(`Dictionary.isHole_rename`).

## Main declarations

- `Reader.mapLabel`, `Reader.Supported`: renaming cut labels and restricting their letter support.
- `Reader.isHole_map`: letter renaming preserves holes.
-/

namespace DeciENSSE.Tuple.Holes.Trie.Reader

variable {ι α γ S : Type}

/-- The cut label obtained by renaming the entering letter with `f`. -/
def mapLabel (f : α → γ) : Label ι α S → Label ι γ S :=
  Sum.map id (Prod.map id f)

/-- A cut label is supported on `A` when its entering letter lies in `A`; coordinate starts are
always supported. -/
def Supported (A : Set α) : Label ι α S → Prop
  | .inl _ => True
  | .inr (_, a) => a ∈ A

private theorem enter_supported (δ : S → α → S) (q : S) {A : Set α}
    {l : Label ι α S} (hl : Supported A l) {w : List α} (hw : ∀ a ∈ w, a ∈ A) :
    Supported A (enter δ q l w) := by
  induction w generalizing q l with
  | nil => exact hl
  | cons a w ih =>
    exact ih (δ q a) (l := .inr (q, a)) (hw _ List.mem_cons_self)
      (fun b hb => hw b (List.mem_cons_of_mem _ hb))

private theorem enter_map (D : Reader ι α S) (E : Reader ι γ S) (f : α → γ)
    {A : Set α} (step : ∀ q a, a ∈ A → E.step q (f a) = D.step q a) (q : S) (l : Label ι α S)
    {w : List α} (hw : ∀ a ∈ w, a ∈ A) :
    enter E.step q (mapLabel f l) (w.map f) = mapLabel f (enter D.step q l w) := by
  induction w generalizing q l with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, enter_cons, step _ _ (hw _ List.mem_cons_self)]
    exact ih _ (.inr (q, a)) (fun b hb => hw b (List.mem_cons_of_mem _ hb))

private theorem visit_map (D : Reader ι α S) (E : Reader ι γ S) (f : α → γ)
    {A : Set α} (step : ∀ q a, a ∈ A → E.step q (f a) = D.step q a) (start : E.start = D.start)
    {i : ι} {w : List α} (hw : ∀ a ∈ w, a ∈ A) {l : Label ι γ S} {r : List γ}
    (hv : E.visits i (w.map f) l r) :
    ∃ t u, D.visits i w t u ∧ Supported A t ∧ (∀ a ∈ u, a ∈ A) ∧
      l = mapLabel f t ∧ r = u.map f := by
  obtain ⟨p, hp, rfl⟩ := hv
  obtain ⟨x, u, rfl, rfl, rfl⟩ := List.map_eq_append_iff.mp hp
  have hx (a) (ha : a ∈ x) := hw a (List.mem_append_left _ ha)
  refine ⟨_, u, ⟨x, rfl, rfl⟩, enter_supported _ _ (l := .inl i) trivial hx,
    fun a ha => hw _ (List.mem_append_right _ ha), ?_, rfl⟩
  rw [start]
  exact enter_map D E f step _ (.inl i) hx

private theorem reflect_prefix (f : α → γ) {A : Set α} (hinj : Set.InjOn f A)
    {x y : List α} (hx : ∀ a ∈ x, a ∈ A) (hy : ∀ a ∈ y, a ∈ A)
    (hp : x.map f <+: y.map f) : x <+: y := by
  induction x generalizing y with
  | nil => exact List.nil_prefix
  | cons a x ih =>
    cases y with
    | nil => simp at hp
    | cons b y =>
      obtain ⟨he, ht⟩ := List.cons_prefix_cons.mp hp
      exact List.cons_prefix_cons.mpr ⟨hinj (hx _ List.mem_cons_self) (hy _ List.mem_cons_self) he,
        ih (fun c hc => hx c (List.mem_cons_of_mem _ hc))
          (fun c hc => hy c (List.mem_cons_of_mem _ hc)) ht⟩

/-- Renaming the letters of a hole of `D` yields a hole of `E`, provided the renaming is injective
on a set `A` covering all letters of the hole, preserves transitions on `A` and start states, maps
accepted labels to accepted labels, and reflects admitted pairs over `A` (for both `admits` and
`admitsFinal`). -/
theorem isHole_map (D : Reader ι α S) (E : Reader ι γ S) (f : α → γ) (A : Set α)
    (inj : Set.InjOn f A) (step : ∀ q a, a ∈ A → E.step q (f a) = D.step q a)
    (start : E.start = D.start)
    (accepts : ∀ i l, Supported A l → D.accepts i l → E.accepts i (mapLabel f l))
    (adm : ∀ i j l t, Supported A l → Supported A t →
      E.admits i j (mapLabel f l) (mapLabel f t) → D.admits i j l t)
    (fin : ∀ i j l t, Supported A l → Supported A t →
      E.admitsFinal i j (mapLabel f l) (mapLabel f t) → D.admitsFinal i j l t)
    {W : ι → List α} (hw : ∀ i a, a ∈ W i → a ∈ A) (h : D.IsHole W) :
    E.IsHole (fun i => (W i).map f) := by
  have hl i : E.last i ((W i).map f) = mapLabel f (D.last i (W i)) := by
    rw [last, start]
    exact enter_map D E f step _ (.inl i) (hw i)
  have hs i : Supported A (D.last i (W i)) := enter_supported _ _ (l := .inl i) trivial (hw i)
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [hl]
    exact accepts i _ (hs i) (h.eligible i)
  · intro i j s t v w hi hj hn hp hadm
    obtain ⟨s₀, v₀, hosi, hsi, hv₀, rfl, rfl⟩ := visit_map D E f step start (hw i) hi
    obtain ⟨t₀, w₀, tarj, htj, hw₀, rfl, rfl⟩ := visit_map D E f step start (hw j) hj
    exact h.proper i j s₀ t₀ v₀ w₀ hosi tarj (by simpa using hn)
      (reflect_prefix f inj hw₀ hv₀ hp) (adm _ _ _ _ hsi htj hadm)
  · intro i j s v hi hadm
    obtain ⟨s₀, v₀, hosi, hsi, _, rfl, rfl⟩ := visit_map D E f step start (hw i) hi
    rw [hl] at hadm
    exact h.terminal i j s₀ v₀ hosi (fin _ _ _ _ hsi (hs j) hadm)

end DeciENSSE.Tuple.Holes.Trie.Reader
