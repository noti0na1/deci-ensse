import DeciENSSE.Core.Words.Marked.Dictionary
import DeciENSSE.Tuple.Holes.Trie.Junctions
import DeciENSSE.Tuple.Holes.Trie.Markers

/-! # Transporting two marked cuts through a trie level

A `Mark` of a word tuple records two entering labels in two coordinates followed by the same
residual suffix. Each level of the marked descent classifies letters, parses words into blocks,
attaches a junction checker, and expands shortened blocks through a marked dictionary; this module
transports `Mark` across every step.

## Main declarations

- `Mark`: two entering labels visited with a common residual suffix.
- `mark_transport`, `mark_untransport`: transporting marks across a letter equivalence.
- `mark_check`, `mark_forget`: lifting and projecting marks across an auxiliary checking automaton.
- `Owners`, `parse_mark`: locating the blocks containing two marked cuts.
- `expand_mark`: lifting a mark back through expansion via a marked dictionary.
-/

namespace DeciENSSE.Core.Words.Marked

open Tuple Tuple.Holes.Trie Tuple.Holes.Trie.Reader Tuple.Holes.Trie.Block Tuple.Holes.Trie.Path

variable {ι α γ μ S Q : Type}

/-- Two entering labels `s` and `t` in coordinates `i` and `j` are visited with a common residual
suffix. -/
def Mark (D : Reader ι α S) (W : ι → List α) (i j : ι) (s t : Label ι α S) : Prop :=
  ∃ r, D.visits i (W i) s r ∧ D.visits j (W j) t r

private theorem enter_map_on (D : Reader ι α S) (E : Reader ι γ Q) (f : α → γ) (g : S → Q)
    {A : Set α} (steps : ∀ q a, a ∈ A → E.step (g q) (f a) = g (D.step q a))
    (q : S) (l : Label ι α S) (w : List α) (hw : ∀ a ∈ w, a ∈ A) :
    enter E.step (g q) (Sum.map id (Prod.map g f) l) (w.map f) =
      Sum.map id (Prod.map g f) (enter D.step q l w) := by
  induction w generalizing q l with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, enter_cons, steps _ _ (hw _ List.mem_cons_self)]
    exact ih _ (.inr (q, a)) (fun b hb => hw _ (List.mem_cons_of_mem _ hb))

private theorem map_visit_on (D : Reader ι α S) (E : Reader ι γ S) (f : α → γ)
    {A : Set α} (steps : ∀ q a, a ∈ A → E.step q (f a) = D.step q a)
    (start : E.start = D.start) {i : ι} {w r : List α} {l : Label ι α S}
    (hw : ∀ a ∈ w, a ∈ A) (h : D.visits i w l r) :
    E.visits i (w.map f) (mapLabel f l) (r.map f) := by
  obtain ⟨p, rfl, rfl⟩ := h
  refine ⟨p.map f, List.map_append .., ?_⟩
  rw [start]
  exact (enter_map_on D E f id steps _ (.inl i) p
    (fun a ha => hw a (List.mem_append_left _ ha))).symm

/-- Transport a mark forward along a letter equivalence. -/
theorem mark_transport (D : Reader ι α S) (e : α ≃ γ) {W : ι → List α} {i j : ι}
    {s t : Label ι α S} (h : Mark D W i j s t) :
    Mark (D.transport e) (fun i => (W i).map e) i j (mapLabel e s) (mapLabel e t) := by
  obtain ⟨r, hs, ht⟩ := h
  have mv := @map_visit_on ι α γ S D (D.transport e) e Set.univ (by simp [transport]) rfl
  exact ⟨r.map e, mv (by simp) hs, mv (by simp) ht⟩

/-- Pull a mark back along a letter equivalence. -/
theorem mark_untransport (D : Reader ι α S) (e : α ≃ γ) {W : ι → List γ} {i j : ι}
    {s t : Label ι α S} (h : Mark (D.transport e) W i j (mapLabel e s) (mapLabel e t)) :
    Mark D (fun i => (W i).map e.symm) i j s t := by
  obtain ⟨r, hs, ht⟩ := h
  have mv := @map_visit_on ι γ α S (D.transport e) D e.symm Set.univ (by intros; rfl) rfl
  have inv (l : Label ι α S) : mapLabel e.symm (mapLabel e l) = l := by
    rcases l with _ | ⟨_, _⟩ <;> simp [mapLabel]
  exact ⟨_, inv s ▸ mv (by simp) hs, inv t ▸ mv (by simp) ht⟩

private theorem forget_last (D : Reader ι α S) (ε : Q → α → Q) (init : ι → Q)
    (ok : Q → Prop) (i : ι) (w : List α) :
    forget ((D.check ε init ok).last i w) = D.last i w := by
  have h := enter_map_on (D.check ε init ok) D id Prod.fst (A := Set.univ) (by intros; rfl)
    ((D.check ε init ok).start i) (.inl i) w (by simp)
  simpa [Reader.last, forget, check] using h.symm

/-- Lift marked labels to the product reader with an auxiliary checking automaton. -/
theorem mark_check (D : Reader ι α S) (ε : Q → α → Q) (init : ι → Q) (ok : Q → Prop)
    {W : ι → List α} {i j : ι} {s t : Label ι α S} (h : Mark D W i j s t) :
    ∃ s' t', forget s' = s ∧ forget t' = t ∧ Mark (D.check ε init ok) W i j s' t' := by
  obtain ⟨r, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩ := h
  exact ⟨_, _, forget_last D ε init ok i p, forget_last D ε init ok j q, r,
    ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩

/-- Project marked labels from the product reader back onto the original reader. -/
theorem mark_forget (D : Reader ι α S) (ε : Q → α → Q) (init : ι → Q) (ok : Q → Prop)
    {W : ι → List α} {i j : ι} {s t : Label ι α (S × Q)}
    (h : Mark (D.check ε init ok) W i j s t) : Mark D W i j (forget s) (forget t) := by
  obtain ⟨r, ⟨p, hp, rfl⟩, ⟨q, hq, rfl⟩⟩ := h
  exact ⟨r, ⟨p, hp, forget_last D ε init ok i p⟩, ⟨q, hq, forget_last D ε init ok j q⟩⟩

/-- How two marked cuts sit inside their owning blocks: either both sit at closing block boundaries,
or both sit inside their blocks with identical remaining content and closing marker. -/
inductive Owners (D : Reader ι (α ⊕ μ) S) (s t : Label ι (α ⊕ μ) S)
    (l l' : Label ι (Block ι α μ) S) : Prop
  /-- Both marks are the closing labels of their blocks. -/
  | boundary : closing D l = s → closing D l' = t → Owners D s t l l'
  /-- Both marks lie inside their blocks with matching remaining content `y` and closing marker
  `m`. -/
  | interior (y : List α) (m : μ) : Inside D l s y m → Inside D l' t y m → Owners D s t l l'

/-- Identify the blocks owning two marked cuts together with their common residual block suffix. -/
theorem parse_mark (D : Reader ι (α ⊕ μ) S) {B : ι → List (Block ι α μ)}
    (hc : ∀ i, Linked (.inl i) (B i)) {i j : ι} {s t : Label ι (α ⊕ μ) S}
    (h : Mark D (fun i => expand (B i)) i j s t) :
    ∃ l l', Mark D.derived B i j l l' ∧ Owners D s t l l' := by
  obtain ⟨r, hs, ht⟩ := h
  by_cases hr : r = []
  · subst r
    exact ⟨_, _, ⟨[], visit_at_end .., visit_at_end ..⟩,
      .boundary ((last_expand D i _ (hc i)).symm.trans (visit_nil_iff.mp hs).symm)
        ((last_expand D j _ (hc j)).symm.trans (visit_nil_iff.mp ht).symm)⟩
  obtain ⟨l, R, y, m, hl, hy, he⟩ := (proper_cut_iff D i _ (hc i) hr).mp hs
  obtain ⟨l', R', y', m', hl', hy', he'⟩ := (proper_cut_iff D j _ (hc j) hr).mp ht
  have c₁ := linked_at_inside D i (hc i) hl hy
  have c₂ := linked_at_inside D j (hc j) hl' hy'
  have equ := he.symm.trans he'
  have pre := (rest_prefix_iff y y' m m' c₁ c₂).mp (by rw [equ])
  have rev := (rest_prefix_iff y' y m' m c₂ c₁).mp (by rw [equ])
  obtain ⟨rfl, rfl, hR⟩ := pre
  obtain rfl := hR.eq_of_length (Nat.le_antisymm hR.length_le rev.2.2.length_le)
  exact ⟨l, l', ⟨R, hl, hl'⟩, .interior _ _ hy hy'⟩

private theorem visit_supported (D : Reader ι α S) {A : Set α} {i : ι} {w r : List α}
    {l : Label ι α S} (hw : ∀ a ∈ w, a ∈ A) (hv : D.visits i w l r) : Supported A l := by
  obtain ⟨p, rfl, rfl⟩ := hv
  rcases List.eq_nil_or_concat p with rfl | ⟨q, c, rfl⟩
  · trivial
  · simp only [List.concat_eq_append, enter_append, enter_cons, enter_nil]
    exact hw _ (List.mem_append_left _ (by simp))

private theorem closing_mark [DecidableEq α] (D : Reader ι (α ⊕ μ) S)
    {A : Finset (List α)} {K : ℕ} (C : Dictionary (fun q a => D.step q (.inl a)) A K)
    (l : Label ι (Block ι α μ) S) (hl : Supported {b | b.content ∈ A} l) :
    closing D (mapLabel (C.rename D) l) = closing D l := by
  rcases l with _ | ⟨q, b⟩
  · rfl
  · exact congrArg (fun v => Sum.inr (v, Sum.inr b.close)) (C.step_rename D q b hl)

private theorem inside_mark [DecidableEq α] (D : Reader ι (α ⊕ μ) S)
    {A : Finset (List α)} {K : ℕ} {y : List α}
    (C : MarkedDictionary (fun q a => D.step q (.inl a)) A K y.length)
    {l : Label ι (Block ι α μ) S} {s : Label ι (α ⊕ μ) S} {m : μ}
    (hl : Supported {b | b.content ∈ A} l) (hs : Inside D l s y m) :
    Inside D (mapLabel (C.dict.rename D) l) s (letters (C.tailPath y)) m := by
  rcases l with i | ⟨q, b⟩
  · exact hs.elim
  · obtain ⟨x, hxy, rfl, rfl⟩ := hs
    have hb : b.content ∈ A := hl
    obtain ⟨p, hp, horig⟩ := C.cut x y (hxy ▸ hb) rfl
    rw [← hxy] at hp
    refine ⟨letters p, by change letters (C.dict.path b.content) = _; rw [hp, letters_append],
      rfl, ?_⟩
    have hv := C.dict.valid _ hb (reached D.step D.start (frontLabel q b.front))
    rw [hp, valid_append] at hv
    exact horig ▸ (enter_letters_map D.step Sum.inl _ (frontLabel q b.front) hv.1).symm

/-- A single marked dictionary (at the right distance determined by `own`) suffices to lift a
derived-level mark back through block expansion. -/
theorem expand_mark [DecidableEq α] (D : Reader ι (α ⊕ μ) S)
    {A : Finset (List α)} {K : ℕ} {U : ι → List (Block ι α μ)}
    (hu : ∀ i b, b ∈ U i → b.content ∈ A) (hc : ∀ i, Linked (.inl i) (U i))
    {i j : ι} {s t : Label ι (α ⊕ μ) S} {l l' : Label ι (Block ι α μ) S}
    (marked : Mark D.derived U i j l l') (own : Owners D s t l l') :
    ∃ n, ∀ C : MarkedDictionary (fun q a => D.step q (.inl a)) A K n,
      Mark D (fun i => expand ((U i).map (C.dict.rename D))) i j s t := by
  obtain ⟨R, h₁, h₂⟩ := marked
  let supp : Set (Block ι α μ) := {b | b.content ∈ A}
  have sl := visit_supported D.derived (A := supp) (hu i) h₁
  have tl := visit_supported D.derived (A := supp) (hu j) h₂
  have mv {K'} (C : Dictionary (fun q a => D.step q (.inl a)) A K') {a b}
      (h : D.derived.visits a (U a) b R) :
      D.derived.visits a ((U a).map (C.rename D)) (mapLabel (C.rename D) b) (R.map (C.rename D)) :=
    map_visit_on D.derived D.derived _ (A := supp) (C.step_rename D) rfl (hu a) h
  cases own with
  | boundary hs ht =>
    refine ⟨0, fun C => ⟨expand (R.map (C.dict.rename D)), ?_, ?_⟩⟩
    · rw [← hs, ← closing_mark D C.dict _ sl]
      exact visit_closing D i (C.dict.rename_linked D (hc i)) (mv C.dict h₁)
    · rw [← ht, ← closing_mark D C.dict _ tl]
      exact visit_closing D j (C.dict.rename_linked D (hc j)) (mv C.dict h₂)
  | interior y m hs ht =>
    refine ⟨y.length, fun C => ⟨(letters (C.tailPath y)).map Sum.inl ++
      Sum.inr m :: expand (R.map (C.dict.rename D)), ?_, ?_⟩⟩
    · exact (proper_cut_iff D i _ (C.dict.rename_linked D (hc i)) (by simp)).mpr
        ⟨_, _, _, m, mv C.dict h₁, inside_mark D C sl hs, rfl⟩
    · exact (proper_cut_iff D j _ (C.dict.rename_linked D (hc j)) (by simp)).mpr
        ⟨_, _, _, m, mv C.dict h₂, inside_mark D C tl ht, rfl⟩

end DeciENSSE.Core.Words.Marked
