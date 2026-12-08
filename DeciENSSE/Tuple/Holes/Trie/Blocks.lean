import DeciENSSE.Tuple.Holes.Trie.Derived
import DeciENSSE.Tuple.Holes.Trie.Dictionary
import DeciENSSE.Tuple.Holes.Trie.Renaming

/-! # Shortening block contents jointly

At each level of the trie descent, the contents of all blocks appearing in a hole of the derived
reader are compressed jointly. A *shortened dictionary* (`Dictionary`) for a finite set `A` of
block contents assigns to each word in `A` a loop-elision path valid from every state for the
ordinary-letter transitions; the paths are coherent, and their retained words have a reverse trie
with at most `2 * |A| * K` edges. Such a dictionary exists whenever `K` bounds the size of the
transition monoid (`Dictionary.ofActions`, via `Path.exists_dictionary`).

Replacing the content of each block by its retained word (`Dictionary.rename`) preserves linked
block lists (`Dictionary.rename_linked`) and maps holes of the derived reader to holes
(`Dictionary.isHole_rename`). Markers are unchanged, so one shortened dictionary serves all front
and closing markers. Path validity preserves block transitions (`Dictionary.step_rename`) and cut
labels (`Path.enter_letters_map`), while coherence ensures that the block renaming is injective and
lifts aligned cuts from renamed blocks back to original blocks with identical labels.

## Main declarations

- `Path.enter_letters_map`: a valid path preserves the cut label at its endpoint.
- `Dictionary`, `Dictionary.ofActions`: shortened dictionaries of block contents.
- `Dictionary.rename`, `Dictionary.rename_linked`, `Dictionary.step_rename`: block renaming and its
  invariants.
- `Dictionary.isHole_rename`: shortening block contents preserves holes of the derived reader.
-/

namespace DeciENSSE.Tuple.Holes.Trie

open Path Reader Block

variable {ι α μ S : Type}

namespace Path

/-- Along a path valid for letters read through `f`, the cut label after the retained word equals
the cut label after the original word. -/
theorem enter_letters_map {γ : Type} (δ : S → γ → S) (f : α → γ) (q : S) (l : Label ι γ S)
    {p : List (Chunk α)} (h : Valid (fun s a => δ s (f a)) q p) :
    enter δ q l ((letters p).map f) = enter δ q l ((original p).map f) := by
  induction p generalizing q l with
  | nil => rfl
  | cons z p ih =>
    obtain ⟨g, a⟩ := z
    have he : runFrom δ q (g.map f) = q := (List.foldl_map ..).trans h.1
    simp only [letters, original, List.map_cons, List.flatMap_cons, List.append_assoc,
      List.singleton_append, List.map_append, enter_append, enter_cons, he]
    exact ih _ _ h.2

end Path

/-- A shortened dictionary for a finite word set `A`: a coherent choice of loop-elision paths valid
from every state of `δ`, whose retained words have a reverse trie with at most `2 * |A| * K`
edges. -/
structure Dictionary [DecidableEq α] (δ : S → α → S) (A : Finset (List α)) (K : ℕ) where
  /-- The loop-elision path assigned to each word. -/
  path : List α → List (Chunk α)
  /-- Each word in `A` is reconstructed as the original word of its path. -/
  original_eq : ∀ x ∈ A, original (path x) = x
  /-- Every path for `x ∈ A` is valid from every state. -/
  valid : ∀ x ∈ A, ∀ q, Valid δ q (path x)
  /-- Path suffixes with equal retained words are equal, gaps included. -/
  coherent : ∀ x ∈ A, ∀ y ∈ A, ∀ p r, p <:+ path x → r <:+ path y → letters p = letters r → p = r
  /-- The retained words have a reverse trie with at most `2 * |A| * K` edges. -/
  bound : (trieEdges (A.image (fun x => letters (path x)))).card ≤ 2 * A.card * K

namespace Dictionary

variable [DecidableEq α]

/-- Every finite word set `A` admits a shortened dictionary whenever `K` bounds the transition
monoid of `δ`. -/
noncomputable def ofActions (δ : S → α → S) (A : Finset (List α)) {K : ℕ}
    (hK : ActionBound δ K) : Dictionary δ A K := by
  classical
  apply Classical.choice
  rcases A.eq_empty_or_nonempty with rfl | he
  · exact ⟨⟨fun _ => [], by simp, by simp, by simp, by simp [trieEdges]⟩⟩
  · obtain ⟨F, hF, hc, hv, hb⟩ := exists_dictionary δ hK A he
    have rep x (hx : x ∈ A) : ∃ p ∈ F, original p = x := Finset.mem_image.mp (hF ▸ hx)
    let path x := if h : x ∈ A then (rep x h).choose else []
    have spec x (hx : x ∈ A) : path x ∈ F ∧ original (path x) = x := by
      simpa [path, hx] using (rep x hx).choose_spec
    constructor
    refine ⟨path, fun x hx => (spec x hx).2, fun x hx => hv _ (spec x hx).1,
      fun x hx y hy => hc _ (spec x hx).1 _ (spec y hy).1, ?_⟩
    have sub : trieEdges (A.image (fun x => letters (path x))) ⊆ trieEdges (F.image letters) := by
      intro z hz
      obtain ⟨hn, w, hw, hp⟩ := mem_trieEdges.mp hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
      exact mem_trieEdges.mpr ⟨hn, _, Finset.mem_image_of_mem _ (spec x hx).1, hp⟩
    exact (Finset.card_le_card sub).trans (by omega)

variable (D : Reader ι (α ⊕ μ) S) {A : Finset (List α)} {K : ℕ}
    (C : Dictionary (fun q a => D.step q (.inl a)) A K)

/-- Replace a block's content by the retained word of its path. -/
def rename (b : Block ι α μ) : Block ι α μ := { b with content := letters (C.path b.content) }

/-- Shortening block contents preserves linkedness of a block list. -/
theorem rename_linked {w : List (Block ι α μ)} {m : ι ⊕ μ}
    (h : Linked m w) : Linked m (w.map (C.rename D)) := by
  induction w generalizing m with
  | nil => trivial
  | cons b w ih => exact ⟨h.1, ih h.2⟩

omit [DecidableEq α] in
private theorem eval_content (q : S) {p : List (Chunk α)}
    (hv : Valid (fun s a => D.step s (.inl a)) q p) :
    runFrom D.step q ((letters p).map (Sum.inl : α → α ⊕ μ)) =
      runFrom D.step q ((original p).map Sum.inl) :=
  (List.foldl_map ..).trans ((eval_eq hv).symm.trans (List.foldl_map ..).symm)

/-- Reading a block whose content lies in `A` reaches the same state after renaming. -/
theorem step_rename (q : S) (b : Block ι α μ) (hb : b.content ∈ A) :
    Block.step D.step D.start q (C.rename D b) = Block.step D.step D.start q b := by
  unfold Block.step rename
  rw [eval_content D _ (C.valid _ hb _), C.original_eq _ hb]

private theorem closing_rename {l : Label ι (Block ι α μ) S}
    (hl : Supported {b | b.content ∈ A} l) :
    closing D (mapLabel (C.rename D) l) = closing D l := by
  rcases l with i | ⟨q, b⟩
  · rfl
  · exact congrArg (fun s => Sum.inr (s, Sum.inr b.close)) (C.step_rename D q b hl)

private theorem inside_lifts {l : Label ι (Block ι α μ) S}
    (hl : Supported {b | b.content ∈ A} l) {t : Label ι (α ⊕ μ) S} {y : List α} {m : μ}
    (ht : Inside D (mapLabel (C.rename D) l) t y m) :
    ∃ x ∈ A, ∃ r, r <:+ C.path x ∧ letters r = y ∧ Inside D l t (original r) m := by
  rcases l with i | ⟨q, b⟩
  · simp [mapLabel, Inside] at ht
  · obtain ⟨u, hu, rfl, rfl⟩ := ht
    obtain ⟨p, r, hpath, rfl, rfl⟩ := List.map_eq_append_iff.mp hu
    have horig := C.original_eq b.content hl
    rw [hpath, original_append] at horig
    refine ⟨b.content, hl, r, hpath ▸ List.suffix_append .., rfl, original p, horig.symm, rfl, ?_⟩
    have hv := C.valid _ hl (Reader.reached D.step D.start (frontLabel q b.front))
    rw [hpath, valid_append] at hv
    exact enter_letters_map D.step Sum.inl _ _ hv.1

private theorem aligned_lifts (i j : ι) {l l' : Label ι (Block ι α μ) S}
    (hl : Supported {b | b.content ∈ A} l) (hl' : Supported {b | b.content ∈ A} l')
    (h : Aligned D i j (mapLabel (C.rename D) l) (mapLabel (C.rename D) l')) :
    Aligned D i j l l' := by
  obtain ⟨s, t, y, m, hs, ht, hadm⟩ := h
  obtain ⟨x, hx, p, hp, he, hs⟩ := C.inside_lifts D hl hs
  obtain ⟨x', hx', r, hr, he', ht⟩ := C.inside_lifts D hl' ht
  obtain rfl := C.coherent x hx x' hx' p r hp hr (he.trans he'.symm)
  exact ⟨s, t, _, m, hs, ht, hadm⟩

/-- Renaming every block of a hole of the derived reader produces a hole, provided all block
contents belong to `A`. -/
theorem isHole_rename {W : ι → List (Block ι α μ)} (hw : ∀ i b, b ∈ W i → b.content ∈ A)
    (h : D.derived.IsHole W) :
    D.derived.IsHole (fun i => (W i).map (C.rename D)) := by
  apply isHole_map D.derived D.derived (C.rename D) {b | b.content ∈ A} ?_
    (fun q b hb => C.step_rename D q b hb) rfl ?_ (C.aligned_lifts D) ?_ hw h
  · intro b hb c hc he
    have hp := C.coherent _ hb _ hc _ _ (List.suffix_refl _) (List.suffix_refl _)
      (congrArg Block.content he)
    exact Block.ext (by simpa [rename] using congrArg Block.front he)
      (by rw [← C.original_eq _ hb, hp, C.original_eq _ hc])
      (by simpa [rename] using congrArg Block.close he)
  · intro i l hl ht
    dsimp [derived]
    rw [C.closing_rename D hl]
    exact ht
  · intro i j l t hl ht hadm
    rcases hadm with ha | ⟨s, ho, ha⟩
    · exact Or.inl (C.aligned_lifts D i j hl ht ha)
    · refine Or.inr ⟨s, ?_, ?_⟩
      · rcases ho with hs | ⟨y, m, hi⟩
        · exact Or.inl (hs.trans (C.closing_rename D hl))
        · obtain ⟨_, _, r, _, _, hi⟩ := C.inside_lifts D hl hi
          exact Or.inr ⟨original r, m, hi⟩
      · rwa [C.closing_rename D ht] at ha

end Dictionary
end DeciENSSE.Tuple.Holes.Trie
