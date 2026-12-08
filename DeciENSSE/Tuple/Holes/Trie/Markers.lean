import DeciENSSE.Tuple.Holes.Trie.Depth
import DeciENSSE.Tuple.Holes.Trie.Renaming

/-! # Parsing at final letters

At each level of the trie descent, the *markers* of a word tuple are the final letters of its
nonempty words (`markers`); there are at most `k` of them (`card_markers_le`). The bijection
`classify` partitions the alphabet into ordinary letters and markers, and the transition reader is
transported along it (`Reader.transport`, `Reader.transport_isHole`, `Reader.untransport_isHole`),
preserving depth (`depth_map`). After classification, every word is either empty or ends in a
marker, so it parses as the expansion of a block list linked from its coordinate start
(`exists_parse`, `exists_classified_parse`). Every single-marker word is a rest of the tuple
(`rest_classified_marker`), enabling parsing to reduce depth (`Block.depth_step`).

## Main declarations

- `markers`, `card_markers_le`, `classify`: final-letter markers and the resulting alphabet
  partition.
- `exists_parse`, `exists_classified_parse`: parsing words into linked lists of blocks.
- `rest_classified_marker`: every single-marker word is a rest.
- `Reader.transport`, `depth_map`: transporting transition readers and depth along a bijection.
-/

namespace DeciENSSE.Tuple.Holes.Trie

variable {ι α μ γ S : Type}

/-- Every word that is empty or ends in a marker is the expansion of a block list linked from
coordinate start `i`. -/
theorem exists_parse (i : ι) (w : List (α ⊕ μ))
    (hw : w = [] ∨ ∃ v m, w = v ++ [.inr m]) :
    ∃ B : List (Block ι α μ), Block.Linked (.inl i) B ∧ Block.expand B = w := by
  rcases hw with rfl | ⟨v, m, rfl⟩
  · exact ⟨[], trivial, rfl⟩
  suffices aux : ∀ (front : ι ⊕ μ) (acc : List α),
      ∃ B : List (Block ι α μ), Block.Linked front B ∧
        Block.expand B = acc.map Sum.inl ++ v ++ [.inr m] by
    simpa using aux (.inl i) []
  induction v with
  | nil => exact fun front acc => ⟨[⟨front, acc, m⟩], ⟨rfl, trivial⟩, by simp [Block.text]⟩
  | cons a v ih =>
    intro front acc
    cases a with
    | inl x =>
      obtain ⟨B, hB, he⟩ := ih front (acc ++ [x])
      exact ⟨B, hB, by simpa [List.append_assoc] using he⟩
    | inr b =>
      obtain ⟨B, hB, he⟩ := ih (.inr b) []
      exact ⟨⟨front, acc, b⟩ :: B, ⟨rfl, hB⟩, by simpa [Block.text, List.append_assoc] using he⟩

/-- The markers of a tuple: the final letters of its nonempty words. -/
def markers {k : ℕ} [DecidableEq α] (W : Fin k → List α) : Finset α :=
  Finset.univ.biUnion fun i => (W i).getLast?.toFinset

/-- A tuple of `k` words has at most `k` markers. -/
theorem card_markers_le {k : ℕ} [DecidableEq α] (W : Fin k → List α) :
    (markers W).card ≤ k := by
  calc
    _ ≤ ∑ i : Fin k, (W i).getLast?.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin k, 1 := Finset.sum_le_sum fun i _ => by cases (W i).getLast? <;> simp
    _ = _ := by simp

/-- The bijection partitioning the alphabet into ordinary letters (outside `M`) and markers
(in `M`). -/
def classify (M : Finset α) [DecidableEq α] : α ≃ {x // x ∉ M} ⊕ {x // x ∈ M} where
  toFun a := if h : a ∈ M then .inr ⟨a, h⟩ else .inl ⟨a, h⟩
  invFun := Sum.elim Subtype.val Subtype.val
  left_inv a := by by_cases h : a ∈ M <;> simp [h]
  right_inv := by rintro (x | x) <;> simp [x.property]

/-- After classification, every word of the tuple is the expansion of a block list linked from its
coordinate start. -/
theorem exists_classified_parse {k : ℕ} [DecidableEq α] (W : Fin k → List α) (i : Fin k) :
    ∃ B : List (Block (Fin k) {x // x ∉ markers W} {x // x ∈ markers W}),
      Block.Linked (.inl i) B ∧ Block.expand B = (W i).map (classify (markers W)) := by
  apply exists_parse
  rcases List.eq_nil_or_concat (W i) with h | ⟨v, m, h⟩
  · simp [h]
  · have hm : m ∈ markers W :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [h, List.concat_eq_append]⟩
    exact Or.inr ⟨v.map (classify (markers W)), ⟨m, hm⟩,
      by simp [h, List.concat_eq_append, classify, hm]⟩

/-- After classification, every single-marker word is a rest of the tuple. -/
theorem rest_classified_marker {k : ℕ} [DecidableEq α] (W : Fin k → List α)
    (m : {a // a ∈ markers W}) :
    Rest (fun i => (W i).map (classify (markers W))) [Sum.inr m] := by
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp m.property
  rcases List.eq_nil_or_concat (W i) with h | ⟨v, a, h⟩
  · simp [h] at hi
  · have he : a = m.val := by symm; simpa [h, List.concat_eq_append] using hi
    refine ⟨i, v.map (classify (markers W)), ?_⟩
    simp [h, List.concat_eq_append, classify, he, m.property]

namespace Reader

/-- The transition reader `D` with its alphabet transported along bijection `e`. -/
def transport (D : Reader ι α S) (e : α ≃ γ) : Reader ι γ S where
  step q a := D.step q (e.symm a)
  start := D.start
  accepts i l := D.accepts i (mapLabel e.symm l)
  admits i j l t := D.admits i j (mapLabel e.symm l) (mapLabel e.symm t)
  admitsFinal i j l t := D.admitsFinal i j (mapLabel e.symm l) (mapLabel e.symm t)

@[simp] private theorem mapLabel_inverse (e : α ≃ γ) (l : Label ι α S) :
    mapLabel e.symm (mapLabel e l) = l := by
  rcases l with i | ⟨s, a⟩ <;> simp [mapLabel]

/-- Transporting a hole of `D` along bijection `e` produces a hole of `D.transport e`. -/
theorem transport_isHole (D : Reader ι α S) (e : α ≃ γ) {W : ι → List α} (h : D.IsHole W) :
    (D.transport e).IsHole (fun i => (W i).map e) := by
  apply isHole_map D (D.transport e) e Set.univ e.injective.injOn ?_ rfl ?_ ?_ ?_ (by simp) h <;>
    simp [transport]

/-- Transporting a hole of `D.transport e` back along `e.symm` recovers a hole of `D`. -/
theorem untransport_isHole (D : Reader ι α S) (e : α ≃ γ) {W : ι → List γ}
    (h : (D.transport e).IsHole W) : D.IsHole (fun i => (W i).map e.symm) := by
  apply isHole_map (D.transport e) D e.symm Set.univ e.symm.injective.injOn
    (by simp [transport]) rfl ?_ ?_ ?_ (by simp) h <;> intros <;> assumption

end Reader

/-- Transporting letters along a bijection preserves bounded depth. -/
theorem depth_map (e : α ≃ γ) {W : ι → List α} {d : ℕ} (h : DepthLE W d) :
    DepthLE (fun i => (W i).map e) d := by
  suffices aux : ∀ {z n}, Chain (fun i => (W i).map e) z n → Chain W (z.map e.symm) n from
    fun _ _ c => h _ _ (aux c)
  have rest {x} (hr : Rest (fun i => (W i).map e) x) : Rest W (x.map e.symm) := by
    obtain ⟨i, hr⟩ := hr
    exact ⟨i, by simpa using hr.map e.symm⟩
  intro z n hc
  induction hc with
  | one hn hr => exact .one (by simpa using hn) (rest hr)
  | more hn hr hp hl _ ih =>
    exact .more (by simpa using hn) (rest hr) (hp.map _) (by simpa using hl) ih

end DeciENSSE.Tuple.Holes.Trie
