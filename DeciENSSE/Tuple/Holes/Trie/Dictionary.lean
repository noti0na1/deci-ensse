import DeciENSSE.Tuple.Holes.Trie.Paths

/-! # Shortening a dictionary on a shared reverse trie

A *dictionary* is a finite set of words. Its *reverse trie* is the trie of the reversed words: its
vertices are the suffixes of the dictionary words, and each edge is identified by the nonempty
suffix at its lower endpoint (`trieEdges`). Compressing each word independently
(`Path.exists_compression`) could erase different gaps from identical suffixes of different words.
`Path.exists_dictionary` instead compresses all words of a nonempty dictionary `B` jointly on a
shared reverse trie, producing a finite set of loop-elision paths valid from every state whose
retained words have at most `2 * |B| * K - K` reverse-trie edges and satisfy *coherence*
(`Path.Coherent`): any two path suffixes with the same retained word are equal, gaps included.
Coherence ensures that suffix equalities among shortened words lift to suffix equalities among
original words.

The proof proceeds by structural induction on the reverse trie (`suffix_induction`). Stripping the
longest common suffix `s` of a multi-word dictionary partitions the stripped prefixes into two
nonempty subdictionaries whose words have distinct `getLast?` values (a *fork*). We compress each
subdictionary recursively and compress `s` once; each leaf and each fork contributes at most `K`
edges, yielding the `2 * |B| * K - K` bound.

## Main declarations

- `trieEdges`: the edges of the reverse trie of a dictionary.
- `Path.Coherent`: retained suffixes uniquely determine their path suffixes (including gaps).
- `Path.exists_dictionary`: coherent valid paths for a dictionary with a bounded reverse trie.
-/

namespace DeciENSSE.Tuple.Holes.Trie

open scoped List

variable {α S : Type}

/-- The edges of the reverse trie of dictionary `B`, each identified by the nonempty suffix at its
lower endpoint. -/
def trieEdges [DecidableEq α] (B : Finset (List α)) : Finset (List α) :=
  B.biUnion fun w => w.tails.toFinset.erase []

/-- A word lies in `trieEdges B` if and only if it is a nonempty suffix of some word in `B`. -/
theorem mem_trieEdges [DecidableEq α] {B : Finset (List α)} {s : List α} :
    s ∈ trieEdges B ↔ s ≠ [] ∧ ∃ w ∈ B, s <:+ w := by
  simp only [trieEdges, Finset.mem_biUnion, Finset.mem_erase, List.mem_toFinset, List.mem_tails]
  exact ⟨fun ⟨w, hw, hn, hs⟩ => ⟨hn, w, hw, hs⟩, fun ⟨hn, w, hw, hs⟩ => ⟨w, hw, hn, hs⟩⟩

private theorem suffix_split {p x z : List α} (h : p <:+ x ++ z) :
    p <:+ z ∨ ∃ a, a ≠ [] ∧ a <:+ x ∧ p = a ++ z := by
  by_cases hl : p.length ≤ z.length
  · exact Or.inl (List.suffix_of_suffix_length_le h (List.suffix_append x z) hl)
  · obtain ⟨a, ha⟩ := List.suffix_of_suffix_length_le (List.suffix_append x z) h (by omega)
    subst ha
    exact Or.inr ⟨a, by rintro rfl; simp at hl, List.suffix_append_self_iff.mp h, rfl⟩

private theorem card_trieEdges_singleton [DecidableEq α] (z : List α) :
    (z.tails.toFinset.erase []).card ≤ z.length := by
  have hn : [] ∈ z.tails.toFinset := by simp [List.mem_tails]
  have hb := z.tails.toFinset_card_le
  rw [List.length_tails] at hb
  rw [Finset.card_erase_of_mem hn]
  omega

private theorem card_edges_append [DecidableEq α] (B : Finset (List α)) (z : List α) :
    (trieEdges (B.image (· ++ z))).card ≤ (trieEdges B).card + z.length := by
  let E := z.tails.toFinset.erase []
  have hsub : trieEdges (B.image (· ++ z)) ⊆ (trieEdges B).image (· ++ z) ∪ E := by
    intro p hp
    obtain ⟨hn, w, hw, hs⟩ := mem_trieEdges.mp hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
    rcases suffix_split hs with short | ⟨a, ha, inside, rfl⟩
    · exact Finset.mem_union_right _ (by simpa [E, List.mem_tails] using And.intro hn short)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨a, mem_trieEdges.mpr ⟨ha, x, hx, inside⟩, rfl⟩)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le
      (card_trieEdges_singleton z)))

/-- Induction along the reverse trie: a property holds for all nonempty dictionaries if it holds
for singletons and is preserved at forks, where two nonempty dictionaries whose words have distinct
`getLast?` values are extended by a common suffix `s`. -/
private theorem suffix_induction [DecidableEq α] (P : Finset (List α) → Prop)
    (single : ∀ x, P {x})
    (fork : ∀ A B : Finset (List α), ∀ s : List α, A.Nonempty → B.Nonempty →
      (∀ x ∈ A, ∀ y ∈ B, x.getLast? ≠ y.getLast?) →
        P A → P B → P ((A ∪ B).image (· ++ s)))
    (F : Finset (List α)) (hne : F.Nonempty) : P F := by
  classical
  obtain ⟨x, hx⟩ := hne
  by_cases heq : F = {x}
  · exact heq ▸ single x
  let suffixes := x.tails.toFinset.filter fun s => ∀ y ∈ F, s <:+ y
  have hnil : [] ∈ suffixes := by simp [suffixes, List.mem_tails]
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image suffixes List.length ⟨_, hnil⟩
  have hcommon := (Finset.mem_filter.mp hs).2
  let strip (y : List α) := y.take (y.length - s.length)
  have restore (y) (hy : y ∈ F) : strip y ++ s = y := by
    obtain ⟨a, rfl⟩ := hcommon y hy
    simp [strip]
  let G := F.image strip
  have hF : G.image (· ++ s) = F := by
    ext y
    simp only [G, Finset.mem_image]
    exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ => hy ▸ (restore z hz).symm ▸ hz,
      fun hy => ⟨strip y, ⟨y, hy, rfl⟩, restore y hy⟩⟩
  have diff : ∃ a ∈ G, ∃ b ∈ G, a.getLast? ≠ b.getLast? := by
    by_contra! same
    have hxg : strip x ∈ G := Finset.mem_image_of_mem _ hx
    cases hlast : (strip x).getLast? with
    | none =>
      have hx0 : strip x = [] := List.getLast?_eq_none_iff.mp hlast
      apply heq
      ext y
      simp only [Finset.mem_singleton]
      refine ⟨fun hy => ?_, fun h => h ▸ hx⟩
      have hz := same (strip y) (Finset.mem_image_of_mem _ hy) _ hxg
      rw [hlast, List.getLast?_eq_none_iff] at hz
      rw [← restore y hy, ← restore x hx, hx0, hz]
    | some c =>
      have hall (y) (hy : y ∈ F) : c :: s <:+ y := by
        have hz := (same (strip y) (Finset.mem_image_of_mem _ hy) _ hxg).trans hlast
        obtain ⟨a, ha⟩ := List.getLast?_eq_some_iff.mp hz
        exact ⟨a, by conv_rhs => rw [← restore y hy, ha]; simp [List.append_assoc]⟩
      have hm : c :: s ∈ suffixes := by
        simpa [suffixes, List.mem_tails] using And.intro (hall x hx) hall
      have := hmax _ hm
      simp at this
  obtain ⟨a, ha, b, hb, hab⟩ := diff
  let A := G.filter fun y => y.getLast? = a.getLast?
  let B := G.filter fun y => ¬ y.getLast? = a.getLast?
  have hA : A.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  have hB : B.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hb, Ne.symm hab⟩⟩
  have hun : A ∪ B = G := Finset.filter_union_filter_not_eq ..
  have hc : A.card + B.card = G.card := Finset.card_filter_add_card_filter_not ..
  have hl : G.card ≤ F.card := Finset.card_image_le
  have hsep : ∀ u ∈ A, ∀ v ∈ B, u.getLast? ≠ v.getLast? :=
    fun _ hu _ hv h => (Finset.mem_filter.mp hv).2 (h.symm.trans (Finset.mem_filter.mp hu).2)
  have ltA : A.card < F.card := by have := hB.card_pos; omega
  have ltB : B.card < F.card := by have := hA.card_pos; omega
  rw [← hF, ← hun]
  exact fork A B s hA hB hsep (suffix_induction P single fork A hA)
    (suffix_induction P single fork B hB)
termination_by F.card
decreasing_by all_goals first | exact ltA | exact ltB

namespace Path

/-- A finite set of paths is coherent when any two path suffixes with the same retained word are
equal, gaps included. -/
def Coherent (F : Finset (List (Chunk α))) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, ∀ p q, p <:+ x → q <:+ y → letters p = letters q → p = q

private theorem suffix_unique {β : Type} {p q z : List β}
    (hp : p <:+ z) (hq : q <:+ z) (hl : p.length = q.length) : p = q :=
  (List.suffix_of_suffix_length_le hp hq hl.le).eq_of_length hl

private theorem coherent_append [DecidableEq α] {F : Finset (List (Chunk α))} (hc : Coherent F)
    (z : List (Chunk α)) : Coherent (F.image (· ++ z)) := by
  intro x hx y hy p q hp hq he
  obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y, hyF, rfl⟩ := Finset.mem_image.mp hy
  have hl : p.length = q.length := by simpa using congrArg List.length he
  by_cases hle : p.length ≤ z.length
  · exact suffix_unique (List.suffix_of_suffix_length_le hp (List.suffix_append x z) hle)
      (List.suffix_of_suffix_length_le hq (List.suffix_append y z) (by omega)) hl
  · obtain ⟨a, rfl⟩ := List.suffix_of_suffix_length_le (List.suffix_append x z) hp (by omega)
    obtain ⟨b, rfl⟩ := List.suffix_of_suffix_length_le (List.suffix_append y z) hq (by omega)
    simp only [letters_append, List.append_cancel_right_eq] at he
    rw [hc _ hxF _ hyF _ _ (List.suffix_append_self_iff.mp hp)
      (List.suffix_append_self_iff.mp hq) he]

private theorem coherent_union [DecidableEq α] {F G : Finset (List (Chunk α))}
    (hf : Coherent F) (hg : Coherent G)
    (sep : ∀ x ∈ F, ∀ y ∈ G, (letters x).getLast? ≠ (letters y).getLast?) :
    Coherent (F ∪ G) := by
  have cross {x y p q : List (Chunk α)} (hx : x ∈ F) (hy : y ∈ G)
      (hp : p <:+ x) (hq : q <:+ y) (he : letters p = letters q) : p = q := by
    by_cases hn : letters p = []
    · rw [(letters_nil_iff _).mp hn, (letters_nil_iff _).mp (he.symm.trans hn)]
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact False.elim (sep _ hx _ hy (by
      rw [letters_append, letters_append, List.getLast?_append_of_ne_nil _ hn,
        List.getLast?_append_of_ne_nil _ (he ▸ hn), he]))
  intro x hx y hy p q hp hq he
  rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
  · exact hf _ hx _ hy _ _ hp hq he
  · exact cross hx hy hp hq he
  · exact (cross hy hx hq hp he.symm).symm
  · exact hg _ hx _ hy _ _ hp hq he

/-- Every nonempty dictionary `B` is the set of original words of a coherent set of loop-elision
paths that are valid from every state and whose retained words have a reverse trie with at most
`2 * |B| * K - K` edges. -/
theorem exists_dictionary [DecidableEq α] (δ : S → α → S) {K : ℕ} (hK : ActionBound δ K)
    (B : Finset (List α)) (hne : B.Nonempty) :
    ∃ F : Finset (List (Chunk α)), F.image original = B ∧ Coherent F ∧
      (∀ p ∈ F, ∀ q, Valid δ q p) ∧
      (trieEdges (F.image letters)).card + K ≤ 2 * B.card * K := by
  classical
  refine suffix_induction (fun B =>
    ∃ F : Finset (List (Chunk α)), F.image original = B ∧ Coherent F ∧
      (∀ p ∈ F, ∀ q, Valid δ q p) ∧
        (trieEdges (F.image letters)).card + K ≤ 2 * B.card * K) ?_ ?_ B hne
  · intro x
    obtain ⟨p, hp, hl, hv⟩ := exists_compression δ hK x
    refine ⟨{p}, by simp [hp], ?_, by simpa using hv, ?_⟩
    · intro u hu v hv a b ha hb he
      simp only [Finset.mem_singleton] at hu hv
      subst hu; subst hv
      exact suffix_unique ha hb (by simpa using congrArg List.length he)
    · have bound := card_trieEdges_singleton (letters p)
      simp only [Finset.image_singleton, trieEdges, Finset.singleton_biUnion, Finset.card_singleton,
        length_letters] at bound ⊢
      omega
  · intro A B s hA hB sep ihA ihB
    obtain ⟨F, hF, hf, vf, bf⟩ := ihA
    obtain ⟨G, hG, hg, vg, bg⟩ := ihB
    obtain ⟨z, hz, hl, vz⟩ := exists_compression δ hK s
    refine ⟨(F ∪ G).image (· ++ z), ?_, coherent_append (coherent_union hf hg ?_) z, ?_, ?_⟩
    · simp only [Finset.image_image, Function.comp_def, original_append, hz, ← hF, ← hG,
        ← Finset.image_union]
    · intro x hx y hy
      rw [last_eq, last_eq]
      exact sep _ (hF ▸ Finset.mem_image_of_mem _ hx) _ (hG ▸ Finset.mem_image_of_mem _ hy)
    · intro p hp q
      obtain ⟨p, hpF, rfl⟩ := Finset.mem_image.mp hp
      exact valid_append.mpr ⟨(Finset.mem_union.mp hpF).elim
        (fun h => vf _ h _) (fun h => vg _ h _), vz _⟩
    · have hd : Disjoint A B := Finset.disjoint_left.mpr (fun _ h₁ h₂ => sep _ h₁ _ h₂ rfl)
      have hadd : ((A ∪ B).image (· ++ s)).card = A.card + B.card := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => List.append_cancel_right h),
          Finset.card_union_of_disjoint hd]
      have hmap : ((F ∪ G).image (· ++ z)).image letters =
          (F.image letters ∪ G.image letters).image (· ++ letters z) := by
        simp only [← Finset.image_union, Finset.image_image, Function.comp_def, letters_append]
      have hu : trieEdges (F.image letters ∪ G.image letters) =
          trieEdges (F.image letters) ∪ trieEdges (G.image letters) := Finset.union_biUnion ..
      rw [hadd, hmap, Nat.mul_add, Nat.add_mul]
      have h := card_edges_append (F.image letters ∪ G.image letters) (letters z)
      rw [hu, length_letters] at h
      have hu' := Finset.card_union_le (s := trieEdges (F.image letters))
        (t := trieEdges (G.image letters))
      omega

end Path
end DeciENSSE.Tuple.Holes.Trie
