import DeciENSSE.Tuple.Holes.Trie.Parsing
import DeciENSSE.Tuple.Holes.StoppedDepth

/-! # Depth across levels of the marker hierarchy

A *rest* of a word tuple is a suffix of one of its words (`Rest`). A *chain* is a sequence of
nonempty rests in which each is a proper prefix of the next (`Chain`). A tuple has *depth* at most
`d` (`DepthLE`) when every chain has at most `d` rests. Bounding `Holes.restLengths` over all
coordinates by `d` implies `DepthLE W d` (`depthLE_of_restLengths`), because the rests of any chain
are prefixes of its longest rest with strictly increasing lengths.

Block parsing reduces depth by one (`Block.depth_step`), provided every single-marker word is a
rest of the expanded tuple (as holds when markers are the final letters of the words). Given a
chain of at least two rests of block lists, all rests in the chain begin with the same block whose
front marker `m` cannot be a coordinate start (since a rest starting at a coordinate start must be
an entire coordinate word). Prepending `m` to the expansion of each rest yields a chain in the
expanded tuple that can be strictly extended by `[m]`. At depth one, every parsed block list has
length at most one (`Block.length_le_one_of_depth_one`), terminating the trie descent.

## Main declarations

- `Rest`, `Chain`, `DepthLE`: rests, nested chains of rests, and bounded depth.
- `depthLE_of_restLengths`: bounding depth via `Holes.restLengths`.
- `Block.depth_step`, `Block.length_le_one_of_depth_one`: parsing lowers depth by one and stops at
  depth one.
-/

namespace DeciENSSE.Tuple.Holes.Trie

variable {ι α μ : Type}

/-- A rest of tuple `W`: a suffix of one of its coordinate words. -/
def Rest (W : ι → List α) (x : List α) : Prop := ∃ i, x <:+ W i

/-- `Chain W x n` holds when there is a chain of `n` nonempty rests of `W`, each a proper prefix of
the next, starting at `x`. -/
inductive Chain (W : ι → List α) : List α → ℕ → Prop
  | one {x} : x ≠ [] → Rest W x → Chain W x 1
  | more {x y n} : x ≠ [] → Rest W x → x <+: y → x.length < y.length →
      Chain W y n → Chain W x (n + 1)

/-- Tuple `W` has depth at most `d` when every chain of rests has length at most `d`. -/
def DepthLE (W : ι → List α) (d : ℕ) : Prop := ∀ x n, Chain W x n → n ≤ d

private theorem Chain.firstRest {W : ι → List α} {x n} (h : Chain W x n) : Rest W x := by
  cases h <;> assumption

/-- If every word has at most `d` nonempty prefixes occurring as rests of `W` (bounded via
`Holes.restLengths` across all coordinates), then `W` has depth at most `d`. -/
theorem depthLE_of_restLengths {k : ℕ} [DecidableEq α] {W : Fin k → List α} {d : ℕ}
    (hw : ∀ x, (Holes.restLengths W Finset.univ x).card ≤ d) : DepthLE W d := by
  suffices aux : ∀ x n, Chain W x n → ∃ z, x <+: z ∧
      n ≤ ((Holes.restLengths W Finset.univ z).filter (x.length ≤ ·)).card by
    intro x n h
    obtain ⟨z, _, hz⟩ := aux x n h
    exact hz.trans ((Finset.card_filter_le ..).trans (hw z))
  have member {x z} (hn : x ≠ []) (hr : Rest W x) (hp : x <+: z) :
      x.length ∈ Holes.restLengths W Finset.univ z := by
    obtain ⟨i, hi⟩ := hr
    simp only [Holes.restLengths, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hp.length_le, List.length_pos_iff.mpr hn, i, Finset.mem_univ _,
      (List.prefix_iff_eq_take.mp hp) ▸ hi⟩
  intro x n h
  induction h with
  | @one x hn hr =>
    exact ⟨x, List.prefix_refl _, Finset.card_pos.mpr ⟨x.length,
      Finset.mem_filter.mpr ⟨member hn hr (List.prefix_refl _), le_rfl⟩⟩⟩
  | @more x y n hn hr hxy hlt _ ih =>
    obtain ⟨z, hy, hcard⟩ := ih
    have hx := hxy.trans hy
    let P := Holes.restLengths W Finset.univ z
    let A := P.filter (y.length ≤ ·)
    have hnA : x.length ∉ A := fun h => (Nat.not_le_of_lt hlt) (Finset.mem_filter.mp h).2
    have sub : insert x.length A ⊆ P.filter (x.length ≤ ·) := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact Finset.mem_filter.mpr ⟨member hn hr hx, le_rfl⟩
      · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hp1, hlt.le.trans hp2⟩
    have hinc := Finset.card_le_card sub
    rw [Finset.card_insert_of_notMem hnA] at hinc
    exact ⟨z, hx, (Nat.succ_le_succ hcard).trans hinc⟩

namespace Block

private theorem start_suffix {i j : ι} {P R : List (Block ι α μ)} {b : Block ι α μ}
    (hc : Linked (.inl i) (P ++ b :: R)) (hf : b.front = .inl j) :
    i = j ∧ P = [] := by
  rcases List.eq_nil_or_concat P with rfl | ⟨Q, a, rfl⟩
  · exact ⟨Sum.inl.inj (hc.1.symm.trans hf), rfl⟩
  · simp only [List.concat_eq_append, List.append_assoc, List.singleton_append] at hc
    exact absurd ((linked_after hc).1.symm.trans hf) (by simp)

private theorem shifted_suffix {m : μ} {P R : List (Block ι α μ)} {b : Block ι α μ} {front : ι ⊕ μ}
    (hc : Linked front (P ++ b :: R)) (hf : b.front = .inr m) (hP : P ≠ []) :
    Sum.inr m :: expand (b :: R) <:+ expand (P ++ b :: R) := by
  obtain rfl | ⟨Q, c, rfl⟩ := List.eq_nil_or_concat P
  · contradiction
  simp only [List.concat_eq_append, List.append_assoc, List.singleton_append] at hc ⊢
  have he : c.close = m := Sum.inr.inj ((linked_after hc).1.symm.trans hf)
  exact ⟨expand Q ++ c.content.map Sum.inl, by simp [text, he, List.append_assoc]⟩

/-- Prepending the front marker `m` of the first block of a block-list rest to its expansion yields
a rest of the expanded tuple. -/
private theorem original_rest {B : ι → List (Block ι α μ)} (hc : ∀ i, Linked (.inl i) (B i))
    {b : Block ι α μ} {R : List (Block ι α μ)} (hr : Rest B (b :: R)) {m : μ}
    (hf : b.front = .inr m) :
    Rest (fun i => expand (B i)) (Sum.inr m :: expand (b :: R)) := by
  obtain ⟨i, P, he⟩ := hr
  have hi := hc i
  rw [← he] at hi
  refine ⟨i, ?_⟩
  dsimp only
  rw [← he]
  exact shifted_suffix hi hf fun hP => by subst hP; exact absurd (hi.1.symm.trans hf) (by simp)

private theorem expand_strict {A B : List (Block ι α μ)} (hp : A <+: B)
    (hl : A.length < B.length) : (expand A).length < (expand B).length := by
  obtain ⟨v, rfl⟩ := hp
  cases v with
  | nil => simp at hl
  | cons b v => simp [text]

private theorem lift_chain {B : ι → List (Block ι α μ)} (hc : ∀ i, Linked (.inl i) (B i))
    {w : List (Block ι α μ)} {n : ℕ} (h : Chain B w n) {m : μ}
    (front : ∃ b r, w = b :: r ∧ b.front = .inr m) :
    Chain (fun i => expand (B i)) (Sum.inr m :: expand w) n := by
  induction h with
  | one _ hr =>
    obtain ⟨b, r, rfl, hb⟩ := front
    exact .one (by simp) (original_rest hc hr hb)
  | @more x y n _ hr hp hl _ ih =>
    obtain ⟨b, r, rfl, hb⟩ := front
    obtain ⟨v, rfl⟩ := hp
    exact .more (y := Sum.inr m :: expand ((b :: r) ++ v)) (by simp) (original_rest hc hr hb)
      ⟨expand v, by simp⟩
      (Nat.succ_lt_succ (expand_strict (List.prefix_append ..) hl))
      (ih ⟨b, r ++ v, rfl, hb⟩)

/-- Parsing lowers depth: if every block list is linked from its coordinate start, every marker
alone is a rest of the expanded tuple, and the expanded tuple has depth at most `d + 1`, then the
block-list tuple has depth at most `max 1 d`. -/
theorem depth_step {B : ι → List (Block ι α μ)} (hc : ∀ i, Linked (.inl i) (B i))
    (mark : ∀ m : μ, Rest (fun i => expand (B i)) [Sum.inr m]) {d : ℕ}
    (hD : DepthLE (fun i => expand (B i)) (d + 1)) : DepthLE B (max 1 d) := by
  intro w n chain
  cases chain with
  | one => omega
  | @more x y n hn hr hp hl hs =>
    obtain ⟨i, P, hP⟩ := hr
    cases w with
    | nil => contradiction
    | cons b r =>
      cases hf : b.front with
      | inl j =>
        obtain ⟨v, rfl⟩ := hp
        obtain ⟨i', Q, hQ⟩ := hs.firstRest
        have hi := hc i
        have hj := hc i'
        rw [← hP] at hi
        rw [← hQ] at hj
        obtain ⟨rfl, rfl⟩ := start_suffix hi hf
        obtain ⟨rfl, rfl⟩ := start_suffix hj hf
        simp_all
      | inr m =>
        have lifted := lift_chain hc (Chain.more hn ⟨i, P, hP⟩ hp hl hs) ⟨b, r, rfl, hf⟩
        have orig := hD _ _ (Chain.more (by simp) (mark m)
          (List.prefix_append [Sum.inr m] (expand (b :: r)))
          (by simp [text]) lifted)
        omega

/-- If every block list is linked from its coordinate start, every marker alone is a rest of the
expanded tuple, and the expanded tuple has depth at most one, then every block list has length at
most one. -/
theorem length_le_one_of_depth_one {B : ι → List (Block ι α μ)} (hc : ∀ i, Linked (.inl i) (B i))
    (mark : ∀ m : μ, Rest (fun i => expand (B i)) [Sum.inr m])
    (hD : DepthLE (fun i => expand (B i)) 1) (i : ι) : (B i).length ≤ 1 := by
  cases he : B i with
  | nil => simp
  | cons b w =>
    cases w with
    | nil => simp
    | cons c r =>
      have hi := hc i
      rw [he] at hi
      have orig := original_rest hc ⟨i, [b], he.symm⟩ hi.2.1
      have := hD _ _ (Chain.more (by simp) (mark b.close)
        (List.prefix_append [Sum.inr b.close] (expand (c :: r)))
        (by simp [text]) (Chain.one (by simp) orig))
      omega

end Block
end DeciENSSE.Tuple.Holes.Trie
