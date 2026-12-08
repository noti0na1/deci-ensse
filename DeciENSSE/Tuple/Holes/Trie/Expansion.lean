import DeciENSSE.Tuple.Holes.Trie.Parsing
import DeciENSSE.Tuple.Holes.Trie.Reader

/-! # Cuts of an expansion

This module relates the visits of a linked list of blocks to the visits of its expansion for a
transition reader `D` over ordinary letters and markers. Every cut of the expansion with a nonempty
rest lies inside some block: it follows a prefix of that block's content, and its rest consists of
the remaining content, the closing marker, and the expansion of the subsequent blocks
(`Block.proper_cut_iff`).

Reading a list of blocks with `Block.step` from the coordinate start, the entering label after a
block is the pair `(p, b)` of the state `p` before `b` and the block `b` itself. From this label,
`Block.Inside` characterizes the labels of `D` at cuts inside `b` together with their remaining
content and closing marker, and `Block.closing` gives the label of `D` immediately after `b`'s
closing marker. The endpoint label of an expansion is the closing label of the endpoint of its
block list (`Block.last_expand`). Every visit of an expansion is owned by a visit of its block list
(`Block.exists_owner`, `Block.visit_owned`).

## Main declarations

- `Block.position`, `Block.Inside`, `Block.closing`, `Block.Owns`: labels of `D` at cuts inside and
  after a block.
- `Block.last_expand`: the endpoint label of an expansion is the closing label of the block list.
- `Block.proper_cut_iff`: visits of an expansion with a nonempty rest correspond to cuts inside
  visited blocks.
- `Block.exists_owner`, `Block.visit_owned`: correspondence between visits of an expansion and
  visits of its block list.
-/

namespace DeciENSSE.Tuple.Holes.Trie.Block

variable {ι α μ S : Type} (D : Reader ι (α ⊕ μ) S)

/-- The label of the cut immediately before a block's content, after its front marker: the
coordinate start for a first block, and otherwise the transition reading the front marker from
state `q`. -/
def frontLabel (q : S) : ι ⊕ μ → Label ι (α ⊕ μ) S :=
  Sum.elim Sum.inl (fun m => .inr (q, .inr m))

/-- The label of the cut after prefix `x` of the content of block `b`, read from state `q` before
`b`. -/
def position (q : S) (b : Block ι α μ) (x : List α) : Label ι (α ⊕ μ) S :=
  let l := frontLabel q b.front
  enter D.step (Reader.reached D.step D.start l) l (x.map .inl)

private theorem reached_front (q : S) (m : ι ⊕ μ) :
    Reader.reached D.step D.start (frontLabel q m) =
      m.elim D.start (fun a => D.step q (.inr a)) := by
  cases m <;> rfl

/-- The closing label of a block-level label: for `(q, b)`, the transition reading `b.close` after
the content of `b`; coordinate starts are preserved. -/
def closing : Label ι (Block ι α μ) S → Label ι (α ⊕ μ) S
  | .inl i => .inl i
  | .inr (q, b) => .inr (step D.step D.start q b, .inr b.close)

private theorem closing_eq_frontLabel {i : ι} {P R : List (Block ι α μ)} {b : Block ι α μ}
    (hc : Linked (.inl i) (P ++ b :: R)) :
    closing D (enter (step D.step D.start) (D.start i) (.inl i) P) =
      frontLabel (runFrom (step D.step D.start) (D.start i) P) b.front := by
  rcases List.eq_nil_or_concat P with rfl | ⟨Q, a, rfl⟩
  · rw [hc.1]; rfl
  · simp only [List.concat_eq_append, List.append_assoc, List.singleton_append] at hc ⊢
    have hfront : b.front = .inr a.close := (linked_after hc).1
    simp [hfront, enter_append, runFrom_snoc, closing, frontLabel]

/-- The endpoint label of an expanded linked list of blocks is the closing label of the endpoint of
the block list. -/
theorem last_expand (i : ι) (B : List (Block ι α μ)) (hc : Linked (.inl i) B) :
    D.last i (expand B) = closing D (enter (step D.step D.start) (D.start i) (.inl i) B) := by
  induction B using List.reverseRecOn with
  | nil => rfl
  | append_singleton P b ih =>
    simp only [expand_append, expand_cons, expand_nil, List.append_nil, text,
      ← List.append_assoc, Reader.last, enter_append, enter_cons, enter_nil, closing]
    congr 1; congr 1
    rw [runFrom_append, ← Reader.reached_last, ih (linked_take hc), closing_eq_frontLabel D hc,
      reached_front]
    rfl

private theorem last_expand_append_content {i : ι} {P R : List (Block ι α μ)} {b : Block ι α μ}
    (hc : Linked (.inl i) (P ++ b :: R)) (x : List α) :
    D.last i (expand P ++ x.map Sum.inl) =
      position D (runFrom (step D.step D.start) (D.start i) P) b x := by
  have hlast : enter D.step (D.start i) (.inl i) (expand P) =
      frontLabel (runFrom (step D.step D.start) (D.start i) P) b.front :=
    (last_expand D i P (linked_take hc)).trans (closing_eq_frontLabel D hc)
  rw [Reader.last, enter_append, ← Reader.reached_last, Reader.last, hlast]
  rfl

private theorem split_expand {B : List (Block ι α μ)} {u r : List (α ⊕ μ)}
    (he : expand B = u ++ r) (hr : r ≠ []) :
    ∃ P b R x y, B = P ++ b :: R ∧ b.content = x ++ y ∧
      u = expand P ++ x.map Sum.inl ∧
      r = y.map Sum.inl ++ Sum.inr b.close :: expand R := by
  induction B generalizing u with
  | nil => simp_all
  | cons b B ih =>
    simp only [expand_cons, text, List.append_assoc, List.singleton_append] at he
    rcases List.append_eq_append_iff.mp he with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
    · cases c with
      | nil =>
        exact ⟨[], b, B, b.content, [], rfl, by simp, by simpa using h1, by simpa using h2.symm⟩
      | cons a c =>
        obtain ⟨rfl, htail⟩ := List.cons.inj h2
        obtain ⟨P, b', R, x, y, rfl, hxy, rfl, hr'⟩ := ih htail
        exact ⟨b :: P, b', R, x, y, rfl, hxy, by simp [text, h1, List.append_assoc], hr'⟩
    · obtain ⟨x, y, hxy, rfl, rfl⟩ := List.map_eq_append_iff.mp h1
      exact ⟨[], b, B, x, y, rfl, hxy, by simp, h2⟩

/-- Cuts inside the block of a block-level label: `t` is the label of `D` after a prefix of the
block's content, `y` is the remaining content, and `m` is the closing marker. Coordinate starts
have no interior cuts. -/
def Inside : Label ι (Block ι α μ) S → Label ι (α ⊕ μ) S → List α → μ → Prop
  | .inl _, _, _, _ => False
  | .inr (p, b), t, y, m => ∃ x, b.content = x ++ y ∧ m = b.close ∧ t = position D p b x

/-- Visits of an expanded linked block list with a nonempty rest are exactly the interior cuts of
visits of the block list. -/
theorem proper_cut_iff (i : ι) (B : List (Block ι α μ)) (hc : Linked (.inl i) B)
    {t : Label ι (α ⊕ μ) S} {r : List (α ⊕ μ)} (hr : r ≠ []) :
    D.visits i (expand B) t r ↔ ∃ l R y m,
      Visit (step D.step D.start) (D.start i) (.inl i) B l R ∧ Inside D l t y m ∧
        r = y.map Sum.inl ++ Sum.inr m :: expand R := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨P, b, R, x, y, rfl, hxy, rfl, rfl⟩ := split_expand hu hr
    refine ⟨.inr (runFrom (step D.step D.start) (D.start i) P, b), R, y, b.close,
      ⟨P ++ [b], by simp [List.append_assoc], by simp [enter_append]⟩,
      ⟨x, hxy, rfl, last_expand_append_content D hc x⟩, rfl⟩
  · rintro ⟨l, R, y, m, ⟨Q, hQ, rfl⟩, hi, rfl⟩
    rcases List.eq_nil_or_concat Q with rfl | ⟨P, b, rfl⟩
    · simp [Inside] at hi
    · simp only [List.concat_eq_append, List.append_assoc, List.singleton_append, enter_append,
        enter_cons, enter_nil] at hQ hi
      obtain ⟨x, hxy, rfl, rfl⟩ := hi
      subst hQ
      refine ⟨expand P ++ x.map Sum.inl, ?_, (last_expand_append_content D hc x).symm⟩
      simp [text, hxy, List.append_assoc]

/-- The closing label of a visit of a linked block list is a visit of its expansion. -/
theorem visit_closing (i : ι) {B : List (Block ι α μ)} (hc : Linked (.inl i) B)
    {l : Label ι (Block ι α μ) S} {R : List (Block ι α μ)}
    (hv : Visit (step D.step D.start) (D.start i) (.inl i) B l R) :
    D.visits i (expand B) (closing D l) (expand R) := by
  obtain ⟨P, rfl, rfl⟩ := hv
  exact ⟨expand P, expand_append P R, (last_expand D i P (linked_take hc)).symm⟩

/-- For any interior cut of a visited block in a linked list, the subsequent blocks are linked from
that block's closing marker. -/
theorem linked_at_inside (i : ι) {B : List (Block ι α μ)} (hc : Linked (.inl i) B)
    {l : Label ι (Block ι α μ) S} {R : List (Block ι α μ)}
    (hv : Visit (step D.step D.start) (D.start i) (.inl i) B l R)
    {t : Label ι (α ⊕ μ) S} {y : List α} {m : μ} (hi : Inside D l t y m) :
    Linked (.inr m) R := by
  obtain ⟨Q, rfl, rfl⟩ := hv
  rcases List.eq_nil_or_concat Q with rfl | ⟨P, b, rfl⟩
  · simp [Inside] at hi
  · simp only [List.concat_eq_append, List.append_assoc, List.singleton_append, enter_append,
      enter_cons, enter_nil] at hc hi
    obtain ⟨_, _, rfl, _⟩ := hi
    exact linked_after hc

/-- The labels of `D` owned by a block-level label `l`: its closing label and the labels of cuts
inside its block. -/
def Owns (l : Label ι (Block ι α μ) S) (t : Label ι (α ⊕ μ) S) : Prop :=
  t = closing D l ∨ ∃ y m, Inside D l t y m

/-- Every label of `D` owned by a visit of a linked block list is visited in its expansion. -/
theorem visit_owned (i : ι) {B : List (Block ι α μ)} (hc : Linked (.inl i) B)
    {l : Label ι (Block ι α μ) S} {R : List (Block ι α μ)}
    (hv : Visit (step D.step D.start) (D.start i) (.inl i) B l R)
    {t : Label ι (α ⊕ μ) S} (ht : Owns D l t) :
    ∃ r, D.visits i (expand B) t r := by
  rcases ht with rfl | ⟨y, m, hi⟩
  · exact ⟨_, visit_closing D i hc hv⟩
  · exact ⟨_, (proper_cut_iff D i B hc (by simp)).mpr ⟨l, R, y, m, hv, hi, rfl⟩⟩

/-- Every visit of an expanded linked block list is owned by some visit of the block list. -/
theorem exists_owner (i : ι) {B : List (Block ι α μ)} (hc : Linked (.inl i) B)
    {t : Label ι (α ⊕ μ) S} {r : List (α ⊕ μ)} (ht : D.visits i (expand B) t r) :
    ∃ l R, Visit (step D.step D.start) (D.start i) (.inl i) B l R ∧ Owns D l t := by
  by_cases hr : r = []
  · subst hr
    have he : t = D.last i (expand B) := visit_nil_iff.mp ht
    rw [last_expand D i B hc] at he
    exact ⟨_, [], visit_at_end .., Or.inl he⟩
  · obtain ⟨l, R, y, m, hv, hi, _⟩ := (proper_cut_iff D i B hc hr).mp ht
    exact ⟨l, R, hv, Or.inr ⟨y, m, hi⟩⟩

end DeciENSSE.Tuple.Holes.Trie.Block
