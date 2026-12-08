import DeciENSSE.Tuple.Automata.Basic

/-! # Block parsing along markers

The modules under `Holes.Trie` shorten all words of a tuple simultaneously while preserving the
states at all cuts and all comparisons between cuts (`Trie.exists_refines`). They parse the words
into blocks, and the blocks of one level become the letters of the next; these levels form the
*marker hierarchy*. At a cut of a word, the *rest* is the remaining suffix after that cut.

The alphabet is a sum `α ⊕ μ` of *ordinary letters* `α` and *markers* `μ`; at each level the
markers are the last letters of the words (`Trie.markers`). A *block* (`Block`) consists of a
*front marker*, its *content* (a word of ordinary letters), and a *closing marker*. The front
marker of the first block of a word is its coordinate start (`Sum.inl i`), and the front marker
of every subsequent block is the closing marker of the preceding block; a list of blocks with
this property is *linked* (`Block.Linked`). The *expansion* of a list of blocks (`Block.expand`)
concatenates the content and closing marker of each block, so each marker occurrence is emitted
once rather than duplicated between adjacent blocks.

Parsing preserves prefix comparisons. For two lists `A` and `B` linked from the same front
marker, the expansion of `A` is a prefix of the expansion of `B` if and only if `A` is a prefix
of `B` (`Block.blocks_prefix_iff`). The rest after a cut inside a block consists of the remaining
content, its closing marker, and the expansion of the following blocks. One such rest is a prefix
of another if and only if their remaining contents and closing markers agree and the blocks
following the first form a prefix of the blocks following the second (`Block.rest_prefix_iff`).

Finally, `Block.step` reads an entire block from a state and provides the transition function of
the derived reader (`Reader.derived`). Its word actions (the state transformations induced by
lists of blocks, see `ActionBound`) are either word actions of the underlying automaton or
constant maps (`Block.actions_closed`).

## Main declarations

- `Block`, `Block.Linked`, `Block.expand`: blocks, linked lists of blocks, and their expansions.
- `Block.blocks_prefix_iff`, `Block.rest_prefix_iff`: prefix comparisons on expansions.
- `Block.step`, `Block.actions_closed`: block transitions and closure of their state
  transformations.
-/

namespace DeciENSSE.Tuple.Holes.Trie

variable {ι α μ : Type}

/-- A block consisting of a front marker, its content of ordinary letters, and a closing marker. -/
@[ext] structure Block (ι α μ : Type) where
  /-- The front marker: the closing marker of the preceding block, or the coordinate start for
  the first block of a word. -/
  front : ι ⊕ μ
  /-- The ordinary letters between the front marker and the closing marker. -/
  content : List α
  /-- The closing marker. -/
  close : μ
  deriving DecidableEq

namespace Block

/-- The letters contributed by a block to an expansion: its content followed by its closing
marker. -/
def text (b : Block ι α μ) : List (α ⊕ μ) :=
  b.content.map Sum.inl ++ [.inr b.close]

/-- A list of blocks is linked from `m` when the front marker of its first block is `m` and the
front marker of each subsequent block equals the closing marker of the preceding block. -/
def Linked : ι ⊕ μ → List (Block ι α μ) → Prop
  | _, [] => True
  | m, b :: B => b.front = m ∧ Linked (.inr b.close) B

/-- Every prefix of a linked list of blocks is linked. -/
theorem linked_take {m : ι ⊕ μ} {P R : List (Block ι α μ)} (hc : Linked m (P ++ R)) :
    Linked m P := by
  induction P generalizing m with
  | nil => trivial
  | cons b P ih => exact ⟨hc.1, ih hc.2⟩

/-- The blocks following `b` in a linked list are linked from the closing marker of `b`. -/
theorem linked_after {m : ι ⊕ μ} {P R : List (Block ι α μ)} {b : Block ι α μ}
    (hc : Linked m (P ++ b :: R)) : Linked (.inr b.close) R := by
  induction P generalizing m with
  | nil => exact hc.2
  | cons c P ih => exact ih hc.2

/-- The expansion of a list of blocks: the concatenation of their texts. -/
def expand (B : List (Block ι α μ)) : List (α ⊕ μ) := B.flatMap text

@[simp] theorem expand_nil : expand ([] : List (Block ι α μ)) = [] := rfl

@[simp] theorem expand_cons (b : Block ι α μ) (B : List (Block ι α μ)) :
    expand (b :: B) = b.text ++ expand B := rfl

@[simp] theorem expand_append (A B : List (Block ι α μ)) :
    expand (A ++ B) = expand A ++ expand B := List.flatMap_append

/-- Taking a subsequence of blocks yields a subsequence of their expansion. -/
theorem expand_sublist {A B : List (Block ι α μ)} (h : A.Sublist B) :
    (expand A).Sublist (expand B) := h.flatMap text

private theorem marked_prefix_iff (x y : List α) (m n : μ) (u v : List (α ⊕ μ)) :
    x.map Sum.inl ++ Sum.inr m :: u <+: y.map Sum.inl ++ Sum.inr n :: v ↔
      x = y ∧ m = n ∧ u <+: v := by
  induction x generalizing y with
  | nil => cases y <;> simp
  | cons a x ih =>
    cases y with
    | nil => simp
    | cons b y => simp [ih, and_assoc]

/-- For two lists of blocks linked from the same front marker, the expansion of `A` is a prefix
of the expansion of `B` if and only if `A` is a prefix of `B`. -/
theorem blocks_prefix_iff {m : ι ⊕ μ} {A B : List (Block ι α μ)}
    (ha : Linked m A) (hb : Linked m B) : expand A <+: expand B ↔ A <+: B := by
  induction A generalizing B m with
  | nil => simp
  | cons a A ih =>
    cases B with
    | nil => simp [text]
    | cons b B =>
      obtain ⟨fa, ha⟩ := ha
      obtain ⟨fb, hb⟩ := hb
      simp only [expand_cons, text, List.append_assoc, List.singleton_append,
        marked_prefix_iff, List.cons_prefix_cons]
      constructor
      · rintro ⟨hc, hm, hp⟩
        obtain rfl : a = b := Block.ext (fa.trans fb.symm) hc hm
        exact ⟨rfl, (ih ha hb).mp hp⟩
      · rintro ⟨rfl, hp⟩
        exact ⟨rfl, rfl, (ih ha hb).mpr hp⟩

/-- A rest starting inside a block consists of its remaining content `x`, its closing marker `m`,
and the expansion of the following blocks `A`. One such rest is a prefix of another if and only
if their remaining contents and closing markers agree and `A` is a prefix of `B`. The two blocks
need not share the same front marker. -/
theorem rest_prefix_iff (x y : List α) (m n : μ) {A B : List (Block ι α μ)}
    (ha : Linked (.inr m) A) (hb : Linked (.inr n) B) :
    x.map Sum.inl ++ Sum.inr m :: expand A <+: y.map Sum.inl ++ Sum.inr n :: expand B ↔
      x = y ∧ m = n ∧ A <+: B := by
  rw [marked_prefix_iff]
  constructor <;> rintro ⟨rfl, rfl, h⟩
  · exact ⟨rfl, rfl, (blocks_prefix_iff ha hb).mp h⟩
  · exact ⟨rfl, rfl, (blocks_prefix_iff ha hb).mpr h⟩

/-- Reading a block from state `q`: advance across its front marker (or restart at the coordinate
start for a first block) and then read its content. The run stops immediately before the closing
marker, which the next block reads as its front marker. -/
def step {S : Type} (δ : S → (α ⊕ μ) → S) (start : ι → S) (q : S) (b : Block ι α μ) : S :=
  let p := b.front.elim start (fun m => δ q (.inr m))
  runFrom δ p (b.content.map .inl)

/-- Every state transformation induced by a list of blocks under `Block.step` is either a word
action of `δ` or a constant map (when some block restarts at a coordinate start). Hence any set
of state maps closed under both contains all block word actions. -/
theorem actions_closed {S : Type} (δ : S → (α ⊕ μ) → S) (start : ι → S)
    (A : Set (S → S)) (hw : ∀ w, (fun q => runFrom δ q w) ∈ A)
    (hc : ∀ s, Function.const S s ∈ A) (B : List (Block ι α μ)) :
    (fun q => runFrom (step δ start) q B) ∈ A := by
  suffices (∃ w, ∀ q, runFrom (step δ start) q B = runFrom δ q w) ∨
      ∃ s, ∀ q, runFrom (step δ start) q B = s by
    rcases this with ⟨w, h⟩ | ⟨s, h⟩
    · simpa only [h] using hw w
    · simpa only [h, Function.const_def] using hc s
  induction B with
  | nil => exact Or.inl ⟨[], fun _ => rfl⟩
  | cons b B ih =>
    rcases ih with ⟨w, h⟩ | ⟨s, h⟩
    · rcases b with ⟨i | f, x, m⟩
      · exact Or.inr ⟨_, fun q => h (runFrom δ (start i) (x.map .inl))⟩
      · exact Or.inl ⟨.inr f :: x.map .inl ++ w, fun q => by
          rw [runFrom_cons, h, runFrom_append]
          rfl⟩
    · exact Or.inr ⟨s, fun q => h _⟩

end Block
end DeciENSSE.Tuple.Holes.Trie
