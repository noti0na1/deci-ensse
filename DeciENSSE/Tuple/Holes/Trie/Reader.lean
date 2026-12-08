import DeciENSSE.Tuple.Automata.Basic

/-! # Transition readers

Because the derived reader on blocks must inspect cuts inside each block, the state before a block
does not carry enough information by itself. The trie descent therefore works with *transition
readers*, whose acceptance and admission predicates inspect entering transitions rather than bare
states. The *label* of a cut (`Label`) is the transition entering it: the coordinate start at the
initial cut, and otherwise the pair of the preceding state and the letter just read. Every label
uniquely determines the state reached at its cut (`Reader.reached_enter`). A *visit* (`Visit`,
`Reader.visits`) records a cut of a word by its entering label and remaining suffix.

A *transition reader* (`Reader`) is a complete deterministic automaton with one start state per
coordinate, a set of *accepted labels* for each coordinate's endpoint, and two admission relations
on `(host label, target label)` pairs: `admits` for comparisons whose target rest is nonempty, and
`admitsFinal` for comparisons against the terminal cut of the target, whose empty rest is a prefix
of every host rest. As with structural readers, a *hole* (`Reader.IsHole`) is a tuple of words
whose endpoints carry accepted labels and none of whose comparisons carries an admitted pair.

## Main declarations

- `Label`, `enter`, `Visit`: entering labels of cuts and visits along a word.
- `Reader`, `Reader.IsHole`: transition readers and their holes.
- `Reader.reached`, `Reader.reached_enter`: the state determined by a cut label.
-/

namespace DeciENSSE.Tuple.Holes.Trie

variable {ι α S : Type}

/-- The entering label of a cut: either a coordinate start (`Sum.inl i`) or the transition
`(q, a)` entering that cut (`Sum.inr (q, a)`). -/
abbrev Label (ι α S : Type) := ι ⊕ (S × α)

/-- The label of the cut reached after reading a word from state `q`, starting with cut label
`l`. -/
def enter (δ : S → α → S) (q : S) (l : Label ι α S) : List α → Label ι α S
  | [] => l
  | a :: w => enter δ (δ q a) (.inr (q, a)) w

@[simp] theorem enter_nil (δ : S → α → S) (q : S) (l : Label ι α S) :
    enter δ q l [] = l := rfl

@[simp] theorem enter_cons (δ : S → α → S) (q : S) (l : Label ι α S) (a : α) (w : List α) :
    enter δ q l (a :: w) = enter δ (δ q a) (.inr (q, a)) w := rfl

/-- The label after reading `v ++ w` is the label after reading `w` from the state and label
reached after `v`. -/
theorem enter_append (δ : S → α → S) (q : S) (l : Label ι α S) (v w : List α) :
    enter δ q l (v ++ w) = enter δ (runFrom δ q v) (enter δ q l v) w := by
  induction v generalizing q l with
  | nil => rfl
  | cons a v ih => exact ih _ _

/-- A visit of the word `w` read from state `q` with initial label `l`: some cut of `w` has
entering label `t` and remaining suffix `r`. -/
def Visit (δ : S → α → S) (q : S) (l : Label ι α S) (w : List α) (t : Label ι α S)
    (r : List α) : Prop :=
  ∃ u, w = u ++ r ∧ t = enter δ q l u

/-- The final cut of a word is a visit with the empty remaining suffix. -/
theorem visit_at_end (δ : S → α → S) (q : S) (l : Label ι α S) (w : List α) :
    Visit δ q l w (enter δ q l w) [] := ⟨w, by simp, rfl⟩

/-- The unique visit with the empty remaining suffix is the final cut. -/
@[simp] theorem visit_nil_iff {δ : S → α → S} {q : S} {l t : Label ι α S} {w : List α} :
    Visit δ q l w t [] ↔ t = enter δ q l w := by
  simp [Visit]

/-- A transition reader over coordinates `ι`: a complete deterministic automaton with one start
state per coordinate, endpoint acceptance predicates on labels, and admission relations on label
pairs for proper and terminal target cuts. -/
structure Reader (ι α S : Type) where
  /-- The transition function. -/
  step : S → α → S
  /-- The start state of each coordinate. -/
  start : ι → S
  /-- The accepted labels at the endpoint of each coordinate. -/
  accepts : ι → Label ι α S → Prop
  /-- Admitted `(host label, target label)` pairs for host `i` and target `j` at comparisons
  whose target rest is nonempty. -/
  admits : ι → ι → Label ι α S → Label ι α S → Prop
  /-- Admitted `(host label, terminal target label)` pairs for host `i` and target `j`. -/
  admitsFinal : ι → ι → Label ι α S → Label ι α S → Prop

namespace Reader

variable (D : Reader ι α S)

/-- The entering label at the endpoint of word `w` on coordinate `i`. -/
abbrev last (i : ι) (w : List α) : Label ι α S := enter D.step (D.start i) (.inl i) w

/-- The visit relation for word `w` on coordinate `i`. -/
abbrev visits (i : ι) (w : List α) : Label ι α S → List α → Prop :=
  Visit D.step (D.start i) (.inl i) w

/-- A hole of a transition reader: every coordinate ends in an accepted label, and no comparison
carries an admitted pair. -/
structure IsHole (W : ι → List α) : Prop where
  /-- Every coordinate endpoint carries an accepted label. -/
  eligible : ∀ i, D.accepts i (D.last i (W i))
  /-- No comparison with a nonempty target rest carries a pair in `admits`. -/
  proper : ∀ i j s t v w, D.visits i (W i) s v → D.visits j (W j) t w →
    w ≠ [] → w <+: v → ¬ D.admits i j s t
  /-- No comparison with the terminal cut of a target carries a pair in `admitsFinal`. -/
  terminal : ∀ i j s v, D.visits i (W i) s v → ¬ D.admitsFinal i j s (D.last j (W j))

/-- The state reached at a cut carrying the given label: either the coordinate start state or the
target state of the entering transition. -/
def reached (δ : S → α → S) (start : ι → S) : Label ι α S → S :=
  Sum.elim start (fun p => δ p.1 p.2)

/-- If label `l` enters a cut at state `q`, then the label reached after reading `u` enters the
cut at state `runFrom δ q u`. -/
theorem reached_enter (δ : S → α → S) (start : ι → S) {q : S} {l : Label ι α S}
    (h : reached δ start l = q) (u : List α) :
    reached δ start (enter δ q l u) = runFrom δ q u := by
  induction u generalizing l q with
  | nil => exact h
  | cons a u ih => exact ih rfl

/-- The state determined by the endpoint label `D.last i w` is `runFrom D.step (D.start i) w`. -/
theorem reached_last (i : ι) (w : List α) :
    reached D.step D.start (D.last i w) = runFrom D.step (D.start i) w :=
  reached_enter D.step D.start (l := .inl i) rfl w

end Reader
end DeciENSSE.Tuple.Holes.Trie
