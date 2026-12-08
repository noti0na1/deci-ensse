import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Deterministic semiautomata and bounded word enumeration

A `Semiautomaton` is a complete deterministic finite automaton without accepting states; acceptance
or safety conditions are expressed externally by predicates on states. This module defines runs
(`runFrom`, `Semiautomaton.run`), state-invariant runs (`Semiautomaton.PathSafe`), and executable
enumeration of all words up to a given length (`wordsUpTo`).

## Main declarations

- `runFrom`: state reached by folding a transition function over a word.
- `Semiautomaton`, `Semiautomaton.run`: deterministic semiautomata and runs from the start state.
- `Semiautomaton.PathSafe`, `Semiautomaton.pathSafe_iff`, `Semiautomaton.pathSafe_append`: runs
  remaining within a state predicate and their concatenation law.
- `wordsUpTo`, `mem_wordsUpTo`: finite set of words of length at most `n`.
-/

namespace DeciENSSE.Tuple

variable {α S : Type*}

/-- State reached from `q` by reading word `w` under transition function `δ`. -/
def runFrom (δ : S → α → S) (q : S) (w : List α) : S := w.foldl δ q

@[simp] theorem runFrom_nil (δ : S → α → S) (q : S) : runFrom δ q [] = q := rfl

@[simp] theorem runFrom_cons (δ : S → α → S) (q : S) (c : α) (w : List α) :
    runFrom δ q (c :: w) = runFrom δ (δ q c) w := rfl

theorem runFrom_append (δ : S → α → S) (q : S) (u v : List α) :
    runFrom δ q (u ++ v) = runFrom δ (runFrom δ q u) v := List.foldl_append

@[simp] theorem runFrom_snoc (δ : S → α → S) (q : S) (u : List α) (c : α) :
    runFrom δ q (u ++ [c]) = δ (runFrom δ q u) c := by
  rw [runFrom_append]; rfl

end DeciENSSE.Tuple

namespace DeciENSSE.Tuple.Automata

/-- Finite words over alphabet `α`. -/
abbrev Word (α : Type*) := List α

/-- A complete deterministic semiautomaton over alphabet `α` with state space `S` (without
designated accepting states). -/
structure Semiautomaton (α S : Type*) where
  /-- The initial state. -/
  start : S
  /-- The deterministic transition function. -/
  step : S → α → S

variable {α : Type*}

namespace Semiautomaton

variable {S : Type*}

/-- State reached from the start state upon reading `w`. -/
def run (M : Semiautomaton α S) (w : Word α) : S := runFrom M.step M.start w

/-- Every state visited along the run from `q` on `w` (including both endpoints) satisfies `G`. -/
def PathSafe (M : Semiautomaton α S) (G : S → Prop) (q : S) : Word α → Prop
  | [] => G q
  | c :: w => G q ∧ M.PathSafe G (M.step q c) w

/-- `PathSafe` holds if and only if every prefix of `w` reaches a state satisfying `G`. -/
theorem pathSafe_iff (M : Semiautomaton α S) (G : S → Prop) (q : S) (w : Word α) :
    M.PathSafe G q w ↔ ∀ j ≤ w.length, G (runFrom M.step q (w.take j)) := by
  induction w generalizing q with
  | nil => simp [PathSafe]
  | cons c w ih =>
    rw [PathSafe, ih]
    constructor
    · rintro ⟨hq, hw⟩ j hj
      cases j with
      | zero => exact hq
      | succ j => exact hw j (Nat.le_of_succ_le_succ hj)
    · intro h
      exact ⟨h 0 (Nat.zero_le _), fun j hj => h (j + 1) (Nat.succ_le_succ hj)⟩

/-- `PathSafe` distributes over word concatenation. -/
theorem pathSafe_append (M : Semiautomaton α S) (G : S → Prop) (q : S) (u v : Word α) :
    M.PathSafe G q (u ++ v) ↔
      M.PathSafe G q u ∧ M.PathSafe G (runFrom M.step q u) v := by
  induction u generalizing q with
  | nil =>
    simp only [List.nil_append, PathSafe, runFrom_nil]
    exact ⟨fun h => ⟨(pathSafe_iff M G q v).mp h 0 (Nat.zero_le _), h⟩, And.right⟩
  | cons c u ih =>
    simp only [List.cons_append, PathSafe, runFrom_cons, ih, and_assoc]

end Semiautomaton

/-- The finite set of all words over `α` of length at most `n`. -/
def wordsUpTo [Fintype α] [DecidableEq α] : ℕ → Finset (Word α)
  | 0 => {[]}
  | n + 1 => insert [] (Finset.univ.biUnion fun a : α =>
      (wordsUpTo n).image (List.cons a))

@[simp] theorem mem_wordsUpTo [Fintype α] [DecidableEq α] (w : Word α) (n : ℕ) :
    w ∈ wordsUpTo n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [wordsUpTo]
  | succ n ih =>
    cases w with
    | nil => simp [wordsUpTo]
    | cons c w => simp [wordsUpTo, ih]

end DeciENSSE.Tuple.Automata
