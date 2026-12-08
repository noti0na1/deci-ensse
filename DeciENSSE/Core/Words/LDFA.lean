import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Card
import DeciENSSE.Tuple.Automata.Basic
import DeciENSSE.Tuple.Words.Basic

/-! # Deterministic word automata over arbitrary alphabets

An `LDFA` (labeled deterministic finite automaton) is a `Tuple.Automata.Semiautomaton`: a start
state and a complete transition function over an arbitrary alphabet, without accepting states.
Acceptance conditions are supplied separately by each word instance. Runs on finite words
(`Semiautomaton.run`, `runFrom`) and safe paths (`Semiautomaton.PathSafe`) come from the tuple
library. This module adds states at cuts, runs on infinite words, loop deletion along safe paths,
state renaming along equivalences, and product automata.

## Main declarations

- `LDFA`: complete deterministic automata without accepting states.
- `streamPrefix_take`, `streamPrefix_prefix`: prefix lemmas for finite prefixes of infinite words.
- `LDFA.runFrom`, `LDFA.atCut`, `LDFA.streamRun`, `LDFA.streamRun_eq`: runs from a state, at cuts,
  and on infinite words.
- `LDFA.atCut_delete`, `LDFA.run_delete`: invariance of runs and cuts under deleting a loop.
- `LDFA.rename`, `LDFA.prod`: state renaming and parallel product of automata.
- `LDFA.exists_short_safe_path`: loop deletion on safe paths.

Words (`Word`), finite stream prefixes (`streamPrefix`), and bounded-length word enumerations
(`wordsUpTo`) are re-exported from `DeciENSSE.Tuple.Automata` and `DeciENSSE.Tuple.Words`.
-/

namespace DeciENSSE.Core.Words

export DeciENSSE.Tuple.Automata (Word wordsUpTo mem_wordsUpTo)
export DeciENSSE.Tuple.Words (streamPrefix streamPrefix_succ length_streamPrefix streamPrefix_add)

/-! ## Stream prefixes -/

section StreamPrefix

variable {α : Type*}

/-- Taking a shorter prefix of a stream prefix yields the corresponding stream prefix. -/
theorem streamPrefix_take (W : ℕ → α) {n k : ℕ} (hk : k ≤ n) :
    (streamPrefix W n).take k = streamPrefix W k := by
  rw [Tuple.Words.take_streamPrefix, Nat.min_eq_left hk]

/-- Finite prefixes of an infinite word are ordered by length. -/
theorem streamPrefix_prefix (W : ℕ → α) {k n : ℕ} (hk : k ≤ n) :
    streamPrefix W k <+: streamPrefix W n := by
  rw [← streamPrefix_take W hk]
  exact List.take_prefix _ _

end StreamPrefix

/-! ## Complete deterministic automata -/

/-- A complete deterministic automaton without accepting states. -/
abbrev LDFA (α S : Type*) := Tuple.Automata.Semiautomaton α S

namespace LDFA

variable {α S T : Type*}

/-- The state reached from `q` after reading `w`. -/
abbrev runFrom (M : LDFA α S) (q : S) (w : Word α) : S := Tuple.runFrom M.step q w

/-- The state at cut `s` of `w`, that is, after reading its first `s` letters. -/
def atCut (M : LDFA α S) (w : Word α) (s : ℕ) : S := M.run (w.take s)

/-- A state is reachable when some finite word leads to it from the start state. -/
def Reachable (M : LDFA α S) (q : S) : Prop := ∃ w, M.run w = q

/-- Reading the empty word leaves the state unchanged. -/
@[simp] theorem runFrom_nil (M : LDFA α S) (q : S) : M.runFrom q [] = q := rfl

/-- Runs compose along word concatenation. -/
@[simp] theorem runFrom_append (M : LDFA α S) (q : S) (u v : Word α) :
    M.runFrom q (u ++ v) = M.runFrom (M.runFrom q u) v := Tuple.runFrom_append ..

/-- Running from the start state agrees with `runFrom M.start`. -/
theorem run_eq_runFrom (M : LDFA α S) (w : Word α) : M.run w = M.runFrom M.start w := rfl

/-- Reading the empty word from the start state remains at the start state. -/
@[simp] theorem run_nil (M : LDFA α S) : M.run [] = M.start := rfl

/-- Running on a concatenation continues from the state reached after the first factor. -/
theorem run_append (M : LDFA α S) (x z : Word α) :
    M.run (x ++ z) = M.runFrom (M.run x) z := by
  simp [run_eq_runFrom]

/-- Appending one letter performs one final transition. -/
theorem run_snoc (M : LDFA α S) (w : Word α) (c : α) :
    M.run (w ++ [c]) = M.step (M.run w) c := Tuple.runFrom_snoc ..

/-- Advancing one cut along a word performs one transition. -/
theorem run_take_succ (M : LDFA α S) (q : S) (w : Word α) {i : ℕ} (hi : i < w.length) :
    M.runFrom q (w.take (i + 1)) = M.step (M.runFrom q (w.take i)) w[i] := by
  rw [List.take_succ_eq_append_getElem hi, runFrom_append]
  rfl

/-- A cut within the first factor is unaffected by appending a suffix. -/
theorem atCut_append (M : LDFA α S) (u v : Word α) {s : ℕ} (h : s ≤ u.length) :
    M.atCut (u ++ v) s = M.atCut u s := by
  simp [atCut, List.take_append_of_le_length h]

/-- A cut past an initial factor continues from the state reached after that factor. -/
theorem atCut_append_right (M : LDFA α S) (x z : Word α) (k : ℕ) :
    M.atCut (x ++ z) (x.length + k) = M.runFrom (M.run x) (z.take k) := by
  simp [atCut, run_eq_runFrom, List.take_length_add_append]

/-- Deleting a loop preserves the state at every cut following the loop. -/
theorem atCut_delete (M : LDFA α S) {x w : Word α} (y : Word α)
    (hM : M.runFrom (M.run x) w = M.run x) (k : ℕ) :
    M.atCut (x ++ w ++ y) (x.length + w.length + k) = M.atCut (x ++ y) (x.length + k) := by
  rw [show x.length + w.length + k = (x ++ w).length + k by simp,
    atCut_append_right, atCut_append_right, run_append, hM]

/-- Deleting a later factor leaves earlier cut states unchanged. -/
theorem atCut_delete_left (M : LDFA α S) {x : Word α} (w y : Word α)
    {s : ℕ} (hs : s ≤ x.length) :
    M.atCut (x ++ w ++ y) s = M.atCut (x ++ y) s := by
  rw [atCut_append M (x ++ w) y (by simp; omega),
    atCut_append M x w hs, atCut_append M x y hs]

/-- Deleting a loop preserves the final state of a run. -/
theorem run_delete (M : LDFA α S) {x w : Word α} (y : Word α)
    (hM : M.runFrom (M.run x) w = M.run x) :
    M.run (x ++ w ++ y) = M.run (x ++ y) := by
  rw [run_append, run_append, hM, ← run_append]

/-- Equal cut states at the endpoints of a middle factor make that factor a loop. -/
theorem runFrom_of_atCut (M : LDFA α S) {x w y u : Word α}
    (hu : x ++ w ++ y = u) {i j : ℕ} (hi : x.length = i) (hj : x.length + w.length = j)
    (h : M.atCut u i = M.atCut u j) : M.runFrom (M.run x) w = M.run x := by
  subst hu hi hj
  have h1 : M.atCut (x ++ w ++ y) x.length = M.run x := by
    rw [atCut_delete_left M w y le_rfl, ← Nat.add_zero x.length, atCut_append_right]
    simp
  have h2 : M.atCut (x ++ w ++ y) (x.length + w.length) = M.runFrom (M.run x) w := by
    rw [atCut_append M (x ++ w) y (by simp), atCut_append_right]
    simp
  rw [← h2, ← h, h1]

/-- The state reached from `q` after `n` letters of an infinite word `ξ`. -/
def streamRun (M : LDFA α S) (q : S) (ξ : ℕ → α) : ℕ → S
  | 0 => q
  | n + 1 => M.step (M.streamRun q ξ n) (ξ n)

/-- Running on an infinite word for `n` steps agrees with running on its prefix of length `n`. -/
theorem streamRun_eq (M : LDFA α S) (q : S) (ξ : ℕ → α) (n : ℕ) :
    M.streamRun q ξ n = M.runFrom q (streamPrefix ξ n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [streamPrefix_succ, streamRun, ih, runFrom]

/-- Rename the states of an automaton along an equivalence. -/
def rename (M : LDFA α S) (e : S ≃ T) : LDFA α T where
  start := e M.start
  step q c := e (M.step (e.symm q) c)

/-- Runs of a renamed automaton are renamed runs. -/
@[simp] theorem rename_runFrom (M : LDFA α S) (e : S ≃ T) (q : S) (w : Word α) :
    (M.rename e).runFrom (e q) w = e (M.runFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons c w ih => simpa [runFrom, rename] using ih (M.step q c)

/-- Runs from the start state of a renamed automaton are renamed runs. -/
@[simp] theorem rename_run (M : LDFA α S) (e : S ≃ T) (w : Word α) :
    (M.rename e).run w = e (M.run w) := rename_runFrom M e M.start w

/-- The parallel product of two complete automata. -/
def prod (M : LDFA α S) (N : LDFA α T) : LDFA α (S × T) where
  start := (M.start, N.start)
  step q c := (M.step q.1 c, N.step q.2 c)

/-- The product automaton runs both components in parallel from any pair of states. -/
theorem prod_runFrom (M : LDFA α S) (N : LDFA α T) (p : S) (q : T) (w : Word α) :
    (M.prod N).runFrom (p, q) w = (M.runFrom p w, N.runFrom q w) := by
  induction w generalizing p q with
  | nil => rfl
  | cons c w ih => exact ih _ _

/-- The product automaton runs both components in parallel from their start states. -/
@[simp] theorem prod_run (M : LDFA α S) (N : LDFA α T) (w : Word α) :
    (M.prod N).run w = (M.run w, N.run w) := prod_runFrom M N M.start N.start w

/-- Loop deletion: every safe path can be shortened to fewer than `|S|` letters without changing
its endpoint. -/
theorem exists_short_safe_path [Fintype S] (M : LDFA α S) (G : S → Prop) (q : S)
    (w : Word α) (h : M.PathSafe G q w) :
    ∃ v, v.length < Fintype.card S ∧ M.PathSafe G q v ∧ M.runFrom q v = M.runFrom q w := by
  induction hw : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hn : w.length < Fintype.card S
    · exact ⟨w, hn, h, rfl⟩
    · let A : DFA α S := ⟨M.step, q, Set.univ⟩
      obtain ⟨r, a, b, c, he, _, hb, ha, hloop, hc⟩ :=
        A.evalFrom_split (s := q) (x := w) (t := M.runFrom q w) (by omega) rfl
      change M.runFrom q a = r at ha
      change M.runFrom r b = r at hloop
      change M.runFrom r c = M.runFrom q w at hc
      have hs := h
      rw [he, M.pathSafe_append, M.pathSafe_append] at hs
      have hs' : M.PathSafe G q (a ++ c) := by
        apply (M.pathSafe_append G q a c).mpr
        refine ⟨hs.1.1, ?_⟩
        have heq : M.runFrom q (a ++ b) = M.runFrom q a := by
          rw [runFrom_append, ha, hloop]
        simpa [heq] using hs.2
      have hlen : (a ++ c).length < n := by
        have hbpos := List.length_pos_iff.mpr hb
        simp only [he, List.length_append] at hw
        simp only [List.length_append]
        omega
      obtain ⟨v, hv, hvs, hve⟩ := ih _ hlen (a ++ c) hs' rfl
      exact ⟨v, hv, hvs, hve.trans (by rw [runFrom_append, ha, hc])⟩

end LDFA

end DeciENSSE.Core.Words
