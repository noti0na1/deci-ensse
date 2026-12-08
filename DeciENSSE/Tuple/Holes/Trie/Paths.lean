import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Infix
import DeciENSSE.Tuple.Readers.Basic

/-! # Loop-elision paths and transition-monoid bounds

The *word action* (state transformation) induced by a word `w` under a transition function `δ` is
the map `q ↦ runFrom δ q w`; these maps form the *transition monoid* of the automaton.
`ActionBound δ K` states that the transition monoid has size at most `K`. On a finite state space
of size `N`, the set of all functions `S → S` provides the trivial bound `N ^ N`
(`actionBound_card`). The shortening bounds in this directory depend on `K` rather than on the
alphabet size or directly on `N ^ N`.

A word is shortened by erasing loops of state transformations. A *path* (chunk decomposition) is a
list of *chunks* `(g, a)`: an erased *gap* `g` followed by a *retained letter* `a`. The *original
word* (`Path.original`) concatenates each gap with its retained letter; the *retained word*
(`Path.letters`) keeps only the retained letters, forming a subsequence of the original word with
the same final letter. A path is *valid* from state `q` (`Path.Valid`) when each gap induces a
loop at the state reached before it; valid paths preserve endpoint states (`Path.eval_eq`).

Every word admits a path of at most `K` chunks that is valid from every state
(`Path.exists_compression`). At each step, given the current state transformation `F`, we erase
the longest prefix of the remainder whose action fixes the image of `F` and retain the following
letter. Every prefix after that retained letter induces a state transformation distinct from `F`,
so each retained letter eliminates at least one of the `K` available elements of the transition
monoid.

## Main declarations

- `ActionBound`, `actionBound_card`, `actionBound_map`: bounds on the size of the transition
  monoid.
- `Path.original`, `Path.letters`, `Path.Valid`: chunk decompositions, their original and retained
  words, and validity.
- `Path.eval_eq`: a valid path preserves the endpoint state.
- `Path.exists_compression`: every word admits a short path valid from every state.
-/

namespace DeciENSSE.Tuple.Holes.Trie

variable {α γ S : Type}

/-- The transition monoid of `δ` has size at most `K`: at most `K` distinct state maps arise as
word actions `q ↦ runFrom δ q w`. -/
def ActionBound (δ : S → α → S) (K : ℕ) : Prop :=
  ∃ A : Finset (S → S), A.card ≤ K ∧ ∀ w : List α, (fun q => runFrom δ q w) ∈ A

/-- On a state space of size `N`, a transition function has at most `N ^ N` word actions. -/
theorem actionBound_card [Fintype S] (δ : S → α → S) :
    ActionBound δ (Fintype.card S ^ Fintype.card S) := by
  classical
  exact ⟨Finset.univ, by simp, fun _ => Finset.mem_univ _⟩

/-- Reading letters through a map `f` produces only word actions of `δ`. -/
theorem actionBound_map {δ : S → α → S} {K : ℕ} (h : ActionBound δ K) (f : γ → α) :
    ActionBound (fun q a => δ q (f a)) K := by
  obtain ⟨A, ha, hw⟩ := h
  exact ⟨A, ha, fun w => by simpa [runFrom, List.foldl_map] using hw (w.map f)⟩

namespace Path

/-- A chunk of a loop-elision path: an erased gap followed by its retained letter. -/
abbrev Chunk (α : Type) := List α × α

/-- The original word reconstructed from a path: each gap followed by its retained letter. -/
def original (p : List (Chunk α)) : List α := p.flatMap fun (u, a) => u ++ [a]

/-- The retained word of a path: its retained letters in order. -/
def letters (p : List (Chunk α)) : List α := p.map Prod.snd

/-- The original word of a concatenation of paths is the concatenation of their original
words. -/
@[simp] theorem original_append (p r : List (Chunk α)) :
    original (p ++ r) = original p ++ original r := List.flatMap_append

/-- The retained word of a concatenation of paths is the concatenation of their retained
words. -/
@[simp] theorem letters_append (p r : List (Chunk α)) :
    letters (p ++ r) = letters p ++ letters r := List.map_append

/-- Each chunk contributes exactly one retained letter. -/
@[simp] theorem length_letters (p : List (Chunk α)) : (letters p).length = p.length :=
  List.length_map _

/-- The retained word is empty if and only if the path has no chunks. -/
@[simp] theorem letters_nil_iff (p : List (Chunk α)) : letters p = [] ↔ p = [] :=
  List.map_eq_nil_iff

/-- The retained letters form a subsequence of the original word. -/
theorem sublist (p : List (Chunk α)) : (letters p).Sublist (original p) := by
  induction p with
  | nil => rfl
  | cons z p ih => exact (List.sublist_append_right z.1 [z.2]).append ih

/-- The retained word and the original word have the same final letter (or are both empty). -/
theorem last_eq (p : List (Chunk α)) : (letters p).getLast? = (original p).getLast? := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p z _ => simp [letters, original, ← List.append_assoc]

/-- A path is valid from state `q` when every gap induces a loop at the state reached from `q` by
the preceding retained letters. -/
def Valid (δ : S → α → S) (q : S) : List (Chunk α) → Prop
  | [] => True
  | (g, a) :: p => runFrom δ q g = q ∧ Valid δ (δ q a) p

variable {δ : S → α → S}

/-- A concatenation `p ++ r` is valid from `q` if and only if `p` is valid from `q` and `r` is
valid from the state reached after `letters p`. -/
theorem valid_append {p r : List (Chunk α)} {q : S} :
    Valid δ q (p ++ r) ↔ Valid δ q p ∧ Valid δ (runFrom δ q (letters p)) r := by
  induction p generalizing q with
  | nil => simp [Valid, letters]
  | cons z p ih => simp [Valid, letters, ih, and_assoc]

/-- On a valid path, the original word and the retained word reach the same state. -/
theorem eval_eq {p : List (Chunk α)} {q : S} (h : Valid δ q p) :
    runFrom δ q (original p) = runFrom δ q (letters p) := by
  induction p generalizing q with
  | nil => rfl
  | cons z p ih =>
    simp only [original, List.flatMap_cons, List.append_assoc, List.singleton_append,
      runFrom_append, h.1, runFrom_cons, letters, List.map_cons]
    exact ih h.2

/-- Erase the longest prefix of `u` whose action fixes the image of `F` and retain the next
letter. Every prefix after that letter induces a state map distinct from `F`, so the recursion
has strictly fewer available transformations. -/
private theorem compress_to_last [DecidableEq α] [DecidableEq (S → S)] (δ : S → α → S)
    (A : Finset (S → S)) (F : S → S) (u : List α) (z : α)
    (visit : ∀ v, v <+: u → (fun q => runFrom δ (F q) v) ∈ A) :
    ∃ p : List (Chunk α), original p = u ++ [z] ∧
      p.length ≤ A.card ∧ ∀ q, Valid δ (F q) p := by
  let loops := u.inits.toFinset.filter fun v => (fun q => runFrom δ (F q) v) = F
  have he : [] ∈ loops := by simp [loops]
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image loops List.length ⟨_, he⟩
  obtain ⟨hgu, hgF⟩ : g <+: u ∧ (fun q => runFrom δ (F q) g) = F := by simpa [loops] using hg
  have hgF' (q : S) : runFrom δ (F q) g = F q := congrFun hgF q
  have hF : F ∈ A := by simpa using visit [] List.nil_prefix
  obtain ⟨r, hr⟩ := hgu
  cases r with
  | nil =>
    refine ⟨[(g, z)], by simpa [original] using congrArg (· ++ [z]) hr, ?_,
      fun q => ⟨hgF' q, trivial⟩⟩
    simpa using Finset.card_pos.mpr ⟨_, hF⟩
  | cons a r =>
    have hvis (v) (hv : v <+: r) :
        (fun q => runFrom δ (δ (F q) a) v) ∈ A.erase F := by
      have hp : g ++ a :: v <+: u := by
        obtain ⟨s, hs⟩ := hv
        exact ⟨s, by simp [List.append_assoc, hs, hr]⟩
      have hact : (fun q => runFrom δ (F q) (g ++ a :: v)) =
          (fun q => runFrom δ (δ (F q) a) v) := by
        funext q; rw [runFrom_append, hgF', runFrom_cons]
      rw [← hact, Finset.mem_erase]
      refine ⟨fun h => ?_, visit _ hp⟩
      have hm : g ++ a :: v ∈ loops := by simpa [loops] using And.intro hp h
      have := hmax _ hm
      simp only [List.length_append, List.length_cons] at this
      omega
    obtain ⟨p, htext, hlen, hvalid⟩ :=
      compress_to_last δ (A.erase F) (fun q => δ (F q) a) r z hvis
    refine ⟨(g, a) :: p, ?_, ?_, fun q => ⟨hgF' q, hvalid q⟩⟩
    · rw [show original ((g, a) :: p) = g ++ [a] ++ original p from rfl, htext, ← hr]
      simp [List.append_assoc]
    · rw [Finset.card_erase_of_mem hF] at hlen
      have := Finset.card_pos.mpr ⟨_, hF⟩
      simp only [List.length_cons]
      omega
termination_by A.card
decreasing_by exact Finset.card_erase_lt_of_mem hF

/-- Every word is the original word of a path with at most `K` chunks that is valid from every
state, where `K` bounds the size of the transition monoid of `δ`. -/
theorem exists_compression (δ : S → α → S) {K : ℕ} (hK : ActionBound δ K) (s : List α) :
    ∃ p : List (Chunk α), original p = s ∧ p.length ≤ K ∧ ∀ q, Valid δ q p := by
  classical
  rcases List.eq_nil_or_concat s with rfl | ⟨u, z, rfl⟩
  · exact ⟨[], rfl, Nat.zero_le _, fun _ => trivial⟩
  obtain ⟨A, hcard, ha⟩ := hK
  obtain ⟨p, hp, hl, hv⟩ := compress_to_last δ A id u z (fun v _ => ha v)
  exact ⟨p, by simpa [List.concat_eq_append] using hp, hl.trans hcard, hv⟩

end Path
end DeciENSSE.Tuple.Holes.Trie
