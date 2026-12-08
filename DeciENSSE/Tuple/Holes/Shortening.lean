import Mathlib.Tactic.Linarith
import DeciENSSE.Tuple.Holes.BufferedSafety
import DeciENSSE.Tuple.Holes.ExponentialBound
import DeciENSSE.Tuple.Holes.RayMerges

/-! # Shortening a hole

Every structural reader admitting a hole admits a hole of total length at most
`lengthBound k N K C`, where `N` is the number of states, `K` bounds the number of word actions,
and `C` bounds the stopped depth (`exists_short_hole`).

The proof assembles the preceding stages in order. Starting from an arbitrary hole, extend it to a
maximal stopped set (`exists_stopped_extension`) and replace the moving coordinates by rays of
bounded period (`exists_periodic_family`), yielding a periodic model
(`PeriodicModel.of_synchronous`). One trie descent over the suffix monitor then shortens the
stopped words and the pre-onset ray stems simultaneously while preserving a marked periodic buffer
after each stem (`BufferedWords.nonempty_shortened`). The buffers ensure that safety against
stopped targets persists along all finite ray prefixes (`BufferedWords.safe_after_buffer`), and
refinement preserves the offset separation of admitted ray merges (`PeriodicModel.replace_stems`).
Truncating the resulting short-stem periodic model via `PeriodicModel.exists_truncation` yields a
hole within `lengthBound k N K C`.

## Main declarations

- `exists_short_hole`: bounded-length hole existence parameterized by state count, word actions,
  and stopped depth.
-/

namespace DeciENSSE.Tuple.Holes

open Readers Words Trie BufferedWords

variable {α S : Type} {k : ℕ} [DecidableEq α] [DecidableEq S] [Fintype S]
    {M : StructuralReader α S k}

/-- Every periodic model whose reader has at most `K` word actions, stopped depth at most `C`, and
ray periods at most `periodBound` yields a hole of total length at most `lengthBound`. -/
private theorem shorten_family {W : Fin k → List α} {F : Finset (Fin k)} {Ω : Fin k → Ray α}
    {K C : ℕ} (P : PeriodicModel M W F Ω) (acts : ActionBound M.step K)
    (depth : ∀ x, (restLengths W F x).card ≤ C)
    (period : ∀ i, (Ω i).period ≤ periodBound k (Fintype.card S) C) :
    ∃ U, M.IsHole U ∧ totalLength U ≤ lengthBound k (Fintype.card S) K C := by
  let N := Fintype.card S
  let B := bufferBound k N C
  let D := periodBound k N C
  let A := stemBound k N K C
  let stem i := (Ω i).prefixBeforeOnset
  let buffer i := streamPrefix (fun t => (Ω i).stream ((Ω i).onset + t)) B
  -- Shorten the stopped words and pre-onset stems while preserving each length-`B` buffer.
  obtain ⟨Z⟩ := nonempty_shortened M.toTable W F stem buffer B (fun i _ => length_streamPrefix ..)
    depth acts
  -- Reattach the periodic tails to the shortened stems.
  let R i := replaceStem (Ω i) (Z.word i)
  have start {i} (hi : i ∉ F) : (R i).onset = (Z.word i).length :=
    replaceStem_onset _ _ (Z.last i hi)
  have per (i : Fin k) : (R i).period ≤ D := (replaceStem_period_le ..).trans (period i)
  have old i : stem i ++ buffer i = streamPrefix (Ω i).stream ((Ω i).onset + B) :=
    (streamPrefix_add ..).symm
  have new i : Z.word i ++ buffer i = streamPrefix (R i).stream ((Z.word i).length + B) := by
    rw [streamPrefix_add, replaceStem_prefix]
    simp only [R, replaceStem_stream, buffer]
  have ref : Refines (MarkedWords.table M.toTable)
      (bufferedTuple Z.word F R (fun i => (Z.word i).length + B))
      (bufferedTuple W F Ω (fun i => (Ω i).onset + B)) := by
    simpa only [bufferedTuple, ← new, ← old] using Z.refines
  have eligible (i) (hi : i ∈ F) := eligible_of_refines ref hi (P.eligible i hi)
  -- Safety against shortened stopped targets extends beyond the buffer to all ray prefixes.
  have safe (i j) (hj : j ∈ F) (n : ℕ) :
      SafeAgainst M (M.start i) (rayTuple Z.word F R (fun _ => n) i) (M.start j) (Z.word j) := by
    have h := safe_buffered ref i j hj (P.safe i j hj ((Ω i).onset + B))
    by_cases hi : i ∈ F
    · simpa only [rayTuple, ite_eq_left hi] using h
    · simp only [ite_eq_right hi] at h
      rw [rayTuple, ite_eq_right hi]
      have room : N * (R i).period + (C + 1) * (R i).period ≤ B := by
        have bound := Nat.mul_le_mul_left (N + (C + 1)) (per i)
        dsimp [B, bufferBound, D] at bound ⊢
        nlinarith
      apply safe_after_buffer (C := C) room _ (by simpa only [start hi] using h)
      intro ξ hper hs
      apply not_periodic_suffix depth hj Ray.period_pos hper
      exact Z.suffix j hj _ hs (by rw [length_streamPrefix]; omega)
  have split (i) (hi : i ∉ F) : rayState M (M.start i) (R i) (Z.word i).length =
      rayState M (M.start i) (Ω i) (Ω i).onset := by
    simpa only [rayState, R, replaceStem_prefix, stem, Ray.prefixBeforeOnset] using Z.state i hi
  -- Truncate the shortened periodic model to obtain a bounded-length hole.
  have model := P.replace_stems Z.word Z.word B Z.last split ref eligible safe
  exact model.exists_truncation (A := A) (D := D) (f := A)
    (fun i hi => (start hi).le.trans (Z.length i)) (fun i _ => per i) (fun i _ => Z.length i)

/-- If a structural reader has at most `K` word actions and stopped depth at most `C` for every
hole and stopped set, then whenever it has a hole it has one of total length at most
`lengthBound k N K C`, where `N = |S|`. -/
theorem exists_short_hole (M : StructuralReader α S k) {K C : ℕ} (acts : ActionBound M.step K)
    (depth : ∀ {W F}, M.IsHole W → Stopped M W F → ∀ x, (restLengths W F x).card ≤ C)
    (hole : ∃ W, M.IsHole W) :
    ∃ W, M.IsHole W ∧ totalLength W ≤ lengthBound k (Fintype.card S) K C := by
  obtain ⟨W, hW⟩ := hole
  rcases isEmpty_or_nonempty α with hα | hα
  · have empty (w : List α) : w = [] := by
      cases w with
      | nil => rfl
      | cons a _ => exact hα.elim a
    exact ⟨W, hW, by simp [totalLength, empty]⟩
  · obtain ⟨V, F, _, hF, X, hs⟩ := exists_stopped_extension hW
    have hw := depth (by simpa only [X.initial] using hs 0) hF
    obtain ⟨Ω, hp, holes⟩ := exists_periodic_family hw X hs
    exact shorten_family (.of_synchronous holes) acts hw
      (fun i => (hp i).trans (periodRadius_le ..))

end DeciENSSE.Tuple.Holes
