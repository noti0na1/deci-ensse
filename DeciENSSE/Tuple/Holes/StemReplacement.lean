import DeciENSSE.Tuple.Holes.RayRun

/-! # Replacing the stem of a ray

`replaceStem Ω s` constructs the ray with stem `s` whose loop consists of one period of `Ω`
starting from `Ω.onset`. After `s`, the resulting ray agrees letter by letter with `Ω` after its
onset (`replaceStem_stream`), and its period does not exceed that of `Ω` (`replaceStem_period_le`).
If `s` has the same last letter as `Ω.prefixBeforeOnset` (or both are empty), then the new ray is
not periodic from any strictly earlier position, so its onset equals `|s|` (`replaceStem_onset`).
Whenever a run reaches the same state after `s` as at `Ω.onset`, the runs along the two rays agree
at all subsequent cuts (`replaceStem_state`).

## Main declarations

- `replaceStem`: ray combining a new stem with the periodic tail of `Ω`.
- `replaceStem_stream`, `replaceStem_prefix`, `replaceStem_period_le`: letters, initial prefix,
  and period bound of the new ray.
- `replaceStem_onset`: matching last letters preserve exact onset position `|s|`.
- `replaceStem_state`: matching states at the onset give identical runs afterward.
-/

namespace DeciENSSE.Tuple.Holes

open Readers Words

variable {α S : Type} {k : ℕ} [DecidableEq α]

/-- The ray with stem `s` whose loop is the first period of `Ω` starting from `Ω.onset`. -/
def replaceStem (Ω : Ray α) (s : List α) : Ray α where
  stem := s
  loop := streamPrefix (fun t => Ω.stream (Ω.onset + t)) Ω.period
  loop_ne_nil := List.length_pos_iff.mp (by simpa using (Ray.period_pos (Ω := Ω)))

/-- After the stem `s`, `replaceStem Ω s` continues identically to `Ω` after `Ω.onset`. -/
theorem replaceStem_stream (Ω : Ray α) (s : List α) (t : ℕ) :
    (replaceStem Ω s).stream (s.length + t) = Ω.stream (Ω.onset + t) := by
  rw [show s.length = (replaceStem Ω s).stem.length from rfl, Ray.stream_add_stem]
  simp only [Ray.periodicTail, replaceStem, length_streamPrefix]
  rw [getElem_streamPrefix _ _ _ (Nat.mod_lt _ Ray.period_pos)]
  exact (streamPeriod_mod Ω.periodicFrom_period t).symm

/-- The first `|s|` letters of `replaceStem Ω s` form `s`. -/
theorem replaceStem_prefix (Ω : Ray α) (s : List α) :
    streamPrefix (replaceStem Ω s).stream s.length = s := prepend_prefix s _

/-- Replacing the stem of a ray cannot increase its period. -/
theorem replaceStem_period_le (Ω : Ray α) (s : List α) : (replaceStem Ω s).period ≤ Ω.period := by
  apply Ray.period_le_of_periodicFrom (A := s.length) Ray.period_pos
  intro t
  simp only [replaceStem_stream]
  exact Ω.periodicFrom_period t

/-- If `s` and `Ω.prefixBeforeOnset` have the same last letter (or are both empty), then the onset
of `replaceStem Ω s` is exactly `|s|`. -/
theorem replaceStem_onset (Ω : Ray α) (s : List α)
    (last : s.getLast? = Ω.prefixBeforeOnset.getLast?) :
    (replaceStem Ω s).onset = s.length := by
  refine Nat.le_antisymm (by simpa [replaceStem] using Ray.onset_le_stem (Ω := replaceStem Ω s)) ?_
  rcases List.eq_nil_or_concat s with rfl | ⟨u, z, rfl⟩
  · exact Nat.zero_le _
  rw [List.concat_eq_append] at last ⊢
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at last
  cases ha : Ω.onset with
  | zero => simp [Ray.prefixBeforeOnset, ha, streamPrefix] at last
  | succ n =>
    have hz : z = Ω.stream n := by
      simpa [Ray.prefixBeforeOnset, ha, streamPrefix_succ] using last
    have eq (t : ℕ) : Ω.stream (n + t) = (replaceStem Ω (u ++ [z])).stream (u.length + t) := by
      cases t with
      | zero =>
        simp only [Nat.add_zero, Ray.stream, replaceStem, prepend, List.length_append,
          List.length_singleton, lt_add_iff_pos_right, zero_lt_one, ↓reduceDIte,
          List.getElem_append_right (le_refl u.length), Nat.sub_self, List.getElem_singleton, hz]
      | succ t =>
        rw [show u.length + (t + 1) = (u ++ [z]).length + t by simp; omega,
          replaceStem_stream, ha]
        congr 1; omega
    have h := Ray.suffix_eq_cases eq
    rw [ha] at h
    simp only [List.length_append, List.length_singleton]
    omega

/-- If the run from `q` reaches the same state after `s` on `replaceStem Ω s` as at `Ω.onset` on
`Ω`, then the two runs agree at every subsequent cut. -/
theorem replaceStem_state (M : StructuralReader α S k) (q : S) (Ω : Ray α) (s : List α)
    (h : rayState M q (replaceStem Ω s) s.length = rayState M q Ω Ω.onset) (t : ℕ) :
    rayState M q (replaceStem Ω s) (s.length + t) = rayState M q Ω (Ω.onset + t) := by
  rw [rayState_add, rayState_add, h]
  simp only [replaceStem_stream]

end DeciENSSE.Tuple.Holes
