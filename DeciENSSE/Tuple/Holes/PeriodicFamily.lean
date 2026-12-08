import DeciENSSE.Tuple.Holes.LoopRepetition

/-! # Rays for the moving coordinates

Let `X` be a synchronous extension of a hole `W` with stopped coordinates `F`, all of whose steps
are holes (`exists_stopped_extension`), and suppose the stopped depth is at most `C`. After
`periodRadius k N C` steps, every moving word admits a free loop beginning at or after the end of
its initial word (`exists_free_loop`). Pumping each loop yields a *ray*, an ultimately periodic
infinite word of period at most `periodRadius k N C`. Each ray extends its initial word, stays
live, and has all finite prefixes safe against every stopped target (`FreeLoop.live_pow`,
`FreeLoop.safe_pow`); because rejection persists along live runs, every prefix extending the
initial word ends in a rejected state. Truncating all moving rays at `|W i| + t` while keeping the
stopped words fixed yields a synchronous extension of `W` whose steps are all holes by
`SynchronousExtension.isHole_of_safe` (`exists_periodic_family`), with a period bound independent of
the word lengths of `W`.

## Main declarations

- `ray_prefix_pow`: every finite prefix of a ray is a prefix of a finite repetition of its loop.
- `rayTuple`: tuple combining the stopped words with specified prefixes of the rays.
- `exists_periodic_family`: existence of bounded-period rays for all moving coordinates.
-/

namespace DeciENSSE.Tuple.Holes

open Readers Readers.Table Words

variable {α S : Type} {k : ℕ} {W : Fin k → List α} {F : Finset (Fin k)}
variable {M : StructuralReader α S k}

/-- The prefix of length `l` of a ray is a prefix of `stem ++ loop ^ (l + 1)`. -/
theorem ray_prefix_pow (Ω : Ray α) (l : ℕ) :
    streamPrefix Ω.stream l <+: Ω.stem ++ pow Ω.loop (l + 1) := by
  have h : streamPrefix Ω.stream l <+: streamPrefix Ω.stream (Ω.stem.length + l) :=
    (streamPrefix_prefix_iff ..).mpr ⟨by omega, fun _ _ => rfl⟩
  rw [Ω.streamPrefix_stream] at h
  obtain ⟨r, hr⟩ := List.take_prefix l (pow Ω.loop (l + 1))
  exact h.trans ⟨r, by rw [List.append_assoc, hr]⟩

/-- The tuple assigning `W i` to each stopped coordinate `i ∈ F` and the length-`lengths i` prefix
of `Ω i` to each moving coordinate `i ∉ F`. -/
def rayTuple (W : Fin k → List α) (F : Finset (Fin k)) (Ω : Fin k → Ray α)
    (lengths : Fin k → ℕ) (i : Fin k) : List α :=
  if i ∈ F then W i else streamPrefix (Ω i).stream (lengths i)

/-- Given a synchronous extension `X` of `W` with stopped set `F` passing exclusively through
holes, and a stopped depth bound `C`, there exist rays `Ω` of period at most `periodRadius k N C`
such that keeping the stopped words and truncating each moving ray `Ω i` at `|W i| + t` yields a
hole for every `t`. The rays assigned to coordinates in `F` are unused. -/
theorem exists_periodic_family [Nonempty α] [DecidableEq α] [DecidableEq S] [Fintype S]
    {C : ℕ} (depth : ∀ x, (restLengths W F x).card ≤ C) (X : SynchronousExtension W F)
    (holes : ∀ t, M.IsHole (X.words t)) :
    ∃ Ω : Fin k → Ray α, (∀ i, (Ω i).period ≤ periodRadius k (Fintype.card S) C) ∧
      ∀ t, M.IsHole (rayTuple W F Ω (fun i => (W i).length + t)) := by
  let D := periodRadius k (Fintype.card S) C
  have hW : M.IsHole W := X.initial ▸ holes 0
  -- Construct a bounded-period ray from a free loop for each moving coordinate.
  have data (i : Fin k) (hi : i ∉ F) : ∃ Ω : Ray α, Ω.period ≤ D ∧
      streamPrefix Ω.stream (W i).length = W i ∧
      (∀ t, M.LiveAlong (M.start i) (streamPrefix Ω.stream t)) ∧
      ∀ t j, j ∈ F → SafeAgainst M (M.start i) (streamPrefix Ω.stream t) (M.start j) (W j) := by
    let h := X.words D i
    have live : M.LiveAlong (M.start i) h := ((holes D).1 i).1
    obtain ⟨L, hpos, hsize⟩ := exists_free_loop M.toTable (M.start i) W F depth h (W i).length
      (by rw [show h.length = (W i).length + D from X.length_words hi D])
    have hsub : W i <+: L.stem := by
      rw [FreeLoop.stem, List.prefix_iff_eq_take, List.take_take, Nat.min_eq_left hpos]
      exact List.prefix_iff_eq_take.mp (X.prefix_words i D)
    have init : streamPrefix L.ray.stream (W i).length = W i := by
      have e : streamPrefix L.ray.stream L.stem.length = L.stem := prepend_prefix ..
      have htake := congrArg (List.take (W i).length) e
      simpa only [take_streamPrefix, Nat.min_eq_left hsub.length_le,
        ← List.prefix_iff_eq_take.mp hsub] using htake
    refine ⟨L.ray, (Nat.le_of_dvd L.ray.loop_length_pos L.ray.period_dvd).trans
      (L.length_loop ▸ hsize), init,
      fun t => (L.live_pow live (t + 1)).of_prefix (ray_prefix_pow L.ray t),
      fun t j hj => ?_⟩
    have hold := (isHole_iff_safeAgainst.mp (holes D)).2 i j
    rw [X.fixed hj D] at hold
    exact (L.safe_pow hj hold (t + 1)).prefix_host (ray_prefix_pow L.ray t)
  -- Assign an arbitrary period-1 ray to stopped coordinates.
  let dummy : Ray α := ⟨[], [Classical.arbitrary α], by simp⟩
  let Ω i := if hi : i ∈ F then dummy else (data i hi).choose
  have chosen {i} (hi : i ∉ F) : Ω i = (data i hi).choose := dite_eq_right hi
  let Y t := rayTuple W F Ω (fun i => (W i).length + t)
  have initial : Y 0 = W := by
    funext i
    by_cases hi : i ∈ F
    · simp [Y, rayTuple, hi]
    · simpa [Y, rayTuple, hi, chosen hi] using (data i hi).choose_spec.2.1
  let family : SynchronousExtension W F := ⟨Y, initial, fun t =>
    ⟨fun i => if i ∈ F then none else some ((Ω i).stream ((W i).length + t)), fun i => by simp,
      funext fun i => by
        by_cases hi : i ∈ F <;> simp [Y, rayTuple, hi, extend, ← Nat.add_assoc, streamPrefix_succ]⟩⟩
  refine ⟨Ω, fun i => ?_, family.isHole_of_safe hW (fun t i => ?_) (fun t i j hj => ?_)⟩
  · by_cases hi : i ∈ F
    · have hp := Nat.le_of_dvd (Ω i).loop_length_pos (Ω i).period_dvd
      have hd : 0 < D := windowScale_pos _ _
      exact hp.trans (by simpa [Ω, hi, dummy] using (show 1 ≤ D by omega))
    · rw [chosen hi]; exact (data i hi).choose_spec.1
  · by_cases hi : i ∈ F
    · exact (M.eligible_congr (family.fixed hi t)).2 (hW.1 i)
    · have hw : family.words t i = streamPrefix (Ω i).stream ((W i).length + t) := ite_eq_right hi
      have hl := (data i hi).choose_spec.2.2.1 ((W i).length + t)
      rw [← chosen hi, ← hw] at hl
      refine ⟨hl, ?_⟩
      simp only [endState, runPrefix, List.take_length]
      exact M.rejected_of_prefix (family.prefix_words i t) hl
        (by simpa only [endState, runPrefix, List.take_length] using (hW.1 i).2)
  · by_cases hi : i ∈ F
    · rw [family.fixed hi t]; exact (isHole_iff_safeAgainst.mp hW).2 i j
    · simpa only [family, Y, rayTuple, ite_eq_right hi, chosen hi] using
        (data i hi).choose_spec.2.2.2 ((W i).length + t) j hj

end DeciENSSE.Tuple.Holes
