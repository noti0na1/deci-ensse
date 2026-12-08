import DeciENSSE.Tuple.Holes.PeriodicFamily
import DeciENSSE.Tuple.Holes.RayRun
import DeciENSSE.Tuple.Arithmetic.DifferenceConstraints

/-! # Truncating the rays

A *periodic model* (`PeriodicModel`) consists of stopped words `W i` (`i ∈ F`) and rays `Ω i` at
the moving coordinates (`i ∉ F`) such that the stopped words are eligible, every run along a ray
stays alive and eventually enters a rejected state, the stopped words and all finite prefixes of
the rays are safe against every stopped target, and integer *offsets* `v` separate all admitted
comparisons between rays: whenever a host cut `a` of `Ω i` and a target cut `b` of `Ω j` share the
same infinite suffix and carry an admitted state pair, the strict difference constraint
`v i + b - a < v j` holds. The rays produced by `exists_periodic_family` form a periodic model
with the lengths of the original words as offsets (`PeriodicModel.of_synchronous`).

Conversely, every periodic model yields a finite hole whose total length is bounded in terms of
the ray onsets, ray periods, and stopped word lengths (`PeriodicModel.exists_truncation`). The
truncation lengths are constructed from a bounded nonnegative solution of a system of difference
constraints, preventing any admitted comparison between rays with equal infinite suffixes from
fitting into the truncated words. All other comparisons are excluded: comparisons with a stopped
target are safe by hypothesis; an admitted target cut on a ray must lie strictly before the first
rejected cut, hence below `rayHorizon`, making the remaining target suffix too long for any
stopped host and long enough against any ray host to force equal infinite suffixes via
`Ray.stream_suffix_eq_of_prefix_eq`. Self-comparisons (`i = j`) are covered uniformly.

## Main declarations

- `PeriodicModel`: stopped words and rays from which a bounded hole can be truncated.
- `PeriodicModel.of_synchronous`: rays whose synchronized truncations are holes form a periodic
  model.
- `PeriodicModel.rejected_mono`: rejection persists along every ray of a periodic model.
- `PeriodicModel.exists_truncation`: every periodic model yields a hole of bounded total length.
-/

namespace DeciENSSE.Tuple.Holes

open Readers Readers.Table Words Arithmetic Finset

variable {α S : Type} {k : ℕ} {M : StructuralReader α S k}
    {W : Fin k → List α} {F : Finset (Fin k)} {Ω : Fin k → Ray α}

/-- A *periodic model* of a hole: stopped words `W i` (`i ∈ F`) and moving rays `Ω i` (`i ∉ F`)
from which a bounded finite hole can be truncated (`PeriodicModel.exists_truncation`). -/
structure PeriodicModel (M : StructuralReader α S k) (W : Fin k → List α) (F : Finset (Fin k))
    (Ω : Fin k → Ray α) : Prop where
  /-- Every stopped coordinate is eligible. -/
  eligible : ∀ i ∈ F, M.Eligible W i
  /-- Every run along a moving ray stays alive at all cuts. -/
  live : ∀ i ∉ F, ∀ a, rayState M (M.start i) (Ω i) a ≠ M.dead
  /-- Every run along a moving ray eventually reaches a rejected state. -/
  rejected : ∀ i ∉ F, ∃ a, M.rejected (rayState M (M.start i) (Ω i) a) = true
  /-- All stopped words and all finite prefixes of moving rays are safe against every stopped
  target. -/
  safe : ∀ i j, j ∈ F → ∀ n, SafeAgainst M (M.start i) (rayTuple W F Ω (fun _ => n) i)
    (M.start j) (W j)
  /-- Integer offsets `v` separating all admitted comparisons between moving rays with equal
  infinite suffixes via `v i + b - a + 1 ≤ v j`. -/
  offsets : ∃ v : Fin k → ℤ, ∀ i ∉ F, ∀ j ∉ F, ∀ a b,
    M.admitted (rayState M (M.start i) (Ω i) a) (rayState M (M.start j) (Ω j) b) = true →
    (∀ t, (Ω i).stream (a + t) = (Ω j).stream (b + t)) → v i + (b : ℤ) - a + 1 ≤ v j

/-- Rays whose truncations at lengths `|W i| + t` form holes for every `t` constitute a periodic
model, with the lengths `|W i|` as offsets. -/
theorem PeriodicModel.of_synchronous [DecidableEq α] [DecidableEq S]
    (hs : ∀ t, M.IsHole (rayTuple W F Ω (fun i => (W i).length + t))) :
    PeriodicModel M W F Ω := by
  let U t := rayTuple W F Ω (fun i => (W i).length + t)
  have fixed {i} (hi : i ∈ F) (t : ℕ) : U t i = W i := ite_eq_left hi
  have moving {i} (hi : i ∉ F) (t : ℕ) : U t i = streamPrefix (Ω i).stream ((W i).length + t) :=
    ite_eq_right hi
  have cut {i} (hi : i ∉ F) (a t : ℕ) (h : a ≤ (W i).length + t) :
      M.runPrefix (U t) i a = rayState M (M.start i) (Ω i) a := by
    simp only [runPrefix, moving hi, take_streamPrefix, Nat.min_eq_left h, rayState]
  refine ⟨fun i hi => (M.eligible_congr (fixed hi 0)).1 ((hs 0).1 i),
    fun i hi a => cut hi a a (by omega) ▸ ((hs a).1 i).runPrefix_ne a, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨(W i).length, ?_⟩
    have hrej : M.rejected (M.endState (U 0) i) = true := ((hs 0).1 i).2
    simpa [endState, runPrefix, moving hi, rayState] using hrej
  · intro i j hj n
    have safe : SafeAgainst M (M.start i) (U n i) (M.start j) (U n j) :=
      (isHole_iff_safeAgainst.mp (hs n)).2 i j
    rw [fixed hj] at safe
    by_cases hi : i ∈ F
    · simpa [fixed hi, rayTuple, hi] using safe
    · rw [moving hi] at safe
      exact safe.prefix_host
        (by simp only [rayTuple, ite_eq_right hi, streamPrefix_prefix_iff]; simp)
  · refine ⟨fun i => ((W i).length : ℤ), fun i hi j hj a b adm same => ?_⟩
    by_contra! hbad
    let t := a + b
    have ha : a ≤ (W i).length + t := by omega
    have hb : b ≤ (W j).length + t := by omega
    have hp : (U t j).drop b <+: (U t i).drop a := by
      rw [moving hi, moving hj, drop_streamPrefix_prefix_iff _ _ hb ha]
      exact ⟨by omega, fun l _ => (same l).symm⟩
    have hole : M.IsHole (U t) := hs t
    have bad : M.admitted (M.runPrefix (U t) i a) (M.runPrefix (U t) j b) = false :=
      hole.2 i j _ (pair_mem_channel (by rw [moving hi, length_streamPrefix]; exact ha)
        (by rw [moving hj, length_streamPrefix]; exact hb) hp)
    rw [cut hi _ _ ha, cut hj _ _ hb, adm] at bad
    exact Bool.false_ne_true bad.symm

/-- Given integer offsets `v` and a cap `H`, there exist nonnegative offsets `u i ≤ k * H`
preserving every difference `v j - v i` up to `H`: `u i + min H (v j - v i) ≤ u j`. -/
private theorem bounded_offsets (v : Fin k → ℤ) (H : ℕ) : ∃ u : Fin k → ℕ,
    (∀ i, u i ≤ k * H) ∧ ∀ i j, (u i : ℤ) + min (H : ℤ) (v j - v i) ≤ u j := by
  let D : DifferenceSystem (Fin k) := ⟨fun i j => some (min (H : ℤ) (v j - v i))⟩
  have feasible : D.Sat v := by
    rintro i j _ he; cases he; omega
  obtain ⟨u, hsat, hu⟩ := D.exists_sat_nonneg_bounded (D.not_hasPositiveCycle_of_sat feasible)
  have max_le : D.maxNonnegativeWeight ≤ H := by
    apply Finset.sup_le
    intro p _
    have : (min (H : ℤ) (v p.2 - v p.1)).toNat ≤ H := by omega
    exact this
  refine ⟨fun i => (u i).toNat, fun i => ?_, fun i j => ?_⟩
  · have bound := (hu i).2
    simp only [Fintype.card_fin] at bound
    exact (Int.toNat_le.mpr (by exact_mod_cast bound)).trans (Nat.mul_le_mul_left k max_le)
  · simpa only [Int.toNat_of_nonneg (hu i).1, Int.toNat_of_nonneg (hu j).1] using
      hsat i j _ rfl

/-- Along any moving ray of a periodic model, rejection persists to all later cuts. -/
theorem PeriodicModel.rejected_mono (P : PeriodicModel M W F Ω) {i : Fin k} (hi : i ∉ F)
    {a b : ℕ} (hab : a ≤ b) (hr : M.rejected (rayState M (M.start i) (Ω i) a) = true) :
    M.rejected (rayState M (M.start i) (Ω i) b) = true :=
  M.rejected_of_prefix ((streamPrefix_prefix_iff ..).mpr ⟨hab, fun _ _ => rfl⟩)
    (fun r _ => by simpa only [take_streamPrefix, rayState] using P.live i hi _) hr

/-- A periodic model whose moving rays have onsets at most `A` and periods at most `D`, and whose
stopped words have length at most `f`, yields a hole of total length at most
`k * (k * H + H + A + 2 * D + f)`, where `H = A + N * D + 1` and `N = |S|`. -/
theorem PeriodicModel.exists_truncation [DecidableEq α] [DecidableEq S] [Fintype S]
    (P : PeriodicModel M W F Ω) {A D f : ℕ} (onset : ∀ i ∉ F, (Ω i).onset ≤ A)
    (period : ∀ i ∉ F, (Ω i).period ≤ D) (finite : ∀ i ∈ F, (W i).length ≤ f) :
    ∃ U, M.IsHole U ∧ totalLength U ≤
      k * (k * (A + Fintype.card S * D + 1) + (A + Fintype.card S * D + 1) + A + 2 * D + f) := by
  -- Every run along a moving ray is rejected from cut `H - 1` onward.
  let H := A + Fintype.card S * D + 1
  have rejected (i : Fin k) (hi : i ∉ F) :
      M.rejected (rayState M (M.start i) (Ω i) (H - 1)) = true := by
    obtain ⟨a, hr⟩ := P.rejected i hi
    obtain ⟨b, _, hb, he, _⟩ := exists_cut_below_rayHorizon (M := M) (M.start i) (Ω i) a
    have hh := Nat.add_le_add (onset i hi) (Nat.mul_le_mul_left (Fintype.card S) (period i hi))
    exact P.rejected_mono hi (by simp only [rayHorizon] at hb; omega) (he ▸ hr)
  -- Choose truncation lengths `L i` from bounded nonnegative solutions of the offset system.
  obtain ⟨v, hv⟩ := P.offsets
  obtain ⟨u, ub, diff⟩ := bounded_offsets v H
  let L i := u i + H + A + 2 * D + f
  let U := rayTuple W F Ω L
  have eligible (i : Fin k) : M.Eligible U i := by
    by_cases hi : i ∈ F
    · exact (M.eligible_congr (ite_eq_left hi : U i = W i)).2 (P.eligible i hi)
    · have hw : U i = streamPrefix (Ω i).stream (L i) := ite_eq_right hi
      refine ⟨fun a _ => ?_, ?_⟩
      · simpa only [runPrefix, hw, take_streamPrefix, rayState] using P.live i hi _
      · simpa only [endState, runPrefix, List.take_length, hw, rayState] using
          P.rejected_mono hi (show H - 1 ≤ L i by dsimp only [L]; omega) (rejected i hi)
  refine ⟨U, isHole_iff_safeAgainst.mpr ⟨eligible, fun i j => safeAgainst_iff_cuts.mpr ?_⟩, ?_⟩
  · intro a ha b hb pref
    by_cases hj : j ∈ F
    -- Case 1: stopped target, safe by hypothesis.
    · have hUi : U i = rayTuple W F Ω (fun _ => L i) i := rfl
      have hUj : U j = W j := ite_eq_left hj
      rw [hUi, hUj]
      exact safeAgainst_iff_cuts.mp (P.safe i j hj (L i)) a (hUi ▸ ha) b (hUj ▸ hb)
        (hUi ▸ hUj ▸ pref)
    -- Case 2: moving target; any admitted target cut lies strictly below `H`.
    · by_contra! adm
      have hjw : U j = streamPrefix (Ω j).stream (L j) := ite_eq_right hj
      have hbL : b ≤ L j := by simpa only [hjw, length_streamPrefix] using hb
      have hbH : b < H := by
        by_contra! hge
        obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
        have prev := P.rejected_mono hj (show H - 1 ≤ d by omega) (rejected j hj)
        have hr : M.rejected (M.runPrefix U j d) = true := by
          simpa only [runPrefix, hjw, take_streamPrefix, Nat.min_eq_left (by omega : d ≤ L j),
            rayState] using prev
        have hdlt : d < (U j).length := by rw [hjw, length_streamPrefix]; omega
        have alive := (eligible j).runPrefix_ne (d + 1)
        rw [runPrefix_succ U j hdlt] at alive
        have hstep : runFrom M.step (M.start j) ((U j).take (d + 1)) =
            M.step (M.runPrefix U j d) ((U j)[d]) := runPrefix_succ U j hdlt
        rw [hstep, M.not_admitted_step_of_rejected _ _ _ hr alive] at adm
        exact adm rfl
      rw [hjw] at pref
      by_cases hi : i ∈ F
      -- Subcase 2a: a stopped host is too short to accommodate the remaining target suffix.
      · have hf := finite i hi
        have plen := pref.length_le
        simp only [List.length_drop, length_streamPrefix, U, rayTuple, ite_eq_left hi, L] at plen
        omega
      -- Subcase 2b: two moving rays; overlap forces identical infinite suffixes, excluded by `v`.
      · have hiw : U i = streamPrefix (Ω i).stream (L i) := ite_eq_right hi
        have haL : a ≤ L i := by simpa only [hiw, length_streamPrefix] using ha
        rw [hiw, drop_streamPrefix_prefix_iff _ _ hbL haL] at pref
        have same : ∀ t, (Ω i).stream (a + t) = (Ω j).stream (b + t) := by
          apply Ray.stream_suffix_eq_of_prefix_eq
          intro t ht
          have oi := onset i hi; have oj := onset j hj
          have di := period i hi; have dj := period j hj
          exact (pref.2 t (by dsimp only [L]; omega)).symm
        have hadm : M.admitted (rayState M (M.start i) (Ω i) a)
            (rayState M (M.start j) (Ω j) b) = true := by
          simpa only [hiw, hjw, take_streamPrefix, Nat.min_eq_left haL,
            Nat.min_eq_left hbL, rayState, Bool.not_eq_false] using adm
        have bound := hv i hi j hj a b hadm same
        have weight := diff i j
        have relative := pref.1
        dsimp only [L] at relative
        omega
  · calc
      totalLength U ≤ ∑ _i : Fin k, (k * H + H + A + 2 * D + f) := by
        apply sum_le_sum; intro i _
        by_cases hi : i ∈ F
        · have hUi : U i = W i := ite_eq_left hi
          rw [hUi]; have := finite i hi; omega
        · simp only [U, rayTuple, ite_eq_right hi, length_streamPrefix, L]
          have := ub i; omega
      _ = _ := by simp [H]

end DeciENSSE.Tuple.Holes
