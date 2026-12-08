import DeciENSSE.Tuple.Holes.BufferedWords
import DeciENSSE.Tuple.Holes.RayRun

/-! # Safety against stopped words after shortening

After shortening, no comparison against a stopped target may carry an admitted state pair. For
finite hosts this property transfers directly through the refinement of marked tuples
(`safe_buffered`), since every comparison in the shortened marked tuple lifts to a comparison in
the original marked tuple with the same states. Eligibility of stopped coordinates likewise
transfers through the refinement (`eligible_of_refines`).

Each moving ray is infinite, whereas trie descent shortens only a finite prefix ending with the
periodic buffer. The depth bound ensures that no comparison with a stopped target extends past the
buffer. Specifically, if the stopped depth is at most `C`, no stopped word admits a suffix of
length `(C + 1) * p` with period `p`, as its trailing multiples of `p` would contribute `C + 1`
distinct lengths to `Holes.restLengths` (`not_periodic_suffix`). Any comparison at a host cut of a
ray shifts back to an equivalent cut below `onset + N * period` (`exists_cut_below_rayHorizon`). If
the target suffix extended beyond the buffer from that cut, its last `(C + 1) * period` letters
would lie inside the periodic part of the ray, giving the stopped target a periodic suffix of
forbidden length (`safe_after_buffer`).

## Main declarations

- `eligible_of_refines`, `safe_buffered`: transfer of eligibility and safety through marked-tuple
  refinement.
- `not_periodic_suffix`: stopped words of bounded depth admit no long periodic suffix.
- `safe_after_buffer`: safety of a buffered ray prefix extends to all finite prefixes of the ray.
-/

namespace DeciENSSE.Tuple.Holes.BufferedWords

open Readers Readers.Table MarkedWords Trie Words Finset

variable {α S : Type} {k : ℕ} [DecidableEq α] [DecidableEq S]
variable {M : StructuralReader α S k} {F : Finset (Fin k)} {W V X Y : Fin k → List α}

private def host (W : Fin k → List α) (F : Finset (Fin k)) (X : Fin k → List α) (i : Fin k) :
    List α :=
  if i ∈ F then W i else X i

omit [DecidableEq α] in
private theorem tuple_mark (W : Fin k → List α) (F : Finset (Fin k)) (X : Fin k → List α)
    (i : Fin k) :
    tuple W F X i = mark (host W F X i) (decide (i ∉ F)) := by
  by_cases hi : i ∈ F <;> simp [tuple, host, hi]

omit [DecidableEq α] [DecidableEq S] in
private theorem marked_state (T : Table α S k) (W X : Fin k → List α) (F : Finset (Fin k))
    (i : Fin k) (a : ℕ) :
    (MarkedWords.table T).runPrefix (tuple W F X) i a = T.runPrefix (host W F X) i a := by
  simp only [runPrefix, tuple_mark]
  exact run_take_mark T _ _ _ _

omit [DecidableEq α] [DecidableEq S] in
/-- Every stopped coordinate that is eligible in the original tuple remains eligible after a
marked-tuple refinement. -/
theorem eligible_of_refines
    (ref : Refines (MarkedWords.table M.toTable) (tuple V F Y) (tuple W F X))
    {i : Fin k} (hi : i ∈ F) (h : M.Eligible W i) : M.Eligible V i := by
  have eqstate (U Z : Fin k → List α) (a : ℕ) :
      (MarkedWords.table M.toTable).runPrefix (tuple U F Z) i a = M.runPrefix U i a := by
    simpa only [runPrefix, host, ite_eq_left hi] using marked_state M.toTable U Z F i a
  have size (U Z : Fin k → List α) : (tuple U F Z i).length = (U i).length := by simp [tuple, hi]
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨b, _, he⟩ := ref.visit i a (by rwa [size])
    rw [eqstate, eqstate] at he
    exact he ▸ h.runPrefix_ne b
  · have he : M.endState V i = M.endState W i := by
      simpa only [endState, size, eqstate] using ref.endpoint i
    rw [he]
    exact h.2

/-- Safety against a stopped target transfers through a marked-tuple refinement: if the original
host word (`W i` for `i ∈ F`, or `X i` for `i ∉ F`) is safe against `W j` (`j ∈ F`), then the
shortened host word (`V i` or `Y i`) is safe against `V j`. -/
theorem safe_buffered (ref : Refines (MarkedWords.table M.toTable) (tuple V F Y) (tuple W F X))
    (i j : Fin k) (hj : j ∈ F)
    (hold : SafeAgainst M (M.start i) (if i ∈ F then W i else X i) (M.start j) (W j)) :
    SafeAgainst M (M.start i) (if i ∈ F then V i else Y i) (M.start j) (V j) := by
  show SafeAgainst M (M.start i) (host V F Y i) (M.start j) (V j)
  apply safeAgainst_iff_cuts.mpr
  intro a ha b hb pref
  let R := MarkedWords.table M.toTable
  have ha' : a ≤ (tuple V F Y i).length := by rw [tuple_mark, mark]; simp; omega
  have hb' : b ≤ (tuple V F Y j).length := by simpa [tuple, hj] using hb
  have hp : (tuple V F Y j).drop b <+: (tuple V F Y i).drop a := by
    rw [tuple_mark V F Y i, drop_mark _ ha]
    simp only [tuple, ite_eq_left hj, mark_false, ← List.map_drop, map_prefix_mark_iff]
    exact pref
  obtain ⟨a', _, b', _, hp', he⟩ := mem_channel.mp (ref.channel_subset i j
    (pair_mem_channel (T := R) ha' hb' hp))
  have oldpref := hp'.filterMap id
  simp only [tuple_mark, decode_drop, host, ite_eq_left hj] at oldpref
  have old := hold _ _ _ _ (List.take_append_drop a' _).symm (List.take_append_drop b' _).symm
    oldpref
  have eqadm : M.admitted (R.runPrefix (tuple V F Y) i a) (R.runPrefix (tuple V F Y) j b) =
      M.admitted (R.runPrefix (tuple W F X) i a') (R.runPrefix (tuple W F X) j b') :=
    congrArg (fun ps : S × S => M.admitted ps.1 ps.2) he
  simp only [R, marked_state] at eqadm
  simp only [runPrefix, host, ite_eq_left hj] at eqadm
  exact eqadm.trans old

/-- If the stopped words have depth at most `C` and `0 < p`, no stopped word admits a suffix of
length `(C + 1) * p` having period `p`, since its trailing multiples of `p` would produce `C + 1`
distinct lengths in `Holes.restLengths`. -/
theorem not_periodic_suffix {C : ℕ} (depth : ∀ x, (restLengths W F x).card ≤ C)
    {j : Fin k} (hj : j ∈ F) {ξ : ℕ → α} {p : ℕ} (hp : 0 < p) (per : StreamPeriod ξ p) :
    ¬ streamPrefix ξ ((C + 1) * p) <:+ W j := by
  intro hs
  let x := streamPrefix ξ ((C + 1) * p)
  have incl : ((range (C + 1)).image (fun a => (a + 1) * p)) ⊆ restLengths W F x := by
    rintro d hd
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
    have hc : a ≤ C := Nat.lt_succ_iff.mp (mem_range.mp ha)
    have hl := Nat.mul_le_mul_right p (Nat.succ_le_succ hc)
    have suf : streamPrefix ξ ((a + 1) * p) <:+ x := by
      apply (streamPrefix_suffix_iff ..).mpr
      refine ⟨hl, fun t _ => ?_⟩
      have eqn : (C + 1) * p - (a + 1) * p = (C - a) * p := by
        rw [← Nat.sub_mul, Nat.add_sub_add_right]
      rw [eqn, Nat.add_comm]
      have hper : PeriodicFrom ξ 0 p := by simpa [PeriodicFrom] using per
      simpa only [Nat.zero_add] using (hper.add_mul t (C - a)).symm
    refine mem_filter.mpr ⟨mem_range.mpr (by simpa [x] using Nat.lt_succ_of_le hl),
      Nat.mul_pos (by omega) hp, j, hj, ?_⟩
    simpa [x, Nat.min_eq_left hl] using suf.trans hs
  have count : ((range (C + 1)).image (fun a => (a + 1) * p)).card = C + 1 := by
    rw [card_image_of_injective _ (fun a b hab => by simpa [Nat.ne_of_gt hp] using hab), card_range]
  have := (card_le_card incl).trans (depth x)
  omega

omit [DecidableEq S] in
/-- Suppose `r` has no suffix of length `(C + 1) * Ω.period` with period `Ω.period`, and
`B ≥ (N + C + 1) * Ω.period` where `N = |S|`. If the prefix of `Ω` of length `Ω.onset + B` is safe
against `r`, then every finite prefix of `Ω` is safe against `r`. -/
theorem safe_after_buffer [Fintype S] {Ω : Ray α} {r : List α} {p q : S} {C B : ℕ}
    (room : Fintype.card S * Ω.period + (C + 1) * Ω.period ≤ B)
    (guard : ∀ ξ : ℕ → α, StreamPeriod ξ Ω.period → ¬ streamPrefix ξ ((C + 1) * Ω.period) <:+ r)
    (safe : SafeAgainst M p (streamPrefix Ω.stream (Ω.onset + B)) q r) (n : ℕ) :
    SafeAgainst M p (streamPrefix Ω.stream n) q r := by
  rw [safeAgainst_iff_cuts] at safe ⊢
  intro a ha b hb pref
  simp only [length_streamPrefix] at ha
  set s := r.drop b
  let g := (C + 1) * Ω.period
  have es : s = streamPrefix (fun t => Ω.stream (a + t)) s.length := by
    rw [drop_streamPrefix _ ha] at pref
    have hl := pref.length_le
    simp only [length_streamPrefix] at hl
    simpa only [take_streamPrefix, Nat.min_eq_left hl] using List.prefix_iff_eq_take.mp pref
  obtain ⟨a', _, early, state, same⟩ := exists_cut_below_rayHorizon (M := M) p Ω a
  simp only [rayHorizon] at early
  have es' : s = streamPrefix (fun t => Ω.stream (a' + t)) s.length := by rw [funext same]; exact es
  have fits : a' + s.length ≤ Ω.onset + B := by
    by_contra! far
    have hg : g ≤ s.length := by omega
    let offset := a' + (s.length - g)
    have after : Ω.onset ≤ offset := by omega
    have per : StreamPeriod (fun t => Ω.stream (offset + t)) Ω.period :=
      Ω.periodicFrom_period.mono after
    apply guard _ per
    have hsuf : streamPrefix (fun t => Ω.stream (offset + t)) g <:+ s := by
      rw [es']
      exact (streamPrefix_suffix_iff ..).mpr ⟨hg, fun t _ => by congr 1; omega⟩
    exact hsuf.trans (List.drop_suffix b r)
  have cut : a' ≤ Ω.onset + B := by omega
  have hp : s <+: (streamPrefix Ω.stream (Ω.onset + B)).drop a' := by
    rw [drop_streamPrefix _ cut, List.prefix_iff_eq_take, take_streamPrefix,
      Nat.min_eq_left (by omega)]
    exact es'
  have hsafe := safe a' (by simpa using cut) b hb hp
  simp only [rayState] at state
  simpa only [take_streamPrefix, Nat.min_eq_left cut, Nat.min_eq_left ha, ← state] using hsafe

end DeciENSSE.Tuple.Holes.BufferedWords
