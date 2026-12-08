import DeciENSSE.Core.Words.NonMortal

/-! # Periods, ray survivors, and decidability of state kinds

Least periods govern which comparisons survive a ray: a non-aligned comparison survives only its
periodic overhang stream, so a finite window detects whether a ray breaks it
(`isRay_breaking_prefix`), and no non-aligned comparison survives an aperiodic stream. Because safe
reachability and safe cycles admit witnesses bounded by `|SA|`, branching and thin states are
decidable by finite search. Least periods (`LeastStreamPeriod`, `period_of_suffix`,
`leastPeriod_suffix`, `leastPeriod_dvd_iff`) are re-exported from `DeciENSSE.Tuple.Words`.

## Main declarations

- `leastPeriod_suffix_eq_iff`, `leastPeriod_exists`: suffix equality modulo least period and
  existence of least periods.
- `TwoWordInstance.isRay_breaking_prefix`: a bounded finite prefix of a ray breaks any non-surviving
  comparison.
- `TwoWordInstance.aperiodic_survivorFree`, `TwoWordInstance.aperiodic_selfSurvivorFree`:
  aperiodic continuations are survivor-free for pre-holes.
- `TwoWordInstance.branchingDecidable`, `TwoWordInstance.thinDecidable`: decidability of branching
  and thin states.
-/

namespace DeciENSSE.Core.Words

export DeciENSSE.Tuple.Words (LeastStreamPeriod period_of_suffix leastPeriod_suffix
  leastPeriod_dvd_iff)

variable {α : Type*}

/-! ## Prefix cancellation and least periods -/

/-- Cancel a shorter finite prefix from an equality of prepended streams. -/
theorem prepend_factor {x y : Word α} {ξ : ℕ → α} (hl : y.length ≤ x.length)
    (he : prepend x ξ = prepend y ξ) :
    ∃ r, x = y ++ r ∧ prepend r ξ = ξ := by
  have hx : IsStreamPrefix x (prepend x ξ) := prepend_prefix x ξ
  have hy : IsStreamPrefix y (prepend x ξ) := by
    rw [he]
    exact prepend_prefix y ξ
  obtain ⟨r, hr⟩ := streamPrefix_compare hy hx hl
  refine ⟨r, hr.symm, ?_⟩
  rw [← hr, prepend_assoc] at he
  exact prepend_injective y he

/-- Two suffixes of a stream with least period `p` coincide if and only if their starting indices
are congruent modulo `p`. -/
theorem leastPeriod_suffix_eq_iff {ξ : ℕ → α} {p : ℕ} (hp : LeastStreamPeriod ξ p)
    (i j : ℕ) : (fun n => ξ (i + n)) = (fun n => ξ (j + n)) ↔ i % p = j % p := by
  constructor
  · intro he
    wlog hij : i ≤ j generalizing i j
    · exact (this j i he.symm (by omega)).symm
    by_cases hij' : i = j
    · simp [hij']
    · have hper : StreamPeriod (fun n => ξ (i + n)) (j - i) := by
        intro n
        change ξ (i + (n + (j - i))) = ξ (i + n)
        rw [show i + (n + (j - i)) = j + n by omega]
        exact (congrFun he n).symm
      have hd := (leastPeriod_dvd_iff (leastPeriod_suffix hp i)).mp hper
      have hj : j = i + (j - i) := by omega
      rw [hj, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod]
  · intro he
    funext n
    rw [streamPeriod_mod hp.2.1 (i + n), streamPeriod_mod hp.2.1 (j + n)]
    congr 1
    simp [Nat.add_mod, he]

/-- Every stream admitting a positive period admits a least positive period. -/
theorem leastPeriod_exists {ξ : ℕ → α} (h : ∃ p, 0 < p ∧ StreamPeriod ξ p) :
    ∃ p, LeastStreamPeriod ξ p := by
  classical
  exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2,
    fun q hq hp => Nat.find_min' h ⟨hq, hp⟩⟩

namespace TwoWordInstance

variable {SA SB SA' SB' : Type*} [Fintype SA] [Fintype SB]
  [Fintype SA'] [Fintype SB'] [DecidableEq SA] [DecidableEq SB]
  [DecidableEq SA'] [DecidableEq SB']
variable (I : TwoWordInstance α SA SB SA' SB')

/-! ## Ray breaking prefixes and aperiodic continuations -/

/-- For cuts with nonnegative offset, a cross comparison survives `ξ` if and only if the two
prepended streams `u.drop s · ξ` and `t.drop e · ξ` coincide. -/
theorem survives_iff_prepend_eq {u t : Word α} {s e : ℕ} (hs : s ≤ u.length)
    (he : e ≤ t.length) (hl : t.length - e ≤ u.length - s) (ξ : ℕ → α) :
    (Cross u t s e ∧ Survives u t s e ξ) ↔
      prepend (u.drop s) ξ = prepend (t.drop e) ξ := by
  constructor
  · rintro ⟨hc, hsurv⟩
    rw [cross_factor hc, prepend_assoc]
    by_cases ho : overhang u t s e = []
    · simp [ho]
    · have hn : ¬ Aligned u t s e := fun h => ho ((cross_aligned_iff hc).mp h)
      have hξ := (survives_iff_periodic hc hn ξ).mp hsurv
      rw [hξ, periodicStream_fixed]
  · intro hh
    obtain ⟨r, hr, hfix⟩ := prepend_factor (by simpa using hl) hh
    have hc : Cross u t s e := ⟨hs, he, ⟨r, hr.symm⟩⟩
    refine ⟨hc, ?_⟩
    have hor : overhang u t s e = r := by
      unfold overhang
      rw [hr]
      simp
    by_cases hn : r = []
    · apply aligned_survives ((cross_aligned_iff hc).mpr (hor.trans hn))
    · have ha : ¬ Aligned u t s e := fun ha =>
        hn (hor.symm.trans ((cross_aligned_iff hc).mp ha))
      exact (survives_iff_periodic hc ha ξ).mpr ((prepend_fixed_iff _).mp (hor ▸ hfix))

/-- A finite window of length `|α₀| + |l| + offset - 1` detects when a ray `α₀ l^ω` breaks a
cross comparison. -/
theorem isRay_breaking_prefix {u t : Word α} {s e : ℕ} (hc : Cross u t s e)
    (α₀ l : Word α) (hl : l ≠ [])
    (hn : ¬ Survives u t s e (prepend α₀ (periodicStream l hl))) :
    ¬ Keeps u t s e (streamPrefix (prepend α₀ (periodicStream l hl))
      (α₀.length + l.length + offset u t s e - 1)) := by
  have ha : ¬ Aligned u t s e := fun h => hn (aligned_survives h _)
  have ho := overhang_ne_nil hc ha
  intro hk
  have hp := (periodic_prefix_iff ho).mp hk
  have heq : prepend α₀ (periodicStream l hl) = periodicStream (overhang u t s e) ho := by
    apply ultimately_periodic_agreement (a := α₀.length) (b := 0)
      (List.length_pos_iff.mpr hl) (List.length_pos_iff.mpr ho)
      (by simpa [prepend] using periodicStream_period l hl)
      (by simpa using periodicStream_period (overhang u t s e) ho)
    intro i hi
    have hh := streamPrefix_iff.mp hp i (by simp [overhang_length] at hi ⊢; exact hi)
    simpa only [streamPrefix, List.getElem_ofFn] using hh
  exact hn ((survives_iff_periodic hc ha _).mpr heq)

/-- A non-aligned comparison cannot survive an aperiodic continuation, because survival would force
the continuation to be purely periodic. -/
theorem not_survives_of_aperiodic {u t : Word α} {s e : ℕ} (hc : Cross u t s e)
    (ha : ¬ Aligned u t s e) {ξ : ℕ → α} (hn : ¬ ∃ p, 0 < p ∧ StreamPeriod ξ p) :
    ¬ Survives u t s e ξ := by
  intro hsurv
  have ho := overhang_ne_nil hc ha
  have hξ := (survives_iff_periodic hc ha ξ).mp hsurv
  exact hn ⟨(overhang u t s e).length, List.length_pos_iff.mpr ho,
    hξ ▸ periodicStream_period (overhang u t s e) ho⟩

/-- Every aperiodic continuation is survivor-free for a pre-hole. -/
theorem aperiodic_survivorFree {u t : Word α} (hp : I.IsPreHole u t) {ξ : ℕ → α}
    (hn : ¬ ∃ p, 0 < p ∧ StreamPeriod ξ p) : I.SurvivorFree u t ξ :=
  fun s e he => not_survives_of_aperiodic he.cross
    (fun ha => hp.noAlignedEvent s he.cross.left_le e he.cross.right_le ⟨he, ha⟩) hn

/-- No self-event survives an aperiodic continuation. -/
theorem aperiodic_selfSurvivorFree {t : Word α} {ξ : ℕ → α}
    (hn : ¬ ∃ p, 0 < p ∧ StreamPeriod ξ p) : I.SelfSurvivorFree t ξ :=
  fun _ _ he => not_survives_of_aperiodic he.cross (I.selfEvent_not_aligned he) hn

/-! ## Decidability of branching and thin states -/

section Decidability

variable [Fintype α] [DecidableEq α]

/-- Safe reachability is decidable by searching words of length at most `|SA|`. -/
def safeReachableDecidable (q r : SA) : Decidable (I.SafeReachable q r) := by
  letI : Decidable (∃ w : Word α, w ∈ wordsUpTo (Fintype.card SA) ∧
      I.SafeFrom q w ∧ I.A.runFrom q w = r) :=
    Finset.decidableExistsAndFinset (s := wordsUpTo (Fintype.card SA))
      (p := fun w : Word α => I.SafeFrom q w ∧ I.A.runFrom q w = r)
  exact decidable_of_iff
    (∃ w : Word α, w ∈ wordsUpTo (Fintype.card SA) ∧ I.SafeFrom q w ∧ I.A.runFrom q w = r)
    ⟨fun ⟨w, _, hw, he⟩ => ⟨w, hw, he⟩, fun hr => by
      obtain ⟨w, hw, he, hl⟩ := I.exists_short_safeReachable hr
      exact ⟨w, (mem_wordsUpTo _ _).mpr (by omega), hw, he⟩⟩

/-- Existence of a nonempty safe cycle is decidable by searching words of length at most `|SA|`. -/
def cyclicDecidable (q : SA) : Decidable (I.Cyclic q) := by
  letI : Decidable (∃ w : Word α, w ∈ wordsUpTo (Fintype.card SA) ∧
      w ≠ [] ∧ I.SafeFrom q w ∧ I.A.runFrom q w = q) :=
    Finset.decidableExistsAndFinset (s := wordsUpTo (Fintype.card SA))
      (p := fun w : Word α => w ≠ [] ∧ I.SafeFrom q w ∧ I.A.runFrom q w = q)
  exact decidable_of_iff
    (∃ w : Word α, w ∈ wordsUpTo (Fintype.card SA) ∧
      w ≠ [] ∧ I.SafeFrom q w ∧ I.A.runFrom q w = q)
    ⟨fun ⟨w, _, hn, hw, he⟩ => ⟨w, hn, hw, he⟩, fun hc => by
      obtain ⟨w, hn, hw, he, hl⟩ := I.exists_short_cycle hc
      exact ⟨w, (mem_wordsUpTo _ _).mpr hl, hn, hw, he⟩⟩

/-- Branching states are decidable via finite safe-reachability and cycle tests. -/
def branchingDecidable (q : SA) : Decidable (I.Branching q) :=
  letI := I.safeReachableDecidable q
  letI := I.cyclicDecidable
  inferInstanceAs
    (Decidable (q ∉ I.bad ∧ ∃ r, I.SafeReachable q r ∧ I.Cyclic r ∧
      ∃ a b : α, a ≠ b ∧ I.A.step r a ∉ I.bad ∧ I.A.step r b ∉ I.bad))

/-- Thin states are decidable from mortality and branching. -/
def thinDecidable (q : SA) : Decidable (I.Thin q) :=
  letI := I.branchingDecidable q
  inferInstanceAs (Decidable (q ∉ I.bad ∧ ¬ I.Mortal q ∧ ¬ I.Branching q))

end Decidability

end TwoWordInstance

end DeciENSSE.Core.Words
