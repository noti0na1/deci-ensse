import Mathlib.Tactic.Linarith
import DeciENSSE.Core.Words.NonMortalLasso

/-! # Periodic splits and surviving comparisons

A finite word followed by a purely periodic stream `ξ` splits uniquely into an aperiodic prefix
and a maximal periodic tail (`PeriodicSplit`). Equal infinite suffixes characterize the
comparisons that survive `ξ`, turning survivor-freeness into an admittance test on cut pairs with
equal infinite suffixes (`TwoWordInstance.survivorFree_iff_suffix_admit`).

## Main declarations

- `PeriodicSplit`, `periodicSplit_exists`: split of a word into its aperiodic prefix and maximal
  periodic tail.
- `PeriodicSplit.prefix_length_eq`, `PeriodicSplit.suffix_eq_iff`: characterization of cuts with
  equal infinite suffixes.
- `TwoWordInstance.isRay_leastPeriod_le`: the least period of a ray is at most `|SA|`.
- `TwoWordInstance.survivorFree_iff_suffix_admit`: survivor-freeness as an admittance test on
  suffix-equal cuts.
-/

namespace DeciENSSE.Core.Words

variable {α : Type*}

/-! ## Periodic extensions and shifts -/

/-- Prepending `w` fixes `ξ` if and only if `w` is a prefix of `ξ` whose length is a period of `ξ`
(including `w = []`). -/
theorem prepend_fixed_iff_prefix_period {ξ : ℕ → α} (w : Word α) :
    prepend w ξ = ξ ↔ IsStreamPrefix w ξ ∧ StreamPeriod ξ w.length := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rw [IsStreamPrefix, ← h, prepend_prefix]
    · intro i
      have hh := congrFun h (i + w.length)
      simpa [prepend] using hh.symm
  · rintro ⟨hw, hp⟩
    funext i
    by_cases hi : i < w.length
    · simpa [prepend, hi] using streamPrefix_iff.mp hw i hi
    · have hh := hp (i - w.length)
      simpa [prepend, hi, Nat.sub_add_cancel (by omega : w.length ≤ i)] using hh.symm

/-- Shifting a prepended stream within its finite prefix drops that prefix from the word. -/
theorem prepend_shift (w : Word α) (ξ : ℕ → α) {n : ℕ} (hn : n ≤ w.length) :
    (fun i => prepend w ξ (n + i)) = prepend (w.drop n) ξ := by
  funext i
  by_cases hi : n + i < w.length
  · simp [prepend, hi, show i < w.length - n by omega, List.getElem_drop]
  · simp [prepend, hi, show ¬ i < w.length - n by omega,
      show n + i - w.length = i - (w.length - n) by omega]

/-- Shifting a purely periodic stream is injective. -/
theorem periodic_shift_injective {ξ η : ℕ → α} {p : ℕ} (hp : 0 < p)
    (hξ : StreamPeriod ξ p) (hη : StreamPeriod η p) (n : ℕ)
    (he : (fun i => ξ (n + i)) = (fun i => η (n + i))) : ξ = η := by
  funext i
  have hlarge : n ≤ i + n * p := by nlinarith
  have hh := congrFun he (i + n * p - n)
  simp only [Nat.add_sub_of_le hlarge] at hh
  rw [streamPeriod_mod hξ, streamPeriod_mod hη] at hh
  simpa only [Nat.add_mul_mod_self_right, ← streamPeriod_mod hξ,
    ← streamPeriod_mod hη] using hh

/-- A `p`-periodic finite extension of `ξ` inherits the least period `p` of `ξ`. -/
theorem leastPeriod_prepend {ξ : ℕ → α} {p : ℕ}
    (hp : LeastStreamPeriod ξ p) {w : Word α}
    (hw : StreamPeriod (prepend w ξ) p) : LeastStreamPeriod (prepend w ξ) p := by
  refine ⟨hp.1, hw, ?_⟩
  intro q hq hper
  apply hp.2.2 q hq
  simpa [prepend] using streamPeriod_shift hper w.length

/-- Two `p`-periodic tails `prepend u ξ` and `prepend t ξ` coincide if and only if their lengths
are congruent modulo the least period `p`. -/
theorem periodic_ends_eq_iff {ξ : ℕ → α} {p : ℕ}
    (hp : LeastStreamPeriod ξ p) {u t : Word α}
    (hu : StreamPeriod (prepend u ξ) p) (ht : StreamPeriod (prepend t ξ) p) :
    prepend u ξ = prepend t ξ ↔ u.length % p = t.length % p := by
  constructor
  · intro he
    apply (leastPeriod_suffix_eq_iff (leastPeriod_prepend hp hu) u.length t.length).mp
    have hx : (fun i => prepend u ξ (u.length + i)) = ξ := by
      funext i
      simp [prepend]
    have hy : (fun i => prepend u ξ (t.length + i)) = ξ := by
      rw [he]
      funext i
      simp [prepend]
    exact hx.trans hy.symm
  · intro he
    apply periodic_shift_injective hp.1 hu ht (u.length + t.length)
    have hh := (leastPeriod_suffix_eq_iff hp t.length u.length).mpr he.symm
    funext i
    have hi := congrFun hh i
    simpa [prepend, show ¬ u.length + t.length + i < u.length by omega,
      show ¬ u.length + t.length + i < t.length by omega,
      show u.length + t.length + i - u.length = t.length + i by omega,
      show u.length + t.length + i - t.length = u.length + i by omega] using hi

/-- Prepended streams with equal-length finite prefixes coincide if and only if both their finite
prefixes and their infinite tails coincide. -/
theorem prepend_eq_iff_of_length_eq {u t : Word α} (hlen : u.length = t.length)
    (ξ η : ℕ → α) :
    prepend u ξ = prepend t η ↔ u = t ∧ ξ = η := by
  constructor
  · intro h
    have hw := congrArg (fun f => streamPrefix f u.length) h
    rw [prepend_prefix, hlen, prepend_prefix] at hw
    subst t
    exact ⟨rfl, prepend_injective u h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-! ## Maximal periodic tail decomposition -/

/-- A cut `r` splitting `w` into its aperiodic prefix `w.take r` and maximal `p`-periodic tail
`w.drop r` relative to `ξ`. -/
structure PeriodicSplit (ξ : ℕ → α) (p : ℕ) (w : Word α) (r : ℕ) : Prop where
  le_length : r ≤ w.length
  periodic : StreamPeriod (prepend (w.drop r) ξ) p
  minimal : ∀ s < r, ¬ StreamPeriod (prepend (w.drop s) ξ) p

/-- Every word admits a split into an aperiodic prefix and a maximal `p`-periodic tail. -/
theorem periodicSplit_exists {ξ : ℕ → α} {p : ℕ}
    (hp : StreamPeriod ξ p) (w : Word α) : ∃ r, PeriodicSplit ξ p w r := by
  classical
  have h : ∃ r, StreamPeriod (prepend (w.drop r) ξ) p := ⟨w.length, by simpa using hp⟩
  exact ⟨Nat.find h, Nat.find_min' h (by simpa using hp), Nat.find_spec h,
    fun s hs => Nat.find_min h hs⟩

namespace PeriodicSplit

variable {ξ : ℕ → α} {p : ℕ} {w : Word α} {r : ℕ}

/-- A cut has a `p`-periodic infinite suffix if and only if it lies in the periodic tail. -/
theorem periodic_iff (h : PeriodicSplit ξ p w r) {s : ℕ} (hs : s ≤ w.length) :
    StreamPeriod (prepend (w.drop s) ξ) p ↔ r ≤ s := by
  constructor
  · intro hp
    by_contra hn
    exact h.minimal s (by omega) hp
  · intro hrs
    have hh := streamPeriod_shift h.periodic (s - r)
    rw [prepend_shift _ _ (by simp; omega), List.drop_drop, Nat.add_sub_of_le hrs] at hh
    exact hh

/-- Cuts with equal infinite suffixes have the same number of remaining letters in their aperiodic
prefixes (in particular, a periodic-tail cut cannot match an aperiodic-prefix cut). -/
theorem prefix_length_eq {u t : Word α} {ru rt s e : ℕ}
    (hu : PeriodicSplit ξ p u ru) (ht : PeriodicSplit ξ p t rt)
    (hs : s ≤ u.length) (he : e ≤ t.length)
    (heq : prepend (u.drop s) ξ = prepend (t.drop e) ξ) : ru - s = rt - e := by
  have hle : ∀ {u t : Word α} {ru rt s e : ℕ},
      PeriodicSplit ξ p u ru → PeriodicSplit ξ p t rt →
      s ≤ u.length → e ≤ t.length →
      prepend (u.drop s) ξ = prepend (t.drop e) ξ → ru - s ≤ rt - e := by
    intro u t ru rt s e hu ht hs he heq
    by_contra hn
    have hsmall : s + (rt - e) < ru := by omega
    have hsuf := congrArg (fun f : ℕ → α => fun i => f (rt - e + i)) heq
    rw [prepend_shift _ _ (by simp; have hlu := hu.le_length; omega),
      prepend_shift _ _ (by simp; have hlt := ht.le_length; omega),
      List.drop_drop, List.drop_drop] at hsuf
    have hper := (ht.periodic_iff (s := e + (rt - e)) (by have hlt := ht.le_length; omega)).mpr
      (by omega)
    rw [← hsuf] at hper
    exact hu.minimal _ hsmall hper
  exact Nat.le_antisymm (hle hu ht hs he heq) (hle ht hu he hs heq.symm)

/-- Characterization of suffix equality relative to `ξ`: either both cuts lie in the periodic tails
with matching residues modulo `p`, or both lie in the aperiodic prefixes with identical remaining
prefix factors and matching periodic-tail residues. -/
theorem suffix_eq_iff {u t : Word α} {ru rt s e : ℕ}
    (hp : LeastStreamPeriod ξ p)
    (hu : PeriodicSplit ξ p u ru) (ht : PeriodicSplit ξ p t rt)
    (hs : s ≤ u.length) (he : e ≤ t.length) :
    prepend (u.drop s) ξ = prepend (t.drop e) ξ ↔
      (ru ≤ s ∧ rt ≤ e ∧ (u.length - s) % p = (t.length - e) % p) ∨
      (s < ru ∧ e < rt ∧ ru - s = rt - e ∧
        (u.drop s).take (ru - s) = (t.drop e).take (rt - e) ∧
        (u.length - ru) % p = (t.length - rt) % p) := by
  have split (w : Word α) (s r : ℕ) (hsr : s ≤ r) :
      w.drop s = (w.drop s).take (r - s) ++ w.drop r := by
    simpa [List.drop_drop, Nat.add_sub_of_le hsr] using
      (List.take_append_drop (r - s) (w.drop s)).symm
  have prefixCase (hsr : s < ru) (her : e < rt) (hlen : ru - s = rt - e) :
      (prepend (u.drop s) ξ = prepend (t.drop e) ξ) ↔
        (u.drop s).take (ru - s) = (t.drop e).take (rt - e) ∧
          (u.length - ru) % p = (t.length - rt) % p := by
    have hcore : ((u.drop s).take (ru - s)).length =
        ((t.drop e).take (rt - e)).length := by
      simp only [List.length_take, List.length_drop]
      have hlu := hu.le_length
      have hlt := ht.le_length
      omega
    conv_lhs =>
      rw [split u s ru (by omega), split t e rt (by omega), prepend_assoc, prepend_assoc]
    rw [prepend_eq_iff_of_length_eq hcore,
      periodic_ends_eq_iff hp hu.periodic ht.periodic]
    simp only [List.length_drop]
  constructor
  · intro h
    have hpref := prefix_length_eq hu ht hs he h
    by_cases hsr : ru ≤ s
    · have her : rt ≤ e := by omega
      exact Or.inl ⟨hsr, her, by
        simpa only [List.length_drop] using
          (periodic_ends_eq_iff hp ((hu.periodic_iff hs).mpr hsr)
            ((ht.periodic_iff he).mpr her)).mp h⟩
    · have hsr' : s < ru := by omega
      have her : e < rt := by omega
      exact Or.inr ⟨hsr', her, hpref, (prefixCase hsr' her hpref).mp h⟩
  · rintro (⟨hsr, her, hmod⟩ | ⟨hsr, her, hlen, hcore⟩)
    · exact (periodic_ends_eq_iff hp ((hu.periodic_iff hs).mpr hsr)
        ((ht.periodic_iff he).mpr her)).mpr (by simpa using hmod)
    · exact (prefixCase hsr her hlen).mpr hcore

/-- Beyond the shorter periodic tail, two equal-length suffixes coincide only when the two periodic
tails have equal length and the preceding aperiodic-prefix slices agree. -/
theorem aligned_suffix_eq_iff {u t : Word α} {ru rt k : ℕ}
    (hp : LeastStreamPeriod ξ p) (hu : PeriodicSplit ξ p u ru)
    (ht : PeriodicSplit ξ p t rt) (hku : k ≤ u.length) (hkt : k ≤ t.length) :
    u.drop (u.length - k) = t.drop (t.length - k) ↔
      k ≤ min (u.length - ru) (t.length - rt) ∨
      (u.length - ru = t.length - rt ∧ u.length - ru < k ∧
        (u.drop (u.length - k)).take (k - (u.length - ru)) =
          (t.drop (t.length - k)).take (k - (t.length - rt))) := by
  have hs : u.length - k ≤ u.length := Nat.sub_le _ _
  have he : t.length - k ≤ t.length := Nat.sub_le _ _
  have hlen : (u.drop (u.length - k)).length = (t.drop (t.length - k)).length := by
    simp [Nat.sub_sub_self hku, Nat.sub_sub_self hkt]
  have heq := prepend_eq_iff_of_length_eq hlen ξ ξ
  simp only [and_true] at heq
  rw [← heq, suffix_eq_iff hp hu ht hs he]
  have hul := hu.le_length
  have htl := ht.le_length
  have hau : ru - (u.length - k) = k - (u.length - ru) := by omega
  have hat : rt - (t.length - k) = k - (t.length - rt) := by omega
  simp only [Nat.sub_sub_self hku, Nat.sub_sub_self hkt, hau, hat, and_true]
  constructor
  · rintro (⟨hsr, her⟩ | ⟨hsr, her, hdist, hcore, _⟩)
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega, hcore⟩
  · rintro (h | ⟨hlen, hk, hc⟩)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega, hc, by rw [hlen]⟩

end PeriodicSplit

/-! ## Ray periods and survivor-freeness as a suffix test -/

namespace TwoWordInstance

/-- After canceling the target suffix, a cross comparison survives `ξ` if and only if prepending
its overhang fixes `ξ` (including zero offset). -/
theorem survives_iff_overhang_fixed {u t : Word α} {s e : ℕ}
    (hc : Cross u t s e) (ξ : ℕ → α) :
    Survives u t s e ξ ↔ prepend (overhang u t s e) ξ = ξ := by
  have hlen := hc.isPrefix.length_le
  simp only [List.length_drop] at hlen
  have he := survives_iff_prepend_eq hc.left_le hc.right_le hlen ξ
  rw [and_iff_right hc, cross_factor hc, prepend_assoc] at he
  exact he.trans ⟨fun h => prepend_injective (t.drop e) h, congrArg (prepend (t.drop e))⟩

variable {SA SB SA' SB' : Type*} [Fintype SA] [Fintype SB]
  [Fintype SA'] [Fintype SB'] [DecidableEq SA] [DecidableEq SB]
  [DecidableEq SA'] [DecidableEq SB']
variable (I : TwoWordInstance α SA SB SA' SB')

/-- The least period of a purely periodic ray stream is at most `|SA|`, even when the ray
presentation has a nonempty transient prefix. -/
theorem isRay_leastPeriod_le {q : SA} {ξ : ℕ → α} {p : ℕ}
    (hl : I.IsRay q ξ) (hp : LeastStreamPeriod ξ p) : p ≤ Fintype.card SA := by
  obtain ⟨α₀, l, hn, hlen, _, _, rfl⟩ := hl
  have hs := leastPeriod_suffix hp α₀.length
  have hper : StreamPeriod (fun i => prepend α₀ (periodicStream l hn) (α₀.length + i))
      l.length := by
    simpa [prepend] using periodicStream_period l hn
  have hle := hs.2.2 l.length (List.length_pos_iff.mpr hn) hper
  omega

/-- For a target rejected first at its endpoint, survivor-freeness is equivalent to forbidding
admitted pairs at all cuts with nonnegative offset and equal infinite suffixes. -/
theorem survivorFree_iff_suffix_admit {u t : Word α} {ξ : ℕ → α}
    (hj : I.firstRej t = some t.length) :
    I.SurvivorFree u t ξ ↔
      ∀ s ≤ u.length, ∀ e ≤ t.length, t.length - e ≤ u.length - s →
        prepend (u.drop s) ξ = prepend (t.drop e) ξ →
        (I.A.atCut u s, I.B.atCut t e) ∉ I.admit := by
  constructor
  · intro hf s hs e he hlen heq hg
    obtain ⟨hc, hsurv⟩ := (survives_iff_prepend_eq hs he hlen ξ).mpr heq
    exact hf s e ⟨hc, ⟨t.length, by simp [hj], he⟩, hg⟩ hsurv
  · intro hf s e hev hsurv
    have hlen := hev.cross.isPrefix.length_le
    simp only [List.length_drop] at hlen
    exact hf s hev.cross.left_le e hev.cross.right_le hlen
      ((survives_iff_prepend_eq hev.cross.left_le hev.cross.right_le hlen ξ).mp
        ⟨hev.cross, hsurv⟩) hev.admitted

end TwoWordInstance

end DeciENSSE.Core.Words
