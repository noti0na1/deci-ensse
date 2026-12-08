import Mathlib.Data.List.OfFn
import DeciENSSE.Tuple.Words.Powers

/-! # Infinite words and ultimately periodic rays

Infinite words (streams) are modeled as functions `ℕ → α`, with finite prefixes `streamPrefix ξ n`,
periods (`StreamPeriod`), and least positive periods (`LeastStreamPeriod`). The periods of a
periodic infinite word are precisely the multiples of its least period (`leastPeriod_dvd_iff`). A
`Ray` represents an ultimately periodic infinite word `stem · loop^ω`, specified by a finite stem
and a nonempty loop. In the small-hole theorem, each moving coordinate of a hole follows a ray, and
suffix comparisons between rays constrain their truncation lengths.

The *onset* (`Ray.onset`) of a ray is the least position from which it is purely periodic, and its
*period* (`Ray.period`) is the least positive period of its periodic tail. Fine and Wilf's
periodicity theorem for purely periodic infinite words (`streamEq_of_agree`) implies that two
suffixes of rays starting at positions `a` and `b` agree everywhere as soon as they agree on their
first `max (A - a) (A' - b) + ν + ν'` letters, where `A`, `A'` are their onsets and `ν`, `ν'`
their periods (`Ray.stream_suffix_eq_of_prefix_eq`). Equal ray suffixes either both begin at or
after their onsets, or both begin strictly before their onsets at equal distances from them
(`Ray.suffix_eq_cases`).

## Main declarations

- `streamPrefix`, `prepend`: finite prefixes of infinite words and prefixing by a finite word.
- `StreamPeriod`, `LeastStreamPeriod`, `leastPeriod_dvd_iff`: periods of infinite words.
- `PeriodicFrom`: pure periodicity from a given position onward.
- `streamEq_of_agree`: Fine and Wilf's theorem for purely periodic infinite words.
- `Ray`, `Ray.stream`, `Ray.onset`, `Ray.period`: rays, their infinite words, onsets, and periods.
- `Ray.leastStreamPeriod_shift`: every suffix from the onset onward has least period `period`.
- `Ray.stream_suffix_eq_of_prefix_eq`, `Ray.suffix_eq_cases`: suffix comparisons between two rays.
- `Ray.streamPrefix_stream`, `Ray.prefixBeforeOnset`: finite prefixes and pre-onset stems of rays.
-/

namespace DeciENSSE.Tuple.Words

/-! ## Finite prefixes and periods of infinite words -/

section Streams

variable {α : Type*}

/-- The finite prefix of length `n` of an infinite word. -/
def streamPrefix (ξ : ℕ → α) (n : ℕ) : List α := List.ofFn (fun i : Fin n => ξ i)

@[simp] theorem streamPrefix_zero (ξ : ℕ → α) : streamPrefix ξ 0 = [] := rfl

theorem streamPrefix_succ (ξ : ℕ → α) (n : ℕ) :
    streamPrefix ξ (n + 1) = streamPrefix ξ n ++ [ξ n] := by
  simpa [streamPrefix, List.concat_eq_append] using
    (List.ofFn_succ' (fun i : Fin (n + 1) => ξ i))

@[simp] theorem length_streamPrefix (ξ : ℕ → α) (n : ℕ) :
    (streamPrefix ξ n).length = n := by simp [streamPrefix]

@[simp] theorem getElem_streamPrefix (ξ : ℕ → α) (n i : ℕ) (h : i < n) :
    (streamPrefix ξ n)[i]'(by simpa using h) = ξ i := by simp [streamPrefix]

@[simp] theorem take_streamPrefix (ξ : ℕ → α) (n k : ℕ) :
    (streamPrefix ξ n).take k = streamPrefix ξ (min k n) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [streamPrefix]

/-- Prefixing an infinite word by a finite word. -/
def prepend (w : List α) (ξ : ℕ → α) (i : ℕ) : α :=
  if h : i < w.length then w[i] else ξ (i - w.length)

theorem prepend_prefix (w : List α) (ξ : ℕ → α) :
    streamPrefix (prepend w ξ) w.length = w := by
  apply List.ext_getElem <;> simp [streamPrefix, prepend]

theorem prepend_prefix_add (w : List α) (ξ : ℕ → α) (n : ℕ) :
    streamPrefix (prepend w ξ) (w.length + n) = w ++ streamPrefix ξ n := by
  induction n with
  | zero => simpa using prepend_prefix w ξ
  | succ n ih =>
    rw [← Nat.add_assoc, streamPrefix_succ, ih]
    simp [prepend, List.append_assoc, streamPrefix_succ]

/-- Infinite word `ξ` has period `p` when `ξ (i + p) = ξ i` for all `i`. -/
def StreamPeriod (ξ : ℕ → α) (p : ℕ) : Prop := ∀ i, ξ (i + p) = ξ i

theorem streamPeriod_add_mul {ξ : ℕ → α} {p : ℕ} (h : StreamPeriod ξ p) (i m : ℕ) :
    ξ (i + m * p) = ξ i := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, h, ih]

theorem streamPeriod_mod {ξ : ℕ → α} {p : ℕ} (h : StreamPeriod ξ p) (n : ℕ) :
    ξ n = ξ (n % p) := by
  conv_lhs => rw [← Nat.mod_add_div n p, Nat.mul_comm]
  exact streamPeriod_add_mul h (n % p) (n / p)

theorem streamPeriod_prefix {ξ : ℕ → α} {p : ℕ} (h : StreamPeriod ξ p) (n : ℕ) :
    List.HasPeriod (streamPrefix ξ n) p := by
  rw [List.hasPeriod_iff_getElem?]
  intro i hi
  have hip : i + p < n := by simp only [length_streamPrefix] at hi; omega
  have hi' : i < n := by omega
  simp only [streamPrefix, List.getElem?_ofFn, dite_eq_left hi', dite_eq_left hip, h i]

theorem streamPeriod_gcd {ξ : ℕ → α} {p q : ℕ}
    (hp : StreamPeriod ξ p) (hq : StreamPeriod ξ q) : StreamPeriod ξ (Nat.gcd p q) := by
  intro i
  let n := i + p + q + Nat.gcd p q + 1
  have hg := (streamPeriod_prefix hp n).gcd (streamPeriod_prefix hq n) (by simp [n]; omega)
  have hh := (List.hasPeriod_iff_getElem?.mp hg) i (by simp [n]; omega)
  have hi : i < n := by omega
  have hj : i + Nat.gcd p q < n := by omega
  simpa only [streamPrefix, List.getElem?_ofFn, dite_eq_left hi, dite_eq_left hj,
    Option.some.injEq] using hh.symm

theorem streamPrefix_add (ξ : ℕ → α) (k n : ℕ) :
    streamPrefix ξ (k + n) = streamPrefix ξ k ++ streamPrefix (fun i => ξ (k + i)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, streamPrefix_succ, ih, streamPrefix_succ, List.append_assoc]

theorem streamPeriod_shift {ξ : ℕ → α} {p : ℕ} (h : StreamPeriod ξ p) (k : ℕ) :
    StreamPeriod (fun i => ξ (k + i)) p := by
  intro i; simpa [Nat.add_assoc] using h (k + i)

/-- The least positive period of an infinite word. -/
def LeastStreamPeriod (ξ : ℕ → α) (p : ℕ) : Prop :=
  0 < p ∧ StreamPeriod ξ p ∧ ∀ q, 0 < q → StreamPeriod ξ q → p ≤ q

/-- If a periodic infinite word with a positive period has a suffix of period `q`, then the entire
word has period `q`. -/
theorem period_of_suffix {ξ : ℕ → α} {p q k : ℕ} (hp : 0 < p)
    (hξ : StreamPeriod ξ p) (hq : StreamPeriod (fun i => ξ (k + i)) q) :
    StreamPeriod ξ q := by
  intro i
  have hlarge : k ≤ i + k * p := le_trans (Nat.le_mul_of_pos_right k hp) (Nat.le_add_left _ _)
  have hh : ξ (k + (i + k * p - k + q)) = ξ (k + (i + k * p - k)) := hq (i + k * p - k)
  rw [show k + (i + k * p - k + q) = i + q + k * p by omega,
    show k + (i + k * p - k) = i + k * p by omega,
    streamPeriod_add_mul hξ, streamPeriod_add_mul hξ] at hh
  exact hh

/-- Every suffix of an infinite word shares its least positive period. -/
theorem leastPeriod_suffix {ξ : ℕ → α} {p : ℕ} (hp : LeastStreamPeriod ξ p) (k : ℕ) :
    LeastStreamPeriod (fun i => ξ (k + i)) p := by
  refine ⟨hp.1, streamPeriod_shift hp.2.1 k, ?_⟩
  intro q hq hper
  exact hp.2.2 q hq (period_of_suffix hp.1 hp.2.1 hper)

/-- The periods of a periodic infinite word are precisely the multiples of its least period. -/
theorem leastPeriod_dvd_iff {ξ : ℕ → α} {p q : ℕ} (hp : LeastStreamPeriod ξ p) :
    StreamPeriod ξ q ↔ p ∣ q := by
  constructor
  · intro hper
    have hg := streamPeriod_gcd hp.2.1 hper
    have hgp := Nat.gcd_pos_of_pos_left q hp.1
    have hmin := hp.2.2 (Nat.gcd p q) hgp hg
    have hle := Nat.gcd_le_left q hp.1
    have he : Nat.gcd p q = p := by omega
    exact he ▸ Nat.gcd_dvd_right p q
  · rintro ⟨m, rfl⟩ i
    rw [Nat.mul_comm]
    exact streamPeriod_add_mul hp.2.1 i m

end Streams

variable {α : Type}

/-! ## Pure periodicity from a position -/

/-- `ξ` is purely periodic with period `p` starting at position `A`. -/
def PeriodicFrom (ξ : ℕ → α) (A p : ℕ) : Prop := StreamPeriod (fun t => ξ (A + t)) p

theorem PeriodicFrom.mono {ξ : ℕ → α} {A A' p : ℕ} (h : PeriodicFrom ξ A p) (hA : A ≤ A') :
    PeriodicFrom ξ A' p := by
  intro t
  have := h (A' - A + t)
  simp only at this ⊢
  rwa [show A + (A' - A + t + p) = A' + (t + p) by omega,
    show A + (A' - A + t) = A' + t by omega] at this

theorem PeriodicFrom.add_mul {ξ : ℕ → α} {A p : ℕ} (h : PeriodicFrom ξ A p) (s m : ℕ) :
    ξ (A + s + m * p) = ξ (A + s) := by
  simpa only [Nat.add_assoc] using streamPeriod_add_mul h s m

/-- **Fine and Wilf's periodicity theorem for infinite words.** Two purely periodic infinite words
with positive periods `p` and `q` that agree on their first `p + q` letters are identical. -/
theorem streamEq_of_agree {ξ η : ℕ → α} {p q : ℕ} (hp : 0 < p) (hξ : StreamPeriod ξ p)
    (hq : 0 < q) (hη : StreamPeriod η q) (h : ∀ t < p + q, ξ t = η t) : ∀ t, ξ t = η t := by
  set n := p + q
  set g := Nat.gcd p q
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left q hp
  have hw : streamPrefix ξ n = streamPrefix η n :=
    List.ext_getElem (by simp) fun i hi _ => by simpa [streamPrefix] using h i (by simpa using hi)
  have hg := (streamPeriod_prefix hξ n).gcd (hw ▸ streamPeriod_prefix hη n)
    (by simp only [length_streamPrefix, n]; omega)
  have hmod : ∀ x y, x < n → y < n → x % g = y % g → ξ x = ξ y := by
    intro x y hx hy hxy
    have eq := (hg.getElem?_mod g x (streamPrefix ξ n) (by simpa using hx)).symm.trans
      (hxy ▸ hg.getElem?_mod g y (streamPrefix ξ n) (by simpa using hy))
    rw [List.getElem?_eq_getElem (by simpa using hx), List.getElem?_eq_getElem (by simpa using hy),
      Option.some_inj] at eq
    exact (getElem_streamPrefix ξ n x hx).symm.trans (eq.trans (getElem_streamPrefix ξ n y hy))
  have period_of_mod {ζ : ℕ → α} {r : ℕ} (hr : 0 < r) (hrn : r ≤ n) (hdvd : g ∣ r)
      (hζ : StreamPeriod ζ r) (hm : ∀ x y, x < n → y < n → x % g = y % g → ζ x = ζ y) :
      StreamPeriod ζ g := fun i => by
    rw [streamPeriod_mod hζ (i + g), streamPeriod_mod hζ i]
    apply hm _ _ (by have := Nat.mod_lt (i + g) hr; omega) (by have := Nat.mod_lt i hr; omega)
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod_right]
  have hgξ : StreamPeriod ξ g := period_of_mod hp (by omega) (Nat.gcd_dvd_left p q) hξ hmod
  have hgη : StreamPeriod η g := period_of_mod hq (by omega) (Nat.gcd_dvd_right p q) hη
    fun x y hx hy hxy => by rw [← h x hx, ← h y hy]; exact hmod x y hx hy hxy
  intro t
  rw [streamPeriod_mod hgξ t, streamPeriod_mod hgη t]
  exact h _ (by have := Nat.mod_lt t hgpos; have := Nat.gcd_le_left q hp; omega)

/-! ## Comparisons between prefixes of infinite words -/

theorem drop_streamPrefix (ξ : ℕ → α) {a n : ℕ} (ha : a ≤ n) :
    (streamPrefix ξ n).drop a = streamPrefix (fun t => ξ (a + t)) (n - a) := by
  conv_lhs => rw [show n = a + (n - a) by omega, streamPrefix_add]
  exact List.drop_left' (by simp)

theorem streamPrefix_prefix_iff (ξ η : ℕ → α) (m m' : ℕ) :
    streamPrefix η m <+: streamPrefix ξ m' ↔ m ≤ m' ∧ ∀ t < m, η t = ξ t := by
  constructor
  · intro h
    have hlen : m ≤ m' := by simpa using h.length_le
    refine ⟨hlen, fun t ht => ?_⟩
    simpa [streamPrefix] using h.getElem (by simpa using ht)
  · rintro ⟨hle, heq⟩
    rw [List.prefix_iff_eq_take, length_streamPrefix, take_streamPrefix, min_eq_left hle]
    exact List.ext_getElem (by simp) fun t ht _ => by
      simpa [streamPrefix] using heq t (by simpa using ht)

/-- A suffix of a prefix of `η` is a prefix of a suffix of a prefix of `ξ` if and only if it is no
longer and the two streams match across its length. This characterizes channel comparisons between
ray prefixes. -/
theorem drop_streamPrefix_prefix_iff (ξ η : ℕ → α) {L L' a b : ℕ} (hb : b ≤ L) (ha : a ≤ L') :
    (streamPrefix η L).drop b <+: (streamPrefix ξ L').drop a ↔
      L - b ≤ L' - a ∧ ∀ t < L - b, η (b + t) = ξ (a + t) := by
  rw [drop_streamPrefix η hb, drop_streamPrefix ξ ha, streamPrefix_prefix_iff]

/-! ## Suffixes of prefixes of infinite words -/

theorem streamPrefix_suffix_iff (ξ η : ℕ → α) (m n : ℕ) :
    streamPrefix η m <:+ streamPrefix ξ n ↔ m ≤ n ∧ ∀ t < m, η t = ξ (n - m + t) := by
  constructor
  · intro h
    have hlen : m ≤ n := by simpa using h.length_le
    rw [List.suffix_iff_eq_drop, length_streamPrefix, length_streamPrefix,
      drop_streamPrefix ξ (by omega)] at h
    refine ⟨hlen, fun t ht => ?_⟩
    have := congrArg (fun l => l[t]?) h
    rw [List.getElem?_eq_getElem (by simpa using ht), List.getElem?_eq_getElem (by simp; omega),
      getElem_streamPrefix _ _ _ ht, getElem_streamPrefix _ _ _ (by omega)] at this
    exact Option.some.inj this
  · rintro ⟨hle, heq⟩
    rw [List.suffix_iff_eq_drop, length_streamPrefix, length_streamPrefix,
      drop_streamPrefix ξ (by omega)]
    exact List.ext_getElem (by simp; omega) fun t h1 _ => by
      simp only [length_streamPrefix] at h1
      simpa [streamPrefix] using heq t h1

/-! ## Rays -/

/-- A ray representing the ultimately periodic infinite word `stem · loop^ω`. -/
structure Ray (α : Type) where
  /-- The finite prefix preceding the periodic tail. -/
  stem : List α
  /-- The repeated loop word. -/
  loop : List α
  /-- The loop is nonempty. -/
  loop_ne_nil : loop ≠ []

namespace Ray

variable (Ω : Ray α)

theorem loop_length_pos : 0 < Ω.loop.length := List.length_pos_iff.mpr Ω.loop_ne_nil

/-- The purely periodic tail `loop^ω`. -/
def periodicTail (n : ℕ) : α := Ω.loop[n % Ω.loop.length]'(Nat.mod_lt _ Ω.loop_length_pos)

/-- The infinite word `stem · loop^ω`. -/
def stream : ℕ → α := prepend Ω.stem Ω.periodicTail

variable {Ω}

theorem periodicTail_period_length : StreamPeriod Ω.periodicTail Ω.loop.length := by
  intro t; simp only [periodicTail, Nat.add_mod_right]

theorem stream_of_ge {n : ℕ} (h : Ω.stem.length ≤ n) :
    Ω.stream n = Ω.periodicTail (n - Ω.stem.length) := by
  simp only [stream, prepend, dite_eq_right (not_lt.mpr h)]

theorem stream_add_stem (t : ℕ) : Ω.stream (Ω.stem.length + t) = Ω.periodicTail t := by
  rw [stream_of_ge (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Decidable test checking whether the ray is purely periodic with period `|loop|` from `A`
onward. -/
def OnsetAt (A : ℕ) : Prop :=
  ∀ t < Ω.stem.length - A, Ω.stream (A + t + Ω.loop.length) = Ω.stream (A + t)

instance [DecidableEq α] (A : ℕ) : Decidable (Ω.OnsetAt A) :=
  inferInstanceAs (Decidable (∀ t < _, _))

theorem onsetAt_iff {A : ℕ} : Ω.OnsetAt A ↔ PeriodicFrom Ω.stream A Ω.loop.length := by
  constructor
  · intro h t
    show Ω.stream (A + (t + Ω.loop.length)) = Ω.stream (A + t)
    by_cases ht : A + t < Ω.stem.length
    · rw [← Nat.add_assoc]; exact h t (by omega)
    · rw [stream_of_ge (by omega), stream_of_ge (by omega),
        show A + (t + Ω.loop.length) - Ω.stem.length =
          A + t - Ω.stem.length + Ω.loop.length by omega,
        periodicTail_period_length]
  · intro h t _
    have : Ω.stream (A + (t + Ω.loop.length)) = Ω.stream (A + t) := h t
    rwa [← Nat.add_assoc] at this

theorem exists_onsetAt (Ω : Ray α) : ∃ A, Ω.OnsetAt A := ⟨Ω.stem.length, fun t ht => by omega⟩

theorem exists_period (Ω : Ray α) :
    ∃ p, 0 < p ∧ ∀ t < Ω.loop.length, Ω.periodicTail (t + p) = Ω.periodicTail t :=
  ⟨Ω.loop.length, Ω.loop_length_pos, fun t _ => periodicTail_period_length t⟩

section FinitePrefixes

theorem streamPrefix_periodicTail (L : ℕ) :
    streamPrefix Ω.periodicTail L = (pow Ω.loop (L + 1)).take L := by
  have hn := Ω.loop_length_pos
  apply List.ext_getElem?
  intro i
  by_cases hi : i < L
  · have hi' : i < (pow Ω.loop (L + 1)).length := by
      rw [length_pow]
      exact Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hi) (Nat.le_mul_of_pos_right (L + 1) hn)
    rw [List.getElem?_take_of_lt hi, getElem?_pow Ω.loop_ne_nil hi',
      List.getElem?_eq_getElem (by simpa using hi), List.getElem?_eq_getElem (Nat.mod_lt _ hn)]
    simp [hi, periodicTail]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- The prefix of length `|stem| + L` of a ray equals `stem ++ (loop^(L+1)).take L`. -/
theorem streamPrefix_stream (L : ℕ) :
    streamPrefix Ω.stream (Ω.stem.length + L) = Ω.stem ++ (pow Ω.loop (L + 1)).take L := by
  rw [stream, prepend_prefix_add, streamPrefix_periodicTail]

end FinitePrefixes

variable [DecidableEq α]

/-- The onset of a ray: the least position from which it is purely periodic. -/
def onset (Ω : Ray α) : ℕ := Nat.find Ω.exists_onsetAt

/-- The period of a ray: the least positive period of `loop^ω`. -/
def period (Ω : Ray α) : ℕ := Nat.find Ω.exists_period

theorem onset_le_stem : Ω.onset ≤ Ω.stem.length :=
  Nat.find_min' Ω.exists_onsetAt (fun t ht => by omega)

theorem periodicFrom_onset : PeriodicFrom Ω.stream Ω.onset Ω.loop.length :=
  onsetAt_iff.mp (Nat.find_spec Ω.exists_onsetAt)

theorem periodicFrom_of_onset_le {A : ℕ} (h : Ω.onset ≤ A) :
    PeriodicFrom Ω.stream A Ω.loop.length :=
  periodicFrom_onset.mono h

/-- Any suffix that is purely periodic with a positive period begins at or after the onset. -/
theorem onset_le_of_periodicFrom {A p : ℕ} (hp : 0 < p) (h : PeriodicFrom Ω.stream A p) :
    Ω.onset ≤ A := by
  by_cases hA : Ω.stem.length ≤ A
  · exact onset_le_stem.trans hA
  · apply Nat.find_min' Ω.exists_onsetAt
    rw [onsetAt_iff]
    apply period_of_suffix (k := Ω.stem.length - A) hp h
    intro i
    simp only
    rw [show A + (Ω.stem.length - A + (i + Ω.loop.length)) = Ω.stem.length + (i + Ω.loop.length) by
        omega, show A + (Ω.stem.length - A + i) = Ω.stem.length + i by omega,
      stream_add_stem, stream_add_stem, periodicTail_period_length]

/-- `onset ≤ A` holds if and only if the suffix from `A` is purely periodic. -/
theorem onset_le_iff {A : ℕ} : Ω.onset ≤ A ↔ ∃ p, 0 < p ∧ PeriodicFrom Ω.stream A p :=
  ⟨fun h => ⟨_, Ω.loop_length_pos, periodicFrom_of_onset_le h⟩,
    fun ⟨_, hp, h⟩ => onset_le_of_periodicFrom hp h⟩

theorem period_pos : 0 < Ω.period := (Nat.find_spec Ω.exists_period).1

theorem periodicTail_leastPeriod : StreamPeriod Ω.periodicTail Ω.period := by
  intro t
  have hs : ∀ t < Ω.loop.length, Ω.periodicTail (t + Ω.period) = Ω.periodicTail t :=
      (Nat.find_spec Ω.exists_period).2
  have hn := Ω.loop_length_pos
  calc Ω.periodicTail (t + Ω.period) = Ω.periodicTail ((t + Ω.period) % Ω.loop.length) :=
      streamPeriod_mod periodicTail_period_length _
    _ = Ω.periodicTail ((t % Ω.loop.length + Ω.period) % Ω.loop.length) := by rw [Nat.mod_add_mod]
    _ = Ω.periodicTail (t % Ω.loop.length + Ω.period) :=
        (streamPeriod_mod periodicTail_period_length _).symm
    _ = Ω.periodicTail (t % Ω.loop.length) := hs _ (Nat.mod_lt _ hn)
    _ = Ω.periodicTail t := (streamPeriod_mod periodicTail_period_length _).symm

theorem leastStreamPeriod_periodicTail : LeastStreamPeriod Ω.periodicTail Ω.period :=
  ⟨period_pos, periodicTail_leastPeriod, fun _ hq hqp => Nat.find_min' Ω.exists_period ⟨hq,
      fun t _ => hqp t⟩⟩

theorem period_dvd : Ω.period ∣ Ω.loop.length :=
  (leastPeriod_dvd_iff leastStreamPeriod_periodicTail).mp periodicTail_period_length

/-- Every suffix from the onset onward has least positive period `period`. -/
theorem leastStreamPeriod_shift {A : ℕ} (h : Ω.onset ≤ A) :
    LeastStreamPeriod (fun t => Ω.stream (A + t)) Ω.period := by
  set m := max A Ω.stem.length
  have hsuf : (fun i => (fun t => Ω.stream (A + t)) (m - A + i)) =
      fun i => Ω.periodicTail (m - Ω.stem.length + i) := by
    funext i
    simp only
    rw [stream_of_ge (by omega)]
    congr 1; omega
  have hleast : LeastStreamPeriod (fun i => (fun t => Ω.stream (A + t)) (m - A + i)) Ω.period := by
    rw [hsuf]; exact leastPeriod_suffix leastStreamPeriod_periodicTail _
  refine ⟨period_pos, ?_, fun q hq hqp => hleast.2.2 q hq (streamPeriod_shift hqp _)⟩
  exact period_of_suffix Ω.loop_length_pos (periodicFrom_of_onset_le h) hleast.2.1

/-! ## Comparing suffixes of rays -/

/-- Two ray suffixes starting at positions `a` and `b` agree everywhere once they agree on their
first `max (A - a) (A' - b) + ν + ν'` letters, where `A`, `A'` are the onsets and `ν`, `ν'` the
periods. -/
theorem stream_suffix_eq_of_prefix_eq (Ω Ω' : Ray α) (a b : ℕ)
    (h : ∀ t < max (Ω.onset - a) (Ω'.onset - b) + Ω.period + Ω'.period,
      Ω.stream (a + t) = Ω'.stream (b + t)) : ∀ t, Ω.stream (a + t) = Ω'.stream (b + t) := by
  set m := max (Ω.onset - a) (Ω'.onset - b)
  have h1 := leastStreamPeriod_shift (Ω := Ω) (A := a + m) (by omega)
  have h2 := leastStreamPeriod_shift (Ω := Ω') (A := b + m) (by omega)
  have heq := streamEq_of_agree h1.1 h1.2.1 h2.1 h2.2.1 fun t ht => by
    show Ω.stream (a + m + t) = Ω'.stream (b + m + t)
    rw [Nat.add_assoc, Nat.add_assoc]
    exact h _ (by omega)
  intro t
  by_cases ht : t < m
  · exact h t (by omega)
  · have : Ω.stream (a + m + (t - m)) = Ω'.stream (b + m + (t - m)) := heq (t - m)
    rwa [show a + m + (t - m) = a + t by omega, show b + m + (t - m) = b + t by omega] at this

/-- If two ray suffixes are equal, either both start at or after their respective onsets, or both
start strictly before their onsets at the same distance. -/
theorem suffix_eq_cases {Ω' : Ray α} {a b : ℕ} (h : ∀ t, Ω.stream (a + t) = Ω'.stream (b + t)) :
    (Ω.onset ≤ a ∧ Ω'.onset ≤ b) ∨ (a < Ω.onset ∧ Ω.onset - a = Ω'.onset - b) := by
  have hshift (m : ℕ) : (fun t => Ω.stream (a + m + t)) = fun t => Ω'.stream (b + m + t) :=
    funext fun t => by rw [Nat.add_assoc, Nat.add_assoc, h]
  have key (m : ℕ) : Ω.onset ≤ a + m ↔ Ω'.onset ≤ b + m := by
    simp only [onset_le_iff, PeriodicFrom, hshift]
  have e1 := (key (Ω.onset - a)).mp (by omega)
  have e2 := (key (Ω'.onset - b)).mpr (by omega)
  by_cases ha : Ω.onset ≤ a
  · exact Or.inl ⟨ha, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

/-- The period of a ray divides or is bounded by any positive period of any suffix of the ray. -/
theorem period_le_of_periodicFrom {Ω : Ray α} {A p : ℕ} (hp : 0 < p)
    (h : PeriodicFrom Ω.stream A p) : Ω.period ≤ p :=
  (leastStreamPeriod_shift (Ω := Ω) (A := max A Ω.onset) (le_max_right _ _)).2.2 p hp
    (h.mono (le_max_left _ _))

/-- From its onset onward, a ray is purely periodic with period `Ω.period`. -/
theorem periodicFrom_period (Ω : Ray α) : PeriodicFrom Ω.stream Ω.onset Ω.period :=
  (leastStreamPeriod_shift (Ω := Ω) le_rfl).2.1

/-- The finite prefix of a ray strictly preceding its onset. -/
def prefixBeforeOnset (Ω : Ray α) : List α := streamPrefix Ω.stream Ω.onset

end Ray

end DeciENSSE.Tuple.Words
