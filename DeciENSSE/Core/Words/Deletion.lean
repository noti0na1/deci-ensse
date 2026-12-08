import Mathlib.Tactic.Ring
import DeciENSSE.Core.Words.Periodic
import DeciENSSE.Core.Words.NonMortalBound

/-! # Deletion toolkit for periodic pre-holes

Deleting factors between matching automaton states preserves spine safety, terminal target
rejection, head events, and survivor-freeness. Periodic suffix comparisons identify removable
factors; `DeciENSSE.Core.Words.Pump` applies this toolkit in the four pump deletions.

## Main declarations

- `NonSelfSimilar`, `nonSelfSimilar_of_prefix`: infinite suffixes without proper self-extensions.
- `TwoWordInstance.SuffixAdmitFree`, `TwoWordInstance.SelfAdmitFree`,
  `TwoWordInstance.PumpInvariant`, `TwoWordInstance.pumpInvariant_iff`: pumping invariant for
  survivor-free pre-holes.
- `TwoWordInstance.selfAdmitFree_delete`, `TwoWordInstance.hasHeadEvent_delete`,
  `TwoWordInstance.suffixAdmitFree_delete`, `TwoWordInstance.pumpInvariant_delete`: factor-deletion
  preservation lemmas.
- `TwoWordInstance.partner_eq`, `TwoWordInstance.partner_eq_target`: matching cuts in the
  aperiodic prefixes.
- `TwoWordInstance.periodicEnd_lt`: the periodic tail of a target is shorter than `|SB| * p`.
- `pumpBound`, `pumpCapacity`, `pumpBound_le_capacity`, `pumpHoleBound`: polynomial length bounds
  for the pump and non-mortal holes.
-/

namespace DeciENSSE.Core.Words

variable {α : Type*}

/-! ## Non-self-similar streams -/

/-- No nonempty finite word extends `X` to itself. -/
def NonSelfSimilar (X : ℕ → α) : Prop := ∀ z : Word α, z ≠ [] → prepend z X ≠ X

/-- Every stream equals its length-`k` prefix prepended to its `k`-shifted tail. -/
theorem prepend_streamPrefix_shift (X : ℕ → α) (k : ℕ) :
    prepend (streamPrefix X k) (fun i => X (k + i)) = X := by
  funext i
  by_cases hi : i < k
  · simp [prepend, hi, streamPrefix]
  · simp [prepend, hi, Nat.add_sub_cancel' (by omega : k ≤ i)]

/-- Shifting a prepended stream past its finite prefix recovers the underlying stream. -/
theorem shift_prepend_self (a : Word α) (X : ℕ → α) :
    (fun i => prepend a X (a.length + i)) = X := by
  funext i
  simp [prepend]

/-- Prepending onto a non-self-similar stream is injective in the finite prefix. -/
theorem NonSelfSimilar.prepend_inj {X : ℕ → α} (hX : NonSelfSimilar X) {x y : Word α}
    (h : prepend x X = prepend y X) : x = y := by
  rcases le_total y.length x.length with hl | hl
  · obtain ⟨r, rfl, hr⟩ := prepend_factor hl h
    by_cases hr0 : r = []
    · simp [hr0]
    · exact (hX r hr0 hr).elim
  · obtain ⟨r, rfl, hr⟩ := prepend_factor hl h.symm
    by_cases hr0 : r = []
    · simp [hr0]
    · exact (hX r hr0 hr).elim

/-- A non-self-similar stream is not a proper finite extension of any of its own shifts. -/
theorem NonSelfSimilar.ne_shift {X : ℕ → α} (hX : NonSelfSimilar X) {z : Word α}
    (hz : z ≠ []) (k : ℕ) : prepend z X ≠ fun i => X (k + i) := by
  intro h
  apply hX (streamPrefix X k ++ z) (by simp [hz])
  rw [prepend_assoc, h, prepend_streamPrefix_shift]

/-- Splitting an equality of prepended streams at the length of the shorter prefix. -/
theorem prepend_eq_prepend_le {a b : Word α} {X Y : ℕ → α} (hl : a.length ≤ b.length)
    (h : prepend a X = prepend b Y) :
    a = b.take a.length ∧ X = prepend (b.drop a.length) Y := by
  constructor
  · have h1 := congrArg (fun f => streamPrefix f a.length) h
    simp only [prepend_prefix] at h1
    exact h1.trans (streamPrefix_eq_take_of_isStreamPrefix (prepend_prefix b Y) hl)
  · have h2 := congrArg (fun f => fun i => f (a.length + i)) h
    simp only [shift_prepend_self] at h2
    rw [h2, prepend_shift b Y hl]

/-- Dropping at `e` factors through any later cut `e' ≥ e`. -/
theorem drop_split (t : Word α) {e e' : ℕ} (h : e ≤ e') :
    t.drop e = (t.drop e).take (e' - e) ++ t.drop e' := by
  conv_lhs => rw [← List.take_append_drop (e' - e) (t.drop e)]
  rw [List.drop_drop, Nat.add_sub_cancel' h]

/-- Two cuts of a word sharing a non-self-similar infinite suffix must coincide. -/
theorem cut_unique {ξ : ℕ → α} {t : Word α} {e e₁ : ℕ}
    (hX : NonSelfSimilar (prepend (t.drop e₁) ξ)) (he : e ≤ t.length) (he₁ : e₁ ≤ t.length)
    (h : prepend (t.drop e) ξ = prepend (t.drop e₁) ξ) : e = e₁ := by
  rcases lt_trichotomy e e₁ with hlt | heq | hgt
  · exfalso
    rw [drop_split t hlt.le, prepend_assoc] at h
    exact hX _ (by
      intro hn
      have hlen := congrArg List.length hn
      simp at hlen
      omega) h
  · exact heq
  · exfalso
    have h2 : prepend (t.drop e₁) ξ =
        prepend ((t.drop e₁).take (e - e₁)) (prepend (t.drop e₁) ξ) := by
      conv_lhs => rw [drop_split t hgt.le]
      rw [prepend_assoc, h]
    exact hX ((t.drop e₁).take (e - e₁)) (by
      intro hn
      have hlen := congrArg List.length hn
      simp at hlen
      omega) h2.symm

/-- Every cut strictly inside the aperiodic prefix has a non-self-similar infinite suffix. -/
theorem nonSelfSimilar_of_prefix {ξ : ℕ → α} {p : ℕ} (hp : LeastStreamPeriod ξ p)
    {w : Word α} {r s : ℕ} (hw : PeriodicSplit ξ p w r) (hs : s < r) :
    NonSelfSimilar (prepend (w.drop s) ξ) := by
  intro z hz h
  have hper : StreamPeriod (prepend (w.drop s) ξ) z.length :=
    ((prepend_fixed_iff_prefix_period z).mp h).2
  have hsuf : StreamPeriod (fun i => prepend (w.drop s) ξ ((w.drop s).length + i)) p := by
    rw [shift_prepend_self]
    exact hp.2.1
  have hp' := period_of_suffix (List.length_pos_iff.mpr hz) hper hsuf
  have hge := (hw.periodic_iff (by have hlw := hw.le_length; omega)).mp hp'
  omega

/-- Cuts in the periodic tail with equal end-distance residues modulo `p` have equal infinite
suffixes. -/
theorem PeriodicSplit.cut_eq {ξ : ℕ → α} {p : ℕ} {w : Word α} {r : ℕ}
    (hp : LeastStreamPeriod ξ p) (hw : PeriodicSplit ξ p w r)
    {s s' : ℕ} (hs : r ≤ s) (hs' : r ≤ s') (hsl : s ≤ w.length) (hsl' : s' ≤ w.length)
    (hmod : (w.length - s) % p = (w.length - s') % p) :
    prepend (w.drop s) ξ = prepend (w.drop s') ξ := by
  apply (periodic_ends_eq_iff hp ((hw.periodic_iff hsl).mpr hs)
    ((hw.periodic_iff hsl').mpr hs')).mpr
  simpa using hmod

/-! ## Word factorization helpers -/

/-- A suffix beginning before a deleted middle factor retains the three-part factorization. -/
theorem drop_delete_left {x : Word α} (w y : Word α) {s : ℕ} (hs : s ≤ x.length) :
    (x ++ w ++ y).drop s = x.drop s ++ w ++ y := by
  rw [List.drop_append_of_le_length (by simp; omega : s ≤ (x ++ w).length),
    List.drop_append_of_le_length hs]

/-- A suffix beginning after a deleted middle factor equals the shifted suffix of the tail. -/
theorem drop_delete_right (x w y : Word α) (k : ℕ) :
    (x ++ w ++ y).drop (x.length + w.length + k) = y.drop k := by
  rw [show x.length + w.length + k = (x ++ w).length + k by simp, List.drop_length_add_append]

/-- Three-part decomposition of a word at two ordered cuts. -/
theorem exists_split3 (u : Word α) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ u.length) :
    ∃ x w : Word α, x ++ w ++ u.drop j = u ∧ x.length = i ∧ w.length = j - i := by
  refine ⟨u.take i, (u.drop i).take (j - i), ?_, by simp; omega, by simp; omega⟩
  rw [List.append_assoc, ← drop_split u hij, List.take_append_drop]

/-- Prepending an absorbed middle factor `w` leaves `prepend (a ++ y) ξ` unchanged. -/
theorem prepend_mid {ξ : ℕ → α} {w y : Word α}
    (hW : prepend w (prepend y ξ) = prepend y ξ) (a : Word α) :
    prepend (a ++ w ++ y) ξ = prepend (a ++ y) ξ := by
  rw [prepend_assoc, prepend_assoc, hW, ← prepend_assoc]

/-- The suffix at the first cut of a three-part decomposition `x ++ w ++ y = u` is `w ++ y`. -/
theorem drop_mid_eq {x w y u : Word α} (hu : x ++ w ++ y = u) : u.drop x.length = w ++ y := by
  rw [← hu, drop_delete_left w y le_rfl]
  simp

/-- Pigeonhole principle on `{0, ..., S}` into a finite type of cardinality at most `S`. -/
theorem exists_lt_map_eq {β : Type*} [Fintype β] (S : ℕ) (f : ℕ → β)
    (h : Fintype.card β ≤ S) : ∃ x y, x < y ∧ y ≤ S ∧ f x = f y := by
  obtain ⟨x, y, hne, hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (S + 1) => f i) (by simp; omega)
  have hx := x.isLt
  have hy := y.isLt
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact ⟨x, y, hlt, by omega, hxy⟩
  · exact ⟨y, x, hlt, by omega, hxy.symm⟩

/-- Pigeonhole principle on a finite set of natural numbers into a smaller finite type. -/
theorem exists_lt_map_eq_finset {β : Type*} [Fintype β] (s : Finset ℕ) (f : ℕ → β)
    (h : Fintype.card β < s.card) : ∃ x ∈ s, ∃ y ∈ s, x < y ∧ f x = f y := by
  obtain ⟨x, hx, y, hy, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := Finset.univ) (by simpa using h) (f := f)
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨x, hx, y, hy, hlt, hxy⟩
  · exact ⟨y, hy, x, hx, hlt, hxy.symm⟩

/-! ## Pumping invariant and generic deletion lemmas -/

namespace TwoWordInstance

section Deletion

variable {SA SB SA' SB' : Type*} [Fintype SA] [Fintype SB]
  [Fintype SA'] [Fintype SB'] [DecidableEq SA] [DecidableEq SB]
  [DecidableEq SA'] [DecidableEq SB']
variable (I : TwoWordInstance α SA SB SA' SB')

/-- Suffix admittance condition from `survivorFree_iff_suffix_admit` (covering aligned pairs as
well). -/
def SuffixAdmitFree (ξ : ℕ → α) (u t : Word α) : Prop :=
  ∀ s ≤ u.length, ∀ e ≤ t.length, t.length - e ≤ u.length - s →
    prepend (u.drop s) ξ = prepend (t.drop e) ξ → (I.A.atCut u s, I.B.atCut t e) ∉ I.admit

/-- Self-admittance condition: no strict pair of target cuts with equal infinite suffixes is
self-admitted. -/
def SelfAdmitFree (ξ : ℕ → α) (t : Word α) : Prop :=
  ∀ i j, i < j → j ≤ t.length →
    prepend (t.drop i) ξ = prepend (t.drop j) ξ → (I.B.atCut t i, I.B.atCut t j) ∉ I.selfAdmit

/-- For a target rejected first at its endpoint, self-survivor-freeness is equivalent to
`SelfAdmitFree`. -/
theorem selfSurvivorFree_iff {t : Word α} {ξ : ℕ → α}
    (hj : I.firstRej t = some t.length) : I.SelfSurvivorFree t ξ ↔ I.SelfAdmitFree ξ t := by
  constructor
  · intro hf i j hij hjt heq hadmit
    obtain ⟨hc, hs⟩ := (survives_iff_prepend_eq (by omega : i ≤ t.length) hjt (by omega) ξ).mpr heq
    exact hf i j ⟨hij, hc, ⟨t.length, hj, hjt⟩, hadmit⟩ hs
  · intro hf i j he hs
    have hij := he.lt
    exact hf i j hij he.cross.right_le
      ((survives_iff_prepend_eq he.cross.left_le he.cross.right_le (by omega) ξ).mp
        ⟨he.cross, hs⟩) he.admitted

/-- Pumping invariant: a pre-hole for which `ξ` is survivor-free (both for cross events and for
self-events), unpacked into its component properties for factor deletion. -/
structure PumpInvariant (ξ : ℕ → α) (u t : Word α) : Prop where
  safe : I.SafeFrom I.A.start u
  properOpen : I.ProperPrefixesUnrejected t
  endRej : I.B.run t ∈ I.rej
  hasHead : I.HasHeadEvent u t
  suffixFree : I.SuffixAdmitFree ξ u t
  selfFree : I.SelfAdmitFree ξ t

/-- `PumpInvariant ξ u t` holds if and only if `(u, t)` is a pre-hole for which `ξ` is
survivor-free for both events and self-events. -/
theorem pumpInvariant_iff (ξ : ℕ → α) (u t : Word α) :
    I.PumpInvariant ξ u t ↔
      I.IsPreHole u t ∧ I.SurvivorFree u t ξ ∧ I.SelfSurvivorFree t ξ := by
  constructor
  · rintro ⟨hs, ho, hr, hh, hg, hself⟩
    have hj := (I.firstRej_eq_length_iff t).mpr ⟨hr, ho⟩
    refine ⟨⟨hs, hj, hh, ?_⟩, (I.survivorFree_iff_suffix_admit hj).mpr hg,
      (I.selfSurvivorFree_iff hj).mpr hself⟩
    rintro s _ e _ ⟨hev, hal⟩
    have hlen := congrArg List.length hal.drop_eq
    simp only [List.length_drop] at hlen
    exact hg s hal.left_le e hal.right_le (by omega) (by rw [hal.drop_eq]) hev.admitted
  · rintro ⟨⟨hs, hj, hh, _⟩, hf, hself⟩
    obtain ⟨hr, ho⟩ := (I.firstRej_eq_length_iff t).mp hj
    exact ⟨hs, ho, hr, hh, (I.survivorFree_iff_suffix_admit hj).mp hf,
      (I.selfSurvivorFree_iff hj).mp hself⟩

/-- Aligned cuts lie at equal distances from the ends of their words. -/
theorem aligned_depth {u t : Word α} {s e : ℕ} (h : Aligned u t s e) :
    u.length - s = t.length - e := by
  have hlen := congrArg List.length h.drop_eq
  simpa using hlen

/-- Deleting a target loop `w'` from `t = x' ++ w' ++ y'` preserves `SelfAdmitFree`, provided
every suffix-equal strict pair of cuts in `x' ++ y'` whose first cut lies in `x'` lifts to a
suffix-equal pair in `x' ++ w' ++ y'`. -/
theorem selfAdmitFree_delete {ξ : ℕ → α} {x' w' y' : Word α}
    (hg : I.SelfAdmitFree ξ (x' ++ w' ++ y'))
    (hB : I.B.runFrom (I.B.run x') w' = I.B.run x')
    (hDD : ∀ e₁ e₂, e₁ < e₂ → e₂ < x'.length →
      prepend (x'.drop e₁ ++ y') ξ = prepend (x'.drop e₂ ++ y') ξ →
      prepend (x'.drop e₁ ++ w' ++ y') ξ = prepend (x'.drop e₂ ++ w' ++ y') ξ)
    (hDS : ∀ e < x'.length, ∀ k ≤ y'.length,
      prepend (x'.drop e ++ y') ξ = prepend (y'.drop k) ξ →
      prepend (x'.drop e ++ w' ++ y') ξ = prepend (y'.drop k) ξ) :
    I.SelfAdmitFree ξ (x' ++ y') := by
  intro i j hij hj hsuf hgd
  simp only [List.length_append] at hj
  by_cases hjx : j < x'.length
  · have hix : i ≤ x'.length := by omega
    rw [List.drop_append_of_le_length hix, List.drop_append_of_le_length hjx.le] at hsuf
    apply hg i j hij (by simp; omega)
      (by
        rw [drop_delete_left w' y' hix, drop_delete_left w' y' hjx.le]
        exact hDD i j hij hjx hsuf)
    rwa [I.B.atCut_delete_left w' y' hix, I.B.atCut_delete_left w' y' hjx.le]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hjx)
    by_cases hix : i < x'.length
    · rw [List.drop_append_of_le_length hix.le, List.drop_length_add_append] at hsuf
      apply hg i (x'.length + w'.length + k) (by omega) (by simp; omega)
        (by
          rw [drop_delete_left w' y' hix.le, drop_delete_right]
          exact hDS i hix k (by omega) hsuf)
      rwa [I.B.atCut_delete_left w' y' hix.le, I.B.atCut_delete y' hB k]
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hix)
      rw [List.drop_length_add_append, List.drop_length_add_append] at hsuf
      apply hg (x'.length + w'.length + l) (x'.length + w'.length + k)
        (by omega) (by simp; omega)
        (by rw [drop_delete_right, drop_delete_right]; exact hsuf)
      rwa [I.B.atCut_delete y' hB l, I.B.atCut_delete y' hB k]

/-- When the suffix after the deleted target factor is non-self-similar, both lifting premises of
`selfAdmitFree_delete` hold vacuously. -/
theorem selfAdmitFree_delete_prefix {ξ : ℕ → α} {x' w' y' : Word α}
    (hg : I.SelfAdmitFree ξ (x' ++ w' ++ y'))
    (hB : I.B.runFrom (I.B.run x') w' = I.B.run x')
    (hX : NonSelfSimilar (prepend y' ξ)) :
    I.SelfAdmitFree ξ (x' ++ y') := by
  refine I.selfAdmitFree_delete hg hB ?_ ?_
  · intro e₁ e₂ hlt he h
    rw [prepend_assoc, prepend_assoc] at h
    have hl := congrArg List.length (hX.prepend_inj h)
    simp only [List.length_drop] at hl
    omega
  · intro e he k hk h
    exfalso
    rw [prepend_assoc, ← prepend_shift _ ξ hk] at h
    exact hX.ne_shift (List.ne_nil_of_length_pos (by simp; omega)) k h

/-- Deleting loops `w` and `w'` of the head automata preserves a head event whose cuts either both
follow the deleted factors or both precede them at equal distances with `|w| = |w'|`. -/
theorem hasHeadEvent_delete {x w y x' w' y' : Word α}
    (hA' : I.A'.runFrom (I.A'.run x) w = I.A'.run x)
    (hB' : I.B'.runFrom (I.B'.run x') w' = I.B'.run x')
    (hhead : ∃ s e, I.HeadEvent (x ++ w ++ y) (x' ++ w' ++ y') s e ∧
      ((x.length + w.length ≤ s ∧ x'.length + w'.length ≤ e) ∨
        (s ≤ x.length ∧ e ≤ x'.length ∧ x.length - s = x'.length - e ∧
          w.length = w'.length))) :
    I.HasHeadEvent (x ++ y) (x' ++ y') := by
  obtain ⟨s, e, ⟨⟨hs, he, hal⟩, hhd⟩, hsh | ⟨hsx, hex, hlen, hw⟩⟩ := hhead
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hsh.1
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hsh.2
    refine ⟨x.length + k, by simp at hs ⊢; omega, x'.length + k', by simp at he ⊢; omega,
      ⟨by simp at hs ⊢; omega, by simp at he ⊢; omega, ?_⟩, ?_⟩
    · rw [List.drop_length_add_append, List.drop_length_add_append,
        ← drop_delete_right x w y k, ← drop_delete_right x' w' y' k', hal]
    · rwa [← I.A'.atCut_delete y hA' k, ← I.B'.atCut_delete y' hB' k']
  · refine ⟨s, by simp; omega, e, by simp; omega, ⟨by simp; omega, by simp; omega, ?_⟩, ?_⟩
    · rw [drop_delete_left w y hsx, drop_delete_left w' y' hex] at hal
      obtain ⟨h12, h3⟩ := List.append_inj hal (by simp; omega)
      obtain ⟨h1, _⟩ := List.append_inj h12 (by simp; omega)
      rw [List.drop_append_of_le_length hsx, List.drop_append_of_le_length hex, h1, h3]
    · rwa [← I.A'.atCut_delete_left w y hsx, ← I.B'.atCut_delete_left w' y' hex]

/-- Deleting loops `w` and `w'` of `A` and `B` preserves `SuffixAdmitFree`, given lifting
hypotheses `hDD`, `hDS`, and `hSD` for deep–deep, deep–shallow, and shallow–deep cut pairs (the
shallow–shallow case lifts automatically). -/
theorem suffixAdmitFree_delete {ξ : ℕ → α} {x w y x' w' y' : Word α}
    (hsg : I.SuffixAdmitFree ξ (x ++ w ++ y) (x' ++ w' ++ y'))
    (hA : I.A.runFrom (I.A.run x) w = I.A.run x)
    (hB : I.B.runFrom (I.B.run x') w' = I.B.run x')
    (hDD : ∀ s < x.length, ∀ e < x'.length,
      x'.length - e + y'.length ≤ x.length - s + y.length →
      prepend (x.drop s ++ y) ξ = prepend (x'.drop e ++ y') ξ →
      x'.length - e + w'.length + y'.length ≤ x.length - s + w.length + y.length ∧
      prepend (x.drop s ++ w ++ y) ξ = prepend (x'.drop e ++ w' ++ y') ξ)
    (hDS : ∀ s < x.length, ∀ k ≤ y'.length,
      y'.length - k ≤ x.length - s + y.length →
      prepend (x.drop s ++ y) ξ = prepend (y'.drop k) ξ →
      prepend (x.drop s ++ w ++ y) ξ = prepend (y'.drop k) ξ)
    (hSD : ∀ k ≤ y.length, ∀ e < x'.length,
      x'.length - e + y'.length ≤ y.length - k →
      prepend (y.drop k) ξ = prepend (x'.drop e ++ y') ξ →
      x'.length - e + w'.length + y'.length ≤ y.length - k ∧
      prepend (y.drop k) ξ = prepend (x'.drop e ++ w' ++ y') ξ) :
    I.SuffixAdmitFree ξ (x ++ y) (x' ++ y') := by
  intro s hs e he hdep hsuf hgd
  simp only [List.length_append] at hs he hdep
  by_cases hsx : s < x.length
  · by_cases hex : e < x'.length
    · -- Deep–deep case (`s < |x|`, `e < |x'|`).
      rw [List.drop_append_of_le_length hsx.le, List.drop_append_of_le_length hex.le] at hsuf
      obtain ⟨hdep', hsuf'⟩ := hDD s hsx e hex (by omega) hsuf
      apply hsg s (by simp; omega) e (by simp; omega) (by simp; omega)
        (by rw [drop_delete_left w y hsx.le, drop_delete_left w' y' hex.le]; exact hsuf')
      rwa [I.A.atCut_delete_left w y hsx.le, I.B.atCut_delete_left w' y' hex.le]
    · -- Deep–shallow case (`s < |x|`, `e ≥ |x'|`).
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hex)
      rw [List.drop_append_of_le_length hsx.le, List.drop_length_add_append] at hsuf
      have hsuf' := hDS s hsx k (by omega) (by omega) hsuf
      apply hsg s (by simp; omega) (x'.length + w'.length + k) (by simp; omega) (by simp; omega)
        (by rw [drop_delete_left w y hsx.le, drop_delete_right]; exact hsuf')
      rwa [I.A.atCut_delete_left w y hsx.le, I.B.atCut_delete y' hB k]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hsx)
    by_cases hex : e < x'.length
    · -- Shallow–deep case (`s ≥ |x|`, `e < |x'|`).
      rw [List.drop_length_add_append, List.drop_append_of_le_length hex.le] at hsuf
      obtain ⟨hdep', hsuf'⟩ := hSD k (by omega) e hex (by omega) hsuf
      apply hsg (x.length + w.length + k) (by simp; omega) e (by simp; omega) (by simp; omega)
        (by rw [drop_delete_left w' y' hex.le, drop_delete_right]; exact hsuf')
      rwa [I.A.atCut_delete y hA k, I.B.atCut_delete_left w' y' hex.le]
    · -- Shallow–shallow case (`s ≥ |x|`, `e ≥ |x'|`).
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hex)
      rw [List.drop_length_add_append, List.drop_length_add_append] at hsuf
      apply hsg (x.length + w.length + k) (by simp; omega) (x'.length + w'.length + k')
        (by simp; omega) (by simp; omega)
        (by rw [drop_delete_right, drop_delete_right]; exact hsuf)
      rwa [I.A.atCut_delete y hA k, I.B.atCut_delete y' hB k']

/-- Deleting loops `w` and `w'` of all four automata preserves `PumpInvariant` given the
head-event, suffix-admittance, and self-admittance hypotheses. -/
theorem pumpInvariant_delete {ξ : ℕ → α} {x w y x' w' y' : Word α}
    (hg : I.PumpInvariant ξ (x ++ w ++ y) (x' ++ w' ++ y'))
    (hself : I.SelfAdmitFree ξ (x' ++ y'))
    (hA : I.A.runFrom (I.A.run x) w = I.A.run x)
    (hA' : I.A'.runFrom (I.A'.run x) w = I.A'.run x)
    (hB : I.B.runFrom (I.B.run x') w' = I.B.run x')
    (hB' : I.B'.runFrom (I.B'.run x') w' = I.B'.run x')
    (hDD : ∀ s < x.length, ∀ e < x'.length,
      x'.length - e + y'.length ≤ x.length - s + y.length →
      prepend (x.drop s ++ y) ξ = prepend (x'.drop e ++ y') ξ →
      x'.length - e + w'.length + y'.length ≤ x.length - s + w.length + y.length ∧
      prepend (x.drop s ++ w ++ y) ξ = prepend (x'.drop e ++ w' ++ y') ξ)
    (hDS : ∀ s < x.length, ∀ k ≤ y'.length,
      y'.length - k ≤ x.length - s + y.length →
      prepend (x.drop s ++ y) ξ = prepend (y'.drop k) ξ →
      prepend (x.drop s ++ w ++ y) ξ = prepend (y'.drop k) ξ)
    (hSD : ∀ k ≤ y.length, ∀ e < x'.length,
      x'.length - e + y'.length ≤ y.length - k →
      prepend (y.drop k) ξ = prepend (x'.drop e ++ y') ξ →
      x'.length - e + w'.length + y'.length ≤ y.length - k ∧
      prepend (y.drop k) ξ = prepend (x'.drop e ++ w' ++ y') ξ)
    (hhead : ∃ s e, I.HeadEvent (x ++ w ++ y) (x' ++ w' ++ y') s e ∧
      ((x.length + w.length ≤ s ∧ x'.length + w'.length ≤ e) ∨
        (s ≤ x.length ∧ e ≤ x'.length ∧ x.length - s = x'.length - e ∧
          w.length = w'.length))) :
    I.PumpInvariant ξ (x ++ y) (x' ++ y') := by
  obtain ⟨hsafe, hopen, hrej, _, hsg, _⟩ := hg
  refine ⟨?_, ?_, ?_, I.hasHeadEvent_delete hA' hB' hhead,
    I.suffixAdmitFree_delete hsg hA hB hDD hDS hSD, hself⟩
  · -- Spine safety.
    have h1 := I.safeFrom_append.mp hsafe
    have h2 := I.safeFrom_append.mp h1.1
    refine I.safeFrom_append.mpr ⟨h2.1, ?_⟩
    have h3 := h1.2
    rw [LDFA.runFrom_append] at h3
    change I.SafeFrom (I.A.runFrom (I.A.run x) w) y at h3
    rwa [hA] at h3
  · -- Absence of rejected proper prefixes in the target.
    intro i hi
    simp only [List.length_append] at hi
    by_cases hix : i ≤ x'.length
    · rw [← I.B.atCut_delete_left w' y' hix]
      exact hopen i (by simp; omega)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : x'.length ≤ i)
      rw [← I.B.atCut_delete y' hB k]
      exact hopen _ (by simp; omega)
  · rwa [← I.B.run_delete y' hB]

/-- Some head event has its spine cut at or past `c`. -/
def HeadFrom (u t : Word α) (c : ℕ) : Prop := ∃ s e, c ≤ s ∧ I.HeadEvent u t s e

end Deletion

/-! ## Structure of suffix-equal cut pairs -/

/-- Shifting aligned cuts forward by the same offset preserves suffix equality. -/
theorem aligned_shift {v v' : Word α} {s e j : ℕ} (h : Aligned v v' s e) (hsj : s ≤ j)
    (hj : j ≤ v.length) :
    e + (j - s) ≤ v'.length ∧ v.drop j = v'.drop (e + (j - s)) := by
  have hd := aligned_depth h
  refine ⟨by have he := h.right_le; omega, ?_⟩
  have hdrop : v.drop j = (v.drop s).drop (j - s) := by
    rw [List.drop_drop, Nat.add_sub_cancel' hsj]
  rw [hdrop, h.drop_eq, List.drop_drop]

/-- Alignment is symmetric in the two words and cuts. -/
theorem aligned_symm {v v' : Word α} {s e : ℕ} (h : Aligned v v' s e) : Aligned v' v e s :=
  ⟨h.right_le, h.left_le, h.drop_eq.symm⟩

section SuffixPairs

variable {ξ : ℕ → α} {p : ℕ}

/-- When the two periodic tails have unequal lengths, every aligned cut lies inside both periodic
tails. -/
theorem aligned_le_min (hp : LeastStreamPeriod ξ p) {u t : Word α} {ru rt s e : ℕ}
    (hu : PeriodicSplit ξ p u ru) (ht : PeriodicSplit ξ p t rt)
    (hne : u.length - ru ≠ t.length - rt) (hal : Aligned u t s e) :
    u.length - s ≤ u.length - ru ∧ u.length - s ≤ t.length - rt := by
  have hd := aligned_depth hal
  have hs := hal.left_le
  have he := hal.right_le
  have h := (PeriodicSplit.aligned_suffix_eq_iff (k := u.length - s) hp hu ht (by omega)
    (by omega)).mp (by
      rw [show u.length - (u.length - s) = s by omega,
        show t.length - (u.length - s) = e by omega]
      exact hal.drop_eq)
  rcases h with h | h
  · exact ⟨le_trans h (min_le_left _ _), le_trans h (min_le_right _ _)⟩
  · exact absurd h.1 hne

/-- Any target cut matching a spine aperiodic-prefix cut also lies in the target aperiodic prefix
at the same distance before the periodic split. -/
theorem partner_eq {u t : Word α} {ru rt : ℕ}
    (hu : PeriodicSplit ξ p u ru) (ht : PeriodicSplit ξ p t rt) {j e : ℕ}
    (hj : j < ru) (he : e ≤ t.length)
    (h : prepend (u.drop j) ξ = prepend (t.drop e) ξ) : e < rt ∧ rt - e = ru - j := by
  have hjl : j ≤ u.length := by have hlu := hu.le_length; omega
  have her : e < rt := by
    by_contra hc
    have hper := (ht.periodic_iff he).mpr (by omega)
    rw [← h] at hper
    have hge := (hu.periodic_iff hjl).mp hper
    omega
  exact ⟨her, (PeriodicSplit.prefix_length_eq hu ht hjl he h).symm⟩

/-- Symmetric version of `partner_eq` for a target aperiodic-prefix cut. -/
theorem partner_eq_target {u t : Word α} {ru rt : ℕ}
    (hu : PeriodicSplit ξ p u ru) (ht : PeriodicSplit ξ p t rt) {s e : ℕ}
    (he : e < rt) (hs : s ≤ u.length)
    (h : prepend (t.drop e) ξ = prepend (u.drop s) ξ) : s < ru ∧ ru - s = rt - e :=
  partner_eq ht hu he hs h

/-- An unpartnered aperiodic-prefix cut cannot be extended on the left to match any suffix of the
other word. -/
theorem unpartnered_ext (hp : LeastStreamPeriod ξ p) {v v' : Word α} {r j : ℕ}
    (hv : PeriodicSplit ξ p v r) (hj : j < r)
    (hun : ∀ e ≤ v'.length, prepend (v.drop j) ξ ≠ prepend (v'.drop e) ξ)
    {z : Word α} (k : ℕ) (hk : k ≤ v'.length) :
    prepend z (prepend (v.drop j) ξ) ≠ prepend (v'.drop k) ξ := by
  intro h
  rcases le_total z.length (v'.drop k).length with hl | hl
  · obtain ⟨_, h2⟩ := prepend_eq_prepend_le hl h
    rw [List.drop_drop] at h2
    exact hun _ (by simp at hl; omega) h2
  · obtain ⟨_, h2⟩ := prepend_eq_prepend_le hl h.symm
    have h3 := congrArg (fun f => fun i => f ((z.drop (v'.drop k).length).length + i)) h2
    simp only [shift_prepend_self] at h3
    have hper : StreamPeriod (prepend (v.drop j) ξ) p := by
      rw [← h3]
      exact streamPeriod_shift hp.2.1 _
    have hge := (hv.periodic_iff (by have hlv := hv.le_length; omega)).mp hper
    omega

end SuffixPairs

end TwoWordInstance

/-! ## Pump and non-mortal hole bounds -/

/-- Length bound of the pump for state counts `a, b, c, d` of `A, B, A', B'` and least period `p`:
the sum of the four deletion thresholds `acp`, `2abcd`, `ac`, `bd`, and the target-tail bound
`bp`. -/
def pumpBound (a b c d p : ℕ) : ℕ :=
  2 * a * b * c * d + a * c * p + b * p + a * c + b * d

/-- Pump capacity `2abcd + a²c + ab + ac + bd`, obtained by evaluating `pumpBound` at `p = a`. -/
def pumpCapacity (a b c d : ℕ) : ℕ :=
  2 * a * b * c * d + a * a * c + a * b + a * c + b * d

/-- For `p ≤ a`, the pump bound is at most the pump capacity. -/
theorem pumpBound_le_capacity {a b c d p : ℕ} (hpa : p ≤ a) :
    pumpBound a b c d p ≤ pumpCapacity a b c d := by
  unfold pumpBound pumpCapacity
  have h1 : a * c * p ≤ a * a * c := by
    rw [show a * a * c = a * c * a by ring]
    exact Nat.mul_le_mul_left _ hpa
  have h2 : b * p ≤ a * b := by
    rw [Nat.mul_comm a b]
    exact Nat.mul_le_mul_left _ hpa
  omega

/-- Cardinality decomposition of `pumpBound` into the four pigeonhole signature counts and
`|SB| * p`. -/
theorem pumpBound_card (SA SB SA' SB' : Type*) [Fintype SA] [Fintype SB] [Fintype SA']
    [Fintype SB'] (p : ℕ) :
    pumpBound (Fintype.card SA) (Fintype.card SB) (Fintype.card SA') (Fintype.card SB') p =
      Fintype.card (SA × SA' × Fin p) + Fintype.card (SA × SA' × SB × SB' × Bool) +
        Fintype.card (SA × SA') + Fintype.card (SB × SB') + Fintype.card SB * p := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pumpBound]
  ring

namespace TwoWordInstance

variable {SA SB SA' SB' : Type*} [Fintype SA] [Fintype SB]
  [Fintype SA'] [Fintype SB'] [DecidableEq SA] [DecidableEq SB]
  [DecidableEq SA'] [DecidableEq SB']
variable (I : TwoWordInstance α SA SB SA' SB')

/-- A target rejected first at its endpoint has a periodic tail strictly shorter than `|SB| * p`:
two periodic cuts with the same target state and congruent end distances modulo `p` would share the
remaining letters, causing an earlier cut to reach the rejected endpoint state. -/
theorem periodicEnd_lt {ξ : ℕ → α} {p : ℕ} (hp : LeastStreamPeriod ξ p) {t : Word α} {rt : ℕ}
    (ht : PeriodicSplit ξ p t rt) (hopen : I.ProperPrefixesUnrejected t)
    (hrej : I.B.run t ∈ I.rej) :
    t.length - rt < Fintype.card SB * p := by
  have htl := ht.le_length
  by_contra hc
  -- Find two periodic cuts with the same `B` state and congruent end distances modulo `p`.
  obtain ⟨d₁, d₂, hlt, hle, hf⟩ := exists_lt_map_eq (t.length - rt)
    (fun d => (I.B.atCut t (t.length - d), (⟨d % p, Nat.mod_lt _ hp.1⟩ : Fin p)))
    (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
  simp only [Prod.mk.injEq, Fin.mk.injEq] at hf
  obtain ⟨hfB, hfm⟩ := hf
  obtain ⟨i, hi⟩ : ∃ i, i = t.length - d₂ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j, j = t.length - d₁ := ⟨_, rfl⟩
  rw [← hi, ← hj] at hfB
  -- Matching infinite suffixes make `t.drop j` a prefix of `t.drop i`, reaching `B.run t` early.
  have heq : prepend (t.drop i) ξ = prepend (t.drop j) ξ := by
    subst hi hj
    exact ht.cut_eq hp (by omega) (by omega) (by omega) (by omega) (by
      rw [show t.length - (t.length - d₂) = d₂ by omega,
        show t.length - (t.length - d₁) = d₁ by omega]
      exact hfm.symm)
  have hjl : (t.drop j).length = d₁ := by simp; omega
  obtain ⟨hpre, -⟩ := prepend_eq_prepend_le (by simp; omega) heq.symm
  rw [hjl] at hpre
  have hcut : I.B.atCut t (i + d₁) = I.B.run t := by
    calc I.B.atCut t (i + d₁)
        = I.B.runFrom (I.B.atCut t i) ((t.drop i).take d₁) := by
          rw [LDFA.atCut, List.take_add, LDFA.run_append]
          rfl
      _ = I.B.runFrom (I.B.atCut t j) (t.drop j) := by rw [← hpre, hfB]
      _ = I.B.run t := by rw [LDFA.atCut, ← LDFA.run_append, List.take_append_drop]
  exact hopen (i + d₁) (by omega) (hcut ▸ hrej)

end TwoWordInstance

/-- Polynomial total-length bound for holes in the non-mortal cases:
`4 * max (12abcd) (pumpCapacity a b c d) + 6a`. -/
def pumpHoleBound (a b c d : ℕ) : ℕ :=
  4 * max (TwoWordInstance.preHoleBound a b c d) (pumpCapacity a b c d) + 6 * a

end DeciENSSE.Core.Words
