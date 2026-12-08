import DeciENSSE.Core.Mixed.Unit.UnitDepth
import DeciENSSE.Core.Words.NonMortal
import DeciENSSE.Core.Words.Marked.Refinement

/-! # Charging comparable suffixes to signed variables

The depth of a word pair counts, for any test word `x`, the positive lengths `k` such that
`x.take k` is a suffix of either word. For a spine ending at a safe dead end of an atomic powerset
automaton and a target whose atomic summary empties after every next letter:

- Each proper suffix length on the spine is charged injectively to a variable from which the next
  letter of `x` hits `bad`, giving at most `|V| + 1` lengths (`spine_lengths_le`).
- Cutting the target at its last nonempty summary (`target_frontier`), each target suffix length
  crossing the cut is charged injectively to a variable whose summary along the crossing piece is
  nonempty, giving at most `|W|` lengths (`target_lengths_le`).

When the remaining target tail is a suffix of the spine, shorter target lengths are already spine
lengths, yielding total depth at most `|V| + |W| + 1` (`pair_depth_le`).

## Main declarations

- `lengths`: prefix lengths of a test word occurring as suffixes of a word.
- `spine_lengths_le`, `target_frontier`, `target_lengths_le`: charging bounds on spine and target.
- `pair_depth_le`: linear depth bound for a word pair.
-/

namespace DeciENSSE.Core.Mixed.HoleBound

open Core Core.Words Tuple Finset
open Core.Automata (Atomic)

/-- All lengths `k ≤ x.length` such that `x.take k` is a suffix of `w`. -/
def lengths {α : Type*} [DecidableEq α] (w x : List α) : Finset ℕ :=
  (range (x.length + 1)).filter fun k => x.take k <:+ w

/-- On a safe dead end, charging each proper length `k < x.length` with `x.take k <:+ u` to a
variable from which `x.take (k + 1)` hits `bad` is injective, giving at most `|V| + 1` lengths. -/
theorem spine_lengths_le {α V : Type*} [DecidableEq α] [Fintype V] [DecidableEq V]
    {δ : Finset V → α → Finset V} (atomic : Atomic δ)
    (S bad : Finset V) (u x : List α)
    (safe : ∀ p, p <+: u → ¬ (runFrom δ S p ∩ bad).Nonempty)
    (deadEnd : ∀ a, (runFrom δ S (u ++ [a]) ∩ bad).Nonempty) :
    (lengths u x).card ≤ Fintype.card V + 1 := by
  let F := (range x.length).filter fun k => x.take k <:+ u
  let label (k : ℕ) (v : V) := ∃ p, u = p ++ x.take k ∧ v ∈ runFrom δ S p ∧
    (runFrom δ {v} (x.take (k + 1)) ∩ bad).Nonempty
  have atoms : F.card ≤ Fintype.card V := by
    apply card_le_of_charge F label
    · intro k hk
      obtain ⟨hkl, p, hp⟩ := mem_filter.mp hk
      have hl := mem_range.mp hkl
      have eq : u ++ [x[k]] = p ++ x.take (k + 1) := by
        rw [← hp, List.take_succ_eq_append_getElem hl, List.append_assoc]
      obtain ⟨b, hb⟩ := deadEnd x[k]
      obtain ⟨hb, hbad⟩ := mem_inter.mp hb
      rw [eq, runFrom_append] at hb
      obtain ⟨v, hv, hrun⟩ := (atomic.run _ _ _).mp hb
      exact ⟨v, p, hp.symm, hv, b, mem_inter.mpr ⟨hrun, hbad⟩⟩
    · rintro m _ n _ lt v ⟨_, _, _, b, hb⟩ ⟨p, hu, hv, _⟩
      have pref : p ++ x.take (m + 1) <+: u := by
        rw [hu, List.prefix_append_right_inj]
        exact List.take_prefix_take_left lt
      apply safe _ pref
      obtain ⟨hr, hb⟩ := mem_inter.mp hb
      rw [runFrom_append]
      exact ⟨b, mem_inter.mpr ⟨(atomic.run _ _ _).mpr ⟨v, hv, hr⟩, hb⟩⟩
  have sub : lengths u x ⊆ insert x.length F := by
    intro k hk
    obtain ⟨hk, hs⟩ := mem_filter.mp hk
    have hlt := mem_range.mp hk
    by_cases he : k = x.length
    · exact mem_insert.mpr (Or.inl he)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_range.mpr (by omega), hs⟩))
  exact (card_le_card sub).trans ((card_insert_le ..).trans (by omega))

/-- Split `t` at its last cut with a nonempty summary (at or after `e`): the next letter of `t`
(or any letter if the cut is at the end) empties the summary. -/
theorem target_frontier {α V : Type*} {δ : Finset V → α → Finset V} (S : Finset V) (t : List α)
    {e : ℕ} (he : e ≤ t.length) (head : (runFrom δ S (t.take e)).Nonempty)
    (stop : ∀ a, runFrom δ S (t ++ [a]) = ∅) :
    ∃ v r, t = v ++ r ∧ r <:+ t.drop e ∧ (runFrom δ S v).Nonempty ∧
      ∀ a, r = [] ∨ [a] <+: r → runFrom δ S (v ++ [a]) = ∅ := by
  let F := (range (t.length + 1)).filter fun k => (runFrom δ S (t.take k)).Nonempty
  have mem : e ∈ F := mem_filter.mpr ⟨mem_range.mpr (by omega), head⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image F id ⟨e, mem⟩
  have ek : e ≤ k := hmax _ mem
  obtain ⟨hkl, hne⟩ := mem_filter.mp hk
  have kl := Nat.lt_succ_iff.mp (mem_range.mp hkl)
  refine ⟨t.take k, t.drop k, (List.take_append_drop ..).symm, ?_, hne, ?_⟩
  · exact List.suffix_of_suffix_length_le (List.drop_suffix ..) (List.drop_suffix ..)
      (by simp; omega)
  · intro a ha
    by_cases last : k = t.length
    · simpa [last] using stop a
    have pre : [a] <+: t.drop k := ha.resolve_left (by simpa using Nat.lt_of_le_of_ne kl last)
    have hp : t.take k ++ [a] <+: t := by
      obtain ⟨w, hw⟩ := pre
      exact ⟨w, by rw [List.append_assoc, hw, List.take_append_drop]⟩
    have eq : t.take k ++ [a] = t.take (k + 1) := by
      simpa [List.length_take, Nat.min_eq_left kl] using List.prefix_iff_eq_take.mp hp
    rw [eq]
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro h
    have hm := hmax (k + 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), h⟩)
    change k + 1 ≤ k at hm
    omega

/-- If `y ++ r <+: z ++ r` with `|y| < |z|`, the next letter `a` extending `y` inside `z` also
starts `r` whenever `r` is nonempty. -/
private theorem next_letter {α : Type*} {y z r : List α} (hp : y ++ r <+: z ++ r)
    (hl : y.length < z.length) :
    ∃ a, y ++ [a] <+: z ∧ (r = [] ∨ [a] <+: r) := by
  obtain ⟨w, hw⟩ := TwoWordInstance.prefix_append_cancel_common hp
  cases w with
  | nil => simp_all
  | cons a w =>
    subst z
    refine ⟨a, ⟨w, by simp⟩, ?_⟩
    rw [List.append_assoc, List.prefix_append_right_inj] at hp
    cases r with
    | nil => exact Or.inl rfl
    | cons b r =>
      obtain ⟨rfl, _⟩ := List.cons_prefix_cons.mp hp
      exact Or.inr ⟨r, rfl⟩

/-- Suffix lengths of `v ++ r` reaching at least across `r` are charged injectively to `V`, giving
at most `|V|` such lengths. -/
theorem target_lengths_le {α V : Type*} [DecidableEq α] [Fintype V]
    {δ : Finset V → α → Finset V} (atomic : Atomic δ)
    (S : Finset V) (v r x : List α) (live : (runFrom δ S v).Nonempty)
    (stop : ∀ a, r = [] ∨ [a] <+: r → runFrom δ S (v ++ [a]) = ∅) :
    ((lengths (v ++ r) x).filter (r.length ≤ ·)).card ≤ Fintype.card V := by
  let label (k : ℕ) (b : V) := ∃ p y, v = p ++ y ∧ x.take k = y ++ r ∧
    b ∈ runFrom δ S p ∧ (runFrom δ {b} y).Nonempty
  apply card_le_of_charge _ label
  · intro k hk
    obtain ⟨hk, hr⟩ := mem_filter.mp hk
    obtain ⟨hkl, hs⟩ := mem_filter.mp hk
    have kx := Nat.lt_succ_iff.mp (mem_range.mp hkl)
    obtain ⟨y, hy⟩ := List.suffix_of_suffix_length_le (List.suffix_append v r) hs (by simp [kx, hr])
    rw [← hy] at hs
    obtain ⟨p, hv⟩ := List.suffix_append_self_iff.mp hs
    obtain ⟨b, hb⟩ := live
    rw [← hv, runFrom_append] at hb
    obtain ⟨a, ha, hab⟩ := (atomic.run _ _ _).mp hb
    exact ⟨a, p, y, hv.symm, hy.symm, ha, b, hab⟩
  · rintro m hm n hn lt b ⟨p, y, hv, hy, hb, _⟩ ⟨_, z, _, hz, _, liveZ⟩
    have hm' := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp (mem_filter.mp hm).1).1)
    have hn' := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp (mem_filter.mp hn).1).1)
    have hl : y.length < z.length := by
      have h₁ := congrArg List.length hy
      have h₂ := congrArg List.length hz
      simp only [List.length_take, List.length_append, Nat.min_eq_left hm',
        Nat.min_eq_left hn'] at h₁ h₂
      omega
    have pref := List.take_prefix_take_left (l := x) lt.le
    rw [hy, hz] at pref
    obtain ⟨a, hpre, ha⟩ := next_letter pref hl
    obtain ⟨z₀, hz₀⟩ := atomic.prefix_nonempty hpre liveZ
    have wanted : z₀ ∈ runFrom δ S (v ++ [a]) := by
      rw [hv, List.append_assoc, runFrom_append]
      exact (atomic.run _ _ _).mpr ⟨b, hb, hz₀⟩
    simp [stop a ha] at wanted

/-- Combined depth bound for a spine at a safe dead end and a target sharing a suffix with the
spine: every test word has at most `|V| + |W| + 1` residual lengths. -/
theorem pair_depth_le {α : Type} {V W : Type*} [DecidableEq α] [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {δ : Finset V → α → Finset V} (lower : Atomic δ)
    {ε : Finset W → α → Finset W} (upper : Atomic ε)
    (S bad : Finset V) (T : Finset W) (u t x : List α)
    (safe : ∀ p, p <+: u → ¬ (runFrom δ S p ∩ bad).Nonempty)
    (deadEnd : ∀ a, (runFrom δ S (u ++ [a]) ∩ bad).Nonempty)
    {e : ℕ} (he : e ≤ t.length) (shared : t.drop e <:+ u)
    (head : (runFrom ε T (t.take e)).Nonempty) (stop : ∀ a, runFrom ε T (t ++ [a]) = ∅) :
    (Holes.restLengths (Marked.pair u t) univ x).card ≤ Fintype.card V + Fintype.card W + 1 := by
  obtain ⟨v, r, ht, hrs, live, out⟩ := target_frontier T t he head stop
  have bound := spine_lengths_le lower S bad u x safe deadEnd
  have bound' := target_lengths_le upper T v r x live out
  let F := (lengths (v ++ r) x).filter (r.length ≤ ·)
  have sub : Holes.restLengths (Marked.pair u t) univ x ⊆ lengths u x ∪ F := by
    intro k hk
    obtain ⟨hk, _, i, _, hs⟩ := mem_filter.mp hk
    by_cases hi : i = 0
    · exact mem_union_left _ (mem_filter.mpr ⟨hk, by simpa [Marked.pair, hi] using hs⟩)
    have ht' : x.take k <:+ v ++ r := by simpa [Marked.pair, hi, ht] using hs
    by_cases hr : r.length ≤ k
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hk, ht'⟩, hr⟩)
    · have hlen : (x.take k).length ≤ r.length := by simp; omega
      exact mem_union_left _ (mem_filter.mpr ⟨hk, (List.suffix_of_suffix_length_le ht'
        (List.suffix_append v r) hlen).trans (hrs.trans shared)⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (by dsimp [F]; omega))

end DeciENSSE.Core.Mixed.HoleBound
