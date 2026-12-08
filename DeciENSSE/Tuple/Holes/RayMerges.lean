import DeciENSSE.Tuple.Holes.MarkedWords
import DeciENSSE.Tuple.Holes.StemReplacement
import DeciENSSE.Tuple.Holes.Truncation

/-! # Replacing the stems of a periodic model

Two ray cuts *merge* when the infinite suffixes starting at those cuts are identical. The offsets
of a periodic model separate all admitted merges (`PeriodicModel`). This module gives sufficient
conditions for replacing both the stopped words and the pre-onset stem of every moving ray (for
example, by words shortened via trie descent) while preserving the periodic model structure
(`PeriodicModel.replace_stems`).

Trie descent acts on *buffered* tuples (`bufferedTuple`), which retain the stopped words and, at
each moving coordinate, the ray prefix extending `B` letters beyond the onset followed by a
terminal marker. The new buffered tuple is assumed to refine the original one (`Trie.Refines`):
every cut maps to a cut of the original with the same state, and every proper comparison lifts to
a comparison of the original with the same state pair.

A merge of two new rays at cuts at or beyond both onsets directly yields a merge of the original
rays shifted by the stem-length changes. A merge at cuts strictly before both onsets places both
cuts at equal distances before their respective onsets, so the buffered suffixes agree up to their
terminal markers; refinement lifts this comparison to original cuts at equal distances before their
markers, where the original rays merge as well. In both cases, shifting the original offsets by
the stem-length differences separates every new admitted merge.

## Main declarations

- `bufferedTuple`: marked tuple pairing stopped words with buffered ray prefixes.
- `PeriodicModel.replace_stems`: stem and stopped-word replacement preserves a periodic model.
-/

namespace DeciENSSE.Tuple.Holes

open Readers Readers.Table Words MarkedWords

variable {α S : Type} {k : ℕ} [DecidableEq α]
variable {M : StructuralReader α S k} {F : Finset (Fin k)} {W V : Fin k → List α}
variable {Ω R : Fin k → Ray α}

/-- The marked tuple placing `W i` at each stopped coordinate `i ∈ F` and the length-`L i` prefix
of `Ω i` followed by a terminal marker at each moving coordinate `i ∉ F`. -/
def bufferedTuple (W : Fin k → List α) (F : Finset (Fin k)) (Ω : Fin k → Ray α)
    (L : Fin k → ℕ) : Fin k → List (Option α) :=
  MarkedWords.tuple W F (fun i => streamPrefix (Ω i).stream (L i))

omit [DecidableEq α] in
private theorem moving_length {i : Fin k} (hi : i ∉ F) (L : Fin k → ℕ) :
    (bufferedTuple W F Ω L i).length = L i + 1 := by
  simp [bufferedTuple, tuple, hi]

omit [DecidableEq α] in
private theorem moving_cut {i : Fin k} (hi : i ∉ F) (L : Fin k → ℕ) (a : ℕ) :
    (table M.toTable).runPrefix (bufferedTuple W F Ω L) i a =
      rayState M (M.start i) (Ω i) (min a (L i)) := by
  simp only [runPrefix, bufferedTuple, tuple, ite_eq_right hi, run_take_mark,
    take_streamPrefix, rayState]
  rfl

omit [DecidableEq α] in
/-- Suppose the new rays merge at cuts `a` and `b` equidistant from the ends of their buffered
prefixes, and the original rays agree after the ends of theirs. Then marked-tuple refinement lifts
the comparison to cuts `a'` and `b'` equidistant from the ends of the original buffered prefixes,
carrying the same states and producing a merge of the original rays. -/
private theorem lift_marked_comparison {n o : Fin k → ℕ}
    (ref : Trie.Refines (table M.toTable) (bufferedTuple V F R n) (bufferedTuple W F Ω o))
    {i j : Fin k} (hi : i ∉ F) (hj : j ∉ F) {a b : ℕ} (ha : a ≤ n i) (hb : b ≤ n j)
    (dist : n i - a = n j - b) (same : ∀ t, (R i).stream (a + t) = (R j).stream (b + t))
    (after : ∀ t, (Ω i).stream (o i + t) = (Ω j).stream (o j + t)) :
    ∃ a' ≤ o i, ∃ b' ≤ o j, o i - a' = o j - b' ∧
      rayState M (M.start i) (R i) a = rayState M (M.start i) (Ω i) a' ∧
      rayState M (M.start j) (R j) b = rayState M (M.start j) (Ω j) b' ∧
      ∀ t, (Ω i).stream (a' + t) = (Ω j).stream (b' + t) := by
  have cmp : (bufferedTuple V F R n j).drop b <+: (bufferedTuple V F R n i).drop a := by
    simp only [bufferedTuple, tuple, ite_eq_right hi, ite_eq_right hj,
      drop_mark _ (by simpa using ha : a ≤ (streamPrefix (R i).stream (n i)).length),
      drop_mark _ (by simpa using hb : b ≤ (streamPrefix (R j).stream (n j)).length),
      mark_prefix_mark_iff]
    rw [drop_streamPrefix _ ha, drop_streamPrefix _ hb, dist]
    exact congrArg (fun f => streamPrefix f _) (funext fun t => (same t).symm)
  obtain ⟨x, hx, y, hy, cmp', sx, sy⟩ := ref.proper i j a b
    (by rw [moving_length hi]; omega) (by rw [moving_length hj]; omega) cmp
  have dx := cmp'.length_le
  simp only [List.length_drop, moving_length hi, moving_length hj] at dx hx hy
  have hx' : x ≤ o i := by omega
  have hy' : y ≤ o j := by omega
  simp only [bufferedTuple, tuple, ite_eq_right hi, ite_eq_right hj,
    drop_mark _ (by simpa using hx' : x ≤ (streamPrefix (Ω i).stream (o i)).length),
    drop_mark _ (by simpa using hy' : y ≤ (streamPrefix (Ω j).stream (o j)).length),
    mark_prefix_mark_iff] at cmp'
  have eqLen := congrArg List.length cmp'
  simp only [List.length_drop, length_streamPrefix] at eqLen
  have head := ((drop_streamPrefix_prefix_iff _ _ hy' hx').mp (by rw [cmp'])).2
  refine ⟨x, hx', y, hy', eqLen.symm, ?_, ?_, fun t => ?_⟩
  · simpa only [moving_cut hi, Nat.min_eq_left ha, Nat.min_eq_left hx'] using sx
  · simpa only [moving_cut hj, Nat.min_eq_left hb, Nat.min_eq_left hy'] using sy
  · by_cases ht : t < o j - y
    · exact (head t ht).symm
    · have h := after (t - (o j - y))
      rwa [show o i + (t - (o j - y)) = x + t by omega,
        show o j + (t - (o j - y)) = y + t by omega] at h

/-- Replacing the stopped words of a periodic model with `V` and the pre-onset stems of its moving
rays with `s` yields a periodic model, provided that: each `s i` matches the final letter and onset
state of `Ω i`; the new buffered tuple with buffer length `B` refines the original one; every new
stopped word is eligible; and all new stopped words and ray prefixes are safe against every new
stopped target. Different moving coordinates may shorten their stems by different amounts. -/
theorem PeriodicModel.replace_stems (P : PeriodicModel M W F Ω) (V s : Fin k → List α) (B : ℕ)
    (last : ∀ i ∉ F, (s i).getLast? = (Ω i).prefixBeforeOnset.getLast?)
    (split : ∀ i ∉ F, rayState M (M.start i) (replaceStem (Ω i) (s i)) (s i).length =
      rayState M (M.start i) (Ω i) (Ω i).onset)
    (ref : Trie.Refines (table M.toTable)
      (bufferedTuple V F (fun i => replaceStem (Ω i) (s i)) (fun i => (s i).length + B))
      (bufferedTuple W F Ω (fun i => (Ω i).onset + B)))
    (eligible : ∀ i ∈ F, M.Eligible V i)
    (safe : ∀ i j, j ∈ F → ∀ n, SafeAgainst M (M.start i)
      (rayTuple V F (fun i => replaceStem (Ω i) (s i)) (fun _ => n) i) (M.start j) (V j)) :
    PeriodicModel M V F (fun i => replaceStem (Ω i) (s i)) := by
  set R := fun i => replaceStem (Ω i) (s i)
  have state (i) (hi : i ∉ F) (t) : rayState M (M.start i) (R i) ((s i).length + t) =
      rayState M (M.start i) (Ω i) ((Ω i).onset + t) :=
    replaceStem_state M _ _ _ (split i hi) t
  refine ⟨eligible, ?_, ?_, safe, ?_⟩
  -- Liveness: cuts inside the stem lift via refinement; later cuts match the original ray.
  · intro i hi a
    by_cases h : (s i).length ≤ a
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [state i hi]
      exact P.live i hi _
    · obtain ⟨x, _, hx⟩ := ref.visit i a (by rw [moving_length hi]; omega)
      rw [moving_cut hi, moving_cut hi, Nat.min_eq_left (by omega)] at hx
      exact hx ▸ P.live i hi _
  -- Rejection: the new ray visits all states of the original ray at and beyond its onset.
  · intro i hi
    obtain ⟨a, ha⟩ := P.rejected i hi
    let t := max a (Ω i).onset - (Ω i).onset
    refine ⟨(s i).length + t, ?_⟩
    rw [state i hi, show (Ω i).onset + t = max a (Ω i).onset by omega]
    exact P.rejected_mono hi (le_max_left a (Ω i).onset) ha
  -- Offsets: shift the original offsets by each coordinate's stem-length change.
  · obtain ⟨v, old⟩ := P.offsets
    refine ⟨fun i => v i + (s i).length - (Ω i).onset, fun i hi j hj a b adm same => ?_⟩
    have cases := Ray.suffix_eq_cases same
    rw [show (R i).onset = (s i).length from replaceStem_onset _ _ (last i hi),
      show (R j).onset = (s j).length from replaceStem_onset _ _ (last j hj)] at cases
    rcases cases with ⟨hai, hbj⟩ | ⟨hai, dist⟩
    -- Case 1: both cuts lie at or beyond the stem ends, giving a direct merge of the original rays.
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hai
      obtain ⟨v', rfl⟩ := Nat.exists_eq_add_of_le hbj
      rw [state i hi, state j hj] at adm
      have same' (t) : (Ω i).stream ((Ω i).onset + u + t) =
          (Ω j).stream ((Ω j).onset + v' + t) := by
        simpa only [Nat.add_assoc, R, replaceStem_stream] using same t
      have h := old i hi j hj _ _ adm same'
      push_cast at h ⊢
      omega
    -- Case 2: both cuts lie strictly inside the stems; lift the comparison of buffered prefixes.
    · have hbj : b < (s j).length := by omega
      have after (t) : (Ω i).stream ((Ω i).onset + B + t) = (Ω j).stream ((Ω j).onset + B + t) := by
        have he := same ((s i).length - a + (B + t))
        rw [show a + ((s i).length - a + (B + t)) = (s i).length + (B + t) by omega,
          show b + ((s i).length - a + (B + t)) = (s j).length + (B + t) by omega] at he
        simpa only [R, replaceStem_stream, Nat.add_assoc] using he
      obtain ⟨x, hx, y, hy, deq, sx, sy, equal⟩ := lift_marked_comparison ref hi hj
        (by omega) (by omega) (by omega) same after
      rw [sx, sy] at adm
      have h := old i hi j hj _ _ adm equal
      dsimp only at deq hx hy ⊢
      omega

end DeciENSSE.Tuple.Holes
