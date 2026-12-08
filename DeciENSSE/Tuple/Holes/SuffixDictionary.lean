import DeciENSSE.Tuple.Readers.Basic

/-! # Suffix dictionaries and suffix nodes

To preserve the last `B` letters of every word during the trie descent, the descent operates on
the suffix monitor (`SuffixMonitor.table`), whose states are an Aho and Corasick style automaton
tracking dictionary suffixes together with the underlying reader state before the matched suffix.
This module constructs the dictionary and suffix-node transitions.

The *suffix dictionary* of a list of words (`suffixDictionary`) consists of the empty word and all
nonempty factors of their *terminal windows*, namely the suffixes of length `B` (or the whole word
when shorter). It is factor-closed and contains at most `1 + k * B ^ 2` words for `k` input words
(`card_suffixDictionary_le`).

For a dictionary `D`, the *suffix node* of a word `w` (`suffixNode`) pairs the longest suffix of
`w` belonging to `D` (`dictSuffix`) with the state reached by the table before that suffix. When
`D` contains the empty word and is prefix-closed, the suffix node updates deterministically on
each appended letter (`suffixNode_snoc`). Moreover, the suffix node determines the final state
after reading `w` (`runFrom_eq_suffixNode`), as well as every suffix of `w` in `D` and the state
immediately preceding it (`suffix_of_suffixNode_eq`).

## Main declarations

- `suffixDictionary`, `card_suffixDictionary_le`: the suffix dictionary and its cardinality bound.
- `dictSuffix`: longest suffix belonging to a dictionary.
- `suffixNode`, `suffixNodeStep`, `suffixNode_snoc`: suffix nodes and their deterministic update.
- `runFrom_eq_suffixNode`, `suffix_of_suffixNode_eq`: information determined by a suffix node.
-/

namespace DeciENSSE.Tuple.Holes.SuffixMonitor

open Readers

variable {α S : Type} {k : ℕ}

/-- `u ++ [b]` is a suffix of `w ++ [a]` if and only if `u` is a suffix of `w` and `b = a`. -/
theorem snoc_suffix_snoc_iff {u w : List α} {a b : α} :
    u ++ [b] <:+ w ++ [a] ↔ u <:+ w ∧ b = a := by
  constructor
  · rintro ⟨r, hr⟩
    rw [← List.append_assoc] at hr
    obtain ⟨h1, h2⟩ := List.append_inj' hr rfl
    exact ⟨⟨r, h1⟩, by simpa using h2⟩
  · rintro ⟨⟨r, rfl⟩, rfl⟩
    exact ⟨r, by simp⟩

/-- Every word factors into its prefix preceding a suffix `s` followed by `s`. -/
theorem take_append_suffix {s w : List α} (h : s <:+ w) :
    w.take (w.length - s.length) ++ s = w := by
  conv_rhs => rw [← List.take_append_drop (w.length - s.length) w]
  rw [← List.suffix_iff_eq_drop.mp h]

/-- Taking all but the last `m ≤ |b|` letters of `a ++ b` keeps `a` intact and trims `b`. -/
private theorem take_sub_of_eq_append {x a b : List α} {m : ℕ}
    (hx : x = a ++ b) (hm : m ≤ b.length) :
    x.take (x.length - m) = a ++ b.take (b.length - m) := by
  rw [hx, List.length_append, List.take_append, List.take_of_length_le (by omega)]
  congr 2
  omega

section Dictionary

variable [DecidableEq α]

/-- The finite set of nonempty factors of `w`. -/
def nonemptyFactors (w : List α) : Finset (List α) :=
  (Finset.range w.length).biUnion fun i =>
    (Finset.range (w.length - i)).image fun j => (w.drop i).take (j + 1)

/-- Membership characterization for `nonemptyFactors`. -/
theorem mem_nonemptyFactors {u w : List α} : u ∈ nonemptyFactors w ↔ u ≠ [] ∧ u <:+: w := by
  simp only [nonemptyFactors, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩
    refine ⟨?_, (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix⟩
    rw [← List.length_pos_iff, List.length_take, List.length_drop]
    omega
  · rintro ⟨hne, s, t, rfl⟩
    have hu := List.length_pos_iff.mpr hne
    refine ⟨s.length, by simp; omega, u.length - 1, by simp; omega, ?_⟩
    rw [show u.length - 1 + 1 = u.length by omega, List.append_assoc, List.drop_left,
      List.take_left]

/-- Every nonempty factor is determined by its starting index and positive length. -/
private theorem card_nonemptyFactors_le (w : List α) :
    (nonemptyFactors w).card ≤ w.length ^ 2 := by
  calc
    _ ≤ ∑ i ∈ Finset.range w.length, ((Finset.range (w.length - i)).image
        fun j => (w.drop i).take (j + 1)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Finset.range w.length, w.length := Finset.sum_le_sum fun i _ =>
      Finset.card_image_le.trans (by simp)
    _ = _ := by simp [pow_two]

/-- The suffix dictionary of `ts` with window length `B`: the empty word together with all nonempty
factors of the terminal length-`B` suffixes of words in `ts`. -/
def suffixDictionary (ts : List (List α)) (B : ℕ) : Finset (List α) :=
  insert [] (ts.toFinset.biUnion fun t => nonemptyFactors (t.drop (t.length - B)))

variable {ts : List (List α)} {B : ℕ}

/-- Membership characterization for `suffixDictionary`. -/
theorem mem_suffixDictionary {u : List α} :
    u ∈ suffixDictionary ts B ↔ u = [] ∨ ∃ t ∈ ts, u <:+: t.drop (t.length - B) := by
  simp only [suffixDictionary, Finset.mem_insert, Finset.mem_biUnion, List.mem_toFinset,
    mem_nonemptyFactors]
  by_cases hu : u = [] <;> simp [hu]

/-- The suffix dictionary always contains the empty word. -/
theorem nil_mem_suffixDictionary : ([] : List α) ∈ suffixDictionary ts B :=
  Finset.mem_insert_self _ _

/-- The suffix dictionary is closed under factors. -/
theorem mem_suffixDictionary_of_infix {u v : List α} (hv : v ∈ suffixDictionary ts B)
    (hu : u <:+: v) : u ∈ suffixDictionary ts B := by
  rcases mem_suffixDictionary.mp hv with rfl | ⟨t, ht, h⟩
  · exact mem_suffixDictionary.mpr (.inl (List.infix_nil.mp hu))
  · exact mem_suffixDictionary.mpr (.inr ⟨t, ht, hu.trans h⟩)

/-- Every suffix of length at most `B` of a word in `ts` lies in `suffixDictionary ts B`. -/
theorem mem_suffixDictionary_of_suffix {t p : List α} (ht : t ∈ ts) (hp : p <:+ t)
    (hpB : p.length ≤ B) : p ∈ suffixDictionary ts B := by
  have hpt := hp.length_le
  refine mem_suffixDictionary.mpr (.inr ⟨t, ht, (List.suffix_of_suffix_length_le hp
    (List.drop_suffix _ _) ?_).isInfix⟩)
  simp only [List.length_drop]
  omega

/-- The suffix dictionary of `ts` has cardinality at most `1 + |ts| * B ^ 2`, since each terminal
window of length at most `B` contributes at most `B ^ 2` nonempty factors. -/
theorem card_suffixDictionary_le (ts : List (List α)) (B : ℕ) :
    (suffixDictionary ts B).card ≤ 1 + ts.length * B ^ 2 := by
  apply (Finset.card_insert_le _ _).trans
  rw [Nat.add_comm 1]
  apply Nat.add_le_add_right
  calc
    _ ≤ ∑ t ∈ ts.toFinset, (nonemptyFactors (t.drop (t.length - B))).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ ts.toFinset, B ^ 2 := Finset.sum_le_sum fun t _ =>
      (card_nonemptyFactors_le _).trans (Nat.pow_le_pow_left (by simp; omega) 2)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (B ^ 2) ts.toFinset_card_le

end Dictionary

/-! ## Suffix nodes -/

section Nodes

variable [DecidableEq α] {D : Finset (List α)}

/-- The longest suffix of `w` belonging to `D`, or `[]` if none belongs to `D`. -/
def dictSuffix (D : Finset (List α)) : List α → List α
  | [] => []
  | a :: w => if a :: w ∈ D then a :: w else dictSuffix D w

/-- `dictSuffix D w` is always a suffix of `w`. -/
theorem dictSuffix_suffix (D : Finset (List α)) : ∀ w : List α, dictSuffix D w <:+ w
  | [] => List.suffix_refl _
  | a :: w => by
    rw [dictSuffix]
    split_ifs
    · exact List.suffix_refl _
    · exact (dictSuffix_suffix D w).trans (List.suffix_cons _ _)

/-- If `[] ∈ D`, then `dictSuffix D w ∈ D`. -/
theorem dictSuffix_mem (hD : [] ∈ D) : ∀ w : List α, dictSuffix D w ∈ D
  | [] => hD
  | a :: w => by
    rw [dictSuffix]
    split_ifs with h
    exacts [h, dictSuffix_mem hD w]

/-- Every suffix of `w` in `D` has length at most `|dictSuffix D w|`. -/
theorem length_le_length_dictSuffix : ∀ {w s : List α}, s <:+ w → s ∈ D →
    s.length ≤ (dictSuffix D w).length
  | [], s, hs, _ => by rw [List.suffix_nil.mp hs]; simp
  | a :: w, s, hs, hsD => by
    rw [dictSuffix]
    split_ifs with h
    · exact hs.length_le
    · rcases List.suffix_cons_iff.mp hs with rfl | hs
      · exact absurd hsD h
      · exact length_le_length_dictSuffix hs hsD

/-- Every suffix of `w` in `D` is a suffix of `dictSuffix D w`. -/
theorem suffix_dictSuffix {w s : List α} (hs : s <:+ w) (hsD : s ∈ D) : s <:+ dictSuffix D w :=
  List.suffix_of_suffix_length_le hs (dictSuffix_suffix D w) (length_le_length_dictSuffix hs hsD)

/-- Uniqueness characterization of `dictSuffix D w` as the longest suffix of `w` in `D`. -/
theorem dictSuffix_eq (hD : [] ∈ D) {w s : List α} (hs : s <:+ w) (hsD : s ∈ D)
    (hmax : ∀ r, r <:+ w → r ∈ D → r.length ≤ s.length) : dictSuffix D w = s := by
  have h1 := hmax _ (dictSuffix_suffix D w) (dictSuffix_mem hD w)
  have h2 := length_le_length_dictSuffix (D := D) hs hsD
  exact ((suffix_dictSuffix hs hsD).eq_of_length (by omega)).symm

/-- When `[] ∈ D` and `D` is prefix-closed, the longest suffix of `w ++ [a]` in `D` depends only on
`dictSuffix D w` and `a`. -/
theorem dictSuffix_snoc (hD : [] ∈ D) (hpre : ∀ u a, u ++ [a] ∈ D → u ∈ D) (w : List α)
    (a : α) : dictSuffix D (w ++ [a]) = dictSuffix D (dictSuffix D w ++ [a]) := by
  apply dictSuffix_eq hD ((dictSuffix_suffix D _).trans
    (snoc_suffix_snoc_iff.mpr ⟨dictSuffix_suffix D w, rfl⟩)) (dictSuffix_mem hD _)
  intro r hr hrD
  rcases List.eq_nil_or_concat r with rfl | ⟨r0, b, rfl⟩
  · simp
  · rw [List.concat_eq_append] at hr hrD ⊢
    obtain ⟨hr0, rfl⟩ := snoc_suffix_snoc_iff.mp hr
    exact length_le_length_dictSuffix
      (snoc_suffix_snoc_iff.mpr ⟨suffix_dictSuffix hr0 (hpre r0 _ hrD), rfl⟩) hrD

/-- The suffix node of `w` for dictionary `D`: the longest suffix of `w` in `D` paired with the
state of `T` reached from `q0` immediately before that suffix. -/
def suffixNode (T : Table α S k) (q0 : S) (D : Finset (List α)) (w : List α) : List α × S :=
  (dictSuffix D w, runFrom T.step q0 (w.take (w.length - (dictSuffix D w).length)))

/-- Deterministic transition function on suffix nodes. -/
def suffixNodeStep (T : Table α S k) (D : Finset (List α)) (n : List α × S) (a : α) :
    List α × S :=
  (dictSuffix D (n.1 ++ [a]),
    runFrom T.step n.2 ((n.1 ++ [a]).take (n.1.length + 1 - (dictSuffix D (n.1 ++ [a])).length)))

/-- When `[] ∈ D` and `D` is prefix-closed, suffix nodes update deterministically via
`suffixNodeStep`. -/
theorem suffixNode_snoc (T : Table α S k) (q0 : S) (hD : [] ∈ D)
    (hpre : ∀ u a, u ++ [a] ∈ D → u ∈ D) (w : List α) (a : α) :
    suffixNode T q0 D (w ++ [a]) = suffixNodeStep T D (suffixNode T q0 D w) a := by
  have hsnoc := dictSuffix_snoc hD hpre w a
  simp only [suffixNode, suffixNodeStep, ← hsnoc]
  refine Prod.ext rfl ?_
  have hs := dictSuffix_suffix D w
  have h2 : (dictSuffix D (w ++ [a])).length ≤ (dictSuffix D w ++ [a]).length := by
    rw [hsnoc]; exact (dictSuffix_suffix D _).length_le
  have e : w ++ [a] = w.take (w.length - (dictSuffix D w).length) ++ (dictSuffix D w ++ [a]) := by
    rw [← List.append_assoc, take_append_suffix hs]
  rw [take_sub_of_eq_append e h2, runFrom_append]
  simp

/-- The final state after reading `w` is recovered by reading the node's suffix from its stored
state. -/
theorem runFrom_eq_suffixNode (T : Table α S k) (q0 : S) (D : Finset (List α)) (w : List α) :
    runFrom T.step q0 w = runFrom T.step (suffixNode T q0 D w).2 (suffixNode T q0 D w).1 := by
  simp only [suffixNode]
  rw [← runFrom_append, take_append_suffix (dictSuffix_suffix D w)]

/-- Every suffix `p ∈ D` of `w` is a suffix of `(suffixNode T q0 D w).1`, and the state before `p`
is recovered directly from the suffix node. -/
theorem suffixNode_suffix (T : Table α S k) (q0 : S) {w p : List α} (hp : p <:+ w)
    (hpD : p ∈ D) :
    p <:+ (suffixNode T q0 D w).1 ∧
      runFrom T.step q0 (w.take (w.length - p.length)) =
        runFrom T.step (suffixNode T q0 D w).2
          ((suffixNode T q0 D w).1.take ((suffixNode T q0 D w).1.length - p.length)) := by
  have hps := suffix_dictSuffix hp hpD
  refine ⟨hps, ?_⟩
  simp only [suffixNode]
  rw [take_sub_of_eq_append (take_append_suffix (dictSuffix_suffix D w)).symm hps.length_le,
    runFrom_append]

/-- Two words with equal suffix nodes share the same suffixes in `D` and the same states
immediately preceding them. -/
theorem suffix_of_suffixNode_eq (T : Table α S k) (q0 : S) {w w' p : List α}
    (he : suffixNode T q0 D w = suffixNode T q0 D w') (hp : p <:+ w) (hpD : p ∈ D) :
    p <:+ w' ∧ runFrom T.step q0 (w'.take (w'.length - p.length)) =
      runFrom T.step q0 (w.take (w.length - p.length)) := by
  obtain ⟨h1, h2⟩ := suffixNode_suffix T q0 hp hpD
  rw [he] at h1 h2
  have hp' : p <:+ w' := h1.trans (dictSuffix_suffix D w')
  exact ⟨hp', (suffixNode_suffix T q0 hp' hpD).2.trans h2.symm⟩

end Nodes

end DeciENSSE.Tuple.Holes.SuffixMonitor
