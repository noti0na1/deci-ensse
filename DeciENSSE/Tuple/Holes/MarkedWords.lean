import DeciENSSE.Tuple.Holes.SuffixMonitor

/-! # Marked words

The trie descent shortens stopped words and finite ray prefixes simultaneously. Words are lifted to
the alphabet `Option α`, where each moving ray prefix is terminated by the sentinel marker `none`
(`mark`). The *marked tuple* (`tuple`) places unmarked stopped words at stopped coordinates and
marker-terminated words at moving coordinates. Extending a table `T` to `Option α` by making `none`
act as the identity (`MarkedWords.table`) ensures that runs on marked words match runs on the
underlying unmarked words (`run_decode`, `run_take_mark`).

Appending terminal markers to the moving coordinates increases the depth by at most one
(`card_restLengths_tuple_le`). Every nonempty suffix of a marker-terminated word ends with `none`,
so whenever it occurs as a prefix of a test word `x`, it must end at the first occurrence of `none`
in `x`, contributing at most one additional length to `restLengths`.

## Main declarations

- `mark`, `MarkedWords.table`, `tuple`: marked words, extended table, and marked tuples.
- `decode_mark`, `decode_drop`, `mark_of_sublist`: decoding and structural characterization of
  marked words.
- `card_restLengths_tuple_le`: depth bound for the marked tuple.
-/

namespace DeciENSSE.Tuple.Holes.MarkedWords

open Readers Trie Finset

variable {α S : Type} {k : ℕ}

/-- Lift `w` to `Option α`, appending the terminal marker `none` when `last = true`. -/
def mark (w : List α) (last : Bool) : List (Option α) := w.map some ++ (if last then [none] else [])

/-- `mark w false` lifts `w` without a terminal marker. -/
@[simp] theorem mark_false (w : List α) : mark w false = w.map some := by simp [mark]

/-- `mark w true` lifts `w` and appends the terminal marker `none`. -/
@[simp] theorem mark_true (w : List α) : mark w true = w.map some ++ [none] := by simp [mark]

/-- Stripping markers recovers the underlying word. -/
theorem decode_mark (w : List α) (b : Bool) : (mark w b).filterMap id = w := by
  cases b <;> induction w <;> simp_all

/-- Dropping the first `a ≤ |w|` elements commutes with marking. -/
theorem drop_mark {w : List α} (b : Bool) {a : ℕ} (ha : a ≤ w.length) :
    (mark w b).drop a = mark (w.drop a) b := by
  simp only [mark, List.drop_append_of_le_length (by simpa using ha : a ≤ (w.map some).length),
    List.map_drop]

/-- Dropping `a` elements from a marked word and decoding equals dropping `a` elements from the
original word. -/
theorem decode_drop (w : List α) (b : Bool) (a : ℕ) :
    ((mark w b).drop a).filterMap id = w.drop a := by
  by_cases ha : a ≤ w.length
  · rw [drop_mark _ ha, decode_mark]
  · have hlen : (mark w b).length ≤ a := by cases b <;> simp <;> omega
    simp [List.drop_of_length_le hlen, List.drop_of_length_le (by omega : w.length ≤ a)]

/-- An unmarked word is a prefix of `mark y b` if and only if it is a prefix of `y`. -/
theorem map_prefix_mark_iff {x y : List α} {b : Bool} :
    x.map some <+: mark y b ↔ x <+: y := by
  constructor
  · intro h
    simpa only [← mark_false x, decode_mark] using h.filterMap id
  · rintro ⟨r, rfl⟩
    exact ⟨mark r b, by simp [mark, List.append_assoc]⟩

/-- One marker-terminated word is a prefix of another if and only if the underlying words are
equal. -/
theorem mark_prefix_mark_iff {x y : List α} :
    mark x true <+: mark y true ↔ x = y := by
  induction x generalizing y with
  | nil => cases y <;> simp
  | cons a x ih =>
    cases y with
    | nil => simp [mark_true]
    | cons b y => simp [mark_true, ← ih]

private theorem map_decode_of_no_marker {x : List (Option α)} (h : none ∉ x) :
    x = (x.filterMap id).map some := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    cases a with
    | none => simp at h
    | some b =>
      simpa only [List.filterMap_cons, id_eq, List.map_cons, List.cons.injEq, true_and] using
        ih (by simpa using h)

/-- Any subsequence of `mark w b` that retains the terminal marker whenever `b = true` is the
marked form of its decoded word. -/
theorem mark_of_sublist {w : List α} {b : Bool} {v : List (Option α)}
    (h : v.Sublist (mark w b)) (endMark : b = true → [none] <:+ v) :
    v = mark (v.filterMap id) b := by
  cases b with
  | false =>
    rw [mark_false]
    exact map_decode_of_no_marker fun hn => by simpa using h.subset hn
  | true =>
    rw [mark_true] at h
    obtain ⟨u, z, rfl, hu, hz⟩ := List.sublist_append_iff.mp h
    have ordinary : none ∉ u := fun hn => by simpa using hu.subset hn
    have marker : none ∈ u ++ z := (endMark rfl).subset (by simp)
    rcases List.sublist_singleton.mp hz with rfl | rfl
    · simp [ordinary] at marker
    · simpa using congrArg (· ++ [none]) (map_decode_of_no_marker ordinary)

/-- The table `T` extended to `Option α` by letting `none` act as the identity transition. -/
def table (T : Table α S k) : Table (Option α) S k where
  start := T.start
  step q a := a.elim q (T.step q)

/-- Running the marked table on `w` yields the same state as running `T` on the decoded word. -/
theorem run_decode (T : Table α S k) (p : S) (w : List (Option α)) :
    runFrom (table T).step p w = runFrom T.step p (w.filterMap id) := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simpa only [runFrom_cons, List.filterMap_cons, id_eq, table, Option.elim] using ih _

/-- The marked table shares the word-action bound of `T`. -/
theorem table_actions (T : Table α S k) {K : ℕ} (acts : ActionBound T.step K) :
    ActionBound (table T).step K := by
  obtain ⟨A, ha, h⟩ := acts
  exact ⟨A, ha, fun w => (funext (fun q => run_decode T q w)) ▸ h _⟩

/-- The state of the marked table at cut `a` of `mark w b` equals the state of `T` at cut `a`
of `w`. -/
theorem run_take_mark (T : Table α S k) (p : S) (w : List α) (b : Bool) (a : ℕ) :
    runFrom (table T).step p ((mark w b).take a) = runFrom T.step p (w.take a) := by
  rw [run_decode]
  by_cases h : a ≤ w.length
  · rw [mark, List.take_append_of_le_length (by simpa using h : a ≤ (w.map some).length),
      ← List.map_take]
    simp
  · have hw : (mark w b).length ≤ a := by cases b <;> simp <;> omega
    rw [List.take_of_length_le hw, decode_mark, List.take_of_length_le (by omega)]

/-- The marked tuple placing unmarked stopped words `W i` at `i ∈ F` and marker-terminated words
`texts i` at `i ∉ F`. -/
def tuple (W : Fin k → List α) (F : Finset (Fin k)) (texts : Fin k → List α) (i : Fin k) :
    List (Option α) :=
  if i ∈ F then mark (W i) false else mark (texts i) true

/-- If the stopped words of `W` have depth at most `C`, then `tuple W F texts` has total depth at
most `C + 1` over all coordinates. Any nonempty suffix of a moving word ends at the first `none`
marker in `x`, contributing at most one extra length. -/
theorem card_restLengths_tuple_le [DecidableEq α] {W : Fin k → List α} {F : Finset (Fin k)} {C : ℕ}
    (depth : ∀ x, (restLengths W F x).card ≤ C) (texts : Fin k → List α) (x : List (Option α)) :
    (restLengths (tuple W F texts) univ x).card ≤ C + 1 := by
  let e := x.idxOf none + 1
  have sub : restLengths (tuple W F texts) univ x ⊆
      insert e (restLengths W F (x.filterMap id)) := by
    intro d hd
    obtain ⟨hx, pos, i, _, hs⟩ := mem_filter.mp hd
    have dx : d ≤ x.length := Nat.lt_succ_iff.mp (mem_range.mp hx)
    have len : (x.take d).length = d := by simp [dx]
    have eqn := List.suffix_iff_eq_drop.mp hs
    rw [len] at eqn
    by_cases hi : i ∈ F
    · simp only [tuple, ite_eq_left hi, mark_false, List.length_map, ← List.map_drop] at eqn
      set s := (W i).drop ((W i).length - d)
      have sl : s.length = d := by simpa [eqn] using len
      have hp : s.map some <+: x := eqn ▸ List.take_prefix ..
      have hdec : s <+: x.filterMap id := by
        simpa only [← mark_false s, decode_mark] using hp.filterMap id
      have ds := hdec.length_le
      exact mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr (by omega), pos, i, hi,
        by rw [← sl, ← List.prefix_iff_eq_take.mp hdec]; exact List.drop_suffix ..⟩)
    · simp only [tuple, ite_eq_right hi] at eqn
      have cut : (mark (texts i) true).length - d ≤ (texts i).length := by simp; omega
      rw [drop_mark _ cut] at eqn
      obtain ⟨r, hr⟩ := List.take_prefix d x
      rw [eqn, mark_true, List.append_assoc] at hr
      apply mem_insert.mpr; left
      have ordinary (v : List α) : none ∉ v.map some := by simp
      dsimp only [e]
      rw [← hr, List.idxOf_append_of_notMem (ordinary _)]
      simpa [eqn] using len.symm
  exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right (depth _) 1))

end DeciENSSE.Tuple.Holes.MarkedWords
