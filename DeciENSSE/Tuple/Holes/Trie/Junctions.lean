import DeciENSSE.Tuple.Holes.Trie.Parsing
import DeciENSSE.Tuple.Holes.Trie.Reader
import DeciENSSE.Tuple.Holes.Trie.Paths

/-! # The junction monitor

Shortening a hole of the derived reader at the next level produces a shorter hole of block lists
that need not be linked; yet only linked block lists expand back to valid words. Each level
therefore runs the derived reader in parallel with the *junction monitor*, which verifies that the
front marker of every block matches the closing marker of the preceding block.

`Reader.check D ε init ok` forms the product of a transition reader `D` with an auxiliary monitor
automaton `ε` started at `init i` on coordinate `i`. Comparisons are evaluated by `D` after
forgetting the monitor state (`Reader.forget`), and an endpoint label is accepted only when `D`
accepts it and the monitor ends in a state satisfying `ok`. Its holes are precisely the holes of
`D` on which every coordinate's monitor run satisfies `ok` (`Reader.check_iff`).

The junction monitor (`Block.junctionStep`) tracks the closing marker of the last block read and
transitions to an absorbing failure state `none` upon any marker mismatch. Started from `some m`,
it avoids `none` if and only if the block list is linked from `m` (`Block.run_junction_iff`). Its
transition monoid has size at most `(|ι| + |μ|) * |μ| + 2` (`Block.actionBound_junction`), and
forming the direct product of two automata multiplies transition-monoid bounds
(`actionBound_product`).

## Main declarations

- `actionBound_product`: transition-monoid bound for a direct product of automata.
- `Reader.check`, `Reader.check_iff`: product of a transition reader with a monitor automaton.
- `Block.junctionStep`, `Block.run_junction_iff`, `Block.actionBound_junction`: the junction
  monitor and its transition-monoid bound.
-/

namespace DeciENSSE.Tuple.Holes.Trie

variable {ι α μ S Q : Type}

private theorem run_product (δ : S → α → S) (ε : Q → α → Q) (s : S × Q) (w : List α) :
    runFrom (fun p a => (δ p.1 a, ε p.2 a)) s w = (runFrom δ s.1 w, runFrom ε s.2 w) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih _

/-- The direct product of automata with transition-monoid bounds `K` and `L` has transition-monoid
bound `K * L`. -/
theorem actionBound_product {δ : S → α → S} {ε : Q → α → Q} {K L : ℕ}
    (hδ : ActionBound δ K) (hε : ActionBound ε L) :
    ActionBound (fun (p : S × Q) a => (δ p.1 a, ε p.2 a)) (K * L) := by
  classical
  obtain ⟨A, ha, hA⟩ := hδ
  obtain ⟨B, hb, hB⟩ := hε
  let f (p : (S → S) × (Q → Q)) (x : S × Q) := (p.1 x.1, p.2 x.2)
  refine ⟨(A ×ˢ B).image f, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul ha hb
  · intro w
    exact Finset.mem_image.mpr ⟨_, Finset.mk_mem_product (hA w) (hB w), funext fun s =>
      (run_product δ ε s w).symm⟩

namespace Reader

/-- Projection forgetting the monitor state from a product cut label. -/
def forget : Label ι α (S × Q) → Label ι α S := Sum.map id (Prod.map Prod.fst id)

/-- The product of transition reader `D` with monitor automaton `ε` started at `init`. Comparisons
are delegated to `D` via `forget`, and endpoint acceptance additionally requires the final monitor
state to satisfy `ok`. -/
def check (D : Reader ι α S) (ε : Q → α → Q) (init : ι → Q) (ok : Q → Prop) :
    Reader ι α (S × Q) where
  step p a := (D.step p.1 a, ε p.2 a)
  start i := (D.start i, init i)
  accepts i l := D.accepts i (forget l) ∧ ok (reached ε init (Sum.map id (Prod.map Prod.snd id) l))
  admits i j s t := D.admits i j (forget s) (forget t)
  admitsFinal i j s t := D.admitsFinal i j (forget s) (forget t)

private theorem enter_forget (δ : S → α → S) (ε : Q → α → Q) (s : S × Q)
    (l : Label ι α (S × Q)) (w : List α) :
    forget (enter (fun p a => (δ p.1 a, ε p.2 a)) s l w) = enter δ s.1 (forget l) w := by
  induction w generalizing s l with
  | nil => rfl
  | cons a w ih => exact ih _ _

private theorem monitor_final (D : Reader ι α S) (ε : Q → α → Q) (init : ι → Q)
    (ok : Q → Prop) (i : ι) (w : List α) :
    reached ε init (Sum.map id (Prod.map Prod.snd id) ((D.check ε init ok).last i w)) =
      runFrom ε (init i) w := by
  let E := D.check ε init ok
  have eq (l : Label ι α (S × Q)) :
      reached ε init (Sum.map id (Prod.map Prod.snd id) l) = (reached E.step E.start l).2 := by
    cases l <;> rfl
  rw [eq, E.reached_last]
  exact congrArg Prod.snd (run_product D.step ε (E.start i) w)

/-- The holes of `D.check ε init ok` are exactly the holes of `D` on which every coordinate's
monitor run terminates in a state satisfying `ok`. -/
theorem check_iff (D : Reader ι α S) (ε : Q → α → Q) (init : ι → Q) (ok : Q → Prop)
    (W : ι → List α) :
    (D.check ε init ok).IsHole W ↔ D.IsHole W ∧ ∀ i, ok (runFrom ε (init i) (W i)) := by
  let E := D.check ε init ok
  have final (i) : forget (E.last i (W i)) = D.last i (W i) :=
    enter_forget D.step ε (E.start i) (.inl i) _
  have lift (i) {t v} (ht : D.visits i (W i) t v) :
      ∃ l, E.visits i (W i) l v ∧ forget l = t := by
    obtain ⟨p, hp, rfl⟩ := ht
    exact ⟨_, ⟨p, hp, rfl⟩, enter_forget D.step ε (E.start i) (.inl i) p⟩
  have drop (i) {t v} (ht : E.visits i (W i) t v) : D.visits i (W i) (forget t) v := by
    obtain ⟨p, hp, rfl⟩ := ht
    exact ⟨p, hp, enter_forget D.step ε (E.start i) (.inl i) p⟩
  constructor
  · intro h
    refine ⟨⟨fun i => ?_, ?_, ?_⟩, fun i => ?_⟩
    · rw [← final]
      exact (h.eligible i).1
    · intro i j s t v w hs ht hn hp hadm
      obtain ⟨l, hl, rfl⟩ := lift _ hs
      obtain ⟨l', hl', rfl⟩ := lift _ ht
      exact h.proper i j l l' v w hl hl' hn hp hadm
    · intro i j s v hs hadm
      obtain ⟨l, hl, rfl⟩ := lift _ hs
      rw [← final] at hadm
      exact h.terminal i j l v hl hadm
    · rw [← monitor_final D ε init ok]
      exact (h.eligible i).2
  · rintro ⟨h, hok⟩
    refine ⟨fun i => ⟨?_, ?_⟩,
      fun i j s t v w hs ht => h.proper i j _ _ v w (drop i hs) (drop j ht), ?_⟩
    · rw [final]; exact h.eligible i
    · rw [monitor_final]; exact hok i
    · intro i j s v hs bad
      apply h.terminal i j _ _ (drop _ hs)
      rw [← final]
      exact bad

end Reader

namespace Block

variable [DecidableEq ι] [DecidableEq μ]

/-- Transition function of the junction monitor: from `some m`, a block with front marker `m`
advances to `some (.inr b.close)`, and any mismatch transitions to the absorbing failure state
`none`. -/
def junctionStep (p : Option (ι ⊕ μ)) (b : Block ι α μ) : Option (ι ⊕ μ) :=
  if p = some b.front then some (.inr b.close) else none

private theorem run_junction_none (B : List (Block ι α μ)) :
    runFrom junctionStep none B = none := by
  induction B with
  | nil => rfl
  | cons b B ih => simpa [runFrom_cons, junctionStep] using ih

/-- Started from `some m`, the junction monitor avoids failure if and only if the block list is
linked from `m`. -/
theorem run_junction_iff (m : ι ⊕ μ) (B : List (Block ι α μ)) :
    runFrom junctionStep (some m) B ≠ none ↔ Linked m B := by
  induction B generalizing m with
  | nil => simp [Linked]
  | cons b B ih =>
    by_cases he : b.front = m
    · simpa [runFrom_cons, junctionStep, Linked, he] using ih (.inr b.close)
    · simp [runFrom_cons, junctionStep, Linked, he, Ne.symm he, run_junction_none]

/-- The junction monitor has transition-monoid size at most `(|ι| + |μ|) * |μ| + 2`: every word
action is either the identity, the constant failure map, or a map sending a single `some m` to
`some (.inr n)` and all other states to `none`. -/
theorem actionBound_junction [Fintype ι] [Fintype μ] :
    ActionBound (junctionStep (ι := ι) (α := α) (μ := μ))
      ((Fintype.card ι + Fintype.card μ) * Fintype.card μ + 2) := by
  classical
  let test (p : (ι ⊕ μ) × μ) (x : Option (ι ⊕ μ)) :=
    if x = some p.1 then some (Sum.inr p.2 : ι ⊕ μ) else none
  let A := (Finset.univ : Finset ((ι ⊕ μ) × μ)).image test
  refine ⟨insert id (insert (fun _ => none) A), ?_, ?_⟩
  · have h := Finset.card_insert_le id (insert (fun _ => none) A)
    have h' := Finset.card_insert_le (fun _ => none) A
    have hA : A.card ≤ (Fintype.card ι + Fintype.card μ) * Fintype.card μ := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := test))
    omega
  · intro w
    induction w using List.reverseRecOn with
    | nil => exact Finset.mem_insert_self _ _
    | append_singleton B b ih =>
      have hcomp : (fun q => runFrom junctionStep q (B ++ [b])) =
          fun q => junctionStep (runFrom junctionStep q B) b :=
        funext fun q => runFrom_snoc ..
      rw [hcomp]
      rcases Finset.mem_insert.mp ih with hid | ih
      · have hq (q) : runFrom junctionStep q B = q := congrFun hid q
        simp only [hq]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨(b.front, b.close), Finset.mem_univ _, rfl⟩))
      · rcases Finset.mem_insert.mp ih with hnone | hA
        · have hq (q) : runFrom junctionStep q B = none := congrFun hnone q
          simp only [hq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr
            (Or.inl (funext fun _ => by simp [junctionStep])))
        · obtain ⟨⟨m, n⟩, _, hmn⟩ := Finset.mem_image.mp hA
          have hq (q) : runFrom junctionStep q B = test (m, n) q := (congrFun hmn q).symm
          simp only [hq]
          by_cases hmatch : b.front = .inr n
          · refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_image.mpr ⟨(m, b.close), Finset.mem_univ _, funext fun q => ?_⟩))
            by_cases h : q = some m <;> simp [test, junctionStep, h, hmatch]
          · refine Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (funext fun q => ?_)))
            by_cases h : q = some m <;> simp [test, junctionStep, h, Ne.symm hmatch]

end Block
end DeciENSSE.Tuple.Holes.Trie
