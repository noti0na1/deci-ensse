import Mathlib.Tactic.Ext
import DeciENSSE.Core.Automata.Saturation
import DeciENSSE.Core.Words.LDFA
import DeciENSSE.Tuple.Automata.Basic

/-! # Upper and lower powerset automata

The upper powerset automaton tracks prefixes consumed by pops; the lower powerset automaton tracks
prefixes produced by pushes. Both store finite sets of variables closed under saturation: upper
states are closed upward along `D` (`P_closed`), and lower states are closed downward (`Q_closed`).
`DeciENSSE.Core.Automata.Moves` proves their pushdown reachability characterizations, and
`DeciENSSE.Core.Mixed.Summaries` runs them on the signed translation of a full system.

## Main declarations

- `upper`, `lower`, `P`, `Q`: upper and lower powerset automata and their run summaries.
- `P_closed`, `Q_closed`: saturation closure of upper and lower summaries.
- `Atomic`, `Atomic.run`, `pstep_atomic`, `qstep_atomic`: union-preserving transitions and runs.
- `reachable`, `Atomic.mem_reachable`: all elements reachable from a start set, computed by
  saturation.
-/

namespace DeciENSSE.Core.Automata

open Words

section Atomic

variable {α W : Type*}

/-- A set transition `δ` is atomic (union-preserving) when every element of `δ S a` comes from a
single element of `S`. -/
def Atomic (δ : Finset W → α → Finset W) : Prop :=
  ∀ S a y, y ∈ δ S a ↔ ∃ x ∈ S, y ∈ δ {x} a

/-- Along an atomic transition, an element reached after reading a word `w` comes from a single
element of the initial set `S`. -/
theorem Atomic.run {δ : Finset W → α → Finset W} (h : Atomic δ)
    (S : Finset W) (w : List α) (y : W) :
    y ∈ Tuple.runFrom δ S w ↔ ∃ x ∈ S, y ∈ Tuple.runFrom δ {x} w := by
  induction w using List.reverseRecOn generalizing y with
  | nil => simp
  | append_singleton w a ih =>
    simp only [Tuple.runFrom_snoc]
    constructor
    · intro hy
      obtain ⟨z, hz, hzy⟩ := (h _ _ _).mp hy
      obtain ⟨x, hx, hxz⟩ := (ih z).mp hz
      exact ⟨x, hx, (h _ _ _).mpr ⟨z, hxz, hzy⟩⟩
    · rintro ⟨x, hx, hy⟩
      obtain ⟨z, hz, hzy⟩ := (h _ _ _).mp hy
      exact (h _ _ _).mpr ⟨z, (ih z).mpr ⟨x, hx, hz⟩, hzy⟩

/-- Along an atomic transition, if the set after reading `w` is nonempty, then the set after every
prefix `u` of `w` is also nonempty. -/
theorem Atomic.prefix_nonempty {δ : Finset W → α → Finset W} (h : Atomic δ)
    {S : Finset W} {u w : List α} (hp : u <+: w) (hn : (Tuple.runFrom δ S w).Nonempty) :
    (Tuple.runFrom δ S u).Nonempty := by
  obtain ⟨v, rfl⟩ := hp
  obtain ⟨y, hy⟩ := hn
  rw [Tuple.runFrom_append] at hy
  obtain ⟨x, hx, _⟩ := (h.run _ _ _).mp hy
  exact ⟨x, hx⟩

/-- All elements reachable from `S` under `δ`: the least superset of `S` closed under `δ · a`
for every letter `a`, computed by saturation in at most `|W|` rounds. -/
def reachable [Fintype α] [Fintype W] [DecidableEq W] (δ : Finset W → α → Finset W)
    (S : Finset W) : Finset W :=
  if h : Finset.univ.biUnion (δ S) ⊆ S then S else reachable δ (S ∪ Finset.univ.biUnion (δ S))
termination_by Fintype.card W - S.card
decreasing_by
  have hlt : S.card < (S ∪ Finset.univ.biUnion (δ S)).card :=
    Finset.card_lt_card (ssubset_iff_subset_not_subset.mpr ⟨Finset.subset_union_left,
      fun h' => h (Finset.union_subset_iff.mp h').2⟩)
  have hle := Finset.card_le_univ (S ∪ Finset.univ.biUnion (δ S))
  omega

section Reachable

variable [Fintype α] [Fintype W] [DecidableEq W] {δ : Finset W → α → Finset W}

/-- `reachable δ S` contains the initial set `S`. -/
theorem subset_reachable (δ : Finset W → α → Finset W) (S : Finset W) : S ⊆ reachable δ S := by
  fun_induction reachable δ S with
  | case1 => exact Finset.Subset.refl _
  | case2 _ _ ih => exact Finset.subset_union_left.trans ih

/-- `reachable δ S` is closed under transitions on every letter. -/
theorem reachable_closed (δ : Finset W → α → Finset W) (S : Finset W) (a : α) :
    δ (reachable δ S) a ⊆ reachable δ S := by
  fun_induction reachable δ S with
  | case1 S h => exact fun y hy => h (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hy⟩)
  | case2 _ _ ih => exact ih

private theorem Atomic.reachable_sound (h : Atomic δ) (S T : Finset W)
    (hT : ∀ x ∈ T, ∃ w, x ∈ Tuple.runFrom δ S w) :
    ∀ y ∈ reachable δ T, ∃ w, y ∈ Tuple.runFrom δ S w := by
  fun_induction reachable δ T with
  | case1 => exact hT
  | case2 T _ ih =>
    apply ih
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hT x hx
    · obtain ⟨a, -, hxa⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨z, hz, hzx⟩ := (h _ _ _).mp hxa
      obtain ⟨w, hw⟩ := hT z hz
      refine ⟨w ++ [a], ?_⟩
      rw [Tuple.runFrom_snoc]
      exact (h _ _ _).mpr ⟨z, hw, hzx⟩

/-- Along an atomic transition, `y ∈ reachable δ S` if and only if some run from `S` contains
`y`. -/
theorem Atomic.mem_reachable (h : Atomic δ) (S : Finset W) (y : W) :
    y ∈ reachable δ S ↔ ∃ w, y ∈ Tuple.runFrom δ S w := by
  constructor
  · exact h.reachable_sound S S (fun x hx => ⟨[], hx⟩) y
  · rintro ⟨w, hw⟩
    induction w using List.reverseRecOn generalizing y with
    | nil => exact subset_reachable δ S hw
    | append_singleton w a ih =>
      rw [Tuple.runFrom_snoc] at hw
      obtain ⟨x, hx, hxy⟩ := (h _ _ _).mp hw
      exact reachable_closed δ S a ((h _ _ _).mpr ⟨x, ih x hx, hxy⟩)

end Reachable

end Atomic

variable {n : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Variables derivably above `x` in `D χ`. -/
def up (χ : List (Lit n V)) (x : V) : Finset V :=
  Finset.univ.filter fun y => (x, y) ∈ D χ

/-- Variables derivably below `y` in `D χ`. -/
def down (χ : List (Lit n V)) (y : V) : Finset V :=
  Finset.univ.filter fun x => (x, y) ∈ D χ

/-- One transition of the upper powerset automaton along direction `i`. -/
def pstep (χ : List (Lit n V)) (S : Finset V) (i : Fin n) : Finset V :=
  Finset.univ.filter fun b => ∃ r ∈ S, ∃ l ∈ χ, ∃ p ∈ l.leFArgs?,
    p.1 = r ∧ (p.2 i, b) ∈ D χ

/-- One transition of the lower powerset automaton along direction `i`. -/
def qstep (χ : List (Lit n V)) (S : Finset V) (i : Fin n) : Finset V :=
  Finset.univ.filter fun a => ∃ r ∈ S, ∃ l ∈ χ, ∃ p ∈ l.fLeArgs?,
    p.2 = r ∧ (a, p.1 i) ∈ D χ

/-- The upper powerset automaton rooted at variable `x`. -/
def upper (χ : List (Lit n V)) (x : V) : LDFA (Fin n) (Finset V) := ⟨up χ x, pstep χ⟩

/-- The lower powerset automaton rooted at variable `y`. -/
def lower (χ : List (Lit n V)) (y : V) : LDFA (Fin n) (Finset V) := ⟨down χ y, qstep χ⟩

/-- Upper summary reached from `x` after reading `w`. -/
def P (χ : List (Lit n V)) (x : V) (w : List (Fin n)) : Finset V := (upper χ x).run w

/-- Lower summary reached from `y` after reading `w`. -/
def Q (χ : List (Lit n V)) (y : V) (w : List (Fin n)) : Finset V := (lower χ y).run w

/-- Membership in `up χ x` coincides with membership in `D χ`. -/
@[simp] theorem mem_up {χ : List (Lit n V)} {x y : V} : y ∈ up χ x ↔ (x, y) ∈ D χ := by
  simp [up]

/-- Membership in `down χ y` coincides with membership in `D χ`. -/
@[simp] theorem mem_down {χ : List (Lit n V)} {x y : V} : x ∈ down χ y ↔ (x, y) ∈ D χ := by
  simp [down]

/-- An upper transition is witnessed by a constructor upper bound `r ≤ f(bs)`. -/
@[simp] theorem mem_pstep {χ : List (Lit n V)} {S : Finset V} {i : Fin n} {b : V} :
    b ∈ pstep χ S i ↔ ∃ r ∈ S, ∃ bs, Lit.leF r bs ∈ χ ∧ (bs i, b) ∈ D χ := by
  simp only [pstep, Finset.mem_filter, Finset.mem_univ, true_and, exists_leFArgs_iff]
  simp [exists_and_left]

/-- A lower transition is witnessed by a constructor lower bound `f(as) ≤ r`. -/
@[simp] theorem mem_qstep {χ : List (Lit n V)} {S : Finset V} {i : Fin n} {a : V} :
    a ∈ qstep χ S i ↔ ∃ r ∈ S, ∃ as, Lit.fLe as r ∈ χ ∧ (a, as i) ∈ D χ := by
  simp only [qstep, Finset.mem_filter, Finset.mem_univ, true_and, exists_fLeArgs_iff]
  constructor
  · rintro ⟨r, hr, as, u, hl, rfl, hd⟩
    exact ⟨u, hr, as, hl, hd⟩
  · rintro ⟨r, hr, as, hl, hd⟩
    exact ⟨r, hr, as, r, hl, rfl, hd⟩

/-- The initial upper summary is `up χ x`. -/
@[simp] theorem P_nil (χ : List (Lit n V)) (x : V) : P χ x [] = up χ x := rfl

/-- The initial lower summary is `down χ x`. -/
@[simp] theorem Q_nil (χ : List (Lit n V)) (x : V) : Q χ x [] = down χ x := rfl

/-- Appending a letter performs one upper transition step. -/
@[simp] theorem P_snoc (χ : List (Lit n V)) (x : V) (w : List (Fin n)) (i : Fin n) :
    P χ x (w ++ [i]) = pstep χ (P χ x w) i := by
  simp [P, LDFA.run_eq_runFrom, LDFA.runFrom, upper]

/-- Appending a letter performs one lower transition step. -/
@[simp] theorem Q_snoc (χ : List (Lit n V)) (x : V) (w : List (Fin n)) (i : Fin n) :
    Q χ x (w ++ [i]) = qstep χ (Q χ x w) i := by
  simp [Q, LDFA.run_eq_runFrom, LDFA.runFrom, lower]

/-- The upper transition function is atomic. -/
theorem pstep_atomic (χ : List (Lit n V)) : Atomic (pstep χ) := by
  intro S a y
  simp

/-- The lower transition function is atomic. -/
theorem qstep_atomic (χ : List (Lit n V)) : Atomic (qstep χ) := by
  intro S a y
  simp

/-- An empty upper summary remains empty under every transition. -/
@[simp] theorem pstep_empty (χ : List (Lit n V)) (i : Fin n) : pstep χ ∅ i = ∅ := by
  ext
  simp

/-- Every upper summary is closed upward under `D χ`. -/
theorem P_closed {χ : List (Lit n V)} {x a b : V} {w : List (Fin n)}
    (ha : a ∈ P χ x w) (hab : (a, b) ∈ D χ) : b ∈ P χ x w := by
  cases w using List.reverseRecOn with
  | nil => exact mem_up.mpr (D_trans (mem_up.mp ha) hab)
  | append_singleton w i =>
    rw [P_snoc, mem_pstep] at ha ⊢
    obtain ⟨r, hr, bs, hl, hd⟩ := ha
    exact ⟨r, hr, bs, hl, D_trans hd hab⟩

/-- Every lower summary is closed downward under `D χ`. -/
theorem Q_closed {χ : List (Lit n V)} {y a b : V} {w : List (Fin n)}
    (ha : a ∈ Q χ y w) (hba : (b, a) ∈ D χ) : b ∈ Q χ y w := by
  cases w using List.reverseRecOn with
  | nil => exact mem_down.mpr (D_trans hba (mem_down.mp ha))
  | append_singleton w i =>
    rw [Q_snoc, mem_qstep] at ha ⊢
    obtain ⟨r, hr, as, hl, hd⟩ := ha
    exact ⟨r, hr, as, hl, D_trans hba hd⟩

/-- The upper automaton state at cut `s` is the upper summary of `w.take s`. -/
@[simp] theorem upper_atCut (χ : List (Lit n V)) (x : V) (w : List (Fin n)) (s : ℕ) :
    (upper χ x).atCut w s = P χ x (w.take s) := rfl

/-- The lower automaton state at cut `e` is the lower summary of `w.take e`. -/
@[simp] theorem lower_atCut (χ : List (Lit n V)) (y : V) (w : List (Fin n)) (e : ℕ) :
    (lower χ y).atCut w e = Q χ y (w.take e) := rfl

end DeciENSSE.Core.Automata
