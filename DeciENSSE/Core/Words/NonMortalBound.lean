import Mathlib.Tactic.Ring
import DeciENSSE.Core.Words.NonMortalLasso

/-! # Finite pre-hole automata

A finite two-tape graph recognizes pre-holes whose spine ends in a prescribed set of states
(`TwoWordInstance.preHoleGraph_correct`). Loop erasure on this graph bounds both words of a short
pre-hole by `preHoleBound = 12 * |SA| * |SB| * |SA'| * |SB'|` (`exists_short_preHole`), yielding an
executable existence test (`preHoleExistsDecidable`).

## Main declarations

- `TwoTapeGraph`, `TwoTapeGraph.exists_short_accepts`: two-tape automata and loop-erasure bound.
- `aligned_empty`, `aligned_snoc`, `TwoWordInstance.HasAlignedPair`: aligned cut pairs under
  appending letters.
- `TwoWordInstance.PreHolePhase`, `TwoWordInstance.PreHoleNode`, `TwoWordInstance.preHoleGraph`:
  the right-aligned product graph recognizing pre-holes.
- `TwoWordInstance.preHoleGraph_correct`, `TwoWordInstance.exists_short_preHole`,
  `TwoWordInstance.preHoleExistsDecidable`: correctness, length bound, and decidability.
-/

namespace DeciENSSE.Core.Words

variable {α : Type*}

/-! ## Two-tape graphs and loop erasure -/

/-- A directed graph whose edges read at most one letter on each tape (`none` denotes a silent
step). Alignment between the two tapes is enforced by graph structure, such as the phase in
`TwoWordInstance.preHoleGraph`. -/
structure TwoTapeGraph (α : Type*) (V : Type*) where
  /-- Labeled directed edges; `none` is a silent tape step. -/
  edge : V → V → Option α → Option α → Prop
  /-- Initial vertices. -/
  initial : V → Prop
  /-- Accepting vertices. -/
  final : V → Prop

namespace TwoTapeGraph

variable {V : Type*} (G : TwoTapeGraph α V)

/-- A finite walk of labeled two-tape transitions. -/
inductive Walk (a : V) : V → Type _
  | nil : Walk a a
  | snoc {b c : V} (p : Walk a b) (x y : Option α) (h : G.edge b c x y) : Walk a c

namespace Walk

variable {G} {a b c : V}

/-- Vertices visited along a walk, including both endpoints. -/
def nodes : {b : V} → G.Walk a b → List V
  | _, .nil => [a]
  | b, .snoc p _ _ _ => p.nodes ++ [b]

/-- Word read on the left tape along a walk. -/
def left : {b : V} → G.Walk a b → Word α
  | _, .nil => []
  | _, .snoc p x _ _ => p.left ++ x.toList

/-- Word read on the right tape along a walk. -/
def right : {b : V} → G.Walk a b → Word α
  | _, .nil => []
  | _, .snoc p _ y _ => p.right ++ y.toList

/-- Each tape reads strictly fewer letters than the number of visited vertices. -/
theorem length_bounds (p : G.Walk a b) :
    p.left.length < p.nodes.length ∧ p.right.length < p.nodes.length := by
  induction p with
  | nil => simp [left, right, nodes]
  | snoc p x y _ ih =>
    cases x <;> cases y <;> simp_all [left, right, nodes] <;> omega

/-- Every visited vertex is reached by a prefix walk. -/
theorem prefix_of_mem (p : G.Walk a b) (hc : c ∈ p.nodes) :
    ∃ q : G.Walk a c, q.nodes.IsPrefix p.nodes := by
  induction p with
  | nil =>
    have hca : c = a := by simpa [nodes] using hc
    subst c
    exact ⟨.nil, List.prefix_rfl⟩
  | @snoc b d p x y h ih =>
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨q, hq⟩ := ih hc
      exact ⟨q, hq.trans (List.prefix_append _ _)⟩
    · have hcd : c = d := by simpa using hc
      subst c
      exact ⟨.snoc p x y h, List.prefix_rfl⟩

/-- Loop erasure: every walk between `a` and `b` yields a simple walk with no repeated vertex. -/
theorem exists_simple (p : G.Walk a b) : ∃ q : G.Walk a b, q.nodes.Nodup := by
  classical
  induction p with
  | nil => exact ⟨.nil, by simp [nodes]⟩
  | @snoc b c p x y h ih =>
    obtain ⟨q, hq⟩ := ih
    by_cases hc : c ∈ q.nodes
    · obtain ⟨r, hr⟩ := q.prefix_of_mem hc
      exact ⟨r, hq.sublist hr.sublist⟩
    · refine ⟨.snoc q x y h, ?_⟩
      simp [nodes, List.nodup_append, hq]
      intro v hv he
      exact hc (he ▸ hv)

end Walk

/-- A two-tape graph accepts `(u, t)` when some walk from an initial vertex to a final vertex reads
`u` on the left tape and `t` on the right tape. -/
def Accepts (u t : Word α) : Prop :=
  ∃ a b, G.initial a ∧ G.final b ∧ ∃ p : G.Walk a b, p.left = u ∧ p.right = t

/-- Every accepted pair has an accepted pair with both words strictly shorter than `|V|`. -/
theorem exists_short_accepts [Fintype V] {u t : Word α} (h : G.Accepts u t) :
    ∃ v w, G.Accepts v w ∧ v.length < Fintype.card V ∧ w.length < Fintype.card V := by
  classical
  obtain ⟨a, b, ha, hb, p, _, _⟩ := h
  obtain ⟨q, hq⟩ := p.exists_simple
  have hcard : q.nodes.length ≤ Fintype.card V := by
    simpa using List.Nodup.length_le_card hq
  exact ⟨q.left, q.right, ⟨a, b, ha, hb, q, rfl, rfl⟩,
    lt_of_lt_of_le q.length_bounds.1 hcard,
    lt_of_lt_of_le q.length_bounds.2 hcard⟩

end TwoTapeGraph

/-! ## Aligned pairs under appending letters -/

open TwoWordInstance in
/-- When one word is empty, only the terminal cuts are aligned. -/
theorem aligned_empty (u t : Word α) (s e : ℕ) :
    (Aligned u [] s e ↔ s = u.length ∧ e = 0) ∧
    (Aligned [] t s e ↔ s = 0 ∧ e = t.length) := by
  constructor
  · constructor
    · rintro ⟨hs, he, hd⟩
      have he0 : e = 0 := Nat.le_zero.mp he
      have hnil : u.drop s = [] := by simpa using hd
      exact ⟨by have hle := List.drop_eq_nil_iff.mp hnil; omega, he0⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨le_rfl, le_rfl, by simp⟩
  · constructor
    · rintro ⟨hs, he, hd⟩
      have hs0 : s = 0 := Nat.le_zero.mp hs
      have hnil : t.drop e = [] := by simpa using hd.symm
      exact ⟨hs0, by have hle := List.drop_eq_nil_iff.mp hnil; omega⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨le_rfl, le_rfl, by simp⟩

open TwoWordInstance in
/-- Appending letters to both words either forms the terminal aligned pair or preserves an earlier
aligned pair when the appended letters match. -/
theorem aligned_snoc (u t : Word α) (c d : α) (s e : ℕ) :
    Aligned (u ++ [c]) (t ++ [d]) s e ↔
      (s = u.length + 1 ∧ e = t.length + 1) ∨ (c = d ∧ Aligned u t s e) := by
  constructor
  · rintro ⟨hs, he, hd⟩
    have hlen := congrArg List.length hd
    simp only [List.length_drop, List.length_append, List.length_singleton] at hs he hlen
    by_cases hsu : s ≤ u.length
    · have het : e ≤ t.length := by omega
      rw [List.drop_append_of_le_length hsu, List.drop_append_of_le_length het] at hd
      have hlast : c = d := by
        have hh := congrArg List.getLast? hd
        simpa using hh
      subst d
      exact Or.inr ⟨rfl, hsu, het, List.append_cancel_right hd⟩
    · exact Or.inl ⟨by omega, by omega⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, hs, he, hd⟩)
    · exact ⟨by simp, by simp, by simp⟩
    · refine ⟨by simp; omega, by simp; omega, ?_⟩
      simp only [List.drop_append_of_le_length hs, List.drop_append_of_le_length he, hd]

namespace TwoWordInstance

/-- Existence of aligned cuts whose automaton states satisfy a binary relation `R`. -/
def HasAlignedPair {S T : Type*} (M : LDFA α S) (N : LDFA α T)
    (R : S → T → Prop) (u t : Word α) : Prop :=
  ∃ s ≤ u.length, ∃ e ≤ t.length,
    u.drop s = t.drop e ∧ R (M.atCut u s) (N.atCut t e)

/-- Existence of a related aligned pair is decidable on finite words. -/
instance [DecidableEq α] {S T : Type*} (M : LDFA α S) (N : LDFA α T)
    (R : S → T → Prop) [DecidableRel R] (u t : Word α) :
    Decidable (HasAlignedPair M N R u t) :=
  inferInstanceAs
    (Decidable (∃ s ≤ u.length, ∃ e ≤ t.length,
      u.drop s = t.drop e ∧ R (M.atCut u s) (N.atCut t e)))

/-- When the target is empty, only the terminal cuts can form a related aligned pair. -/
theorem hasAlignedPair_nil_right {S T : Type*} (M : LDFA α S) (N : LDFA α T)
    (R : S → T → Prop) (u : Word α) :
    HasAlignedPair M N R u [] ↔ R (M.run u) N.start := by
  constructor
  · rintro ⟨s, hs, e, he, hd, hr⟩
    obtain ⟨rfl, rfl⟩ := (aligned_empty u [] s e).1.mp ⟨hs, he, hd⟩
    simpa [LDFA.atCut] using hr
  · intro h
    exact ⟨u.length, le_rfl, 0, le_rfl, by simp, by simpa [LDFA.atCut] using h⟩

/-- When the spine is empty, only the terminal cuts can form a related aligned pair. -/
theorem hasAlignedPair_nil_left {S T : Type*} (M : LDFA α S) (N : LDFA α T)
    (R : S → T → Prop) (t : Word α) :
    HasAlignedPair M N R [] t ↔ R M.start (N.run t) := by
  have hswap : HasAlignedPair M N R [] t ↔ HasAlignedPair N M (fun b a => R a b) t [] := by
    constructor <;> rintro ⟨s, hs, e, he, hd, hr⟩
    · exact ⟨e, he, s, hs, hd.symm, hr⟩
    · exact ⟨e, he, s, hs, hd.symm, hr⟩
  exact hswap.trans (hasAlignedPair_nil_right N M _ t)

/-- Appending matching last letters preserves earlier related aligned pairs; unequal last letters
reset alignment to the new endpoints. -/
theorem hasAlignedPair_snoc {S T : Type*} (M : LDFA α S) (N : LDFA α T)
    (R : S → T → Prop) (u t : Word α) (c d : α) :
    HasAlignedPair M N R (u ++ [c]) (t ++ [d]) ↔
      R (M.run (u ++ [c])) (N.run (t ++ [d])) ∨
        (c = d ∧ HasAlignedPair M N R u t) := by
  constructor
  · rintro ⟨s, hs, e, he, hd, hr⟩
    rcases (aligned_snoc u t c d s e).mp ⟨hs, he, hd⟩ with ⟨rfl, rfl⟩ | ⟨rfl, hs, he, hd⟩
    · have hu : (u ++ [c]).take (u.length + 1) = u ++ [c] := List.take_of_length_le (by simp)
      have ht : (t ++ [d]).take (t.length + 1) = t ++ [d] := List.take_of_length_le (by simp)
      exact Or.inl (by simpa only [LDFA.atCut, hu, ht] using hr)
    · exact Or.inr ⟨rfl, s, hs, e, he, hd,
        by simpa [LDFA.atCut_append _ _ _ hs, LDFA.atCut_append _ _ _ he] using hr⟩
  · rintro (h | ⟨rfl, s, hs, e, he, hd, hr⟩)
    · exact ⟨_, le_rfl, _, le_rfl, by simp, by simpa only [LDFA.atCut, List.take_length] using h⟩
    · obtain ⟨hs', he', hd'⟩ := (aligned_snoc u t c c s e).mpr (Or.inr ⟨rfl, hs, he, hd⟩)
      exact ⟨s, hs', e, he', hd',
        by simpa [LDFA.atCut_append _ _ _ hs, LDFA.atCut_append _ _ _ he] using hr⟩

/-! ## Forward two-tape graph for pre-holes -/

/-- Phase of a right-aligned two-tape pre-hole walk. -/
inductive PreHolePhase : Type
  /-- Reading only the spine prefix (target is still empty). -/
  | spineOnly
  /-- Reading only the target prefix (spine is still empty). -/
  | targetOnly
  /-- Reading both tapes synchronously. -/
  | sync
  deriving DecidableEq

/-- Equivalence between `PreHolePhase` and `Fin 3`. -/
def preHolePhaseEquiv : PreHolePhase ≃ Fin 3 where
  toFun
    | .spineOnly => 0
    | .targetOnly => 1
    | .sync => 2
  invFun
    | ⟨0, _⟩ => .spineOnly
    | ⟨1, _⟩ => .targetOnly
    | ⟨2, _⟩ => .sync
  left_inv
    | .spineOnly | .targetOnly | .sync => rfl
  right_inv
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl

/-- `PreHolePhase` has cardinality `3`. -/
instance : Fintype PreHolePhase := Fintype.ofEquiv (Fin 3) preHolePhaseEquiv.symm

/-- Vertex of the pre-hole graph: the four current automaton states, Boolean flags tracking
aligned head and admitted pairs, and the walk phase. -/
structure PreHoleNode (SA SB SA' SB' : Type*) where
  a : SA
  b : SB
  a' : SA'
  b' : SB'
  hasHead : Bool
  hasAdmit : Bool
  phase : PreHolePhase

/-- Pre-hole length bound: `12 * a * b * c * d` (vertex count of `preHoleGraph`). -/
abbrev preHoleBound (a b c d : ℕ) : ℕ := 12 * a * b * c * d

section PreHoleNodeCard

variable {SA SB SA' SB' : Type*} [Fintype SA] [Fintype SB] [Fintype SA'] [Fintype SB']

/-- Product equivalence for `PreHoleNode`. -/
def preHoleNodeEquiv :
    PreHoleNode SA SB SA' SB' ≃ SA × SB × SA' × SB' × Bool × Bool × PreHolePhase where
  toFun p := (p.a, p.b, p.a', p.b', p.hasHead, p.hasAdmit, p.phase)
  invFun
    | (a, b, a', b', h, g, ph) => ⟨a, b, a', b', h, g, ph⟩
  left_inv p := by cases p; rfl
  right_inv
    | (_, _, _, _, _, _, _) => rfl

/-- `PreHoleNode` is finite. -/
instance : Fintype (PreHoleNode SA SB SA' SB') :=
  Fintype.ofEquiv _ preHoleNodeEquiv.symm

/-- Exact vertex count of the forward pre-hole graph. -/
theorem card_preHoleNode : Fintype.card (PreHoleNode SA SB SA' SB') =
    preHoleBound (Fintype.card SA) (Fintype.card SB) (Fintype.card SA') (Fintype.card SB') := by
  rw [Fintype.card_congr (preHoleNodeEquiv (SA := SA) (SB := SB) (SA' := SA') (SB' := SB'))]
  have hph : Fintype.card PreHolePhase = 3 := by
    rw [Fintype.card_congr preHolePhaseEquiv, Fintype.card_fin]
  simp only [Fintype.card_prod, Fintype.card_bool, hph, preHoleBound]
  ring

end PreHoleNodeCard

section PreHoleGraph

variable {SA SB SA' SB' : Type*} [Fintype SA] [Fintype SB]
  [Fintype SA'] [Fintype SB'] [DecidableEq SA] [DecidableEq SB]
  [DecidableEq SA'] [DecidableEq SB']
variable (I : TwoWordInstance α SA SB SA' SB')

/-- No proper prefix of `t` reaches a rejected target state. -/
def ProperPrefixesUnrejected (t : Word α) : Prop := ∀ i < t.length, I.B.atCut t i ∉ I.rej

/-- The first rejected cut of `t` is its endpoint if and only if `t` ends in a rejected state and
no proper prefix of `t` is rejected. -/
theorem firstRej_eq_length_iff (t : Word α) :
    I.firstRej t = some t.length ↔ I.B.run t ∈ I.rej ∧ I.ProperPrefixesUnrejected t := by
  simpa [LDFA.atCut, ProperPrefixesUnrejected] using I.firstRej_eq_some_iff t t.length

/-- Appending one letter preserves `ProperPrefixesUnrejected` if and only if the target itself is
not yet rejected. -/
theorem properPrefixesUnrejected_snoc (t : Word α) (d : α) :
    I.ProperPrefixesUnrejected (t ++ [d]) ↔ I.ProperPrefixesUnrejected t ∧ I.B.run t ∉ I.rej := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · simpa [LDFA.atCut_append _ _ _ (by omega : i ≤ t.length)] using h i (by simp; omega)
    · simpa [LDFA.atCut, List.take_append] using h t.length (by simp)
  · rintro ⟨h, he⟩ i hi
    have hil : i ≤ t.length := by simp at hi; omega
    rw [LDFA.atCut_append _ _ _ hil]
    rcases lt_or_eq_of_le hil with hi | rfl
    · exact h i hi
    · simpa [LDFA.atCut] using he

/-- Appending one letter preserves spine safety if and only if the new endpoint state is safe. -/
theorem safe_snoc (u : Word α) (c : α) :
    I.SafeFrom I.A.start (u ++ [c]) ↔
      I.SafeFrom I.A.start u ∧ I.A.step (I.A.run u) c ∉ I.bad := by
  rw [I.safeFrom_append, I.safeFrom_cons]
  constructor
  · rintro ⟨hu, _, hc⟩
    exact ⟨hu, I.safeFrom_start hc⟩
  · rintro ⟨hu, hc⟩
    exact ⟨hu, I.safeFrom_end hu, I.safeFrom_nil.mpr hc⟩

/-- Pre-holes are characterized by spine safety, terminal target rejection, and aligned-pair
flags. -/
theorem preHole_iff_hasAlignedPair (u t : Word α) :
    I.IsPreHole u t ↔ I.SafeFrom I.A.start u ∧ I.ProperPrefixesUnrejected t ∧
      I.B.run t ∈ I.rej ∧
      HasAlignedPair I.A' I.B' (fun a b => (a, b) ∈ I.head) u t ∧
      ¬ HasAlignedPair I.A I.B (fun a b => (a, b) ∈ I.admit) u t := by
  have hj := I.firstRej_eq_length_iff t
  constructor
  · rintro ⟨hs, hrej, hh, hg⟩
    obtain ⟨s, _, e, _, ha, hr⟩ := hh
    refine ⟨hs, (hj.mp hrej).2, (hj.mp hrej).1,
      ⟨s, ha.left_le, e, ha.right_le, ha.drop_eq, hr⟩, ?_⟩
    rintro ⟨s, hs, e, he, hd, hr⟩
    exact hg s hs e he ⟨⟨⟨hs, he, hd ▸ List.prefix_rfl⟩, ⟨t.length, by simp [hrej], he⟩, hr⟩,
      hs, he, hd⟩
  · rintro ⟨hs, ht, hr, ⟨s, hs', e, he, hd, hh⟩, hg⟩
    refine ⟨hs, hj.mpr ⟨hr, ht⟩, ⟨s, hs', e, he, ⟨hs', he, hd⟩, hh⟩, ?_⟩
    intro s _ e _ ⟨hev, hal⟩
    exact hg ⟨s, hal.left_le, e, hal.right_le, hal.drop_eq, hev.admitted⟩

variable [DecidableEq α]

/-- Graph vertex summarizing the automaton states and aligned-pair flags of `(u, t)`. -/
def preHoleNode (u t : Word α) (phase : PreHolePhase) : PreHoleNode SA SB SA' SB' :=
  ⟨I.A.run u, I.B.run t, I.A'.run u, I.B'.run t,
    decide (HasAlignedPair I.A' I.B' (fun a b => (a, b) ∈ I.head) u t),
    decide (HasAlignedPair I.A I.B (fun a b => (a, b) ∈ I.admit) u t), phase⟩

/-- Left-only transition advancing the spine automata. -/
def stepLeft (p : PreHoleNode SA SB SA' SB') (c : α) : PreHoleNode SA SB SA' SB' :=
  let a := I.A.step p.a c
  let a' := I.A'.step p.a' c
  ⟨a, p.b, a', p.b', decide ((a', p.b') ∈ I.head), decide ((a, p.b) ∈ I.admit), .spineOnly⟩

/-- Right-only transition advancing the target automata. -/
def stepRight (p : PreHoleNode SA SB SA' SB') (d : α) : PreHoleNode SA SB SA' SB' :=
  let b := I.B.step p.b d
  let b' := I.B'.step p.b' d
  ⟨p.a, b, p.a', b', decide ((p.a', b') ∈ I.head), decide ((p.a, b) ∈ I.admit), .targetOnly⟩

/-- Synchronous transition advancing both words and updating both aligned-pair flags. -/
def stepBoth (p : PreHoleNode SA SB SA' SB') (c d : α) : PreHoleNode SA SB SA' SB' :=
  let a := I.A.step p.a c
  let b := I.B.step p.b d
  let a' := I.A'.step p.a' c
  let b' := I.B'.step p.b' d
  ⟨a, b, a', b', decide ((a', b') ∈ I.head) || (decide (c = d) && p.hasHead),
    decide ((a, b) ∈ I.admit) || (decide (c = d) && p.hasAdmit), .sync⟩

/-- Left-only transition matches `preHoleNode` after appending `c` to the spine. -/
theorem stepLeft_node (u : Word α) (c : α) (phase : PreHolePhase) :
    I.stepLeft (I.preHoleNode u [] phase) c = I.preHoleNode (u ++ [c]) [] .spineOnly := by
  simp [stepLeft, preHoleNode, hasAlignedPair_nil_right, LDFA.run_eq_runFrom, LDFA.runFrom]

/-- Right-only transition matches `preHoleNode` after appending `d` to the target. -/
theorem stepRight_node (t : Word α) (d : α) (phase : PreHolePhase) :
    I.stepRight (I.preHoleNode [] t phase) d = I.preHoleNode [] (t ++ [d]) .targetOnly := by
  simp [stepRight, preHoleNode, hasAlignedPair_nil_left, LDFA.run_eq_runFrom, LDFA.runFrom]

/-- Synchronous transition matches `preHoleNode` after appending `c` and `d`. -/
theorem stepBoth_node (u t : Word α) (c d : α) (phase : PreHolePhase) :
    I.stepBoth (I.preHoleNode u t phase) c d = I.preHoleNode (u ++ [c]) (t ++ [d]) .sync := by
  simp [stepBoth, preHoleNode, hasAlignedPair_snoc, LDFA.run_snoc]
  constructor <;> rfl

/-- Two-tape graph recognizing pre-holes whose spine ends in `E`. At most one tape moves alone
initially; thereafter both tapes move synchronously. -/
def preHoleGraph (E : Finset SA) : TwoTapeGraph α (PreHoleNode SA SB SA' SB') where
  edge p q x y := match x, y with
    | some c, none => p.phase = .spineOnly ∧ q = I.stepLeft p c ∧ q.a ∉ I.bad
    | none, some d => p.phase = .targetOnly ∧ q = I.stepRight p d ∧ p.b ∉ I.rej
    | some c, some d => q = I.stepBoth p c d ∧ q.a ∉ I.bad ∧ p.b ∉ I.rej
    | none, none => False
  initial p := p = I.preHoleNode [] [] p.phase ∧ I.A.start ∉ I.bad
  final p := p.a ∈ E ∧ p.b ∈ I.rej ∧ p.hasHead = true ∧ p.hasAdmit = false

/-- Invariant relating a vertex of `preHoleGraph` to the prefix pair `(u, t)` read so far. -/
def PreValid (p : PreHoleNode SA SB SA' SB') (u t : Word α) : Prop :=
  ∃ phase, p = I.preHoleNode u t phase ∧ I.SafeFrom I.A.start u ∧
    I.ProperPrefixesUnrejected t ∧
    (phase = .spineOnly → t = []) ∧ (phase = .targetOnly → u = [])

/-- Every transition of `preHoleGraph` preserves `PreValid`. -/
theorem preValid_step (E : Finset SA) {p q : PreHoleNode SA SB SA' SB'}
    {u t : Word α} {x y : Option α} (hp : I.PreValid p u t)
    (he : (I.preHoleGraph E).edge p q x y) :
    I.PreValid q (u ++ x.toList) (t ++ y.toList) := by
  obtain ⟨phase, rfl, hu, ht, hspine, htarget⟩ := hp
  cases x with
  | none =>
    cases y with
    | none => exact he.elim
    | some d =>
      obtain ⟨hphase, rfl, hb⟩ := he
      have hue : u = [] := htarget hphase
      subst u
      simp only [Option.toList_none, Option.toList_some, List.append_nil]
      exact ⟨.targetOnly, I.stepRight_node t d phase, hu,
        (I.properPrefixesUnrejected_snoc t d).mpr ⟨ht, hb⟩, by simp, fun _ => rfl⟩
  | some c =>
    cases y with
    | none =>
      obtain ⟨hphase, rfl, ha⟩ := he
      have hte : t = [] := hspine hphase
      subst t
      simp only [Option.toList_none, Option.toList_some, List.append_nil]
      exact ⟨.spineOnly, I.stepLeft_node u c phase, (I.safe_snoc u c).mpr ⟨hu, ha⟩,
        ht, fun _ => rfl, by simp⟩
    | some d =>
      obtain ⟨rfl, ha, hb⟩ := he
      exact ⟨.sync, I.stepBoth_node u t c d phase, (I.safe_snoc u c).mpr ⟨hu, ha⟩,
        (I.properPrefixesUnrejected_snoc t d).mpr ⟨ht, hb⟩, by simp, by simp⟩

/-- Every walk from an initial vertex preserves `PreValid`. -/
theorem preValid_walk (E : Finset SA) {a b : PreHoleNode SA SB SA' SB'}
    (p : (I.preHoleGraph E).Walk a b) (ha : (I.preHoleGraph E).initial a) :
    I.PreValid b p.left p.right := by
  induction p with
  | nil =>
    exact ⟨a.phase, ha.1, I.safeFrom_nil.mpr ha.2,
      by simp [ProperPrefixesUnrejected, TwoTapeGraph.Walk.right], fun _ => rfl, fun _ => rfl⟩
  | snoc _ _ _ h ih => exact I.preValid_step E ih h

/-- Soundness of `preHoleGraph`: every accepted pair is a pre-hole ending in `E`. -/
theorem preHoleGraph_sound (E : Finset SA) {u t : Word α}
    (h : (I.preHoleGraph E).Accepts u t) : I.IsPreHole u t ∧ I.A.run u ∈ E := by
  obtain ⟨a, b, ha, hb, p, rfl, rfl⟩ := h
  obtain ⟨_, heq, hu, ht, _, _⟩ := I.preValid_walk E p ha
  rw [heq] at hb
  have hf : I.A.run p.left ∈ E ∧ I.B.run p.right ∈ I.rej ∧
      HasAlignedPair I.A' I.B' (fun a b => (a, b) ∈ I.head) p.left p.right ∧
      ¬ HasAlignedPair I.A I.B (fun a b => (a, b) ∈ I.admit) p.left p.right :=
    ⟨hb.1, hb.2.1, of_decide_eq_true hb.2.2.1, of_decide_eq_false hb.2.2.2⟩
  exact ⟨(I.preHole_iff_hasAlignedPair _ _).mpr ⟨hu, ht, hf.2⟩, hf.1⟩

/-- The spine-only phase accepts any safe spine with empty target. -/
theorem preHoleGraph_leftWalk (E : Finset SA) {u : Word α}
    (hu : I.SafeFrom I.A.start u) :
    ∃ p : (I.preHoleGraph E).Walk (I.preHoleNode [] [] .spineOnly)
        (I.preHoleNode u [] .spineOnly),
      p.left = u ∧ p.right = [] := by
  induction u using List.reverseRecOn with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | append_singleton u c ih =>
    obtain ⟨hs, hc⟩ := (I.safe_snoc u c).mp hu
    obtain ⟨p, hp, ht⟩ := ih hs
    have he : (I.preHoleGraph E).edge (I.preHoleNode u [] .spineOnly)
        (I.preHoleNode (u ++ [c]) [] .spineOnly) (some c) none :=
      ⟨rfl, (I.stepLeft_node u c .spineOnly).symm,
        by simpa only [preHoleNode, LDFA.run_snoc] using hc⟩
    exact ⟨p.snoc _ _ he, by simp [TwoTapeGraph.Walk.left, hp],
      by simp [TwoTapeGraph.Walk.right, ht]⟩

/-- The target-only phase accepts any target with no rejected proper prefix and empty spine. -/
theorem preHoleGraph_rightWalk (E : Finset SA) {t : Word α}
    (ht : I.ProperPrefixesUnrejected t) :
    ∃ p : (I.preHoleGraph E).Walk (I.preHoleNode [] [] .targetOnly)
        (I.preHoleNode [] t .targetOnly),
      p.left = [] ∧ p.right = t := by
  induction t using List.reverseRecOn with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | append_singleton t d ih =>
    obtain ⟨hs, hd⟩ := (I.properPrefixesUnrejected_snoc t d).mp ht
    obtain ⟨p, hp, hq⟩ := ih hs
    have he : (I.preHoleGraph E).edge (I.preHoleNode [] t .targetOnly)
        (I.preHoleNode [] (t ++ [d]) .targetOnly) none (some d) :=
      ⟨rfl, (I.stepRight_node t d .targetOnly).symm, hd⟩
    exact ⟨p.snoc _ _ he, by simp [TwoTapeGraph.Walk.left, hp],
      by simp [TwoTapeGraph.Walk.right, hq]⟩

/-- Every safe spine and target without rejected proper prefixes admits a canonical right-aligned
walk in `preHoleGraph`. -/
theorem preHoleGraph_run (E : Finset SA) {u t : Word α}
    (hu : I.SafeFrom I.A.start u) (ht : I.ProperPrefixesUnrejected t) :
    ∃ a phase, (I.preHoleGraph E).initial a ∧
      ∃ p : (I.preHoleGraph E).Walk a (I.preHoleNode u t phase),
        p.left = u ∧ p.right = t := by
  induction u using List.reverseRecOn generalizing t with
  | nil =>
    obtain ⟨p, hp⟩ := I.preHoleGraph_rightWalk E ht
    exact ⟨_, .targetOnly, ⟨rfl, I.safeFrom_start hu⟩, p, hp⟩
  | append_singleton u c ih =>
    induction t using List.reverseRecOn with
    | nil =>
      obtain ⟨p, hp⟩ := I.preHoleGraph_leftWalk E hu
      exact ⟨_, .spineOnly, ⟨rfl, I.safeFrom_start hu⟩, p, hp⟩
    | append_singleton t d _ =>
      obtain ⟨hus, hc⟩ := (I.safe_snoc u c).mp hu
      obtain ⟨hts, hd⟩ := (I.properPrefixesUnrejected_snoc t d).mp ht
      obtain ⟨a, phase, ha, p, hp, hq⟩ := ih hus hts
      have he : (I.preHoleGraph E).edge (I.preHoleNode u t phase)
          (I.preHoleNode (u ++ [c]) (t ++ [d]) .sync) (some c) (some d) :=
        ⟨(I.stepBoth_node u t c d phase).symm,
          by simpa only [preHoleNode, LDFA.run_snoc] using hc, hd⟩
      exact ⟨a, .sync, ha, p.snoc _ _ he,
        by simp [TwoTapeGraph.Walk.left, hp], by simp [TwoTapeGraph.Walk.right, hq]⟩

/-- Completeness of `preHoleGraph`: every pre-hole ending in `E` is accepted. -/
theorem preHoleGraph_complete (E : Finset SA) {u t : Word α}
    (hp : I.IsPreHole u t) (he : I.A.run u ∈ E) : (I.preHoleGraph E).Accepts u t := by
  obtain ⟨hu, ht, hr, hh, hg⟩ := (I.preHole_iff_hasAlignedPair u t).mp hp
  obtain ⟨a, phase, ha, p, hp, hq⟩ := I.preHoleGraph_run E hu ht
  refine ⟨a, I.preHoleNode u t phase, ha, ?_, p, hp, hq⟩
  simpa [preHoleGraph, preHoleNode] using And.intro he ⟨hr, hh, hg⟩

/-- `preHoleGraph E` accepts precisely the pre-holes whose spine ends in `E`. -/
theorem preHoleGraph_correct (E : Finset SA) (u t : Word α) :
    (I.preHoleGraph E).Accepts u t ↔ I.IsPreHole u t ∧ I.A.run u ∈ E :=
  ⟨I.preHoleGraph_sound E, fun h => I.preHoleGraph_complete E h.1 h.2⟩

/-- Every pre-hole ending in `E` can be shortened so that both words have length strictly less
than `preHoleBound = 12 * |SA| * |SB| * |SA'| * |SB'|`. -/
theorem exists_short_preHole (E : Finset SA) {u t : Word α}
    (hp : I.IsPreHole u t) (he : I.A.run u ∈ E) :
    ∃ v w, I.IsPreHole v w ∧ I.A.run v ∈ E ∧
      v.length < preHoleBound (Fintype.card SA) (Fintype.card SB)
        (Fintype.card SA') (Fintype.card SB') ∧
      w.length < preHoleBound (Fintype.card SA) (Fintype.card SB)
        (Fintype.card SA') (Fintype.card SB') := by
  obtain ⟨v, w, hv, hl, hr⟩ := (I.preHoleGraph E).exists_short_accepts
    (I.preHoleGraph_complete E hp he)
  obtain ⟨hp, he⟩ := I.preHoleGraph_sound E hv
  exact ⟨v, w, hp, he, by simpa only [card_preHoleNode] using hl,
    by simpa only [card_preHoleNode] using hr⟩

/-- Executable decision procedure for whether some pre-hole has spine endpoint in `E`, searching
within `preHoleBound`. -/
def preHoleExistsDecidable [Fintype α] (E : Finset SA) :
    Decidable (∃ u t, I.IsPreHole u t ∧ I.A.run u ∈ E) := by
  let K := preHoleBound (Fintype.card SA) (Fintype.card SB) (Fintype.card SA') (Fintype.card SB')
  letI (u : Word α) : Decidable (∃ t ∈ wordsUpTo K, I.IsPreHole u t ∧ I.A.run u ∈ E) :=
    Finset.decidableExistsAndFinset (s := wordsUpTo K)
      (p := fun t : Word α => I.IsPreHole u t ∧ I.A.run u ∈ E)
  letI : Decidable
      (∃ u ∈ wordsUpTo K, ∃ t ∈ wordsUpTo K, I.IsPreHole u t ∧ I.A.run u ∈ E) :=
    Finset.decidableExistsAndFinset (s := wordsUpTo K)
      (p := fun u : Word α => ∃ t ∈ wordsUpTo K, I.IsPreHole u t ∧ I.A.run u ∈ E)
  exact decidable_of_iff
    (∃ u ∈ wordsUpTo K, ∃ t ∈ wordsUpTo K, I.IsPreHole u t ∧ I.A.run u ∈ E)
    ⟨fun ⟨u, _, t, _, hp⟩ => ⟨u, t, hp⟩, fun ⟨u, t, hp, he⟩ => by
      obtain ⟨v, w, hp, he, hv, hw⟩ := I.exists_short_preHole E hp he
      exact ⟨v, (mem_wordsUpTo _ _).mpr (Nat.le_of_lt hv),
        w, (mem_wordsUpTo _ _).mpr (Nat.le_of_lt hw), hp, he⟩⟩

end PreHoleGraph

end TwoWordInstance

end DeciENSSE.Core.Words
