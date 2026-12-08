import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import DeciENSSE.Core.Automata.Powerset
import DeciENSSE.Core.Full.Shape
import DeciENSSE.Trees.Finite

/-! # Finite satisfiability of covariant flat constraints

A covariant flat system has a finite solution if and only if it has neither a label clash nor a
*cycle clash* (`CycleClash`, `satFin_iff`): a nonempty path `π` along which some `x` is bounded
below by itself, `x ≤ y` is derivable, and `y` is bounded above by itself, which forces an
infinite domain (`CycleClash.no_finite_solution`). Without a cycle clash, the least shape has
depth at most `|V|² + 1` (`leastShape_depth`). Searching for derivable pairs `(x, y)` that return
to themselves along synchronized lower and upper steps (`cycleClashB`), via `Automata.reachable`,
yields the executable test `Covariant.satFinB`.

## Main declarations

- `CycleClash`, `CycleClash.no_finite_solution`: cycle clashes exclude finite solutions.
- `leastShape_depth`, `satFin_iff`: characterization of finite covariant satisfiability.
- `lowerChildren`, `upperChildren`: one-step path judgments as successor sets.
- `cycleClashB`, `cycleClashB_iff`, `Covariant.satFinB`, `Covariant.satFinB_iff`: executable
  finite-satisfiability test.
-/

namespace DeciENSSE.Core.Full

variable {n : ℕ} {V : Type*}

/-! ## Cycle clashes -/

/-- A cycle clash: a nonempty path `π` and variables `x, y` with `LowerAt Γ π x x`,
`Derives Γ x y`, and `UpperAt Γ π y y`. -/
def CycleClash (Γ : List (LitT n V)) : Prop :=
  ∃ π x y, π ≠ [] ∧ LowerAt Γ π x x ∧ Derives Γ x y ∧ UpperAt Γ π y y

/-- A system with a cycle clash has no finite covariant solution. -/
theorem CycleClash.no_finite_solution {Γ : List (LitT n V)} (hc : CycleClash Γ) :
    ¬ ∃ σ : V → FTree n, Covariant.Sat (FTree.toTree ∘ σ) Γ := by
  rintro ⟨σ, hσ⟩
  obtain ⟨π, x, y, hπ, hl, hd, hu⟩ := hc
  have hdom := PathBounds.repeat_isSome (hl.embed_le hσ) (hd.sound _ hσ)
    (hu.le_embed hσ) ((σ x).height + 1)
  have hlen := FTree.length_le_height hdom
  have hpos : 0 < π.length := List.length_pos_iff.mpr hπ
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate] at hlen
  change ((σ x).height + 1) * π.length ≤ (σ x).height at hlen
  nlinarith

/-! ## Bounded cycle witnesses and least-shape depth -/

section FiniteVariables

variable [Fintype V] {Γ : List (LitT n V)}

/-- Matched lower and upper judgments through `z` along a path longer than `|V|²` yield, by the
pigeonhole principle, a cycle clash of length between `1` and `|V|²`. -/
theorem cycleClash_bounded_of_long_path (π : List (Fin n)) (x y z : V)
    (hl : LowerAt Γ π x z) (hu : UpperAt Γ π z y)
    (hlen : Fintype.card V * Fintype.card V < π.length) :
    ∃ ρ x' y', 0 < ρ.length ∧ ρ.length ≤ Fintype.card V * Fintype.card V ∧
      LowerAt Γ ρ x' x' ∧ Derives Γ x' y' ∧ UpperAt Γ ρ y' y' := by
  have hπ : π ≠ [] := by
    rintro rfl
    simp at hlen
  obtain ⟨w, hw0, _, hw⟩ := hl.chain hπ
  obtain ⟨v, hv0, _, hv⟩ := hu.chain hπ
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun m : Fin (Fintype.card V * Fintype.card V + 1) => (w m.val, v m.val)) (by simp)
  wlog hij : i < j generalizing i j
  · exact this j i hne.symm he.symm (lt_of_le_of_ne (not_lt.mp hij) hne.symm)
  have hij' : i.val < j.val := hij
  have hj : j.val ≤ π.length := by omega
  have hi : i.val ≤ π.length := by omega
  have hw_eq : w i.val = w j.val := congrArg Prod.fst he
  have hv_eq : v i.val = v j.val := congrArg Prod.snd he
  let ρ := (π.take j.val).drop i.val
  have hρ : ρ.length = j.val - i.val := by
    simp [ρ, List.length_take, Nat.min_eq_left hj]
  have hlp : LowerAt Γ (π.take i.val) (w i.val) z := by
    simpa [hw0] using hw 0 i.val (Nat.zero_le _) hi
  have hup : UpperAt Γ (π.take i.val) z (v i.val) := by
    simpa [hv0] using hv 0 i.val (Nat.zero_le _) hi
  refine ⟨ρ, w i.val, v i.val, by omega, by omega, ?_, ?_, ?_⟩
  · simpa only [← hw_eq] using hw i.val j.val (by omega) hj
  · exact upperAt_nil_iff.mp (hlp.decompose_upper (π' := []) (by simpa using hup))
  · simpa only [← hv_eq] using hv i.val j.val (by omega) hj

/-- A path in the domain of `leastShape Γ z` longer than `|V|² + 1` yields a cycle clash of
length at most `|V|²`. -/
theorem leastShape_bounded_cycle_of_long_path {z : V} {π : List (Fin n)}
    (hdom : ((leastShape Γ z).fn π).isSome)
    (hlen : Fintype.card V * Fintype.card V + 1 < π.length) :
    ∃ ρ x y, 0 < ρ.length ∧ ρ.length ≤ Fintype.card V * Fintype.card V ∧
      LowerAt Γ ρ x x ∧ Derives Γ x y ∧ UpperAt Γ ρ y y := by
  let N := Fintype.card V * Fintype.card V
  let τ := π.take (N + 1)
  have hτ : τ.length = N + 1 := by
    simp [τ, Nat.min_eq_left (show N + 1 ≤ π.length by omega)]
  have hprefix : τ <+: π := ⟨π.drop (N + 1), List.take_append_drop _ _⟩
  have hne : τ ≠ π := fun he => by
    have hlen' := congrArg List.length he
    omega
  have hf := (leastShape Γ z).label_eq_f_of_proper_prefix hprefix hne hdom
  obtain ⟨⟨_, x, _, hx⟩, ⟨y, _, _, hy⟩⟩ :=
    shapeLabel_eq_f_iff.mp (leastShape_label_eq hf).symm
  exact cycleClash_bounded_of_long_path τ x y z hx hy (by omega)

/-- Without a cycle clash, every path in the domain of `leastShape Γ z` has length at most
`|V|² + 1`. -/
theorem leastShape_depth (hn : ¬ CycleClash Γ) (z : V) (π : List (Fin n))
    (hdom : ((leastShape Γ z).fn π).isSome) :
    π.length ≤ Fintype.card V * Fintype.card V + 1 := by
  by_contra hlen
  obtain ⟨ρ, x, y, hp, _, hl, hd, hu⟩ :=
    leastShape_bounded_cycle_of_long_path hdom (by omega)
  exact hn ⟨ρ, x, y, List.length_pos_iff.mp hp, hl, hd, hu⟩

/-- A least shape of depth at most `|V|² + 1` yields a finite covariant solution. -/
theorem satFin_of_leastShape_depth (hn : ¬ LabelClash Γ)
    (hd : ∀ z π, ((leastShape Γ z).fn π).isSome →
      π.length ≤ Fintype.card V * Fintype.card V + 1) :
    ∃ σ : V → FTree n, Covariant.Sat (FTree.toTree ∘ σ) Γ := by
  choose σ hσ using fun z => Characterization.exists_ftree_of_bounded
    (Fintype.card V * Fintype.card V + 2) (leastShape Γ z)
    (fun π hπ => Nat.lt_succ_of_le (hd z π hπ))
  have he : FTree.toTree ∘ σ = leastShape Γ := funext hσ
  exact ⟨σ, he ▸ leastShape_sat hn⟩

/-- A covariant flat system has a finite solution if and only if it has neither a label clash
nor a cycle clash. -/
theorem satFin_iff : (∃ σ : V → FTree n, Covariant.Sat (FTree.toTree ∘ σ) Γ) ↔
    ¬ LabelClash Γ ∧ ¬ CycleClash Γ := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨fun hl => hl.unsatisfiable ⟨_, hσ⟩, fun hc => hc.no_finite_solution ⟨σ, hσ⟩⟩
  · rintro ⟨hl, hc⟩
    exact satFin_of_leastShape_depth hl (leastShape_depth hc)

end FiniteVariables

/-! ## Executable cycle-clash search -/

section DecidableSearch

variable [Fintype V] [DecidableEq V]

/-- Successors of `p` along one upper constructor step at direction `i`. -/
def upperChildren (pairs : Finset (V × V)) (upper : List (V × (Fin n → V))) (p : V)
    (i : Fin n) : Finset V :=
  Finset.univ.filter fun q => ∃ b ∈ upper, (p, b.1) ∈ pairs ∧ (b.2 i, q) ∈ pairs

/-- Successors of `p` along one lower constructor step at direction `i`. -/
def lowerChildren (pairs : Finset (V × V)) (lower : List ((Fin n → V) × V)) (p : V)
    (i : Fin n) : Finset V :=
  Finset.univ.filter fun q => ∃ a ∈ lower, (a.2, p) ∈ pairs ∧ (q, a.1 i) ∈ pairs

/-- `upperChildren` over `derivedPairs Γ` computes one-step upper path judgments. -/
theorem mem_upperChildren (Γ : List (LitT n V)) (p q : V) (i : Fin n) :
    q ∈ upperChildren (derivedPairs Γ) (upperLits Γ) p i ↔ UpperAt Γ [i] p q := by
  simp only [upperChildren, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
    mem_upperLits, mem_derivedPairs]
  exact ⟨fun ⟨_, _, hu, hp, hq⟩ => .cons hp hu (.nil hq),
    fun | .cons hp hu hq => ⟨_, _, hu, hp, upperAt_nil_iff.mp hq⟩⟩

/-- `lowerChildren` over `derivedPairs Γ` computes one-step lower path judgments. -/
theorem mem_lowerChildren (Γ : List (LitT n V)) (p q : V) (i : Fin n) :
    q ∈ lowerChildren (derivedPairs Γ) (lowerLits Γ) p i ↔ LowerAt Γ [i] q p := by
  simp only [lowerChildren, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
    mem_lowerLits, mem_derivedPairs]
  exact ⟨fun ⟨_, _, hu, hp, hq⟩ => .cons hu hp (.nil hq),
    fun | .cons hu hp hq => ⟨_, _, hu, hp, lowerAt_nil_iff.mp hq⟩⟩

/-- One synchronized step on variable pairs: a lower step on the first coordinate and an upper
step on the second coordinate at the same direction `i`. -/
private def cycleNext (pairs : Finset (V × V)) (lower : List ((Fin n → V) × V))
    (upper : List (V × (Fin n → V))) (p : V × V) : Finset (V × V) :=
  Finset.univ.biUnion fun i =>
    lowerChildren pairs lower p.1 i ×ˢ upperChildren pairs upper p.2 i

/-- One saturation step of the cycle-clash search on sets of pairs over a one-letter alphabet. -/
private def cycleStep (pairs : Finset (V × V)) (lower : List ((Fin n → V) × V))
    (upper : List (V × (Fin n → V))) (S : Finset (V × V)) (_ : Unit) : Finset (V × V) :=
  S.biUnion (cycleNext pairs lower upper)

private theorem cycleStep_atomic (pairs : Finset (V × V)) (lower : List ((Fin n → V) × V))
    (upper : List (V × (Fin n → V))) : Automata.Atomic (cycleStep pairs lower upper) := by
  intro S _ y
  simp only [cycleStep, Finset.mem_biUnion, Finset.singleton_biUnion]

/-- Executable Boolean test for `CycleClash`: precomputes `derivedPairs Γ` once and checks
whether any derivable pair returns to itself along a nonempty synchronized path. -/
def cycleClashB (Γ : List (LitT n V)) : Bool :=
  let pairs := derivedPairs Γ
  let lower := lowerLits Γ
  let upper := upperLits Γ
  decide (∃ p ∈ pairs, p ∈ Automata.reachable (cycleStep pairs lower upper)
    (cycleNext pairs lower upper p))

/-- Pairs reached from `p` after `k.length + 1` synchronized steps are precisely those linked
to `p` by matched lower and upper judgments along a common path of length `k.length + 1`. -/
private theorem mem_runFrom_cycleStep (Γ : List (LitT n V)) (p q : V × V) (k : List Unit) :
    q ∈ Tuple.runFrom (cycleStep (derivedPairs Γ) (lowerLits Γ) (upperLits Γ))
        (cycleNext (derivedPairs Γ) (lowerLits Γ) (upperLits Γ) p) k ↔
      ∃ w : List (Fin n), w.length = k.length + 1 ∧
        LowerAt Γ w q.1 p.1 ∧ UpperAt Γ w p.2 q.2 := by
  have edge {u v : V × V} :
      v ∈ cycleNext (derivedPairs Γ) (lowerLits Γ) (upperLits Γ) u ↔
        ∃ i, LowerAt Γ [i] v.1 u.1 ∧ UpperAt Γ [i] u.2 v.2 := by
    rcases v with ⟨x, y⟩
    simp [cycleNext, mem_lowerChildren, mem_upperChildren]
  induction k using List.reverseRecOn generalizing q with
  | nil =>
    rw [Tuple.runFrom_nil, edge]
    constructor
    · rintro ⟨i, hl, hu⟩
      exact ⟨[i], rfl, hl, hu⟩
    · rintro ⟨w, hw, hl, hu⟩
      obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp hw
      exact ⟨i, hl, hu⟩
  | append_singleton k _ ih =>
    rw [Tuple.runFrom_snoc, cycleStep, Finset.mem_biUnion]
    constructor
    · rintro ⟨r, hr, hq⟩
      obtain ⟨w, hw, hl, hu⟩ := (ih r).mp hr
      obtain ⟨i, hil, hiu⟩ := edge.mp hq
      exact ⟨w ++ [i], by simp [hw], hil.comp hl, hu.comp hiu⟩
    · rintro ⟨w, hw, hl, hu⟩
      obtain rfl | ⟨v, i, rfl⟩ := List.eq_nil_or_concat w
      · simp at hw
      · rw [List.concat_eq_append] at hl hu hw
        obtain ⟨x, hxl, hxi⟩ := hl.factor (π := v) (π' := [i])
        obtain ⟨y, hyu, hyi⟩ := hu.factor (π := v) (π' := [i])
        simp only [List.length_append, List.length_singleton] at hw
        exact ⟨(x, y), (ih (x, y)).mpr ⟨v, by omega, hxl, hyu⟩, edge.mpr ⟨i, hxi, hyi⟩⟩

/-- `cycleClashB` decides `CycleClash`. -/
theorem cycleClashB_iff (Γ : List (LitT n V)) : cycleClashB Γ = true ↔ CycleClash Γ := by
  simp only [cycleClashB, decide_eq_true_eq, Prod.exists, mem_derivedPairs,
    (cycleStep_atomic (derivedPairs Γ) (lowerLits Γ) (upperLits Γ)).mem_reachable,
    mem_runFrom_cycleStep]
  constructor
  · rintro ⟨x, y, hxy, k, w, hw, hl, hu⟩
    exact ⟨w, x, y, List.ne_nil_of_length_pos (by omega), hl, hxy, hu⟩
  · rintro ⟨w, x, y, hw, hl, hxy, hu⟩
    have hpos := List.length_pos_iff.mpr hw
    exact ⟨x, y, hxy, List.replicate (w.length - 1) (), w, by simp; omega, hl, hu⟩

/-- Executable Boolean test for finite covariant satisfiability. -/
def Covariant.satFinB (Γ : List (LitT n V)) : Bool := !labelClashB Γ && !cycleClashB Γ

/-- `Covariant.satFinB` holds if and only if `Γ` has neither a label clash nor a cycle clash. -/
theorem Covariant.satFinB_iff_not_clash (Γ : List (LitT n V)) :
    satFinB Γ = true ↔ ¬ LabelClash Γ ∧ ¬ CycleClash Γ := by
  simp only [satFinB, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    labelClashB_iff, cycleClashB_iff]

/-- `Covariant.satFinB` decides finite covariant satisfiability. -/
theorem Covariant.satFinB_iff (Γ : List (LitT n V)) :
    satFinB Γ = true ↔ ∃ σ : V → FTree n, Covariant.Sat (FTree.toTree ∘ σ) Γ := by
  rw [satFin_iff, satFinB_iff_not_clash]

end DecidableSearch

end DeciENSSE.Core.Full
