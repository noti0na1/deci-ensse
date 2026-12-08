import DeciENSSE.NSSE
import DeciENSSE.TopFree

/-! # Examples of the public interface

Small instances of the public semantics proved directly, together with kernel evaluations of the
deciders at arity `0`. A hidden variable can name a common upper bound of visible trees (as in the
binary subtree example), and a hidden unary fixed point separates arbitrary and regular trees from
finite trees.

## Main declarations

- `hiddenExtension`: a satisfiable antecedent with a hidden extension.
- `not_existsEntails_unconstrained_eqTop`: an unconstrained visible variable need not equal `⊤`.
- `subtree_entails`, `subtree_not_entails`, `subtree_entails_topFree`,
  `subtree_not_entails_topFree`: the binary example `x ≤ z ∧ z ≤ y ∧ z ≤ f(z, z)` in both
  signatures.
- `children_entails_topFree`, `children_entails_topFreeReg`, `children_entails_topFreeFin`,
  `children_not_entails`, `gadget_needs_covariance`: necessity of both visible guards and
  covariance for the top-freeness gadget.
- `unaryCycle_classes`: separation of arbitrary and regular trees from finite trees via a hidden
  unary fixed point.
- `nullary_yes`, `nullary_no`, `nullary_topFree_yes`, `nullary_topFree_no`: kernel evaluations of
  the deciders at arity `0`.
-/

namespace DeciENSSE.Examples

/-! ## A hidden bottom and an unconstrained visible tree -/

/-- `x = ⊥` is satisfiable at every arity and variance. -/
theorem antecedent_satisfiable {n : ℕ} (c : Fin n → Bool) :
    ∃ ρ : V 1 → Tree n, ESat c ρ [.eqBot 0] :=
  ⟨fun _ => Tree.bot, by simp [ESat, ELit.holds]⟩

/-- `z = ⊥` witnesses `x = ⊥ ⊨ ∃ z. x ≤ z ∧ z ≤ f(z, …, z)` at every arity and variance. -/
theorem hiddenExtension {n : ℕ} (c : Fin n → Bool) :
    ExistsEntails (k := 1) (h := 1) c [.eqBot 0]
      [.le (Fin.castAdd 1 0) (Fin.natAdd 1 0),
       .leF (Fin.natAdd 1 0) (fun _ => Fin.natAdd 1 0)] := by
  intro ρ hs
  have hρ : ρ 0 = Tree.bot := hs (.eqBot 0) (by simp)
  refine ⟨fun _ => Tree.bot, ?_⟩
  simp only [ESat, List.mem_cons, forall_eq_or_imp,
    ELit.holds, join, Fin.addCases_left, Fin.addCases_right, hρ]
  simp

/-- Empty constraints are satisfiable at every arity and variance. -/
theorem empty_satisfiable {n k : ℕ} (c : Fin n → Bool) :
    ∃ ρ : V k → Tree n, ESat c ρ [] :=
  ⟨fun _ => Tree.bot, by simp [ESat]⟩

/-- Hidden choices cannot force an unconstrained visible variable to equal `⊤`. -/
theorem not_existsEntails_unconstrained_eqTop {n : ℕ} (c : Fin n → Bool) :
    ¬ ExistsEntails (k := 1) (h := 1) c [] [.eqTop (Fin.castAdd 1 0)] := by
  intro H
  obtain ⟨_, hs⟩ := H (fun _ => Tree.bot) (by simp [ESat])
  have h := hs (.eqTop (Fin.castAdd 1 0)) (by simp)
  simp only [ELit.holds, join, Fin.addCases_left] at h
  exact Tree.bot_ne_top h

/-! ## A binary subtree example

For a binary covariant constructor, `z ≤ f(z, z)` forces every subtree of `z` to lie below `z` and
forces `z` to be top-free. Thus `∃ z. x ≤ z ∧ z ≤ y ∧ z ≤ f(z, z)` holds if and only if `x` is
top-free and every subtree of `x` lies below `y` (`Examples.shift_iff_subtrees_full`); when both
`x` and `y` are top-free, this is equivalent to every suffix of a constructor position of `x` being
a constructor position of `y` (`Examples.shift_iff_suffixes`). -/

/-- Consequent `x ≤ z ∧ z ≤ y ∧ z ≤ f(z, z)` for a binary constructor (visible `x = 0`, `y = 1`,
`b = 2`, hidden `z`). -/
def subtreeBound : EConstraint 2 (3 + 1) :=
  [.le (Fin.castAdd 1 0) (Fin.natAdd 3 0), .le (Fin.natAdd 3 0) (Fin.castAdd 1 1),
   .leF (Fin.natAdd 3 0) fun _ => Fin.natAdd 3 0]

/-- Antecedent `x ≤ y ∧ x ≤ f(x, b) ∧ b = ⊥`. -/
def subtreeAntecedent : EConstraint 2 3 := [.le 0 1, .leF 0 ![0, 2], .eqBot 2]

/-- Witness `z = x` for `subtreeAntecedent`: `x ≤ f(x, ⊥) ≤ f(x, x)`. -/
theorem subtree_witness (ρ : V 3 → Tree 2) (hs : ESat (fun _ => false) ρ subtreeAntecedent) :
    ESat (fun _ => false) (join ρ fun _ => ρ 0) subtreeBound := by
  have hxy : Tree.Le (fun _ => false) (ρ 0) (ρ 1) := hs (.le 0 1) (by simp [subtreeAntecedent])
  have hxf : Tree.Le (fun _ => false) (ρ 0) (Tree.node (ρ ∘ ![0, 2])) :=
    hs (.leF 0 ![0, 2]) (by simp [subtreeAntecedent])
  have hb : ρ 2 = Tree.bot := hs (.eqBot 2) (by simp [subtreeAntecedent])
  have hff : Tree.Le (fun _ => false) (Tree.node (ρ ∘ ![0, 2]))
      (Tree.node fun _ => ρ 0) := by
    simp [Fin.forall_fin_two, hb]
  simp only [ESat, subtreeBound, List.mem_cons, List.not_mem_nil, forall_eq_or_imp,
    ELit.holds, join, Fin.addCases_left, Fin.addCases_right, Function.comp_def]
  exact ⟨treeLe_refl _ _, hxy, treeLe_trans hxf hff, fun _ h => h.elim⟩

/-- `subtreeAntecedent` entails `subtreeBound` via the witness `z = x`. -/
theorem subtree_entails :
    ExistsEntails (fun _ => false) subtreeAntecedent subtreeBound :=
  fun ρ hs => ⟨fun _ => ρ 0, subtree_witness ρ hs⟩

/-- Countermodel tree `f(f(⊥, f(⊥, ⊥)), ⊥)`, whose left subtree does not lie below it. -/
def subtreeCountermodel : Tree 2 :=
  Tree.node ![Tree.node ![Tree.bot, Tree.node fun _ => Tree.bot], Tree.bot]

/-- At `x = y = subtreeCountermodel`, `subtreeBound` has no witness because `z` must equal `x`,
which fails `x ≤ f(x, x)`. -/
theorem subtree_no_witness (σ : V 1 → Tree 2) :
    ¬ ESat (fun _ => false) (join (fun _ => subtreeCountermodel) σ) subtreeBound := by
  intro hs
  have h1 := hs (.le (Fin.castAdd 1 0) (Fin.natAdd 3 0)) (by simp [subtreeBound])
  have h2 := hs (.le (Fin.natAdd 3 0) (Fin.castAdd 1 1)) (by simp [subtreeBound])
  have h3 := hs (.leF (Fin.natAdd 3 0) fun _ => Fin.natAdd 3 0) (by simp [subtreeBound])
  simp only [ELit.holds, join, Fin.addCases_left, Fin.addCases_right, Function.comp_def]
    at h1 h2 h3
  rw [← treeLe_antisymm h1 h2] at h3
  simp [subtreeCountermodel, Fin.forall_fin_two] at h3

/-- The antecedent `x ≤ y` alone does not entail `subtreeBound`. -/
theorem subtree_not_entails :
    ¬ ExistsEntails (fun _ => false) [.le 0 1] subtreeBound := by
  intro H
  obtain ⟨σ, hs⟩ := H (fun _ => subtreeCountermodel) (by simp [ESat, ELit.holds, treeLe_refl])
  exact subtree_no_witness σ hs

/-! ## The binary subtree example over `{⊥, f}` -/

/-- Consequent `x ≤ z ∧ z ≤ y ∧ z ≤ f(z, z)` over `{⊥, f}`. -/
def subtreeBoundTopFree : BFConstraint 2 (3 + 1) :=
  [.le (Fin.castAdd 1 0) (Fin.natAdd 3 0), .le (Fin.natAdd 3 0) (Fin.castAdd 1 1),
   .leF (Fin.natAdd 3 0) fun _ => Fin.natAdd 3 0]

/-- Antecedent `x ≤ y ∧ x ≤ f(x, b) ∧ b = ⊥` over `{⊥, f}`. -/
def subtreeAntecedentTopFree : BFConstraint 2 3 := [.le 0 1, .leF 0 ![0, 2], .eqBot 2]

/-- Over `{⊥, f}`, `subtreeAntecedentTopFree` entails `subtreeBoundTopFree` via `z = x`. -/
theorem subtree_entails_topFree :
    ExistsEntailsTopFree subtreeAntecedentTopFree subtreeBoundTopFree :=
  fun ρ hρ hs => ⟨fun _ => ρ 0, fun _ => hρ 0, subtree_witness ρ hs⟩

/-- `subtreeCountermodel` is top-free. -/
theorem subtreeCountermodel_topFree : TopFree subtreeCountermodel := by
  simp [subtreeCountermodel, TopFree.node_iff, Fin.forall_fin_two]

/-- Over `{⊥, f}`, the antecedent `x ≤ y` alone does not entail `subtreeBoundTopFree`. -/
theorem subtree_not_entails_topFree :
    ¬ ExistsEntailsTopFree [.le 0 1] subtreeBoundTopFree := by
  intro H
  obtain ⟨σ, -, hs⟩ := H (fun _ => subtreeCountermodel) (fun _ => subtreeCountermodel_topFree)
    (by simp [BFSat, BFLit.toELit, ESat, ELit.holds, treeLe_refl])
  exact subtree_no_witness σ hs

/-! ## Both requirements on the top-freeness gadget

Over `{⊥, f}`, the empty antecedent entails `∃ z̄. x ≤ f(z₀, …, z_{n-1})` in every tree class
(choosing the children of `x`, or `⊥` if `x = ⊥`). Over `{⊥, f, ⊤}`, this fails at `x = ⊤` for
every variance, showing that the gadget must guard even visible variables absent from the
antecedent. Covariance is also necessary: with a contravariant argument, `y ≤ f(y, …, y)` admits
a solution containing `⊤`. -/

/-- Consequent `x ≤ f(z₀, …, z_{n-1})` with one visible and `n` hidden variables. -/
def childrenBound (n : ℕ) : BFConstraint n (1 + n) := [.leF (Fin.castAdd n 0) (Fin.natAdd 1)]

/-- Over `{⊥, f}` in arbitrary trees, `childrenBound n` holds for the empty antecedent. -/
theorem children_entails_topFree (n : ℕ) :
    ExistsEntailsTopFree (k := 1) [] (childrenBound n) := by
  intro ρ hρ _
  rcases (ρ 0).eq_bot_or_eq_top_or_node with h | h | ⟨a, h⟩
  · refine ⟨fun _ => Tree.bot, fun _ => TopFree.bot, ?_⟩
    simp [BFSat, childrenBound, BFLit.toELit, ESat, ELit.holds, join, h]
  · exact absurd (h ▸ hρ 0 []) (by simp)
  · refine ⟨a, (TopFree.node_iff a).mp (h ▸ hρ 0), ?_⟩
    simp [BFSat, childrenBound, BFLit.toELit, ESat, ELit.holds, join, h, Function.comp_def]

/-- Over `{⊥, f}` in regular trees, `childrenBound n` holds for the empty antecedent. -/
theorem children_entails_topFreeReg (n : ℕ) :
    ExistsEntailsTopFreeReg (k := 1) [] (childrenBound n) :=
  (existsEntailsTopFreeReg_iff _ _).mpr (children_entails_topFree n)

/-- Over `{⊥, f}` in finite trees, `childrenBound n` holds for the empty antecedent. -/
theorem children_entails_topFreeFin (n : ℕ) :
    ExistsEntailsTopFreeFin (k := 1) [] (childrenBound n) := by
  intro ρ hρ _
  have hx := hρ 0
  cases h : ρ 0 with
  | bot =>
    refine ⟨fun _ => FTree.bot, fun _ => TopFree.bot, ?_⟩
    simp [BFSat, childrenBound, BFLit.toELit, ESat, ELit.holds, join, h]
  | top => rw [h] at hx; exact absurd (hx []) (by simp)
  | node a =>
    rw [h, FTree.toTree_node] at hx
    refine ⟨a, (TopFree.node_iff _).mp hx, ?_⟩
    simp [BFSat, childrenBound, BFLit.toELit, ESat, ELit.holds, join, h, Function.comp_def]

/-- Over `{⊥, f, ⊤}`, `childrenBound n` fails at `x = ⊤` for every variance. -/
theorem children_not_entails (n : ℕ) (c : Fin n → Bool) :
    ¬ ExistsEntails (k := 1) c [] ((childrenBound n).map BFLit.toELit) := by
  intro H
  obtain ⟨_, hs⟩ := H (fun _ => Tree.top) (by simp [ESat])
  have h := hs _ (List.mem_singleton_self _)
  simp [BFLit.toELit, ELit.holds, join] at h

/-- When `c j = true`, the tree `y = f(t₀, …, t_{n-1})` with `tᵢ = ⊤` at contravariant slots and
`tᵢ = ⊥` at covariant slots satisfies `y ≤ f(y, …, y)` while containing `⊤`. -/
theorem gadget_needs_covariance {n : ℕ} (c : Fin n → Bool) (j : Fin n) (hj : c j = true) :
    Tree.Le c (Tree.node fun i => if c i then Tree.top else Tree.bot)
        (Tree.node fun _ => Tree.node fun i => if c i then Tree.top else Tree.bot) ∧
      ¬ TopFree (Tree.node fun i => if c i then Tree.top else Tree.bot) := by
  refine ⟨?_, fun h => h [j] (by simp [hj])⟩
  rw [node_treeLe_node_iff]
  intro i
  by_cases hi : c i <;> simp [hi]

/-! ## A hidden unary fixed point -/

/-- Hidden unary fixed point `z = f(z)` written as two flat inequalities. -/
def unaryCycle : EConstraint 1 (1 + 1) :=
  [.leF (Fin.natAdd 1 0) (fun _ => Fin.natAdd 1 0),
   .fLe (fun _ => Fin.natAdd 1 0) (Fin.natAdd 1 0)]

private theorem unaryCycle_sat (c : Fin 1 → Bool) (ρ : V 1 → Tree 1) :
    ESat c (join ρ (fun _ : V 1 => (RGraph.allF 1).unfold)) unaryCycle := by
  have h := RGraph.allF_unfold_node (n := 1)
  simp only [ESat, unaryCycle, List.mem_cons, forall_eq_or_imp,
    ELit.holds, join, Fin.addCases_right, Function.comp_def]
  rw [← h]
  simp [treeLe_refl]

/-- The infinite tree `(RGraph.allF 1).unfold` witnesses `unaryCycle` over arbitrary trees. -/
theorem unaryCycle_entails (c : Fin 1 → Bool) :
    ExistsEntails (k := 1) (h := 1) c [] unaryCycle :=
  fun ρ _ => ⟨fun _ => (RGraph.allF 1).unfold, unaryCycle_sat c ρ⟩

/-- The one-state graph `RGraph.allF 1` witnesses `unaryCycle` over regular trees. -/
theorem unaryCycle_entailsReg (c : Fin 1 → Bool) :
    ExistsEntailsReg (k := 1) (h := 1) c [] unaryCycle :=
  fun _ _ => ⟨fun _ => RGraph.allF 1, unaryCycle_sat c _⟩

private theorem unary_finite_not_fixed (a : FTree 1) :
    a.toTree ≠ Tree.node (fun _ => a.toTree) := by
  induction a with
  | bot | top => simp
  | node a ih =>
    intro h
    have hc := congrFun ((Tree.node_eq_node_iff _ _).mp h) 0
    apply ih 0
    calc
      (a 0).toTree = Tree.node (fun i => (a i).toTree) := hc
      _ = Tree.node (fun _ => (a 0).toTree) := by
        congr 1
        funext i
        rw [Subsingleton.elim i (0 : Fin 1)]

/-- No finite tree equals its own unary constructor, so `unaryCycle` fails over finite trees. -/
theorem unaryCycle_not_entailsFin (c : Fin 1 → Bool) :
    ¬ ExistsEntailsFin (k := 1) (h := 1) c [] unaryCycle := by
  intro H
  obtain ⟨σ, hs⟩ := H (fun _ => FTree.bot) (by simp [ESat])
  have hlo := hs (.leF (Fin.natAdd 1 0) (fun _ => Fin.natAdd 1 0)) (by simp [unaryCycle])
  have hhi := hs (.fLe (fun _ => Fin.natAdd 1 0) (Fin.natAdd 1 0)) (by simp [unaryCycle])
  simp only [ELit.holds, join, Fin.addCases_right, Function.comp_def] at hlo hhi
  exact unary_finite_not_fixed (σ 0) (treeLe_antisymm hlo hhi)

/-- `unaryCycle` separates finite entailment from arbitrary and regular entailment. -/
theorem unaryCycle_classes (c : Fin 1 → Bool) :
    ExistsEntails (k := 1) (h := 1) c [] unaryCycle ∧
      ExistsEntailsReg (k := 1) (h := 1) c [] unaryCycle ∧
      ¬ ExistsEntailsFin (k := 1) (h := 1) c [] unaryCycle :=
  ⟨unaryCycle_entails c, unaryCycle_entailsReg c, unaryCycle_not_entailsFin c⟩

/-! ## Kernel evaluation at arity zero -/

/-- At arity `0`, an unconstrained visible assignment admits a hidden `⊥`. -/
theorem nullary_yes :
    @decide _ (decideExistsEntails (k := 0) (h := 1) Fin.elim0 [] [.eqBot 0]) = true := by
  decide +kernel

/-- At arity `0`, `x = ⊥` does not entail `x = ⊤`. -/
theorem nullary_no :
    @decide _ (decideExistsEntails (k := 1) (h := 1) Fin.elim0 [.eqBot 0] [.eqTop 0]) = false := by
  decide +kernel

/-- Over `{⊥, f}` at arity `0`, the decider finds a hidden `⊥`. -/
theorem nullary_topFree_yes :
    @decide _ (decideExistsEntailsTopFree (n := 0) (k := 0) (h := 1) [] [.eqBot 0]) = true := by
  decide +kernel

/-- Over `{⊥, f}` at arity `0`, a hidden variable cannot satisfy both `z = ⊥` and `f() ≤ z`. -/
theorem nullary_topFree_no :
    @decide _ (decideExistsEntailsTopFree (n := 0) (k := 0) (h := 1) []
      [.eqBot 0, .fLe Fin.elim0 0]) = false := by
  decide +kernel

end DeciENSSE.Examples
