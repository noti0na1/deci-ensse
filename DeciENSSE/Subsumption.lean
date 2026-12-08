import Mathlib.Data.List.AList
import DeciENSSE.Flattening

/-! # Subsumption of constrained type schemes

A *constrained type scheme* `S = ∀ ā. C ⇒ (Γ ⇒ τ)` consists of bound type variables `ā`,
constraints `C` between type expressions, a finite typing context `Γ` mapping program variables to
type expressions, and a result type `τ`; all other type variables are *free*. Under a valuation `η`
of the free variables, the *instances* of `S` are the pairs `(ρ ∘ Γ, ρ(τ))` as `ρ` ranges over
extensions of `η` to `ā` satisfying `C`. Following Trifonov and Smith, `(Δ, T)` is below `(Δ', T')`
when `T ≤ T'`, `Dom Δ ⊆ Dom Δ'`, and `Δ'(v) ≤ Δ(v)` for all `v ∈ Dom Δ` (contexts are compared
contravariantly). Scheme subsumption `S₁ ≤ S₂` holds when, under every valuation of the free
variables, every instance of `S₂` lies above some instance of `S₁` within the given tree class.

Expressions of a scheme with free variables `F` and bound variables `B` are typed as
`Term n (F ⊕ B)` (or `BFTerm n (F ⊕ B)` over `{⊥, f}`), keeping bound variables disjoint from free
variables and from each other by construction.

Subsumption reduces directly to existential entailment (`subsumesIn_iff`): when
`Dom Γ₁ ⊆ Dom Γ₂`, `S₁ ≤ S₂` holds if and only if
`C₂ ⊨ ∃ ā₁. (C₁ ∧ τ₁ ≤ τ₂ ∧ ⋀_{v ∈ Dom Γ₁} Γ₂(v) ≤ Γ₁(v))` with free variables and `ā₂` visible
and `ā₁` hidden; otherwise, `S₁ ≤ S₂` holds if and only if `C₂` is unsatisfiable
(`subsumesIn_iff_of_not_subset`), expressed as `C₂ ⊨ f(⊥, …, ⊥) ≤ ⊥` (`subsumesIn_iff_unsatGoal`).
The deciders of `DeciENSSE.Flattening` thus decide subsumption in every tree class and both
signatures, and regular and arbitrary trees agree.

## Main declarations

- `Scheme`, `SchemeInstance`, `SchemeInstance.Le`, `Scheme.instantiate`, `Scheme.IsInstance`.
- `SubsumesIn`, `Subsumes`, `SubsumesReg`, `SubsumesFin`, `SubsumesTopFree`,
  `SubsumesTopFreeReg`, `SubsumesTopFreeFin`: subsumption semantics across classes and signatures.
- `Scheme.subsumptionGoal`, `Scheme.bfSubsumptionGoal`: the consequent `C₁ ∧ R₁₂`.
- `subsumesIn_iff`, `subsumesIn_iff_of_not_subset`, `subsumesIn_iff_unsatGoal`,
  `subsumesTopFreeIn_iff`, `subsumesTopFreeIn_iff_unsatGoal`: the subsumption reduction.
- `decideSubsumes*` and `_correct`: computable subsumption deciders.
- `subsumesReg_iff`, `subsumesTopFreeReg_iff`: equivalence of regular and arbitrary subsumption.
-/

namespace DeciENSSE

open Flattening

variable {n : ℕ} {P T T' T₁ T₂ : Type*}

/-! ## Type schemes and their instances -/

/-- A constrained type scheme `∀ ā. C ⇒ (Γ ⇒ τ)` over expression type `T` (`Term n (F ⊕ B)` over
`{⊥, f, ⊤}`, or `BFTerm n (F ⊕ B)` over `{⊥, f}`). -/
structure Scheme (P T : Type*) where
  /-- Constraint list `C`. -/
  constraints : List (TermLit T)
  /-- Typing context `Γ`, a finite map from program variables `P` to expressions. -/
  context : AList fun _ : P => T
  /-- Result type `τ`. -/
  type : T

/-- An instance `(Δ, T)` of a type scheme: a partial context map and a tree. -/
structure SchemeInstance (n : ℕ) (P : Type*) where
  /-- Context `Δ`. -/
  context : P → Option (Tree n)
  /-- Result tree `T`. -/
  type : Tree n

/-- Instance ordering `(Δ, T) ≤ (Δ', T')`: covariant on types (`T ≤ T'`), domain inclusion
(`Dom Δ ⊆ Dom Δ'`), and contravariant on shared context entries (`Δ'(v) ≤ Δ(v)`). -/
def SchemeInstance.Le (c : Fin n → Bool) (I J : SchemeInstance n P) : Prop :=
  Tree.Le c I.type J.type ∧ (∀ v, (I.context v).isSome → (J.context v).isSome) ∧
    ∀ v t t', I.context v = some t → J.context v = some t' → Tree.Le c t' t

namespace Scheme

/-- Apply `f` to every expression occurring in a scheme. -/
def map (f : T → T') (S : Scheme P T) : Scheme P T' where
  constraints := S.constraints.map (TermLit.map f)
  context := ⟨S.context.entries.map (Sigma.map id fun _ => f),
    List.NodupKeys.map₂ (fun _ => f) _ S.context.nodupKeys⟩
  type := f S.type

/-- Constraints of a mapped scheme are the mapped constraints. -/
@[simp] theorem map_constraints (f : T → T') (S : Scheme P T) :
    (S.map f).constraints = S.constraints.map (TermLit.map f) := rfl

/-- Result type of a mapped scheme is the mapped type. -/
@[simp] theorem map_type (f : T → T') (S : Scheme P T) : (S.map f).type = f S.type := rfl

/-- Context entries of a mapped scheme are the mapped entries. -/
@[simp] theorem map_entries (f : T → T') (S : Scheme P T) :
    (S.map f).context.entries = S.context.entries.map (Sigma.map id fun _ => f) := rfl

/-- Looking up a program variable in a mapped context maps the looked-up expression. -/
@[simp] theorem lookup_map [DecidableEq P] (f : T → T') (S : Scheme P T) (v : P) :
    (S.map f).context.lookup v = (S.context.lookup v).map f :=
  List.dlookup_map₂ v

/-- Mapping a scheme preserves the context domain. -/
@[simp] theorem keys_map (f : T → T') (S : Scheme P T) :
    (S.map f).context.keys = S.context.keys :=
  List.map₂_keys _ _

variable [DecidableEq P] {F B B₁ B₂ V : Type*}

/-- Evaluate a scheme at assignment `μ` to obtain the instance `(μ ∘ Γ, μ(τ))`. -/
def instantiate (S : Scheme P (Term n V)) (μ : V → Tree n) : SchemeInstance n P :=
  ⟨fun v => (S.context.lookup v).map (Term.eval μ), S.type.eval μ⟩

/-- The instantiated context is defined if and only if the program variable lies in `Dom Γ`. -/
theorem isSome_instantiate_context (S : Scheme P (Term n V)) (μ : V → Tree n) (v : P) :
    ((S.instantiate μ).context v).isSome ↔ v ∈ S.context.keys := by
  simp [instantiate, AList.lookup_isSome, AList.mem_keys]

/-- `I` is an instance of `S` under free valuation `η` in tree class `C` when some extension of `η`
to bound variables in `C` satisfies `S.constraints` and instantiates `S` to `I`. -/
def IsInstance (C : Tree n → Prop) (c : Fin n → Bool) (S : Scheme P (Term n (F ⊕ B)))
    (η : F → Tree n) (I : SchemeInstance n P) : Prop :=
  ∃ ρ : B → Tree n, (∀ b, C (ρ b)) ∧ TermSat c (Sum.elim η ρ) S.constraints ∧
    S.instantiate (Sum.elim η ρ) = I

/-- Subsumption consequent `C₁ ∧ R₁₂` after embedding the expressions of `S₁` and `S₂` into a common
type via `r₁` and `r₂`: constraints of `S₁`, `τ₁ ≤ τ₂`, and `Γ₂(v) ≤ Γ₁(v)` on shared program
variables. -/
def goal {T : Type*} (r₁ : T₁ → T) (r₂ : T₂ → T) (S₁ : Scheme P T₁) (S₂ : Scheme P T₂) :
    List (TermLit T) :=
  S₁.constraints.map (TermLit.map r₁) ++ TermLit.le (r₁ S₁.type) (r₂ S₂.type) ::
    S₁.context.entries.filterMap fun b =>
      (S₂.context.lookup b.1).map fun t₂ => .le (r₂ t₂) (r₁ b.2)

/-- Mapping the output of `goal` composes with `r₁` and `r₂`. -/
theorem map_goal {T T₀ : Type*} (r₁ : T₁ → T) (r₂ : T₂ → T) (g : T → T₀)
    (S₁ : Scheme P T₁) (S₂ : Scheme P T₂) :
    (goal r₁ r₂ S₁ S₂).map (TermLit.map g) = goal (g ∘ r₁) (g ∘ r₂) S₁ S₂ := by
  simp only [goal, List.map_append, List.map_map, List.map_cons, List.map_filterMap,
    Option.map_map]
  congr 1
  exact List.map_congr_left fun l _ => TermLit.map_map _ _ l

/-- Taking `goal` of mapped schemes composes with `r₁` and `r₂`. -/
theorem goal_map {T T₀ T₀' : Type*} (r₁ : T₀ → T) (r₂ : T₀' → T) (f₁ : T₁ → T₀)
    (f₂ : T₂ → T₀') (S₁ : Scheme P T₁) (S₂ : Scheme P T₂) :
    goal r₁ r₂ (S₁.map f₁) (S₂.map f₂) = goal (r₁ ∘ f₁) (r₂ ∘ f₂) S₁ S₂ := by
  simp only [goal, map_constraints, map_type, map_entries, lookup_map, List.map_map,
    List.filterMap_map, Option.map_map]
  congr 1
  exact List.map_congr_left fun l _ => TermLit.map_map _ _ l

/-- Place free variables `F` among the visible variables `F ⊕ B₂` and bound variables `B₁` among the
hidden variables. -/
def hideBound : F ⊕ B₁ → (F ⊕ B₂) ⊕ B₁ := Sum.elim (.inl ∘ .inl) .inr

/-- Subsumption consequent `C₁ ∧ R₁₂` over visible variables `F ⊕ B₂` and hidden variables `B₁`. -/
def subsumptionGoal (S₁ : Scheme P (Term n (F ⊕ B₁))) (S₂ : Scheme P (Term n (F ⊕ B₂))) :
    TermSystem n ((F ⊕ B₂) ⊕ B₁) :=
  goal (Term.map hideBound) (Term.map .inl) S₁ S₂

/-- Subsumption consequent `C₁ ∧ R₁₂` for schemes over `{⊥, f}`. -/
def bfSubsumptionGoal (S₁ : Scheme P (BFTerm n (F ⊕ B₁)))
    (S₂ : Scheme P (BFTerm n (F ⊕ B₂))) : BFTermSystem n ((F ⊕ B₂) ⊕ B₁) :=
  goal (BFTerm.map hideBound) (BFTerm.map .inl) S₁ S₂

/-- Embedding `bfSubsumptionGoal` into `{⊥, f, ⊤}` yields `subsumptionGoal` of the embedded
schemes. -/
theorem map_bfSubsumptionGoal (S₁ : Scheme P (BFTerm n (F ⊕ B₁)))
    (S₂ : Scheme P (BFTerm n (F ⊕ B₂))) :
    (bfSubsumptionGoal S₁ S₂).map (TermLit.map BFTerm.toTerm) =
      subsumptionGoal (S₁.map BFTerm.toTerm) (S₂.map BFTerm.toTerm) := by
  rw [bfSubsumptionGoal, subsumptionGoal, map_goal, goal_map]
  congr 1 <;> funext e <;> exact BFTerm.toTerm_map _ e

/-- Satisfaction of `subsumptionGoal` holds if and only if `S₁.constraints` hold at `σ`, the
instantiated type of `S₁` lies below that of `S₂`, and shared context entries are ordered
contravariantly. -/
theorem termSat_subsumptionGoal (c : Fin n → Bool) (S₁ : Scheme P (Term n (F ⊕ B₁)))
    (S₂ : Scheme P (Term n (F ⊕ B₂))) (μ : F ⊕ B₂ → Tree n) (σ : B₁ → Tree n) :
    TermSat c (Sum.elim μ σ) (subsumptionGoal S₁ S₂) ↔
      TermSat c (Sum.elim (μ ∘ .inl) σ) S₁.constraints ∧
        Tree.Le c (S₁.instantiate (Sum.elim (μ ∘ .inl) σ)).type (S₂.instantiate μ).type ∧
        ∀ v t t', (S₁.instantiate (Sum.elim (μ ∘ .inl) σ)).context v = some t →
          (S₂.instantiate μ).context v = some t' → Tree.Le c t' t := by
  have hh : Sum.elim μ σ ∘ hideBound = Sum.elim (μ ∘ .inl) σ := by
    funext v; rcases v with x | b <;> rfl
  have hctx : TermSat c (Sum.elim μ σ) (S₁.context.entries.filterMap fun b =>
        (S₂.context.lookup b.1).map fun t₂ => .le (t₂.map .inl) (b.2.map hideBound)) ↔
      ∀ v t₁ t₂, S₁.context.lookup v = some t₁ → S₂.context.lookup v = some t₂ →
        Tree.Le c (t₂.eval μ) (t₁.eval (Sum.elim (μ ∘ .inl) σ)) := by
    simp only [TermSat, List.mem_filterMap, Option.map_eq_some_iff]
    constructor
    · intro h v t₁ t₂ h₁ h₂
      have hle := h _ ⟨⟨v, t₁⟩, AList.mem_lookup_iff.mp h₁, t₂, h₂, rfl⟩
      simpa only [TermLit.Holds, Term.eval_map, hh, Sum.elim_comp_inl] using hle
    · rintro h l ⟨⟨v, t₁⟩, hb, t₂, h₂, rfl⟩
      simpa only [TermLit.Holds, Term.eval_map, hh, Sum.elim_comp_inl] using
        h v t₁ t₂ (AList.mem_lookup_iff.mpr hb) h₂
  rw [subsumptionGoal, goal, termSat_append, termSat_map, hh, termSat_cons, hctx]
  simp only [TermLit.Holds, Term.eval_map, hh, instantiate, Option.map_eq_some_iff]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨h₁, by simpa using h₂, ?_⟩
    rintro v _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
    exact h₃ v t₁ t₂ ht₁ ht₂
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁, by simpa using h₂, fun v t₁ t₂ ht₁ ht₂ => h₃ v _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩⟩

end Scheme

/-! ## Subsumption semantics -/

section Semantics

variable [DecidableEq P] {F B₁ B₂ : Type*}

/-- **Subsumption** `S₁ ≤ S₂` in tree class `C`: under every valuation of the free variables in `C`,
every instance of `S₂` lies above some instance of `S₁`. -/
def SubsumesIn (C : Tree n → Prop) (c : Fin n → Bool) (S₁ : Scheme P (Term n (F ⊕ B₁)))
    (S₂ : Scheme P (Term n (F ⊕ B₂))) : Prop :=
  ∀ η : F → Tree n, (∀ x, C (η x)) → ∀ I₂, S₂.IsInstance C c η I₂ →
    ∃ I₁, S₁.IsInstance C c η I₁ ∧ I₁.Le c I₂

/-- Scheme subsumption over arbitrary trees. -/
def Subsumes (c : Fin n → Bool) (S₁ : Scheme P (Term n (F ⊕ B₁)))
    (S₂ : Scheme P (Term n (F ⊕ B₂))) : Prop :=
  SubsumesIn (fun _ => True) c S₁ S₂

/-- Scheme subsumption over regular trees. -/
def SubsumesReg (c : Fin n → Bool) (S₁ : Scheme P (Term n (F ⊕ B₁)))
    (S₂ : Scheme P (Term n (F ⊕ B₂))) : Prop :=
  SubsumesIn (fun t => ∃ g : RGraph n, g.unfold = t) c S₁ S₂

/-- Scheme subsumption over finite trees. -/
def SubsumesFin (c : Fin n → Bool) (S₁ : Scheme P (Term n (F ⊕ B₁)))
    (S₂ : Scheme P (Term n (F ⊕ B₂))) : Prop :=
  SubsumesIn (fun t => ∃ a : FTree n, a.toTree = t) c S₁ S₂

/-- Covariant scheme subsumption over `{⊥, f}` in arbitrary top-free trees. -/
def SubsumesTopFree (S₁ : Scheme P (BFTerm n (F ⊕ B₁))) (S₂ : Scheme P (BFTerm n (F ⊕ B₂))) :
    Prop :=
  SubsumesIn TopFree (fun _ => false) (S₁.map BFTerm.toTerm) (S₂.map BFTerm.toTerm)

/-- Covariant scheme subsumption over `{⊥, f}` in regular top-free trees. -/
def SubsumesTopFreeReg (S₁ : Scheme P (BFTerm n (F ⊕ B₁)))
    (S₂ : Scheme P (BFTerm n (F ⊕ B₂))) : Prop :=
  SubsumesIn (fun t => TopFree t ∧ ∃ g : RGraph n, g.unfold = t) (fun _ => false)
    (S₁.map BFTerm.toTerm) (S₂.map BFTerm.toTerm)

/-- Covariant scheme subsumption over `{⊥, f}` in finite top-free trees. -/
def SubsumesTopFreeFin (S₁ : Scheme P (BFTerm n (F ⊕ B₁)))
    (S₂ : Scheme P (BFTerm n (F ⊕ B₂))) : Prop :=
  SubsumesIn (fun t => TopFree t ∧ ∃ a : FTree n, a.toTree = t) (fun _ => false)
    (S₁.map BFTerm.toTerm) (S₂.map BFTerm.toTerm)

end Semantics

/-! ## The subsumption reduction -/

open Scheme

section Formula

variable [DecidableEq P] {F B₁ B₂ : Type*} {C : Tree n → Prop} {c : Fin n → Bool}
  {S₁ : Scheme P (Term n (F ⊕ B₁))} {S₂ : Scheme P (Term n (F ⊕ B₂))}

/-- Unfolded characterization of `SubsumesIn`: every assignment of free variables and `ā₂` in `C`
satisfying `C₂` admits values for `ā₁` in `C` satisfying `C₁` and yielding a smaller instance. -/
theorem subsumesIn_iff_forall :
    SubsumesIn C c S₁ S₂ ↔
      ∀ μ : F ⊕ B₂ → Tree n, (∀ v, C (μ v)) → TermSat c μ S₂.constraints →
        ∃ σ : B₁ → Tree n, (∀ b, C (σ b)) ∧ TermSat c (Sum.elim (μ ∘ .inl) σ) S₁.constraints ∧
          (S₁.instantiate (Sum.elim (μ ∘ .inl) σ)).Le c (S₂.instantiate μ) := by
  constructor
  · intro H μ hμ hs
    obtain ⟨_, ⟨σ, hσ, hs₁, rfl⟩, hle⟩ := H (μ ∘ .inl) (fun _ => hμ _) (S₂.instantiate μ)
      ⟨μ ∘ .inr, fun _ => hμ _, by rwa [Sum.elim_comp_inl_inr], by rw [Sum.elim_comp_inl_inr]⟩
    exact ⟨σ, hσ, hs₁, hle⟩
  · rintro H η hη _ ⟨ρ, hρ, hs, rfl⟩
    obtain ⟨σ, hσ, hs₁, hle⟩ := H (Sum.elim η ρ) (by rintro (x | b); exacts [hη x, hρ b]) hs
    exact ⟨_, ⟨σ, hσ, hs₁, rfl⟩, hle⟩

/-- **Subsumption formula (compatible domains).** When `Dom Γ₁ ⊆ Dom Γ₂`, `S₁ ≤ S₂` holds in tree
class `C` if and only if `C₂ ⊨ ∃ ā₁. (C₁ ∧ R₁₂)`. -/
theorem subsumesIn_iff (hdom : S₁.context.keys ⊆ S₂.context.keys) :
    SubsumesIn C c S₁ S₂ ↔ ExistsEntailsTermIn C c S₂.constraints (subsumptionGoal S₁ S₂) := by
  rw [subsumesIn_iff_forall]
  refine forall₃_congr fun μ _ _ => exists_congr fun σ => and_congr_right fun _ => ?_
  rw [termSat_subsumptionGoal, SchemeInstance.Le]
  have hd : ∀ v, ((S₁.instantiate (Sum.elim (μ ∘ .inl) σ)).context v).isSome →
      ((S₂.instantiate μ).context v).isSome := fun v h =>
    (isSome_instantiate_context _ _ v).mpr (hdom ((isSome_instantiate_context _ _ v).mp h))
  exact ⟨fun ⟨h₁, h₂, _, h₃⟩ => ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, hd, h₃⟩⟩

/-- **Subsumption formula (incompatible domains).** When `Dom Γ₁ ⊄ Dom Γ₂`, `S₁ ≤ S₂` holds in `C`
if and only if `C₂` has no solution in `C`. -/
theorem subsumesIn_iff_of_not_subset (hdom : ¬ S₁.context.keys ⊆ S₂.context.keys) :
    SubsumesIn C c S₁ S₂ ↔
      ¬ ∃ μ : F ⊕ B₂ → Tree n, (∀ v, C (μ v)) ∧ TermSat c μ S₂.constraints := by
  obtain ⟨v, hv₁, hv₂⟩ : ∃ v, v ∈ S₁.context.keys ∧ v ∉ S₂.context.keys := by
    refine Classical.byContradiction fun h => hdom fun v hv => ?_
    by_contra hv'
    exact h ⟨v, hv, hv'⟩
  rw [subsumesIn_iff_forall]
  constructor
  · rintro H ⟨μ, hμ, hs⟩
    obtain ⟨σ, -, -, -, hd, -⟩ := H μ hμ hs
    exact hv₂ ((isSome_instantiate_context _ _ v).mp
      (hd v ((isSome_instantiate_context _ _ v).mpr hv₁)))
  · exact fun H μ hμ hs => absurd ⟨μ, hμ, hs⟩ H

/-- Unsatisfiable consequent `f(⊥, …, ⊥) ≤ ⊥` over `{⊥, f, ⊤}` with no hidden variables. -/
def unsatGoal {X : Type*} : TermSystem n (X ⊕ Empty) := [.le (.node fun _ => .bot) .bot]

/-- Unsatisfiable consequent `f(⊥, …, ⊥) ≤ ⊥` over `{⊥, f}` with no hidden variables. -/
def bfUnsatGoal {X : Type*} : BFTermSystem n (X ⊕ Empty) := [.le (.node fun _ => .bot) .bot]

/-- A system entails `unsatGoal` in `C` if and only if it has no solution in `C`. -/
theorem existsEntailsTermIn_unsatGoal_iff {X : Type*} (φ : TermSystem n X) :
    ExistsEntailsTermIn C c φ unsatGoal ↔
      ¬ ∃ ρ : X → Tree n, (∀ x, C (ρ x)) ∧ TermSat c ρ φ := by
  constructor
  · rintro H ⟨ρ, hρ, hs⟩
    obtain ⟨σ, -, h⟩ := H ρ hρ hs
    simp [unsatGoal, TermLit.Holds] at h
  · exact fun H ρ hρ hs => absurd ⟨ρ, hρ, hs⟩ H

/-- When `Dom Γ₁ ⊄ Dom Γ₂`, `S₁ ≤ S₂` is equivalent to `C₂ ⊨ unsatGoal`. -/
theorem subsumesIn_iff_unsatGoal (hdom : ¬ S₁.context.keys ⊆ S₂.context.keys) :
    SubsumesIn C c S₁ S₂ ↔ ExistsEntailsTermIn C c S₂.constraints unsatGoal :=
  (subsumesIn_iff_of_not_subset hdom).trans (existsEntailsTermIn_unsatGoal_iff _).symm

end Formula

section FormulaTopFree

variable [DecidableEq P] {F B₁ B₂ : Type*} {C : Tree n → Prop}
  {S₁ : Scheme P (BFTerm n (F ⊕ B₁))} {S₂ : Scheme P (BFTerm n (F ⊕ B₂))}

/-- Subsumption formula over `{⊥, f}` when `Dom Γ₁ ⊆ Dom Γ₂`. -/
theorem subsumesTopFreeIn_iff (hdom : S₁.context.keys ⊆ S₂.context.keys) :
    SubsumesIn C (fun _ => false) (S₁.map BFTerm.toTerm) (S₂.map BFTerm.toTerm) ↔
      ExistsEntailsTermIn C (fun _ => false) (S₂.constraints.map (TermLit.map BFTerm.toTerm))
        ((bfSubsumptionGoal S₁ S₂).map (TermLit.map BFTerm.toTerm)) := by
  rw [map_bfSubsumptionGoal]
  exact subsumesIn_iff (by simpa using hdom)

/-- Subsumption formula over `{⊥, f}` when `Dom Γ₁ ⊄ Dom Γ₂`. -/
theorem subsumesTopFreeIn_iff_unsatGoal (hdom : ¬ S₁.context.keys ⊆ S₂.context.keys) :
    SubsumesIn C (fun _ => false) (S₁.map BFTerm.toTerm) (S₂.map BFTerm.toTerm) ↔
      ExistsEntailsTermIn C (fun _ => false) (S₂.constraints.map (TermLit.map BFTerm.toTerm))
        (bfUnsatGoal.map (TermLit.map BFTerm.toTerm)) :=
  subsumesIn_iff_unsatGoal (by simpa using hdom)

end FormulaTopFree

/-! ## Deciders -/

section Deciders

variable [DecidableEq P] {F B₁ B₂ : Type*} [Fintype F] [DecidableEq F] [Fintype B₁]
  [DecidableEq B₁] [Fintype B₂] [DecidableEq B₂]

/-- Decide full-signature scheme subsumption in tree class `D` via the subsumption reduction. -/
@[instance_reducible] def decideSubsumesIn (D : TreeClass) (c : Fin n → Bool)
    (S₁ : Scheme P (Term n (F ⊕ B₁))) (S₂ : Scheme P (Term n (F ⊕ B₂))) :
    Decidable (SubsumesIn D.Contains c S₁ S₂) :=
  if hdom : S₁.context.keys ⊆ S₂.context.keys then
    @decidable_of_iff _ _ (subsumesIn_iff hdom).symm (decideExistsEntailsTermIn D c _ _)
  else
    @decidable_of_iff _ _ (subsumesIn_iff_unsatGoal hdom).symm
      (decideExistsEntailsTermIn D c _ _)

/-- Decide covariant `{⊥, f}`-scheme subsumption over top-free trees in tree class `D`. -/
@[instance_reducible] def decideSubsumesTopFreeIn (D : TreeClass)
    (S₁ : Scheme P (BFTerm n (F ⊕ B₁))) (S₂ : Scheme P (BFTerm n (F ⊕ B₂))) :
    Decidable (SubsumesIn D.ContainsTopFree (fun _ => false) (S₁.map BFTerm.toTerm)
      (S₂.map BFTerm.toTerm)) :=
  if hdom : S₁.context.keys ⊆ S₂.context.keys then
    @decidable_of_iff _ _ (subsumesTopFreeIn_iff hdom).symm
      (decideExistsEntailsTermTopFreeIn D S₂.constraints (bfSubsumptionGoal S₁ S₂))
  else
    @decidable_of_iff _ _ (subsumesTopFreeIn_iff_unsatGoal hdom).symm
      (decideExistsEntailsTermTopFreeIn D S₂.constraints bfUnsatGoal)

/-- Decide scheme subsumption over arbitrary trees. -/
@[instance_reducible] def decideSubsumes (c : Fin n → Bool) (S₁ : Scheme P (Term n (F ⊕ B₁)))
    (S₂ : Scheme P (Term n (F ⊕ B₂))) : Decidable (Subsumes c S₁ S₂) :=
  decideSubsumesIn .arbitrary c S₁ S₂

/-- `decideSubsumes` returns `true` if and only if arbitrary-tree subsumption holds. -/
theorem decideSubsumes_correct (c : Fin n → Bool) (S₁ : Scheme P (Term n (F ⊕ B₁)))
    (S₂ : Scheme P (Term n (F ⊕ B₂))) :
    @decide _ (decideSubsumes c S₁ S₂) = true ↔ Subsumes c S₁ S₂ :=
  @decide_eq_true_iff _ (decideSubsumes c S₁ S₂)

/-- Decide scheme subsumption over regular trees. -/
@[instance_reducible] def decideSubsumesReg (c : Fin n → Bool)
    (S₁ : Scheme P (Term n (F ⊕ B₁))) (S₂ : Scheme P (Term n (F ⊕ B₂))) :
    Decidable (SubsumesReg c S₁ S₂) :=
  decideSubsumesIn .regular c S₁ S₂

/-- `decideSubsumesReg` returns `true` if and only if regular-tree subsumption holds. -/
theorem decideSubsumesReg_correct (c : Fin n → Bool) (S₁ : Scheme P (Term n (F ⊕ B₁)))
    (S₂ : Scheme P (Term n (F ⊕ B₂))) :
    @decide _ (decideSubsumesReg c S₁ S₂) = true ↔ SubsumesReg c S₁ S₂ :=
  @decide_eq_true_iff _ (decideSubsumesReg c S₁ S₂)

/-- Decide scheme subsumption over finite trees. -/
@[instance_reducible] def decideSubsumesFin (c : Fin n → Bool)
    (S₁ : Scheme P (Term n (F ⊕ B₁))) (S₂ : Scheme P (Term n (F ⊕ B₂))) :
    Decidable (SubsumesFin c S₁ S₂) :=
  decideSubsumesIn .finite c S₁ S₂

/-- `decideSubsumesFin` returns `true` if and only if finite-tree subsumption holds. -/
theorem decideSubsumesFin_correct (c : Fin n → Bool) (S₁ : Scheme P (Term n (F ⊕ B₁)))
    (S₂ : Scheme P (Term n (F ⊕ B₂))) :
    @decide _ (decideSubsumesFin c S₁ S₂) = true ↔ SubsumesFin c S₁ S₂ :=
  @decide_eq_true_iff _ (decideSubsumesFin c S₁ S₂)

/-- Decide covariant `{⊥, f}`-scheme subsumption over arbitrary top-free trees. -/
@[instance_reducible] def decideSubsumesTopFree (S₁ : Scheme P (BFTerm n (F ⊕ B₁)))
    (S₂ : Scheme P (BFTerm n (F ⊕ B₂))) : Decidable (SubsumesTopFree S₁ S₂) :=
  decideSubsumesTopFreeIn .arbitrary S₁ S₂

/-- `decideSubsumesTopFree` returns `true` if and only if top-free subsumption holds. -/
theorem decideSubsumesTopFree_correct (S₁ : Scheme P (BFTerm n (F ⊕ B₁)))
    (S₂ : Scheme P (BFTerm n (F ⊕ B₂))) :
    @decide _ (decideSubsumesTopFree S₁ S₂) = true ↔ SubsumesTopFree S₁ S₂ :=
  @decide_eq_true_iff _ (decideSubsumesTopFree S₁ S₂)

/-- Decide covariant `{⊥, f}`-scheme subsumption over regular top-free trees. -/
@[instance_reducible] def decideSubsumesTopFreeReg (S₁ : Scheme P (BFTerm n (F ⊕ B₁)))
    (S₂ : Scheme P (BFTerm n (F ⊕ B₂))) : Decidable (SubsumesTopFreeReg S₁ S₂) :=
  decideSubsumesTopFreeIn .regular S₁ S₂

/-- `decideSubsumesTopFreeReg` returns `true` if and only if top-free regular subsumption holds. -/
theorem decideSubsumesTopFreeReg_correct (S₁ : Scheme P (BFTerm n (F ⊕ B₁)))
    (S₂ : Scheme P (BFTerm n (F ⊕ B₂))) :
    @decide _ (decideSubsumesTopFreeReg S₁ S₂) = true ↔ SubsumesTopFreeReg S₁ S₂ :=
  @decide_eq_true_iff _ (decideSubsumesTopFreeReg S₁ S₂)

/-- Decide covariant `{⊥, f}`-scheme subsumption over finite top-free trees. -/
@[instance_reducible] def decideSubsumesTopFreeFin (S₁ : Scheme P (BFTerm n (F ⊕ B₁)))
    (S₂ : Scheme P (BFTerm n (F ⊕ B₂))) : Decidable (SubsumesTopFreeFin S₁ S₂) :=
  decideSubsumesTopFreeIn .finite S₁ S₂

/-- `decideSubsumesTopFreeFin` returns `true` if and only if top-free finite subsumption holds. -/
theorem decideSubsumesTopFreeFin_correct (S₁ : Scheme P (BFTerm n (F ⊕ B₁)))
    (S₂ : Scheme P (BFTerm n (F ⊕ B₂))) :
    @decide _ (decideSubsumesTopFreeFin S₁ S₂) = true ↔ SubsumesTopFreeFin S₁ S₂ :=
  @decide_eq_true_iff _ (decideSubsumesTopFreeFin S₁ S₂)

end Deciders

/-! ## Regular and arbitrary trees agree -/

section Regular

variable [DecidableEq P] {F B₁ B₂ : Type*} [Fintype F] [Fintype B₁] [Fintype B₂]

/-- Over `{⊥, f, ⊤}`, regular-tree subsumption (Trifonov and Smith's setting) coincides with
arbitrary-tree subsumption. -/
theorem subsumesReg_iff (c : Fin n → Bool) (S₁ : Scheme P (Term n (F ⊕ B₁)))
    (S₂ : Scheme P (Term n (F ⊕ B₂))) : SubsumesReg c S₁ S₂ ↔ Subsumes c S₁ S₂ := by
  by_cases hdom : S₁.context.keys ⊆ S₂.context.keys
  · rw [SubsumesReg, Subsumes, subsumesIn_iff hdom, subsumesIn_iff hdom]
    exact existsEntailsTermReg_iff c _ _
  · rw [SubsumesReg, Subsumes, subsumesIn_iff_unsatGoal hdom, subsumesIn_iff_unsatGoal hdom]
    exact existsEntailsTermReg_iff c _ _

/-- Over `{⊥, f}`, regular and arbitrary top-free subsumption coincide. -/
theorem subsumesTopFreeReg_iff (S₁ : Scheme P (BFTerm n (F ⊕ B₁)))
    (S₂ : Scheme P (BFTerm n (F ⊕ B₂))) : SubsumesTopFreeReg S₁ S₂ ↔ SubsumesTopFree S₁ S₂ := by
  by_cases hdom : S₁.context.keys ⊆ S₂.context.keys
  · rw [SubsumesTopFreeReg, SubsumesTopFree, subsumesTopFreeIn_iff hdom,
      subsumesTopFreeIn_iff hdom]
    exact existsEntailsTermTopFreeReg_iff _ _
  · rw [SubsumesTopFreeReg, SubsumesTopFree, subsumesTopFreeIn_iff_unsatGoal hdom,
      subsumesTopFreeIn_iff_unsatGoal hdom]
    exact existsEntailsTermTopFreeReg_iff _ _

end Regular

end DeciENSSE
