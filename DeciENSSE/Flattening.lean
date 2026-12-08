import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sets
import DeciENSSE.Main
import DeciENSSE.Terms

/-! # Flattening

Flattening reduces existential entailment between systems of type expressions (`DeciENSSE.Terms`)
to existential entailment between flat systems, which `DeciENSSE.Core.Main` decides.

Every distinct non-variable subexpression `e` of a system receives a fresh name `v_e`, while each
variable names itself. Each occurrence of `e = f(e₀, …, e_{n-1})` emits the two *defining
literals* `v_e ≤ f(v_{e₀}, …, v_{e_{n-1}})` and `f(v_{e₀}, …, v_{e_{n-1}}) ≤ v_e`, and each
constant emits `v_e = ⊥` or `v_e = ⊤`. Each constraint `e ≤ e'` becomes `v_e ≤ v_{e'}`, and
`e = e'` becomes both inequalities. By antisymmetry, the defining literals force `v_e = e`, so
every variable assignment extends uniquely to the names (`Flattening.satT_flatten`). Antecedent
names become visible variables and consequent names become hidden variables, preserving
existential entailment in every tree class closed under subexpression evaluation at linear flat
size (`Flattening.flatSize_flatten_le`, `Flattening.card_name_le`).

Names are represented directly as subexpressions (`Flattening.Name`), so equal subexpressions share
one name. Over `{⊥, f}`, the deciders additionally apply the top-freeness guards of
`DeciENSSE.TopFree` to all variables, including the introduced names.

## Main declarations

- `Flattening.flatten`, `Flattening.flattenCons`: flattening of an antecedent and a consequent.
- `Flattening.existsEntailsTermIn_iff_flatten`: **the flattening lemma**, together with its six
  class/signature instances (`existsEntailsTerm_iff_flatten`, …,
  `existsEntailsTermTopFreeFin_iff_flatten`) and `Flattening.top_notMem_flatten`.
- `Flattening.card_name_le`, `Flattening.flatSize_flatten_le`,
  `Flattening.flatSize_flattenCons_le`: linear size bounds.
- `existsEntailsTermTopFreeIn_iff_core`: reduction of `{⊥, f}` term entailment to full-signature
  flat entailment via flattening and guards.
- `decideExistsEntailsTermIn`, `decideExistsEntailsTermTopFreeIn`, and the six specialized
  deciders `decideExistsEntailsTerm*` with their `_correct` theorems.
- `existsEntailsTermReg_iff`, `existsEntailsTermTopFreeReg_iff`: equivalence of regular and
  arbitrary term entailment.
-/

namespace DeciENSSE

open Core.Full

variable {n : ℕ} {V W X Y Z : Type*}

/-! ## Flattening -/

namespace Flattening

/-- Non-variable subexpressions of a term system, with repetitions. -/
def names (φ : TermSystem n V) : List (Term n V) :=
  φ.flatMap TermLit.names

/-- Distinct non-variable subexpressions of `φ`, used as fresh flat variable names. -/
abbrev Name (φ : TermSystem n V) := {e : Term n V // e ∈ names φ}

/-- Equality of subexpression names is decidable. -/
instance [DecidableEq V] (φ : TermSystem n V) : DecidableEq (Name φ) :=
  inferInstanceAs (DecidableEq {e // e ∈ names φ})

/-- A term system introduces finitely many names. -/
instance [DecidableEq V] (φ : TermSystem n V) : Fintype (Name φ) :=
  inferInstanceAs (Fintype {e // e ∈ names φ})

/-- Subexpressions of any constraint in `φ` appear in `names φ`. -/
theorem names_subset_of_mem {φ : TermSystem n V} {l : TermLit (Term n V)} (hl : l ∈ φ) :
    l.names ⊆ names φ :=
  fun _ he => List.mem_flatMap.mpr ⟨l, hl, he⟩

/-- `names φ` is closed under taking subexpressions. -/
theorem names_closed (φ : TermSystem n V) : ∀ e ∈ names φ, e.names ⊆ names φ := by
  intro e he
  obtain ⟨l, hl, he⟩ := List.mem_flatMap.mp he
  refine List.Subset.trans ?_ (names_subset_of_mem hl)
  cases l with
  | le t t' | eq t t' =>
    rcases List.mem_append.mp he with he | he
    · exact List.Subset.trans (Term.names_subset_of_mem he) (List.subset_append_left _ _)
    · exact List.Subset.trans (Term.names_subset_of_mem he) (List.subset_append_right _ _)

/-- No bare variable appears in `names φ`. -/
theorem var_notMem (φ : TermSystem n V) (x : V) : Term.var x ∉ names φ := by
  intro h
  obtain ⟨l, -, he⟩ := List.mem_flatMap.mp h
  cases l with
  | le t t' | eq t t' =>
    rcases List.mem_append.mp he with he | he
    · exact Term.var_notMem_names x t he
    · exact Term.var_notMem_names x t' he

variable {L : List (Term n V)}

/-- Flat variable standing for `e`: `e` itself if it is a variable, and its subexpression name
otherwise. -/
def nameOf (L : List (Term n V)) : (e : Term n V) → e.names ⊆ L → V ⊕ {e // e ∈ L}
  | .var x, _ => .inl x
  | .bot, h => .inr ⟨.bot, h (List.mem_singleton_self _)⟩
  | .top, h => .inr ⟨.top, h (List.mem_singleton_self _)⟩
  | .node a, h => .inr ⟨.node a, h List.mem_cons_self⟩

/-- Defining flat literals for a name: `v_e ≤ f(v_{eᵢ})ᵢ` and `f(v_{eᵢ})ᵢ ≤ v_e` for a constructor
node, `v_e = ⊥` for `⊥`, and `v_e = ⊤` for `⊤`. -/
def definingLits (L : List (Term n V)) (hL : ∀ e ∈ L, e.names ⊆ L) :
    {e // e ∈ L} → List (LitT n (V ⊕ {e // e ∈ L}))
  | ⟨.var _, _⟩ => []
  | ⟨.bot, h⟩ => [.eqBot (.inr ⟨.bot, h⟩)]
  | ⟨.top, h⟩ => [.eqTop (.inr ⟨.top, h⟩)]
  | ⟨.node a, h⟩ =>
    [.leF (.inr ⟨.node a, h⟩) fun i =>
        nameOf L (a i) (List.Subset.trans (Term.names_child_subset a i) (hL _ h)),
      .fLe (fun i => nameOf L (a i) (List.Subset.trans (Term.names_child_subset a i) (hL _ h)))
        (.inr ⟨.node a, h⟩)]

/-- Flat literals replacing a term constraint: `v_e ≤ v_{e'}` for `e ≤ e'`, and both directions
for `e = e'`. -/
def flatLits (L : List (Term n V)) :
    (l : TermLit (Term n V)) → l.names ⊆ L → List (LitT n (V ⊕ {e // e ∈ L}))
  | .le e e', h =>
    [.le (nameOf L e (List.Subset.trans (List.subset_append_left _ _) h))
      (nameOf L e' (List.Subset.trans (List.subset_append_right _ _) h))]
  | .eq e e', h =>
    [.le (nameOf L e (List.Subset.trans (List.subset_append_left _ _) h))
      (nameOf L e' (List.Subset.trans (List.subset_append_right _ _) h)),
     .le (nameOf L e' (List.Subset.trans (List.subset_append_right _ _) h))
      (nameOf L e (List.Subset.trans (List.subset_append_left _ _) h))]

/-- **Flattening** of a term system `φ` over `V`: the flat system over `V ⊕ Name φ` consisting of
the replaced constraints and the defining literals of all listed subexpressions. -/
def flatten (φ : TermSystem n V) : List (LitT n (V ⊕ Name φ)) :=
  φ.attach.flatMap (fun l => flatLits (names φ) l.1 (names_subset_of_mem l.2)) ++
    (names φ).attach.flatMap (definingLits (names φ) (names_closed φ))

/-- The flattened inequality literal for any `e ≤ e'` in `φ` belongs to `flatten φ`. -/
theorem le_mem_flatten {φ : TermSystem n V} {e e' : Term n V} (hl : TermLit.le e e' ∈ φ) :
    LitT.le (nameOf (names φ) e
        (List.Subset.trans (List.subset_append_left _ _) (names_subset_of_mem hl)))
      (nameOf (names φ) e'
        (List.Subset.trans (List.subset_append_right _ _) (names_subset_of_mem hl))) ∈
      flatten φ :=
  List.mem_append_left _
    (List.mem_flatMap.mpr ⟨⟨_, hl⟩, List.mem_attach _ _, List.mem_singleton_self _⟩)

/-- The lower defining literal `f(v_{eᵢ})ᵢ ≤ v_e` of a constructor name belongs to `flatten φ`. -/
theorem fLe_mem_flatten {φ : TermSystem n V} {a : Fin n → Term n V} (h : .node a ∈ names φ) :
    LitT.fLe (fun i => nameOf (names φ) (a i)
      (List.Subset.trans (Term.names_child_subset a i) (names_closed φ _ h)))
      (.inr ⟨.node a, h⟩) ∈ flatten φ :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨⟨_, h⟩, List.mem_attach _ _, List.mem_cons_of_mem _ List.mem_cons_self⟩)

/-- Variable embedding for a flattened consequent: places visible variables `X` into `X ⊕ Y`, and
both hidden variables `Z` and consequent names `W` into `Z ⊕ W`. -/
def consMap : (X ⊕ Z) ⊕ W → (X ⊕ Y) ⊕ (Z ⊕ W) :=
  Sum.elim (Sum.map .inl .inl) (.inr ∘ .inr)

/-- Flattening of a consequent `ψ` over `X ⊕ Z`, viewed over visible variables `X ⊕ Y` and hidden
variables `Z ⊕ Name ψ`. -/
def flattenCons (ψ : TermSystem n (X ⊕ Z)) : List (LitT n ((X ⊕ Y) ⊕ (Z ⊕ Name ψ))) :=
  (flatten ψ).map (LitT.map consMap)

/-! ### Satisfaction of the flattened system -/

/-- `τ` is a *naming* when every subexpression name is assigned the evaluation of its expression
under the variable part `τ ∘ .inl`. -/
def IsNaming (L : List (Term n V)) (τ : V ⊕ {e // e ∈ L} → Tree n) : Prop :=
  ∀ e : {e // e ∈ L}, τ (.inr e) = e.1.eval (τ ∘ .inl)

/-- Canonical extension of a variable assignment `ρ` to subexpression names by evaluation. -/
def extend (L : List (Term n V)) (ρ : V → Tree n) : V ⊕ {e // e ∈ L} → Tree n :=
  Sum.elim ρ fun e => e.1.eval ρ

/-- `extend L ρ` is a naming. -/
theorem isNaming_extend (ρ : V → Tree n) : IsNaming L (extend L ρ) := fun _ => rfl

/-- The flat variable for `e` evaluates to `e.eval (τ ∘ .inl)` provided `τ` assigns that value when
`e ∈ L`. -/
theorem eval_nameOf_of {τ : V ⊕ {e // e ∈ L} → Tree n} {e : Term n V} (h : e.names ⊆ L)
    (he : ∀ h' : e ∈ L, τ (.inr ⟨e, h'⟩) = e.eval (τ ∘ .inl)) :
    τ (nameOf L e h) = e.eval (τ ∘ .inl) := by
  cases e with
  | var _ => rfl
  | bot | top | node _ => exact he _

/-- Under a naming, the flat variable for `e` evaluates to `e.eval (τ ∘ .inl)`. -/
theorem eval_nameOf {τ : V ⊕ {e // e ∈ L} → Tree n} (hτ : IsNaming L τ) (e : Term n V)
    (h : e.names ⊆ L) : τ (nameOf L e h) = e.eval (τ ∘ .inl) :=
  eval_nameOf_of h fun h' => hτ ⟨e, h'⟩

/-- The defining literals hold if and only if every name receives the value of its expression. -/
theorem satT_definingLits_iff (hL : ∀ e ∈ L, e.names ⊆ L) (hv : ∀ x, Term.var x ∉ L)
    (c : Fin n → Bool) (τ : V ⊕ {e // e ∈ L} → Tree n) :
    SatT c τ (L.attach.flatMap (definingLits L hL)) ↔ IsNaming L τ := by
  rw [satT_flatMap]
  constructor
  · intro hs
    suffices key : ∀ (e : Term n V) (h : e ∈ L), τ (.inr ⟨e, h⟩) = e.eval (τ ∘ .inl) from
      fun e => key e.1 e.2
    intro e
    induction e with
    | var x => exact fun h => absurd h (hv x)
    | bot =>
      intro h
      exact hs ⟨.bot, h⟩ (List.mem_attach _ _) _ (List.mem_singleton_self _)
    | top =>
      intro h
      exact hs ⟨.top, h⟩ (List.mem_attach _ _) _ (List.mem_singleton_self _)
    | node a ih =>
      intro h
      have hd := hs ⟨.node a, h⟩ (List.mem_attach _ _)
      have h₁ := hd _ List.mem_cons_self
      have h₂ := hd _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simp only [HoldsT] at h₁ h₂
      rw [treeLe_antisymm h₁ h₂, Term.eval_node]
      congr 1
      funext i
      exact eval_nameOf_of _ (ih i)
  · rintro hτ ⟨e, h⟩ -
    cases e with
    | var => simp [definingLits, SatT]
    | bot => simpa [definingLits, SatT, HoldsT] using hτ ⟨.bot, h⟩
    | top => simpa [definingLits, SatT, HoldsT] using hτ ⟨.top, h⟩
    | node a =>
      have hc : (τ ∘ fun i =>
          nameOf L (a i) (List.Subset.trans (Term.names_child_subset a i) (hL _ h))) =
          fun i => (a i).eval (τ ∘ .inl) := funext fun i => eval_nameOf hτ _ _
      have he : τ (.inr ⟨.node a, h⟩) = Tree.node fun i => (a i).eval (τ ∘ .inl) :=
        hτ ⟨_, h⟩
      simp only [definingLits, SatT, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, HoldsT, hc, he]
      exact ⟨treeLe_refl _ _, treeLe_refl _ _⟩

/-- Under a naming, the flat literals for a constraint enforce that constraint. -/
theorem satT_flatLits {τ : V ⊕ {e // e ∈ L} → Tree n} (hτ : IsNaming L τ) (c : Fin n → Bool)
    (l : TermLit (Term n V)) (h : l.names ⊆ L) :
    SatT c τ (flatLits L l h) ↔ l.Holds c (τ ∘ .inl) := by
  cases l with
  | le e e' =>
    simp only [flatLits, SatT, List.mem_singleton, forall_eq, HoldsT, TermLit.Holds]
    rw [eval_nameOf hτ, eval_nameOf hτ]
  | eq e e' =>
    simp only [flatLits, SatT, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, HoldsT, TermLit.Holds]
    rw [eval_nameOf hτ, eval_nameOf hτ]
    exact ⟨fun h => treeLe_antisymm h.1 h.2, fun h => h ▸ ⟨treeLe_refl _ _, treeLe_refl _ _⟩⟩

/-- An assignment solves `flatten φ` if and only if it is a naming and its restriction to `V`
solves `φ`. -/
theorem satT_flatten (c : Fin n → Bool) (φ : TermSystem n V) (τ : V ⊕ Name φ → Tree n) :
    SatT c τ (flatten φ) ↔ IsNaming (names φ) τ ∧ TermSat c (τ ∘ .inl) φ := by
  rw [flatten, satT_append, satT_definingLits_iff (names_closed φ) (var_notMem φ), satT_flatMap]
  constructor
  · rintro ⟨h₁, hτ⟩
    exact ⟨hτ, fun l hl => (satT_flatLits hτ c l _).mp (h₁ ⟨l, hl⟩ (List.mem_attach _ _))⟩
  · rintro ⟨hτ, h⟩
    exact ⟨fun l _ => (satT_flatLits hτ c l.1 _).mpr (h l.1 l.2), hτ⟩

/-- Satisfaction of a flattened consequent `flattenCons ψ`. -/
theorem satT_flattenCons (c : Fin n → Bool) (ψ : TermSystem n (X ⊕ Z))
    (ρ : X ⊕ Y → Tree n) (σ : Z ⊕ Name ψ → Tree n) :
    SatT c (Sum.elim ρ σ) (flattenCons ψ) ↔
      IsNaming (names ψ) (Sum.elim (Sum.elim (ρ ∘ .inl) (σ ∘ .inl)) (σ ∘ .inr)) ∧
        TermSat c (Sum.elim (ρ ∘ .inl) (σ ∘ .inl)) ψ := by
  have hm : Sum.elim ρ σ ∘ consMap = Sum.elim (Sum.elim (ρ ∘ .inl) (σ ∘ .inl)) (σ ∘ .inr) := by
    funext v; rcases v with (x | z) | e <;> rfl
  rw [flattenCons, satT_map, hm, satT_flatten]
  rfl

/-! ### The flattening lemma -/

/-- A tree class `C` is closed under evaluating every expression in `L` at assignments into `C`. -/
def EvalClosed (C : Tree n → Prop) (L : List (Term n V)) : Prop :=
  ∀ ρ : V → Tree n, (∀ v, C (ρ v)) → ∀ e ∈ L, C (e.eval ρ)

/-- A `TermClosed` class is `EvalClosed` on every list of expressions. -/
theorem _root_.DeciENSSE.TermClosed.evalClosed {C : Tree n → Prop} (hC : TermClosed C)
    (L : List (Term n V)) : EvalClosed C L :=
  fun _ hρ e _ => hC.eval hρ e

/-- A `BFTermClosed` class is `EvalClosed` on the subexpressions of any `{⊥, f}`-system. -/
theorem _root_.DeciENSSE.BFTermClosed.evalClosed {C : Tree n → Prop} (hC : BFTermClosed C)
    (φ : BFTermSystem n V) : EvalClosed C (names (φ.map (TermLit.map BFTerm.toTerm))) := by
  intro ρ hρ e he
  obtain ⟨l, hl, he⟩ := List.mem_flatMap.mp he
  obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl
  have hb : ∃ b : BFTerm n V, b.toTerm = e := by
    cases l with
    | le t t' | eq t t' =>
      rcases List.mem_append.mp he with he | he
      · exact BFTerm.exists_of_mem_names he
      · exact BFTerm.exists_of_mem_names he
  obtain ⟨b, rfl⟩ := hb
  exact hC.eval hρ b

/-- **The flattening lemma.** In any tree class `C` closed under evaluating the subexpressions of
both systems, `φ ⊨ ∃ z̄. ψ` holds if and only if `flatten φ` entails `flattenCons ψ` over `C`. -/
theorem existsEntailsTermIn_iff_flatten {C : Tree n → Prop} {c : Fin n → Bool}
    {φ : TermSystem n X} {ψ : TermSystem n (X ⊕ Z)} (hφ : EvalClosed C (names φ))
    (hψ : EvalClosed C (names ψ)) :
    ExistsEntailsTermIn C c φ ψ ↔ ExistsEntailsTIn C c (flatten φ) (flattenCons ψ) := by
  constructor
  · intro H ρ hρ hs
    obtain ⟨-, hφs⟩ := (satT_flatten c φ ρ).mp hs
    obtain ⟨σ, hσ, hψs⟩ := H (ρ ∘ .inl) (fun x => hρ _) hφs
    have hμ : ∀ v, C (Sum.elim (ρ ∘ .inl) σ v) := by
      rintro (x | z)
      exacts [hρ _, hσ z]
    refine ⟨Sum.elim σ fun e => e.1.eval (Sum.elim (ρ ∘ .inl) σ), ?_, ?_⟩
    · rintro (z | e)
      exacts [hσ z, hψ _ hμ e.1 e.2]
    · rw [satT_flattenCons]
      exact ⟨isNaming_extend _, hψs⟩
  · intro H ρ hρ hs
    have hext : ∀ v, C (extend (names φ) ρ v) := by
      rintro (x | e)
      exacts [hρ x, hφ ρ hρ e.1 e.2]
    obtain ⟨σ, hσ, hψs⟩ := H _ hext ((satT_flatten c φ _).mpr ⟨isNaming_extend _, hs⟩)
    exact ⟨σ ∘ .inl, fun z => hσ _, ((satT_flattenCons c ψ _ σ).mp hψs).2⟩

/-- Flattening a `{⊥, f}`-system introduces no `v = ⊤` literal. -/
theorem top_notMem_flatten (φ : BFTermSystem n V) (u) :
    LitT.eqTop u ∉ flatten (φ.map (TermLit.map BFTerm.toTerm)) := by
  have htop : Term.top ∉ names (φ.map (TermLit.map BFTerm.toTerm)) := fun h => by
    obtain ⟨l, hl, he⟩ := List.mem_flatMap.mp h
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl
    have hb : ∃ b : BFTerm n V, b.toTerm = .top := by
      cases l with
      | le t t' | eq t t' =>
        rcases List.mem_append.mp he with he | he
        · exact BFTerm.exists_of_mem_names he
        · exact BFTerm.exists_of_mem_names he
    obtain ⟨b, hb⟩ := hb
    cases b <;> simp [BFTerm.toTerm] at hb
  intro h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨⟨l, _⟩, -, h⟩ := List.mem_flatMap.mp h
    cases l <;> simp [flatLits] at h
  · obtain ⟨⟨e, he⟩, -, h⟩ := List.mem_flatMap.mp h
    cases e with
    | top => exact htop he
    | var | bot | node => simp [definingLits] at h

/-! ### Linear size bounds

Every distinct non-variable subexpression receives one name (`card_name_le`). Each occurrence of a
non-variable subexpression emits at most two defining literals of at most `n + 1` variable
occurrences each. Counting variable occurrences (`flatSize`) against expression symbols (`size`),
the flattened system has at most `6 · size φ` variable occurrences, independently of the arity. -/

/-- Number of variable occurrences in a flat literal. -/
def flatSize : LitT n V → ℕ
  | .le _ _ => 2
  | .fLe _ _ => n + 1
  | .leF _ _ => n + 1
  | .eqBot _ => 1
  | .eqTop _ => 1

/-- Variable renaming preserves `flatSize`. -/
@[simp] theorem flatSize_map (f : V → W) (l : LitT n V) : flatSize (l.map f) = flatSize l := by
  cases l <;> rfl

/-- Total symbol count of a term system. -/
def size (φ : TermSystem n V) : ℕ := (φ.map TermLit.size).sum

private theorem sum_flatMap_map {α β : Type*} (l : List α) (f : α → List β) (g : β → ℕ) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- Number of variable occurrences in the defining literals of a subexpression. -/
def definingSize : Term n V → ℕ
  | .var _ => 0
  | .bot => 1
  | .top => 1
  | .node _ => 2 * (n + 1)

/-- The defining literals of `e` have `definingSize e.1` variable occurrences. -/
theorem flatSize_definingLits (hL : ∀ e ∈ L, e.names ⊆ L) (e : {e // e ∈ L}) :
    ((definingLits L hL e).map flatSize).sum = definingSize e.1 := by
  obtain ⟨e, h⟩ := e
  cases e with
  | node => simp [definingLits, flatSize, definingSize]; omega
  | _ => simp [definingLits, flatSize, definingSize]

/-- The defining literals of all subexpressions of `t` have fewer than `4 · t.size` variable
occurrences. -/
theorem definingSize_names_le (t : Term n V) :
    (t.names.map definingSize).sum + 2 ≤ 4 * t.size := by
  induction t with
  | var => simp [Term.names, Term.size]
  | bot => simp [Term.names, Term.size, definingSize]
  | top => simp [Term.names, Term.size, definingSize]
  | node a ih =>
    have hs : ∑ i, ((((a i).names.map definingSize).sum) + 2) ≤ ∑ i, 4 * (a i).size :=
      Finset.sum_le_sum fun i _ => ih i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
    simp only [Term.names, Term.size, List.map_cons, List.sum_cons, definingSize,
      sum_flatMap_map, ← Fin.sum_univ_def] at hs ⊢
    omega

/-- The flat literals replacing a constraint have at most `2 · l.size` variable occurrences. -/
theorem flatSize_flatLits_le (l : TermLit (Term n V)) (h : l.names ⊆ L) :
    ((flatLits L l h).map flatSize).sum ≤ 2 * l.size := by
  cases l with
  | le e e' | eq e e' =>
    have he := e.size_pos
    have he' := e'.size_pos
    simp [flatLits, flatSize, TermLit.size]
    omega

/-- **Linear size.** `flatten φ` has at most `6 · size φ` variable occurrences. -/
theorem flatSize_flatten_le (φ : TermSystem n V) :
    ((flatten φ).map flatSize).sum ≤ 6 * size φ := by
  have h₁ : ((φ.attach.flatMap fun l => flatLits (names φ) l.1 (names_subset_of_mem l.2)).map
      flatSize).sum ≤ 2 * size φ := by
    rw [sum_flatMap_map]
    calc _ ≤ (φ.attach.map fun l => 2 * l.1.size).sum :=
          List.sum_le_sum fun l _ => flatSize_flatLits_le _ _
      _ = 2 * size φ := by
        rw [List.attach_map_val (f := fun l : TermLit (Term n V) => 2 * l.size),
          List.sum_map_mul_left, size]
  have h₂ : (((names φ).attach.flatMap (definingLits (names φ) (names_closed φ))).map
      flatSize).sum ≤ 4 * size φ := by
    rw [sum_flatMap_map]
    simp only [flatSize_definingLits]
    rw [List.attach_map_val (f := definingSize), names, sum_flatMap_map, size,
      ← List.sum_map_mul_left]
    apply List.sum_le_sum
    intro l _
    cases l with
    | le e e' | eq e e' =>
      have he := definingSize_names_le e
      have he' := definingSize_names_le e'
      simp only [TermLit.names, TermLit.size, List.map_append, List.sum_append]
      omega
  rw [flatten, List.map_append, List.sum_append]
  omega

/-- `flattenCons ψ` has at most `6 · size ψ` variable occurrences. -/
theorem flatSize_flattenCons_le (ψ : TermSystem n (X ⊕ Z)) :
    ((flattenCons (Y := Y) ψ).map flatSize).sum ≤ 6 * size ψ := by
  simpa [flattenCons, Function.comp_def] using flatSize_flatten_le ψ

/-- **Linear size.** `φ` introduces at most `size φ` fresh names. -/
theorem card_name_le [DecidableEq V] (φ : TermSystem n V) : Fintype.card (Name φ) ≤ size φ := by
  have hs : Function.Surjective fun i : Fin (names φ).length =>
      (⟨(names φ)[i], List.getElem_mem _⟩ : Name φ) := by
    rintro ⟨e, he⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    exact ⟨⟨i, hi⟩, rfl⟩
  refine (Fintype.card_le_of_surjective _ hs).trans ?_
  rw [Fintype.card_fin, names, List.length_flatMap, size]
  apply List.sum_le_sum
  intro l _
  cases l with
  | le e e' | eq e e' =>
    have he := e.length_names_le
    have he' := e'.length_names_le
    simp only [TermLit.names, TermLit.size, List.length_append]
    omega

/-! ### Complete variable lists for computable deciders -/

/-- Decide `p` using a procedure parameterized by a complete list of elements of a finite type,
extracted from `Fintype.truncEquivFin`. -/
@[instance_reducible] def decidableOfCompleteList {α : Type*} [Fintype α] [DecidableEq α]
    {p : Prop} (d : (xs : List α) → (∀ x, x ∈ xs) → Decidable p) : Decidable p :=
  Trunc.lift (fun e : α ≃ Fin (Fintype.card α) => d ((List.finRange _).map e.symm) fun x =>
      List.mem_map.mpr ⟨e x, List.mem_finRange _, e.symm_apply_apply x⟩)
    (fun _ _ => Subsingleton.elim _ _) (Fintype.truncEquivFin α)

/-- Complete list of variables of a flattened system given a complete list of original variables. -/
def varList {T : Type*} (xs : List V) (L : List T) : List (V ⊕ {e // e ∈ L}) :=
  xs.map .inl ++ L.attach.map .inr

/-- Every variable in `V ⊕ {e // e ∈ L}` appears in `varList xs L`. -/
theorem mem_varList {T : Type*} {xs : List V} (hxs : ∀ x, x ∈ xs) (L : List T) :
    ∀ v, v ∈ varList xs L := by
  rintro (x | e)
  · exact List.mem_append_left _ (List.mem_map_of_mem (hxs x))
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_attach _ e))

end Flattening

/-! ## Flattening in the three tree classes and both signatures -/

open Flattening

/-- Flattening lemma over arbitrary trees at any variance. -/
theorem existsEntailsTerm_iff_flatten (c : Fin n → Bool) (φ : TermSystem n X)
    (ψ : TermSystem n (X ⊕ Z)) :
    ExistsEntailsTerm c φ ψ ↔ ExistsEntailsT c (flatten φ) (flattenCons ψ) :=
  existsEntailsTermIn_iff_flatten (termClosed_all.evalClosed _) (termClosed_all.evalClosed _)

/-- Flattening lemma over regular trees at any variance. -/
theorem existsEntailsTermReg_iff_flatten (c : Fin n → Bool) (φ : TermSystem n X)
    (ψ : TermSystem n (X ⊕ Z)) :
    ExistsEntailsTermReg c φ ψ ↔ ExistsEntailsTReg c (flatten φ) (flattenCons ψ) :=
  (existsEntailsTermIn_iff_flatten (termClosed_reg.evalClosed _)
    (termClosed_reg.evalClosed _)).trans
    (TreeClass.regular.existsEntailsTIn_iff_presentation _ _ _)

/-- Flattening lemma over finite trees at any variance. -/
theorem existsEntailsTermFin_iff_flatten (c : Fin n → Bool) (φ : TermSystem n X)
    (ψ : TermSystem n (X ⊕ Z)) :
    ExistsEntailsTermFin c φ ψ ↔ ExistsEntailsTFin c (flatten φ) (flattenCons ψ) :=
  (existsEntailsTermIn_iff_flatten (termClosed_fin.evalClosed _)
    (termClosed_fin.evalClosed _)).trans
    (TreeClass.finite.existsEntailsTIn_iff_presentation _ _ _)

/-- Flattening lemma for `{⊥, f}`-systems over arbitrary top-free trees. -/
theorem existsEntailsTermTopFree_iff_flatten (φ : BFTermSystem n X)
    (ψ : BFTermSystem n (X ⊕ Z)) :
    ExistsEntailsTermTopFree φ ψ ↔
      ExistsEntailsTIn TopFree (fun _ => false) (flatten (φ.map (TermLit.map BFTerm.toTerm)))
        (flattenCons (ψ.map (TermLit.map BFTerm.toTerm))) :=
  existsEntailsTermIn_iff_flatten (bfTermClosed_topFree.evalClosed φ)
    (bfTermClosed_topFree.evalClosed ψ)

/-- Flattening lemma for `{⊥, f}`-systems over regular top-free trees. -/
theorem existsEntailsTermTopFreeReg_iff_flatten (φ : BFTermSystem n X)
    (ψ : BFTermSystem n (X ⊕ Z)) :
    ExistsEntailsTermTopFreeReg φ ψ ↔
      ExistsEntailsTIn (fun t => TopFree t ∧ ∃ g : RGraph n, g.unfold = t) (fun _ => false)
        (flatten (φ.map (TermLit.map BFTerm.toTerm)))
        (flattenCons (ψ.map (TermLit.map BFTerm.toTerm))) :=
  existsEntailsTermIn_iff_flatten (termClosed_reg.topFree.evalClosed φ)
    (termClosed_reg.topFree.evalClosed ψ)

/-- Flattening lemma for `{⊥, f}`-systems over finite top-free trees. -/
theorem existsEntailsTermTopFreeFin_iff_flatten (φ : BFTermSystem n X)
    (ψ : BFTermSystem n (X ⊕ Z)) :
    ExistsEntailsTermTopFreeFin φ ψ ↔
      ExistsEntailsTIn (fun t => TopFree t ∧ ∃ a : FTree n, a.toTree = t) (fun _ => false)
        (flatten (φ.map (TermLit.map BFTerm.toTerm)))
        (flattenCons (ψ.map (TermLit.map BFTerm.toTerm))) :=
  existsEntailsTermIn_iff_flatten (termClosed_fin.topFree.evalClosed φ)
    (termClosed_fin.topFree.evalClosed ψ)

/-- Over `{⊥, f}`, flattening followed by top-freeness guards reduces term entailment in tree
class `D` to covariant flat entailment over `{⊥, f, ⊤}` in `D`. -/
theorem existsEntailsTermTopFreeIn_iff_core (D : TreeClass) {xs : List X} (hxs : ∀ x, x ∈ xs)
    {zs : List Z} (hzs : ∀ z, z ∈ zs) (φ : BFTermSystem n X) (ψ : BFTermSystem n (X ⊕ Z)) :
    ExistsEntailsTermIn D.ContainsTopFree (fun _ => false) (φ.map (TermLit.map BFTerm.toTerm))
        (ψ.map (TermLit.map BFTerm.toTerm)) ↔
      ExistsEntailsTIn D.Contains (fun _ => false)
        (TopFree.gadgetAnte (varList xs _) (flatten _))
        (TopFree.gadgetCons (varList zs _)
          (flattenCons (Y := Name (φ.map (TermLit.map BFTerm.toTerm)))
            (ψ.map (TermLit.map BFTerm.toTerm)))) := by
  rw [D.containsTopFree_eq]
  exact (existsEntailsTermIn_iff_flatten (D.termClosed.topFree.evalClosed φ)
    (D.termClosed.topFree.evalClosed ψ)).trans
    (TopFree.existsEntailsTIn_iff_gadget D.hasGuards (mem_varList hxs _)
      (mem_varList hzs _) _ _)

/-- Reduction of `{⊥, f}`-term entailment to guarded covariant flat entailment over arbitrary
trees. -/
theorem existsEntailsTermTopFree_iff_core {xs : List X} (hxs : ∀ x, x ∈ xs) {zs : List Z}
    (hzs : ∀ z, z ∈ zs) (φ : BFTermSystem n X) (ψ : BFTermSystem n (X ⊕ Z)) :
    ExistsEntailsTermTopFree φ ψ ↔
      ExistsEntailsT (fun _ => false) (TopFree.gadgetAnte (varList xs _) (flatten _))
        (TopFree.gadgetCons (varList zs _)
          (flattenCons (Y := Name (φ.map (TermLit.map BFTerm.toTerm)))
            (ψ.map (TermLit.map BFTerm.toTerm)))) :=
  existsEntailsTermTopFreeIn_iff_core .arbitrary hxs hzs φ ψ

/-- Reduction of `{⊥, f}`-term entailment to guarded covariant flat entailment over regular
trees. -/
theorem existsEntailsTermTopFreeReg_iff_core {xs : List X} (hxs : ∀ x, x ∈ xs) {zs : List Z}
    (hzs : ∀ z, z ∈ zs) (φ : BFTermSystem n X) (ψ : BFTermSystem n (X ⊕ Z)) :
    ExistsEntailsTermTopFreeReg φ ψ ↔
      ExistsEntailsTReg (fun _ => false) (TopFree.gadgetAnte (varList xs _) (flatten _))
        (TopFree.gadgetCons (varList zs _)
          (flattenCons (Y := Name (φ.map (TermLit.map BFTerm.toTerm)))
            (ψ.map (TermLit.map BFTerm.toTerm)))) :=
  (existsEntailsTermTopFreeIn_iff_core .regular hxs hzs φ ψ).trans
    (TreeClass.regular.existsEntailsTIn_iff_presentation _ _ _)

/-- Reduction of `{⊥, f}`-term entailment to guarded covariant flat entailment over finite
trees. -/
theorem existsEntailsTermTopFreeFin_iff_core {xs : List X} (hxs : ∀ x, x ∈ xs) {zs : List Z}
    (hzs : ∀ z, z ∈ zs) (φ : BFTermSystem n X) (ψ : BFTermSystem n (X ⊕ Z)) :
    ExistsEntailsTermTopFreeFin φ ψ ↔
      ExistsEntailsTFin (fun _ => false) (TopFree.gadgetAnte (varList xs _) (flatten _))
        (TopFree.gadgetCons (varList zs _)
          (flattenCons (Y := Name (φ.map (TermLit.map BFTerm.toTerm)))
            (ψ.map (TermLit.map BFTerm.toTerm)))) :=
  (existsEntailsTermTopFreeIn_iff_core .finite hxs hzs φ ψ).trans
    (TreeClass.finite.existsEntailsTIn_iff_presentation _ _ _)

/-! ## Deciders -/

section Deciders

variable [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- Decide full-signature existential entailment between term systems in tree class `D` by
flattening both systems and invoking `Core.Main.decideExistsEntailsIn`. -/
@[instance_reducible] def decideExistsEntailsTermIn (D : TreeClass) (c : Fin n → Bool)
    (φ : TermSystem n X) (ψ : TermSystem n (X ⊕ Z)) :
    Decidable (ExistsEntailsTermIn D.Contains c φ ψ) :=
  @decidable_of_iff _ _ (existsEntailsTermIn_iff_flatten (D.termClosed.evalClosed _)
    (D.termClosed.evalClosed _)).symm (Core.Main.decideExistsEntailsIn D c _ _)

/-- Decide covariant existential entailment between `{⊥, f}`-term systems over top-free trees in
class `D` by flattening, adding top-freeness guards, and calling
`Core.Main.decideExistsEntailsIn`. -/
@[instance_reducible] def decideExistsEntailsTermTopFreeIn (D : TreeClass)
    (φ : BFTermSystem n X) (ψ : BFTermSystem n (X ⊕ Z)) :
    Decidable (ExistsEntailsTermIn D.ContainsTopFree (fun _ => false)
      (φ.map (TermLit.map BFTerm.toTerm)) (ψ.map (TermLit.map BFTerm.toTerm))) :=
  decidableOfCompleteList (α := X) fun _ hxs => decidableOfCompleteList (α := Z) fun _ hzs =>
    @decidable_of_iff _ _ (existsEntailsTermTopFreeIn_iff_core D hxs hzs φ ψ).symm
      (Core.Main.decideExistsEntailsIn D _ _ _)

/-- Decide full-signature existential entailment between term systems over arbitrary trees. -/
@[instance_reducible] def decideExistsEntailsTerm (c : Fin n → Bool) (φ : TermSystem n X)
    (ψ : TermSystem n (X ⊕ Z)) : Decidable (ExistsEntailsTerm c φ ψ) :=
  decideExistsEntailsTermIn .arbitrary c φ ψ

/-- `decideExistsEntailsTerm` returns `true` if and only if arbitrary-tree entailment holds. -/
theorem decideExistsEntailsTerm_correct (c : Fin n → Bool) (φ : TermSystem n X)
    (ψ : TermSystem n (X ⊕ Z)) :
    @decide _ (decideExistsEntailsTerm c φ ψ) = true ↔ ExistsEntailsTerm c φ ψ :=
  @decide_eq_true_iff _ (decideExistsEntailsTerm c φ ψ)

/-- Decide full-signature existential entailment between term systems over regular trees. -/
@[instance_reducible] def decideExistsEntailsTermReg (c : Fin n → Bool) (φ : TermSystem n X)
    (ψ : TermSystem n (X ⊕ Z)) : Decidable (ExistsEntailsTermReg c φ ψ) :=
  decideExistsEntailsTermIn .regular c φ ψ

/-- `decideExistsEntailsTermReg` returns `true` if and only if regular-tree entailment holds. -/
theorem decideExistsEntailsTermReg_correct (c : Fin n → Bool) (φ : TermSystem n X)
    (ψ : TermSystem n (X ⊕ Z)) :
    @decide _ (decideExistsEntailsTermReg c φ ψ) = true ↔ ExistsEntailsTermReg c φ ψ :=
  @decide_eq_true_iff _ (decideExistsEntailsTermReg c φ ψ)

/-- Decide full-signature existential entailment between term systems over finite trees. -/
@[instance_reducible] def decideExistsEntailsTermFin (c : Fin n → Bool) (φ : TermSystem n X)
    (ψ : TermSystem n (X ⊕ Z)) : Decidable (ExistsEntailsTermFin c φ ψ) :=
  decideExistsEntailsTermIn .finite c φ ψ

/-- `decideExistsEntailsTermFin` returns `true` if and only if finite-tree entailment holds. -/
theorem decideExistsEntailsTermFin_correct (c : Fin n → Bool) (φ : TermSystem n X)
    (ψ : TermSystem n (X ⊕ Z)) :
    @decide _ (decideExistsEntailsTermFin c φ ψ) = true ↔ ExistsEntailsTermFin c φ ψ :=
  @decide_eq_true_iff _ (decideExistsEntailsTermFin c φ ψ)

/-- Decide covariant existential entailment between `{⊥, f}`-term systems over arbitrary top-free
trees. -/
@[instance_reducible] def decideExistsEntailsTermTopFree (φ : BFTermSystem n X)
    (ψ : BFTermSystem n (X ⊕ Z)) : Decidable (ExistsEntailsTermTopFree φ ψ) :=
  decideExistsEntailsTermTopFreeIn .arbitrary φ ψ

/-- `decideExistsEntailsTermTopFree` returns `true` if and only if top-free entailment holds. -/
theorem decideExistsEntailsTermTopFree_correct (φ : BFTermSystem n X)
    (ψ : BFTermSystem n (X ⊕ Z)) :
    @decide _ (decideExistsEntailsTermTopFree φ ψ) = true ↔ ExistsEntailsTermTopFree φ ψ :=
  @decide_eq_true_iff _ (decideExistsEntailsTermTopFree φ ψ)

/-- Decide covariant existential entailment between `{⊥, f}`-term systems over regular top-free
trees. -/
@[instance_reducible] def decideExistsEntailsTermTopFreeReg (φ : BFTermSystem n X)
    (ψ : BFTermSystem n (X ⊕ Z)) : Decidable (ExistsEntailsTermTopFreeReg φ ψ) :=
  decideExistsEntailsTermTopFreeIn .regular φ ψ

/-- `decideExistsEntailsTermTopFreeReg` returns `true` if and only if top-free regular entailment
holds. -/
theorem decideExistsEntailsTermTopFreeReg_correct (φ : BFTermSystem n X)
    (ψ : BFTermSystem n (X ⊕ Z)) :
    @decide _ (decideExistsEntailsTermTopFreeReg φ ψ) = true ↔
      ExistsEntailsTermTopFreeReg φ ψ :=
  @decide_eq_true_iff _ (decideExistsEntailsTermTopFreeReg φ ψ)

/-- Decide covariant existential entailment between `{⊥, f}`-term systems over finite top-free
trees. -/
@[instance_reducible] def decideExistsEntailsTermTopFreeFin (φ : BFTermSystem n X)
    (ψ : BFTermSystem n (X ⊕ Z)) : Decidable (ExistsEntailsTermTopFreeFin φ ψ) :=
  decideExistsEntailsTermTopFreeIn .finite φ ψ

/-- `decideExistsEntailsTermTopFreeFin` returns `true` if and only if top-free finite entailment
holds. -/
theorem decideExistsEntailsTermTopFreeFin_correct (φ : BFTermSystem n X)
    (ψ : BFTermSystem n (X ⊕ Z)) :
    @decide _ (decideExistsEntailsTermTopFreeFin φ ψ) = true ↔
      ExistsEntailsTermTopFreeFin φ ψ :=
  @decide_eq_true_iff _ (decideExistsEntailsTermTopFreeFin φ ψ)

end Deciders

/-! ## Regular and arbitrary trees agree -/

/-- Over `{⊥, f, ⊤}`, regular and arbitrary existential entailment between term systems coincide. -/
theorem existsEntailsTermReg_iff [Fintype X] [Fintype Z] (c : Fin n → Bool)
    (φ : TermSystem n X) (ψ : TermSystem n (X ⊕ Z)) :
    ExistsEntailsTermReg c φ ψ ↔ ExistsEntailsTerm c φ ψ := by
  classical
  rw [existsEntailsTermReg_iff_flatten, existsEntailsTerm_iff_flatten]
  exact Core.Mixed.existsEntailsTReg_iff_existsEntailsT _ _ _

/-- Over `{⊥, f}`, regular and arbitrary top-free existential entailment between term systems
coincide. -/
theorem existsEntailsTermTopFreeReg_iff [Fintype X] [Fintype Z] (φ : BFTermSystem n X)
    (ψ : BFTermSystem n (X ⊕ Z)) :
    ExistsEntailsTermTopFreeReg φ ψ ↔ ExistsEntailsTermTopFree φ ψ := by
  classical
  have hxs : ∀ x : X, x ∈ (Finset.univ : Finset X).toList := by simp
  have hzs : ∀ z : Z, z ∈ (Finset.univ : Finset Z).toList := by simp
  rw [existsEntailsTermTopFreeReg_iff_core hxs hzs, existsEntailsTermTopFree_iff_core hxs hzs]
  exact Core.Mixed.existsEntailsTReg_iff_existsEntailsT _ _ _

end DeciENSSE
