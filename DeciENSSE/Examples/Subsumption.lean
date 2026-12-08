import Mathlib.Tactic.FinCases
import DeciENSSE.Subsumption

/-! # Examples of constrained type-scheme subsumption

Worked examples of subsumption for arrow types: arity `2` with `f(a₀, a₁) = a₀ → a₁` contravariant
in the domain and covariant in the codomain. Each example is stated uniformly for every tree class
(closed under the constants and constructor where a witness or countermodel lies in it), so every
result applies simultaneously to arbitrary, regular, and finite trees.

## Main declarations

- `arrow`, `arr`, `tarr`, `tarr_le_tarr`, `tarr_le_greatest`, `least_le_tarr`: arrow variance,
  arrow terms and trees, and the arrow subtyping rule.
- `IsParityAssignment`: parity assignments of flat systems.
- `Renaming`: necessity of separating bound variables from free variables in `subsumesIn_iff`.
- `Identity`: mutual subsumption of `∀α. α → α` and `∀βγ. (β ≤ γ) ⇒ β → γ`, non-existence of a
  parity assignment after flattening, and strictness of `∀α. α → α ≤ β → β`.
- `Pottier`: `a → ⊥ ≤ a ⊨ (⊥ → ⊤) → ⊥ ≤ a`, demonstrating failure of naive lower-bound tests and
  the necessity of sign coupling in the signed system.
- `SelfApp`: merging variables of `∀αβ. (α ≤ α → β) ⇒ α → β` into `∀γ. (γ ≤ γ → γ) ⇒ γ → γ`
  strictly loses generality.
-/

namespace DeciENSSE.Examples

open Core.Full Flattening Scheme

/-! ## Arrow types -/

/-- Arrow variance: contravariant in the domain (`0`) and covariant in the codomain (`1`). -/
def arrow : Fin 2 → Bool := ![true, false]

/-- Arrow type expression `a → b`. -/
def arr {V : Type*} (a b : Term 2 V) : Term 2 V := .node ![a, b]

/-- Arrow tree `a → b`. -/
def tarr (a b : Tree 2) : Tree 2 := Tree.node ![a, b]

/-- Evaluating an arrow expression constructs the corresponding arrow tree. -/
@[simp] theorem eval_arr {V : Type*} (ρ : V → Tree 2) (a b : Term 2 V) :
    (arr a b).eval ρ = tarr (a.eval ρ) (b.eval ρ) := by
  simp only [arr, tarr, Term.eval_node]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Variable renaming distributes over `arr`. -/
@[simp] theorem map_arr {V W : Type*} (f : V → W) (a b : Term 2 V) :
    (arr a b).map f = arr (a.map f) (b.map f) := by
  simp only [arr, Term.map]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Arrow subtyping rule: `a₀ → a₁ ≤ b₀ → b₁` if and only if `b₀ ≤ a₀` and `a₁ ≤ b₁`. -/
theorem tarr_le_tarr (a₀ a₁ b₀ b₁ : Tree 2) :
    Tree.Le arrow (tarr a₀ a₁) (tarr b₀ b₁) ↔ Tree.Le arrow b₀ a₀ ∧ Tree.Le arrow a₁ b₁ := by
  rw [tarr, tarr, node_treeLe_node_iff]
  constructor
  · intro h
    exact ⟨by simpa [arrow] using h 0, by simpa [arrow] using h 1⟩
  · rintro ⟨h₀, h₁⟩ i
    fin_cases i
    · simpa [arrow] using h₀
    · simpa [arrow] using h₁

/-- An arrow tree never equals `⊥`. -/
@[simp] theorem tarr_ne_bot (a b : Tree 2) : tarr a b ≠ Tree.bot := Tree.node_ne_bot _

/-- An arrow tree never equals `⊤`. -/
@[simp] theorem tarr_ne_top (a b : Tree 2) : tarr a b ≠ Tree.top := Tree.node_ne_top _

/-- `⊥ → ⊤` is the greatest arrow tree. -/
theorem tarr_le_greatest (a b : Tree 2) : Tree.Le arrow (tarr a b) (tarr Tree.bot Tree.top) :=
  (tarr_le_tarr ..).mpr ⟨bot_treeLe _ _, treeLe_top _ _⟩

/-- `⊤ → ⊥` is the least arrow tree. -/
theorem least_le_tarr (a b : Tree 2) : Tree.Le arrow (tarr Tree.top Tree.bot) (tarr a b) :=
  (tarr_le_tarr ..).mpr ⟨treeLe_top _ _, bot_treeLe _ _⟩

/-- Every `TermClosed` class is closed under `tarr`. -/
theorem tarr_mem {C : Tree 2 → Prop} (hC : TermClosed C) {a b : Tree 2} (ha : C a)
    (hb : C b) : C (tarr a b) :=
  hC.node _ fun i => by fin_cases i; exacts [ha, hb]

/-! ## Parity assignments -/

/-- A parity assignment of a flat system assigns equal parity across copy literals and flips parity
according to `c i` across constructor edges. -/
def IsParityAssignment {n : ℕ} {V : Type*} (c : Fin n → Bool) (χ : List (LitT n V))
    (π : V → Bool) : Prop :=
  (∀ u v, LitT.le u v ∈ χ → π u = π v) ∧
    (∀ a u, LitT.fLe a u ∈ χ → ∀ i, π (a i) = Bool.xor (π u) (c i)) ∧
    (∀ u a, LitT.leF u a ∈ χ → ∀ i, π (a i) = Bool.xor (π u) (c i))

/-- A literal `f(a, a) ≤ u` at arrow variance admits no parity assignment. -/
theorem not_isParityAssignment_of_fLe {V : Type*} {χ : List (LitT 2 V)} {a : Fin 2 → V}
    {u : V} (h : LitT.fLe a u ∈ χ) (ha : a 0 = a 1) (π : V → Bool) :
    ¬ IsParityAssignment arrow χ π := by
  rintro ⟨-, hf, -⟩
  have h₀ : π (a 0) = Bool.xor (π u) true := hf a u h 0
  have h₁ : π (a 1) = Bool.xor (π u) false := hf a u h 1
  rw [ha, h₁] at h₀
  cases hu : π u <;> simp [hu] at h₀

/-- Combined literals `u ≤ v` and `f(v, b) ≤ u` at arrow variance admit no parity assignment. -/
theorem not_isParityAssignment_of_le_fLe {V : Type*} {χ : List (LitT 2 V)} {u v : V}
    {a : Fin 2 → V} (h₁ : LitT.le u v ∈ χ) (h₂ : LitT.fLe a u ∈ χ) (ha : a 0 = v)
    (π : V → Bool) : ¬ IsParityAssignment arrow χ π := by
  rintro ⟨hl, hf, -⟩
  have e₂ : π (a 0) = Bool.xor (π u) true := hf a u h₂ 0
  rw [ha, hl u v h₁] at e₂
  cases hv : π v <;> simp [hv] at e₂

/-- Every binary constructor node is an arrow tree. -/
theorem node_eq_tarr (b : Fin 2 → Tree 2) : Tree.node b = tarr (b 0) (b 1) := by
  rw [tarr]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Normalizing an arrow tree negates the initial polarity on the domain. -/
theorem normalize_tarr (s : Bool) (a b : Tree 2) :
    Tree.normalize arrow s (tarr a b) =
      tarr (Tree.normalize arrow (!s) a) (Tree.normalize arrow s b) := by
  rw [tarr, normalize_node, tarr]
  congr 1
  funext i
  fin_cases i <;> cases s <;> rfl

/-! ## Necessity of separating bound and free variables -/

namespace Renaming

variable (P : Type*) [DecidableEq P] {n : ℕ}

/-- `S₁ = b`, with free variable `b`, no bound variables, and empty context. -/
def S₁ : Scheme P (Term n (Fin 1 ⊕ Empty)) := ⟨[], ∅, .var (.inl 0)⟩

/-- `S₂ = ∀b. b`, whose bound variable is disjoint from the free variable `b`. -/
def S₂ : Scheme P (Term n (Fin 1 ⊕ Fin 1)) := ⟨[], ∅, .var (.inr 0)⟩

/-- Without separating the bound variable of `S₂`, the formula would degenerate to `true ⊨ b ≤ b`.
-/
theorem unrenamed_valid (C : Tree n → Prop) (c : Fin n → Bool) :
    ExistsEntailsTermIn (Z := Empty) C c ([] : TermSystem n (Fin 1))
      [.le (.var (.inl 0)) (.var (.inl 0))] :=
  fun _ _ _ => ⟨Empty.elim, fun z => z.elim, by simp [TermLit.Holds, treeLe_refl]⟩

/-- With disjoint free and bound carriers, `S₁ ≤ S₂` translates to `true ⊨ b ≤ b'`. -/
theorem formula (C : Tree n → Prop) (c : Fin n → Bool) :
    SubsumesIn C c (S₁ P) (S₂ (n := n) P) ↔
      ExistsEntailsTermIn (Z := Empty) C c ([] : TermSystem n (Fin 1 ⊕ Fin 1))
        [.le (.var (.inl (.inl 0))) (.var (.inl (.inr 0)))] := by
  rw [subsumesIn_iff (by simp [S₁])]
  rfl

/-- At `b = ⊤`, the instance `⊥` of `S₂` lies above no instance of `S₁`, so `S₁ ≰ S₂`. -/
theorem not_subsumes {C : Tree n → Prop} (hC : TermClosed C) (c : Fin n → Bool) :
    ¬ SubsumesIn C c (S₁ P) (S₂ (n := n) P) := by
  intro H
  obtain ⟨_, ⟨_, -, -, rfl⟩, hle, -⟩ := H (fun _ => Tree.top) (fun _ => hC.top) _
    ⟨fun _ => Tree.bot, fun _ => hC.bot, by simp [S₂], rfl⟩
  simp [instantiate, S₁, S₂] at hle

end Renaming

/-! ## Equivalent identity schemes -/

namespace Identity

variable (P : Type*) [DecidableEq P]

/-- `S₁ = ∀α. α → α`. -/
def S₁ : Scheme P (Term 2 (Empty ⊕ Fin 1)) := ⟨[], ∅, arr (.var (.inr 0)) (.var (.inr 0))⟩

/-- `S₂ = ∀βγ. (β ≤ γ) ⇒ β → γ`. -/
def S₂ : Scheme P (Term 2 (Empty ⊕ Fin 2)) :=
  ⟨[.le (.var (.inr 0)) (.var (.inr 1))], ∅, arr (.var (.inr 0)) (.var (.inr 1))⟩

/-- Antecedent `β ≤ γ` of `S₁ ≤ S₂`. -/
def ante₁₂ : TermSystem 2 (Empty ⊕ Fin 2) := [.le (.var (.inr 0)) (.var (.inr 1))]

/-- Consequent `α → α ≤ β → γ` of `S₁ ≤ S₂` with `α` hidden. -/
def cons₁₂ : TermSystem 2 ((Empty ⊕ Fin 2) ⊕ Fin 1) :=
  [.le (arr (.var (.inr 0)) (.var (.inr 0))) (arr (.var (.inl (.inr 0))) (.var (.inl (.inr 1))))]

/-- Consequent `β ≤ γ ∧ β → γ ≤ α → α` of `S₂ ≤ S₁` with `β, γ` hidden. -/
def cons₂₁ : TermSystem 2 ((Empty ⊕ Fin 1) ⊕ Fin 2) :=
  [.le (.var (.inr 0)) (.var (.inr 1)),
    .le (arr (.var (.inr 0)) (.var (.inr 1))) (arr (.var (.inl (.inr 0))) (.var (.inl (.inr 0))))]

/-- `S₁ ≤ S₂` reduces to `β ≤ γ ⊨ ∃α. α → α ≤ β → γ`. -/
theorem formula₁₂ (C : Tree 2 → Prop) :
    SubsumesIn C arrow (S₁ P) (S₂ P) ↔ ExistsEntailsTermIn C arrow ante₁₂ cons₁₂ := by
  rw [subsumesIn_iff (by simp [S₁])]
  simp [subsumptionGoal, goal, S₁, S₂, ante₁₂, cons₁₂, Term.map, hideBound]

/-- `α = β` witnesses `β ≤ γ ⊨ ∃α. α → α ≤ β → γ`. -/
theorem entails₁₂ (C : Tree 2 → Prop) : ExistsEntailsTermIn C arrow ante₁₂ cons₁₂ := by
  intro ρ hρ hs
  refine ⟨fun _ => ρ (.inr 0), fun _ => hρ _, ?_⟩
  simp only [ante₁₂, cons₁₂, termSat_cons, termSat_nil, and_true, TermLit.Holds, Term.eval_var,
    eval_arr, Sum.elim_inl, Sum.elim_inr] at hs ⊢
  exact (tarr_le_tarr ..).mpr ⟨treeLe_refl _ _, hs⟩

/-- `S₂ ≤ S₁` reduces to `⊨ ∃βγ. β ≤ γ ∧ β → γ ≤ α → α`. -/
theorem formula₂₁ (C : Tree 2 → Prop) :
    SubsumesIn C arrow (S₂ P) (S₁ P) ↔ ExistsEntailsTermIn C arrow [] cons₂₁ := by
  rw [subsumesIn_iff (by simp [S₂])]
  simp [subsumptionGoal, goal, S₁, S₂, cons₂₁, Term.map, TermLit.map, hideBound]

/-- `β = γ = α` witnesses `⊨ ∃βγ. β ≤ γ ∧ β → γ ≤ α → α`. -/
theorem entails₂₁ (C : Tree 2 → Prop) : ExistsEntailsTermIn C arrow [] cons₂₁ := by
  intro ρ hρ _
  refine ⟨fun _ => ρ (.inr 0), fun _ => hρ _, ?_⟩
  simp only [cons₂₁, termSat_cons, termSat_nil, and_true, TermLit.Holds, Term.eval_var,
    eval_arr, Sum.elim_inl, Sum.elim_inr]
  exact ⟨treeLe_refl _ _, treeLe_refl _ _⟩

/-- **Mutual subsumption.** `S₁` and `S₂` are equivalent in every tree class. -/
theorem equivalent (C : Tree 2 → Prop) :
    SubsumesIn C arrow (S₁ P) (S₂ P) ∧ SubsumesIn C arrow (S₂ P) (S₁ P) :=
  ⟨(formula₁₂ P C).mpr (entails₁₂ C), (formula₂₁ P C).mpr (entails₂₁ C)⟩

/-- `S₁` and `S₂` are equivalent over arbitrary, regular, and finite trees. -/
theorem equivalent_classes :
    (Subsumes arrow (S₁ P) (S₂ P) ∧ Subsumes arrow (S₂ P) (S₁ P)) ∧
      (SubsumesReg arrow (S₁ P) (S₂ P) ∧ SubsumesReg arrow (S₂ P) (S₁ P)) ∧
      (SubsumesFin arrow (S₁ P) (S₂ P) ∧ SubsumesFin arrow (S₂ P) (S₁ P)) :=
  ⟨equivalent P _, equivalent P _, equivalent P _⟩

/-- After flattening, `cons₁₂` contains the defining literal `f(α, α) ≤ u` and therefore admits no
parity assignment. -/
theorem flattened_not_parity (π : _ → Bool) :
    ¬ IsParityAssignment arrow (flattenCons (Y := Name ante₁₂) cons₁₂) π :=
  not_isParityAssignment_of_fLe
    (List.mem_map_of_mem (f := LitT.map consMap) (fLe_mem_flatten (φ := cons₁₂)
      (a := ![.var (.inr 0), .var (.inr 0)]) (by decide))) rfl π

/-- `∀α. α → α` with unused free variable `β`. -/
def T₁ : Scheme P (Term 2 (Fin 1 ⊕ Fin 1)) := ⟨[], ∅, arr (.var (.inr 0)) (.var (.inr 0))⟩

/-- `β → β` with `β` free. -/
def T₂ : Scheme P (Term 2 (Fin 1 ⊕ Empty)) := ⟨[], ∅, arr (.var (.inl 0)) (.var (.inl 0))⟩

/-- `∀α. α → α ≤ β → β` via `α = β`. -/
theorem intro_subsumes (C : Tree 2 → Prop) : SubsumesIn C arrow (T₁ P) (T₂ P) := by
  rw [subsumesIn_iff_forall]
  intro μ hμ _
  refine ⟨fun _ => μ (.inl 0), fun _ => hμ _, by simp [T₁], ?_⟩
  simp [SchemeInstance.Le, instantiate, T₁, T₂, treeLe_refl]

/-- `β → β ≰ ∀α. α → α`: at `β = ⊥`, `⊤ → ⊤` lies above no instance `⊥ → ⊥`. -/
theorem intro_not_subsumes {C : Tree 2 → Prop} (hC : TermClosed C) :
    ¬ SubsumesIn C arrow (T₂ P) (T₁ P) := by
  intro H
  obtain ⟨_, ⟨_, -, -, rfl⟩, hle, -⟩ := H (fun _ => Tree.bot) (fun _ => hC.bot) _
    ⟨fun _ => Tree.top, fun _ => hC.top, by simp [T₁], rfl⟩
  simp [instantiate, T₁, T₂, tarr_le_tarr] at hle

end Identity

/-! ## A missed redundant constraint (Pottier) -/

namespace Pottier

variable {V : Type*}

/-- Greatest arrow expression `g = ⊥ → ⊤`. -/
def g : Term 2 V := arr .bot .top

/-- Type expression `k = g → ⊥`. -/
def k : Term 2 V := arr g .bot

/-- Antecedent `C(a) = (a → ⊥ ≤ a)`. -/
def C : TermSystem 2 (Fin 1) := [.le (arr (.var 0) .bot) (.var 0)]

/-- Tree value of `g`. -/
def gT : Tree 2 := tarr Tree.bot Tree.top

/-- Tree value of `k`. -/
def kT : Tree 2 := tarr gT Tree.bot

/-- `g` evaluates to `gT`. -/
@[simp] theorem eval_g (ρ : V → Tree 2) : (g : Term 2 V).eval ρ = gT := by simp [g, gT]

/-- `k` evaluates to `kT`. -/
@[simp] theorem eval_k (ρ : V → Tree 2) : (k : Term 2 V).eval ρ = kT := by simp [k, kT]

/-- `C` enforces `a → ⊥ ≤ a`. -/
theorem termSat_C (ρ : Fin 1 → Tree 2) :
    TermSat arrow ρ C ↔ Tree.Le arrow (tarr (ρ 0) Tree.bot) (ρ 0) := by
  simp [C, TermLit.Holds]

/-- Semantic proof: `a ≠ ⊥`; if `a = ⊤`, then `k ≤ a`; otherwise `a` is an arrow below `g`, so
`k = g → ⊥ ≤ a → ⊥ ≤ a` by contravariance. -/
theorem kT_le {t : Tree 2} (h : Tree.Le arrow (tarr t Tree.bot) t) : Tree.Le arrow kT t := by
  rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨b, rfl⟩
  · simp at h
  · exact treeLe_top _ _
  · rw [node_eq_tarr] at h ⊢
    exact treeLe_trans ((tarr_le_tarr ..).mpr ⟨tarr_le_greatest _ _, treeLe_refl _ _⟩) h

/-- **`C ⊨ k ≤ a`** holds in every tree class. -/
theorem entails (D : Tree 2 → Prop) :
    ExistsEntailsTermIn (Z := Empty) D arrow C [.le k (.var (.inl 0))] := by
  intro ρ _ hs
  refine ⟨Empty.elim, fun z => z.elim, ?_⟩
  simpa [TermLit.Holds] using kT_le ((termSat_C ρ).mp hs)

/-- Equivalently, `C ⊨ ∃z. k ≤ z ∧ z ≤ a` (via `z = k`) in every `TermClosed` tree class. -/
theorem entails_exists {D : Tree 2 → Prop} (hD : TermClosed D) :
    ExistsEntailsTermIn (Z := Fin 1) D arrow C
      [.le k (.var (.inr 0)), .le (.var (.inr 0)) (.var (.inl 0))] := by
  intro ρ _ hs
  refine ⟨fun _ => kT, fun _ => tarr_mem hD (tarr_mem hD hD.bot hD.top) hD.bot, ?_⟩
  simpa [TermLit.Holds, treeLe_refl] using kT_le ((termSat_C ρ).mp hs)

/-- Comparing `k` directly against the lower bound `a → ⊥` is equivalent to `a ≤ g`. -/
theorem le_lower_iff (t : Tree 2) : Tree.Le arrow kT (tarr t Tree.bot) ↔ Tree.Le arrow t gT := by
  rw [kT, tarr_le_tarr]
  simp [treeLe_refl]

/-- `a = ⊤` satisfies `C`. -/
theorem top_sat : TermSat arrow (fun _ => Tree.top) C := by
  simp [termSat_C]

/-- `C` does not entail `a ≤ g` (countermodel `a = ⊤`). -/
theorem not_entails_le_g {D : Tree 2 → Prop} (hD : D Tree.top) :
    ¬ ExistsEntailsTermIn (Z := Empty) D arrow C [.le (.var (.inl 0)) g] := by
  intro H
  obtain ⟨_, -, hs⟩ := H _ (fun _ => hD) top_sat
  simp [TermLit.Holds, gT] at hs

/-- `C` does not entail `k ≤ a → ⊥`, so testing `k ≤ a` purely through a lower bound of `a` misses
this valid entailment. -/
theorem not_entails_lower {D : Tree 2 → Prop} (hD : D Tree.top) :
    ¬ ExistsEntailsTermIn (Z := Empty) D arrow C [.le k (arr (.var (.inl 0)) .bot)] := by
  intro H
  obtain ⟨_, -, hs⟩ := H _ (fun _ => hD) top_sat
  have hle := (le_lower_iff Tree.top).mp (by simpa [TermLit.Holds] using hs)
  simp [gT] at hle

/-- After flattening, `C` contains `u ≤ a` and `f(a, v) ≤ u` and therefore admits no parity
assignment. -/
theorem flattened_not_parity (π : _ → Bool) : ¬ IsParityAssignment arrow (flatten C) π :=
  not_isParityAssignment_of_le_fLe (le_mem_flatten (φ := C) List.mem_cons_self)
    (fLe_mem_flatten (φ := C) (a := ![.var 0, .bot]) (by decide)) rfl π

/-! ### Necessity of coupling in the signed system -/

/-- Normalization `ν_s` at arrow variance (`a⁺ = ν false a`, `a⁻ = ν true a`). -/
abbrev ν (s : Bool) (t : Tree 2) : Tree 2 := Tree.normalize arrow s t

/-- Uncoupled signed literals `f(a⁻, ⊥) ≤ a⁺` and `a⁻ ≤ f(a⁺, ⊤)` of `a → ⊥ ≤ a`. -/
def SignedC (ap am : Tree 2) : Prop := tarr am Tree.bot ≤ ap ∧ am ≤ tarr ap Tree.top

/-- `C` holds at `t` if and only if `SignedC (ν false t) (ν true t)` holds. -/
theorem signed_iff (t : Tree 2) :
    Tree.Le arrow (tarr t Tree.bot) t ↔ SignedC (ν false t) (ν true t) := by
  have h₀ := (normalize_le_normalize_iff arrow false (tarr t Tree.bot) t).symm
  have h₁ := (normalize_le_normalize_iff arrow true t (tarr t Tree.bot)).symm
  simp only [Bool.false_eq_true, ite_false, ite_true] at h₀ h₁
  rw [normalize_tarr, normalize_bot] at h₀
  rw [normalize_tarr, normalize_bot] at h₁
  simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at h₀ h₁
  exact ⟨fun h => ⟨h₀.mp h, h₁.mp h⟩, fun h => h₀.mpr h.1⟩

/-- Tree `F = f(⊥, ⊥)`. -/
def F : Tree 2 := tarr Tree.bot Tree.bot

/-- The decoupled pair `(a⁺, a⁻) = (F, ⊥)` satisfies `SignedC`. -/
theorem decoupled_sat : SignedC F Tree.bot := ⟨le_rfl, Tree.bot_le _⟩

/-- No tree `t` satisfies both `ν false t = F` and `ν true t = ⊥` because coupling requires
`ν true t = Tree.dual (ν false t)`. -/
theorem decoupled_not_coupled (t : Tree 2) : ¬ (ν false t = F ∧ ν true t = Tree.bot) := by
  rintro ⟨h₀, h₁⟩
  have hd : ν true t = Tree.dual (ν false t) := normalize_true arrow t
  rw [hd, h₀] at h₁
  simp [F, tarr] at h₁

/-- Signed form of `k ≤ t`: `ν false kT ≤ ν false t`. -/
theorem le_iff_signed (t : Tree 2) : Tree.Le arrow kT t ↔ ν false kT ≤ ν false t :=
  treeLe_iff_normalize _ _ _

/-- `ν false kT = f(F, ⊥)`. -/
theorem normalize_kT : ν false kT = tarr F Tree.bot := by
  simp [kT, gT, F, normalize_tarr, -normalize_true]

/-- `ν false kT = f(F, ⊥) ≰ F`. -/
theorem decoupled_violates : ¬ ν false kT ≤ F := by
  rw [normalize_kT]
  intro h
  have hle := (treeLe_false_iff_le _ _).mpr h
  rw [tarr, F, tarr, node_treeLe_node_iff] at hle
  have h0 := hle 0
  simp at h0

/-- **Necessity of coupling.** Dropping the duality coupling `a⁻ = (a⁺)^∂` produces the spurious
countermodel `(F, ⊥)` for the valid entailment `C ⊨ k ≤ a`. -/
theorem uncoupled_countermodel :
    ExistsEntailsTerm (Z := Empty) arrow C [.le k (.var (.inl 0))] ∧ SignedC F Tree.bot ∧
      ¬ ν false kT ≤ F :=
  ⟨entails _, decoupled_sat, decoupled_violates⟩

/-- `C ⊨ k ≤ a` holds over arbitrary, regular, and finite trees. -/
theorem entails_classes :
    ExistsEntailsTerm (Z := Empty) arrow C [.le k (.var (.inl 0))] ∧
      ExistsEntailsTermReg (Z := Empty) arrow C [.le k (.var (.inl 0))] ∧
      ExistsEntailsTermFin (Z := Empty) arrow C [.le k (.var (.inl 0))] :=
  ⟨entails _, entails _, entails _⟩

end Pottier

/-! ## Merging the variables of self-application -/

namespace SelfApp

variable (P : Type*) [DecidableEq P]

/-- `S = ∀αβ. (α ≤ α → β) ⇒ α → β`, inferred for `λx. x x`. -/
def S : Scheme P (Term 2 (Empty ⊕ Fin 2)) :=
  ⟨[.le (.var (.inr 0)) (arr (.var (.inr 0)) (.var (.inr 1)))], ∅,
    arr (.var (.inr 0)) (.var (.inr 1))⟩

/-- `S' = ∀γ. (γ ≤ γ → γ) ⇒ γ → γ`, obtained by merging `β` into `α`. -/
def S' : Scheme P (Term 2 (Empty ⊕ Fin 1)) :=
  ⟨[.le (.var (.inr 0)) (arr (.var (.inr 0)) (.var (.inr 0)))], ∅,
    arr (.var (.inr 0)) (.var (.inr 0))⟩

/-- Antecedent `γ ≤ γ → γ` of `S ≤ S'`. -/
def ante : TermSystem 2 (Empty ⊕ Fin 1) :=
  [.le (.var (.inr 0)) (arr (.var (.inr 0)) (.var (.inr 0)))]

/-- Consequent `α ≤ α → β ∧ α → β ≤ γ → γ` of `S ≤ S'` with `α, β` hidden. -/
def cons : TermSystem 2 ((Empty ⊕ Fin 1) ⊕ Fin 2) :=
  [.le (.var (.inr 0)) (arr (.var (.inr 0)) (.var (.inr 1))),
    .le (arr (.var (.inr 0)) (.var (.inr 1))) (arr (.var (.inl (.inr 0))) (.var (.inl (.inr 0))))]

/-- Antecedent `α ≤ α → β` of `S' ≤ S`. -/
def ante' : TermSystem 2 (Empty ⊕ Fin 2) :=
  [.le (.var (.inr 0)) (arr (.var (.inr 0)) (.var (.inr 1)))]

/-- Consequent `γ ≤ γ → γ ∧ γ → γ ≤ α → β` of `S' ≤ S` with `γ` hidden. -/
def cons' : TermSystem 2 ((Empty ⊕ Fin 2) ⊕ Fin 1) :=
  [.le (.var (.inr 0)) (arr (.var (.inr 0)) (.var (.inr 0))),
    .le (arr (.var (.inr 0)) (.var (.inr 0))) (arr (.var (.inl (.inr 0))) (.var (.inl (.inr 1))))]

/-- `S ≤ S'` reduces to `γ ≤ γ → γ ⊨ ∃αβ. α ≤ α → β ∧ α → β ≤ γ → γ`. -/
theorem formula (C : Tree 2 → Prop) :
    SubsumesIn C arrow (S P) (S' P) ↔ ExistsEntailsTermIn C arrow ante cons := by
  rw [subsumesIn_iff (by simp [S])]
  simp [subsumptionGoal, goal, S, S', ante, cons, Term.map, TermLit.map, hideBound]

/-- `α = β = γ` witnesses `ante ⊨ ∃αβ. cons`. -/
theorem entails (C : Tree 2 → Prop) : ExistsEntailsTermIn C arrow ante cons := by
  intro ρ hρ hs
  refine ⟨fun _ => ρ (.inr 0), fun _ => hρ _, ?_⟩
  simp only [ante, cons, termSat_cons, termSat_nil, and_true, TermLit.Holds, Term.eval_var,
    eval_arr, Sum.elim_inl, Sum.elim_inr] at hs ⊢
  exact ⟨hs, treeLe_refl _ _⟩

/-- **`S ≤ S'`** holds in every tree class. -/
theorem subsumes (C : Tree 2 → Prop) : SubsumesIn C arrow (S P) (S' P) :=
  (formula P C).mpr (entails C)

/-- `S' ≤ S` reduces to `α ≤ α → β ⊨ ∃γ. γ ≤ γ → γ ∧ γ → γ ≤ α → β`. -/
theorem formula' (C : Tree 2 → Prop) :
    SubsumesIn C arrow (S' P) (S P) ↔ ExistsEntailsTermIn C arrow ante' cons' := by
  rw [subsumesIn_iff (by simp [S'])]
  simp [subsumptionGoal, goal, S, S', ante', cons', Term.map, TermLit.map, hideBound]

/-- `γ → γ ≤ a → b` enforces `a ≤ γ ≤ b`. -/
theorem between_iff (a b γ : Tree 2) :
    Tree.Le arrow (tarr γ γ) (tarr a b) ↔ Tree.Le arrow a γ ∧ Tree.Le arrow γ b :=
  tarr_le_tarr ..

/-- `α = ⊤ → ⊥` and `β = ⊥` satisfy `α ≤ α → β`. -/
theorem countermodel_sat :
    Tree.Le arrow (tarr Tree.top Tree.bot) (tarr (tarr Tree.top Tree.bot) Tree.bot) :=
  (tarr_le_tarr ..).mpr ⟨treeLe_top _ _, treeLe_refl _ _⟩

/-- No tree `γ` lies between `⊤ → ⊥` and `⊥`. -/
theorem no_between (γ : Tree 2) :
    ¬ (Tree.Le arrow (tarr Tree.top Tree.bot) γ ∧ Tree.Le arrow γ Tree.bot) := by
  rintro ⟨h₁, h₂⟩
  rw [treeLe_bot_iff] at h₂
  subst h₂
  simp at h₁

/-- Countermodel assignment `α = ⊤ → ⊥`, `β = ⊥`. -/
def countermodel : Empty ⊕ Fin 2 → Tree 2 := Sum.elim Empty.elim ![tarr Tree.top Tree.bot, Tree.bot]

/-- `countermodel` lies in every `TermClosed` tree class. -/
theorem countermodel_mem {C : Tree 2 → Prop} (hC : TermClosed C) (v : Empty ⊕ Fin 2) :
    C (countermodel v) := by
  rcases v with e | i
  · exact e.elim
  · fin_cases i
    exacts [tarr_mem hC hC.top hC.bot, hC.bot]

/-- `ante' ⊨ ∃γ. cons'` fails at `countermodel` in every `TermClosed` tree class. -/
theorem not_entails {C : Tree 2 → Prop} (hC : TermClosed C) :
    ¬ ExistsEntailsTermIn C arrow ante' cons' := by
  intro H
  obtain ⟨σ, -, hs⟩ := H countermodel (countermodel_mem hC)
    (by simpa [ante', countermodel, TermLit.Holds] using countermodel_sat)
  simp only [cons', termSat_cons, termSat_nil, and_true, TermLit.Holds, Term.eval_var,
    eval_arr, Sum.elim_inl, Sum.elim_inr] at hs
  exact no_between (σ 0) ((between_iff ..).mp (by simpa [countermodel] using hs.2))

/-- **`S' ≰ S`** in every `TermClosed` tree class: merging variables loses generality. -/
theorem not_subsumes {C : Tree 2 → Prop} (hC : TermClosed C) : ¬ SubsumesIn C arrow (S' P) (S P) :=
  fun h => not_entails hC ((formula' P C).mp h)

/-- `S ≤ S'` and `S' ≰ S` hold simultaneously over arbitrary, regular, and finite trees. -/
theorem merge_loses_generality :
    (Subsumes arrow (S P) (S' P) ∧ ¬ Subsumes arrow (S' P) (S P)) ∧
      (SubsumesReg arrow (S P) (S' P) ∧ ¬ SubsumesReg arrow (S' P) (S P)) ∧
      (SubsumesFin arrow (S P) (S' P) ∧ ¬ SubsumesFin arrow (S' P) (S P)) :=
  ⟨⟨subsumes P _, not_subsumes P termClosed_all⟩, ⟨subsumes P _, not_subsumes P termClosed_reg⟩,
    ⟨subsumes P _, not_subsumes P termClosed_fin⟩⟩

/-- The instance `(⊤ → ⊥) → ⊥` of `S` lies above no instance of `S'`. -/
theorem instance_above_none {C : Tree 2 → Prop} (hC : TermClosed C) (η : Empty → Tree 2) :
    (S P).IsInstance C arrow η ((S P).instantiate countermodel) ∧
      ((S P).instantiate countermodel).type = tarr (tarr Tree.top Tree.bot) Tree.bot ∧
      ∀ I, (S' P).IsInstance C arrow η I → ¬ I.Le arrow ((S P).instantiate countermodel) := by
  have hη : Sum.elim η ![tarr Tree.top Tree.bot, Tree.bot] = countermodel := by
    funext v; rcases v with e | i
    · exact e.elim
    · rfl
  refine ⟨⟨![tarr Tree.top Tree.bot, Tree.bot], fun i => countermodel_mem hC (.inr i), ?_, by
    rw [hη]⟩, by simp [instantiate, S, countermodel], ?_⟩
  · rw [hη]; simpa [S, countermodel, TermLit.Holds] using countermodel_sat
  · rintro _ ⟨ρ, -, -, rfl⟩ ⟨hle, -⟩
    simp only [instantiate, S, S', eval_arr, Term.eval_var, Sum.elim_inr] at hle
    exact no_between (ρ 0) ((between_iff ..).mp (by simpa [countermodel] using hle))

end SelfApp

end DeciENSSE.Examples
