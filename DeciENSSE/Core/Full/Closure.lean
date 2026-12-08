import Mathlib.Tactic.IntervalCases
import DeciENSSE.Core.Automata.Saturation
import DeciENSSE.Core.Full.Basic
import DeciENSSE.Trees.Order

/-! # Deductive closure of flat constraints and path judgments

Covariant satisfaction (`Covariant.Sat`) is satisfaction under the all-covariant variance. The
covariant Horn closure (`Derives`) derives variable inequalities by reflexivity, explicit
inequalities, transitivity, and decomposition: from `f(a) ≤ u`, a derived `u ≤ v`, and
`v ≤ f(b)`, it infers `a i ≤ b i`. This coincides with `Automata.D` applied to the move rules of
the system (`derives_iff_deriv`), yielding the executable saturation `derivedPairs` and root
label-clash test (`LabelClash`, `labelClashB`).

Path judgments lift inequalities along paths. `LowerAt Γ π x y` asserts that in every covariant
solution, `x` embedded at `π` with `⊥` off the spine lies below `y` (`LowerAt.embed_le`);
`UpperAt Γ π x y` asserts that `x` lies below `y` embedded at `π` with `⊤` off the spine
(`UpperAt.le_embed`). Note the directional argument order: in `LowerAt Γ π x y`, `x` is the
deep child variable and `y` is the root; in `UpperAt Γ π x y`, `x` is the root and `y` is the
deep child variable.

## Main declarations

- `Covariant.Holds`, `Covariant.Sat`, `satT_covariant`: covariant satisfaction.
- `Derives`, `derives_iff_deriv`, `derivedPairs`, `mem_derivedPairs`: deductive closure and its
  finite saturation.
- `LowerF`, `LowerTop`, `UpperF`, `UpperBot`, `LabelClash`, `labelClashB`: forced root labels
  and the executable clash test.
- `PathBounds.embed`, `PathBounds.repeat_isSome`: path embeddings and their iteration.
- `LowerAt`, `UpperAt`: path judgments and their soundness for `PathBounds.embed`.
- `PathChain`, `LowerAt.chain`, `UpperAt.chain`: prefix chains along nonempty paths.
-/

namespace DeciENSSE.Core.Full

variable {n : ℕ} {V : Type*}

/-! ## Covariant satisfaction -/

/-- Satisfaction of a full-signature literal in the covariant order. -/
def Covariant.Holds (ρ : V → Tree n) : LitT n V → Prop
  | .le u v => ρ u ≤ ρ v
  | .fLe a u => Tree.node (ρ ∘ a) ≤ ρ u
  | .leF u a => ρ u ≤ Tree.node (ρ ∘ a)
  | .eqBot u => ρ u = Tree.bot
  | .eqTop u => ρ u = Tree.top

/-- Covariant satisfaction of a finite conjunction of literals. -/
def Covariant.Sat (ρ : V → Tree n) (Γ : List (LitT n V)) : Prop :=
  ∀ l ∈ Γ, Covariant.Holds ρ l

/-- Full-signature literal satisfaction at the all-covariant variance agrees with
`Covariant.Holds`. -/
@[simp] theorem holdsT_covariant (ρ : V → Tree n) (l : LitT n V) :
    HoldsT (fun _ => false) ρ l ↔ Covariant.Holds ρ l := by
  cases l <;> simp [HoldsT, Covariant.Holds]

/-- Full-signature satisfaction at the all-covariant variance agrees with `Covariant.Sat`. -/
@[simp] theorem satT_covariant (ρ : V → Tree n) (Γ : List (LitT n V)) :
    SatT (fun _ => false) ρ Γ ↔ Covariant.Sat ρ Γ := by
  simp [SatT, Covariant.Sat]

/-- Renaming a literal precomposes its covariant assignment. -/
@[simp] theorem covariant_holds_map {W : Type*} (r : V → W) (ρ : W → Tree n) (l : LitT n V) :
    Covariant.Holds ρ (l.map r) ↔ Covariant.Holds (ρ ∘ r) l := by
  cases l <;> rfl

/-- Renaming a conjunction precomposes its covariant assignment. -/
@[simp] theorem sat_rename {W : Type*} (r : V → W) (ρ : W → Tree n) (Γ : List (LitT n V)) :
    Covariant.Sat ρ (Γ.map (LitT.map r)) ↔ Covariant.Sat (ρ ∘ r) Γ := by
  simp [Covariant.Sat]

/-- Covariant satisfaction of an appended conjunction splits into its two conjuncts. -/
@[simp] theorem sat_append (ρ : V → Tree n) (Γ ψ : List (LitT n V)) :
    Covariant.Sat ρ (Γ ++ ψ) ↔ Covariant.Sat ρ Γ ∧ Covariant.Sat ρ ψ := by
  simp only [Covariant.Sat, List.mem_append, or_imp, forall_and]

/-- Covariant satisfaction of a `cons` splits into head and tail. -/
@[simp] theorem sat_cons (ρ : V → Tree n) (l : LitT n V) (Γ : List (LitT n V)) :
    Covariant.Sat ρ (l :: Γ) ↔ Covariant.Holds ρ l ∧ Covariant.Sat ρ Γ := by
  simp [Covariant.Sat]

/-! ## Closure rules and forced root labels -/

/-- Derived variable inequalities: the least reflexive, transitive relation containing the
variable inequalities of `Γ` and closed under decomposition (`f(a) ≤ u`, `u ≤ v`, and
`v ≤ f(b)` imply `a i ≤ b i`). -/
inductive Derives (Γ : List (LitT n V)) : V → V → Prop where
  /-- Reflexivity: `x ≤ x`. -/
  | refl (x : V) : Derives Γ x x
  /-- Explicit variable inequality `x ≤ y` in `Γ`. -/
  | lit {x y : V} : LitT.le x y ∈ Γ → Derives Γ x y
  /-- Transitivity. -/
  | trans {x y z : V} : Derives Γ x y → Derives Γ y z → Derives Γ x z
  /-- Decomposition of matching constructor bounds. -/
  | decomp {a b : Fin n → V} {u v : V} (i : Fin n) :
      LitT.fLe a u ∈ Γ → Derives Γ u v → LitT.leF v b ∈ Γ →
      Derives Γ (a i) (b i)

/-- Every derived inequality holds in every covariant solution. -/
theorem Derives.sound {Γ : List (LitT n V)} {x y : V} (h : Derives Γ x y) :
    ∀ ρ, Covariant.Sat ρ Γ → ρ x ≤ ρ y := by
  induction h with
  | refl _ => exact fun _ _ => le_rfl
  | lit hl => exact fun _ hρ => hρ _ hl
  | trans _ _ ih₁ ih₂ => exact fun ρ hρ => le_trans (ih₁ ρ hρ) (ih₂ ρ hρ)
  | decomp i hl _ hu ih =>
    intro ρ hρ
    exact (Tree.node_le_node_iff ..).mp
      (le_trans (le_trans (hρ _ hl) (ih ρ hρ)) (hρ _ hu)) i

/-- A lower constructor bound `f(a) ≤ u` with `u ≤ x` derivable excludes a `⊥` root at `x`. -/
def LowerF (Γ : List (LitT n V)) (x : V) : Prop :=
  ∃ a u, LitT.fLe a u ∈ Γ ∧ Derives Γ u x

/-- A literal `u = ⊤` with `u ≤ x` derivable forces `x = ⊤`. -/
def LowerTop (Γ : List (LitT n V)) (x : V) : Prop :=
  ∃ u, LitT.eqTop u ∈ Γ ∧ Derives Γ u x

/-- An upper constructor bound `v ≤ f(b)` with `x ≤ v` derivable excludes a `⊤` root at `x`. -/
def UpperF (Γ : List (LitT n V)) (x : V) : Prop :=
  ∃ v b, LitT.leF v b ∈ Γ ∧ Derives Γ x v

/-- A literal `v = ⊥` with `x ≤ v` derivable forces `x = ⊥`. -/
def UpperBot (Γ : List (LitT n V)) (x : V) : Prop :=
  ∃ v, LitT.eqBot v ∈ Γ ∧ Derives Γ x v

/-- A lower constructor bound excludes a `⊥` root. -/
theorem LowerF.sound {Γ : List (LitT n V)} {x : V} {ρ : V → Tree n}
    (h : LowerF Γ x) (hρ : Covariant.Sat ρ Γ) : (ρ x).fn [] ≠ some Sym.bot := by
  obtain ⟨a, u, hl, hd⟩ := h
  intro hx
  have hle : Tree.node (ρ ∘ a) ≤ ρ x := le_trans (hρ _ hl) (hd.sound ρ hρ)
  rw [(Tree.root_eq_bot_iff _).mp hx] at hle
  exact Tree.node_ne_bot _ ((Tree.le_bot_iff _).mp hle)

/-- A lower top bound forces `ρ x = ⊤`. -/
theorem LowerTop.sound {Γ : List (LitT n V)} {x : V} {ρ : V → Tree n}
    (h : LowerTop Γ x) (hρ : Covariant.Sat ρ Γ) : ρ x = Tree.top := by
  obtain ⟨u, hl, hd⟩ := h
  exact (Tree.top_le_iff _).mp ((hρ _ hl : ρ u = Tree.top) ▸ hd.sound ρ hρ)

/-- An upper constructor bound excludes a `⊤` root. -/
theorem UpperF.sound {Γ : List (LitT n V)} {x : V} {ρ : V → Tree n}
    (h : UpperF Γ x) (hρ : Covariant.Sat ρ Γ) : (ρ x).fn [] ≠ some Sym.top := by
  obtain ⟨v, b, hu, hd⟩ := h
  intro hx
  have hle : ρ x ≤ Tree.node (ρ ∘ b) := le_trans (hd.sound ρ hρ) (hρ _ hu)
  rw [(Tree.root_eq_top_iff _).mp hx] at hle
  exact Tree.node_ne_top _ ((Tree.top_le_iff _).mp hle)

/-- An upper bottom bound forces `ρ x = ⊥`. -/
theorem UpperBot.sound {Γ : List (LitT n V)} {x : V} {ρ : V → Tree n}
    (h : UpperBot Γ x) (hρ : Covariant.Sat ρ Γ) : ρ x = Tree.bot := by
  obtain ⟨v, hl, hd⟩ := h
  exact (Tree.le_bot_iff _).mp ((hρ _ hl : ρ v = Tree.bot) ▸ hd.sound ρ hρ)

/-- A root label clash: some variable has conflicting forced bounds (`⊤` and `⊥`, `⊤` and
`≤ f(...)`, or `f(...) ≤` and `⊥`). -/
def LabelClash (Γ : List (LitT n V)) : Prop :=
  ∃ x, (LowerTop Γ x ∧ UpperBot Γ x) ∨
    (LowerTop Γ x ∧ UpperF Γ x) ∨ (LowerF Γ x ∧ UpperBot Γ x)

/-- A system with a label clash has no covariant solution. -/
theorem LabelClash.unsatisfiable {Γ : List (LitT n V)} (h : LabelClash Γ) :
    ¬ ∃ ρ, Covariant.Sat ρ Γ := by
  rintro ⟨ρ, hρ⟩
  obtain ⟨x, ⟨hl, hu⟩ | ⟨hl, hu⟩ | ⟨hl, hu⟩⟩ := h
  · exact Tree.top_ne_bot ((hl.sound hρ).symm.trans (hu.sound hρ))
  · exact hu.sound hρ (by rw [hl.sound hρ]; rfl)
  · exact hl.sound hρ (by rw [hu.sound hρ]; rfl)

/-- Derivations are preserved by any renaming mapping the literals of `Γ` into `ψ`. -/
theorem Derives.map {W : Type*} {Γ : List (LitT n V)} {ψ : List (LitT n W)} (r : V → W)
    (hr : ∀ l ∈ Γ, l.map r ∈ ψ) {a b : V} (h : Derives Γ a b) :
    Derives ψ (r a) (r b) := by
  induction h with
  | refl _ => exact .refl _
  | lit hl => exact .lit (hr _ hl)
  | trans _ _ ih ih' => exact .trans ih ih'
  | @decomp a b u v i hl _ hu ih =>
    exact Derives.decomp (a := r ∘ a) (b := r ∘ b) i (hr _ hl) ih (hr _ hu)

/-! ## Literal projections for executable clash tests -/

/-- Constructor lower bounds `f(a) ≤ u` extracted as pairs `(a, u)`. -/
def lowerLits (Γ : List (LitT n V)) : List ((Fin n → V) × V) :=
  Γ.filterMap fun
    | .fLe a u => some (a, u)
    | _ => none

/-- Constructor upper bounds `v ≤ f(b)` extracted as pairs `(v, b)`. -/
def upperLits (Γ : List (LitT n V)) : List (V × (Fin n → V)) :=
  Γ.filterMap fun
    | .leF v b => some (v, b)
    | _ => none

/-- Variables constrained by `u = ⊤`. -/
def topVars (Γ : List (LitT n V)) : List V :=
  Γ.filterMap fun
    | .eqTop u => some u
    | _ => none

/-- Variables constrained by `v = ⊥`. -/
def botVars (Γ : List (LitT n V)) : List V :=
  Γ.filterMap fun
    | .eqBot v => some v
    | _ => none

/-- `lowerLits Γ` contains precisely the constructor lower bounds of `Γ`. -/
@[simp] theorem mem_lowerLits (Γ : List (LitT n V)) (a : Fin n → V) (u : V) :
    (a, u) ∈ lowerLits Γ ↔ LitT.fLe a u ∈ Γ := by
  simp only [lowerLits, List.mem_filterMap]
  exact ⟨fun ⟨l, hl, he⟩ => by cases l <;> simp_all, fun h => ⟨_, h, rfl⟩⟩

/-- `upperLits Γ` contains precisely the constructor upper bounds of `Γ`. -/
@[simp] theorem mem_upperLits (Γ : List (LitT n V)) (v : V) (b : Fin n → V) :
    (v, b) ∈ upperLits Γ ↔ LitT.leF v b ∈ Γ := by
  simp only [upperLits, List.mem_filterMap]
  exact ⟨fun ⟨l, hl, he⟩ => by cases l <;> simp_all, fun h => ⟨_, h, rfl⟩⟩

/-- `topVars Γ` contains precisely the variables equated to `⊤` in `Γ`. -/
@[simp] theorem mem_topVars (Γ : List (LitT n V)) (u : V) :
    u ∈ topVars Γ ↔ LitT.eqTop u ∈ Γ := by
  simp only [topVars, List.mem_filterMap]
  exact ⟨fun ⟨l, hl, he⟩ => by cases l <;> simp_all, fun h => ⟨_, h, rfl⟩⟩

/-- `botVars Γ` contains precisely the variables equated to `⊥` in `Γ`. -/
@[simp] theorem mem_botVars (Γ : List (LitT n V)) (v : V) :
    v ∈ botVars Γ ↔ LitT.eqBot v ∈ Γ := by
  simp only [botVars, List.mem_filterMap]
  exact ⟨fun ⟨l, hl, he⟩ => by cases l <;> simp_all, fun h => ⟨_, h, rfl⟩⟩

/-! ## Finite saturation -/

/-- `Derives Γ` coincides with `Automata.Deriv` on the move rules of `Γ`. -/
theorem derives_iff_deriv {Γ : List (LitT n V)} {x y : V} :
    Derives Γ x y ↔ Automata.Deriv (Γ.filterMap moveLit) x y := by
  constructor
  · intro h
    induction h with
    | refl x => exact .refl x
    | lit h => exact .copy (le_mem_filterMap_moveLit.mpr h)
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | decomp i hl _ hu ih =>
      exact .decomp i (fLe_mem_filterMap_moveLit.mpr hl) ih (leF_mem_filterMap_moveLit.mpr hu)
  · intro h
    induction h with
    | refl x => exact .refl x
    | copy h => exact .lit (le_mem_filterMap_moveLit.mp h)
    | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
    | decomp i hl _ hu ih =>
      exact .decomp i (fLe_mem_filterMap_moveLit.mp hl) ih (leF_mem_filterMap_moveLit.mp hu)

section Computation

variable [Fintype V] [DecidableEq V]

/-- All variable inequalities derivable from `Γ`, computed via `Automata.D`. -/
def derivedPairs (Γ : List (LitT n V)) : Finset (V × V) :=
  Automata.D (Γ.filterMap moveLit)

/-- `derivedPairs Γ` computes `Derives Γ`. -/
theorem mem_derivedPairs (Γ : List (LitT n V)) (x y : V) :
    (x, y) ∈ derivedPairs Γ ↔ Derives Γ x y :=
  Automata.mem_D_iff.trans derives_iff_deriv.symm

/-- Executable Boolean test for `LabelClash`, computing `derivedPairs Γ` once. -/
def labelClashB (Γ : List (LitT n V)) : Bool :=
  let s := derivedPairs Γ
  let lowerF := fun x => ∃ l ∈ lowerLits Γ, (l.2, x) ∈ s
  let lowerTop := fun x => ∃ u ∈ topVars Γ, (u, x) ∈ s
  let upperF := fun x => ∃ m ∈ upperLits Γ, (x, m.1) ∈ s
  let upperBot := fun x => ∃ v ∈ botVars Γ, (x, v) ∈ s
  decide (∃ x, (lowerTop x ∧ upperBot x) ∨
    (lowerTop x ∧ upperF x) ∨ (lowerF x ∧ upperBot x))

/-- `labelClashB Γ` decides `LabelClash Γ`. -/
theorem labelClashB_iff (Γ : List (LitT n V)) : labelClashB Γ = true ↔ LabelClash Γ := by
  simp only [labelClashB, decide_eq_true_eq, mem_derivedPairs, LabelClash, LowerF, LowerTop,
    UpperF, UpperBot, Prod.exists, mem_lowerLits, mem_upperLits, mem_topVars, mem_botVars]

end Computation

/-! ## Path judgments and decomposition -/

section PathJudgments

variable {Γ : List (LitT n V)}

/-- Lower path judgment: in every covariant solution, `x` embedded at path `π` with `⊥` off the
spine lies below `y` (`LowerAt.embed_le`). -/
inductive LowerAt (Γ : List (LitT n V)) : List (Fin n) → V → V → Prop where
  /-- Empty path: derived inequality `x ≤ y`. -/
  | nil {x y : V} : Derives Γ x y → LowerAt Γ [] x y
  /-- Nonempty path: `f(a) ≤ z ≤ y` with `x` bounded below `a i` along `π`. -/
  | cons {a : Fin n → V} {z y x : V} {π : List (Fin n)} {i : Fin n} :
      LitT.fLe a z ∈ Γ → Derives Γ z y → LowerAt Γ π x (a i) →
      LowerAt Γ (i :: π) x y

/-- Upper path judgment: in every covariant solution, `x` lies below `y` embedded at path `π`
with `⊤` off the spine (`UpperAt.le_embed`). -/
inductive UpperAt (Γ : List (LitT n V)) : List (Fin n) → V → V → Prop where
  /-- Empty path: derived inequality `x ≤ y`. -/
  | nil {x y : V} : Derives Γ x y → UpperAt Γ [] x y
  /-- Nonempty path: `x ≤ z ≤ f(b)` with `b i` bounded above by `y` along `π`. -/
  | cons {x z : V} {b : Fin n → V} {y : V} {π : List (Fin n)} {i : Fin n} :
      Derives Γ x z → LitT.leF z b ∈ Γ → UpperAt Γ π (b i) y →
      UpperAt Γ (i :: π) x y

/-- A lower judgment along the empty path is a derivation. -/
@[simp] theorem lowerAt_nil_iff {x y : V} : LowerAt Γ [] x y ↔ Derives Γ x y :=
  ⟨fun | .nil h => h, LowerAt.nil⟩

/-- An upper judgment along the empty path is a derivation. -/
@[simp] theorem upperAt_nil_iff {x y : V} : UpperAt Γ [] x y ↔ Derives Γ x y :=
  ⟨fun | .nil h => h, UpperAt.nil⟩

/-- A lower judgment extends on the right by a derived inequality. -/
theorem LowerAt.trans_right {π : List (Fin n)} {x y z : V}
    (h : LowerAt Γ π x y) (hyz : Derives Γ y z) : LowerAt Γ π x z := by
  cases h with
  | nil h => exact .nil (.trans h hyz)
  | cons hl hd hp => exact .cons hl (.trans hd hyz) hp

/-- An upper judgment extends on the left by a derived inequality. -/
theorem UpperAt.trans_left {π : List (Fin n)} {x y z : V}
    (hxy : Derives Γ x y) (h : UpperAt Γ π y z) : UpperAt Γ π x z := by
  cases h with
  | nil h => exact .nil (.trans hxy h)
  | cons hd hl hp => exact .cons (.trans hxy hd) hl hp

/-- Cancel a matching lower path prefix from an upper path judgment. -/
theorem LowerAt.decompose_upper {π π' : List (Fin n)} {w u v : V}
    (hl : LowerAt Γ π w u) (hu : UpperAt Γ (π ++ π') u v) :
    UpperAt Γ π' w v := by
  induction π generalizing w u with
  | nil => exact UpperAt.trans_left (lowerAt_nil_iff.mp hl) hu
  | cons i π ih =>
    cases hl with
    | cons hfl hd₁ hl =>
      cases hu with
      | cons hd₂ hfu hu =>
        exact ih (hl.trans_right (Derives.decomp i hfl (.trans hd₁ hd₂) hfu)) hu

/-- Cancel a matching upper path prefix from a lower path judgment. -/
theorem LowerAt.decompose_lower {π π' : List (Fin n)} {v u w : V}
    (hl : LowerAt Γ (π ++ π') v u) (hu : UpperAt Γ π u w) :
    LowerAt Γ π' v w := by
  induction π generalizing u with
  | nil => exact hl.trans_right (upperAt_nil_iff.mp hu)
  | cons i π ih =>
    cases hl with
    | cons hfl hd₁ hl =>
      cases hu with
      | cons hd₂ hfu hu =>
        exact ih (hl.trans_right (Derives.decomp i hfl (.trans hd₁ hd₂) hfu)) hu

/-- Lower judgments compose along concatenated paths. -/
theorem LowerAt.comp {π π' : List (Fin n)} {x w z : V}
    (h' : LowerAt Γ π' x w) (h : LowerAt Γ π w z) :
    LowerAt Γ (π ++ π') x z := by
  induction h with
  | nil hd => exact h'.trans_right hd
  | cons hl hd _ ih => exact .cons hl hd (ih h')

/-- Upper judgments compose along concatenated paths. -/
theorem UpperAt.comp {π π' : List (Fin n)} {z w y : V}
    (h : UpperAt Γ π z w) (h' : UpperAt Γ π' w y) :
    UpperAt Γ (π ++ π') z y := by
  induction h with
  | nil hd => exact UpperAt.trans_left hd h'
  | cons hd hl _ ih => exact .cons hd hl (ih h')

/-- A lower judgment along a concatenation factors through an intermediate variable. -/
theorem LowerAt.factor {π π' : List (Fin n)} {x z : V}
    (h : LowerAt Γ (π ++ π') x z) :
    ∃ w, LowerAt Γ π w z ∧ LowerAt Γ π' x w := by
  induction π generalizing z with
  | nil => exact ⟨z, .nil (.refl z), h⟩
  | cons i π ih =>
    cases h with
    | cons hl hd hp =>
      obtain ⟨w, hw, hw'⟩ := ih hp
      exact ⟨w, .cons hl hd hw, hw'⟩

/-- An upper judgment along a concatenation factors through an intermediate variable. -/
theorem UpperAt.factor {π π' : List (Fin n)} {z y : V}
    (h : UpperAt Γ (π ++ π') z y) :
    ∃ w, UpperAt Γ π z w ∧ UpperAt Γ π' w y := by
  induction π generalizing z with
  | nil => exact ⟨z, .nil (.refl z), h⟩
  | cons i π ih =>
    cases h with
    | cons hd hl hp =>
      obtain ⟨w, hw, hw'⟩ := ih hp
      exact ⟨w, .cons hd hl hw, hw'⟩

/-- Lower judgments are preserved by any literal-preserving renaming. -/
theorem LowerAt.map {W : Type*} {ψ : List (LitT n W)} (r : V → W)
    (hr : ∀ l ∈ Γ, l.map r ∈ ψ) {π : List (Fin n)} {a b : V}
    (h : LowerAt Γ π a b) : LowerAt ψ π (r a) (r b) := by
  induction h with
  | nil hd => exact .nil (hd.map r hr)
  | @cons c z y x π i hl hd _ ih =>
    exact LowerAt.cons (a := r ∘ c) (hr _ hl) (hd.map r hr) ih

/-- Upper judgments are preserved by any literal-preserving renaming. -/
theorem UpperAt.map {W : Type*} {ψ : List (LitT n W)} (r : V → W)
    (hr : ∀ l ∈ Γ, l.map r ∈ ψ) {π : List (Fin n)} {a b : V}
    (h : UpperAt Γ π a b) : UpperAt ψ π (r a) (r b) := by
  induction h with
  | nil hd => exact .nil (hd.map r hr)
  | @cons x z c y π i hd hl _ ih =>
    exact UpperAt.cons (b := r ∘ c) (hd.map r hr) (hr _ hl) ih

/-! ## Path embeddings -/

namespace PathBounds

/-- Embed `t` at the end of path `π`, placing `filler` at every off-path child along the spine. -/
def embed (filler : Tree n) : List (Fin n) → Tree n → Tree n
  | [], t => t
  | i :: π, t => Tree.node (fun j => if j = i then embed filler π t else filler)

/-- Embedding at `i :: π` places the recursive embedding in child `i` and `filler` elsewhere. -/
theorem embed_cons (filler t : Tree n) (i : Fin n) (π : List (Fin n)) :
    embed filler (i :: π) t =
      Tree.node (fun j => if j = i then embed filler π t else filler) := rfl

/-- Below the embedding path `π`, `embed filler π t` has the same labels as `t`. -/
theorem embed_fn_append (filler t : Tree n) (π τ : List (Fin n)) :
    (embed filler π t).fn (π ++ τ) = t.fn τ := by
  induction π with
  | nil => rfl
  | cons i π ih => simpa [embed_cons] using ih

/-- At the embedding path `π`, `embed filler π t` has the root label of `t`. -/
theorem embed_fn (filler t : Tree n) (π : List (Fin n)) :
    (embed filler π t).fn π = t.fn [] := by
  simpa using embed_fn_append filler t π []

/-- Path embedding is monotone in the embedded tree. -/
theorem embed_mono (filler : Tree n) (π : List (Fin n)) {t u : Tree n}
    (h : t ≤ u) : embed filler π t ≤ embed filler π u := by
  induction π with
  | nil => exact h
  | cons i π ih =>
    rw [embed_cons, embed_cons, Tree.node_le_node_iff]
    intro j
    by_cases hj : j = i <;> simp [hj, ih]

/-- Embedding along a concatenated path is the composition of the two embeddings. -/
theorem embed_append (filler t : Tree n) (π τ : List (Fin n)) :
    embed filler (π ++ τ) t = embed filler π (embed filler τ t) := by
  induction π with
  | nil => rfl
  | cons i π ih => simp [embed_cons, ih]

/-- Iterating a lower self-embedding `embed ⊥ π t ≤ t` bounds `t` below by every power of `π`. -/
theorem embed_repeat_le {t : Tree n} {π : List (Fin n)}
    (h : embed Tree.bot π t ≤ t) (m : ℕ) :
    embed Tree.bot (List.replicate m π).flatten t ≤ t := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    simpa [List.replicate_succ, embed_append] using
      le_trans (embed_mono Tree.bot π ih) h

/-- Iterating an upper self-embedding `t ≤ embed ⊤ π t` bounds `t` above by every power of `π`. -/
theorem le_embed_repeat {t : Tree n} {π : List (Fin n)}
    (h : t ≤ embed Tree.top π t) (m : ℕ) :
    t ≤ embed Tree.top (List.replicate m π).flatten t := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    simpa [List.replicate_succ, embed_append] using
      le_trans h (embed_mono Tree.top π ih)

/-- Matching lower and upper self-embeddings along `π` force every power `π^m` to lie in the
domain of `t`. -/
theorem repeat_isSome {t u : Tree n} {π : List (Fin n)}
    (hl : embed Tree.bot π t ≤ t) (htu : t ≤ u)
    (hu : u ≤ embed Tree.top π u) (m : ℕ) :
    (t.fn (List.replicate m π).flatten).isSome := by
  apply Tree.middle_isSome (embed_repeat_le hl m) (le_trans htu (le_embed_repeat hu m))
  · rw [embed_fn]
    exact t.root_isSome
  · rw [embed_fn]
    exact u.root_isSome

end PathBounds

/-! ## Soundness of path judgments -/

/-- Lower path judgments are sound for `⊥`-filled path embeddings. -/
theorem LowerAt.embed_le {π : List (Fin n)} {x y : V}
    (h : LowerAt Γ π x y) {ρ : V → Tree n} (hρ : Covariant.Sat ρ Γ) :
    PathBounds.embed Tree.bot π (ρ x) ≤ ρ y := by
  induction h with
  | nil hd => exact hd.sound ρ hρ
  | @cons a z y x π i hl hd _ ih =>
    refine le_trans ?_ (le_trans (hρ _ hl) (hd.sound ρ hρ))
    rw [PathBounds.embed_cons, Tree.node_le_node_iff]
    intro j
    by_cases hj : j = i <;> simp [hj, ih]

/-- Upper path judgments are sound for `⊤`-filled path embeddings. -/
theorem UpperAt.le_embed {π : List (Fin n)} {x y : V}
    (h : UpperAt Γ π x y) {ρ : V → Tree n} (hρ : Covariant.Sat ρ Γ) :
    ρ x ≤ PathBounds.embed Tree.top π (ρ y) := by
  induction h with
  | nil hd => exact hd.sound ρ hρ
  | @cons x z b y π i hd hl _ ih =>
    refine le_trans (le_trans (hd.sound ρ hρ) (hρ _ hl)) ?_
    rw [PathBounds.embed_cons, Tree.node_le_node_iff]
    intro j
    by_cases hj : j = i <;> simp [hj, ih]

/-! ## Prefix chains along a path -/

/-- A chain witnessing a path relation `R` along `π` from `z` to `x`: a sequence `w j` for
`0 ≤ j ≤ π.length` such that `R` holds across every factor `(π.take j).drop i`. -/
def PathChain {α : Type*} (R : List (Fin n) → α → α → Prop)
    (π : List (Fin n)) (z x : α) : Prop :=
  ∃ w : ℕ → α, w 0 = z ∧ w π.length = x ∧
    ∀ i j, i ≤ j → j ≤ π.length → R ((π.take j).drop i) (w i) (w j)

/-- Any reflexive path relation that composes and factors admits a prefix chain along every
nonempty path. -/
theorem pathChain_of_nonempty {α : Type*} (R : List (Fin n) → α → α → Prop)
    (hrefl : ∀ x, R [] x x)
    (hcomp : ∀ {π τ x y z}, R π x y → R τ y z → R (π ++ τ) x z)
    (hfactor : ∀ {π τ x z}, R (π ++ τ) x z → ∃ y, R π x y ∧ R τ y z)
    {π : List (Fin n)} {z x : α} (hπ : π ≠ []) (h : R π z x) :
    PathChain R π z x := by
  induction π generalizing z with
  | nil => exact False.elim (hπ rfl)
  | cons a π ih =>
    cases π with
    | nil =>
      refine ⟨fun m => if m = 0 then z else x, rfl, rfl, fun i j hij hj => ?_⟩
      have hj' : j ≤ 1 := by simpa using hj
      interval_cases j
      · have hi : i = 0 := by omega
        simpa [hi] using hrefl z
      · interval_cases i
        · simpa using h
        · simpa using hrefl x
    | cons b π =>
      obtain ⟨q, hq, ht⟩ := hfactor (π := [a]) (τ := b :: π) h
      obtain ⟨w, hw0, hwn, hw⟩ := ih (by simp) ht
      refine ⟨fun | 0 => z | m + 1 => w m, rfl, hwn, fun i j hij hj => ?_⟩
      cases j with
      | zero =>
        have hi : i = 0 := by omega
        simpa [hi] using hrefl z
      | succ j =>
        have hj' : j ≤ (b :: π).length := by simpa using hj
        cases i with
        | zero =>
          have hp := hw 0 j (Nat.zero_le j) hj'
          simp only [List.drop_zero, hw0] at hp
          simpa using hcomp hq hp
        | succ i =>
          simpa using hw i j (by omega) hj'

/-- A lower path judgment along a nonempty path expands into a prefix chain. -/
theorem LowerAt.chain {π : List (Fin n)} {x z : V}
    (h : LowerAt Γ π x z) (hπ : π ≠ []) :
    PathChain (fun τ u v => LowerAt Γ τ v u) π z x :=
  pathChain_of_nonempty _ (fun u => .nil (.refl u))
    (fun h₁ h₂ => h₂.comp h₁) (fun hp => hp.factor) hπ h

/-- An upper path judgment along a nonempty path expands into a prefix chain. -/
theorem UpperAt.chain {π : List (Fin n)} {z y : V}
    (h : UpperAt Γ π z y) (hπ : π ≠ []) :
    PathChain (UpperAt Γ) π z y :=
  pathChain_of_nonempty _ (fun u => .nil (.refl u))
    (fun h₁ h₂ => h₁.comp h₂) (fun hp => hp.factor) hπ h

end PathJudgments

end DeciENSSE.Core.Full
