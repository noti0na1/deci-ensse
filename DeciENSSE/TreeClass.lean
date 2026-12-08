import DeciENSSE.Core.Full.Basic

/-! # The three tree classes

Existential entailment is decided over three classes of trees: arbitrary trees (finite and
infinite), regular trees (having finitely many distinct subtrees), and finite trees. Each class is
the image of its *presentations*: an arbitrary tree presents itself, a finite graph (`RGraph n`)
presents its unfolding, and a finite tree (`FTree n`) presents its tree value.

The public semantics for regular and finite trees quantify over presentations, whereas the core
semantics `Core.Full.ExistsEntailsTIn` quantifies over trees satisfying a predicate. The two
formulations agree: quantifying over presentations whose denoted trees satisfy a predicate `P` is
equivalent to quantifying over trees in the image of the presentation map that satisfy `P`
(`Core.Full.existsEntailsTIn_presentation_iff`).

## Main declarations

- `TreeClass`: the arbitrary, regular, and finite tree classes.
- `TreeClass.Presentation`, `TreeClass.present`, `TreeClass.Contains`, `TreeClass.contains_iff`:
  presentations of a class, their denoted trees, and class membership.
- `Core.Full.existsEntailsTIn_presentation_iff`, `TreeClass.existsEntailsTIn_iff_presentation`:
  presentation lifting in general and for the three tree classes.
-/

namespace DeciENSSE

variable {n : ℕ}

/-! ## Presentation lifting -/

namespace Core.Full

/-- **Presentation lifting.** For any map `f` from presentations to trees and predicate `P`,
entailment restricted to trees in the image of `f` satisfying `P` is equivalent to quantifying
over presentations whose denoted trees satisfy `P`. -/
theorem existsEntailsTIn_presentation_iff {X Z D : Type*} (f : D → Tree n)
    (P : Tree n → Prop) (c : Fin n → Bool) (φ : List (LitT n X))
    (ψ : List (LitT n (X ⊕ Z))) :
    ExistsEntailsTIn (fun t => P t ∧ ∃ d, f d = t) c φ ψ ↔
      ∀ ρ : X → D, (∀ x, P (f (ρ x))) → SatT c (f ∘ ρ) φ →
        ∃ σ : Z → D, (∀ z, P (f (σ z))) ∧ SatT c (Sum.elim (f ∘ ρ) (f ∘ σ)) ψ := by
  constructor
  · intro H ρ hp hs
    obtain ⟨σ, hσ, ht⟩ := H (f ∘ ρ) (fun x => ⟨hp x, ρ x, rfl⟩) hs
    choose τ hτ using fun z => (hσ z).2
    have he : f ∘ τ = σ := funext hτ
    exact ⟨τ, fun z => (hτ z).symm ▸ (hσ z).1, he.symm ▸ ht⟩
  · intro H ρ hp hs
    choose τ hτ using fun x => (hp x).2
    have he : f ∘ τ = ρ := funext hτ
    obtain ⟨σ, hσ, ht⟩ := H τ (fun x => (hτ x).symm ▸ (hp x).1) (he.symm ▸ hs)
    exact ⟨f ∘ σ, fun z => ⟨hσ z, σ z, rfl⟩, he ▸ ht⟩

end Core.Full

/-! ## The three classes -/

/-- The three classes of trees over which existential entailment is decided. -/
inductive TreeClass where
  /-- Arbitrary trees, finite and infinite. -/
  | arbitrary
  /-- Regular trees, the unfoldings of finite graphs. -/
  | regular
  /-- Finite trees, the values of inductive finite trees. -/
  | finite
  deriving DecidableEq

namespace TreeClass

/-- Presentations of the trees in a class: trees, finite graphs, and finite trees. -/
def Presentation : TreeClass → ℕ → Type
  | arbitrary, n => Tree n
  | regular, n => RGraph n
  | finite, n => FTree n

/-- The tree denoted by a presentation. -/
def present : (D : TreeClass) → D.Presentation n → Tree n
  | arbitrary => id
  | regular => RGraph.unfold
  | finite => FTree.toTree

/-- Membership predicate of a tree class, matching the core semantics of each class. -/
def Contains : TreeClass → Tree n → Prop
  | arbitrary => fun _ => True
  | regular => fun t => ∃ g : RGraph n, g.unfold = t
  | finite => fun t => ∃ a : FTree n, a.toTree = t

/-- A tree class is the image of its presentation map. -/
theorem contains_iff (D : TreeClass) (t : Tree n) :
    D.Contains t ↔ ∃ p : D.Presentation n, D.present p = t := by
  cases D
  · exact ⟨fun _ => ⟨t, rfl⟩, fun _ => trivial⟩
  · rfl
  · rfl

/-- Presentation lifting for a tree class: entailment restricted to `D` quantifies over
presentations in `D`. -/
theorem existsEntailsTIn_iff_presentation {X Z : Type*} (D : TreeClass) (c : Fin n → Bool)
    (φ : List (Core.Full.LitT n X)) (ψ : List (Core.Full.LitT n (X ⊕ Z))) :
    Core.Full.ExistsEntailsTIn D.Contains c φ ψ ↔
      ∀ ρ : X → D.Presentation n, Core.Full.SatT c (D.present ∘ ρ) φ →
        ∃ σ : Z → D.Presentation n,
          Core.Full.SatT c (Sum.elim (D.present ∘ ρ) (D.present ∘ σ)) ψ := by
  have hD : (D.Contains : Tree n → Prop) = fun t => True ∧ ∃ p, D.present p = t :=
    funext fun t => by rw [true_and, contains_iff]
  rw [hD, Core.Full.existsEntailsTIn_presentation_iff]
  simp only [implies_true, true_implies, true_and]

end TreeClass

end DeciENSSE
