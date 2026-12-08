import DeciENSSE.Tuple.Holes.Trie.Expansion

/-! # The derived reader on blocks

Given a transition reader `D` over ordinary letters and markers, the *derived reader*
`Reader.derived D` operates on blocks as single letters while sharing the state space of `D`. Each
block is read via `Block.step`, advancing across its front marker and content and stopping
immediately before its closing marker. At any cut of a block list, the entering label `(p, b)`
determines the labels of `D` at all cuts inside `b` (`Block.Inside`) as well as immediately after
its closing marker (`Block.closing`).

A cut inside a host block and a cut inside a target block form a comparison in the expansion if and
only if their remaining contents and closing markers match and the blocks following the target form
a prefix of the blocks following the host (`Block.rest_prefix_iff`). Accordingly, `Reader.Aligned`
admits a pair of block labels whenever some interior cuts with matching remaining content and
closing marker carry a pair admitted by `D`. Comparisons against the terminal cut of a target are
checked in `admitsFinal` via the target's closing label.

A tuple of linked block lists is a hole of `Reader.derived D` if and only if the tuple of their
expansions is a hole of `D` (`Reader.derived_isHole_iff`).

## Main declarations

- `Reader.Aligned`, `Reader.derived`: the derived transition reader on blocks.
- `Reader.derived_isHole_iff`: expansion preserves and reflects holes.
-/

namespace DeciENSSE.Tuple.Holes.Trie.Reader

open Block

variable {ι α μ S : Type} (D : Reader ι (α ⊕ μ) S)

/-- Block-level labels `l` (host) and `l'` (target) are aligned for `D` when some interior cut of
`l` and some interior cut of `l'` share the same remaining content and closing marker and carry a
pair admitted by `D`. -/
def Aligned (i j : ι) (l l' : Label ι (Block ι α μ) S) : Prop :=
  ∃ s t y m, Inside D l s y m ∧ Inside D l' t y m ∧ D.admits i j s t

/-- The derived transition reader on blocks over the state space of `D`. A block label is accepted
at an endpoint when its closing label is accepted by `D`. Proper comparisons test `Aligned D`;
terminal comparisons additionally check whether any label of `D` owned by the host forms a pair in
`D.admitsFinal` with the target's closing label. -/
def derived : Reader ι (Block ι α μ) S where
  step := Block.step D.step D.start
  start := D.start
  accepts i l := D.accepts i (closing D l)
  admits := Aligned D
  admitsFinal i j l l' := Aligned D i j l l' ∨
    ∃ s, Owns D l s ∧ D.admitsFinal i j s (closing D l')

private theorem proper_visit_inside {i : ι} {B : List (Block ι α μ)}
    (hc : Linked (.inl i) B) {l : Label ι (Block ι α μ) S} {R : List (Block ι α μ)}
    (hv : (derived D).visits i B l R) {s : Label ι (α ⊕ μ) S} {y : List α} {m : μ}
    (hi : Inside D l s y m) :
    D.visits i (expand B) s (y.map Sum.inl ++ Sum.inr m :: expand R) :=
  (proper_cut_iff D i B hc (by simp)).mpr ⟨l, R, y, m, hv, hi, rfl⟩

/-- A tuple of block lists, each linked from its coordinate start, is a hole of `derived D` if and
only if the tuple of their expansions is a hole of `D`. -/
theorem derived_isHole_iff (B : ι → List (Block ι α μ)) (hc : ∀ i, Linked (.inl i) (B i)) :
    (derived D).IsHole B ↔ D.IsHole (fun i => expand (B i)) := by
  have lastEq (i) : D.last i (expand (B i)) = closing D ((derived D).last i (B i)) :=
    last_expand D i (B i) (hc i)
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [lastEq]
      exact h.eligible i
    · intro i j s t v w hs ht hw hp hadm
      have hv : v ≠ [] := fun he => hw (List.eq_nil_of_prefix_nil (he ▸ hp))
      obtain ⟨l, R, y, m, hl, hy, rfl⟩ := (proper_cut_iff D i _ (hc i) hv).mp hs
      obtain ⟨l', Q, z, n, hl', hz, rfl⟩ := (proper_cut_iff D j _ (hc j) hw).mp ht
      obtain ⟨rfl, rfl, hpre⟩ := (rest_prefix_iff z y n m
        (linked_at_inside D _ (hc j) hl' hz) (linked_at_inside D _ (hc i) hl hy)).mp hp
      have bad : Aligned D i j l l' := ⟨s, t, _, _, hy, hz, hadm⟩
      by_cases hQ : Q = []
      · subst hQ
        obtain rfl := visit_nil_iff.mp hl'
        exact h.terminal i j l R hl (Or.inl bad)
      · exact h.proper i j l l' R Q hl hl' hQ hpre bad
    · intro i j s v hs hadm
      obtain ⟨l, R, hv, ho⟩ := exists_owner D _ (hc i) hs
      rw [lastEq j] at hadm
      exact h.terminal i j l R hv (Or.inr ⟨s, ho, hadm⟩)
  · intro h
    have safe (i j) (l l' : Label ι (Block ι α μ) S) (R Q : List (Block ι α μ))
        (hl : (derived D).visits i (B i) l R) (hl' : (derived D).visits j (B j) l' Q)
        (hp : Q <+: R) : ¬ Aligned D i j l l' := by
      rintro ⟨s, t, y, m, hy, hz, hadm⟩
      exact h.proper i j s t _ _ (proper_visit_inside D (hc i) hl hy)
        (proper_visit_inside D (hc j) hl' hz) (by simp)
        ((rest_prefix_iff y y m m (linked_at_inside D _ (hc j) hl' hz)
          (linked_at_inside D _ (hc i) hl hy)).mpr ⟨rfl, rfl, hp⟩) hadm
    refine ⟨fun i => (lastEq i ▸ h.eligible i : D.accepts i (closing D _)),
      fun i j l l' R Q hl hl' _ hp => safe i j l l' R Q hl hl' hp, ?_⟩
    · intro i j l R hl hadm
      rcases hadm with bad | ⟨s, ho, bad⟩
      · exact safe i j l _ R [] hl (visit_at_end ..) List.nil_prefix bad
      · obtain ⟨v, hs⟩ := visit_owned D _ (hc i) hl ho
        rw [← lastEq] at bad
        exact h.terminal i j s v hs bad

end DeciENSSE.Tuple.Holes.Trie.Reader
