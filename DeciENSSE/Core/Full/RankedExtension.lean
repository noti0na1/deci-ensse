import DeciENSSE.Core.Full.FiniteSat

/-! # Ranked extensions of flat constraints

A *ranked extension* (`Ranked.Extension`) extends a covariant flat system `Γ` by two disjoint
classes of fresh variables, *sources* and *sinks*, equipped with a rank function such that:
- no new variable inequality is introduced,
- every added constructor lower bound has source children of strictly greater rank than its
  bounded variable, and
- every added constructor upper bound has sink children of strictly greater rank than its
  bounded variable.

In a ranked extension, derived inequalities and path judgments between original variables match
those of `Γ`, and strict rank monotonicity excludes sources and sinks from every cycle clash
(`Ranked.Extension.cycleClash_iff`). Consequently, a ranked extension is finitely satisfiable if
and only if it is satisfiable over arbitrary trees and `Γ` is finitely satisfiable
(`Ranked.Extension.satFin_iff`).

## Main declarations

- `lift`: embedding a system over `Fin k` into `Fin (k + m)`.
- `Ranked.Extension`: ranked extensions of flat systems.
- `Ranked.Extension.cycleClash_iff`: ranked extensions preserve and reflect cycle clashes.
- `Ranked.Extension.satFin_iff`: finite satisfiability of a ranked extension.
-/

namespace DeciENSSE.Core.Full

variable {n k m : ℕ}

/-! ## Lifting constraints -/

/-- Lift a constraint system over `Fin k` to `Fin (k + m)` via `Fin.castAdd m`. -/
def lift (Γ : List (LitT n (Fin k))) (m : ℕ) : List (LitT n (Fin (k + m))) :=
  Γ.map (LitT.map (Fin.castAdd m))

/-- A lifted system holds covariantly if and only if the original holds on the original
variables. -/
@[simp] theorem sat_lift (ρ' : Fin (k + m) → Tree n) (Γ : List (LitT n (Fin k))) :
    Covariant.Sat ρ' (lift Γ m) ↔ Covariant.Sat (ρ' ∘ Fin.castAdd m) Γ :=
  sat_rename _ _ _

/-- A variable inequality in `lift Γ m` comes from a variable inequality in `Γ`. -/
theorem le_mem_lift {Γ : List (LitT n (Fin k))} {a b : Fin (k + m)}
    (h : LitT.le a b ∈ lift Γ m) :
    ∃ a' b', LitT.le a' b' ∈ Γ ∧ a = Fin.castAdd m a' ∧ b = Fin.castAdd m b' := by
  obtain ⟨l, hl, he⟩ := List.mem_map.mp h
  cases l <;> simp [LitT.map] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨_, _, hl, rfl, rfl⟩

/-- A constructor lower bound in `lift Γ m` comes from one in `Γ`. -/
theorem fLe_mem_lift {Γ : List (LitT n (Fin k))} {a : Fin n → Fin (k + m)} {c : Fin (k + m)}
    (h : LitT.fLe a c ∈ lift Γ m) :
    ∃ a' c', LitT.fLe a' c' ∈ Γ ∧ a = Fin.castAdd m ∘ a' ∧ c = Fin.castAdd m c' := by
  obtain ⟨l, hl, he⟩ := List.mem_map.mp h
  cases l <;> simp [LitT.map] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨_, _, hl, rfl, rfl⟩

/-- A constructor upper bound in `lift Γ m` comes from one in `Γ`. -/
theorem leF_mem_lift {Γ : List (LitT n (Fin k))} {c : Fin (k + m)} {b : Fin n → Fin (k + m)}
    (h : LitT.leF c b ∈ lift Γ m) :
    ∃ c' b', LitT.leF c' b' ∈ Γ ∧ c = Fin.castAdd m c' ∧ b = Fin.castAdd m ∘ b' := by
  obtain ⟨l, hl, he⟩ := List.mem_map.mp h
  cases l <;> simp [LitT.map] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨_, _, hl, rfl, rfl⟩

/-! ## Ranked extensions -/

namespace Ranked

/-- A ranked extension `ψ` of `Γ`: every variable is original, a fresh source, or a fresh sink;
`ψ` contains the lifted literals of `Γ`; every variable inequality in `ψ` comes from `Γ`; and
every added lower (respectively upper) constructor literal has source (respectively sink)
children of strictly greater rank than the bounded variable. -/
structure Extension (Γ : List (LitT n (Fin k))) (ψ : List (LitT n (Fin (k + m))))
    (Source Sink : Fin (k + m) → Prop) (rank : Fin (k + m) → ℕ) : Prop where
  /-- Source variables are fresh. -/
  source_not_original : ∀ {z}, Source z → ¬ z.val < k
  /-- Sink variables are fresh. -/
  sink_not_original : ∀ {z}, Sink z → ¬ z.val < k
  /-- Sources and sinks are disjoint. -/
  source_not_sink : ∀ {z}, Source z → ¬ Sink z
  /-- Every variable is original, a source, or a sink. -/
  variable_cases : ∀ z, (∃ u : Fin k, z = Fin.castAdd m u) ∨ Source z ∨ Sink z
  /-- Every original literal appears lifted in `ψ`. -/
  original_mem : ∀ l ∈ Γ, l.map (Fin.castAdd m) ∈ ψ
  /-- Every variable inequality in `ψ` comes from `Γ`. -/
  copy : ∀ a b, LitT.le a b ∈ ψ →
    ∃ a' b', LitT.le a' b' ∈ Γ ∧ a = Fin.castAdd m a' ∧ b = Fin.castAdd m b'
  /-- Every lower constructor literal in `ψ` either comes from `Γ` or has source children of
  strictly greater rank than the bounded variable. -/
  lower : ∀ a c, LitT.fLe a c ∈ ψ →
    (∃ a' c', LitT.fLe a' c' ∈ Γ ∧ a = Fin.castAdd m ∘ a' ∧ c = Fin.castAdd m c') ∨
    (∀ i, Source (a i) ∧ rank c < rank (a i))
  /-- Every upper constructor literal in `ψ` either comes from `Γ` or has sink children of
  strictly greater rank than the bounded variable. -/
  upper : ∀ c b, LitT.leF c b ∈ ψ →
    (∃ c' b', LitT.leF c' b' ∈ Γ ∧ c = Fin.castAdd m c' ∧ b = Fin.castAdd m ∘ b') ∨
    (∀ i, Sink (b i) ∧ rank c < rank (b i))

section Extension

variable {Γ : List (LitT n (Fin k))} {ψ : List (LitT n (Fin (k + m)))}
  {Source Sink : Fin (k + m) → Prop} {rank : Fin (k + m) → ℕ}

/-- No original variable is a source. -/
theorem Extension.not_source_original (e : Extension Γ ψ Source Sink rank) (u : Fin k) :
    ¬ Source (Fin.castAdd m u) :=
  fun h => e.source_not_original h u.isLt

/-- No original variable is a sink. -/
theorem Extension.not_sink_original (e : Extension Γ ψ Source Sink rank) (u : Fin k) :
    ¬ Sink (Fin.castAdd m u) :=
  fun h => e.sink_not_original h u.isLt

/-- Children of an upper constructor bound in `ψ` are never sources. -/
theorem Extension.upper_children (e : Extension Γ ψ Source Sink rank)
    {c : Fin (k + m)} {b : Fin n → Fin (k + m)} (h : LitT.leF c b ∈ ψ) (i : Fin n) :
    ¬ Source (b i) := by
  rcases e.upper _ _ h with ⟨_, b', _, _, rfl⟩ | hb
  · exact e.not_source_original (b' i)
  · exact fun hs => e.source_not_sink hs (hb i).1

/-- Children of a lower constructor bound in `ψ` are never sinks. -/
theorem Extension.lower_children (e : Extension Γ ψ Source Sink rank)
    {a : Fin n → Fin (k + m)} {c : Fin (k + m)} (h : LitT.fLe a c ∈ ψ) (i : Fin n) :
    ¬ Sink (a i) := by
  rcases e.lower _ _ h with ⟨a', _, _, rfl, _⟩ | ha
  · exact e.not_sink_original (a' i)
  · exact e.source_not_sink (ha i).1

/-- Any derivation ending at a source is reflexive. -/
theorem Extension.derives_into_source (e : Extension Γ ψ Source Sink rank)
    {a b : Fin (k + m)} (h : Derives ψ a b) (hb : Source b) : a = b := by
  induction h with
  | refl => rfl
  | lit hl =>
    obtain ⟨_, b, _, _, rfl⟩ := e.copy _ _ hl
    exact False.elim (e.not_source_original b hb)
  | trans _ _ ih ih' =>
    have he := ih' hb
    exact (ih (he ▸ hb)).trans he
  | decomp i _ _ hu => exact False.elim (e.upper_children hu i hb)

/-- Any derivation starting at a sink is reflexive. -/
theorem Extension.derives_out_of_sink (e : Extension Γ ψ Source Sink rank)
    {a b : Fin (k + m)} (h : Derives ψ a b) (ha : Sink a) : b = a := by
  induction h with
  | refl => rfl
  | lit hl =>
    obtain ⟨a, _, _, rfl, _⟩ := e.copy _ _ hl
    exact False.elim (e.not_sink_original a ha)
  | trans _ _ ih ih' =>
    have he := ih ha
    exact (ih' (he ▸ ha)).trans he
  | decomp i hl _ _ => exact False.elim (e.lower_children hl i ha)

/-- Any variable derivably between two original variables is itself original. -/
theorem Extension.middle_original (e : Extension Γ ψ Source Sink rank)
    {u v : Fin k} {w : Fin (k + m)}
    (hl : Derives ψ (Fin.castAdd m u) w)
    (hr : Derives ψ w (Fin.castAdd m v)) : ∃ t : Fin k, w = Fin.castAdd m t := by
  rcases e.variable_cases w with h | hs | ht
  · exact h
  · exact False.elim (e.not_source_original u (e.derives_into_source hl hs ▸ hs))
  · exact False.elim (e.not_sink_original v (e.derives_out_of_sink hr ht ▸ ht))

/-- Every derivation in `ψ` between original variables reflects to a derivation in `Γ`. -/
theorem Extension.derives_reflect (e : Extension Γ ψ Source Sink rank)
    {a b : Fin (k + m)} (h : Derives ψ a b) :
    ∀ u v : Fin k, a = Fin.castAdd m u → b = Fin.castAdd m v → Derives Γ u v := by
  induction h with
  | refl _ =>
    intro u v hu hv
    obtain rfl : u = v := Fin.castAdd_injective _ _ (hu.symm.trans hv)
    exact .refl _
  | lit hl =>
    rintro u v rfl rfl
    obtain ⟨u', v', hl', hu, hv⟩ := e.copy _ _ hl
    obtain rfl := Fin.castAdd_injective _ _ hu
    obtain rfl := Fin.castAdd_injective _ _ hv
    exact .lit hl'
  | trans hl hr ih ih' =>
    rintro u v rfl rfl
    obtain ⟨w, hw⟩ := e.middle_original hl hr
    exact .trans (ih u w rfl hw) (ih' w v hw rfl)
  | @decomp a b z w i hl _ hu ih =>
    rintro u v ha hb
    rcases e.lower _ _ hl with ⟨a', z', hl', rfl, rfl⟩ | hs
    · rcases e.upper _ _ hu with ⟨w', b', hu', rfl, rfl⟩ | ht
      · obtain rfl : a' i = u := Fin.castAdd_injective _ _ ha
        obtain rfl : b' i = v := Fin.castAdd_injective _ _ hb
        exact .decomp i hl' (ih _ _ rfl rfl) hu'
      · exact False.elim (e.not_sink_original v (hb ▸ (ht i).1))
    · exact False.elim (e.not_source_original u (ha ▸ (hs i).1))

/-- Derived inequalities between original variables in `ψ` coincide with those in `Γ`. -/
theorem Extension.derives_original (e : Extension Γ ψ Source Sink rank) (u v : Fin k) :
    Derives ψ (Fin.castAdd m u) (Fin.castAdd m v) ↔ Derives Γ u v :=
  ⟨fun h => e.derives_reflect h u v rfl rfl, fun h => h.map _ e.original_mem⟩

/-- A lower path judgment ending at a source starts at a source of rank at least as large, and
strictly larger when the path is nonempty. -/
theorem Extension.lowerAt_source (e : Extension Γ ψ Source Sink rank)
    {π : List (Fin n)} {a b : Fin (k + m)} (h : LowerAt ψ π a b)
    (hb : Source b) : Source a ∧ rank b ≤ rank a ∧ (π ≠ [] → rank b < rank a) := by
  induction h with
  | nil hd =>
    obtain rfl := e.derives_into_source hd hb
    exact ⟨hb, le_rfl, fun hn => False.elim (hn rfl)⟩
  | @cons c z b a π i hl hd _ ih =>
    obtain rfl := e.derives_into_source hd hb
    rcases e.lower _ _ hl with ⟨_, z', _, _, rfl⟩ | hc
    · exact False.elim (e.not_source_original z' hb)
    · obtain ⟨ha, hle, _⟩ := ih (hc i).1
      exact ⟨ha, (lt_of_lt_of_le (hc i).2 hle).le, fun _ => lt_of_lt_of_le (hc i).2 hle⟩

/-- An upper path judgment starting at a sink ends at a sink of rank at least as large, and
strictly larger when the path is nonempty. -/
theorem Extension.upperAt_sink (e : Extension Γ ψ Source Sink rank)
    {π : List (Fin n)} {a b : Fin (k + m)} (h : UpperAt ψ π a b)
    (ha : Sink a) : Sink b ∧ rank a ≤ rank b ∧ (π ≠ [] → rank a < rank b) := by
  induction h with
  | nil hd =>
    obtain rfl := e.derives_out_of_sink hd ha
    exact ⟨ha, le_rfl, fun hn => False.elim (hn rfl)⟩
  | @cons a z c b π i hd hl _ ih =>
    obtain rfl := e.derives_out_of_sink hd ha
    rcases e.upper _ _ hl with ⟨z', _, _, rfl, _⟩ | hc
    · exact False.elim (e.not_sink_original z' ha)
    · obtain ⟨hb, hle, _⟩ := ih (hc i).1
      exact ⟨hb, (lt_of_lt_of_le (hc i).2 hle).le, fun _ => lt_of_lt_of_le (hc i).2 hle⟩

/-- A lower path judgment in `ψ` between original variables reflects to `Γ`. -/
theorem Extension.lowerAt_reflect (e : Extension Γ ψ Source Sink rank)
    {π : List (Fin n)} {a b : Fin (k + m)} (h : LowerAt ψ π a b) :
    ∀ u v : Fin k, a = Fin.castAdd m u → b = Fin.castAdd m v → LowerAt Γ π u v := by
  induction h with
  | nil hd =>
    rintro u v rfl rfl
    exact .nil ((e.derives_original _ _).mp hd)
  | @cons c z b a π i hl hd hp ih =>
    rintro u v rfl rfl
    rcases e.lower _ _ hl with ⟨c', z', hl', rfl, rfl⟩ | hc
    · exact LowerAt.cons hl' ((e.derives_original _ _).mp hd) (ih _ _ rfl rfl)
    · exact False.elim (e.not_source_original u (e.lowerAt_source hp (hc i).1).1)

/-- An upper path judgment in `ψ` between original variables reflects to `Γ`. -/
theorem Extension.upperAt_reflect (e : Extension Γ ψ Source Sink rank)
    {π : List (Fin n)} {a b : Fin (k + m)} (h : UpperAt ψ π a b) :
    ∀ u v : Fin k, a = Fin.castAdd m u → b = Fin.castAdd m v → UpperAt Γ π u v := by
  induction h with
  | nil hd =>
    rintro u v rfl rfl
    exact .nil ((e.derives_original _ _).mp hd)
  | @cons a z c b π i hd hl hp ih =>
    rintro u v rfl rfl
    rcases e.upper _ _ hl with ⟨z', c', hl', rfl, rfl⟩ | hc
    · exact UpperAt.cons ((e.derives_original _ _).mp hd) hl' (ih _ _ rfl rfl)
    · exact False.elim (e.not_sink_original v (e.upperAt_sink hp (hc i).1).1)

/-- Between original variables, lower path judgments of `ψ` and `Γ` coincide. -/
theorem Extension.lowerAt_original (e : Extension Γ ψ Source Sink rank)
    (π : List (Fin n)) (u v : Fin k) :
    LowerAt ψ π (Fin.castAdd m u) (Fin.castAdd m v) ↔ LowerAt Γ π u v :=
  ⟨fun h => e.lowerAt_reflect h u v rfl rfl, fun h => h.map _ e.original_mem⟩

/-- Between original variables, upper path judgments of `ψ` and `Γ` coincide. -/
theorem Extension.upperAt_original (e : Extension Γ ψ Source Sink rank)
    (π : List (Fin n)) (u v : Fin k) :
    UpperAt ψ π (Fin.castAdd m u) (Fin.castAdd m v) ↔ UpperAt Γ π u v :=
  ⟨fun h => e.upperAt_reflect h u v rfl rfl, fun h => h.map _ e.original_mem⟩

/-- Both variables witnessing a cycle clash in a ranked extension are original variables. -/
theorem Extension.cycle_original (e : Extension Γ ψ Source Sink rank)
    {π : List (Fin n)} {a b : Fin (k + m)} (hn : π ≠ []) (hl : LowerAt ψ π a a)
    (hd : Derives ψ a b) (hu : UpperAt ψ π b b) :
    (∃ u : Fin k, a = Fin.castAdd m u) ∧ (∃ v : Fin k, b = Fin.castAdd m v) := by
  have hsa : ¬ Source a := fun hs => Nat.lt_irrefl _ ((e.lowerAt_source hl hs).2.2 hn)
  have htb : ¬ Sink b := fun ht => Nat.lt_irrefl _ ((e.upperAt_sink hu ht).2.2 hn)
  constructor
  · rcases e.variable_cases a with h | hs | ht
    · exact h
    · exact False.elim (hsa hs)
    · exact False.elim (htb (e.derives_out_of_sink hd ht ▸ ht))
  · rcases e.variable_cases b with h | hs | ht
    · exact h
    · exact False.elim (hsa (e.derives_into_source hd hs ▸ hs))
    · exact False.elim (htb ht)

/-- Every cycle clash of a ranked extension reflects to a cycle clash of `Γ` along the same
path. -/
theorem Extension.cycle_reflect (e : Extension Γ ψ Source Sink rank)
    {π : List (Fin n)} {a b : Fin (k + m)} (hn : π ≠ []) (hl : LowerAt ψ π a a)
    (hd : Derives ψ a b) (hu : UpperAt ψ π b b) :
    ∃ u v : Fin k, LowerAt Γ π u u ∧ Derives Γ u v ∧ UpperAt Γ π v v := by
  obtain ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ := e.cycle_original hn hl hd hu
  exact ⟨u, v, (e.lowerAt_original ..).mp hl, (e.derives_original ..).mp hd,
    (e.upperAt_original ..).mp hu⟩

/-- Restricting a solution of a ranked extension to original variables solves `Γ`. -/
theorem Extension.restrict_sat (e : Extension Γ ψ Source Sink rank)
    {ρ' : Fin (k + m) → Tree n} (h : Covariant.Sat ρ' ψ) :
    Covariant.Sat (ρ' ∘ Fin.castAdd m) Γ :=
  fun l hl => (covariant_holds_map _ _ _).mp (h _ (e.original_mem l hl))

/-- A ranked extension has a cycle clash if and only if the original system `Γ` has one. -/
theorem Extension.cycleClash_iff (e : Extension Γ ψ Source Sink rank) :
    CycleClash ψ ↔ CycleClash Γ := by
  constructor
  · rintro ⟨π, a, b, hn, hl, hd, hu⟩
    obtain ⟨u, v, hl', hd', hu'⟩ := e.cycle_reflect hn hl hd hu
    exact ⟨π, u, v, hn, hl', hd', hu'⟩
  · rintro ⟨π, u, v, hn, hl, hd, hu⟩
    exact ⟨π, _, _, hn, hl.map _ e.original_mem, hd.map _ e.original_mem,
      hu.map _ e.original_mem⟩

/-- A ranked extension has a finite solution if and only if it is satisfiable over arbitrary
trees and the original system `Γ` has a finite solution. -/
theorem Extension.satFin_iff (e : Extension Γ ψ Source Sink rank) :
    (∃ σ : Fin (k + m) → FTree n, Covariant.Sat (FTree.toTree ∘ σ) ψ) ↔
      (∃ ρ', Covariant.Sat ρ' ψ) ∧
        ∃ σ : Fin k → FTree n, Covariant.Sat (FTree.toTree ∘ σ) Γ := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨⟨_, hσ⟩, ⟨σ ∘ Fin.castAdd m, e.restrict_sat hσ⟩⟩
  · rintro ⟨⟨ρ', hρ'⟩, hf⟩
    exact Full.satFin_iff.mpr
      ⟨fun hl => hl.unsatisfiable ⟨ρ', hρ'⟩,
        fun hc => (Full.satFin_iff.mp hf).2 (e.cycleClash_iff.mp hc)⟩

end Extension

end Ranked

end DeciENSSE.Core.Full
