# Decidability of Existential Non-Structural Subtype Entailment

This repository contains a self-contained [Lean 4](https://lean-lang.org/) formalization (with
[Mathlib](https://github.com/leanprover-community/mathlib4)) proving that **existential
non-structural subtype entailment is decidable**—resolving a problem in subtype constraint theory
that has been open since 1996.

The proof covers a single type constructor `f` of any finite arity `n ≥ 0` and any variance
(including the function arrow `→`, which is contravariant in its domain and covariant in its
codomain) together with least and greatest types `⊥` and `⊤`, as well as the top-free covariant
signature `{⊥, f}`, interpreted over **arbitrary**, **regular**, and **finite** trees. It yields
computable, axiom-audited decision procedures for:

- **Existential subtype entailment** on flat constraints and arbitrary nested type expressions;
- **Semantic subsumption of constrained type schemes** (Trifonov and Smith 1996);
- **Plain non-structural subtype entailment** (Rehof 1996) as a zero-hidden-variable corollary;
- **Singly exponential counterexample words** witnessing every failed entailment.

The companion paper
[*Existential Subtype Entailment Is Decidable for Non-Structural Subtyping*](paper/main.pdf)
(sources in [paper/](paper)) presents the proof in detail for a binary covariant constructor,
summarizes the general results formalized here, and proves matching complexity bounds on paper.

---

## Table of Contents

- [What Is the Problem?](#what-is-the-problem)
  - [Non-Structural Subtyping on Trees](#non-structural-subtyping-on-trees)
  - [Existential Subtype Entailment](#existential-subtype-entailment)
  - [Why It Matters](#why-it-matters)
  - [ENSSE vs. Plain Entailment (NSSE)](#ensse-vs-plain-entailment-nsse)
  - [Three Tree Classes and Two Signatures](#three-tree-classes-and-two-signatures)
- [High-Level Idea of the Proof](#high-level-idea-of-the-proof)
  - [Proof Roadmap](#proof-roadmap)
  - [1. Trees as Leaf Cones and Three Single-Seed Conditions](#1-trees-as-leaf-cones-and-three-single-seed-conditions)
  - [2. Finite Automata and Mixed-Variance Self-Events](#2-finite-automata-and-mixed-variance-self-events)
  - [3. Turning Failures into Automaton Holes](#3-turning-failures-into-automaton-holes)
  - [4. Shortening Holes to Singly Exponential Length](#4-shortening-holes-to-singly-exponential-length)
  - [5. Transferring to Regular Trees, Finite Trees, and Top-Free Types](#5-transferring-to-regular-trees-finite-trees-and-top-free-types)
  - [6. General Type Expressions, Subsumption, and Plain Entailment](#6-general-type-expressions-subsumption-and-plain-entailment)
- [Main Formal Results and API](#main-formal-results-and-api)
- [Witness Bounds, Complexity, and Scope](#witness-bounds-complexity-and-scope)
- [Building and Checking](#building-and-checking)
- [Repository Layout](#repository-layout)
- [Relation to Previous Work](#relation-to-previous-work)
- [Paper and License](#paper-and-license)

---

## What Is the Problem?

### Non-Structural Subtyping on Trees

In languages with subtyping and recursive types, types can be modeled as (possibly infinite) trees
built from three kinds of nodes:

- a least type `⊥` ("bottom" / empty / never),
- a greatest type `⊤` ("top" / any), and
- an `n`-ary type constructor `f(a₁, …, aₙ)` (for example, function types `a → b` have `n = 2`).

Each argument position `i` of `f` has a **variance**—either **covariant** (preserving subtype order,
like a function's return type) or **contravariant** (reversing subtype order, like a function's
argument type). Formally, a variance is a map `c : Fin n → Bool`, with `false` for covariant and
`true` for contravariant; the function arrow is `n = 2` with `c = ![true, false]`.

The subtype order `t ≤ u` is the greatest relation satisfying, at the root:

```text
t ≤ u   ⟺   t = ⊥,  or  u = ⊤,  or  t = f(a₁, …, aₙ), u = f(b₁, …, bₙ) and for every i:
                                      aᵢ ≤ bᵢ   if position i is covariant,
                                      bᵢ ≤ aᵢ   if position i is contravariant.
```

Equivalently, `t ≤ u` compares node labels `⊥ < f < ⊤` at every path present in both trees,
reversing the comparison whenever the path crosses an odd number of contravariant edges.

The order is called **non-structural** because `⊥ ≤ f(a₁, …, aₙ) ≤ ⊤` relates trees of *different
shapes*: a single leaf `⊥` or `⊤` sits below or above an arbitrarily deep tree `f(…)`. (By contrast,
*structural* subtyping only relates trees that have the exact same branching skeleton.)

### Existential Subtype Entailment

Suppose we have two finite conjunctions of subtype constraints:

- an **antecedent** `φ` over a set of **visible** variables `x̄`, and
- a **consequent** `ψ` over both the visible variables `x̄` and a set of **hidden** (existentially
  quantified) variables `z̄`.

**Existential subtype entailment**, written `φ ⊨ ∃ z̄. ψ`, asks:

> *Does every assignment of trees to the visible variables `x̄` that satisfies `φ` extend—by some
> choice of trees for the hidden variables `z̄`—to an assignment satisfying `ψ`?*

Two special cases are immediate:

- If `φ` has no solutions, `φ ⊨ ∃ z̄. ψ` holds vacuously.
- **Plain subtype entailment** (`φ ⊨ x ≤ y`) is the special case with no hidden variables (`z̄`
  empty) and consequent `x ≤ y`.

### Why It Matters

Type inference for languages with subtyping produces **constrained type schemes** of the form
`∀ᾱ. C ⇒ τ`, meaning "all types `τ` whose variables satisfy the constraint set `C`." To simplify
inferred constraints or check whether one polymorphic type scheme is more general than another
(**semantic subsumption**, Trifonov and Smith 1996), one must compare the sets of instances of two
schemes. Once bound variables are renamed apart, scheme subsumption reduces directly to existential
entailment:

```text
∀ᾱ. C₁ ⇒ τ₁  ≤  ∀β̄. C₂ ⇒ τ₂     ⟺     C₂ ⊨ ∃ᾱ. (C₁ ∧ τ₁ ≤ τ₂)
```

(with typing contexts compared contravariantly when present; see
[Subsumption.lean](DeciENSSE/Subsumption.lean)).

Likewise, simplifying an internal constraint system `C(x̄, z̄)` to a smaller system `D(x̄, k̄)` over
observable variables `x̄` is sound and complete precisely when `C ⊨ ∃k̄. D` and `D ⊨ ∃z̄. C`—also
known as **restricted entailment** (Flanagan and Felleisen 1999; Su and Aiken 2001). Because `→` is
a binary constructor with contravariant domain and covariant codomain, our main theorem decides
constrained-type subsumption over `{⊥, →, ⊤}` with no polarity restrictions on variables.

### ENSSE vs. Plain Entailment (NSSE)

At first glance, existential entailment (ENSSE) might look like a mild extension of plain
non-structural subtype entailment (NSSE, `φ ⊨ x ≤ y`). In reality, adding existentially quantified
hidden variables changes both what the problem expresses and how it must be solved:

| Aspect | Plain NSSE (`φ ⊨ x ≤ y`) | Existential ENSSE (`φ ⊨ ∃ z̄. ψ`) |
| --- | --- | --- |
| **Consequent** | A single inequality `x ≤ y` (no hidden variables) | An arbitrary constraint system `ψ` with hidden variables `z̄` |
| **Splitting conjunctions** | `φ ⊨ ψ₁ ∧ ψ₂` splits into independent queries `φ ⊨ ψ₁` and `φ ⊨ ψ₂` | Does **not** split: one witness `z̄` must satisfy every literal of `ψ` simultaneously |
| **Expressiveness** | Checks a finite set of direct inequalities on visible variables | A single hidden variable can encode an *infinite* family of visible constraints |
| **Finite trees** | `x ≤ y` is always finitely satisfiable (`x = y = ⊥`), so finite and arbitrary NSSE agree whenever `φ` is finitely satisfiable | `ψ` can fail to have a finite solution on its own (e.g., `true ⊨ ∃z. z = f(z)` holds on regular/arbitrary trees but fails on finite trees) |
| **Applications** | Checking a single subtype implication | Semantic subsumption of constrained type schemes and constraint simplification |
| **Failure witness & proof** | A single path `w` violating `x ≤ y` (pure reader holes via spine monitors in `deci-nsse`) | Three conditions **(I0)**, **(U)**, **(II)**; condition **(II)** needs a **two-word hole** `(u, t)` with a *positive* head match, plus self-events, marked descent, and factor-deletion pumping |

To see the expressiveness jump concretely, consider a binary covariant constructor `f` and the
three-literal consequent:

```text
ψ  =  (x ≤ z) ∧ (z ≤ y) ∧ (z ≤ f(z, z))       (x, y visible; z hidden)
```

What does `∃z. ψ` require of `x` and `y`?

1. The self-bound `z ≤ f(z, z)` forces `z` to contain **no `⊤` anywhere**, and forces every subtree
   of `z` to sit below `z` itself.
2. Combining this with `x ≤ z ≤ y`, a witness `z` exists **if and only if** `x` is top-free and
   **every subtree of `x` is a subtype of `y`** (`Examples.shift_iff_subtrees_full` in
   [Examples/ShiftClosure.lean](DeciENSSE/Examples/ShiftClosure.lean)).

So a single hidden variable encodes an *infinite* family of plain inequalities, and the required
witness `z` depends on the entire infinite structure of `x`:

- `x ≤ y` does **not** entail `∃z. ψ`: take `x = y = f(f(⊥, f(⊥, ⊥)), ⊥)`—its subtree `f(⊥, ⊥)` is
  not below `y` (`Examples.subtree_not_entails`).
- `x ≤ y ∧ x ≤ f(x, b) ∧ b = ⊥` **does** entail `∃z. ψ`, witnessed by `z = x`
  (`Examples.subtree_entails`).

Three further obstacles shape the proof (shared with or amplified beyond NSSE):

1. **Fixed finite arity.** Unlike feature trees (where one can always invent a fresh record field),
   a constructor of fixed arity `n` forces paths to share directions and collide along a finite
   alphabet.
2. **Mixed variance.** Contravariant edges flip `⊥` and `⊤`, allowing a single path to interact with
   its own suffixes after an odd number of polarity flips.
3. **Right at the edge of undecidability.** The full first-order theory of non-structural subtyping
   is already undecidable over `{⊥, f}` (Su et al. 2002); existential entailment sits right inside
   the decidable frontier (one `∀∃` quantifier alternation over conjunctions).

Why NSSE's proof does not carry over directly: in plain NSSE, falsifying `φ ⊨ x ≤ y` only asks for
a path `w` where `x` exceeds `y`, which `deci-nsse` reduces to purely negative reader holes via
spine monitors. In ENSSE, a visible solution of `φ` can fail to extend to `ψ` even when no single
visible inequality is violated, because `ψ` triggers an internal clash or cross-variable derivation
through `z̄`. That forces the move from spine monitors to the three-condition Horn decomposition,
two-word holes with a positive head condition, and marked trie compression described below.

### Three Tree Classes and Two Signatures

Every problem in this repository is solved across **three tree classes** (with both visible and
hidden variables ranging over the same class) and **two signatures**:

| Tree class | Description | Lean representation |
| --- | --- | --- |
| **Arbitrary** | All finite and infinite trees | `Tree n` |
| **Regular** | Trees with finitely many distinct subtrees (recursive types) | Unfoldings of `RGraph n` |
| **Finite** | Trees with finitely many nodes (non-recursive types) | Images of `FTree n` |

| Signature | Allowed labels | Variance of `f` | Tree domain |
| --- | --- | --- | --- |
| **Full** `{⊥, f, ⊤}` | `⊥`, `f`, `⊤` | Any `c : Fin n → Bool` | Arbitrary, regular, or finite |
| **Top-free** `{⊥, f}` | `⊥`, `f` (no `⊤`) | Covariant (`c = fun _ => false`) | Top-free arbitrary, regular, or finite |

Note that `{⊥, f}` is *not* merely `{⊥, f, ⊤}` with `x = ⊤` disallowed in constraints: for example,
`true ⊨ ∃z̄. x ≤ f(z̄)` holds over top-free trees (choose the children of `x`, or `⊥` if `x = ⊥`),
yet fails over `{⊥, f, ⊤}` when `x = ⊤`. The signature `{⊥, f}` with contravariant arguments is
outside the scope of this repository, because `⊥` at odd polarity acts like `⊤` and breaks the
covariant top-freeness guard (`y = ⊤ → ⊥` satisfies `y ≤ y → y`; see
`Examples.gadget_needs_covariance`).

---

## High-Level Idea of the Proof

### Proof Roadmap

The core engine solves **flat existential entailment over `{⊥, f, ⊤}` on arbitrary trees**, and
every other variant reduces cleanly to it:

```text
  Constrained Type Subsumption  (∀ᾱ. C₁ ⇒ τ₁  ≤  ∀β̄. C₂ ⇒ τ₂)
                 │  rename bound variables apart; compare contexts contravariantly
                 ▼
  Existential Entailment on Nested Type Expressions  (φ ⊨ ∃ z̄. ψ)
                 │  flatten subexpressions into fresh variables (linear size)
                 ▼
  Flat Existential Entailment over {⊥, f} or {⊥, f, ⊤}
                 │  • {⊥, f} → {⊥, f, ⊤}: add visible & hidden top-freeness guards
                 │  • regular / finite → arbitrary: two-observation pinning & medians
                 ▼
  Arbitrary-Tree Entailment over {⊥, f, ⊤}  (satisfiable φ, ψ; arity n ≥ 1)
                 │  leaf cones + unary Horn duality
                 ▼
        ┌────────┴────────┬──────────────────────┐
        ▼                 ▼                      ▼
   Condition (I0)    Condition (U)         Condition (II)
  (forced atoms)   (hidden clashes)      (derived visible atoms)
        │                 │                      │
        ▼                 ▼                      ▼
  Product DFA       1-word unit reader     Extracted 2-word instance
  (short path)      (Tuple hole bound)     • non-mortal: rays, breakers, pump
                                           • mortal: dead-end + marked descent
        │                 │                      │
        └─────────────────┴──────────────────────┘
                          │
                          ▼
        Singly exponential witness bound  ⇒  Computable finite search
```

(At arity `n = 0`, the only trees are the three leaves `⊥ < f() < ⊤`, so
[Core/Nullary.lean](DeciENSSE/Core/Nullary.lean) decides entailment directly by enumerating
assignments.)

### 1. Trees as Leaf Cones and Three Single-Seed Conditions

For positive arity `n ≥ 1`, normalize each tree by swapping `⊥` and `⊤` at every path that crosses
an odd number of contravariant positions. A tree is then uniquely determined by two
extension-closed sets of paths called its **leaf cones**:

- its **`⊤`-cone**: all paths having a normalized `⊤`-labeled prefix;
- its **`⊥`-cone**: all paths having a normalized `⊥`-labeled prefix.

Moving *up* in the subtype order `Tree.Le c` simply enlarges the `⊤`-cone and shrinks the `⊥`-cone.
Think of an **atom** `(x, s, w)` as the assertion "path `w` lies in variable `x`'s cone of sign `s`"
(`+` for `⊤`, `-` for `⊥`). Every flat constraint system translates faithfully into a **unary
Horn theory** on atoms:

- `x ≤ y` copies atoms from `x` to `y` (for sign `+`) and from `y` to `x` (for sign `-`);
- `x ≤ f(a)` and `f(a) ≤ x` push or pop a single direction `i ∈ Fin n` at the front of `w`;
- `x = ⊥` and `x = ⊤` assert constant root facts or forbid opposite-sign roots;
- consistency forbids any variable from holding both signs at the same path.

Because Horn closures are built inductively from single "seeds" and colliding derivations merge by
sign duality, existential entailment between two satisfiable systems `φ` and `ψ` decomposes into
**three single-seed conditions** (`Core.Mixed.existsEntailsT_iff_conditions`,
[Core/Mixed/Horn/](DeciENSSE/Core/Mixed/Horn)):

1. **(I0) Forced atoms:** Every visible atom forced by `ψ` alone is already forced by `φ`.
2. **(U) No hidden clashes:** Starting from any single visible atom that is *live* (realizable by
   some solution of `φ`), `ψ` never derives a contradiction (a forbidden root).
3. **(II) Closure containment:** Starting from any visible atom live in `φ`, every visible atom
   derived by `ψ` already lies in that seed's closure under `φ`.

### 2. Finite Automata and Mixed-Variance Self-Events

How do we decide properties of infinite families of paths in this unary Horn theory?

Split each variable `x` into two signed copies `(x, +)` and `(x, -)`. The copy/push/pop rules form a
covariant pushdown system whose derivations along any word `w` factor through a "lowest point" and
are captured by two finite powerset automata ([Core/Automata/](DeciENSSE/Core/Automata)):

- an **upper automaton** tracking which signed variables can reach a cut by popping along prefixes
  of `w`;
- a **lower automaton** tracking which signed variables are reached by pushing along suffixes of
  `w`.

Checking satisfiability of a system and checking condition **(I0)** reduce immediately to finite
reachability on a product automaton ([Core/Mixed/Summaries/](DeciENSSE/Core/Mixed/Summaries)).

Contravariance introduces a subtle phenomenon absent in the covariant case: a **self-event**. As a
word `w` descends through contravariant edges, its sign flips, allowing a prefix of `w` to collide
with a suffix of *the same word `w`* (two cuts whose upper summaries intersect after flipping signs).
A single atom `(x, s, w)` can therefore be "dead" (unrealizable) not only by hitting a forbidden
root, but also by triggering a self-event along `w`.

### 3. Turning Failures into Automaton Holes

Conditions **(U)** and **(II)** both ask whether there is a witness that reaches a bad state in `ψ`
while dodging every blocking derivation in `φ`. This is formalized via **holes**:

- **Condition (U) as a one-word hole** ([Core/Mixed/Unit/](DeciENSSE/Core/Mixed/Unit)):
  A *structural reader* (from [DeciENSSE/Tuple/](DeciENSSE/Tuple)) is a finite automaton with safe
  states, rejected states, and an admission relation between pairs of states. A *hole* is a tuple of
  words that stay safe, end rejected, and never trigger an admitted comparison between cuts with
  matching suffixes. Condition **(U)** fails if and only if a one-word **unit reader**—tracking the
  upper summaries of `φ` and `ψ`, with self-events as admissions—has a hole.
- **Condition (II) as a two-word hole** ([Core/Mixed/Extract/](DeciENSSE/Core/Mixed/Extract)):
  Assuming (U) holds, condition **(II)** fails if and only if one of finitely many extracted
  **two-word instances** (`Core.Words.TwoWordInstance`) has a hole—a pair of words `(u, t)`
  (a safe **spine** `u` and a **target** `t`) such that:
  1. `t` reaches a rejected cut (deriving a visible atom in `ψ`),
  2. `u` and `t` share an aligned suffix satisfying a positive **head** relation (connecting the
     chosen live seed in `φ` to the derivation in `ψ`), and
  3. no admitted cross-comparison between `u` and `t`, and no self-event on `t`, occurs up to `t`'s
     first rejected cut (ensuring the derived atom escapes `φ`'s closure).

Every witness to a failure of (I0), (U), or (II) decodes directly into a concrete solution of `φ`
that cannot be extended to `ψ` ([ExtractModel.lean](DeciENSSE/Core/Mixed/Extract/ExtractModel.lean),
[Certificate.lean](DeciENSSE/Certificate.lean)).

### 4. Shortening Holes to Singly Exponential Length

Decidability comes from proving a **short-hole theorem**: whenever a hole exists, one exists within
an explicit, singly exponential length bound in the number of variables (`v` visible, `h` hidden,
`s = v + h`).

- **Shortening (U)-words via action coding**
  ([Core/Mixed/Unit/](DeciENSSE/Core/Mixed/Unit)):
  The general tuple-hole theorem (`Tuple.Holes.exists_short_hole`) bounds the shortest hole in terms
  of the reader's state count, its number of distinct **word actions** (state-to-state functions
  induced by reading a word), and its **stopped depth** (maximum number of comparable suffix lengths
  before forcing an admission).
  - *Avoiding a doubly exponential blowup:* A powerset automaton on `N` signed variables has `2^N`
    states, so naively it could have `(2^N)^(2^N)` distinct word actions. Because powerset
    transitions distribute over unions, a word's action is completely determined by where it sends
    the `N` **singletons** (plus one bit per variable for a latched flag)—leaving at most
    `2^(O(N²))` distinct **action codes**.
  - *Linear depth:* Charging distinct comparable suffix lengths to distinct signed consequent
    variables bounds the stopped depth by `2s`.
  - Together, these yield a singly exponential bound for condition **(U)**:
    `unitBound v h ≤ 2^(2^11 · (s + 1)^4)`.

- **Shortening two-word holes for (II)**
  ([Core/Words/](DeciENSSE/Core/Words) and
  [Core/Mixed/Extract/HoleBound/](DeciENSSE/Core/Mixed/Extract/HoleBound)):
  Because two-word holes require a *positive* head match, they cannot be handled directly as pure
  reader holes. Instead, the proof classifies the spine state `q = A.run u` at the end of `u` into
  two cases (`Core.Words.TwoWordInstance.three_cases`):
  - **Non-mortal spine** (`q` admits an infinite safe continuation):
    - If `q` can reach a **branching** state (two distinct safe outgoing letters), a Fine–Wilf
      periodicity argument builds a short "breaker" extension that avoids every blocking comparison
      and completes the hole.
    - Otherwise `q` is **thin**: all infinite safe continuations follow finitely many ultimately
      periodic **rays**. In the purely periodic case, a **factor-deletion pump** cuts redundant
      aligned loops from `(u, t)` while preserving the head event.
    - Both subcases produce a hole of length **polynomial** in the automaton state counts—hence
      singly exponential in `v` and `h`.
  - **Mortal spine** (every continuation from `q` eventually hits an unsafe state):
    1. Extend `(u, t)` by a common safe suffix until the spine reaches a safe **dead end** (where
       every outgoing letter is unsafe).
    2. Bound the dead-end depth linearly (`≤ 2v + 2s + 1`) by charging suffix lengths to signed
       variables.
    3. Run a **marked descent** ([Core/Words/Marked/](DeciENSSE/Core/Words/Marked)): compress both
       words jointly on a shared reverse trie from `DeciENSSE.Tuple` while carrying a *mark* that
       pins one chosen common suffix so the head match survives compression. Using singleton action
       codes again keeps the compressed hole within `|u| + |t| ≤ 2^E(v, h)` for a quartic
       polynomial `E`.

Combining (I0), (U), and (II) yields a unified singly exponential **counterexample word** (`w` for
(I0) or (U), and `u♯t` for an extracted hole) of length at most `2^(2^11 · (s + 1)^4)`—independent
of arity and variance ([Bounds.lean](DeciENSSE/Bounds.lean),
[Counterexamples.lean](DeciENSSE/Counterexamples.lean)).

### 5. Transferring to Regular Trees, Finite Trees, and Top-Free Types

Once arbitrary-tree entailment over `{⊥, f, ⊤}` is decided, three clean reductions handle the
remaining tree classes and signature:

- **Two-observation localization** ([ClassTransfer.lean](DeciENSSE/Core/Mixed/Classes/ClassTransfer.lean)):
  Whenever a solution of `φ` fails to extend to `ψ`, its failure is already witnessed by **at most
  two visible observations**, each equivalent to a finite ground bound (a finite-depth tree test).
- **Regular trees = Arbitrary trees** ([Regular.lean](DeciENSSE/Core/Mixed/Classes/Regular.lean)):
  Every satisfiable system together with finitely many ground bounds admits a regular solution, and
  regular trees can be pinned by finite graph equations. Hence regular-tree and arbitrary-tree
  entailment **always coincide** (`Core.Mixed.existsEntailsTReg_iff_existsEntailsT`).
- **Finite trees via ranked compilation and tree medians**
  ([Finite.lean](DeciENSSE/Core/Mixed/Classes/Finite.lean),
  [FinitePinning.lean](DeciENSSE/Core/Mixed/Classes/FinitePinning.lean),
  [Median.lean](DeciENSSE/Support/Median.lean)):
  Any system that has *some* finite solution and is jointly satisfiable with finitely many ground
  bounds admits a **finite** solution satisfying those bounds:
  1. Pass to signed variables and compile the ground bounds into one-sided constructor constraints
     over fresh variables—a *ranked extension* that introduces no cycle clashes.
  2. Restore sign symmetry by taking the pointwise **median** of three finite assignments. The
     median of three finite trees is still finite because beyond their maximal height, every branch
     carries only extreme leaves (`⊥` or `⊤`).
  Consequently, finite-tree entailment holds if and only if `φ` has no finite solution, or `ψ` has a
  finite solution and arbitrary-tree entailment holds
  (`Core.Mixed.existsEntailsTFin_iff_not_satFin_or`).
- **Top-free covariant types `{⊥, f}` via guards** ([TopFree.lean](DeciENSSE/TopFree.lean)):
  For a covariant constructor `f`, adding a fresh variable `g` constrained by `g ≤ f(g, …, g)` and
  `x ≤ g` forces `x` to contain no `⊤`. In every tree class, every finite collection of top-free
  trees has a common guard *inside that class* (`Ω = f(Ω, …, Ω)` for arbitrary and regular trees;
  the full finite tree `T_K` of maximal height `K` for finite trees). Adding one **visible** guard
  above all visible variables and one **hidden** guard above all hidden variables (hidden because it
  is chosen after the visible trees) reduces `{⊥, f}` entailment directly to covariant `{⊥, f, ⊤}`
  entailment in the same class (`TopFree.existsEntailsTIn_iff_gadget`).

### 6. General Type Expressions, Subsumption, and Plain Entailment

- **Flattening** ([Terms.lean](DeciENSSE/Terms.lean), [Flattening.lean](DeciENSSE/Flattening.lean)):
  Arbitrary nested type expressions (`e ≤ e'` and `e = e'`) flatten to flat constraints by naming
  every distinct non-variable subexpression with a fresh variable (visible in `φ`, hidden in `ψ`),
  preserving entailment in every tree class closed under subexpression evaluation with linear size
  overhead (at most 6 variable occurrences per input symbol).
- **Constrained-type subsumption** ([Subsumption.lean](DeciENSSE/Subsumption.lean)):
  A constrained type scheme `Scheme P T` carries constraints `constraints`, a finite typing context
  `context` over program variables `P`, and a result type `type`, using `F ⊕ B` to keep free and
  bound type variables disjoint. When `Dom Γ₁ ⊆ Dom Γ₂`, subsumption `S₁ ≤ S₂` translates directly
  to `C₂ ⊨ ∃ ā₁. (C₁ ∧ τ₁ ≤ τ₂ ∧ ⋀_{v ∈ Dom Γ₁} Γ₂(v) ≤ Γ₁(v))` (`subsumesIn_iff`); otherwise it
  reduces to unsatisfiability of `C₂` (`subsumesIn_iff_of_not_subset`).
- **Plain entailment** ([NSSE.lean](DeciENSSE/NSSE.lean), [Plain.lean](DeciENSSE/Plain.lean)):
  Plain NSSE (`φ ⊨ x ≤ y`) embeds directly as existential entailment with `h = 0` hidden variables
  and consequent `x ≤ y` (`nsse_iff_ensse`), reusing the existential deciders without a separate
  plain decision procedure.

---

## Main Formal Results and API

Import `DeciENSSE` to access the full library. All public declarations live in namespace `DeciENSSE`.

Every decider is a **computable** `@[instance_reducible] def` (not `instance`, to avoid typeclass
ambiguity across closely related propositions—install locally with `letI` or pass directly to
`@decide`). Each decider comes in **six variants**:

- **Full signature `{⊥, f, ⊤}`** (any arity `n ≥ 0`, any variance `c : Fin n → Bool`): base
  (arbitrary trees), `Reg` (regular trees), `Fin` (finite trees).
- **Top-free signature `{⊥, f}`** (any arity `n ≥ 0`, covariant `f`, top-free trees): `TopFree`,
  `TopFreeReg`, `TopFreeFin`.

Every decider `<name>` is paired with a premise-free correctness theorem `<name>_correct` of the
form `@decide _ (<name> …) = true ↔ <Semantics> …`.

| Problem family | Base decider (arbitrary, `{⊥, f, ⊤}`) | Variants (6 each) | Module |
| --- | --- | --- | --- |
| **Flat existential entailment** | `decideExistsEntails` | `…`, `…Reg`, `…Fin`, `…TopFree`, `…TopFreeReg`, `…TopFreeFin` | [Main.lean](DeciENSSE/Main.lean) |
| **Term-system existential entailment** | `decideExistsEntailsTerm` | `…`, `…Reg`, `…Fin`, `…TopFree`, `…TopFreeReg`, `…TopFreeFin` | [Flattening.lean](DeciENSSE/Flattening.lean) |
| **Constrained-type subsumption** | `decideSubsumes` | `…`, `…Reg`, `…Fin`, `…TopFree`, `…TopFreeReg`, `…TopFreeFin` | [Subsumption.lean](DeciENSSE/Subsumption.lean) |
| **Plain subtype entailment (NSSE)** | `decideEntails` | `…`, `…Reg`, `…Fin`, `…TopFree`, `…TopFreeReg`, `…TopFreeFin` | [NSSE.lean](DeciENSSE/NSSE.lean) |

In addition, [Covariant.lean](DeciENSSE/Covariant.lean) provides the specialized covariant decider
`decideExistsEntailsCovariant` (using the tighter covariant `(U)` bound), bringing the total to
**25 audited computable deciders**.

### Key Signatures

```lean
-- Flat existential entailment over {⊥, f, ⊤} (arbitrary trees)
def ExistsEntails {n k h : ℕ} (c : Fin n → Bool)
    (φ : EConstraint n k) (ψ : EConstraint n (k + h)) : Prop :=
  ∀ ρ, ESat c ρ φ → ∃ σ : V h → Tree n, ESat c (join ρ σ) ψ

def decideExistsEntails {n k h : ℕ} (c : Fin n → Bool)
    (φ : EConstraint n k) (ψ : EConstraint n (k + h)) :
    Decidable (ExistsEntails c φ ψ)

-- Nested type expressions over finite variable types X (visible) and Z (hidden)
def decideExistsEntailsTerm {n : ℕ} {X Z : Type*}
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (c : Fin n → Bool) (φ : TermSystem n X) (ψ : TermSystem n (X ⊕ Z)) :
    Decidable (ExistsEntailsTerm c φ ψ)

-- Semantic subsumption of constrained type schemes (free variables F, bound B₁, B₂)
def decideSubsumes {n : ℕ} {P F B₁ B₂ : Type*} [DecidableEq P]
    [Fintype F] [DecidableEq F] [Fintype B₁] [DecidableEq B₁]
    [Fintype B₂] [DecidableEq B₂]
    (c : Fin n → Bool) (S₁ : Scheme P (Term n (F ⊕ B₁)))
    (S₂ : Scheme P (Term n (F ⊕ B₂))) :
    Decidable (Subsumes c S₁ S₂)

-- Plain subtype entailment (zero hidden variables)
def decideEntails {n k : ℕ} (c : Fin n → Bool)
    (φ : PlainConstraint n k) (x y : V k) :
    Decidable (Entails c φ x y)
```

<details>
<summary>Full list of all 24 public deciders, semantic predicates, and correctness theorems</summary>

| Decider | Semantics | Correctness theorem | Module |
| --- | --- | --- | --- |
| `decideExistsEntails` | `ExistsEntails c φ ψ` | `decideExistsEntails_correct` | [Main](DeciENSSE/Main.lean) |
| `decideExistsEntailsReg` | `ExistsEntailsReg c φ ψ` | `decideExistsEntailsReg_correct` | [Main](DeciENSSE/Main.lean) |
| `decideExistsEntailsFin` | `ExistsEntailsFin c φ ψ` | `decideExistsEntailsFin_correct` | [Main](DeciENSSE/Main.lean) |
| `decideExistsEntailsTopFree` | `ExistsEntailsTopFree φ ψ` | `decideExistsEntailsTopFree_correct` | [Main](DeciENSSE/Main.lean) |
| `decideExistsEntailsTopFreeReg` | `ExistsEntailsTopFreeReg φ ψ` | `decideExistsEntailsTopFreeReg_correct` | [Main](DeciENSSE/Main.lean) |
| `decideExistsEntailsTopFreeFin` | `ExistsEntailsTopFreeFin φ ψ` | `decideExistsEntailsTopFreeFin_correct` | [Main](DeciENSSE/Main.lean) |
| `decideExistsEntailsTerm` | `ExistsEntailsTerm c φ ψ` | `decideExistsEntailsTerm_correct` | [Flattening](DeciENSSE/Flattening.lean) |
| `decideExistsEntailsTermReg` | `ExistsEntailsTermReg c φ ψ` | `decideExistsEntailsTermReg_correct` | [Flattening](DeciENSSE/Flattening.lean) |
| `decideExistsEntailsTermFin` | `ExistsEntailsTermFin c φ ψ` | `decideExistsEntailsTermFin_correct` | [Flattening](DeciENSSE/Flattening.lean) |
| `decideExistsEntailsTermTopFree` | `ExistsEntailsTermTopFree φ ψ` | `decideExistsEntailsTermTopFree_correct` | [Flattening](DeciENSSE/Flattening.lean) |
| `decideExistsEntailsTermTopFreeReg` | `ExistsEntailsTermTopFreeReg φ ψ` | `decideExistsEntailsTermTopFreeReg_correct` | [Flattening](DeciENSSE/Flattening.lean) |
| `decideExistsEntailsTermTopFreeFin` | `ExistsEntailsTermTopFreeFin φ ψ` | `decideExistsEntailsTermTopFreeFin_correct` | [Flattening](DeciENSSE/Flattening.lean) |
| `decideSubsumes` | `Subsumes c S₁ S₂` | `decideSubsumes_correct` | [Subsumption](DeciENSSE/Subsumption.lean) |
| `decideSubsumesReg` | `SubsumesReg c S₁ S₂` | `decideSubsumesReg_correct` | [Subsumption](DeciENSSE/Subsumption.lean) |
| `decideSubsumesFin` | `SubsumesFin c S₁ S₂` | `decideSubsumesFin_correct` | [Subsumption](DeciENSSE/Subsumption.lean) |
| `decideSubsumesTopFree` | `SubsumesTopFree S₁ S₂` | `decideSubsumesTopFree_correct` | [Subsumption](DeciENSSE/Subsumption.lean) |
| `decideSubsumesTopFreeReg` | `SubsumesTopFreeReg S₁ S₂` | `decideSubsumesTopFreeReg_correct` | [Subsumption](DeciENSSE/Subsumption.lean) |
| `decideSubsumesTopFreeFin` | `SubsumesTopFreeFin S₁ S₂` | `decideSubsumesTopFreeFin_correct` | [Subsumption](DeciENSSE/Subsumption.lean) |
| `decideEntails` | `Entails c φ x y` | `decideEntails_correct` | [NSSE](DeciENSSE/NSSE.lean) |
| `decideEntailsReg` | `EntailsReg c φ x y` | `decideEntailsReg_correct` | [NSSE](DeciENSSE/NSSE.lean) |
| `decideEntailsFin` | `EntailsFin c φ x y` | `decideEntailsFin_correct` | [NSSE](DeciENSSE/NSSE.lean) |
| `decideEntailsTopFree` | `EntailsTopFree φ x y` | `decideEntailsTopFree_correct` | [NSSE](DeciENSSE/NSSE.lean) |
| `decideEntailsTopFreeReg` | `EntailsTopFreeReg φ x y` | `decideEntailsTopFreeReg_correct` | [NSSE](DeciENSSE/NSSE.lean) |
| `decideEntailsTopFreeFin` | `EntailsTopFreeFin φ x y` | `decideEntailsTopFreeFin_correct` | [NSSE](DeciENSSE/NSSE.lean) |

</details>

---

## Witness Bounds, Complexity, and Scope

### Proved Bounds in Lean

Let `v` be the number of visible variables, `h` the number of hidden variables, and `s = v + h`.
Every bound below depends **only on variable counts**, independently of constructor arity and
variance:

| Witness | Upper bound proved in Lean | Main theorem |
| --- | --- | --- |
| **Condition (I0)** | `< 2^(2v + 2s + 2)` | `Bounds.not_condI0_iff_short` |
| **Condition (U)** (general) | `≤ unitBound v h ≤ 2^(2^11 · (s + 1)^4)` | `Core.Mixed.not_condU_iff_short`, `unitBound_le_quartic` |
| **Condition (U)** (covariant) | `< 2^(4v + 2h + 1)` | `not_condU_iff_short_covariant` |
| **Extracted two-word hole** | `\|u\| + \|t\| ≤ 2^E(v, h)` (quartic `E`) | `Core.Mixed.exists_short_extracted_hole` |
| **Unified counterexample word (`{⊥, f, ⊤}`)** | `≤ 2^(2^11 · (s + 1)^4)` | `exists_short_counterexampleWord` |
| **Unified counterexample word (`{⊥, f}`)** | `≤ 2^(2^11 · (s + 3)^4)` (two guards) | `exists_short_counterexampleWord_gadget` |
| **Covariant counterexample word** | `≤ 2^E(v, h) + 1` | `exists_short_counterexampleWord_covariant` |

Here `E(v, h) = 1 + (2m² + 2l² + 7m + 6l + 10)(m + l + 2)²` with `m = 2v` and `l = 2s`
(`Core.Mixed.extractedHoleExponent`), and a counterexample word for an extracted hole `u♯t` includes
the separator in its length.

### Complexity (Not Mechanized)

- **Upper bound (NEXPTIME for non-entailment):** Satisfiability in each tree class is decidable in
  polynomial time, and each counterexample word can be verified in time polynomial in its length and
  the constraint sizes by propagating signed-variable summaries along the word. The singly
  exponential witness bounds therefore place non-entailment in **NEXPTIME** (so entailment is in
  **coNEXPTIME**).
- **Lower bound (coNEXPTIME-hardness for fixed arity `n ≥ 2`):** Plain entailment (`h = 0`) is
  already coNEXPTIME-hard for every fixed arity `n ≥ 2` and every variance (via the torus-tiling
  reduction of [deci-nsse](https://github.com/noti0na1/deci-nsse)). Existential entailment over
  `{⊥, f, ⊤}` is therefore expected to be **coNEXPTIME-complete** for every fixed `n ≥ 2` (and in
  **P** for `n = 0`; the complexity for `n = 1` remains open).
- **Exponentially long shortest witnesses:** Via `plainQuery_certificate_length_iff`, the
  exponential family of deci-nsse yields existential certificates of length `4(k + 1)2^k + 1` on
  `9k + 31` variables.

### Scope and Practicality

- **Decidability in principle.** Every decider is a computable definition with compiled IR executing
  bounded finite searches; classical axioms appear only in the soundness, completeness, and bound
  proofs. Because the search bounds are singly exponential with large quartic exponents, the
  deciders establish decidability rather than providing a fast practical solver (and they return a
  Boolean without outputting a countermodel). Kernel evaluation is demonstrated at arity zero in
  [Examples/Public.lean](DeciENSSE/Examples/Public.lean).
- **Out of scope.** Multiple constructors, disjunctive consequents, and `{⊥, f}` with contravariant
  arguments are not covered by this repository.

---

## Building and Checking

Install [elan](https://github.com/leanprover/elan) (the Lean version manager), then run:

```sh
lake exe cache get
lake build
```

The project pins Lean and Mathlib to **v4.36.0** ([lean-toolchain](lean-toolchain),
[lakefile.toml](lakefile.toml)). `lake exe cache get` downloads precompiled Mathlib `.olean` files,
and `lake build` compiles the entire `DeciENSSE` library—including
[Audit.lean](DeciENSSE/Audit.lean), which automatically fails the build if:

- any audited public theorem, decider, or predicate depends on an axiom outside Lean's standard
  three (`propext`, `Classical.choice`, `Quot.sound`), or
- any of the 25 public deciders is `noncomputable` or lacks compiled IR.

<details>
<summary>Inspect axioms manually with <code>#print axioms</code></summary>

Save the following as `Check.lean` and run `lake env lean Check.lean`:

```lean
import DeciENSSE

#print axioms DeciENSSE.decideExistsEntails_correct
#print axioms DeciENSSE.decideExistsEntailsReg_correct
#print axioms DeciENSSE.decideExistsEntailsFin_correct
#print axioms DeciENSSE.decideExistsEntailsTopFree_correct
#print axioms DeciENSSE.decideExistsEntailsTopFreeReg_correct
#print axioms DeciENSSE.decideExistsEntailsTopFreeFin_correct
#print axioms DeciENSSE.decideExistsEntailsTerm_correct
#print axioms DeciENSSE.decideExistsEntailsTermReg_correct
#print axioms DeciENSSE.decideExistsEntailsTermFin_correct
#print axioms DeciENSSE.decideExistsEntailsTermTopFree_correct
#print axioms DeciENSSE.decideExistsEntailsTermTopFreeReg_correct
#print axioms DeciENSSE.decideExistsEntailsTermTopFreeFin_correct
#print axioms DeciENSSE.decideSubsumes_correct
#print axioms DeciENSSE.decideSubsumesReg_correct
#print axioms DeciENSSE.decideSubsumesFin_correct
#print axioms DeciENSSE.decideSubsumesTopFree_correct
#print axioms DeciENSSE.decideSubsumesTopFreeReg_correct
#print axioms DeciENSSE.decideSubsumesTopFreeFin_correct
#print axioms DeciENSSE.decideEntails_correct
#print axioms DeciENSSE.decideEntailsReg_correct
#print axioms DeciENSSE.decideEntailsFin_correct
#print axioms DeciENSSE.decideEntailsTopFree_correct
#print axioms DeciENSSE.decideEntailsTopFreeReg_correct
#print axioms DeciENSSE.decideEntailsTopFreeFin_correct
#print axioms DeciENSSE.decideExistsEntailsCovariant_correct
```

</details>

---

## Repository Layout

The library `DeciENSSE` contains **138 Lean files (~30,600 lines total)**: 87 core and public
modules (~19,920 lines), 13 example modules (~4,160 lines), and 38 verbatim-copied modules in
`DeciENSSE/Tuple/` (~6,520 lines).

| Layer / Path | Contents |
| --- | --- |
| **Public API** ([Semantics](DeciENSSE/Semantics.lean), [Main](DeciENSSE/Main.lean), [Terms](DeciENSSE/Terms.lean), [Flattening](DeciENSSE/Flattening.lean), [Subsumption](DeciENSSE/Subsumption.lean), [NSSE](DeciENSSE/NSSE.lean), [Plain](DeciENSSE/Plain.lean), [PlainQuery](DeciENSSE/PlainQuery.lean)) | Public syntax and semantics, flat/term/subsumption/plain deciders, flattening, and plain entailment reductions |
| **Classes, Guards & Certificates** ([TreeClass](DeciENSSE/TreeClass.lean), [TopFree](DeciENSSE/TopFree.lean), [Bounds](DeciENSSE/Bounds.lean), [Certificate](DeciENSSE/Certificate.lean), [Counterexamples](DeciENSSE/Counterexamples.lean), [Covariant](DeciENSSE/Covariant.lean)) | Three tree classes, `{⊥, f}` top-freeness guards, explicit variable-count bounds, counterexample words, and covariant specialization |
| **Trees & Support** ([Trees/](DeciENSSE/Trees), [Support/](DeciENSSE/Support)) | Tree semantics, variance order and normalization, finite/regular trees, tree medians, and arity-zero helpers |
| **Core Automata & Full Syntax** ([Core/Main](DeciENSSE/Core/Main.lean), [Core/Nullary](DeciENSSE/Core/Nullary.lean), [Core/Automata/](DeciENSSE/Core/Automata), [Core/Full/](DeciENSSE/Core/Full)) | Core arity dispatch, upper/lower powerset automata, signed translation, ground bounds, ranked extensions, and covariant finite pinning |
| **Mixed-Variance Horn & Summaries** ([Core/Mixed/Horn/](DeciENSSE/Core/Mixed/Horn), [Core/Mixed/Summaries/](DeciENSSE/Core/Mixed/Summaries)) | Leaf cones, unary Horn duality, conditions (I0)/(U)/(II), self-events, satisfiability, and (I0) decision procedure |
| **Condition (U)** ([Core/Mixed/Unit/](DeciENSSE/Core/Mixed/Unit)) | Unit reader, unit holes, singleton action codes, stopped depth `2s`, and short (U)-word bound |
| **Condition (II) & Extraction** ([Core/Mixed/Extract/](DeciENSSE/Core/Mixed/Extract)) | Extracted two-word instances, countermodel decoding, dead-end depth and action bounds, and arbitrary-tree decider |
| **Class Transfer** ([Core/Mixed/Classes/](DeciENSSE/Core/Mixed/Classes)) | Two-observation transfer, regular graph pinning, sign-symmetric finite satisfiability, and median-based finite pinning |
| **Two-Word Holes & Marked Descent** ([Core/Words/](DeciENSSE/Core/Words), [Core/Words/Marked/](DeciENSSE/Core/Words/Marked)) | Deterministic automata, streams/rays, Fine–Wilf breakers, factor-deletion pump, three cases, and marked trie descent |
| **Tuple Hole Library** ([Tuple/](DeciENSSE/Tuple)) | Verbatim copy of [deci-sigma1](https://github.com/noti0na1/deci-sigma1)'s structural-reader and shared-reverse-trie hole theory |
| **Audit & Examples** ([Audit](DeciENSSE/Audit.lean), [Examples/](DeciENSSE/Examples)) | Automatic axiom and computability audit; 13 worked example suites covering every layer (never imported by library modules) |

---

## Relation to Previous Work

- **Plain non-structural subtype entailment** was posed as an open problem by Rehof (1996,
  [TLCA problem 16](https://tlca.di.unito.it/opltlca/opltlcasu23.html)) and decided for one
  constructor of any arity and variance in [deci-nsse](https://github.com/noti0na1/deci-nsse).
- **Subsumption of constrained types** over regular trees with `{⊥, →, ⊤}` was defined by Trifonov
  and Smith (1996), who left decidability open and gave a sound approximation. Subsequent work noted
  that no complete algorithm was known (Fähndrich and Aiken 1996), conjectured possible
  undecidability (Su 2002), and highlighted the problem as a prominent open question (Priesnitz
  2004).
- **Undecidable first-order theory:** Su, Aiken, Niehren, Priesnitz, and Treinen (2002) proved that
  the full first-order theory of non-structural subtyping is undecidable already over `{⊥, f}` with
  binary covariant `f` in all three tree classes (using six quantifier blocks, disjunctions, and
  negation). Existential entailment restricts to a single `∀∃` alternation with conjunctions on both
  sides.
- **Related domains:** Over feature trees, existential entailment is PSPACE-complete (Müller,
  Niehren, and Treinen 1998, 2001), relying on the availability of fresh features absent at fixed
  finite arity. Flanagan and Felleisen (1999) decide restricted entailment over a set-based domain
  of complete infinite trees with total selectors, which does not apply to partial non-structural
  trees.

**Building on deci-nsse and deci-sigma1.** The tree definitions, subtype order, and plain syntax
descend from [deci-nsse](https://github.com/noti0na1/deci-nsse). The `DeciENSSE.Tuple` sublibrary is
copied verbatim from [deci-sigma1](https://github.com/noti0na1/deci-sigma1) (commit `908a3dd`,
namespace renamed), providing structural readers, stopping/periodic rays, shared reverse tries, and
the general hole-length bound `exists_short_hole` used for condition (U). New machinery developed in
`DeciENSSE` includes the leaf-cone Horn characterization, mixed-variance self-events, two-word holes
with their factor-deletion pump, marked descent preserving a chosen aligned suffix, and
signed-variable action/depth bounds.

---

## Paper and License

- **Paper:** [*Existential Subtype Entailment Is Decidable for Non-Structural Subtyping*](paper/main.pdf)
  (LaTeX sources in [paper/](paper), buildable with `make` in that directory). The paper gives a
  self-contained exposition for a binary covariant constructor over `{⊥, f, ⊤}`, summarizes the
  general results formalized here, proves the complexity results on paper, and includes an appendix
  mapping results to the Lean declarations in this repository.
- **License:** Apache License 2.0; see [LICENSE](LICENSE).
