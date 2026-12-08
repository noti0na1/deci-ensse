import DeciENSSE.Audit
import DeciENSSE.Bounds
import DeciENSSE.Certificate
import DeciENSSE.Core.Automata.Moves
import DeciENSSE.Core.Automata.Powerset
import DeciENSSE.Core.Automata.Saturation
import DeciENSSE.Core.Basic
import DeciENSSE.Core.Full.AC
import DeciENSSE.Core.Full.ACPins
import DeciENSSE.Core.Full.Basic
import DeciENSSE.Core.Full.Closure
import DeciENSSE.Core.Full.FiniteSat
import DeciENSSE.Core.Full.GroundBounds
import DeciENSSE.Core.Full.Observations
import DeciENSSE.Core.Full.Pinning
import DeciENSSE.Core.Full.RankedExtension
import DeciENSSE.Core.Full.Shape
import DeciENSSE.Core.Full.TopGraphs
import DeciENSSE.Core.Main
import DeciENSSE.Core.Mixed.Classes.ClassTransfer
import DeciENSSE.Core.Mixed.Classes.Finite
import DeciENSSE.Core.Mixed.Classes.FinitePinning
import DeciENSSE.Core.Mixed.Classes.FinitePinningSigned
import DeciENSSE.Core.Mixed.Classes.Regular
import DeciENSSE.Core.Mixed.Classes.SignSelection
import DeciENSSE.Core.Mixed.Extract.Decide
import DeciENSSE.Core.Mixed.Extract.Extract
import DeciENSSE.Core.Mixed.Extract.ExtractModel
import DeciENSSE.Core.Mixed.Extract.HoleBound
import DeciENSSE.Core.Mixed.Extract.HoleBound.Depth
import DeciENSSE.Core.Mixed.Extract.HoleBound.ExtractedDepth
import DeciENSSE.Core.Mixed.Extract.HoleBound.Monitor
import DeciENSSE.Core.Mixed.Extract.HoleBound.Transfer
import DeciENSSE.Core.Mixed.Horn.Conditions
import DeciENSSE.Core.Mixed.Horn.Duality
import DeciENSSE.Core.Mixed.Horn.Leaf
import DeciENSSE.Core.Mixed.Horn.LeafHorn
import DeciENSSE.Core.Mixed.Summaries.CondI0
import DeciENSSE.Core.Mixed.Summaries.Membership
import DeciENSSE.Core.Mixed.Summaries.Sat
import DeciENSSE.Core.Mixed.Summaries.Signed
import DeciENSSE.Core.Mixed.Unit.UnitAction
import DeciENSSE.Core.Mixed.Unit.UnitBound
import DeciENSSE.Core.Mixed.Unit.UnitDepth
import DeciENSSE.Core.Mixed.Unit.UnitHole
import DeciENSSE.Core.Mixed.Unit.UnitReader
import DeciENSSE.Core.Nullary
import DeciENSSE.Core.Words.Bound
import DeciENSSE.Core.Words.Deletion
import DeciENSSE.Core.Words.LDFA
import DeciENSSE.Core.Words.Marked.Descent
import DeciENSSE.Core.Words.Marked.Dictionary
import DeciENSSE.Core.Words.Marked.Extension
import DeciENSSE.Core.Words.Marked.Marks
import DeciENSSE.Core.Words.Marked.Refinement
import DeciENSSE.Core.Words.NonMortal
import DeciENSSE.Core.Words.NonMortalBound
import DeciENSSE.Core.Words.NonMortalLasso
import DeciENSSE.Core.Words.Periodic
import DeciENSSE.Core.Words.Pump
import DeciENSSE.Core.Words.Streams
import DeciENSSE.Core.Words.ThreeCases
import DeciENSSE.Core.Words.TwoWordInstance
import DeciENSSE.Counterexamples
import DeciENSSE.Covariant
import DeciENSSE.Examples.Classes
import DeciENSSE.Examples.Extract
import DeciENSSE.Examples.FiniteTests
import DeciENSSE.Examples.Fixtures
import DeciENSSE.Examples.Full
import DeciENSSE.Examples.Horn
import DeciENSSE.Examples.Public
import DeciENSSE.Examples.Self
import DeciENSSE.Examples.ShiftClosure
import DeciENSSE.Examples.Subsumption
import DeciENSSE.Examples.Summaries
import DeciENSSE.Examples.Unit
import DeciENSSE.Examples.Words
import DeciENSSE.Flattening
import DeciENSSE.Main
import DeciENSSE.NSSE
import DeciENSSE.NSSE.Basic
import DeciENSSE.Plain
import DeciENSSE.PlainQuery
import DeciENSSE.Semantics
import DeciENSSE.Subsumption
import DeciENSSE.Support.Median
import DeciENSSE.Support.Nullary
import DeciENSSE.Terms
import DeciENSSE.TopFree
import DeciENSSE.TreeClass
import DeciENSSE.Trees.Characterization
import DeciENSSE.Trees.Finite
import DeciENSSE.Trees.Normalization
import DeciENSSE.Trees.Order
import DeciENSSE.Trees.Regular
import DeciENSSE.Trees.Safety
import DeciENSSE.Trees.Sym
import DeciENSSE.Trees.Tree
import DeciENSSE.Tuple.Arithmetic.DifferenceConstraints
import DeciENSSE.Tuple.Arithmetic.PowersOfTwo
import DeciENSSE.Tuple.Automata.Basic
import DeciENSSE.Tuple.Holes.BufferedSafety
import DeciENSSE.Tuple.Holes.BufferedWords
import DeciENSSE.Tuple.Holes.ExponentialBound
import DeciENSSE.Tuple.Holes.FreeWindow
import DeciENSSE.Tuple.Holes.JointExtension
import DeciENSSE.Tuple.Holes.LoopRepetition
import DeciENSSE.Tuple.Holes.MarkedWords
import DeciENSSE.Tuple.Holes.PeriodLoop
import DeciENSSE.Tuple.Holes.PeriodicFamily
import DeciENSSE.Tuple.Holes.RayMerges
import DeciENSSE.Tuple.Holes.RayRun
import DeciENSSE.Tuple.Holes.Shortening
import DeciENSSE.Tuple.Holes.StemReplacement
import DeciENSSE.Tuple.Holes.StoppedDepth
import DeciENSSE.Tuple.Holes.Stopping
import DeciENSSE.Tuple.Holes.SuffixDictionary
import DeciENSSE.Tuple.Holes.SuffixMonitor
import DeciENSSE.Tuple.Holes.Trie.Blocks
import DeciENSSE.Tuple.Holes.Trie.Depth
import DeciENSSE.Tuple.Holes.Trie.Derived
import DeciENSSE.Tuple.Holes.Trie.Descent
import DeciENSSE.Tuple.Holes.Trie.Dictionary
import DeciENSSE.Tuple.Holes.Trie.Expansion
import DeciENSSE.Tuple.Holes.Trie.Junctions
import DeciENSSE.Tuple.Holes.Trie.Markers
import DeciENSSE.Tuple.Holes.Trie.Parsing
import DeciENSSE.Tuple.Holes.Trie.Paths
import DeciENSSE.Tuple.Holes.Trie.Reader
import DeciENSSE.Tuple.Holes.Trie.Refinement
import DeciENSSE.Tuple.Holes.Trie.Renaming
import DeciENSSE.Tuple.Holes.Trie.Size
import DeciENSSE.Tuple.Holes.Truncation
import DeciENSSE.Tuple.Readers.Basic
import DeciENSSE.Tuple.Words.Basic
import DeciENSSE.Tuple.Words.Powers

/-! # Existential non-structural subtype entailment

Computable decision procedures for existential non-structural subtype entailment `φ ⊨ ∃ z̄. ψ`
over a single constructor of arbitrary finite arity, interpreted over arbitrary, regular, and
finite trees: both for the full signature `{⊥, f, ⊤}` with arbitrary variance and for the
top-free signature `{⊥, f}` with a covariant constructor.

Plain subtype entailment `φ ⊨ x ≤ y` follows as the zero-hidden-variable instance
(`DeciENSSE.NSSE`). Constraints between arbitrary type expressions reduce to flat systems by
flattening (`DeciENSSE.Terms`, `DeciENSSE.Flattening`), making subsumption of constrained type
schemes decidable (`DeciENSSE.Subsumption`). Failing entailments admit singly exponential
counterexample words and countermodels (`DeciENSSE.Counterexamples`). Trees, variance orders,
and regular and finite trees live in `DeciENSSE.Trees`, and the four-literal syntax of plain
entailment lives in `DeciENSSE.NSSE.Basic`.

## Main declarations

- `DeciENSSE.decideExistsEntails`, `DeciENSSE.decideExistsEntailsTopFree`, and their regular and
  finite variants, with `_correct` theorems (`DeciENSSE.Main`).
- `DeciENSSE.decideExistsEntailsTerm` and `DeciENSSE.decideSubsumes`, with their variants
  (`DeciENSSE.Flattening`, `DeciENSSE.Subsumption`).
- `DeciENSSE.decideEntails` and its variants for plain subtype entailment (`DeciENSSE.NSSE`).
- `DeciENSSE.exists_short_counterexampleWord`: short counterexample words and countermodels
  (`DeciENSSE.Counterexamples`).
-/
