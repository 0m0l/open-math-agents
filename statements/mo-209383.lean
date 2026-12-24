import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Treeing uncountable equivalence relations
Source: https://mathoverflow.net/questions/209383/equivalence-relations-that-are-both-not-treeable-and-amenable
Credit: @Cameron-Lyons

In the comments the asker explicitly includes Borel reductions to
hyperfinite equivalence relations, and refers to Hjorth's definition
of treeability. There is an important distinction between treeing
on an invariant conull set and treeing everywhere.

The measured conclusion below holds even for hypersmooth relations:
increasing unions of smooth equivalence relations. Each level is
given by equality of a Borel real-valued code. This includes the
pullback of a hyperfinite relation, since each finite Borel level
is smooth. The proof includes that fact. For measured amenability in the setting of Connes,
Feldman and Weiss one first uses their theorem on a transversal.

For the global conclusion there is a counterexample even for a
continuous reduction to equality on Baire space, which is itself
hyperfinite. The obstruction is independent of which probability
measure the space carries. Graphs may have uncountable degree.
-/

namespace OMA.S_mo_209383

open Function Filter Set MeasureTheory SimpleGraph
open scoped Classical Topology ENNReal

noncomputable section

def TreeableOn {X : Type} [MeasurableSpace X] (E : X → X → Prop) (C : Set X) :=
  ∃ G : SimpleGraph X,
    MeasurableSet {z : X × X | G.Adj z.1 z.2} ∧ G.IsAcyclic ∧
    (∀ x y, G.Adj x y → x ∈ C) ∧
    ∀ x ∈ C, ∀ y ∈ C, G.Reachable x y ↔ E x y

def Hypersmooth {X : Type} [MeasurableSpace X] (E : X → X → Prop) :=
  ∃ c : ℕ → X → ℝ, (∀ n, Measurable (c n)) ∧
    (∀ n x y, c n x = c n y → c (n+1) x = c (n+1) y) ∧
    ∀ x y, E x y ↔ ∃ n, c n x = c n y

def HyperfiniteReduction {X : Type} [MeasurableSpace X] (E : X → X → Prop) :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
      (p : X → Y) (R : ℕ → Y → Y → Prop),
    Measurable p ∧ (∀ n, Equivalence (R n)) ∧
    (∀ n, MeasurableSet {z : Y × Y | R n z.1 z.2}) ∧
    (∀ n x, {y | R n x y}.Finite) ∧ (∀ n x y, R n x y → R (n+1) x y) ∧
    ∀ x y, E x y ↔ ∃ n, R n (p x) (p y)

abbrev Baire := ℕ → ℕ

theorem main :
    (∀ (X : Type) [MeasurableSpace X] [StandardBorelSpace X]
        (μ : Measure X) [IsProbabilityMeasure μ] (E : X → X → Prop),
      (Hypersmooth E ∨ HyperfiniteReduction E) → ∃ C : Set X, MeasurableSet C ∧ (∀ᵐ x ∂μ, x ∈ C) ∧
        (∀ x ∈ C, ∀ y, E x y → y ∈ C) ∧ TreeableOn E C) ∧
    (∃ f : Baire → Baire, Continuous f ∧ ¬ MeasurableSet (range f) ∧
      HyperfiniteReduction (fun x y => f x = f y) ∧
      ¬ TreeableOn (fun x y => f x = f y) univ) := by
  sorry

end

end OMA.S_mo_209383
