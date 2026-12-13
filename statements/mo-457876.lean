import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# What are the refinements in Christ's method of refinements?

Source: https://mathoverflow.net/questions/457876
Question by K Hughes (CC BY-SA).
Credit: @yuanli19960805

The refinements are the successive restrictions to large subsets with lower
bounds on fiber sizes. In Christ (1998), see the proof of Lemma 1, §2.2,
equation (2.3). The refined band structure of §4.6 is a subsequent grouping
of parameters. Tao and Wright (arXiv:math/0108137, §§6, 8) define refinement
by containment and comparable measure. Bennett, Carbery and Wright (2005,
doi:10.4310/MRL.2005.v12.n4.a1, p. 445) explicitly call this “a method
of refinements due to Christ”. These are early uses of the terminology.

Here is a quantitative, two-sided version for any measurable curve. The
refinement takes place in the incidence set of pairs (x,t). Taking a,b to
be a quarter of the two original average fiber sizes loses at most half its
measure. The resulting pointwise bounds allow arbitrarily many alternating
parameter choices, with no curvature condition. The pair of resulting sets
is maximal among all pairs satisfying both bounds.
-/

namespace OMA.S_mo_457876

open MeasureTheory Set
open scoped ENNReal

variable {X T : Type*} [MeasurableSpace X] [MeasurableSpace T] [AddCommGroup X]

def edges (γ : T → X) (E F : Set X) : Set (X × T) :=
  {p | p.1 ∈ E ∧ p.1 + γ p.2 ∈ F}

noncomputable def mass (μ : Measure X) (ν : Measure T) (γ : T → X) (E F : Set X) :
    ℝ≥0∞ := (μ.prod ν) (edges γ E F)

noncomputable def degree (ν : Measure T) (γ : T → X) (F : Set X) (x : X) : ℝ≥0∞ :=
  ν {t | x + γ t ∈ F}

theorem main : ∀ [MeasurableAdd₂ X] [MeasurableNeg X]
    (μ : Measure X) [SFinite μ] [μ.IsAddRightInvariant]
    (ν : Measure T) [IsFiniteMeasure ν] (γ : T → X) (hγ : Measurable γ)
    (E F : Set X) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (he : μ E ≠ ∞) (hf : μ F ≠ ∞) (a b : ℝ≥0∞)
    (budget : a * μ E + b * μ F < mass μ ν γ E F),
    mass μ ν γ E F = mass μ ν (-γ) F E ∧
    ∃ A B : Set X, MeasurableSet A ∧ MeasurableSet B ∧ A ⊆ E ∧ B ⊆ F ∧
      μ A ≠ ∞ ∧ μ B ≠ ∞ ∧ 0 < mass μ ν γ A B ∧ mass μ ν γ E F ≤ mass μ ν γ A B + (a * μ E + b * μ F) ∧
      (∀ x ∈ A, a ≤ degree ν γ B x) ∧ (∀ y ∈ B, b ≤ degree ν (-γ) A y) ∧
      ∀ U V : Set X, U ⊆ E → V ⊆ F →
        (∀ x ∈ U, a ≤ degree ν γ V x) → (∀ y ∈ V, b ≤ degree ν (-γ) U y) →
        U ⊆ A ∧ V ⊆ B := by
  sorry

end OMA.S_mo_457876
