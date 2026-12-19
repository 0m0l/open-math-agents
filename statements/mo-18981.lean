import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Order.Disjointed

/-!
An unordered gauge construction for Fourier transforms of continuous
compactly supported functions on a locally compact abelian group. A gauge
assigns an arbitrary open neighborhood to each tag. Cells can be any
measurable subsets of these neighborhoods, but have to contain their
tags. Use the Haar volumes of the cells as weights. No order or metric
on the group is needed. The transform can be defined solely by the
finite-sum approximation below on any compact containing the support.
We show that arbitrarily fine partitions exist and that the usual
Fourier integral has the stated gauge limit property. The construction
does not assert conditional convergence outside L¹.
-/

namespace OMA.S_mo_18981
open MeasureTheory Set Function

def Fine {G : Type} [MeasurableSpace G] {n : ℕ}
    (K : Set G) (d : G → Set G) (x : Fin n → G) (B : Fin n → Set G) : Prop :=
  (∀ i, MeasurableSet (B i)) ∧ Pairwise (Disjoint on B) ∧ (⋃ i, B i) = K ∧
  ∀ i, x i ∈ B i ∧ B i ⊆ d (x i)

theorem main :
    ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
      [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [Measure.IsAddHaarMeasure μ] (K : Set G), IsCompact K →
    (∀ d : G → Set G, (∀ x, IsOpen (d x) ∧ x ∈ d x) →
      ∃ (n : ℕ) (x : Fin n → G) (B : Fin n → Set G), Fine K d x B) ∧
    ∀ f χ : G → ℂ, Continuous f → (∀ y, y ∉ K → f y = 0) →
      Continuous χ → χ 0 = 1 → (∀ y z, χ (y+z) = χ y * χ z) → (∀ y, ‖χ y‖ = 1) →
    ∀ ε : ℝ, 0 < ε → ∃ d : G → Set G, (∀ y, IsOpen (d y) ∧ y ∈ d y) ∧
      ∀ (n : ℕ) (x : Fin n → G) (B : Fin n → Set G), Fine K d x B →
        ‖(∑ i, μ.real (B i) • (f (x i) * star (χ (x i)))) -
          ∫ y, f y * star (χ y) ∂μ‖ < ε := by
  sorry

end OMA.S_mo_18981
