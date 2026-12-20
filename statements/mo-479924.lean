import Mathlib

/-!
# Cohomology class given by a measure
Source: https://mathoverflow.net/questions/479924
Source question by Nandor (2024), CC BY-SA 4.0. Lean formalization: @Aryan-Poonacha.
The displayed real coefficients carry the pullback action in ordinary group cohomology.
We formalize the explicit generation question with real coefficients as displayed in the source.
Writing the positive continuous density as exp u, generation means every real 1-cocycle
is a scalar multiple of u modulo coboundaries. The remaining questions ask for interpretation
and a basis and do not specify further propositions.
-/
namespace OMA.S_mo_479924

open MeasureTheory

theorem main :
    ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        [T2Space G] [LocallyCompactSpace G] (H : Subgroup G),
      IsClosed (H : Set G) →
      let X := G ⧸ H
      letI : MeasurableSpace X := borel X
      letI : BorelSpace X := ⟨rfl⟩
      let cocycle := fun z : G → C(X, ℝ) =>
        ∀ (g h : G) (x : X), z (g * h) x = z g x + z h (g⁻¹ • x)
      ∀ (m : Measure X), IsProbabilityMeasure m → m.Regular →
        ∀ (u : G → C(X, ℝ)),
          (∀ g : G, Measure.map (fun x : X => g • x) m =
            m.withDensity (fun x : X => ENNReal.ofReal (Real.exp (u g x)))) →
          cocycle u →
          ∀ (z : G → C(X, ℝ)), cocycle z →
            ∃ (a : ℝ) (b : C(X, ℝ)), ∀ (g : G) (x : X),
              z g x = a * u g x + (b (g⁻¹ • x) - b x) := by
  sorry

end OMA.S_mo_479924