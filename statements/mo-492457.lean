import Mathlib

/-!
# Endpoint limits of rational differential characters

Source: https://mathoverflow.net/questions/492457

For a compact manifold, the question asks whether existing endpoint limits of a
family of differential characters must equal two prescribed characters when the
characteristic class is fixed and the curvature varies smoothly with the
prescribed endpoint values. We give a counterexample with both endpoint
equalities failing, on the compact manifold consisting of one point in degree one.

The degree-one group on a point is ℝ/ℚ: the smooth singular 0-cycles are ℤ,
the 1-chain boundary is zero, and a character is determined by its value on
the point. Equivalently, in the stated exact sequence, H⁰ of a point is the
coefficient group, while H¹ and the space of 1-forms are both zero. The exact
sequence therefore identifies the topology with the quotient topology of ℝ/ℚ.
The zero vector spaces below model the closed 1-forms of rational periods and
the rational characteristic classes. Endpoint limits approach from (0, 1).

For the question about a Fréchet topology, we show that even a Hausdorff
topology on this character group is impossible if the canonical projection
from ℝ is continuous, as it is for the topology of the exact sequence.
-/

namespace OMA.S_mo_492457

open Filter Set Topology

noncomputable def rationalSubgroup : AddSubgroup ℝ :=
  (Rat.castHom ℝ).toAddMonoidHom.range

abbrev Character := ℝ ⧸ rationalSubgroup

noncomputable def projection : ℝ →+ Character :=
  QuotientAddGroup.mk' rationalSubgroup

abbrev OneForm := Fin 0 → ℝ

abbrev RationalH1 := Fin 0 → ℚ

def curvature : Character → OneForm := fun _ => 0

def characteristicClass : Character → RationalH1 := fun _ => 0

theorem main :
    (∃ (f₀ f₁ L₀ L₁ : Character) (h : ℝ → Character)
        (u : RationalH1) (ω : ℝ → OneForm),
      ContDiffOn ℝ ⊤ ω (Icc 0 1) ∧
      characteristicClass f₀ = u ∧ characteristicClass f₁ = u ∧
      ω 0 = curvature f₀ ∧ ω 1 = curvature f₁ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, characteristicClass (h t) = u ∧ curvature (h t) = ω t) ∧
      Tendsto h (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 L₀) ∧
      Tendsto h (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 L₁) ∧
      L₀ ≠ f₀ ∧ L₁ ≠ f₁) ∧
    (∀ τ : TopologicalSpace Character,
      @Continuous ℝ Character inferInstance τ projection → ¬ @T2Space Character τ) := by
  sorry

end OMA.S_mo_492457
