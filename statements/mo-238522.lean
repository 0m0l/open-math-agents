import Mathlib

/-!
# Are square-integrable representations of a general locally compact group tempered

Source: https://mathoverflow.net/questions/238522, asked by Uriya First.
Credit: @evnsnclr

Does every irreducible unitary representation with a unitary central character and
square-integrable matrix coefficients modulo the center satisfy the given compact-set
approximation by coefficients of the right regular representation?

The opening sentence specifies a locally compact unimodular group with its full center
and a unitary character. We use Hausdorff topological groups, regular Borel Haar measures
on the group and the quotient, and right invariance of the group Haar measure for
unimodularity. Both Haar normalizations are arbitrary. The question asks about
general locally compact groups, with the opening unimodular setup explicitly permitted.
The post offers admissibility as an optional assumption. The Type I and
second-countability discussion responds to a request for simplifying assumptions
in comments 590300 and 590302.

In the square-integrability bullet, the absolute value of the coefficient is the
function on the quotient, as clarified by LSpice in comment 590308. The phrase
irreducible unitary representation means a strongly continuous complex Hilbert space
representation by surjective linear isometries, on a nonzero space with no proper
nonzero closed invariant complex subspace. The central character acts by scalar
multiplication. Coefficients use the convention linear in the represented vector.

The temperedness bullet uses right translation by g, sending a function at x to its
value at xg. For each compact set, positive tolerance, and unit vector in the
representation, the approximation uses a single unit vector of the regular
representation and a strict error bound throughout the compact set.

Numerical controls with counting Haar measure:
* For S₃ × C₃, use the standard representation of S₃ twisted by a primitive
  character of C₃ and the unit vector (1, -1, 0) / √2. The absolute coefficient
  is constant on the C₃ fibers and its squared sum over S₃ is 3. After normalizing
  the coefficient as a regular vector, the maximum error over all 18 right
  translations is below 6 × 10⁻¹⁶.
* For ℤ, use the same primitive character pulled back along reduction modulo 3.
  Its squared norm on the one-point quotient is 1. The character restricted
  to [-128, 128] and normalized has maximal coefficient error 8/257 on
  [-8, 8], as checked against the interval overlap formula.

Not stated here: the final paragraph's generalization to a normal amenable subgroup,
since the title and the first question ask about square integrability modulo the center.
-/

namespace OMA.S_mo_238522

open MeasureTheory MeasureTheory.Measure

variable {G : Type*} [Group G] [TopologicalSpace G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def IsIrreducible (π : G →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  Nontrivial H ∧
    ∀ W : Submodule ℂ H, IsClosed (W : Set H) →
      (∀ (g : G) (v : H), v ∈ W → π g v ∈ W) →
      W = ⊥ ∨ W = ⊤

def SquareIntegrableModCenter [MeasurableSpace (G ⧸ Subgroup.center G)]
    (ν : Measure (G ⧸ Subgroup.center G)) (π : G →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  ∀ u v : H, ∃ f : G ⧸ Subgroup.center G → ℝ,
    (∀ g : G, f (QuotientGroup.mk g) = ‖inner ℂ v (π g u)‖) ∧ MemLp f 2 ν

noncomputable def rightTranslate [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsMulRightInvariant μ] (g : G) (ψ : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  Lp.compMeasurePreserving (fun x => x * g) (measurePreserving_mul_right μ g) ψ

def IsTempered [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsMulRightInvariant μ] (π : G →* (H ≃ₗᵢ[ℂ] H)) : Prop :=
  ∀ (C : Set G), IsCompact C → ∀ ε : ℝ, 0 < ε → ∀ v : H, ‖v‖ = 1 →
    ∃ ψ : Lp ℂ 2 μ, ‖ψ‖ = 1 ∧
      ∀ g ∈ C, ‖inner ℂ v (π g v) - inner ℂ ψ (rightTranslate μ g ψ)‖ < ε

theorem main :
    ∀ [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
      [MeasurableSpace G] [BorelSpace G]
      [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
      [CompleteSpace H]
      (μ : Measure G) [IsHaarMeasure μ] [IsMulRightInvariant μ], μ.Regular →
      ∀ (ν : Measure (G ⧸ Subgroup.center G)) [IsHaarMeasure ν], ν.Regular →
      ∀ (ω : Subgroup.center G →* Circle), Continuous ω →
      ∀ (π : G →* (H ≃ₗᵢ[ℂ] H)), (∀ v : H, Continuous fun g : G => π g v) →
      IsIrreducible π →
      (∀ (z : Subgroup.center G) (v : H), π (z : G) v = (ω z : ℂ) • v) →
      SquareIntegrableModCenter ν π → IsTempered μ π := by
  sorry

end OMA.S_mo_238522
