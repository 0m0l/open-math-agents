import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Topological nilpotence in the integral Robba ring

Source: https://mathoverflow.net/questions/184657

The witnesses are integral Laurent polynomials over the p-adic integers,
which embed in every closed-inner-radius stage of the Robba ring.
Their Gauss norms agree with the Robba-ring norms at each interior
radius. The powers of T converge to zero in each of these norms in a
single stage, while T is a unit and the powers of 1 do not converge to
zero. Thus topologically nilpotent elements do not form an ideal for
the topology in Definition 2.5.1 of Kedlaya's paper: the claim about
reduction in Definition 2.5.10 is false with this topology. The separate
Gauss norm at radius one does not see T as topologically nilpotent.
-/

namespace OMA.S_mo_184657

open Filter Topology LaurentPolynomial
open scoped NNReal

noncomputable def gauss {p : ℕ} [Fact p.Prime]
    (ρ : ℝ≥0) (f : LaurentPolynomial ℤ_[p]) : ℝ :=
  (f.coeff.support.sup fun i => ‖f.coeff i‖₊ * ρ ^ i : ℝ≥0)

def vanishingPowers {p : ℕ} [Fact p.Prime] (f : LaurentPolynomial ℤ_[p]) : Prop :=
  ∃ r : ℝ≥0, r < 1 ∧
    ∀ ρ : ℝ≥0, r < ρ → ρ < 1 → Tendsto (fun n : ℕ => gauss ρ (f ^ n)) atTop (𝓝 0)

theorem main : ∀ (p : ℕ) [Fact p.Prime],
    vanishingPowers (T 1 : LaurentPolynomial ℤ_[p]) ∧
    (T (1 : ℤ) * T (-1) : LaurentPolynomial ℤ_[p]) = 1 ∧
    ¬ vanishingPowers (1 : LaurentPolynomial ℤ_[p]) ∧
    (¬ ∃ I : Ideal (LaurentPolynomial ℤ_[p]), ∀ f, f ∈ I ↔ vanishingPowers f) ∧
    ∀ n : ℕ, gauss 1 ((T 1 : LaurentPolynomial ℤ_[p]) ^ n) = 1 := by
  sorry

end OMA.S_mo_184657
