import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
The original expansion question. Write a for the center (take a = 2πir/p)
and z for the increment. We allow every purely imaginary center. Keep the
elementary sinh factor outside the exponential; in particular there is no
need to take a logarithm of a vanishing value when r is divisible by p.

For each of the two translated numerator factors the logarithmic coefficients
are minus the Lambert sums
  ∑_{m≥1,d≥1} ξ^d q^(m d) d^(k-1) / k! ,   ξ = exp(±a).
The d=0 convention below contributes zero also when k=0. The formula for
the normalized product converges for |q| exp(|z|) < 1. The elementary factor
can be multiplied back to obtain the function in the question. The extra
question in the edit about an optimal modular level is not addressed.
-/
namespace OMA.S_mo_269453

noncomputable def term (q ξ : ℂ) (k : ℕ) (v : ℕ × ℕ) : ℂ :=
  ((ξ * q^(v.1 + 1))^v.2 / v.2) * ((v.2 : ℂ)^k / k.factorial)

noncomputable def coeff (q ξ : ℂ) (k : ℕ) := ∑' v, term q ξ k v

noncomputable def series (q ξ z : ℂ) := ∑' k, coeff q ξ k * z^k

noncomputable def factor (q w : ℂ) (m : ℕ) :=
  (1 - Complex.exp w * q^(m+1)) * (1 - Complex.exp (-w) * q^(m+1)) / (1 - q^(m+1))^2

noncomputable def theta (q w : ℂ) :=
  (Complex.exp (w/2) - Complex.exp (-w/2)) * ∏' m, factor q w m

theorem main :
    ∀ q : ℂ, ‖q‖ < 1 →
      (∀ ξ : ℂ, ‖ξ‖ = 1 → ∀ k, Summable (term q ξ k)) ∧
      ∀ a z : ℂ, a.re = 0 → ‖q‖ * Real.exp ‖z‖ < 1 →
        Summable (fun k => coeff q (Complex.exp a) k * z^k) ∧
        Summable (fun k => coeff q (Complex.exp (-a)) k * (-z)^k) ∧
        Multipliable (factor q (a+z)) ∧
        theta q (a+z) =
          (Complex.exp ((a+z)/2) - Complex.exp (-(a+z)/2)) *
          Complex.exp (2 * coeff q 1 0 - series q (Complex.exp a) z -
            series q (Complex.exp (-a)) (-z)) := by
  sorry
end OMA.S_mo_269453
