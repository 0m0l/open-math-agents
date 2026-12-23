import Mathlib

/-! # Generalization of Lagrange inversion with skewed formal parameter
https://mathoverflow.net/questions/115039

For the fractional exponent γ = 1/m, m ≥ 2, the proposed equation with
w(x) = 1 + x has no ordinary formal power series solution. The equation below
is obtained from u(z) = z(1+u(z^(1/m))) by putting z=t^m. Thus inversion in
ordinary power series is not possible for unrestricted real γ as asked. -/
namespace OMA.S_mo_115039
open PowerSeries
theorem main : ∀ m : ℕ, ∀ hm : 2 ≤ m, ¬ ∃ u : PowerSeries ℝ,
    expand m (Nat.ne_of_gt (lt_of_lt_of_le (by decide) hm)) u = X ^ m * (1 + u) := by sorry
end OMA.S_mo_115039
