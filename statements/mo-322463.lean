import Mathlib

/-!
# Fourier expansion of the theta function at the cusp conjugated to Gamma_0(2)
Source: https://mathoverflow.net/questions/322463
The asker takes theta(tau) = sum_n exp(pi i n^2 tau) (weight 1/2 on Gamma_theta) and asks for the Fourier
coefficients of g(tau) = theta(-(tau+1)/tau), which is a weight 1/2 form on Gamma_0(2) once the
automorphy factor (-i tau)^(1/2) is taken out.  The claim: for every tau in the upper half plane,
theta(-(tau+1)/tau) / (-i tau)^(1/2) = sum_{n >= 0} 2 exp(2 pi i tau (2n+1)^2 / 8),
i.e. the expansion is 2 * sum over odd m = 2n+1 of q^(m^2/8) with q = exp(2 pi i tau); the series converges.
This is the explicit computation the asker requests (theta_4 at -1/tau becomes theta_2 at tau).
-/

namespace OMA.S_mo_322463

open Complex Real

theorem main : ∀ τ : ℂ, 0 < τ.im →
    HasSum (fun n : ℕ => 2 * cexp (2 * π * I * τ * (((2 * n + 1 : ℕ) : ℂ) ^ 2 / 8)))
      (jacobiTheta (-(τ + 1) / τ) / (-I * τ) ^ (1 / 2 : ℂ)) := by
  sorry

end OMA.S_mo_322463
