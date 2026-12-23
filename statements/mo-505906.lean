import Mathlib

/-!
# An L^4 Strichartz estimate on the circle for i u_t = (-d_x^2)^j u
Source: https://mathoverflow.net/questions/505906

The asker asks which Strichartz estimates hold on the circle for linear dispersive equations
`i u_t = Phi(sqrt(-d_x^2)) u`, beyond Bourgain's Schroedinger case `Phi(lambda) = lambda^2`,
and in particular for other powers.  We prove the periodic space-time `L^4` Strichartz estimate
with no loss of derivatives for every even power `Phi(lambda) = lambda^m`, `m` even, `m >= 2`
(`m = 2` is the Zygmund-Bourgain Schroedinger case).  For every finite set `S` of frequencies
and coefficients `a_n`, the solution `u(x,t) = sum a_n exp(i (n x + |n|^m t))` with data
`f = sum a_n e^{inx}` satisfies
`int_0^{2 pi} int_0^{2 pi} |u|^4 dt dx <= 8 pi^2 (sum |a_n|^2)^2`,
that is `||u||_{L^4(T x [0,2 pi])} <= C ||f||_{L^2(T)}` with the stated explicit constant.
-/

namespace OMA.S_mo_505906

open Real

theorem main : ∀ (m : ℕ), Even m → 2 ≤ m → ∀ (S : Finset ℤ) (a : ℤ → ℂ),
    ∫ x in (0 : ℝ)..2 * π, ∫ t in (0 : ℝ)..2 * π,
        ‖∑ n ∈ S, a n * Complex.exp (Complex.I * ((n : ℂ) * (x : ℂ)
            + ((|n| ^ m : ℤ) : ℂ) * (t : ℂ)))‖ ^ 4
      ≤ 8 * π ^ 2 * (∑ n ∈ S, ‖a n‖ ^ 2) ^ 2 := by
  sorry

end OMA.S_mo_505906
