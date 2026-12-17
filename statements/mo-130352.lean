import Mathlib

/-!
# Convexity of a real polylogarithm power
Source: https://mathoverflow.net/questions/130352

The post asks for convexity of `(-Liₚ(-exp w)) ^ (1/p)` on the real line, initially at
`p = 5/2` and then for all real `p ≥ 1`. It is convex throughout that range. The real
polylogarithm on this negative argument is expressed by the Fermi–Dirac integral in
the source comments, using the corrected sign in `exp (t - w) + 1`: `negPolylogExp p w` is
defined as `Γ(p)⁻¹ ∫₀^∞ t^(p-1) / (exp (t - w) + 1) dt`, which equals `-Liₚ(-exp w)` for all
`p > 0` by the classical Fermi–Dirac identity (Mathlib has no real-order polylogarithm, so the
identity itself is not formalized here). The result proves
convexity directly, independently of the proposed asymptotic approach. The comments
identify the cases `p = 1` and `p ≥ 2` and leave the interval `1 < p < 2` unsettled.
-/

namespace OMA.S_mo_130352

open MeasureTheory Set

noncomputable def negPolylogExp (p w : ℝ) : ℝ :=
  (∫ t : ℝ in Ioi 0, t ^ (p - 1) / (Real.exp (t - w) + 1)) / Real.Gamma p

theorem main :
    ∀ p : ℝ, 1 ≤ p → ConvexOn ℝ univ (fun w => (negPolylogExp p w) ^ (1 / p)) := by
  sorry

end OMA.S_mo_130352
