import Mathlib

/-!
# Denominators in Lusztig's asymptotic Hecke algebra via the Plancherel formula

Stefan Dawydiak, *Denominators in Lusztig's asymptotic Hecke algebra via the Plancherel
formula*, the Example labelled example GL2 Plancherel integral, in Section 5.1.1
(Example computations and a less singular cell).
https://arxiv.org/abs/2110.07148

Credit: @pankajarm

What is stated: for G = GL_2, M = A and d = s_0 or s_1, the paper computes
f_d(1) = (1/2) (1/(2 pi i))^2 q^(-1) times the iterated contour integral over the unit
circle T x T of q (z1 - z2)^2 / ((z1 - q^(-1) z2)(z1 - q z2)) dz1/z1 dz2/z2,
and shows that this equals 1/(q+1). We state exactly this explicit evaluation of the
iterated contour integral for every real q > 1 (q is the cardinality of the residue
field in the paper, so q > 1 there).
Reading choices: the circle integral of Mathlib already contains the differential dz,
so dz1/z1 is written as dividing the integrand by z1 inside the integral over C(0,1).
The inner integral is over z1, the outer over z2, as in the paper.
-/

namespace OMA.S_arxiv_2110_07148

open Complex Real

theorem main : ∀ q : ℝ, 1 < q →
    (1 / 2 : ℂ) * (1 / (2 * π * I)) ^ 2 * (q : ℂ)⁻¹ *
      (∮ z₂ in C(0, 1),
        (∮ z₁ in C(0, 1),
          (q : ℂ) * (z₁ - z₂) ^ 2 / ((z₁ - (q : ℂ)⁻¹ * z₂) * (z₁ - (q : ℂ) * z₂)) / z₁) / z₂) =
      1 / ((q : ℂ) + 1) := by
  sorry

end OMA.S_arxiv_2110_07148
