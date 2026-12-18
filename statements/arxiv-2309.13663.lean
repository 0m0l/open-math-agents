import Mathlib

/-!
# The supremum of the expected exit time from an annulus in Example 2

Source: https://arxiv.org/abs/2309.13663, Example 2 in the section Applications
(M. E. Hernández-Hernández and P. Padilla-Longoria, "A Probabilistic Approach to the
Existence of Solutions to Semilinear Elliptic Equations").
Credit: @yhay81

In Example 2 (dimension `d = 3`) the domain is the annulus `A(δ, T) = B_T \ B_δ` with
`0 < δ < T`, and the paper's formula (Ex-A3) gives the expected exit time from a point `x` as
`E_x[τ] = f(|x|)`, where
`f(z) = (1/3) (T^2 + Tδ + δ^2 - δT(δ + T)/z - z^2)`.
The paper defines this `f`, finds its critical point `z^3 = δT(T + δ)/2`, and asserts
`sup_{x ∈ A(δ,T)} E[τ] = (T^2 + Tδ + δ^2)/3 - (1/3) (δT(T + δ)/2)^(2/3)`.

Since `E_x[τ]` depends only on the radius `z = |x|`, which ranges over `(δ, T)` (whether the
inner sphere `|x| = δ` is included does not change the supremum, as `f` is continuous there),
that assertion is stated here as the supremum of `f` over the open interval `(δ, T)`, for all
`0 < δ < T`. `sSup` is the real supremum and `x ^ ((2 : ℝ) / 3)` the real power
`Real.rpow` (the base is positive here).

Not stated here: formula (Ex-A3) itself (stochastic exit times are not formalized), and the
paper's main theorem and its conditions (Cond1)-(Cond3) on the semilinear problem.
-/

namespace OMA.S_arxiv_2309_13663

/-- Example 2 of arXiv 2309.13663: the supremum of the expected exit time over the annulus
`A(δ, T)`, computed from formula (Ex-A3) as the supremum of `f` over the radii in `(δ, T)`. -/
theorem main : ∀ δ T : ℝ, 0 < δ → δ < T →
    sSup ((fun z : ℝ => (1 / 3) * (T ^ 2 + T * δ + δ ^ 2 - δ * T * (δ + T) / z - z ^ 2)) ''
        Set.Ioo δ T) =
      (T ^ 2 + T * δ + δ ^ 2) / 3 - (1 / 3) * (δ * T * (T + δ) / 2) ^ ((2 : ℝ) / 3) := by
  sorry

end OMA.S_arxiv_2309_13663
