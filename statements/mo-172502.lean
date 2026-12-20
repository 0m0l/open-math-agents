import Mathlib

/-!
# Rosenlicht's Smooth 1-Dimensional Algebraic Group with Non-Smooth Projective Closure

Source: https://mathoverflow.net/questions/172502

The question asks when a connected affine algebraic group `G` (or quotient `G / H`) over a
field `k` of positive characteristic admits a smooth compactification. As noted in the
comments (citing Rosenlicht's example), over a non-perfect field `k` of prime characteristic
`p > 2` with `a ∈ k \ k^p`, the affine curve
`f(x, y) = y^p - x + a x^p = 0`
defines a 1-dimensional smooth additive subgroup `G ≤ 𝔾_a^2` (its Jacobian `(-1, 0)` never
vanishes over any field extension `K / k`), while its projective closure in `ℙ²_k`,
`F(x, y, z) = y^p - x z^{p-1} + a x^p = 0`,
has no `k`-point at infinity (`z = 0`), yet over any extension `K / k` containing a `p`-th
root `α` of `-a`, the point `[1 : α : 0]` at infinity is a singular point of the projective
closure (`∂g/∂y = ∂g/∂z = 0` on the chart `x = 1`).
-/

namespace OMA.S_mo_172502

open MvPolynomial

/-- The affine Rosenlicht polynomial `y^p - x + a x^p` in `k[x, y]` (`0` is `x`, `1` is `y`). -/
noncomputable def rosenlichtAffine {k : Type*} [CommRing k] (p : ℕ) (a : k) :
    MvPolynomial (Fin 2) k :=
  X 1 ^ p - X 0 + C a * X 0 ^ p

/-- The homogenized Rosenlicht polynomial `y^p - x z^{p-1} + a x^p` in `k[x, y, z]`. -/
noncomputable def rosenlichtProj {k : Type*} [CommRing k] (p : ℕ) (a : k) :
    MvPolynomial (Fin 3) k :=
  X 1 ^ p - X 0 * X 2 ^ (p - 1) + C a * X 0 ^ p

/-- The chart at infinity (`x = 1`): `g(y, z) = y^p - z^{p-1} + a` in `k[y, z]`
(`0` is `y`, `1` is `z`). -/
noncomputable def rosenlichtInfChart {k : Type*} [CommRing k] (p : ℕ) (a : k) :
    MvPolynomial (Fin 2) k :=
  X 0 ^ p - X 1 ^ (p - 1) + C a

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], 2 < p →
      ∀ (k : Type*) [Field k] [CharP k p] (a : k),
        (∀ b : k, b ^ p ≠ a) →
        -- 1. The projective closure polynomial is homogeneous of degree `p`.
        (rosenlichtProj p a).IsHomogeneous p ∧
        -- 2. The affine curve is an additive subgroup over every `k`-algebra `K` and smooth everywhere.
        (∀ (K : Type*) [Field K] [Algebra k K],
          (MvPolynomial.eval ![0, 0] (rosenlichtAffine p (algebraMap k K a)) = 0) ∧
          (∀ u v : Fin 2 → K,
            MvPolynomial.eval u (rosenlichtAffine p (algebraMap k K a)) = 0 →
            MvPolynomial.eval v (rosenlichtAffine p (algebraMap k K a)) = 0 →
            MvPolynomial.eval (u + v) (rosenlichtAffine p (algebraMap k K a)) = 0) ∧
          (∀ u : Fin 2 → K,
            MvPolynomial.eval u (pderiv 0 (rosenlichtAffine p (algebraMap k K a))) ≠ 0)) ∧
        -- 3. No `k`-point lies on the line at infinity `z = 0` in the chart `x = 1`.
        (∀ y : k, MvPolynomial.eval ![y, 0] (rosenlichtInfChart p a) ≠ 0) ∧
        -- 4. Over any field extension `K / k` containing `α` with `α^p + a = 0`, the point
        -- `(α, 0)` at infinity is singular (both partial derivatives vanish).
        (∀ (K : Type*) [Field K] [Algebra k K] (α : K),
          α ^ p + algebraMap k K a = 0 →
          MvPolynomial.eval ![α, 0] (rosenlichtInfChart p (algebraMap k K a)) = 0 ∧
          MvPolynomial.eval ![α, 0] (pderiv 0 (rosenlichtInfChart p (algebraMap k K a))) = 0 ∧
          MvPolynomial.eval ![α, 0] (pderiv 1 (rosenlichtInfChart p (algebraMap k K a))) = 0) := by
  sorry

end OMA.S_mo_172502
