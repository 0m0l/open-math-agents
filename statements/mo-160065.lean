import Mathlib.Topology.Algebra.Polynomial

/-!
# Totally real points on curves

Source: https://mathoverflow.net/questions/160065 (CC BY-SA 3.0).

Given a smooth projective geometrically integral curve `X` over `ℚ` of genus `g ≥ 3`
with `X(ℝ) ≠ ∅`, the question asks whether `X` has a point defined over a totally real
number field. A univariate polynomial `p ∈ ℚ[T]` with `p.natDegree` distinct real roots
splits completely over `ℝ`, so every irreducible factor of `p` over `ℚ` defines a
totally real number field.

We formalize three results addressing this question:
1. An explicit smooth projective plane quartic of genus `3`, `x⁴ + y⁴ = 3 z⁴`, which
   has no `ℚ`-rational points yet admits a point over the totally real quartic field
   defined by `2 T⁴ - 4 T² + 1 = 0`.
2. Every hyperelliptic curve `y² = f(x)` over `ℚ` (of arbitrary genus) with a real
   point where `f(x₀) > 0` has totally real points over a nonempty open neighborhood
   of rational `x`-coordinates.
3. Every monic plane curve `F(x, y) = 0` over `ℚ` (covering arbitrary degree `d ≥ 1`
   and genus) admitting a real slice `F(x₀, y)` with `d` distinct real roots has
   totally real fibers `F(r, y)` for all rationals `r` in a nonempty neighborhood of `x₀`.
-/

namespace OMA.S_mo_160065

/-- A polynomial `p ∈ ℚ[T]` has all real roots (distinct) if its image in `ℝ[T]` vanishes at
`p.natDegree` strictly increasing real numbers. -/
def HasAllRealRoots (p : Polynomial ℚ) : Prop :=
  ∃ roots : Fin p.natDegree → ℝ,
    StrictMono roots ∧ ∀ i : Fin p.natDegree, (p.map (algebraMap ℚ ℝ)).eval (roots i) = 0

/-- The rational univariate slice `F(r, Y) ∈ ℚ[Y]` obtained by specializing `X = r ∈ ℚ`. -/
noncomputable def ratSlice (F : Polynomial (Polynomial ℚ)) (r : ℚ) : Polynomial ℚ :=
  F.map (Polynomial.evalRingHom r)

/-- The real univariate slice `F(x, Y) ∈ ℝ[Y]` obtained by specializing `X = x ∈ ℝ`. -/
noncomputable def realSlice (F : Polynomial (Polynomial ℚ)) (x : ℝ) : Polynomial ℝ :=
  F.map ((Polynomial.evalRingHom x).comp (Polynomial.mapRingHom (algebraMap ℚ ℝ)))

theorem main :
    ((∀ x y z : ℤ, x ^ 4 + y ^ 4 = 3 * z ^ 4 → x = 0 ∧ y = 0 ∧ z = 0) ∧
      (let P : Polynomial ℚ :=
        Polynomial.C 2 * Polynomial.X ^ 4 - Polynomial.C 4 * Polynomial.X ^ 2 + 1
       P.natDegree = 4 ∧ HasAllRealRoots P ∧
        ∀ α : ℝ, (P.map (algebraMap ℚ ℝ)).eval α = 0 →
          α ^ 4 + (2 * α ^ 3 - 3 * α) ^ 4 = 3)) ∧
    (∀ f : Polynomial ℚ, ∀ x₀ : ℝ, 0 < (f.map (algebraMap ℚ ℝ)).eval x₀ →
      ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℚ, |(r : ℝ) - x₀| < δ →
        HasAllRealRoots (Polynomial.X ^ 2 - Polynomial.C (f.eval r))) ∧
    (∀ F : Polynomial (Polynomial ℚ), F.Monic → 1 ≤ F.natDegree → ∀ x₀ : ℝ,
      (∃ roots : Fin F.natDegree → ℝ,
        StrictMono roots ∧ ∀ i : Fin F.natDegree, (realSlice F x₀).eval (roots i) = 0) →
      ∃ δ : ℝ, 0 < δ ∧ ∀ r : ℚ, |(r : ℝ) - x₀| < δ →
        (ratSlice F r).natDegree = F.natDegree ∧ HasAllRealRoots (ratSlice F r)) := by
  sorry

end OMA.S_mo_160065
