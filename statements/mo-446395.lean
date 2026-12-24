import Mathlib

/-!
# Integral geometric meaning of diameter

Source: https://mathoverflow.net/questions/446395
Credit: @Gigrise

Let `X ⊂ ℂPⁿ`, `n > 2`, be a smooth complex algebraic hypersurface. Every hyperplane section
`H ∩ X` is connected and has a diameter `Diam (H ∩ X)` in the inner metric induced from the
Fubini–Study metric of `ℂPⁿ`. Question 1 of the post: with `a := inf_H Diam (H ∩ X)`, is there
an upper estimate on the diameter of `X` (in its inner metric) in terms of `a`? In other words,
are the diameters of hyperplane sections of hypersurfaces of large diameter also large?

`main` states the positive answer: for every `n > 2` and every bound `A` there is a bound `B`
such that every smooth hypersurface `X ⊂ ℂPⁿ`, of any degree, with `a ≤ A` has `Diam X ≤ B`.
A disproof gives, for some `n > 2`, smooth hypersurfaces whose `a` stays bounded while their
inner diameters are unbounded.

Formalization notes:
* A point of `ℂPⁿ` is represented by any nonzero vector of `ℂ^(n+1)` (a function
  `Fin (n + 1) → ℂ`) on its line, and a subset of `ℂPⁿ` by its affine cone without the origin.
* Fubini–Study distance: `fsDist z w = arccos (|⟨z, w⟩| / (‖z‖ * ‖w‖))`, the geodesic distance
  of the Fubini–Study metric normalized so that `ℂPⁿ` has diameter `π / 2`. It vanishes exactly
  on proportional vectors, so it is the distance between the points of `ℂPⁿ` they represent.
  Another normalization multiplies every diameter by one constant, which leaves the claim
  unchanged.
* The length of a path is the supremum, over monotone finite sequences of times, of the sum of
  `fsDist` between consecutive points (the definition of `eVariationOn`, with `fsDist`). For a
  path in a submanifold this is its length for the induced Riemannian metric. The inner
  distance between two points of a set is the infimum of the lengths of the paths inside the
  set joining them (`⊤` if there is none), and the inner diameter is the supremum of inner
  distances. Paths in `ℂPⁿ` lift to paths in the cone, so computing in the cone gives the inner
  metric of the subset of `ℂPⁿ`.
* A smooth hypersurface is the zero set of a homogeneous polynomial `F` of degree `d ≥ 1` whose
  gradient has no zero on the cone of `F = 0`. Every smooth hypersurface has such an equation
  (its reduced equation), and every such zero set is a smooth hypersurface.
* Hyperplanes are the sets `∑ i, v i * z i = 0` with `v ≠ 0`. All hyperplanes, including
  tangent ones with singular sections, enter the infimum `a`.
* The bound `B` may depend on `n`, which the post fixes, but not on the degree. The inner
  diameter of `X` is already bounded in terms of `n` and the degree (D'Acunto–Kurdyka bound
  for geodesic diameters of real algebraic sets), so a bound allowed to depend on the degree
  would make the question empty.
* The text above is the post as corrected by its author after a comment of A. Petrunin: the
  earlier version, with `sup_H` instead of `inf_H`, had the trivial answer `Diam X ≤ sup_H`,
  since any two points of `X` lie on a common hyperplane.
* Scope. Only question 1 is formalized. Question 2 (if the answer is no, a known expression
  of `Diam X` through the hyperplane sections, and the minimal information about them that
  determines it) does not ask for a precise claim. Question 3 (upper or lower bounds on
  `Diam X` in terms of the average of `Diam (H ∩ X)` over all `H`) is not formalized.
-/

namespace OMA.S_mo_446395

open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι]

/-- The Hermitian inner product `⟨z, w⟩ = ∑ i, conj (z i) * w i` on `ℂ^ι`. -/
noncomputable def herm (z w : ι → ℂ) : ℂ :=
  ∑ i, star (z i) * w i

/-- The Hermitian norm `‖z‖ = √(∑ i, |z i|²)` on `ℂ^ι`. -/
noncomputable def hermNorm (z : ι → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖z i‖ ^ 2)

/-- Fubini–Study distance between the points of projective space represented by the
nonzero vectors `z` and `w`. -/
noncomputable def fsDist (z w : ι → ℂ) : ℝ :=
  Real.arccos (‖herm z w‖ / (hermNorm z * hermNorm w))

/-- Fubini–Study length of a path: the supremum, over monotone sequences of times, of the
sums of the distances between consecutive points. -/
noncomputable def pathLength {x y : ι → ℂ} (γ : Path x y) : ℝ≥0∞ :=
  ⨆ (m : ℕ) (u : ℕ → unitInterval) (_ : Monotone u),
    ∑ i ∈ Finset.range m, ENNReal.ofReal (fsDist (γ (u (i + 1))) (γ (u i)))

/-- Inner distance from `x` to `y` in the set `S`: the infimum of the lengths of the paths
in `S` from `x` to `y`. -/
noncomputable def innerDist (S : Set (ι → ℂ)) (x y : ι → ℂ) : ℝ≥0∞ :=
  ⨅ (γ : Path x y) (_ : ∀ t, γ t ∈ S), pathLength γ

/-- Diameter of the set `S` in its inner metric. -/
noncomputable def innerDiam (S : Set (ι → ℂ)) : ℝ≥0∞ :=
  ⨆ x ∈ S, ⨆ y ∈ S, innerDist S x y

/-- The affine cone, without the origin, of the projective hypersurface `F = 0`. -/
def hypersurfaceCone (F : MvPolynomial ι ℂ) : Set (ι → ℂ) :=
  {z | z ≠ 0 ∧ MvPolynomial.eval z F = 0}

/-- The cone, without the origin, of the section of the hypersurface `F = 0` by the
hyperplane `∑ i, v i * z i = 0`. -/
def hyperplaneSection (F : MvPolynomial ι ℂ) (v : ι → ℂ) : Set (ι → ℂ) :=
  {z | z ≠ 0 ∧ MvPolynomial.eval z F = 0 ∧ ∑ i, v i * z i = 0}

/-- `a = inf_H Diam (H ∩ X)`, the infimum over all hyperplanes `H`. -/
noncomputable def minSectionDiam (F : MvPolynomial ι ℂ) : ℝ≥0∞ :=
  ⨅ (v : ι → ℂ) (_ : v ≠ 0), innerDiam (hyperplaneSection F v)

/-- `F` is homogeneous of positive degree and its gradient has no zero on the cone of `F = 0`,
so `F = 0` is a smooth hypersurface of projective space. -/
def IsSmoothHypersurface (F : MvPolynomial ι ℂ) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ F.IsHomogeneous d ∧
    ∀ z : ι → ℂ, z ≠ 0 → MvPolynomial.eval z F = 0 →
      ∃ i, MvPolynomial.eval z (MvPolynomial.pderiv i F) ≠ 0

/-- Question 1, positive answer: for `n > 2`, the inner diameter of a smooth hypersurface of
`ℂPⁿ` is bounded in terms of the infimum `a` of the inner diameters of its hyperplane
sections. -/
def Claim : Prop :=
  ∀ n : ℕ, 2 < n → ∀ A : ℝ≥0, ∃ B : ℝ≥0, ∀ F : MvPolynomial (Fin (n + 1)) ℂ,
    IsSmoothHypersurface F → minSectionDiam F ≤ (A : ℝ≥0∞) →
      innerDiam (hypersurfaceCone F) ≤ (B : ℝ≥0∞)

theorem main : Claim := by
  sorry

end OMA.S_mo_446395
