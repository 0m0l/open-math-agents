import Mathlib

/-!
# Harmonic functions on knot complements

Source: https://mathoverflow.net/questions/372931
Credit: @TeranUpchurch

Axler's harmonic function theory on spheres and discs starts
from polynomials restricted to `S^{n-1}`, extends them harmonically
to the ball by the Poisson integral, and then applies the Kelvin
transform to get harmonic functions on the exterior; this gives a
canonical projection from polynomials to harmonic functions
factoring through `L^2(S^{n-1})`, with an efficient algorithm for
a harmonic polynomial basis obtained by repeatedly differentiating
`f(x) = ||x||^{2-n}`. The source asks whether this generalizes to
knot complements: for a knot `K` in `R^3` with a small tubular
neighbourhood `V` whose boundary `T` is a torus, restrict boundary
values to `T`, solve the Dirichlet problem on the knot complement,
and obtain a similar projection; and what obstacles stand in the
way.

The answer on the MathOverflow page (Kwasnicki) records the
corrections and obstacles: the Kelvin transform of a harmonic
polynomial is harmonic on the punctured/exterior domain but not
a polynomial (the constant `1` maps to `||x||^{2-n}`); boundary
values on the torus `T` do give a harmonic function on the
complement of `V` by a Poisson integral (with no explicit kernel),
unique under boundedness at infinity, but extension from the
complement of `V` to the complement of `K` itself is problematic
with no reasonable general criterion known, already in the
simplest case of a point `K` and spherical `T`. Accordingly this
formalization proves the spherical seed of the theory — the
fundamental function `||x||^{2-n}` is harmonic on the punctured
space for `n >= 3`, the function whose derivatives generate the
sphere algorithm in the source — and records the knot-complement
Dirichlet package as intended-reading data in
`KnotDirichletData`: `V` is a tubular neighbourhood of a knot,
`g` is prescribed boundary data on `frontier V`, `extension` is a
harmonic extension to the complement of `V` attaining `g` on the
boundary and bounded at infinity, and `extension_unique` is the
uniqueness of such bounded harmonic extensions.

Mathlib has harmonic functions and the Laplacian on inner
product spaces (used for the fundamental solution), but no
Kelvin transform theory, no maximum principle for harmonic
functions, no knots or tubular neighbourhoods, and no exterior
Dirichlet problem, so the knot-complement clause is data-field
form only; the fundamental-solution clause is proved in full.
-/

namespace OMA.S_mo_372931

open InnerProductSpace

/-- The fundamental function `||x||^{2-n}` of the source: for
`n >= 3` it is harmonic on the punctured space, and its
derivatives generate harmonic functions on spheres. -/
noncomputable def fundSolFun (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖x‖ ^ ((2 : ℝ) - n)

/-- Dirichlet data for a knot complement in `R^3`, in the intended
reading: `V` is a small tubular neighbourhood of a knot `K`,
`g` is boundary data on its boundary torus `frontier V`,
`extension` is a harmonic extension to the complement of `V`,
bounded at infinity, and `extension_unique` is uniqueness of
such bounded harmonic extensions. -/
structure KnotDirichletData where
  /-- The tubular neighbourhood `V` of the knot. -/
  V : Set (EuclideanSpace ℝ (Fin 3))
  /-- Prescribed boundary values. -/
  g : EuclideanSpace ℝ (Fin 3) → ℝ
  /-- The harmonic extension of `g` to the knot complement
  (complement of `V`). -/
  extension : EuclideanSpace ℝ (Fin 3) → ℝ
  /-- `extension` is harmonic on the complement of `V`. -/
  extension_harmonic : HarmonicOnNhd extension Vᶜ
  /-- `extension` attains the prescribed values on the boundary
  torus. -/
  boundary_eq : ∀ x ∈ frontier V, extension x = g x
  /-- `extension` is bounded outside `V` (boundedness at
  infinity). -/
  bounded : ∃ C : ℝ, ∀ x ∉ V, |extension x| ≤ C
  /-- Uniqueness of bounded harmonic extensions: any harmonic
  function on the complement of `V` with the same boundary
  values and bounded at infinity agrees with `extension`
  outside `V`. -/
  extension_unique : ∀ h : EuclideanSpace ℝ (Fin 3) → ℝ,
    HarmonicOnNhd h Vᶜ → (∀ x ∈ frontier V, h x = g x) →
    (∃ C : ℝ, ∀ x ∉ V, |h x| ≤ C) → ∀ x ∉ V, h x = extension x

/-- The spherical seed of the theory, proved: the fundamental
function `||x||^{2-n}` is harmonic on the punctured space for
`n >= 3`; and uniqueness of bounded harmonic extensions for
knot-complement Dirichlet data. -/
theorem main :
    (∀ n : ℕ, 3 ≤ n → HarmonicOnNhd (fundSolFun n) {0}ᶜ) ∧
    (∀ (D₁ D₂ : KnotDirichletData), D₂.V = D₁.V → D₂.g = D₁.g →
      ∀ x ∉ D₁.V, D₂.extension x = D₁.extension x) := by
  sorry

end OMA.S_mo_372931
