import Mathlib

/-!
# Nonlinear Poisson brackets on duals of nilpotent Lie algebras

Source: https://mathoverflow.net/questions/462674

A finite basis of the Lie algebra identifies its polynomial functions on the dual
with a multivariate polynomial ring. For a nonabelian algebra choose an element
whose adjoint map is nonzero. The Euler derivation and the linear vector field
induced by this adjoint map commute, so their exterior product is a Poisson
bivector. On linear functions corresponding to `x` and `y`, its coefficient is
`ℓ(x) ℓ([a,y]) - ℓ(y) ℓ([a,x])`. This coefficient is quadratic, and choosing
`x = a` and `[a,y] ≠ 0` shows that the bivector is nonzero.

In the abelian case the same construction uses an auxiliary rank-one projection
on the Lie algebra. This choice gives nonzero coefficients whenever the dimension
is at least two. The use of a finite basis is just a coordinate representation of
the polynomial bivector on the dual. Its coefficients on the coordinate functions
determine the corresponding smooth bivector and its Jacobi identity.
-/

namespace OMA.S_mo_462674

open MvPolynomial

/-- Polynomial functions on the dual, in the coordinates of a basis. -/
abbrev Functions (ι : Type*) := MvPolynomial ι ℝ

/-- The linear function on the dual given by evaluation on a vector. -/
noncomputable def linearCoordinate {ι L : Type*} [AddCommGroup L] [Module ℝ L]
    (b : Module.Basis ι ℝ L) : L →ₗ[ℝ] Functions ι :=
  b.constr ℝ X

/-- The derivation whose action on linear functions is induced by an endomorphism. -/
noncomputable def linearDerivation {ι L : Type*} [AddCommGroup L] [Module ℝ L]
    (b : Module.Basis ι ℝ L) (T : Module.End ℝ L) :
    Derivation ℝ (Functions ι) (Functions ι) :=
  mkDerivation ℝ (fun i => linearCoordinate b (T (b i)))

/-- The bracket of the exterior product of two vector fields acting as derivations. -/
noncomputable def wedge {ι : Type*}
    (D E : Derivation ℝ (Functions ι) (Functions ι))
    (f g : Functions ι) : Functions ι :=
  D f * E g - E f * D g

/-- The exterior product of the Euler vector field with the field induced by `T`. -/
noncomputable def quadraticBracket {ι L : Type*} [AddCommGroup L] [Module ℝ L]
    (b : Module.Basis ι ℝ L) (T : Module.End ℝ L) :
    Functions ι → Functions ι → Functions ι :=
  wedge (linearDerivation b LinearMap.id) (linearDerivation b T)

/-- The Poisson axioms, with the right-hand laws following by skew symmetry. -/
structure IsPoisson {ι : Type*} (B : Functions ι → Functions ι → Functions ι) : Prop where
  skew : ∀ f g, B f g = -B g f
  add_left : ∀ f g h, B (f + g) h = B f h + B g h
  smul_left : ∀ (r : ℝ) f g, B (r • f) g = r • B f g
  leibniz_left : ∀ f g h, B (f * g) h = f * B g h + g * B f h
  jacobi : ∀ f g h, B f (B g h) + B g (B h f) + B h (B f g) = 0

/-- A nonzero quadratic Poisson bracket exists for every finite-dimensional
nilpotent real Lie algebra of dimension at least two. For a nonabelian algebra
the construction uses its adjoint representation. In dimensions at most one
every polynomial Poisson bracket vanishes. -/
theorem main :
    (∀ (ι L : Type) [Finite ι] [Nontrivial ι] [LieRing L] [LieAlgebra ℝ L]
        [LieRing.IsNilpotent L] (b : Module.Basis ι ℝ L),
      ∃ T : Module.End ℝ L,
        IsPoisson (quadraticBracket b T) ∧
        (∀ x y, (quadraticBracket b T (linearCoordinate b x)
          (linearCoordinate b y)).IsHomogeneous 2) ∧
        (∃ x y, quadraticBracket b T (linearCoordinate b x)
          (linearCoordinate b y) ≠ 0) ∧
        ((∀ x y : L, ⁅x, y⁆ = 0) ∨ (∃ a : L, T = LieAlgebra.ad ℝ L a))) ∧
    (∀ (ι : Type) [Subsingleton ι]
        (B : Functions ι → Functions ι → Functions ι),
      IsPoisson B → ∀ f g, B f g = 0) := by
  sorry

end OMA.S_mo_462674
