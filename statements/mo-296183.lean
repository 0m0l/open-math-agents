import Mathlib

/-!
# Singularities of reflexive sheaves

Source: https://mathoverflow.net/questions/296183/singularities-of-reflexive-sheaves

The question asks for a description of a coherent reflexive sheaf on an open
neighborhood of a point where it fails to be locally free. On an affine open
`U = Spec R` of projective three-space over a field, write `G` for the
restriction, and `M` for its module of global sections. The coordinate ring
`R` is Noetherian. In the affine description, `G` is quasi-coherent and `M`
is finite and reflexive, meaning that its canonical map to the double dual
is bijective.

There is a finite matrix `A` over `R` such that `G` is isomorphic to the sheaf
associated to the module of column vectors `v` with `A v = 0`. This applies
to every such affine open, including those that contain singular points.
In particular, a finite set of linear equations suffices on an affine
neighborhood of each singular point, as described in the comments.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_296183

universe u

/-- Projective three-space from the total degree grading on four variables. -/
noncomputable def projectiveThreeSpace (k : Type u) [Field k] : Scheme.{u} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 4) (R := k)
  Proj (MvPolynomial.homogeneousSubmodule (Fin 4) k)

/-- The global sections of a sheaf on `Spec R`, with scalars in `R`. -/
noncomputable def affineSections {R : CommRingCat.{u}} (G : (Spec R).Modules) :
    ModuleCat.{u} R := (moduleSpecΓFunctor (R := R)).obj G

theorem main :
    ∀ (k : Type u) [Field k] (R : CommRingCat.{u}) [IsNoetherianRing R]
    (j : Spec R ⟶ projectiveThreeSpace k) [IsOpenImmersion j]
    (F : (projectiveThreeSpace k).Modules) [F.IsQuasicoherent]
    [Module.Finite R (affineSections (F.restrict j))]
    [Module.IsReflexive R (affineSections (F.restrict j))],
    ∃ (n m : ℕ) (A : Matrix (Fin m) (Fin n) R),
      Nonempty (F.restrict j ≅ tilde (ModuleCat.of R (LinearMap.ker (Matrix.toLin' A)))) := by
  sorry

end OMA.S_mo_296183
