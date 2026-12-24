import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# Finding two hypersurfaces of the same degree that intersect `X / F_q` smoothly

Source: https://mathoverflow.net/questions/242320

Let `X` be a smooth projective variety over a finite field `k`. By Poonen's Bertini theorem over
finite fields, one can find a smooth geometrically integral hypersurface `S` of sufficiently large
degree `d` such that `X ∩ S` is smooth, and applying this again to `X ∩ S` yields a smooth
geometrically integral hypersurface `T` of some degree `e` such that `X ∩ S ∩ T` is smooth.

The question asks whether one can always choose such smooth geometrically integral hypersurfaces
`S` and `T` of the *same* degree `d` (with `X ∩ S` and `X ∩ S ∩ T` smooth, and indeed `X ∩ T`
smooth as well, and `S ≠ T` intersecting `X` properly).

We formalize the affirmative answer for every finite field `k`, every projective dimension `n ≥ 1`
(`ℙ^0_k` has no geometrically integral hypersurfaces of positive degree), and every smooth
projective variety `i : X ↪ ℙ^n_k` (an integral closed subscheme of `ℙ^n_k = Proj k[X_0, ..., X_n]`
that is smooth over `k`).
-/

namespace OMA.S_mo_242320

open AlgebraicGeometry CategoryTheory Limits

universe u

/-- Standard grading by total degree on the homogeneous coordinate ring `k[X_0, ..., X_n]`. -/
abbrev coordGrading (k : Type u) [Field k] (n : ℕ) :
    ℕ → Submodule k (MvPolynomial (Fin (n + 1)) k) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k

/-- Projective `n`-space `ℙ^n_k = Proj k[X_0, ..., X_n]` over `k`. -/
noncomputable abbrev projectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  letI : GradedAlgebra (coordGrading k n) := MvPolynomial.gradedAlgebra
  Proj (coordGrading k n)

/-- The canonical structure morphism `ℙ^n_k ⟶ Spec k`. -/
noncomputable def toBase (k : Type u) [Field k] (n : ℕ) :
    projectiveSpace k n ⟶ Spec (.of k) :=
  letI : GradedAlgebra (coordGrading k n) := MvPolynomial.gradedAlgebra
  Proj.toSpecZero (coordGrading k n) ≫
    Spec.map (CommRingCat.ofHom (algebraMap k (coordGrading k n 0)))

/-- The `j`-th standard affine coordinate chart `D_+(X_j)` of `ℙ^n_k`. -/
noncomputable def coordChart (k : Type u) [Field k] (n : ℕ) (j : Fin (n + 1)) :
    (projectiveSpace k n).affineOpens :=
  letI : GradedAlgebra (coordGrading k n) := MvPolynomial.gradedAlgebra
  ⟨Proj.basicOpen (coordGrading k n) (MvPolynomial.X j),
    .of_isIso (Proj.basicOpenIsoSpec (coordGrading k n)
      (MvPolynomial.X j) (MvPolynomial.isHomogeneous_X k j) Nat.one_pos).hom⟩

/-- The dehomogenized section `f / X_j^d ∈ Γ(ℙ^n_k, D_+(X_j))` of a degree-`d` homogeneous
polynomial `f ∈ k[X_0, ..., X_n]` on the `j`-th coordinate chart. -/
noncomputable def chartSection (k : Type u) [Field k] (n d : ℕ)
    (f : MvPolynomial (Fin (n + 1)) k) (hf : f.IsHomogeneous d) (j : Fin (n + 1)) :
    Γ(projectiveSpace k n, (coordChart k n j).1) :=
  letI : GradedAlgebra (coordGrading k n) := MvPolynomial.gradedAlgebra
  (Proj.basicOpenIsoAway (coordGrading k n) (MvPolynomial.X j)
    (MvPolynomial.isHomogeneous_X k j) Nat.one_pos).hom
    (HomogeneousLocalization.Away.mk (coordGrading k n)
      (MvPolynomial.isHomogeneous_X k j) d f
      ((smul_eq_mul d 1).trans (Nat.mul_one d) |>.symm ▸ (hf : f ∈ coordGrading k n d)))

/-- A morphism `ι : H ⟶ ℙ^n_k` is a projective hypersurface of degree `d` if `d > 0`, `ι` is a
closed immersion, and there is a nonzero degree-`d` homogeneous polynomial `f ∈ k[X_0, ..., X_n]`
whose dehomogenization `f / X_j^d` generates the vanishing ideal of `ι` on every standard chart
`D_+(X_j)` (so `H ↪ ℙ^n_k` is the exact scheme-theoretic hypersurface `V_+(f)`). -/
def IsHypersurfaceOfDegree (k : Type u) [Field k] (n d : ℕ)
    {H : Scheme.{u}} (ι : H ⟶ projectiveSpace k n) : Prop :=
  0 < d ∧ IsClosedImmersion ι ∧
    ∃ (f : MvPolynomial (Fin (n + 1)) k) (hf : f.IsHomogeneous d),
      f ≠ 0 ∧ ∀ j : Fin (n + 1),
        ι.ker.ideal (coordChart k n j) = Ideal.span {chartSection k n d f hf j}

/-- Affirmative answer to MathOverflow 242320: for every finite field `k`, every `n ≥ 1`, and
every smooth projective variety `i : X ↪ ℙ^n_k`, there exist a positive degree `d` and two
distinct smooth geometrically integral hypersurfaces `S, T ↪ ℙ^n_k` of the same degree `d`,
neither containing `X`, such that the scheme-theoretic intersections `X ∩ S`, `X ∩ T`, and
`X ∩ S ∩ T` are all smooth over `k` (with `T` also cutting every component of `X ∩ S` properly). -/
theorem main :
    ∀ (k : Type u) [Field k] [Fintype k] (n : ℕ), 1 ≤ n →
      ∀ (X : Scheme.{u}) [IsIntegral X] (i : X ⟶ projectiveSpace k n) [IsClosedImmersion i],
        Smooth (i ≫ toBase k n) →
        ∃ (d : ℕ) (S T : Scheme.{u})
          (ιS : S ⟶ projectiveSpace k n) (ιT : T ⟶ projectiveSpace k n),
          IsHypersurfaceOfDegree k n d ιS ∧
          IsHypersurfaceOfDegree k n d ιT ∧
          ιS.ker ≠ ιT.ker ∧
          Smooth (ιS ≫ toBase k n) ∧
          GeometricallyIntegral (ιS ≫ toBase k n) ∧
          Smooth (ιT ≫ toBase k n) ∧
          GeometricallyIntegral (ιT ≫ toBase k n) ∧
          ¬ IsIso (pullback.fst i ιS) ∧
          ¬ IsIso (pullback.fst i ιT) ∧
          Dense (Set.range (pullback.fst (pullback.fst i ιS) (pullback.fst i ιT)))ᶜ ∧
          Smooth (pullback.fst i ιS ≫ i ≫ toBase k n) ∧
          Smooth (pullback.fst i ιT ≫ i ≫ toBase k n) ∧
          Smooth (pullback.fst (pullback.fst i ιS) (pullback.fst i ιT) ≫
            pullback.fst i ιS ≫ i ≫ toBase k n) := by
  sorry

end OMA.S_mo_242320
