import Mathlib

/-!
# Is a smooth projective variety over `ℂ` dominated by a ball?

Source: https://mathoverflow.net/questions/463887

Suppose that `X` is a smooth projective variety of dimension `d` over the complex numbers `ℂ`.
Is it true that there exists a surjective holomorphic (possibly ramified) morphism
`f : Δ_d → X`, where `Δ_d = {z ∈ ℂ^d | ‖z‖ < 1}` is the open unit ball in `ℂ^d`?

Formalization notes:
* Complex schemes are modeled over `Spec ℂ`, projective space `ℙⁿ_ℂ` as `Proj ℂ[x₀, …, x_n]`,
  and a smooth projective variety of dimension `d` as an integral `ℂ`-scheme admitting a closed
  immersion into `ℙⁿ_ℂ` over `Spec ℂ` for some `n`, smooth over `Spec ℂ`, with
  `topologicalKrullDim X = d`.
* The complex analytic topology on `X(ℂ)` is the initial topology making local regular functions
  continuous to `ℂ`.
* A map `f : Δ_d → X(ℂ)` is holomorphic if around every point `z ∈ Δ_d` there are an open
  neighborhood `U ⊆ Δ_d` of `z` and an open subscheme `V ⊆ X` such that `f(U) ⊆ V(ℂ)` and
  `w ↦ g(f w)` is complex-differentiable on `U` for every regular function `g ∈ Γ(X, V)`.
-/

namespace OMA.S_mo_463887

open AlgebraicGeometry CategoryTheory

noncomputable section

/-- The base scheme `Spec ℂ`. -/
def baseC : Scheme.{0} :=
  Spec (CommRingCat.of ℂ)

/-- Complex projective `n`-space `ℙⁿ_ℂ = Proj ℂ[x₀, …, x_n]`. -/
def projC (n : ℕ) : Scheme.{0} :=
  @Proj _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) MvPolynomial.gradedAlgebra

/-- The structure morphism `ℙⁿ_ℂ ⟶ Spec ℂ`. -/
def projCStruct (n : ℕ) : projC n ⟶ baseC :=
  @Proj.toSpecZero _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
      MvPolynomial.gradedAlgebra ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)))

/-- A `ℂ`-scheme `(X, sX)` is a smooth complex projective variety of dimension `d` if it is
integral, smooth over `Spec ℂ`, admits a closed immersion into `ℙⁿ_ℂ` over `Spec ℂ` for some `n`,
and has topological Krull dimension `d`. -/
def IsSmoothProjVarietyOfDim (X : Scheme.{0}) (sX : X ⟶ baseC) (d : ℕ) : Prop :=
  IsIntegral X ∧ Smooth sX ∧ topologicalKrullDim X = (d : WithBot ℕ∞) ∧
    ∃ (n : ℕ) (i : X ⟶ projC n), IsClosedImmersion i ∧ i ≫ projCStruct n = sX

/-- The set of `ℂ`-points `X(ℂ) = Hom_{Spec ℂ}(Spec ℂ, X)`. -/
def ComplexPts {X : Scheme.{0}} (sX : X ⟶ baseC) : Type :=
  {x : baseC ⟶ X // x ≫ sX = 𝟙 baseC}

/-- Evaluation of a local regular function `g ∈ Γ(X, V)` at a complex point `x ∈ V(ℂ)`. -/
def evalReg {X : Scheme.{0}} {sX : X ⟶ baseC}
    (V : X.Opens) (g : Γ(X, V)) (x : ComplexPts sX) (hx : ⊤ ≤ x.1 ⁻¹ᵁ V) : ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom ((x.1.appLE V ⊤ hx).hom g)

/-- The open Euclidean unit ball `Δ_d = {z ∈ ℂ^d | ∑ |z_i|^2 < 1}`. -/
def openBall (d : ℕ) : Type :=
  {z : EuclideanSpace ℂ (Fin d) // ‖z‖ < 1}

/-- A map `f : Δ_d → X(ℂ)` is holomorphic if locally every local regular function on `X` pulls
back to a complex-differentiable function on an open neighborhood in `ℂ^d`. -/
def IsHolomorphic {X : Scheme.{0}} {sX : X ⟶ baseC} {d : ℕ}
    (f : openBall d → ComplexPts sX) : Prop :=
  ∀ z : openBall d,
    ∃ (U : Set (EuclideanSpace ℂ (Fin d))) (V : X.Opens),
      IsOpen U ∧ z.1 ∈ U ∧
      (∀ w ∈ U, ∃ hw : ‖w‖ < 1, ⊤ ≤ (f ⟨w, hw⟩).1 ⁻¹ᵁ V) ∧
      ∀ (g : Γ(X, V)),
        DifferentiableOn ℂ
          (fun w : EuclideanSpace ℂ (Fin d) =>
            open Classical in
            if h : ∃ hw : ‖w‖ < 1, ⊤ ≤ (f ⟨w, hw⟩).1 ⁻¹ᵁ V then
              evalReg V g (f ⟨w, h.1⟩) h.2
            else 0)
          U

/-- Every smooth complex projective variety `X` of dimension `d` admits a surjective holomorphic
map from the open unit ball `Δ_d` to `X(ℂ)`. -/
theorem main :
    ∀ (X : Scheme.{0}) (sX : X ⟶ baseC) (d : ℕ),
      IsSmoothProjVarietyOfDim X sX d →
      ∃ f : openBall d → ComplexPts sX,
        IsHolomorphic f ∧ Function.Surjective f := by
  sorry

end

end OMA.S_mo_463887
