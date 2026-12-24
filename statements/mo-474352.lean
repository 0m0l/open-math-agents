import Mathlib

/-!
# Is there a differential form which corresponds to an eigenvalue of the homomorphism in cohomology?

Source: https://mathoverflow.net/questions/474352
Asked by Andrey Ryabichev.
Credit: @chenyangsu

Let `M` be a closed manifold and `f : M → M` a diffeomorphism. Suppose that
`f^* : H^k(M; ℝ) → H^k(M; ℝ)` has a real eigenvalue `λ`. Does there always exist
a closed, not exact differential form `α ∈ Ω^k(M)` such that `f₁^* α = λ α` for some
diffeomorphism `f₁` homotopic to `f`?

The theorem states the affirmative answer for every closed manifold, every
diffeomorphism, every degree `k` and every real eigenvalue.

Conventions.
* A closed manifold is a compact, Hausdorff, second-countable smooth manifold without
  boundary, modeled on `ℝⁿ` for some `n`. Connectedness is not assumed. This loses
  nothing: if `f` permutes the components, the question for `M` reduces to the question
  for the return map of `f` on one component, since a real eigenvalue `λ` of `f^*` gives
  the eigenvalue `λ^m` of the return map when the cycle of components has length `m`.
* `λ ∈ ℝ`, as the asker confirmed in a reply to Greg Friedman.
* A `k`-form is a field of alternating `k`-linear forms on the tangent spaces. It is
  smooth when its pullback along the inverse of the chart at each point is smooth on the
  chart image. Exterior derivatives are computed in these charts with Mathlib's
  `extDeriv`; this is chart independent because `d` commutes with pullback.
* A form is closed when it is smooth and its exterior derivative vanishes in every chart.
  A `(k+1)`-form is exact when it equals `dβ` in every chart for a smooth `k`-form `β`.
  The only exact `0`-form is `0`, since `Ω^{-1}(M) = 0`.
* `f^*` is pointwise composition with the tangent map `mfderiv f`.
* `λ` is an eigenvalue of `f^*` on de Rham cohomology `H^k(M; ℝ)` exactly when some
  closed, not exact `k`-form `η` has `f^* η - λ η` exact, that is `f^* [η] = λ [η]` with
  `[η] ≠ 0`. The hypothesis is stated in this form, so no quotient type is needed.
  De Rham's theorem identifies this with `H^k(M; ℝ)` in the question.
* Diffeomorphisms are Mathlib `Diffeomorph`s of class `C^∞`. Homotopic means homotopic as
  continuous maps (`ContinuousMap.Homotopic`). For smooth maps of closed manifolds this is
  the same as smoothly homotopic, by Whitney approximation. The question asks only that
  `f₁` be a diffeomorphism homotopic to `f`, not that the homotopy pass through
  diffeomorphisms.
* The identity `f₁^* α = λ α` holds pointwise as forms, not merely in cohomology.
-/

namespace OMA.S_mo_474352

open scoped Manifold ContDiff

universe u

/-- The model space `ℝⁿ`. -/
abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

section Forms

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]

/-- A field of alternating `k`-linear forms on the tangent spaces of `M`. -/
abbrev Form (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (Model n) M] (k : ℕ) :=
  (x : M) → ContinuousAlternatingMap ℝ (TangentSpace 𝓘(ℝ, Model n) x) ℝ (Fin k)

/-- The pullback of a form along the inverse of the chart at `x`, as a function on `ℝⁿ`.
It is meaningful on the chart image `(extChartAt 𝓘(ℝ, Model n) x).target`. -/
noncomputable def formInChart {k : ℕ} (η : Form n M k) (x : M) (y : Model n) :
    Model n [⋀^Fin k]→L[ℝ] ℝ :=
  let chart := extChartAt 𝓘(ℝ, Model n) x
  (η (chart.symm y)).compContinuousLinearMap
    (mfderivWithin 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) chart.symm chart.target y)

/-- A form is smooth when all its chart expressions are smooth on the chart images. -/
def IsSmoothForm {k : ℕ} (η : Form n M k) : Prop :=
  ∀ x : M, ContDiffOn ℝ ∞ (formInChart η x) (extChartAt 𝓘(ℝ, Model n) x).target

/-- A form is closed when it is smooth and its exterior derivative vanishes in every chart. -/
def IsClosedForm {k : ℕ} (η : Form n M k) : Prop :=
  IsSmoothForm η ∧ ∀ x : M, ∀ y ∈ (extChartAt 𝓘(ℝ, Model n) x).target,
    extDeriv (formInChart η x) y = 0

/-- A form is exact when it is the exterior derivative of a smooth form of one degree less.
In degree `0` only the zero form is exact. -/
def IsExactForm : {k : ℕ} → Form n M k → Prop
  | 0, η => η = 0
  | k + 1, η => ∃ β : Form n M k, IsSmoothForm β ∧
      ∀ x : M, ∀ y ∈ (extChartAt 𝓘(ℝ, Model n) x).target,
        formInChart η x y = extDeriv (formInChart β x) y

/-- Pullback of a form along a map `g : M → M`, using the tangent map `mfderiv g`. -/
noncomputable def pullback {k : ℕ} (g : M → M) (η : Form n M k) : Form n M k :=
  fun x => (η (g x)).compContinuousLinearMap (mfderiv 𝓘(ℝ, Model n) 𝓘(ℝ, Model n) g x)

end Forms

/-- A diffeomorphism viewed as a continuous map, for homotopies. -/
noncomputable def Diffeomorph.toC {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (Model n) M]
    (g : M ≃ₘ⟮𝓘(ℝ, Model n), 𝓘(ℝ, Model n)⟯ M) : C(M, M) :=
  ⟨g, g.continuous⟩

theorem main :
    ∀ (n : ℕ) (M : Type u) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ, Model n) ∞ M]
      (f : M ≃ₘ⟮𝓘(ℝ, Model n), 𝓘(ℝ, Model n)⟯ M) (k : ℕ) (lam : ℝ),
      (∃ η : Form n M k, IsClosedForm η ∧ ¬ IsExactForm η ∧
        IsExactForm (pullback f η - lam • η)) →
      ∃ α : Form n M k, IsClosedForm α ∧ ¬ IsExactForm α ∧
        ∃ f₁ : M ≃ₘ⟮𝓘(ℝ, Model n), 𝓘(ℝ, Model n)⟯ M,
          ContinuousMap.Homotopic (Diffeomorph.toC f) (Diffeomorph.toC f₁) ∧
          pullback f₁ α = lam • α := by
  sorry

end OMA.S_mo_474352
