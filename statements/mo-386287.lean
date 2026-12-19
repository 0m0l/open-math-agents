import Mathlib

/-!
# Completeness of the Beppo-Levi curl quotient

Source: https://mathoverflow.net/questions/386287 (GaC, 2021-03-12; CC BY-SA).
Credit: @Toolbloxindex

The claim is that the quotient of locally square-integrable real vector fields with square-integrable distributional curl by gradients of locally $H^1$ real potentials is a Banach space under the displayed norm.

My question is whether or not this is a Banach space equipped with the norm:

$$\| [\mathbf u] \|_V = \left( \int_{\mathbb R^3} |\operatorname{curl} \mathbf u|^2 \right)^{1/2}. $$

Conventions: Space and vector values are Euclidean `ℝ³` with coordinates indexed by `Fin 3` in the order 0, 1, 2 and with the standard orientation. The curl cycles through these indices modulo 3. All integrals use Lebesgue volume. Local square integrability uses `MemLp` of exponent 2 on every compact restriction. Global square integrability uses the almost-everywhere classes of `Lp` of exponent 2. Distributional derivatives are tested against all scalar smooth compactly supported `TestFunction`s on the whole space, with partials in the coordinate basis. A locally $H^1$ potential is locally square integrable with a locally square-integrable weak gradient. The quotient is represented by the gradient cosets as sets of fields, so almost-everywhere equal representatives give the same coset. The real normed-space structure uses the quotient zero, addition and scalar multiplication, and completeness is `CompleteSpace` for its norm uniformity.

Not stated here: The proposed Poincaré argument and regularity observation for distributional potentials, the divergence condition on a limit of curls and its distributional vector potential, and the proposed convergence of representatives in local $L^2$.
-/

namespace OMA.S_mo_386287

open MeasureTheory

/-- The Euclidean domain and vector codomain. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Scalar smooth compactly supported test functions on the whole domain. -/
abbrev Test := TestFunction (⊤ : TopologicalSpace.Opens Space) ℝ ⊤

/-- Square integrability with respect to volume on each compact subset. -/
def LocallySquareIntegrable {F : Type*} [NormedAddCommGroup F] (f : Space → F) : Prop :=
  ∀ K : Set Space, (IsCompact K → MemLp f 2 (volume.restrict K))

/-- The coordinate partial derivative of a test function. -/
noncomputable def testPartial (i : Fin 3) (φ : Test) (x : Space) : ℝ :=
  fderiv ℝ (⇑φ) x (EuclideanSpace.single i 1)

/-- The distributional curl of a locally square-integrable field, tested componentwise. -/
def HasWeakCurl (u : Space → Space) (g : Lp Space 2 (volume : Measure Space)) : Prop :=
  ∀ (φ : Test) (i : Fin 3),
    (∫ x, (g x) i * φ x) =
      (∫ x, (u x) (i + 1) * testPartial (i + 2) φ x -
        (u x) (i + 2) * testPartial (i + 1) φ x)

/-- A locally square-integrable field together with its global square-integrable curl. -/
structure CurlField where
  field : Space → Space
  curl : Lp Space 2 (volume : Measure Space)
  localField : LocallySquareIntegrable field
  weakCurl : HasWeakCurl field curl

/-- A locally square-integrable potential and its locally square-integrable weak gradient. -/
def IsLocalSobolevGradient (p : Space → ℝ) (v : Space → Space) : Prop :=
  LocallySquareIntegrable p ∧ LocallySquareIntegrable v ∧
    ∀ (φ : Test) (i : Fin 3),
      (∫ x, (v x) i * φ x) = -(∫ x, p x * testPartial i φ x)

/-- The fields differing from the given field by the weak gradient of an H¹_loc potential. -/
def gradientCoset (u : Space → Space) : Set (Space → Space) :=
  {v | ∃ p : Space → ℝ, IsLocalSobolevGradient p (v - u)}

/-- The quotient carrier, consisting of the gradient cosets of the admitted fields. -/
def CurlQuotient : Set (Set (Space → Space)) :=
  Set.range (fun u : CurlField => gradientCoset u.field)

/-- The quotient class of a field with its distributional curl. -/
def classOf : CurlField → CurlQuotient :=
  Set.rangeFactorization (fun u : CurlField => gradientCoset u.field)

theorem main :
    ∃ (group : NormedAddCommGroup CurlQuotient),
      letI : NormedAddCommGroup CurlQuotient := group
      ∃ (space : NormedSpace ℝ CurlQuotient),
        letI : NormedSpace ℝ CurlQuotient := space
        CompleteSpace CurlQuotient ∧
          ((0 : CurlQuotient).val = gradientCoset 0) ∧
          (∀ u v : CurlField, (classOf u + classOf v).val = gradientCoset (u.field + v.field)) ∧
          (∀ (c : ℝ) (u : CurlField), (c • classOf u).val = gradientCoset (c • u.field)) ∧
          (∀ u : CurlField, ‖classOf u‖ = Real.sqrt (∫ x, ‖u.curl x‖ ^ 2)) := by
  sorry

end OMA.S_mo_386287
