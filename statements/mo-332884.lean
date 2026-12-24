import Mathlib

/-!
# Zero in the discrete spectrum of the Gribov operator

Source: https://mathoverflow.net/questions/332884

We use the case of the compact Lie algebra su(2) explicitly invited in the
question. In a basis with the cross-product bracket it is Euclidean three
space. The operator acts on the whole of real four-dimensional Euclidean
space, with its Lebesgue measure.
-/

open MeasureTheory
open scoped ENNReal NNReal

namespace OMA.S_mo_332884

abbrev Space := EuclideanSpace ℝ (Fin 4)
abbrev Coeff := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev Hilbert := Lp Coeff 2 (volume : Measure Space)

def lieBracket (a b : Coeff) : Coeff :=
  WithLp.toLp 2 (crossProduct (WithLp.ofLp a) (WithLp.ofLp b))

noncomputable def coordinateDerivative (j : Fin 4) (f : Space → Coeff) (x : Space) : Coeff :=
  fderiv ℝ f x (EuclideanSpace.single j 1)

noncomputable def gribov (A : Fin 4 → Space → Coeff) (f : Space → Coeff)
    (x : Space) : Coeff :=
  ∑ j, (-coordinateDerivative j (coordinateDerivative j f) x + lieBracket (A j x) (coordinateDerivative j f x))

def RapidDecay (f : Space → Coeff) : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, (1 + ‖x‖)^n * ‖f x‖ ≤ C

def CoulombGauge (A : Fin 4 → Space → Coeff) : Prop :=
  ∀ x, (∑ j, coordinateDerivative j (A j) x) = 0

structure Realization (A : Fin 4 → Space → Coeff) where
  domain : Submodule ℝ Hilbert
  operator : domain →ₗ[ℝ] Hilbert
  extendsTests : ∀ f : Space → Coeff, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f → HasCompactSupport f →
    ∃ u : domain, (u.val : Space → Coeff) =ᵐ[volume] f ∧
      (operator u : Space → Coeff) =ᵐ[volume] gribov A f

noncomputable def shifted {A : Fin 4 → Space → Coeff} (T : Realization A) (r : ℝ) :
    T.domain →ₗ[ℝ] Hilbert :=
  T.operator - r • T.domain.subtype

def inRealSpectrum {A : Fin 4 → Space → Coeff} (T : Realization A) (r : ℝ) : Prop :=
  ¬ ∃ inv : Hilbert →L[ℝ] Hilbert,
    (∀ u, inv (shifted T r u) = u.val) ∧ Function.Surjective (shifted T r)

def SelfAdjoint {A : Fin 4 → Space → Coeff} (T : Realization A) : Prop :=
  ∀ v w : Hilbert,
    (∀ u : T.domain, inner ℝ (T.operator u) v = inner ℝ u.val w) ↔
      ∃ u : T.domain, u.val = v ∧ T.operator u = w

def zeroInDiscreteSpectrum {A : Fin 4 → Space → Coeff} (T : Realization A) : Prop :=
  (∃ u : T.domain, u ≠ 0 ∧ T.operator u = 0) ∧
  FiniteDimensional ℝ (LinearMap.ker T.operator) ∧
  ∃ ε > 0, ∀ r : ℝ, |r| < ε → inRealSpectrum T r → r = 0

theorem main :
    ∃ (A : Fin 4 → Space → Coeff), (∀ j, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (A j) ∧ RapidDecay (A j)) ∧
      CoulombGauge A ∧ ∃ T : Realization A, SelfAdjoint T ∧ zeroInDiscreteSpectrum T := by
  sorry

end OMA.S_mo_332884
