import Mathlib

/-!
Source: https://mathoverflow.net/questions/278834

The question asks whether the sharp Hölder exponent in the
Sobolev–Lorentz embedding admits a positive logarithmic improvement
when the Lorentz index q is smaller than p.

The statement uses the Euclidean space of dimension n via an
orthonormal basis, with Lebesgue measure up to normalization. The
integer-order Sobolev space uses weak coordinate derivatives through
order s. Lorentz membership uses the distribution-function integral.
The Hölder exponent is the usual noninteger Sobolev exponent
alpha = s - n/p - r, with zero < alpha < one. The logarithmic factor
is log of the reciprocal of the separation. The proposed estimate
allows its constant to depend on the function and the distance cutoff,
and is stated for a continuous representative of each derivative.

The MathOverflow reply suggests a negative answer by scaling without
giving a counterexample or a proof for individual functions.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_278834

open MeasureTheory Set
open scoped ENNReal

def LorentzMem {E : Type} [MeasurableSpace E] (μ : Measure E) (p q : ℝ)
    (u : E → ℝ) : Prop :=
  AEMeasurable u μ ∧
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (q - 1)) *
      (μ {x | t < ‖u x‖}) ^ (q / p)) < ∞

def WeakPartial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (μ : Measure E) (e : E) (u v : E → ℝ) : Prop :=
  ∀ φ : E → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) φ → HasCompactSupport φ →
    (∫ x, u x * fderiv ℝ φ x e ∂μ) = - (∫ x, v x * φ x ∂μ)

def SobolevLorentz {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {n : ℕ} (μ : Measure E) (b : OrthonormalBasis (Fin n) ℝ E)
    (s : ℕ) (p q : ℝ) (u : List (Fin n) → E → ℝ) : Prop :=
  (∀ l : List (Fin n), l.length ≤ s → LocallyIntegrable (u l) μ ∧ LorentzMem μ p q (u l)) ∧
  ∀ (l : List (Fin n)) (i : Fin n), l.length < s → WeakPartial μ (b i) (u l) (u (i :: l))

def LogHolder {E : Type} [MetricSpace E] (α β : ℝ) (v : E → ℝ) : Prop :=
  Continuous v ∧ ∀ C : ℝ, 0 < C → C < 1 → ∃ M : ℝ, 0 ≤ M ∧
    ∀ x y : E, 0 < dist x y → dist x y ≤ C →
      |v x - v y| * (Real.log (dist x y)⁻¹) ^ β ≤ M * (dist x y) ^ α

theorem main :
    ∀ (n : ℕ) (_ : 0 < n) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
      (b : OrthonormalBasis (Fin n) ℝ E) (s r : ℕ) (p q α : ℝ),
      1 ≤ q → q < p → 0 < α → α < 1 → α = (s : ℝ) - (n : ℝ) / p - (r : ℝ) →
      ∃ β : ℝ, 0 < β ∧ ∀ u : List (Fin n) → E → ℝ,
        SobolevLorentz μ b s p q u → ∀ l : List (Fin n), l.length = r →
          ∃ v : E → ℝ, v =ᵐ[μ] u l ∧ LogHolder α β v := by
  sorry

end OMA.S_mo_278834
