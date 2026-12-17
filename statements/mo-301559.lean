import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Formalization of MathOverflow 301559

Does a Sobolev map `f in W^{1,p}(Omega, R^d)` (`d >= 3`, `2 <= k <= d - 1`, at least one of
`k, d` odd, `p >= 1`) satisfying `det df > 0` a.e. and `Lambda^k df` smooth have to be smooth
on all of `Omega`?

We formalize the negative resolution of this question across every admissible `(d, k, p)`.
-/

namespace OMA.S_mo_301559

open scoped ENNReal

/-- Pullback on continuous alternating `k`-forms induced by a continuous linear endomorphism `A`.
In the standard coordinate basis of alternating `k`-forms, its matrix entries are the `k x k`
minors of `A` (the transpose of `Lambda^k A`), so smoothness of `x |-> extPowerPullback k (df x)`
is equivalent to smoothness of all `k x k` minors of `df`. -/
noncomputable def extPowerPullback {d : ℕ} (k : ℕ)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    (EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) [⋀^Fin k]→L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun ω => ω.compContinuousLinearMap A
      map_add' := fun ω₁ ω₂ => by ext v; rfl
      map_smul' := fun c ω => by ext v; rfl }
    (‖A‖ ^ k)
    (fun ω => by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
      calc
        ‖(ω.compContinuousLinearMap A) v‖
            = ‖ω (A ∘ v)‖ := rfl
        _ ≤ ‖ω‖ * ∏ i : Fin k, ‖A (v i)‖ := ω.le_opNorm _
        _ ≤ ‖ω‖ * ∏ i : Fin k, (‖A‖ * ‖v i‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg ω)
            refine Finset.prod_le_prod (fun i _ => norm_nonneg _) (fun i _ => A.le_opNorm _)
        _ = ‖A‖ ^ k * ‖ω‖ * ∏ i : Fin k, ‖v i‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            ring)

/-- Weak derivative relation on an open set `Omega` tested against all smooth compactly supported
functions `phi in C_c^infty(Omega, R)`. -/
def IsWeakFDeriv {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (df : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Prop :=
  ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
    ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ v : EuclideanSpace ℝ (Fin d),
      ∫ x in Ω, fderiv ℝ φ x v • f x = - ∫ x in Ω, φ x • df x v

/-- Membership of `f` in the Sobolev space `W^{1,p}(Omega, R^d)` with weak derivative `df`. -/
def IsSobolevW1p {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (p : ℝ≥0∞)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (df : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Prop :=
  MeasureTheory.MemLp f p (MeasureTheory.volume.restrict Ω) ∧
  MeasureTheory.MemLp df p (MeasureTheory.volume.restrict Ω) ∧
  IsWeakFDeriv Ω f df

/-- Main theorem refuting smoothness for every admissible dimension `d >= 3`, exterior degree
`2 <= k <= d - 1` (with `k` or `d` odd), and Sobolev exponent `1 <= p <= infty`. -/
theorem main :
    ∀ (d k : ℕ), 3 ≤ d → 2 ≤ k → k ≤ d - 1 → (Odd k ∨ Odd d) →
    ∀ (p : ℝ≥0∞), (1 : ℝ≥0∞) ≤ p →
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin d)))
      (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (df : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      IsOpen Ω ∧ Ω.Nonempty ∧
      IsSobolevW1p Ω p f df ∧
      (∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), 0 < (df x).det) ∧
      ContDiffOn ℝ ⊤ (fun x => extPowerPullback k (df x)) Ω ∧
      ¬ ContDiffOn ℝ ⊤ f Ω := by sorry

end OMA.S_mo_301559
