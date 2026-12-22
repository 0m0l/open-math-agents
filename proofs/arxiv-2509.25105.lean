import OMAStatements.S_arxiv_2509_25105
import Mathlib

open scoped ContDiff
open MeasureTheory
open OMA.S_arxiv_2509_25105

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25105.main := by
  intro u v w hu hv hw pu pv pw hdiv
  have du : ∀ i, Differentiable ℝ (u i) := fun i => (hu i).differentiable (by simp)
  have dv : ∀ i, Differentiable ℝ (v i) := fun i => (hv i).differentiable (by simp)
  have dw : ∀ i, Differentiable ℝ (w i) := fun i => (hw i).differentiable (by simp)
  set f : Fin 3 → Space → ℝ := fun i x => u i x * ∑ j, v j x * w j x with hfdef
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := fun i =>
    (hu i).mul (ContDiff.sum fun j _ => (hv j).mul (hw j))
  have key : ∀ x, ∑ i, fderiv ℝ (f i) x (Pi.single i 1)
      = (∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x)
        + (∑ i, u i x * ∑ j, w j x * coordDeriv i (v j) x) := by
    intro x
    have h1 : ∀ i, fderiv ℝ (f i) x (Pi.single i 1)
        = u i x * (∑ j, (v j x * coordDeriv i (w j) x + w j x * coordDeriv i (v j) x))
          + (∑ j, v j x * w j x) * coordDeriv i (u i) x := by
      intro i
      have hs : HasFDerivAt (fun y => ∑ j, v j y * w j y)
          (∑ j, (v j x • fderiv ℝ (w j) x + w j x • fderiv ℝ (v j) x)) x :=
        HasFDerivAt.fun_sum (fun j _ => (dv j x).hasFDerivAt.mul (dw j x).hasFDerivAt)
      have h2 : HasFDerivAt (f i)
          (u i x • (∑ j, (v j x • fderiv ℝ (w j) x + w j x • fderiv ℝ (v j) x))
            + (∑ j, v j x * w j x) • fderiv ℝ (u i) x) x :=
        (du i x).hasFDerivAt.mul hs
      rw [h2.fderiv]
      simp [coordDeriv, ContinuousLinearMap.sum_apply]
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, ← Finset.mul_sum,
      hdiv x, mul_zero, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_add_distrib, mul_add]
  have cd : ∀ (g : Space → ℝ), ContDiff ℝ ∞ g → ∀ i, Continuous (fun x => coordDeriv i g x) := by
    intro g hg i
    exact (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  have c1 : Continuous (fun x => ∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x) :=
    continuous_finset_sum _ fun i _ => (hu i).continuous.mul
      (continuous_finset_sum _ fun j _ => (hv j).continuous.mul (cd _ (hw j) i))
  have c2 : Continuous (fun x => ∑ i, u i x * ∑ j, w j x * coordDeriv i (v j) x) :=
    continuous_finset_sum _ fun i _ => (hu i).continuous.mul
      (continuous_finset_sum _ fun j _ => (hw j).continuous.mul (cd _ (hv j) i))
  have i1 : IntegrableOn (fun x => ∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x)
      (Set.Icc (0 : Space) 1) := c1.continuousOn.integrableOn_compact isCompact_Icc
  have i2 : IntegrableOn (fun x => ∑ i, u i x * ∑ j, w j x * coordDeriv i (v j) x)
      (Set.Icc (0 : Space) 1) := c2.continuousOn.integrableOn_compact isCompact_Icc
  have Hi : IntegrableOn (fun x => ∑ i, fderiv ℝ (f i) x (Pi.single i 1))
      (Set.Icc (0 : Space) 1) := by
    simp only [key]
    exact i1.add i2
  have hle : (0 : Space) ≤ 1 := fun _ => zero_le_one
  have h := integral_divergence_of_hasFDerivAt_off_countable' (n := 2)
    (0 : Space) (1 : Space) hle f (fun i x => fderiv ℝ (f i) x) ∅ Set.countable_empty
    (fun i => (hf i).continuous.continuousOn)
    (fun x _ i => ((hf i).differentiable (by simp) x).hasFDerivAt) Hi
  have hz : (∫ x in Set.Icc (0 : Space) 1, ∑ i, fderiv ℝ (f i) x (Pi.single i 1)) = 0 := by
    rw [h]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [sub_eq_zero]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    have hp : UnitPeriodic (f i) := by
      intro k x
      simp only [hfdef, pu i k x, pv _ k x, pw _ k x]
    have := hp i (Fin.insertNth (α := fun _ => ℝ) i 0 y)
    rw [Fin.insertNth_apply_same, Fin.update_insertNth, zero_add] at this
    exact this
  simp only [key] at hz
  rw [integral_add i1 i2] at hz
  unfold convection
  linarith
