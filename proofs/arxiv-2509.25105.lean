import OMAStatements.S_arxiv_2509_25105
import Mathlib

open MeasureTheory
open scoped ContDiff

namespace P14J6A2509

open OMA.S_arxiv_2509_25105

theorem diff_of {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  hf.differentiable (by simp)

theorem cont_cd {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    Continuous (fun x => coordDeriv i f x) := by
  unfold coordDeriv
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

theorem cd_mul {f g : Space → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (i : Fin 3)
    (x : Space) :
    coordDeriv i (fun y => f y * g y) x = coordDeriv i f x * g x + f x * coordDeriv i g x := by
  unfold coordDeriv
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

theorem cd_sum {f : Fin 3 → Space → ℝ} (hf : ∀ j, Differentiable ℝ (f j)) (i : Fin 3) (x : Space) :
    coordDeriv i (fun y => ∑ j, f j y) x = ∑ j, coordDeriv i (f j) x := by
  unfold coordDeriv
  rw [fderiv_fun_sum (fun j _ => hf j x)]
  simp [ContinuousLinearMap.sum_apply]

theorem div_zero (F : Fin 3 → Space → ℝ) (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hp : ∀ i, UnitPeriodic (F i)) :
    ∫ x in Set.Icc (0 : Space) 1, ∑ i, coordDeriv i (F i) x = 0 := by
  have h := integral_divergence_of_hasFDerivAt_off_countable' (n := 2) (0 : Space) 1 zero_le_one F
    (fun i x => fderiv ℝ (F i) x) ∅ Set.countable_empty (fun i => (hF i).continuous.continuousOn)
    (fun x _ i => ((diff_of (hF i)) x).hasFDerivAt)
    ((continuous_finset_sum _ (fun i _ => cont_cd (hF i) i)).integrableOn_Icc)
  unfold coordDeriv
  rw [h]
  apply Finset.sum_eq_zero
  intro i _
  rw [sub_eq_zero]
  congr 1
  funext y
  have := hp i i (Fin.insertNth i (0 : ℝ) y)
  simp only [Fin.insertNth_apply_same, zero_add, Fin.update_insertNth] at this
  simpa using this

end P14J6A2509

open P14J6A2509 OMA.S_arxiv_2509_25105 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25105.main := by
  intro u v w hu hv hw pu pv pw hdiv
  have hφd : ContDiff ℝ ∞ (fun y => ∑ j, v j y * w j y) :=
    ContDiff.sum (fun j _ => (hv j).mul (hw j))
  have hφp : UnitPeriodic (fun y => ∑ j, v j y * w j y) := by
    intro i x
    simp only [pv _ i x, pw _ i x]
  have hF : ∀ i, ContDiff ℝ ∞ (fun y => u i y * ∑ j, v j y * w j y) := fun i => (hu i).mul hφd
  have hFp : ∀ i, UnitPeriodic (fun y => u i y * ∑ j, v j y * w j y) := by
    intro i j x
    simp only [pu i j x, pv _ j x, pw _ j x]
  have h0 := div_zero (fun i y => u i y * ∑ j, v j y * w j y) hF hFp
  have hpt : ∀ x, ∑ i, coordDeriv i (fun y => u i y * ∑ j, v j y * w j y) x =
      (∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x) +
        (∑ i, u i x * ∑ j, w j x * coordDeriv i (v j) x) := by
    intro x
    have hdφ : ∀ i, coordDeriv i (fun y => ∑ j, v j y * w j y) x =
        ∑ j, (v j x * coordDeriv i (w j) x + w j x * coordDeriv i (v j) x) := by
      intro i
      rw [cd_sum (f := fun j y => v j y * w j y) (fun j => (diff_of (hv j)).mul (diff_of (hw j))) i x]
      apply Finset.sum_congr rfl
      intro j _
      rw [cd_mul (diff_of (hv j)) (diff_of (hw j))]
      ring
    have hm : ∀ i, coordDeriv i (fun y => u i y * ∑ j, v j y * w j y) x =
        coordDeriv i (u i) x * (∑ j, v j x * w j x) +
          u i x * coordDeriv i (fun y => ∑ j, v j y * w j y) x :=
      fun i => cd_mul (diff_of (hu i)) (diff_of hφd) i x
    rw [Finset.sum_congr rfl (fun i _ => hm i), Finset.sum_add_distrib, ← Finset.sum_mul, hdiv x,
      zero_mul, zero_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hdφ i, ← mul_add, ← Finset.sum_add_distrib]
  have cA : Continuous (fun x => ∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x) :=
    continuous_finset_sum _ (fun i _ => (hu i).continuous.mul
      (continuous_finset_sum _ (fun j _ => (hv j).continuous.mul (cont_cd (hw j) i))))
  have cB : Continuous (fun x => ∑ i, u i x * ∑ j, w j x * coordDeriv i (v j) x) :=
    continuous_finset_sum _ (fun i _ => (hu i).continuous.mul
      (continuous_finset_sum _ (fun j _ => (hw j).continuous.mul (cont_cd (hv j) i))))
  have hsum : (∫ x in Set.Icc (0 : Space) 1, ∑ i, u i x * ∑ j, v j x * coordDeriv i (w j) x) +
      (∫ x in Set.Icc (0 : Space) 1, ∑ i, u i x * ∑ j, w j x * coordDeriv i (v j) x) = 0 := by
    rw [← integral_add cA.integrableOn_Icc cB.integrableOn_Icc, ← h0]
    congr 1
    funext x
    exact (hpt x).symm
  unfold convection
  linarith
