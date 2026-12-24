import OMAReductions.R_arxiv_2610_06141_R4
import Mathlib
open OMA.S_arxiv_2610_06141 Finset

private noncomputable def cut (c t : ℝ) : ℝ :=
  (if 0 ≤ t then max (|t|-(1-c)) 0 else -max (|t|-(1-c)) 0) / c

private theorem cut_abs {c : ℝ} (hc : 0 < c) (t : ℝ) :
    |cut c t| = max (|t|-(1-c)) 0 / c := by
  unfold cut
  rw [abs_div,abs_of_pos hc]
  split <;> simp [abs_of_nonneg (le_max_right _ (0:ℝ))]

private theorem cut_error {c : ℝ} (hc : 0 < c) (h : c ≤ 1) (t : ℝ) :
    |t - c * cut c t| ≤ 1-c := by
  unfold cut
  rw [mul_div_cancel₀ _ hc.ne']
  by_cases ht : 0 ≤ t
  · rw [if_pos ht,abs_of_nonneg ht]
    rw [abs_le]
    simp only [max_def]
    split <;> constructor <;> linarith
  · rw [if_neg ht,abs_of_neg (lt_of_not_ge ht)]
    rw [abs_le]
    simp only [max_def]
    split <;> constructor <;> linarith

theorem OMA.solution : OMA.R_arxiv_2610_06141_R4.H1 := by
  classical
  rintro N V c L hc ch hl ⟨x,nx,cap⟩ P act small
  let d := Module.finrank ℝ V
  let w (i : Fin d) (k : Fin N) := cut c ((x i).val k)
  have ws (k) : ∑ i, |w i k| ≤ 1 := by
    unfold w
    simp_rw [cut_abs hc]
    rw [← sum_div,div_le_iff₀ hc,one_mul]
    exact cap k
  refine ⟨fun i => P (w i),?_,?_⟩
  · intro i
    have err : ‖(x i).val - c • w i‖ ≤ 1-c := by
      apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr ch)).mpr
      intro k
      rw [Real.norm_eq_abs]
      exact cut_error hc ch _
    have bound := (P.le_opNorm ((x i).val - c • w i)).trans
      (mul_le_mul small err (norm_nonneg _) (by linarith))
    rw [map_sub,map_smul,act] at bound
    have h := (norm_sub_norm_le (x i) (c • P (w i))).trans bound
    rw [nx,norm_smul,Real.norm_eq_abs,abs_of_pos hc] at h
    rw [sub_le_comm,le_div_iff₀ hc]
    linarith
  · intro j
    let a (i : Fin d) : ℝ := if 0 ≤ (P (w i)).val j then 1 else -1
    have eq (i) : a i * (P (w i)).val j = |(P (w i)).val j| := by
      unfold a
      split
      · rename_i h; rw [abs_of_nonneg h,one_mul]
      · rename_i h; rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
    have b : ‖∑ i, a i • w i‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1)).mpr
      intro k
      rw [Finset.sum_apply]
      apply (norm_sum_le _ _).trans
      apply le_trans _ (ws k)
      apply sum_le_sum
      intro i _
      simp only [Pi.smul_apply,smul_eq_mul,Real.norm_eq_abs,abs_mul]
      unfold a
      split <;> simp
    have z := (P.le_opNorm (∑ i, a i • w i)).trans
      (mul_le_mul small b (norm_nonneg _) (by linarith))
    rw [mul_one] at z
    have t := (norm_le_pi_norm (P (∑ i, a i • w i)).val j).trans z
    rw [Real.norm_eq_abs] at t
    have u := (abs_le.mp t).2
    simpa only [map_sum,map_smul,Submodule.coe_sum,Submodule.coe_smul,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eq] using u
