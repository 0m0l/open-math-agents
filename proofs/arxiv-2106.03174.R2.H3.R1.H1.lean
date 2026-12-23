import OMAReductions.R_arxiv_2106_03174_R2_H3_R1
import Mathlib

open Finset
open scoped RealInnerProductSpace

private theorem diagonal {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) (1/5))
    (hb : b ∈ Set.Icc (0:ℝ) (1/5)) (v : ℝ) :
    (9/10:ℝ) * v^2 ≤ v * v * (1 - a*b) := by
  have hh := mul_le_mul ha.2 hb.2 hb.1 (by norm_num)
  nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg v)]

private theorem mixed {a b c v w : ℝ}
    (ha : a ∈ Set.Icc (0:ℝ) (1/5)) (hb : b ∈ Set.Icc (0:ℝ) (1/5))
    (hc : c ∈ Set.Icc (0:ℝ) (1/5)) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    -(v^2 + w^2) / 10 ≤ v*w * (-a + b*c) := by
  have he : -(1/5:ℝ) ≤ -a+b*c := by linarith [ha.2,mul_nonneg hb.1 hc.1]
  nlinarith [mul_le_mul_of_nonneg_left he (mul_nonneg hv hw), sq_nonneg (v-w)]

theorem OMA.solution : OMA.R_arxiv_2106_03174_R2_H3_R1.H1 := by
  intro M v h
  obtain ⟨hv,hd,hm⟩ := h
  have h01 := hm 0 1 (by decide)
  have h02 := hm 0 2 (by decide)
  have h10 := hm 1 0 (by decide)
  have h12 := hm 1 2 (by decide)
  have h20 := hm 2 0 (by decide)
  have h21 := hm 2 1 (by decide)
  have entry (x : ℝ) (u : Fin 2 → ℝ) : Matrix.vecCons x u 2 = u 1 := rfl
  norm_num [entry,Fin.sum_univ_three, Matrix.adjugate_fin_three,hd]
  linarith only [diagonal h12 h21 (v 0),diagonal h02 h20 (v 1),diagonal h01 h10 (v 2),
    mixed h01 h02 h21 (hv 0) (hv 1),mixed h02 h01 h12 (hv 0) (hv 2),
    mixed h10 h12 h20 (hv 1) (hv 0),mixed h12 h02 h10 (hv 1) (hv 2),
    mixed h20 h10 h21 (hv 2) (hv 0),mixed h21 h01 h20 (hv 2) (hv 1),
    sq_nonneg (v 1), sq_nonneg (v 2)]
