import OMAStatements.S_arxiv_2403_16864
import Mathlib

open OMA.S_arxiv_2403_16864
open scoped RealInnerProductSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2403_16864.main) := by
  intro h
  obtain ⟨d, f, g, x, p, q, _, _, _, ⟨hs, hmin⟩, hrate⟩ :=
    h .p4 (-1) 2 (1/20) (1/3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by left; norm_num)
      (by norm_num [domain, domainThree, threshold]) 1 (by decide) (1/3)
      (by norm_num [rate, rateThree, threshold])
  have opt := hmin 0 (by decide)
  change ∀ w, f (x 1) - ⟪q 0, x 1⟫ ≤ f w - ⟪q 0, w⟫ at opt
  have pstat : p 1 = q 0 := by
    let v := p 1 - q 0
    let w := x 1 - (1/20 : ℝ) • v
    have hw : w - x 1 = -(1/20 : ℝ) • v := by dsimp [w]; rw [neg_smul]; abel
    have hu := ((hs 1 (by decide)).1 w).2 (by norm_num)
    have ho := opt w
    rw [hw, real_inner_smul_right,norm_smul,Real.norm_eq_abs] at hu
    dsimp only [w] at ho
    rw [inner_sub_right,real_inner_smul_right] at ho
    have hv : ⟪p 1,v⟫ - ⟪q 0,v⟫ = ‖v‖^2 := by
      rw [←inner_sub_left]; exact real_inner_self_eq_norm_sq _
    norm_num at hu
    have hzero : ‖v‖ = 0 := by nlinarith [sq_nonneg ‖v‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  let u := q 1 - q 0
  let y := x 1 - (1/3 : ℝ) • u
  have hy : y - x 1 = -(1/3 : ℝ) • u := by dsimp [y]; rw [neg_smul]; abel
  have hu : ⟪q 1,u⟫ - ⟪q 0,u⟫ = ‖u‖ ^ 2 := by
    rw [←inner_sub_left]; exact real_inner_self_eq_norm_sq _
  have hi := ((hs 1 (by decide)).2 y).2 (by norm_num)
  have lo := ((hs 0 (by decide)).2 y).1
  have hl : 0 ≤ g y - g (x 0) - ⟪q 0,y - x 0⟫ :=
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2/2) (sq_nonneg _)).trans lo
  rw [hy,real_inner_smul_right,norm_smul,Real.norm_eq_abs] at hi
  dsimp only [y] at hl
  rw [inner_sub_right,inner_sub_right,real_inner_smul_right] at hl
  norm_num at hi
  have he := hrate 1 (by decide)
  have hd : ‖q 0 - q 1‖ = ‖u‖ := norm_sub_rev _ _
  rw [pstat,hd] at he
  norm_num at he
  linarith [opt (x 0)]

