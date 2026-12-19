import OMAStatements.S_arxiv_2106_11441
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_11441.main := by
  intro L _ _ G _ bracket _ skew jacobi i j x y hx hy hi hj
  have hJ := jacobi i i j x x y hx hx hy
  have hS := skew j i y x hy hx
  rw [(hi.mul hj).neg_one_zpow, (hi.mul hi).neg_one_zpow, (hj.mul hi).neg_one_zpow] at hJ
  rw [(hj.mul hi).neg_one_zpow] at hS
  simp only [neg_smul, one_smul, neg_neg] at hS hJ
  rw [hS] at hJ
  rw [← sub_eq_zero]
  rw [← neg_eq_zero]
  convert hJ using 1
  module
