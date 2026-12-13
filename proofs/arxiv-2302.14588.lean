import OMAStatements.S_arxiv_2302_14588
import Mathlib

open OMA.S_arxiv_2302_14588

private lemma component (d v : ℝ) : |v| ≤ Real.sqrt (d^2 + v^2) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  linarith [sq_nonneg d]

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14588.main := by
  intro l hl M
  let K : ℝ := (l+1)*((M:ℝ)+1)+1
  have hk : 0 < K := by dsimp [K]; positivity
  refine ⟨1+K, by linarith, ?_⟩
  intro n f hf x y a b ha hb
  let r := f x + (f x-a)/l
  let S := separation x y r b
  have hd : dist x y ≤ S := by
    simpa [S,separation,add_comm,abs_of_nonneg dist_nonneg] using component (r-b) (dist x y)
  have hv := component (dist x y) (r-b)
  change |r-b| ≤ S at hv
  have hp := (abs_le.mp hv).1
  have hq := (abs_le.mp hv).2
  have hs : 0 ≤ S := le_trans dist_nonneg hd
  have hm := hf.dist_le_mul x y
  rw [Real.dist_eq] at hm
  have hxy := (abs_le.mp hm).2
  have hms := mul_le_mul_of_nonneg_left hd M.coe_nonneg
  have hr : (r-f x)*l = f x-a := by dsimp [r]; field_simp; ring
  have hrr : r ≤ f x := by dsimp [r]; linarith [div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha.le) hl.le]
  have ht : f x-r ≤ ((M:ℝ)+1)*S := by nlinarith
  have ht' := mul_le_mul_of_nonneg_left ht hl.le
  have hab : |a-b| ≤ K*S := by
    apply abs_le.mpr
    dsimp [K]
    constructor <;> nlinarith [mul_nonneg M.coe_nonneg hs, mul_nonneg hl.le (mul_nonneg M.coe_nonneg hs), mul_nonneg hl.le hs]
  change Real.sqrt _ ≤ (1+K)*S
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · have h1 := sq_le_sq' (by linarith [dist_nonneg (x:=x) (y:=y)] : -S ≤ dist x y) hd
    have h2 := sq_le_sq' (abs_le.mp hab).1 (abs_le.mp hab).2
    nlinarith [mul_nonneg hk.le (sq_nonneg S)]
