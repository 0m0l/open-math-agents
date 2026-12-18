import OMAStatements.S_mo_322235
import Mathlib

open Finset

lemma mo322235_L (r : ℝ) (m : ℕ) :
    ((m : ℝ) + 1) * Ring.choose r (m + 1) = r * Ring.choose (r - 1) m := by
  have h := Ring.choose_smul_choose r (n := m + 1) (k := 1) (by omega)
  rw [Nat.choose_one_right, Ring.choose_one_right, Nat.add_sub_cancel] at h
  rw [nsmul_eq_mul] at h
  push_cast at h
  rw [h]

noncomputable def mo322235_R (k : ℕ) (y : ℝ) : ℝ :=
  ∑ i ∈ range k, Ring.choose (y - ((i : ℝ) + 1)) (k - 1 - i) / ((i : ℝ) + 1)

lemma mo322235_step (k : ℕ) (y : ℝ) :
    Ring.choose (y - 1) k + y * mo322235_R k (y - 1) = ((k : ℝ) + 1) * mo322235_R (k + 1) y := by
  unfold mo322235_R
  rw [sum_range_succ]
  have hlast : Ring.choose (y - ((k : ℝ) + 1)) (k + 1 - 1 - k) = 1 := by
    rw [show k + 1 - 1 - k = 0 by omega, Ring.choose_zero_right]
  rw [hlast]
  have hterm : ∀ i ∈ range k, y * (Ring.choose (y - 1 - ((i : ℝ) + 1)) (k - 1 - i) / ((i : ℝ) + 1)) =
      ((k : ℝ) + 1) * (Ring.choose (y - ((i : ℝ) + 1)) (k + 1 - 1 - i) / ((i : ℝ) + 1))
        - Ring.choose (y - ((i : ℝ) + 1)) (k + 1 - 1 - i)
        + Ring.choose (y - (((i + 1 : ℕ) : ℝ) + 1)) (k + 1 - 1 - (i + 1)) := by
    intro i hi
    rw [mem_range] at hi
    have hL := mo322235_L (y - ((i : ℝ) + 1)) (k - 1 - i)
    have e1 : k + 1 - 1 - i = k - 1 - i + 1 := by omega
    have e2 : k + 1 - 1 - (i + 1) = k - 1 - i := by omega
    have e3 : (((k - 1 - i : ℕ) : ℝ)) = (k : ℝ) - i - 1 := by
      rw [show k - 1 - i = k - (i + 1) by omega, Nat.cast_sub (by omega)]
      push_cast; ring
    rw [e3] at hL
    rw [e1, e2]
    have e4 : y - 1 - ((i : ℝ) + 1) = y - ((i : ℝ) + 1) - 1 := by ring
    have e5 : y - ((((i + 1 : ℕ) : ℝ)) + 1) = y - ((i : ℝ) + 1) - 1 := by push_cast; ring
    rw [e4, e5]
    set C := Ring.choose (y - ((i : ℝ) + 1)) (k - 1 - i + 1)
    set C' := Ring.choose (y - ((i : ℝ) + 1) - 1) (k - 1 - i)
    have hi1 : ((i : ℝ) + 1) ≠ 0 := by positivity
    have h0 : y * C' - ((k : ℝ) - i) * C - ((i : ℝ) + 1) * C' = 0 := by
      linear_combination (-1 : ℝ) * hL
    have h3 : y * (C' / ((i : ℝ) + 1)) - (((k : ℝ) + 1) * (C / ((i : ℝ) + 1)) - C + C') =
        (y * C' - ((k : ℝ) - i) * C - ((i : ℝ) + 1) * C') / ((i : ℝ) + 1) := by
      field_simp
      ring
    rw [h0, zero_div] at h3
    linarith
  rw [mul_sum, sum_congr rfl hterm, sum_add_distrib, sum_sub_distrib]
  have htel := Finset.sum_range_sub (fun i => Ring.choose (y - ((i : ℝ) + 1)) (k + 1 - 1 - i)) k
  rw [sum_sub_distrib] at htel
  have hk0 : Ring.choose (y - (((0 : ℕ) : ℝ) + 1)) (k + 1 - 1 - 0) = Ring.choose (y - 1) k := by
    simp
  rw [hlast, hk0] at htel
  rw [← mul_sum]
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_add, mul_one_div_cancel hk1]
  linarith

lemma mo322235_hasDeriv (k : ℕ) (y : ℝ) :
    HasDerivAt (fun z : ℝ => Ring.choose z k) (mo322235_R k y) y := by
  induction k generalizing y with
  | zero =>
    have h0 : mo322235_R 0 y = 0 := by simp [mo322235_R]
    have hc : (fun z : ℝ => Ring.choose z 0) = fun _ => (1 : ℝ) :=
      funext fun z => Ring.choose_zero_right z
    rw [h0, hc]
    exact hasDerivAt_const y 1
  | succ k ih =>
    have hf : (fun z : ℝ => Ring.choose z (k + 1)) =
        fun z => (z * Ring.choose (z - 1) k) / ((k : ℝ) + 1) := by
      funext z
      have := mo322235_L z k
      have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp
      linarith
    rw [hf]
    have h1 : HasDerivAt (fun z : ℝ => Ring.choose (z - 1) k) (mo322235_R k (y - 1)) y :=
      (ih (y - 1)).comp_sub_const y 1
    have h2 := ((hasDerivAt_id' y).mul h1).div_const ((k : ℝ) + 1)
    have := mo322235_step k y
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    refine h2.congr_deriv ?_
    rw [div_eq_iff hk1, one_mul]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_322235.main := by
  intro k x
  rw [(mo322235_hasDeriv k x).deriv]
  unfold mo322235_R
  refine Finset.sum_nbij' (fun i => i + 1) (fun j => j - 1) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [mem_range] at hi; rw [mem_Icc]; omega
  · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
  · intro i _; show i + 1 - 1 = i; omega
  · intro j hj; rw [mem_Icc] at hj; show j - 1 + 1 = j; omega
  · intro i _
    push_cast
    rw [show k - 1 - i = k - (i + 1) by omega]
    ring
