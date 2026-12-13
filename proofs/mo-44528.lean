import OMAStatements.S_mo_44528
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_44528.main := by
  intro H h1 h2 hall
  set u : ℝ := 2 * H with hu
  have hu1 : 0 < u - 1 := by rw [hu]; linarith
  set e : ℝ := (1 / 2 : ℝ) ^ (u - 1)⁻¹ with he
  have he0 : 0 < e := Real.rpow_pos_of_pos (by norm_num) _
  have he1 : e < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (inv_pos.mpr hu1)
  have hpow : e ^ (u - 1) = 1 / 2 := Real.rpow_inv_rpow (by norm_num) hu1.ne'
  have heu : e ^ u = e / 2 := by
    have : u = (u - 1) + 1 := by ring
    rw [this, Real.rpow_add he0, hpow, Real.rpow_one]; ring
  have hlt : (1 - e) ^ u < (1 - e) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (by linarith) (by linarith) (by rw [hu]; linarith)
  rw [Real.rpow_one] at hlt
  have hu0 : u ≠ 0 := by rw [hu]; intro h; linarith
  have key := hall 2 ![1 - e, 1] ![1, -1] (by
    intro i; fin_cases i <;> simp <;> linarith)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at key
  have hm1 : max (1 - e) 1 = 1 := max_eq_right (by linarith)
  have hm2 : max 1 (1 - e) = 1 := max_eq_left (by linarith)
  have ha1 : |(1 : ℝ) - (1 - e)| = e := by rw [abs_of_pos (by linarith)]; ring
  have ha2 : |(1 - e) - (1 : ℝ)| = e := by rw [abs_of_neg (by linarith)]; ring
  simp only [max_self, sub_self, abs_zero, hm1, hm2, ha1, ha2, Real.one_rpow,
    Real.zero_rpow hu0, heu] at key
  nlinarith
