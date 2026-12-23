import OMAStatements.S_mo_345963

open OMA.S_mo_345963
open Filter Function
open scoped Topology

namespace OMA.P_mo_345963

noncomputable def tower (m : ℕ) (x : ℝ) : ℝ := (Real.exp^[m]) x

lemma tower_succ (m : ℕ) (x : ℝ) : tower (m+1) x = Real.exp (tower m x) :=
  Function.iterate_succ_apply' Real.exp m x

lemma tower_ge (m : ℕ) (x : ℝ) : x ≤ tower m x := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [tower_succ]
    linarith [Real.add_one_le_exp (tower m x)]

lemma tower_mono (m : ℕ) : Monotone (tower m) :=
  Real.exp_monotone.iterate m

lemma tower_double (m : ℕ) : 2 * tower m 2 ≤ tower m 4 := by
  induction m with
  | zero => norm_num [tower]
  | succ m ih =>
    simp only [tower_succ]
    have h := Real.exp_le_exp_of_le ih
    rw [two_mul, Real.exp_add] at h
    have hc : 2 ≤ Real.exp (tower m 2) := by
      linarith [tower_ge m 2, Real.add_one_le_exp (tower m 2)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc)
      (le_of_lt (Real.exp_pos (tower m 2)))]

lemma tower_sq (m : ℕ) : (tower (m+1) 2)^2 ≤ tower (m+1) 4 := by
  simp only [tower_succ]
  have h := Real.exp_le_exp_of_le (tower_double m)
  rwa [two_mul, Real.exp_add, ← pow_two] at h

lemma log_lower (m : ℕ) (x : ℝ) (h : tower m 2 ≤ x) :
    2 ≤ (Real.log^[m]) x := by
  induction m generalizing x with
  | zero => exact h
  | succ m ih =>
    rw [tower_succ] at h
    rw [Function.iterate_succ_apply]
    apply ih
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h

lemma matrix00 (m : ℕ) : coprimeMatrix 2 m (-2) 0 0 = tower m 1 := by
  change (if Nat.Coprime 1 1 then (Real.exp^[m]) (1 / ((1:ℕ):ℂ)^(-2:ℂ)).re else 0) = _
  simp [tower, Complex.one_cpow]

lemma matrix01 (m : ℕ) : coprimeMatrix 2 m (-2) 0 1 = tower m 1 := by
  change (if Nat.Coprime 1 2 then (Real.exp^[m]) (1 / ((1:ℕ):ℂ)^(-2:ℂ)).re else 0) = _
  simp [tower, Complex.one_cpow]

lemma matrix10 (m : ℕ) : coprimeMatrix 2 m (-2) 1 0 = tower m 4 := by
  change (if Nat.Coprime 2 1 then (Real.exp^[m]) (1 / (2:ℂ)^(-2:ℂ)).re else 0) = _
  simp only [Nat.coprime_one_right, if_true, tower, Complex.cpow_neg, Complex.cpow_two,
    one_div, inv_inv]
  congr 1
  norm_num [pow_two, Complex.mul_re]

lemma matrix11 (m : ℕ) : coprimeMatrix 2 m (-2) 1 1 = 0 := by
  change (if Nat.Coprime 2 2 then _ else 0) = 0
  rw [if_neg (by decide)]

lemma eigen_poly (m : ℕ) (l : ℝ)
    (h : Module.End.HasEigenvalue ((coprimeMatrix 2 m (-2)).toLin') l) :
    l^2 - tower m 1 * l - tower m 1 * tower m 4 = 0 := by
  obtain ⟨v, hv⟩ := h.exists_hasEigenvector
  have hz := (Module.End.hasEigenvector_iff.mp hv).2
  have he := hv.apply_eq_smul
  rw [Matrix.toLin'_apply] at he
  have e0 := congrFun he (0 : Fin 2)
  have e1 := congrFun he (1 : Fin 2)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, matrix00, matrix01,
    matrix10, matrix11, zero_mul, add_zero, Pi.smul_apply, smul_eq_mul] at e0 e1
  have hn : v 1 ≠ 0 := by
    intro hn
    have hb : tower m 4 ≠ 0 := by linarith [tower_ge m 4]
    have hv0 : v 0 = 0 := by
      rw [hn, mul_zero] at e1
      exact (mul_eq_zero.mp e1).resolve_left hb
    apply hz
    funext i
    fin_cases i <;> assumption
  have hp : (l^2 - tower m 1 * l - tower m 1 * tower m 4) * v 1 = 0 := by
    linear_combination (-tower m 4) * e0 + (tower m 1 - l) * e1
  exact (mul_eq_zero.mp hp).resolve_right hn

lemma eigen_large (n : ℕ) (l : ℝ)
    (h : Module.End.HasEigenvalue ((coprimeMatrix 2 (n+1) (-2)).toLin') l) :
    tower (n+1) 2 ≤ |l| := by
  have hp := eigen_poly (n+1) l h
  let a := tower (n+1) 1
  let b := tower (n+1) 4
  let c := tower (n+1) 2
  change l^2 - a*l - a*b = 0 at hp
  change c ≤ |l|
  have ha : 2 ≤ a := by
    dsimp [a]
    rw [tower_succ]
    linarith [tower_ge n 1, Real.add_one_le_exp (tower n 1)]
  have hc : 0 ≤ c := by dsimp [c]; linarith [tower_ge (n+1) 2]
  have hac : a ≤ c := tower_mono (n+1) (by norm_num)
  have hb : c^2 ≤ b := tower_sq n
  by_contra! hh
  have hs : l^2 < c^2 := by
    rw [sq_lt_sq, abs_of_nonneg hc]
    exact hh
  have hal : -(c*c) ≤ a*l := by
    have ht : a*(-l) ≤ c*c := calc
      a*(-l) ≤ a*c := mul_le_mul_of_nonneg_left ((neg_le_abs l).trans hh.le) (by linarith)
      _ ≤ c*c := mul_le_mul_of_nonneg_right hac hc
    linarith only [ht]
  have hab : 2*c^2 ≤ a*b := calc
    2*c^2 ≤ a*c^2 := mul_le_mul_of_nonneg_right ha (sq_nonneg c)
    _ ≤ a*b := mul_le_mul_of_nonneg_left hb (by linarith)
  nlinarith

end OMA.P_mo_345963

open OMA.P_mo_345963

theorem OMA.solution : type_of% @OMA.S_mo_345963.main := by
  rintro ⟨e, he, ht⟩
  have hlo := ht.eventually_const_lt (show (0:ℝ) < 1 by norm_num)
  have hhi := ht.eventually_lt_const (show (1:ℝ) < 2 by norm_num)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hlo.and hhi)
  have hh := hk (k+1) (by omega)
  have hlarge := eigen_large k (e (k+1)) (he (k+1))
  have hlog := log_lower (k+1) _ hlarge
  have hne : e (k+1) ≠ 0 := by
    intro hz
    rw [hz, abs_zero] at hlarge
    linarith [tower_ge (k+1) 2]
  rcases lt_or_gt_of_ne hne with hn | hp
  · rw [Real.sign_of_neg hn] at hh
    linarith [hh.1]
  · rw [Real.sign_of_pos hp, one_mul] at hh
    linarith [hh.2]
