import OMAStatements.S_mo_73260
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_73260.main := by
  intro m n h1 h2 x hx hi hd
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  have hf j : v 0 + v 1 * x j ^ m + v 2 * x j ^ n = 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hv j
  have R {p q : ℝ} (h : p < q) (hp : 0 < p) (a : v 0 + v 1 * p ^ m + v 2 * p ^ n = 0)
      (b : v 0 + v 1 * q ^ m + v 2 * q ^ n = 0) : ∃ y > p, y < q ∧ v 1 * m + v 2 * n * y ^ (n - m) = 0 := by
    obtain ⟨y, hy, e⟩ := exists_hasDerivAt_eq_zero (f := fun t => v 0 + v 1 * t ^ m + v 2 * t ^ n) h
      (by fun_prop) (a.trans b.symm) fun t _ => (((hasDerivAt_pow m t).const_mul _).const_add _).add ((hasDerivAt_pow n t).const_mul _)
    rw [show n - 1 = m - 1 + (n - m) by omega, pow_add] at e
    exact ⟨y, hy.1, hy.2, (mul_eq_zero.1 (by linear_combination e : y ^ (m - 1) * _ = 0)).resolve_left (pow_pos (hp.trans hy.1) _).ne'⟩
  have K i j k (a : x i < x j) (b : x j < x k) : v 1 = 0 ∧ v 2 = 0 := by
    obtain ⟨y, hy, hy', e⟩ := R a (hx i) (hf i) (hf j)
    obtain ⟨z, hz, -, e'⟩ := R b (hx j) (hf j) (hf k)
    have : v 2 = 0 := by
      simpa [sub_eq_zero, (pow_lt_pow_left₀ (hy'.trans hz) (by linarith [hx i]) (by omega : n - m ≠ 0)).ne', show n ≠ 0 by omega] using (by linear_combination e' - e : v 2 * n * (z ^ (n - m) - y ^ (n - m)) = 0)
    exact ⟨by simpa [this, h1.ne'] using e, this⟩
  have N (i j : Fin 3) (h : i ≠ j) := lt_or_gt_of_ne (hi.ne h)
  have ⟨h₁, h₂⟩ : v 1 = 0 ∧ v 2 = 0 := by
    rcases N 0 1 (by decide) with a | a <;> rcases N 1 2 (by decide) with b | b <;> rcases N 0 2 (by decide) with c | c <;>
      first | linarith | exact K _ _ _ a b | exact K _ _ _ b a | exact K _ _ _ a c | exact K _ _ _ c a | exact K _ _ _ b c | exact K _ _ _ c b
  exact hv0 (funext fun i => by fin_cases i <;> simpa [h₁, h₂] using hf 0)
