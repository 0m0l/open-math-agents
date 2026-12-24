import OMAStatements.S_mo_254252
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_254252.main := by
  intro A n hd hn h1 hmin
  have hord : orderOf A = n := (orderOf_eq_iff hn).2 ⟨h1, fun m hm hm0 => hmin m hm0 hm⟩
  have fin : ∀ m : ℕ, (m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 6) → A ^ m = 1 → n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
    intro m hm h
    have hdv : n ∣ m := hord ▸ orderOf_dvd_of_pow_eq_one h
    have hm0 : 0 < m := by omega
    have hle := Nat.le_of_dvd hm0 hdv
    have h5 : n ≠ 5 := by
      rintro rfl
      rcases hm with rfl | rfl | rfl | rfl <;> omega
    omega
  obtain ⟨t, ht⟩ : ∃ t, t = A 0 0 + A 1 1 := ⟨_, rfl⟩
  have CH : A ^ 2 = t • A - 1 := by
    rw [Matrix.det_fin_two] at hd
    rw [pow_two, ht]
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne] <;> first | linear_combination -hd | linear_combination hd | ring
  by_cases hbig : 3 ≤ |t|
  · exfalso
    have key : ∀ k : ℕ, ∃ a b : ℤ, A ^ (k+1) = a • A - b • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧ |b| < |a| := by
      intro k
      induction k with
      | zero => exact ⟨1, 0, by simp, by simp⟩
      | succ k ih =>
        obtain ⟨a, b, he, hab⟩ := ih
        refine ⟨t * a - b, a, ?_, ?_⟩
        · rw [pow_succ, he, sub_mul, smul_mul_assoc, smul_mul_assoc, one_mul, ← pow_two, CH]
          module
        · have h2 := abs_sub_abs_le_abs_sub (t*a) b
          rw [abs_mul] at h2
          have h3 := mul_le_mul_of_nonneg_right hbig (abs_nonneg a)
          have := abs_nonneg b
          omega
    obtain ⟨a, b, he, hab⟩ := key (n-1)
    rw [Nat.sub_add_cancel hn, h1] at he
    have ha : a ≠ 0 := by
      rintro rfl
      have := abs_nonneg b
      exact absurd hab (by simp)
    have e01 := congrFun (congrFun he 0) 1
    have e10 := congrFun (congrFun he 1) 0
    have e00 := congrFun (congrFun he 0) 0
    have e11 := congrFun (congrFun he 1) 1
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, mul_zero, sub_zero] at e01 e10 e00 e11
    replace e01 : A 0 1 = 0 := (mul_eq_zero.1 e01.symm).resolve_left ha
    have hx : A 0 0 = A 1 1 := by
      have : a * A 0 0 = a * A 1 1 := by omega
      exact mul_left_cancel₀ ha this
    rw [Matrix.det_fin_two, e01, ← hx] at hd
    simp at hd
    have : |t| = 2 := by
      rcases Int.mul_eq_one_iff_eq_one_or_neg_one.1 hd with ⟨h, _⟩ | ⟨h, _⟩ <;>
        rw [ht, ← hx, h] <;> rfl
    omega
  · have hb : -2 ≤ t ∧ t ≤ 2 := abs_le.1 (by omega)
    have two : ∀ B : Matrix (Fin 2) (Fin 2) ℤ, B ^ 2 = (2:ℤ) • B - 1 → B ^ (2*n) = 1 → B = 1 := by
      intro B hB hBn
      have key : ∀ k : ℕ, B ^ k = 1 + (k:ℤ) • (B - 1) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, ih, add_mul, one_mul, smul_mul_assoc, sub_mul, one_mul, ← pow_two, hB]
          push_cast
          module
      rw [key] at hBn
      have h0 : ((2*n : ℕ):ℤ) • (B - 1) = 0 := by
        exact add_left_cancel (hBn.trans (add_zero 1).symm)
      rcases smul_eq_zero.1 h0 with h | h
      · omega
      · exact sub_eq_zero.1 h
    have : t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases this with h | h | h | h | h <;> rw [h] at CH
    · have : -A = 1 := by
        apply two
        · rw [neg_sq, CH]; module
        · rw [pow_mul, neg_sq, ← pow_mul, mul_comm, pow_mul, h1, one_pow]
      have : A = -1 := by rw [← this, neg_neg]
      exact fin 2 (by simp) (by rw [this, neg_one_sq])
    · have h3 : A ^ 3 = 1 := by
        rw [pow_succ, CH, sub_mul, smul_mul_assoc, ← pow_two, CH, one_mul]
        module
      exact fin 3 (by simp) h3
    · have h2 : A ^ 2 = -1 := by rw [CH]; module
      exact fin 4 (by simp) (by rw [show 4 = 2*2 from rfl, pow_mul, h2, neg_one_sq])
    · have h3 : A ^ 3 = -1 := by
        rw [pow_succ, CH, sub_mul, smul_mul_assoc, ← pow_two, CH, one_mul]
        module
      exact fin 6 (by simp) (by rw [show 6 = 3*2 from rfl, pow_mul, h3, neg_one_sq])
    · have : A = 1 := by
        apply two
        · exact CH
        · rw [mul_comm, pow_mul, h1, one_pow]
      exact fin 2 (by simp) (by rw [this, one_pow])
