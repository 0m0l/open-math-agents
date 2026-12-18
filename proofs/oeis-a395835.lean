import OMAStatements.S_oeis_a395835

open PowerSeries Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a395835.main := by
  intro n hn F (e : F = _)
  by_contra! nF
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have lm (a b c : ℤ⟦X⟧) (h : ∀ i, 0 ≤ coeff i a) (g : ∀ i, coeff i b ≤ coeff i c) i :
      coeff i (a*b) ≤ coeff i (a*c) := by
    simp only [coeff_mul]; exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (g _) (h _)
  have nm a c (h : ∀ i, (0:ℤ) ≤ coeff i a) (g : ∀ i, 0 ≤ coeff i c) i : 0 ≤ coeff i (a*c) := by
    simpa using lm a 0 c h (by simpa) i
  have n1 i : 0 ≤ coeff i (1 : ℤ⟦X⟧) := by rw [coeff_one]; split_ifs <;> simp
  set T := X * F^2 with ht
  have hf : F = 1+T-T^(k+2) := by simpa only [T,mul_pow,← pow_mul,mul_comm 2] using e
  have nT j : ∀ i, 0 ≤ coeff i (T^j) := by
    induction j with
    | zero => simpa using n1
    | succ j ih => rw [pow_succ]; exact nm _ _ ih (nm _ _ (fun i => by rw [coeff_X]; split_ifs <;> simp) (by simpa [sq] using nm _ _ nF nF))
  set S := ∑ j ∈ range (k+2), T^j
  have incl j (hj : j < k+2) i : coeff i (T^j) ≤ coeff i S := by
    rw [map_sum]; exact single_le_sum (fun l _ => nT l i) (mem_range.mpr hj)
  have hS := incl 0 (by omega)
  have tS := incl 1 (by omega)
  simp only [pow_zero, pow_one] at hS tS
  have nS i := (n1 i).trans (hS i)
  have f0 := congrArg constantCoeff hf
  simp [T, pow_succ] at f0
  have hc i := congrArg (coeff i) hf
  simp only [map_add, map_sub] at hc
  have pw j i : coeff i (T^j*S) ≤ 2^j * coeff i S := by
    induction j generalizing i with
    | zero => simp
    | succ j ih =>
      have := lm _ (T*S) (S+S) (nT j) (fun i => ?_) i
      · rw [mul_add, map_add, ← mul_assoc, ← pow_succ] at this; rw [pow_succ (2:ℤ)]; linarith [ih i]
      have : coeff i 1 ≤ coeff i F := by cases i <;> simp [coeff_one, f0, nF]
      rw [show T*S = S - 1 + T^(k+2) by linear_combination (exp := 1) -(geom_sum_mul_neg T (k+2))]
      simp only [map_add, map_sub]; linarith [tS i, n1 i, hc i]
  have dt : (1 - T + (2*k+3) • T^(k+2)) * (X * d⁄dX ℤ T) = T*F := by
    have h1 := congrArg (d⁄dX ℤ) ht
    have h2 := congrArg (d⁄dX ℤ) hf
    simp at h1 h2
    linear_combination X*F*h1 + 2*T*X*h2 - X*d⁄dX ℤ T*hf - (F+2*X*d⁄dX ℤ F)*ht
  set D := 1 - T + (2*k+3) • T^(k+2) with hD
  have hU i : coeff i 1 ≤ coeff i (S*D) := by
    have := lm _ _ _ (nT (k+2)) hS i
    rw [hD, mul_add, geom_sum_mul_neg, mul_smul_comm, mul_comm S, map_add, map_sub, map_nsmul, nsmul_eq_mul]
    push_cast; rw [mul_one] at this; nlinarith [nm _ _ (nT (k+2)) nS i]
  have eu (a : ℤ⟦X⟧) i : coeff i (X * d⁄dX ℤ a) = i * coeff i a := by
    cases i <;> simp [coeff_succ_X_mul, coeff_derivative]; ring
  have per (j i : ℕ) : i * coeff i (T^j) ≤ (j*(3*2^j) : ℕ) * coeff i S := by
    have := lm _ _ _ (fun i => by rw [eu]; exact mul_nonneg (by positivity) (nT j i)) hU i
    have e : X * d⁄dX ℤ (T^j) * (S * D) = j • (T^j * (S*F)) := by
      rcases j with _|j
      · simp
      · rw [derivative_pow]; push_cast; linear_combination (j+1)*T^j*S*dt
    rw [mul_one, eu, e, map_nsmul] at this
    have := lm _ _ _ (nT j) (lm S F (1+T) nS fun i => by linarith [hc i, nT (k+2) i, map_add (coeff i) 1 T]) i
    rw [mul_add, mul_one, mul_add, map_add, mul_comm S T, ← mul_assoc _ T, ← pow_succ] at this
    have := mul_le_mul_of_nonneg_left (this.trans (add_le_add (pw j i) (pw (j+1) i))) (Nat.cast_nonneg (α := ℤ) j)
    rw [pow_succ (2:ℤ)] at this; rw [nsmul_eq_mul] at *; push_cast; linarith
  set c := ∑ j ∈ range (k+2), j*(3*2^j)
  have key : ((c+1:ℕ):ℤ) * coeff (c+1) S ≤ c * coeff (c+1) S := by
    have := sum_le_sum fun j (_ : j ∈ range (k+2)) => per j (c+1)
    rwa [← mul_sum, ← sum_mul, ← map_sum, ← Nat.cast_sum] at this
  have h1 := lm _ _ _ (nT (c+1)) hS (c+1)
  rw [mul_one, show coeff (c+1) (T^(c+1)) = 1 by simp [ht, mul_pow, coeff_X_pow_mul', f0]] at h1
  have h2 := pw (c+1) (c+1)
  push_cast at key
  nlinarith [pow_pos (two_pos (α := ℤ)) (c+1)]
