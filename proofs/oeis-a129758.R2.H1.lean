import OMAReductions.R_oeis_a129758_R2

lemma oma_a129758_X_le (t : ℕ) : 64*4^t*(t+1) ≤ 2^(6+3*t) := by
  have h1 : t+1 ≤ 2^t := Nat.lt_two_pow_self
  calc 64*4^t*(t+1) ≤ 64*4^t*2^t := Nat.mul_le_mul_left _ h1
    _ = 2^(6+3*t) := by
      rw [pow_add, pow_mul, mul_assoc, ← mul_pow]; norm_num

lemma oma_a129758_key (n t X : ℕ) (hX : X = 64*4^t*(t+1)) (hnt : n ≤ 4^(t+1)) :
    n + 1 < Nat.primeCounting X := by
  have hXle : X ≤ 2^(6+3*t) := by rw [hX]; exact oma_a129758_X_le t
  have hy1 : (1:ℕ) ≤ 4^t := one_le_pow₀ (by norm_num)
  have h64 : 64 ≤ X := by
    rw [hX]
    calc (64:ℕ) = 64*1*1 := by norm_num
      _ ≤ 64*4^t*(t+1) := Nat.mul_le_mul (Nat.mul_le_mul_left 64 hy1) (by omega)
  have hX1le : X + 1 ≤ 2^(7+3*t) := by
    have e : (2:ℕ)^(7+3*t) = 2 * 2^(6+3*t) := by ring
    rw [e]; linarith
  have L := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hy : (1:ℝ) ≤ 4^t := one_le_pow₀ (by norm_num)
  have ht0 : (0:ℝ) ≤ t := t.cast_nonneg
  have hXr : (X:ℝ) = 64*4^t*(t+1) := by
    rw [hX]; push_cast; try ring
  have hX64 : (64:ℝ) ≤ X := by exact_mod_cast h64
  have hlogXpos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogX : Real.log X ≤ (6+3*t) * Real.log 2 := by
    have h := Real.log_le_log (by linarith)
      (show (X:ℝ) ≤ (2:ℝ)^(6+3*t) by exact_mod_cast hXle)
    rw [Real.log_pow] at h; push_cast at h; linarith
  have hlogX1 : Real.log ((X:ℝ)+1) ≤ (7+3*t) * Real.log 2 := by
    have h := Real.log_le_log (by linarith)
      (show (X:ℝ)+1 ≤ (2:ℝ)^(7+3*t) by exact_mod_cast hX1le)
    rw [Real.log_pow] at h; push_cast at h; linarith
  have hn : (n:ℝ) ≤ 4*4^t := by
    have h : (n:ℝ) ≤ ((4^(t+1) : ℕ) : ℝ) := by exact_mod_cast hnt
    push_cast at h; rw [pow_succ] at h; linarith
  have hcheb := Chebyshev.pi_ge X
  have hpoly : ((4:ℝ)*4^t+1)*(6+3*t) + (7+3*t) < 64*4^t*(t+1) := by
    nlinarith [mul_le_mul_of_nonneg_left hy ht0]
  have hpolyL := mul_lt_mul_of_pos_right hpoly L
  have hstep : ((n:ℝ)+1) * Real.log X ≤ ((4:ℝ)*4^t+1) * ((6+3*t) * Real.log 2) :=
    mul_le_mul (by linarith) hlogX hlogXpos.le (by positivity)
  have hXL : (X:ℝ) * Real.log 2 = 64*4^t*(t+1) * Real.log 2 := by rw [hXr]
  have hmain : ((n:ℝ)+1) < ((X:ℝ) * Real.log 2 - Real.log ((X:ℝ)+1)) / Real.log X := by
    rw [lt_div_iff₀ hlogXpos]
    linarith [hstep, hpolyL, hlogX1, hXL]
  have hfin : ((n:ℝ)+1) < (Nat.primeCounting X : ℝ) := lt_of_lt_of_le hmain hcheb
  exact_mod_cast hfin

theorem OMA.solution : OMA.R_oeis_a129758_R2.H1 := by
  unfold OMA.R_oeis_a129758_R2.H1
  refine ⟨64, fun n _ t hnt => ?_⟩
  have hc := oma_a129758_key n t (64*4^t*(t+1)) rfl hnt
  have h : Nat.nth Nat.Prime (n+1) < 64*4^t*(t+1) + 1 := Nat.nth_lt_of_lt_count hc
  show Nat.nth Nat.Prime (n+2-1) ≤ 64*4^t*(t+1)
  rw [show n+2-1 = n+1 by omega]
  exact Nat.lt_succ_iff.mp h
