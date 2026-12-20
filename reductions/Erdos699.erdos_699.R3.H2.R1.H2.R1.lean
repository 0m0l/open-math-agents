import OMAReductions.R_Erdos699_erdos_699_R3_H2_R1

-- Reduction Erdos699.erdos_699.R3.H2.R1.H2.R1 of step Erdos699.erdos_699.R3.H2.R1.H2
-- Credit: @goldjoshua81-dev

/-!
# Dusart 2010, Theorem 6.9 (6.5), from a Theorem 5.2 row and a finite range

The step is Dusart's bound `π(x) ≤ x / log x · (1 + 1.2762 / log x)` for real `x > 1`
(P. Dusart, arXiv:1002.0442, Theorem 6.9, (6.5)). It reduces to
* `H1`: `|θ(x) - x| ≤ 0.2 x / log² x` for `x ≥ 3594641` (Dusart 2010, Theorem 5.2, row
  `k = 2`, `η = 0.2`; Dusart states `<`, the weaker `≤` is assumed). Published, rests on
  zeta-zero computations, not in Mathlib.
* `H2`: finite: the bound itself for `1 < x ≤ 3594641`, and `π(3594641) ≤ 256357`.

Method: discrete Abel summation, no integrals. With `A(n) = π(n) - θ(n) / log n` and
`U(t) = t (1 + 0.2 / log² t)` the invariant `A(n) ≤ M(n) - U(n) / log n` propagates from
`n = 3594641` (margin about 1451) because `U(n+1) - U(n) ≤ log(n+1) (M(n+1) - M(n))`, which
reduces to `0.2762 a² - 3.7524 a - 1.4762 ≥ 0` for `a = log n ≥ 15`. The 2026-12-03 draft
2118 stated the bound as `1 + 1/log x + 1.2762/log² x`; that form is false asymptotically,
and this file uses Dusart's (6.5) form.
-/

namespace OMA.R_Erdos699_erdos_699_R3_H2_R1_H2_R1

/-- Dusart 2010, Theorem 5.2, row `k = 2`, `η = 0.2`, `x ≥ 3594641`. -/
def H1 : Prop := ∀ x : ℝ, 3594641 ≤ x →
    |Chebyshev.theta x - x| ≤ 0.2 * x / (Real.log x) ^ 2

/-- Finite: the bound for `1 < x ≤ 3594641`, and `π(3594641) ≤ 256357`. -/
def H2 : Prop := (∀ x : ℝ, 1 < x → x ≤ 3594641 →
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ x / Real.log x * (1 + 1.2762 / Real.log x)) ∧
    Nat.primeCounting 3594641 ≤ 256357

open Real Chebyshev Finset

theorem pi_succ (n : ℕ) : (Nat.primeCounting (n + 1) : ℝ) =
    Nat.primeCounting n + if (n + 1).Prime then 1 else 0 := by
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_succ]
  split_ifs with h
  · rw [card_insert_of_notMem (Nat.notMem_primesLE n)]; push_cast; ring
  · simp

theorem theta_succ (n : ℕ) : θ ((n + 1 : ℕ) : ℝ) =
    θ (n : ℝ) + if (n + 1).Prime then Real.log ((n + 1 : ℕ) : ℝ) else 0 := by
  rw [theta_eq_sum_primesLE_log, theta_eq_sum_primesLE_log, Nat.primesLE_succ]
  split_ifs with h
  · rw [sum_insert (Nat.notMem_primesLE n)]; ring
  · simp

/-- `π(n+1) − θ(n+1)/ln(n+1) = π(n) − θ(n)/ln(n+1)`. -/
theorem step_id (n : ℕ) (hb : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0) :
    (Nat.primeCounting (n + 1) : ℝ) - θ ((n + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) =
      Nat.primeCounting n - θ (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
  rw [pi_succ, theta_succ]
  split_ifs with h
  · field_simp; ring
  · ring

/-- The algebraic core of the step. -/
theorem alg (t a b : ℝ) (h15 : 15 ≤ a) (hab : a ≤ b) (hb1 : b ≤ a + 1) (ht : 0 < t)
    (htd : t * (b - a) ≤ 1) :
    (t + 1) * (1 + 0.2 / b ^ 2) - t * (1 + 0.2 / a ^ 2) ≤
      b * ((t + 1) / b * (1 + 1.2762 / b) - t / a * (1 + 1.2762 / a)) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hd0 : 0 ≤ t * (b - a) := mul_nonneg ht.le (by linarith)
  -- U-step bound
  have hU : (t + 1) * (1 + 0.2 / b ^ 2) - t * (1 + 0.2 / a ^ 2) ≤ 1 + 0.2 / a ^ 2 := by
    have : (t + 1) / b ^ 2 ≤ (t + 1) / a ^ 2 :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
    have e : (t + 1) * (1 + 0.2 / b ^ 2) - t * (1 + 0.2 / a ^ 2) =
        1 + 0.2 * ((t + 1) / b ^ 2) - 0.2 * t / a ^ 2 := by ring
    have e2 : 0.2 * ((t + 1) / a ^ 2) - 0.2 * t / a ^ 2 = 0.2 / a ^ 2 := by field_simp; ring
    linarith
  -- M-step bound
  set td := t * (b - a) with htd_def
  have key : b * ((t + 1) / b * (1 + 1.2762 / b) - t / a * (1 + 1.2762 / a)) - (1 + 0.2 / a ^ 2) =
      (-td * a * b + 1.2762 * a * (a - td) - 1.2762 * td * b - 0.2 * b) / (a ^ 2 * b) := by
    rw [htd_def]; field_simp; ring
  have hnum : 0 ≤ -td * a * b + 1.2762 * a * (a - td) - 1.2762 * td * b - 0.2 * b := by
    nlinarith [mul_nonneg hd0 ha0.le, mul_nonneg hd0 hb0.le,
      mul_nonneg (sub_nonneg.2 htd) (mul_pos ha0 hb0).le, mul_nonneg (sub_nonneg.2 htd) ha0.le,
      mul_nonneg (sub_nonneg.2 htd) hb0.le]
  have : 0 ≤ (-td * a * b + 1.2762 * a * (a - td) - 1.2762 * td * b - 0.2 * b) / (a ^ 2 * b) :=
    div_nonneg hnum (by positivity)
  linarith

theorem log_X0_lo : (15.0057 : ℝ) ≤ Real.log 3594641 := by
  have hn : (2:ℕ) ^ 433 ≤ 3594641 ^ 20 := by
    rw [show (433:ℕ) = 144 * 3 + 1 by norm_num, pow_succ, pow_mul, show (20:ℕ) = 10 * 2 by norm_num,
      pow_mul]
    norm_num
  have h := Real.log_le_log (by norm_num) (show (2:ℝ) ^ 433 ≤ 3594641 ^ 20 by exact_mod_cast hn)
  rw [Real.log_pow, Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h; linarith

theorem log_X0_hi : Real.log 3594641 ≤ (15.0968 : ℝ) := by
  have hn : (3594641:ℕ) ^ 50 ≤ 2 ^ 1089 := by
    rw [show (50:ℕ) = 10 * 5 by norm_num, pow_mul, show (1089:ℕ) = 121 * 9 by norm_num, pow_mul]
    norm_num
  have h := Real.log_le_log (by norm_num) (show (3594641:ℝ) ^ 50 ≤ 2 ^ 1089 by exact_mod_cast hn)
  rw [Real.log_pow, Real.log_pow] at h
  have := Real.log_two_lt_d9
  push_cast at h; linarith


theorem log_step (t : ℝ) (ht : 1 ≤ t) :
    Real.log t ≤ Real.log (t + 1) ∧ t * (Real.log (t + 1) - Real.log t) ≤ 1 ∧
      Real.log (t + 1) ≤ Real.log t + 1 := by
  have ht0 : 0 < t := by linarith
  have h1 : Real.log t ≤ Real.log (t + 1) := Real.log_le_log ht0 (by linarith)
  have hd : Real.log (t + 1) - Real.log t = Real.log ((t + 1) / t) := by
    rw [Real.log_div (by linarith) ht0.ne']
  have h2 : Real.log ((t + 1) / t) ≤ (t + 1) / t - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h3 : (t + 1) / t - 1 = 1 / t := by field_simp; ring
  have h4 : 1 / t ≤ 1 := by rw [div_le_one ht0]; exact ht
  have h5 : t * (1 / t) = 1 := by field_simp
  have h6 : t * Real.log ((t + 1) / t) ≤ t * (1 / t) :=
    mul_le_mul_of_nonneg_left (by linarith) ht0.le
  refine ⟨h1, ?_, ?_⟩
  · rw [hd]; linarith
  · linarith

/-- Base value at `X0 = 3594641`. -/
theorem base (hθ : H1) (hb : Nat.primeCounting 3594641 ≤ 256357) :
    (Nat.primeCounting 3594641 : ℝ) - θ 3594641 / Real.log 3594641 ≤
      (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) 3594641 - (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) 3594641 / Real.log 3594641 := by
  generalize Nat.primeCounting 3594641 = P at hb ⊢
  have hb' : (P : ℝ) ≤ 256357 := by exact_mod_cast hb
  clear hb
  have hlo := log_X0_lo
  have hhi := log_X0_hi
  set l := Real.log 3594641 with hl
  have hl0 : 0 < l := by linarith
  have hθx := hθ 3594641 le_rfl
  rw [← hl] at hθx
  have hθlo : 3594641 - 0.2 * 3594641 / l ^ 2 ≤ θ 3594641 := by
    have := (abs_le.1 hθx).1; linarith
  beta_reduce; rw [← hl]
  -- goal: 256357 - θ/l ≤ X0/l(1+c/l) - X0(1+0.2/l²)/l
  have e : (3594641:ℝ) / l * (1 + 1.2762 / l) - 3594641 * (1 + 0.2 / l ^ 2) / l =
      3594641 / l + 1.2762 * 3594641 / l ^ 2 - 3594641 / l - 0.2 * 3594641 / l ^ 3 := by
    field_simp; ring
  have hθl : (3594641 - 0.2 * 3594641 / l ^ 2) / l ≤ θ 3594641 / l :=
    div_le_div_of_nonneg_right hθlo hl0.le
  have e2 : (3594641 - 0.2 * 3594641 / l ^ 2) / l = 3594641 / l - 0.2 * 3594641 / l ^ 3 := by
    field_simp
  have t1 : (3594641:ℝ) / 15.0968 ≤ 3594641 / l := div_le_div_of_nonneg_left (by norm_num) hl0 hhi
  have t2 : 1.2762 * (3594641:ℝ) / 15.0968 ^ 2 ≤ 1.2762 * 3594641 / l ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have t3 : 0.2 * (3594641:ℝ) / l ^ 3 ≤ 0.2 * 3594641 / 15.0057 ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
      have : (15.0057:ℝ) ^ 3 ≤ l ^ 3 := pow_le_pow_left₀ (by norm_num) hlo 3
      exact this)
  rw [e]
  have : (256357:ℝ) + 2 * (0.2 * 3594641 / 15.0057 ^ 3) ≤ 3594641 / 15.0968 + 1.2762 * 3594641 / 15.0968 ^ 2 := by
    norm_num
  linarith

theorem theta_le_U (hθ : H1) {t : ℝ} (ht : 3594641 ≤ t) : θ t ≤ (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) t := by
  have := (abs_le.1 (hθ t ht)).2
  beta_reduce
  have e : t * (1 + 0.2 / Real.log t ^ 2) = t + 0.2 * t / Real.log t ^ 2 := by ring
  linarith

/-- The invariant `π(n) − θ(n)/ln n ≤ M(n) − U(n)/ln n` for all `n ≥ 3594641`. -/
theorem invariant (hθ : H1) (hb : Nat.primeCounting 3594641 ≤ 256357) :
    ∀ k : ℕ, (Nat.primeCounting (3594641 + k) : ℝ) - θ ((3594641 + k : ℕ) : ℝ) / Real.log ((3594641 + k : ℕ) : ℝ) ≤
      (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) ((3594641 + k : ℕ) : ℝ) - (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) ((3594641 + k : ℕ) : ℝ) / Real.log ((3594641 + k : ℕ) : ℝ) := by
  intro k
  induction k with
  | zero =>
    have h := base hθ hb
    simpa only [Nat.add_zero, Nat.cast_ofNat] using h
  | succ k ih =>
    set n := 3594641 + k with hn
    have hn' : 3594641 + (k + 1) = n + 1 := by omega
    rw [hn']
    have ht : (3594641 : ℝ) ≤ (n : ℝ) := by rw [hn]; push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    set t : ℝ := (n : ℝ) with htdef
    have htpos : 0 < t := by linarith
    have hcast : ((n + 1 : ℕ) : ℝ) = t + 1 := by push_cast; rfl
    obtain ⟨hab, htd, hb1⟩ := log_step t (by linarith)
    have ha15 : 15 ≤ Real.log t := le_trans (by linarith [log_X0_lo]) (Real.log_le_log (by norm_num) ht)
    set a := Real.log t
    set b := Real.log (t + 1)
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    have hstep := step_id n (by rw [hcast]; exact hb0.ne')
    rw [hcast] at hstep ⊢
    rw [hstep]
    have hθU : θ t ≤ (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) t := theta_le_U hθ ht
    have hinv : (1:ℝ) / b ≤ 1 / a := one_div_le_one_div_of_le ha0 hab
    have key := alg t a b ha15 hab hb1 htpos htd
    -- unfold U, (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) at the new points
    have hU1 : (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) (t + 1) = (t + 1) * (1 + 0.2 / b ^ 2) := rfl
    have hU0 : (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) t = t * (1 + 0.2 / a ^ 2) := rfl
    have hM1 : (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) (t + 1) = (t + 1) / b * (1 + 1.2762 / b) := rfl
    have hM0 : (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) t = t / a * (1 + 1.2762 / a) := rfl
    rw [← hU1, ← hU0, ← hM1, ← hM0] at key
    -- ih : π n − θ t / a ≤ (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) t − (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) t / a
    have e1 : (Nat.primeCounting n : ℝ) - θ t / b =
        ((Nat.primeCounting n : ℝ) - θ t / a) + θ t * (1 / a - 1 / b) := by ring
    have hθ0 : 0 ≤ θ t := theta_nonneg t
    have h2 : θ t * (1 / a - 1 / b) ≤ (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) t * (1 / a - 1 / b) :=
      mul_le_mul_of_nonneg_right hθU (by linarith)
    have h3 : (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) t - (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) t / a + (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) t * (1 / a - 1 / b) = (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) t - (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) t / b := by ring
    have h4 : (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) t - (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) t / b ≤ (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) (t + 1) - (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) (t + 1) / b := by
      have : ((fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) (t + 1) - (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) t) / b ≤ (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) (t + 1) - (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) t := by
        rw [div_le_iff₀ hb0]; linarith
      have e : ((fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) (t + 1) - (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) t) / b = (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) (t + 1) / b - (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) t / b := by ring
      linarith
    rw [e1]
    have ih' : (Nat.primeCounting n : ℝ) - θ t / a ≤ (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) t - (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) t / a := ih
    linarith

theorem pi_le_nat (hθ : H1) (hb : Nat.primeCounting 3594641 ≤ 256357) {n : ℕ} (hn : 3594641 ≤ n) :
    (Nat.primeCounting n : ℝ) ≤ (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := invariant hθ hb k
  have ht : (3594641 : ℝ) ≤ ((3594641 + k : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have hU := theta_le_U hθ ht
  have ha : 0 < Real.log ((3594641 + k : ℕ) : ℝ) := Real.log_pos (by linarith)
  have : θ ((3594641 + k : ℕ) : ℝ) / Real.log ((3594641 + k : ℕ) : ℝ) ≤
      (fun t : ℝ => t * (1 + 0.2 / Real.log t ^ 2)) ((3594641 + k : ℕ) : ℝ) / Real.log ((3594641 + k : ℕ) : ℝ) := div_le_div_of_nonneg_right hU ha.le
  linarith

theorem Mf_mono {x y : ℝ} (hx : Real.exp 2 ≤ x) (hxy : x ≤ y) : (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) x ≤ (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) y := by
  have he : Real.exp 1 ≤ Real.exp 2 := Real.exp_le_exp.2 (by norm_num)
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have hy0 : 0 < y := by linarith
  have hlx : 2 ≤ Real.log x := by rw [Real.le_log_iff_exp_le hx0]; exact hx
  have hly : 2 ≤ Real.log y := le_trans hlx (Real.log_le_log hx0 hxy)
  have A1 : Real.log y / y ≤ Real.log x / x :=
    Real.log_div_self_antitoneOn (Set.mem_Ici.2 (he.trans hx)) (Set.mem_Ici.2 (he.trans (hx.trans hxy))) hxy
  have A2 : Real.log y / √y ≤ Real.log x / √x :=
    Real.log_div_sqrt_antitoneOn (Set.mem_Ici.2 hx) (Set.mem_Ici.2 (hx.trans hxy)) hxy
  have B1 : x / Real.log x ≤ y / Real.log y := by
    have p : 0 < Real.log y / y := by positivity
    have := one_div_le_one_div_of_le p A1
    simpa [one_div_div] using this
  have B2 : x / Real.log x ^ 2 ≤ y / Real.log y ^ 2 := by
    have p : 0 ≤ Real.log y / √y := by positivity
    have sq := pow_le_pow_left₀ p A2 2
    rw [div_pow, div_pow, Real.sq_sqrt hx0.le, Real.sq_sqrt hy0.le] at sq
    have p2 : 0 < Real.log y ^ 2 / y := by positivity
    have := one_div_le_one_div_of_le p2 sq
    simpa [one_div_div] using this
  have ex : (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) x = x / Real.log x + 1.2762 * (x / Real.log x ^ 2) := by
    beta_reduce; field_simp
  have ey : (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) y = y / Real.log y + 1.2762 * (y / Real.log y ^ 2) := by
    beta_reduce; field_simp
  rw [ex, ey]; linarith

/-- **Dusart 2010, Theorem 6.9, (6.5) upper**, from the three named inputs. -/
theorem thm_6_9_of (hθ : H1) (hs : H2) (hb : Nat.primeCounting 3594641 ≤ 256357) :
    ∀ x : ℝ, 1 < x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ (fun x : ℝ => x / Real.log x * (1 + 1.2762 / Real.log x)) x := by
  intro x hx
  rcases le_or_gt x 3594641 with h | h
  · exact hs.1 x hx h
  · have hN : 3594641 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast h.le)
    have h1 := pi_le_nat hθ hb hN
    have hNx : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hN' : (3594641 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hN
    have he2 : Real.exp 2 ≤ (⌊x⌋₊ : ℝ) := by
      clear hb hs h1
      have : Real.exp 2 < 8 := by
        have h1 := Real.exp_one_lt_d9
        have : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [this]; nlinarith [Real.exp_pos 1]
      linarith
    exact le_trans h1 (Mf_mono he2 hNx)

theorem main : H1 → H2 → OMA.R_Erdos699_erdos_699_R3_H2_R1.H2 := by
  intro h1 h2
  exact thm_6_9_of h1 h2 h2.2

end OMA.R_Erdos699_erdos_699_R3_H2_R1_H2_R1
