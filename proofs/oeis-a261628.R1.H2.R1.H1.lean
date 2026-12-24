import OMAReductions.R_oeis_a261628_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a261628

private theorem bound (n p : ℕ) (hn : 3000 < n) (hp : p ≤ 661) :
    (p : ℝ) < Real.sqrt (2 * n) * Real.log (5 * n) := by
  have hn' : (3000 : ℝ) < n := by exact_mod_cast hn
  have hs : (77 : ℝ) ≤ Real.sqrt (2 * n) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hl : (9 : ℝ) < Real.log (5 * n) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    calc
      Real.exp 9 = Real.exp 1 ^ 9 := by
        simp
      _ ≤ (2.8 : ℝ)^9 := by
        apply pow_le_pow_left₀ (Real.exp_pos _).le
        linarith [Real.exp_one_lt_d9]
      _ < 5 * n := by norm_num; linarith
  have hp' : (p : ℝ) ≤ 661 := by exact_mod_cast hp
  exact lt_of_lt_of_le (show (p : ℝ) < 77 * 9 by linarith)
    (mul_le_mul hs hl.le (by norm_num) (Real.sqrt_nonneg _))

private def witnesses : List ℕ :=
  [ 271, 83, 47, 17, 7, 3, 157, 41, 11, 5, 13, 151, 97, 53, 5, 23,
    7, 31, 19, 11, 3, 83, 61, 7, 139, 29, 191, 5, 61, 67, 31, 5,
    131, 17, 157, 7, 151, 41, 3, 11, 43, 73, 7, 23, 5, 107, 37, 61,
    13, 71, 11, 83, 31, 7, 7, 17, 131, 5, 61, 31, 61, 11, 101, 2,
    103, 103, 97, 71, 101, 5, 229, 73, 7, 59, 107, 53, 181, 193, 31, 29,
    3, 41, 127, 3, 37, 2, 131, 11, 79, 127, 31, 83, 71, 47, 73, 7,
    211, 101, 11, 11, 19, 31, 67, 53, 17, 29, 97, 73, 61, 71, 71, 71,
    211, 3, 7, 47, 191, 101, 181, 97, 43, 41, 41, 23, 43, 19, 61, 5,
    41, 89, 193, 61, 97, 83, 47, 59, 211, 181, 31, 59, 23, 11, 61, 13,
    37, 29, 107, 41, 61, 7, 31, 233, 17, 17, 37, 37, 97, 101, 23, 47,
    43, 13, 97, 23, 3, 2, 157, 43, 61, 17, 83, 5, 37, 43, 7, 107,
    11, 5, 13, 127, 73, 71, 47, 2, 19, 3, 67, 11, 3, 41, 109, 13,
    127, 29, 59, 17, 7, 31, 19, 5, 113, 71, 661, 7, 97, 2, 167, 11,
    43, 61, 43, 5, 5, 23, 7, 7, 37, 41, 3, 17, 31, 43, 7, 17,
    5, 23, 331, 13, 43, 11, 23, 191, 67, 13, 19, 107, 17, 11, 19, 37,
    13, 53, 317, 29, 79, 13, 61, 41, 59, 11, 163, 31, 67, 2, 3, 2,
    67, 151, 43, 149, 11, 5, 61, 127, 7, 29, 47, 53, 61, 31, 43, 131,
    71, 23, 73, 13, 97, 11, 23, 11, 79, 13, 31, 83, 29, 17, 37, 43,
    19, 17, 41, 11, 37, 19, 37, 47, 47, 23, 109, 67 ]

private def primeCheck (v : ℕ) : Bool :=
  decide (2 ≤ v ∧ v < 70^2 ∧ Nat.gcd v (Nat.factorial 70) = 1)

private theorem sound {v : ℕ} (h : primeCheck v = true) : v.Prime := by
  unfold primeCheck at h
  obtain ⟨hl,hu,hg⟩ := of_decide_eq_true h
  by_contra bad
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < v) bad
  have hb : v.minFac ≤ 70 := by
    by_contra hgt
    have := Nat.pow_le_pow_left (show 70 ≤ v.minFac by omega) 2
    omega
  have hp := Nat.minFac_prime (show v ≠ 1 by omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd v) (Nat.dvd_factorial hp.pos hb)
  rw [hg, Nat.dvd_one] at hd
  exact hp.ne_one hd

private def valid (i : ℕ) : Bool :=
  let n := 3001+i
  let p := witnesses.getD i 0
  decide (p.Prime ∧ p ≤ 661) && primeCheck (n - (p * np n - 1)) &&
    primeCheck (n + (p * np n - 1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
private theorem checked : (List.range 300).all valid = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a261628_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨i,hi',rfl⟩ : ∃ i : ℕ, i < 300 ∧ n = 3001+i :=
    ⟨n-3001, by omega, by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi')
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨_,h.1.1.1,bound _ _ lo h.1.1.2,sound h.1.2,sound h.2⟩
