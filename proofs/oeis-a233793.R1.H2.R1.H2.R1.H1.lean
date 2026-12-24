import OMAReductions.R_oeis_a233793_R1_H2_R1_H2_R1
import Mathlib

private def isPrimeAux (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else isPrimeAux n (d + 1) fuel

private def isPrimeBool (n : ℕ) : Bool :=
  2 ≤ n && isPrimeAux n 2 (n + 1)

private theorem isPrimeAux_sound (n d fuel : ℕ) (hd : 2 ≤ d) (hfuel : n ≤ d + fuel)
    (h : isPrimeAux n d fuel = true) :
    ∀ m, d ≤ m → m * m ≤ n → ¬ m ∣ n := by
  induction fuel generalizing d with
  | zero => simp [isPrimeAux] at h
  | succ f ih =>
    unfold isPrimeAux at h
    split_ifs at h with hgt hmod
    · intro m hm hsq _; nlinarith
    · intro m hm hsq hdiv
      by_cases heq : m = d
      · subst heq
        have : n % m = 0 := Nat.mod_eq_zero_of_dvd hdiv
        exact hmod (beq_iff_eq.mpr this)
      · exact ih (d + 1) (by omega) (by omega) h m (by omega) hsq hdiv

private theorem isPrimeBool_sound (n : ℕ) (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, haux⟩ := h
  have hgo := isPrimeAux_sound n 2 (n + 1) (le_refl 2) (by omega) haux
  rw [Nat.prime_def_lt]
  refine ⟨h2, fun m hmlt hdiv => ?_⟩
  by_contra hne1
  have hm2 : 2 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · simp at hdiv; omega
    · omega
  by_cases hsq : m * m ≤ n
  · exact hgo m hm2 hsq hdiv
  · obtain ⟨q, hq⟩ := hdiv
    have hq2 : 2 ≤ q := by nlinarith
    have hqsq : q * q ≤ n := by nlinarith
    exact hgo q hq2 hqsq ⟨m, by linarith⟩

private theorem hsig_2048 : ArithmeticFunction.sigma 1 2048 = 4095 := by
  rw [show (2048 : ℕ) = 2 ^ 11 by norm_num, ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
  norm_num [Finset.sum_range_succ]
private theorem hsig_2401 : ArithmeticFunction.sigma 1 2401 = 2801 := by
  rw [show (2401 : ℕ) = 7 ^ 4 by norm_num, ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
  norm_num [Finset.sum_range_succ]
private theorem hsig_2809 : ArithmeticFunction.sigma 1 2809 = 2863 := by
  rw [show (2809 : ℕ) = 53 ^ 2 by norm_num, ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 53)]
  norm_num [Finset.sum_range_succ]
private theorem hsig_9 : ArithmeticFunction.sigma 1 9 = 13 := by
  rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 3)]
  norm_num [Finset.sum_range_succ]
private theorem hsig_49 : ArithmeticFunction.sigma 1 49 = 57 := by
  rw [show (49 : ℕ) = 7 ^ 2 by norm_num, ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 7)]
  norm_num [Finset.sum_range_succ]
private theorem hsig_32 : ArithmeticFunction.sigma 1 32 = 63 := by
  rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
  norm_num [Finset.sum_range_succ]
private theorem hsig_289 : ArithmeticFunction.sigma 1 289 = 307 := by
  rw [show (289 : ℕ) = 17 ^ 2 by norm_num, ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 17)]
  norm_num [Finset.sum_range_succ]
private theorem hsig_2 : ArithmeticFunction.sigma 1 2 = 3 := by
  rw [show (2 : ℕ) = 2 ^ 1 by norm_num, ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
  norm_num [Finset.sum_range_succ]
private theorem hsig_2209 : ArithmeticFunction.sigma 1 2209 = 2257 := by
  rw [show (2209 : ℕ) = 47 ^ 2 by norm_num, ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 47)]
  norm_num [Finset.sum_range_succ]
private theorem hsig_256 : ArithmeticFunction.sigma 1 256 = 511 := by
  rw [show (256 : ℕ) = 2 ^ 8 by norm_num, ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
  norm_num [Finset.sum_range_succ]
private theorem hsig_18 : ArithmeticFunction.sigma 1 18 = 39 := by decide +kernel
private theorem hsig_1 : ArithmeticFunction.sigma 1 1 = 1 := by simp
private theorem hsig_8 : ArithmeticFunction.sigma 1 8 = 15 := by
  rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
  norm_num [Finset.sum_range_succ]
private theorem hsig_4 : ArithmeticFunction.sigma 1 4 = 7 := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
  norm_num [Finset.sum_range_succ]
private theorem hsig_64 : ArithmeticFunction.sigma 1 64 = 127 := by
  rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
  norm_num [Finset.sum_range_succ]
private theorem hsig_128 : ArithmeticFunction.sigma 1 128 = 255 := by
  rw [show (128 : ℕ) = 2 ^ 7 by norm_num, ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 2)]
  norm_num [Finset.sum_range_succ]
private theorem hsig_361 : ArithmeticFunction.sigma 1 361 = 381 := by
  rw [show (361 : ℕ) = 19 ^ 2 by norm_num, ArithmeticFunction.sigma_apply_prime_pow (by norm_num : Nat.Prime 19)]
  norm_num [Finset.sum_range_succ]

private def cands : List (ℕ × ℕ) := [(2048, 4095), (2401, 2801), (2809, 2863), (9, 13), (49, 57), (32, 63), (289, 307), (2, 3), (2209, 2257), (256, 511), (18, 39), (1, 1), (8, 15), (4, 7), (64, 127), (128, 255), (361, 381)]

private theorem cands_ok : ∀ x ∈ cands, 0 < x.1 ∧ ArithmeticFunction.sigma 1 x.1 = x.2 := by
  intro x hx
  simp only [cands, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by omega, hsig_2048⟩
  · exact ⟨by omega, hsig_2401⟩
  · exact ⟨by omega, hsig_2809⟩
  · exact ⟨by omega, hsig_9⟩
  · exact ⟨by omega, hsig_49⟩
  · exact ⟨by omega, hsig_32⟩
  · exact ⟨by omega, hsig_289⟩
  · exact ⟨by omega, hsig_2⟩
  · exact ⟨by omega, hsig_2209⟩
  · exact ⟨by omega, hsig_256⟩
  · exact ⟨by omega, hsig_18⟩
  · exact ⟨by omega, hsig_1⟩
  · exact ⟨by omega, hsig_8⟩
  · exact ⟨by omega, hsig_4⟩
  · exact ⟨by omega, hsig_64⟩
  · exact ⟨by omega, hsig_128⟩
  · exact ⟨by omega, hsig_361⟩

private def accepts (n : ℕ) (x : ℕ × ℕ) : Bool :=
  (x.2 + 3 ≤ 2 * n) && isPrimeBool (2 * n - x.2)

private def covered (n : ℕ) : Bool := cands.any (accepts n)

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => covered lo && checkRange (lo + 1) len

private theorem ok1 : checkRange 3151 150 = true := by decide +kernel
private theorem ok2 : checkRange 3301 150 = true := by decide +kernel

private theorem checkRange_get (lo len i : ℕ) (hi : i < len) (h : checkRange lo len = true) :
    covered (lo + i) = true := by
  induction len generalizing lo i with
  | zero => omega
  | succ m ih =>
    unfold checkRange at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (lo + 1) j (by omega) h.2
      rwa [show lo + 1 + j = lo + (j + 1) by omega] at this

theorem OMA.solution : OMA.R_oeis_a233793_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2
  have hcov : covered n = true := by
    by_cases hmid : n ≤ 3300
    · have := checkRange_get 3151 150 (n - 3151) (by omega) ok1
      rwa [show 3151 + (n - 3151) = n by omega] at this
    · have := checkRange_get 3301 150 (n - 3301) (by omega) ok2
      rwa [show 3301 + (n - 3301) = n by omega] at this
  unfold covered at hcov
  rw [List.any_eq_true] at hcov
  obtain ⟨x, hxmem, hacc⟩ := hcov
  obtain ⟨hkpos, hsig⟩ := cands_ok x hxmem
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at hacc
  exact ⟨2 * n - x.2, x.1, isPrimeBool_sound _ hacc.2, by omega, hkpos, by omega⟩
