import OMAReductions.R_oeis_a204065_R1_H2_R1_H2_R1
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

private def ws1 : List ℕ := [16, 39, 10, 13, 12, 115, 10, 63, 10, 3, 60, 1, 0, 45, 2, 1, 0, 1, 0, 33, 10, 9, 30, 13, 12, 195, 14, 3, 12, 1, 0, 21, 20, 33, 6, 1, 0, 15, 40, 1, 0, 11, 16, 27, 8, 21, 54, 11, 10, 3, 16, 1, 0, 5, 4, 45, 10, 1, 0, 7, 90, 39, 4, 37, 6, 1, 0, 105, 10, 1, 0, 7, 6, 75, 76, 25, 24, 1, 0, 21, 20, 19, 18, 37, 16, 15, 14, 13, 132, 11, 60, 9, 8, 13, 12, 5, 10, 3, 2, 1, 0, 1, 0, 45, 2, 1, 0, 1, 0, 63, 10, 9, 60, 7, 6, 225, 34, 31, 60, 1, 0, 27, 28, 27, 24, 55, 22, 21, 50, 39, 126, 17, 16, 45, 16, 15, 36, 13, 10, 9, 10, 9, 6, 5, 6, 51, 2, 1, 0, 1]
private def ws2 : List ℕ := [0, 57, 4, 3, 24, 1, 0, 15, 20, 3, 60, 1, 0, 15, 4, 15, 12, 1, 0, 3, 50, 1, 0, 7, 6, 21, 2, 1, 0, 1, 0, 15, 10, 37, 24, 11, 6, 21, 20, 7, 30, 1, 0, 27, 14, 1, 0, 11, 10, 39, 40, 9, 6, 17, 4, 15, 2, 1, 0, 1, 0, 27, 10, 7, 48, 5, 22, 39, 2, 1, 0, 1, 0, 33, 14, 31, 36, 11, 78, 9, 26, 9, 30, 7, 48, 75, 2, 1, 0, 1, 0, 15, 20, 67, 12, 11, 52, 15, 8, 7, 60, 31, 46, 3, 8, 1, 0, 5, 40, 39, 46, 1, 0, 35, 18, 45, 16, 15, 108, 29, 40, 39, 26, 25, 24, 35, 6, 33, 70, 27, 96, 1, 0, 15, 14, 21, 12, 11, 10, 21, 16, 7, 18, 5, 4, 15, 10, 1, 0, 7]

private def checkRow (n k : ℕ) : Bool :=
  (k ≤ 225) && isPrimeBool (n + k) && isPrimeBool (n + k ^ 2)

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | k :: rest => checkRow n k && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 3151 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 3301 ws2 = true := by decide +kernel

private theorem checkAll_exists (l : List ℕ) (s i : ℕ) (hi : i < l.length)
    (h : checkAll s l = true) : ∃ w, checkRow (s + i) w = true := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons k rest ih =>
    unfold checkAll at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨k, by simpa using h.1⟩
    | succ j =>
      obtain ⟨w, hw⟩ := ih (s + 1) j (by simpa using hi) h.2
      have hidx : s + 1 + j = s + (j + 1) := by omega
      exact ⟨w, by rwa [hidx] at hw⟩

private theorem bound_of_le_225 (n k : ℕ) (hn : 3150 < n) (hk : k ≤ 225) :
    (k : ℝ) < Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  have hlog : (8 : ℝ) < Real.log (n : ℝ) := by
    have hlt : Real.exp 8 < (n : ℝ) := by
      have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have h8 : Real.exp 8 = (Real.exp 1) ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      have hpow : (Real.exp 1) ^ 8 < (2.7182818286 : ℝ) ^ 8 := by
        exact pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      have hn' : (3151 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3151 ≤ n by omega)
      nlinarith [show (2.7182818286 : ℝ) ^ 8 < 3151 by norm_num]
    exact (Real.lt_log_iff_exp_lt (by positivity)).mpr hlt
  have hsqrt : (50 : ℝ) < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt (by norm_num)]
    have : (3151 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 3151 ≤ n by omega)
    nlinarith
  have hk' : (k : ℝ) ≤ 225 := by exact_mod_cast hk
  nlinarith

theorem OMA.solution : OMA.R_oeis_a204065_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 _ _ _ _ _
  by_cases hmid : n ≤ 3300
  · let i := n - 3151
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 3151 i hi ws1_ok
    have hneq : 3151 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, bound_of_le_225 n _ hn1 hck.1.1, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2⟩
  · let i := n - 3301
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 3301 i hi ws2_ok
    have hneq : 3301 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, bound_of_le_225 n _ hn1 hck.1.1, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2⟩
