import OMAReductions.R_oeis_a284919_R1_H2_R1_H2_R1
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

private def ws1 : List ℕ := [31, 7, 7, 13, 11, 11, 5, 11, 5, 19, 71, 5, 11, 5, 29, 19, 13, 11, 17, 5, 5, 13, 7, 7, 29, 59, 17, 11, 17, 29, 5, 67, 17, 5, 11, 71, 7, 13, 43, 11, 5, 7, 7, 13, 41, 11, 5, 23, 17, 101, 19, 5, 7, 5, 5, 11, 7, 41, 47, 29, 61, 17, 23, 53, 61, 41, 7, 19, 13, 31, 31, 5, 29, 7, 61, 5, 5, 7, 7, 19, 29, 17, 11, 5, 11, 5, 5, 11, 17, 19, 31, 43, 19, 13, 11, 5, 5, 7, 13, 29, 19, 13, 7, 13, 5, 11, 5, 7, 43, 5, 19, 23, 13, 37, 5, 31, 47, 13, 23, 29, 61, 5, 11, 7, 101, 5, 13, 7, 13, 31, 89, 23, 17, 113, 5, 79, 7, 11, 5, 11, 29, 23, 41, 53, 19, 59, 7, 13, 5, 5]
private def ws2 : List ℕ := [11, 5, 11, 17, 29, 41, 37, 13, 47, 19, 59, 43, 37, 23, 11, 19, 23, 7, 7, 5, 5, 7, 7, 13, 5, 11, 5, 13, 7, 59, 5, 47, 17, 7, 29, 181, 5, 11, 7, 29, 19, 13, 31, 5, 11, 5, 67, 19, 13, 31, 89, 23, 47, 17, 41, 5, 7, 17, 13, 11, 31, 7, 37, 13, 11, 29, 7, 7, 47, 5, 11, 7, 23, 23, 11, 19, 23, 7, 5, 5, 19, 7, 13, 5, 11, 5, 5, 11, 17, 29, 19, 13, 7, 37, 5, 11, 13, 13, 7, 5, 61, 37, 13, 97, 29, 31, 37, 73, 5, 11, 71, 5, 7, 53, 31, 11, 17, 29, 7, 41, 19, 13, 53, 67, 71, 19, 13, 7, 13, 5, 41, 7, 7, 13, 5, 5, 5, 7, 7, 19, 11, 5, 11, 5, 11, 19, 13, 7, 37, 5]

private def checkRow (n w : ℕ) : Bool :=
  isPrimeBool w && (w < 6 * n) && isPrimeBool (6 * n - w) && isPrimeBool (6 * n + w)

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 163 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 313 ws2 = true := by decide +kernel

private theorem checkAll_exists (l : List ℕ) (s i : ℕ) (hi : i < l.length)
    (h : checkAll s l = true) : ∃ w, checkRow (s + i) w = true := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons x rest ih =>
    unfold checkAll at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ j =>
      obtain ⟨w, hw⟩ := ih (s + 1) j (by simpa using hi) h.2
      have hidx : s + 1 + j = s + (j + 1) := by omega
      exact ⟨w, by rwa [hidx] at hw⟩

theorem OMA.solution : OMA.R_oeis_a284919_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2
  by_cases hmid : n ≤ 312
  · let i := n - 163
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 163 i hi ws1_ok
    have hneq : 163 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck; exact ⟨w, isPrimeBool_sound _ hck.1.1.1, hck.1.1.2, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2⟩
  · let i := n - 313
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 313 i hi ws2_ok
    have hneq : 313 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck; exact ⟨w, isPrimeBool_sound _ hck.1.1.1, hck.1.1.2, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2⟩
