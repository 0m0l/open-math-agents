import OMAReductions.R_oeis_a343974_R1_H2_R1_H1_R1_H2_R1_H2_R1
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

private def ws1 : List ℕ := [0, 1, 2, 0, 0, 0, 1, 2, 0, 1, 2, 0, 1, 2, 6, 0, 1, 2, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 0, 0, 0, 1, 2, 0, 1, 2, 6, 4, 0, 0, 1, 2, 4, 0, 0, 0, 0, 1, 2, 4, 4, 6, 6, 9, 0, 1, 2, 11, 4, 0, 0, 1, 2, 4, 4, 0, 1, 2, 0, 1, 2, 0, 1, 0, 0, 1, 2, 4, 4, 6, 0, 1, 2, 9, 0, 1, 2, 16, 4, 0, 1, 0, 1, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 0, 1, 2, 0, 1, 2, 0, 1, 2, 6, 0, 0, 0, 1, 2, 4, 4, 0, 1, 2, 0, 0, 1, 2, 4, 4, 0, 1, 2, 9, 4, 0, 1, 2, 17, 4, 16, 0, 1, 2, 0, 1, 2, 6, 4, 0, 1]
private def ws2 : List ℕ := [2, 0, 1, 2, 0, 1, 0, 1, 0, 0, 1, 0, 1, 2, 6, 4, 0, 1, 0, 1, 2, 17, 4, 17, 6, 0, 0, 1, 0, 0, 1, 2, 4, 4, 0, 1, 0, 1, 2, 11, 0, 0, 1, 0, 1, 2, 6, 4, 0, 0, 0, 0, 1, 0, 1, 0, 1, 2, 0, 1, 0, 1, 2, 0, 1, 2, 6, 4, 17, 6, 0, 1, 2, 22, 0, 0, 0, 1, 2, 4, 4, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 2, 9, 0, 0, 1, 2, 0, 0, 0, 1, 2, 4, 4, 0, 1, 2, 0, 0, 1, 0, 1, 2, 0, 0, 0, 1, 2, 4, 4, 0, 1, 2, 9, 0, 1, 2, 17, 4, 0, 1, 2, 17, 0, 0, 1, 2, 4, 0, 1, 0, 1, 2, 0]

private def checkRow (n : ℕ) (w : ℕ) : Bool :=
  (w ≤ n) && isPrimeBool (6 * w + 5) && isPrimeBool (6 * w + 7) && isPrimeBool (6 * (n - w) + 7)

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 351 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 501 ws2 = true := by decide +kernel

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

theorem OMA.solution : OMA.R_oeis_a343974_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2
  by_cases hmid : n ≤ 500
  · let i := n - 351
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 351 i hi ws1_ok
    have hneq : 351 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, n - w, by omega, isPrimeBool_sound _ hck.1.1.2, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2⟩
  · let i := n - 501
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 501 i hi ws2_ok
    have hneq : 501 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, n - w, by omega, isPrimeBool_sound _ hck.1.1.2, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2⟩
