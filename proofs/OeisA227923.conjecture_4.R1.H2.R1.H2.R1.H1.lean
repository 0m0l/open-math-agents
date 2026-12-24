import OMAReductions.R_OeisA227923_conjecture_4_R1_H2_R1_H2_R1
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

private def ws1 : List ℕ := [9, 1, 2, 172, 4, 5, 14, 7, 22, 9, 19, 1, 1, 2, 4, 4, 5, 7, 1, 2, 9, 4, 5, 32, 7, 14, 9, 70, 42, 19, 19, 14, 15, 1, 2, 49, 1, 2, 47, 4, 5, 9, 7, 32, 9, 399, 14, 1, 2, 14, 4, 5, 42, 7, 19, 9, 39, 1, 2, 42, 4, 5, 30, 7, 29, 9, 49, 32, 22, 127, 14, 15, 40, 82, 39, 19, 30, 42, 22, 47, 70, 49, 47, 72, 49, 29, 30, 70, 32, 72, 99, 1, 2, 47, 4, 5, 1, 2, 42, 4, 5, 109, 1, 1, 2, 4, 1, 2, 7, 4, 5, 9, 1, 1, 2, 4, 4, 5, 7, 7, 9, 9, 32, 1, 2, 14, 4, 5, 72, 7, 19, 9, 30, 22, 22, 30, 14, 15, 82, 49, 29, 19, 30, 32, 22, 40, 114, 42, 47, 47]
private def ws2 : List ℕ := [39, 29, 1, 1, 2, 4, 4, 5, 7, 7, 9, 9, 1, 2, 42, 4, 1, 2, 7, 4, 5, 19, 7, 22, 9, 14, 15, 72, 322, 14, 15, 29, 30, 22, 19, 74, 74, 22, 357, 99, 29, 30, 40, 32, 29, 30, 1, 1, 2, 4, 4, 1, 1, 2, 4, 4, 5, 7, 7, 9, 9, 15, 47, 322, 14, 14, 15, 22, 22, 19, 19, 1, 1, 2, 4, 4, 5, 7, 7, 9, 9, 1, 2, 32, 4, 5, 15, 7, 42, 9, 19, 40, 22, 1, 2, 15, 4, 5, 47, 7, 29, 9, 22, 1, 2, 60, 4, 5, 107, 7, 30, 9, 32, 42, 22, 70, 14, 15, 47, 39, 40, 19, 1, 2, 22, 4, 5, 47, 7, 49, 9, 29, 30, 82, 32, 14, 15, 135, 127, 47, 19, 39, 40, 1, 2, 74, 4, 5, 1, 2]

private def checkRow (n : ℕ) (w : ℕ) : Bool :=
  (0 < w) && (w < n) && isPrimeBool (6 * w - 1) && isPrimeBool (12 * w - 1) && isPrimeBool (6 * (n - w) - 1) && isPrimeBool (6 * (n - w) + 5)

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 1152 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 1302 ws2 = true := by decide +kernel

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

theorem OMA.solution : OMA.R_OeisA227923_conjecture_4_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 _
  by_cases hmid : n ≤ 1301
  · let i := n - 1152
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 1152 i hi ws1_ok
    have hneq : 1152 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, n - w, hck.1.1.1.1.1, by omega, by omega, isPrimeBool_sound _ hck.1.1.1.2, isPrimeBool_sound _ hck.1.1.2, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2⟩
  · let i := n - 1302
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 1302 i hi ws2_ok
    have hneq : 1302 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, n - w, hck.1.1.1.1.1, by omega, by omega, isPrimeBool_sound _ hck.1.1.1.2, isPrimeBool_sound _ hck.1.1.2, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2⟩
