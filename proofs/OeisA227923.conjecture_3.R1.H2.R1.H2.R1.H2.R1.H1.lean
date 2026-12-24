import OMAReductions.R_OeisA227923_conjecture_3_R1_H2_R1_H2_R1_H2_R1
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

private def ws1 : List ℕ := [60, 74, 135, 1, 2, 15, 4, 5, 32, 7, 70, 1, 2, 322, 4, 5, 14, 7, 42, 9, 30, 19, 1, 2, 14, 4, 5, 175, 7, 19, 9, 29, 22, 247, 32, 14, 1, 2, 172, 4, 5, 39, 7, 22, 9, 399, 70, 107, 72, 14, 15, 30, 42, 32, 19, 184, 204, 1, 2, 49, 4, 5, 60, 7, 29, 9, 260, 1, 2, 242, 4, 5, 70, 1, 2, 9, 4, 5, 22, 7, 14, 9, 47, 107, 49, 19, 14, 15, 22, 99, 114, 19, 1, 2, 22, 4, 5, 107, 7, 109, 9, 29, 30, 47, 32, 14, 1, 2, 42, 4, 5, 39, 7, 1, 2, 49, 4, 5, 247, 7, 15, 9, 120, 1, 2, 135, 4, 5, 72, 7, 39, 9, 60, 42, 22, 30, 14, 15, 47, 357, 49, 19, 30, 1, 2, 40, 4, 5, 82, 7]
private def ws2 : List ℕ := [260, 9, 30, 627, 32, 99, 14, 15, 917, 47, 170, 19, 40, 72, 22, 60, 110, 240, 302, 47, 114, 29, 30, 1, 2, 70, 4, 5, 392, 7, 114, 9, 40, 1, 2, 175, 1, 2, 317, 4, 5, 9, 7, 127, 9, 205, 14, 15, 107, 14, 15, 1, 2, 637, 4, 5, 204, 7, 152, 9, 175, 29, 30, 652, 14, 15, 74, 32, 127, 19, 400, 39, 22, 247, 39, 40, 114, 1, 2, 29, 4, 5, 1, 2, 49, 4, 1, 2, 7, 4, 5, 15, 7, 152, 9, 14, 15, 47, 22, 14, 15, 109, 70, 22, 19, 29, 30, 22, 32, 74, 29, 30, 120, 32, 29, 30, 1, 2, 42, 4, 5, 40, 7, 42, 9, 40, 1, 2, 47, 4, 5, 99, 7, 637, 9, 85, 60, 22, 267, 14, 15, 60, 107, 317, 19, 30, 70, 1, 2, 99]

private def checkRow (n : ℕ) (w : ℕ) : Bool :=
  (0 < w) && (w < n) && isPrimeBool (6 * w - 1) && isPrimeBool (12 * w - 1) && isPrimeBool (6 * (n - w) + 1) && isPrimeBool (6 * (n - w) + 5)

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 4151 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 4301 ws2 = true := by decide +kernel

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

theorem OMA.solution : OMA.R_OeisA227923_conjecture_3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 _
  by_cases hmid : n ≤ 4300
  · let i := n - 4151
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 4151 i hi ws1_ok
    have hneq : 4151 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, n - w, hck.1.1.1.1.1, by omega, by omega, isPrimeBool_sound _ hck.1.1.1.2, isPrimeBool_sound _ hck.1.1.2, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2⟩
  · let i := n - 4301
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 4301 i hi ws2_ok
    have hneq : 4301 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, n - w, hck.1.1.1.1.1, by omega, by omega, isPrimeBool_sound _ hck.1.1.1.2, isPrimeBool_sound _ hck.1.1.2, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2⟩
