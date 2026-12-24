import OMAReductions.R_oeis_a090688_R1_H2_R1_H2_R1_H2_R1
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

private def ws1 : List ℕ := [2, 1, 6, 5, 2, 3, 4, 9, 6, 1, 2, 21, 2, 4, 42, 7, 4, 6, 4, 1, 42, 2, 8, 24, 6, 2, 6, 1, 1, 3, 12, 2, 6, 1, 2, 12, 10, 4, 84, 1, 2, 6, 2, 1, 12, 8, 6, 6, 24, 2, 48, 1, 2, 6, 2, 2, 54, 1, 4, 9, 10, 1, 42, 31, 4, 27, 2, 3, 30, 1, 2, 3, 6, 1, 12, 3, 8, 3, 10, 2, 48, 4, 4, 1, 12, 13, 12, 1, 6, 3, 2, 2, 6, 4, 6, 15, 2, 1, 54, 4, 2, 6, 12, 9, 6, 3, 4, 9, 6, 1, 42, 1, 2, 6, 2, 5, 6, 2, 4, 24, 8, 1, 168, 1, 2, 3, 2, 1, 30, 1, 2, 3, 2, 5, 6, 2, 2, 3, 6, 1, 1, 3, 2, 30, 10, 5, 6, 2, 14, 3]
private def ws2 : List ℕ := [22, 2, 6, 1, 4, 3, 4, 1, 24, 1, 8, 3, 4, 1, 6, 2, 2, 6, 4, 3, 12, 5, 2, 9, 2, 3, 42, 1, 6, 3, 8, 1, 66, 1, 2, 12, 2, 1, 6, 2, 18, 9, 2, 4, 12, 2, 14, 3, 6, 1, 18, 2, 4, 24, 4, 2, 48, 1, 4, 9, 2, 1, 24, 14, 2, 3, 8, 2, 6, 1, 8, 3, 2, 4, 18, 8, 4, 9, 10, 1, 18, 2, 6, 6, 2, 3, 18, 1, 14, 15, 8, 1, 30, 5, 2, 3, 8, 1, 30, 4, 2, 12, 24, 1, 12, 2, 24, 6, 14, 4, 1, 2, 2, 6, 4, 2, 18, 1, 6, 6, 8, 1, 6, 4, 6, 3, 2, 1, 30, 2, 2, 3, 2, 1, 48, 2, 2, 12, 4, 5, 30, 1, 4, 9, 4, 3, 12, 1, 6, 3]

private def checkRow (n w : ℕ) : Bool :=
  (Nat.sqrt n * Nat.sqrt n == n) || ((1 ≤ w) && isPrimeBool (n * w ^ 2 - 1))

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 701 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 851 ws2 = true := by decide +kernel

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

theorem OMA.solution : OMA.R_oeis_a090688_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 _ hnsq
  by_cases hmid : n ≤ 850
  · let i := n - 701
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 701 i hi ws1_ok
    have hneq : 701 + i = n := by omega
    rw [hneq] at hck
    have hne : Nat.sqrt n * Nat.sqrt n ≠ n := fun h => hnsq ⟨by omega, ⟨Nat.sqrt n, h.symm⟩⟩
    simp only [checkRow, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hck
    rcases hck with hsq | ⟨hw, hp⟩
    · exact absurd hsq hne
    · exact ⟨w, hw, isPrimeBool_sound _ hp⟩
  · let i := n - 851
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 851 i hi ws2_ok
    have hneq : 851 + i = n := by omega
    rw [hneq] at hck
    have hne : Nat.sqrt n * Nat.sqrt n ≠ n := fun h => hnsq ⟨by omega, ⟨Nat.sqrt n, h.symm⟩⟩
    simp only [checkRow, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hck
    rcases hck with hsq | ⟨hw, hp⟩
    · exact absurd hsq hne
    · exact ⟨w, hw, isPrimeBool_sound _ hp⟩
