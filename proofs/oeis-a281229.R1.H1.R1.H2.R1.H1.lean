import OMAReductions.R_oeis_a281229_R1_H1_R1_H2_R1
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

private def ws1 : List ℕ := [6, 5, 1, 0, 7, 1, 0, 6, 2, 0, 2, 0, 6, 0, 10, 2, 0, 3, 9, 2, 6, 0, 1, 0, 2, 7, 5, 2, 2, 2, 8, 1, 1, 5, 0, 7, 0, 1, 0, 12, 3, 6, 2, 5, 0, 2, 1, 1, 0, 7, 8, 0, 2, 0, 5, 2, 0, 3, 2, 4, 2, 0, 6, 2, 2, 8, 0, 6, 4, 0, 1, 0, 3, 0, 0, 17, 4, 7, 0, 0, 2, 9, 1, 9, 0, 1, 13, 2, 4, 2, 2, 1, 1, 14, 9, 6, 6, 2, 2, 12, 2, 6, 3, 2, 5, 11, 3, 1, 0, 0, 1, 5, 1, 0, 5, 1, 0, 12, 9, 4, 3, 0, 3, 9, 2, 1, 5, 2, 0, 15, 1, 1, 2, 0, 0, 6, 0, 8, 0, 0, 2, 9, 2, 2, 2, 1, 0, 6, 4, 15]
private def ws2 : List ℕ := [6, 3, 6, 0, 4, 2, 8, 2, 4, 2, 1, 4, 8, 7, 0, 2, 4, 1, 0, 0, 3, 3, 2, 0, 9, 1, 1, 6, 5, 0, 2, 5, 7, 0, 2, 6, 5, 3, 4, 2, 6, 0, 2, 0, 4, 6, 0, 6, 0, 4, 8, 3, 7, 2, 0, 2, 0, 3, 4, 2, 3, 4, 1, 5, 2, 6, 15, 2, 0, 12, 2, 0, 3, 2, 0, 11, 13, 6, 2, 2, 1, 5, 1, 2, 2, 2, 1, 2, 0, 0, 8, 1, 6, 14, 0, 8, 3, 1, 0, 5, 1, 4, 6, 9, 4, 3, 0, 2, 0, 0, 1, 3, 6, 4, 9, 7, 1, 8, 5, 0, 17, 5, 12, 5, 5, 1, 0, 1, 12, 0, 2, 1, 2, 0, 2, 2, 0, 2, 2, 0, 1, 0, 11, 2, 2, 1, 6, 3, 2, 0]

private def checkRow (n w : ℕ) : Bool :=
  (w ≤ n) && isPrimeBool ((n - w) ^ 2 + (n + 1 + w) ^ 2)

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 151 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 301 ws2 = true := by decide +kernel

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

theorem OMA.solution : OMA.R_oeis_a281229_R1_H1_R1_H2_R1.H1 := by
  intro n hn1 hn2
  by_cases hmid : n ≤ 300
  · let i := n - 151
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 151 i hi ws1_ok
    have hneq : 151 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, hck.1, isPrimeBool_sound _ hck.2⟩
  · let i := n - 301
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 301 i hi ws2_ok
    have hneq : 301 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, hck.1, isPrimeBool_sound _ hck.2⟩
