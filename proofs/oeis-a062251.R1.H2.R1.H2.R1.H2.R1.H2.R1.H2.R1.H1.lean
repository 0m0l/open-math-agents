import OMAReductions.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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

private def ws1 : List ℕ := [7, 3, 7, 2, 5, 11, 5, 2, 11, 7, 11, 5, 7, 29, 3, 19, 3, 3, 5, 5, 13, 11, 3, 7, 7, 2, 5, 7, 5, 3, 11, 23, 3, 2, 17, 3, 11, 2, 7, 5, 11, 3, 5, 71, 3, 2, 3, 7, 7, 5, 7, 13, 17, 2, 7, 2, 5, 5, 11, 2, 19, 11, 3, 2, 3, 2, 5, 2, 5, 7, 11, 5, 13, 2, 3, 7, 5, 3, 17, 2, 17, 5, 5, 5, 5, 17, 11, 2, 11, 2, 17, 3, 7, 29, 3, 2, 5, 2, 5, 5, 3, 3, 13, 11, 3, 2, 3, 3, 5, 2, 11, 5, 3, 7, 7, 11, 11, 2, 5, 2, 7, 3, 5, 2, 29, 2, 11, 3, 7, 2, 3, 5, 5, 2, 3, 7, 5, 17, 5, 2, 3, 5, 3, 2, 5, 23, 13, 2, 11, 3]
private def ws2 : List ℕ := [13, 3, 5, 7, 5, 3, 13, 17, 5, 7, 29, 3, 5, 11, 3, 2, 5, 2, 11, 41, 3, 5, 3, 5, 13, 2, 5, 2, 5, 3, 7, 23, 3, 5, 3, 2, 13, 2, 29, 7, 17, 13, 19, 5, 13, 2, 3, 7, 7, 2, 3, 19, 5, 5, 5, 11, 11, 2, 5, 2, 7, 5, 7, 2, 11, 2, 5, 23, 5, 11, 3, 3, 7, 2, 7, 7, 3, 2, 5, 2, 3, 11, 5, 2, 17, 2, 19, 2, 17, 11, 13, 5, 3, 2, 3, 2, 11, 3, 7, 2, 11, 5, 5, 5, 3, 2, 3, 5, 5, 3, 3, 43, 3, 5, 5, 3, 3, 7, 11, 3, 11, 5, 3, 2, 11, 11, 5, 2, 7, 2, 11, 3, 7, 11, 11, 11, 41, 5, 5, 2, 11, 5, 29, 2, 5, 3, 3, 19, 11, 2]

private def checkRow (n w : ℕ) : Bool :=
  isPrimeBool w && isPrimeBool (n * (w + 1) - 1) && ((n * (w + 1) - 1) + 1 == n * (w + 1))

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 571 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 721 ws2 = true := by decide +kernel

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

theorem OMA.solution : OMA.R_oeis_a062251_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 _
  by_cases hmid : n ≤ 720
  · let i := n - 571
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 571 i hi ws1_ok
    have hneq : 571 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, beq_iff_eq] at hck
    exact ⟨n * (w + 1) - 1, w, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.1.1, hck.2⟩
  · let i := n - 721
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 721 i hi ws2_ok
    have hneq : 721 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, beq_iff_eq] at hck
    exact ⟨n * (w + 1) - 1, w, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.1.1, hck.2⟩
