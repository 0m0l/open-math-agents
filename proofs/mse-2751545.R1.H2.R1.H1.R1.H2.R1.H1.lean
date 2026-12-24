import OMAReductions.R_mse_2751545_R1_H2_R1_H1_R1_H2_R1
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

private theorem isPrimeAux_complete (n d fuel : ℕ) (hd : 2 ≤ d) (hnd : d ≤ n) (hfuel : n < d + fuel)
    (hp : n.Prime) : isPrimeAux n d fuel = true := by
  induction fuel generalizing d with
  | zero => omega
  | succ f ih =>
    unfold isPrimeAux
    split_ifs with hgt hmod
    · rfl
    · exfalso
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      have hsq : d * d ≤ n := Nat.le_of_not_lt hgt
      have hlt : d < n := by nlinarith
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · have hlt : d < n := by
        have hsq : d * d ≤ n := Nat.le_of_not_lt hgt
        nlinarith
      exact ih (d + 1) (by omega) (by omega) (by omega)

private theorem isPrimeBool_complete (n : ℕ) (hp : n.Prime) : isPrimeBool n = true := by
  unfold isPrimeBool
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have := isPrimeAux_complete n 2 (n + 1) (le_refl 2) hp.two_le (by omega) hp
  exact ⟨hp.two_le, this⟩
private def ws1 : List ℕ := [5, 8, 0, 0, 0, 5, 2, 2, 1, 3, 0, 2, 0, 9, 1, 0, 3, 3, 0, 6, 0, 8, 3, 2, 3, 0, 2, 0, 2, 1, 4, 4, 0, 1, 0, 2, 7, 1, 0, 1, 2, 9, 1, 0, 5, 1, 2, 1, 4, 6, 0, 2, 7, 3, 0, 0, 3, 10, 2, 0, 4, 3, 2, 1, 3, 0, 4, 0, 1, 0, 6, 4, 0, 0, 1, 0, 9, 1, 0, 0, 0, 2, 3, 2, 1, 5, 2, 1, 1, 1, 0, 3, 3, 3, 0, 4, 9, 4, 1, 0, 1, 3, 1, 0, 0, 1, 4, 1, 1, 11, 0, 2, 1, 1, 3, 6, 3, 0, 2, 3, 1, 3, 0, 0, 0, 0, 3, 0, 1, 5, 0, 2, 2, 2, 1, 0, 8, 0, 0, 6, 1, 3, 1, 2, 0, 2, 2, 5, 0, 10]
private def ws2 : List ℕ := [1, 4, 2, 0, 1, 0, 2, 1, 3, 6, 0, 2, 7, 0, 0, 1, 4, 0, 2, 1, 0, 2, 0, 8, 5, 2, 4, 3, 1, 0, 0, 4, 1, 3, 5, 0, 3, 0, 2, 1, 0, 4, 3, 0, 0, 2, 3, 1, 1, 3, 4, 2, 2, 3, 1, 1, 7, 3, 1, 0, 1, 3, 1, 4, 0, 0, 9, 1, 0, 0, 0, 4, 0, 2, 3, 5, 2, 0, 2, 3, 2, 3, 1, 0, 1, 1, 3, 0, 1, 6, 0, 2, 0, 1, 0, 2, 3, 0, 0, 0, 1, 9, 2, 0, 1, 1, 2, 0, 0, 1, 7, 2, 3, 0, 0, 2, 2, 3, 1, 3, 1, 2, 2, 1, 5, 0, 4, 0, 0, 0, 6, 4, 3, 2, 1, 2, 2, 1, 1, 0, 1, 3, 4, 0, 1, 1, 13, 0, 0, 1]

private def checkRow (n : ℕ) (w : ℕ) : Bool :=
  (2 * (3 * w + 1) ^ 2 ≤ 12 * n + 3) && isPrimeBool (12 * n + 3 - 2 * (3 * w + 1) ^ 2)

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 1201 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 1351 ws2 = true := by decide +kernel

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

theorem OMA.solution : OMA.R_mse_2751545_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn1 hn2 _
  by_cases hmid : n ≤ 1350
  · let i := n - 1201
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 1201 i hi ws1_ok
    have hneq : 1201 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨(w : ℤ), 12 * n + 3 - 2 * (3 * w + 1) ^ 2, isPrimeBool_sound _ hck.2, by rw [Nat.cast_sub hck.1]; push_cast; ring⟩
  · let i := n - 1351
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 1351 i hi ws2_ok
    have hneq : 1351 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨(w : ℤ), 12 * n + 3 - 2 * (3 * w + 1) ^ 2, isPrimeBool_sound _ hck.2, by rw [Nat.cast_sub hck.1]; push_cast; ring⟩
