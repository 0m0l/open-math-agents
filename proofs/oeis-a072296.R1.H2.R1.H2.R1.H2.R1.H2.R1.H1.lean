import OMAReductions.R_oeis_a072296_R1_H2_R1_H2_R1_H2_R1_H2_R1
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

private def ws1 : List ℕ := [10, 1, 1, 13, 1, 1, 1, 1, 1, 1, 7, 1, 9, 1, 1, 13, 1, 5, 1, 1, 1, 11, 1, 8, 1, 1, 1, 1, 5, 1, 1, 14, 1, 2, 1, 3, 20, 1, 7, 1, 1, 1, 1, 1, 1, 12, 1, 9, 1, 1, 1, 1, 1, 7, 1, 1, 9, 1, 2, 1, 7, 1, 1, 1, 1, 5, 1, 1, 2, 1, 2, 1, 5, 1, 1, 1, 1, 5, 8, 1, 2, 1, 4, 1, 1, 3, 1, 1, 3, 1, 1, 5, 1, 1, 1, 1, 5, 1, 1, 1, 1, 15, 1, 2, 1, 2, 1, 19, 1, 1, 1, 1, 1, 1, 1, 1, 15, 1, 1, 1, 13, 1, 15, 1, 1, 1, 4, 1, 1, 1, 10, 5, 1, 2, 1, 2, 1, 6, 1, 1, 3, 1, 1, 8, 1, 1, 1, 4, 8, 1]
private def ws2 : List ℕ := [1, 11, 4, 1, 1, 1, 9, 1, 7, 1, 1, 1, 4, 5, 1, 3, 4, 1, 2, 1, 5, 1, 1, 30, 1, 2, 1, 9, 1, 1, 1, 1, 1, 1, 1, 1, 11, 10, 1, 1, 1, 5, 5, 1, 1, 1, 5, 6, 1, 1, 1, 9, 1, 7, 1, 1, 1, 4, 7, 1, 7, 4, 1, 1, 1, 5, 1, 9, 3, 1, 2, 1, 4, 1, 1, 3, 5, 1, 3, 1, 1, 9, 1, 1, 1, 1, 1, 1, 1, 1, 15, 1, 11, 12, 1, 1, 1, 1, 5, 1, 7, 1, 1, 13, 1, 2, 1, 4, 1, 1, 1, 6, 5, 1, 1, 1, 4, 1, 2, 1, 3, 1, 1, 12, 1, 2, 1, 4, 1, 1, 1, 4, 1, 2, 1, 10, 1, 1, 3, 1, 1, 10, 9, 1, 1, 3, 1, 1, 3, 1]

private def checkRow (n : ℕ) (w : ℕ) : Bool :=
  !isPrimeBool (6 * n + 5) || ((0 < w) && (w ≤ n) && isPrimeBool (6 * (n - w) + 5) && isPrimeBool (6 * (n + w) + 5))

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 181 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 331 ws2 = true := by decide +kernel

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

theorem OMA.solution : OMA.R_oeis_a072296_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 hp _
  by_cases hmid : n ≤ 330
  · let i := n - 181
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 181 i hi ws1_ok
    have hneq : 181 + i = n := by omega
    rw [hneq] at hck
    have hpb : isPrimeBool (6 * n + 5) = true := isPrimeBool_complete _ hp
    simp only [checkRow, hpb, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, hck.1.1.1, hck.1.1.2, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2⟩
  · let i := n - 331
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 331 i hi ws2_ok
    have hneq : 331 + i = n := by omega
    rw [hneq] at hck
    have hpb : isPrimeBool (6 * n + 5) = true := isPrimeBool_complete _ hp
    simp only [checkRow, hpb, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, hck.1.1.1, hck.1.1.2, isPrimeBool_sound _ hck.1.2, isPrimeBool_sound _ hck.2⟩
