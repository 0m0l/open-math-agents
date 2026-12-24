import OMAReductions.R_oeis_a258811_R1_H1_R1_H2_R1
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

private def ws1 : List ℕ := [419, 419, 179, 59, 17, 11, 59, 419, 179, 29, 11, 59, 2309, 269, 3, 179, 29, 599, 11, 5, 191, 5, 239, 11, 5, 11, 5, 149, 191, 41, 17, 5, 179, 29, 17, 59, 419, 29, 11, 71, 599, 5, 5099, 2087, 11, 17, 569, 599, 17, 107, 137, 239, 29, 17, 5, 101, 3, 239, 29, 29, 41, 29, 5, 17, 5, 11, 5, 179, 29, 5, 41, 29, 29, 11, 17, 11, 4049, 59, 29, 149, 17, 29, 419, 461, 17, 1091, 659, 5, 41, 419, 17, 5, 419, 197, 29, 41, 5, 5, 17, 11, 17, 29, 29, 71, 3, 59, 2729, 3, 227, 11, 419, 28349, 569, 11, 29, 17, 29, 5, 59, 5, 11, 3329, 3, 17, 11, 17, 1319, 5, 17, 11, 11, 809, 5, 311, 41, 149, 5, 3, 11, 107, 149, 13679, 59, 11, 11, 137, 2999, 5, 29, 29]
private def ws2 : List ℕ := [17, 59, 179, 107, 107, 11, 149, 29, 59, 197, 101, 5, 5, 11, 347, 107, 239, 59, 17, 71, 11, 5, 59, 29, 5, 17, 419, 149, 71, 3, 29, 1949, 5, 137, 11, 347, 149, 5, 311, 821, 11, 179, 659, 11, 2087, 227, 5, 5, 107, 17, 29, 5, 569, 41, 5, 11, 3, 1049, 71, 59, 461, 29, 3, 17, 17, 197, 149, 3359, 29, 17, 41, 3, 5, 149, 1949, 281, 59, 5, 11, 1301, 59, 17789, 29, 59, 5, 17, 2549, 269, 311, 5, 179, 569, 659, 179, 1319, 17, 5, 29, 11, 11, 137, 3, 59, 461, 3, 17, 59, 29, 227, 107, 11, 179, 2129, 11, 71, 17, 3, 29, 41, 17, 41, 239, 6299, 149, 5, 137, 3329, 599, 419, 41, 17, 5, 569, 71, 71, 11, 269, 149, 239, 11, 41, 179, 5, 419, 17, 1019, 3, 5, 821, 2129]

private def checkRow (n w : ℕ) : Bool :=
  isPrimeBool w && isPrimeBool (w + 2) && isPrimeBool (n * (w + 1) - 1) && isPrimeBool (n * (w + 1) + 1) && (w + n ≤ n ^ 2 + 5) && (0 < n * (w + 1))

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

theorem OMA.solution : OMA.R_oeis_a258811_R1_H1_R1_H2_R1.H1 := by
  intro n hn1 hn2
  by_cases hmid : n ≤ 300
  · let i := n - 151
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 151 i hi ws1_ok
    have hneq : 151 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, n * (w + 1) - 1, isPrimeBool_sound _ hck.1.1.1.1.1, isPrimeBool_sound _ hck.1.1.1.1.2, isPrimeBool_sound _ hck.1.1.1.2, isPrimeBool_sound _ (by simpa [show n * (w + 1) - 1 + 2 = n * (w + 1) + 1 by omega] using hck.1.1.2), by omega, hck.1.2⟩
  · let i := n - 301
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 301 i hi ws2_ok
    have hneq : 301 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
    exact ⟨w, n * (w + 1) - 1, isPrimeBool_sound _ hck.1.1.1.1.1, isPrimeBool_sound _ hck.1.1.1.1.2, isPrimeBool_sound _ hck.1.1.1.2, isPrimeBool_sound _ (by simpa [show n * (w + 1) - 1 + 2 = n * (w + 1) + 1 by omega] using hck.1.1.2), by omega, hck.1.2⟩
