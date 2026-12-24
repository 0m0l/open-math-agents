import OMAReductions.R_oeis_a232398_R1_H2_R1_H2_R1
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

private def ws1 : List (ℕ × ℕ) := [(2, 2), (2, 5), (1, 3), (2, 3), (1, 1), (1, 2), (2, 2), (2, 5), (1, 3), (2, 3), (1, 1), (1, 2), (2, 2), (3, 4), (1, 3), (2, 3), (2, 4), (4, 5), (3, 3), (3, 4), (4, 4), (1, 4), (2, 4), (3, 6), (1, 5), (3, 4), (4, 4), (1, 6), (1, 1), (1, 2), (2, 2), (2, 5), (1, 3), (2, 3), (3, 5), (4, 5), (3, 3), (2, 5), (2, 6), (1, 4), (2, 4), (4, 5), (4, 6), (3, 4), (3, 7), (5, 6), (4, 8), (4, 5), (4, 6), (2, 7), (4, 4), (4, 7), (6, 6), (5, 6), (1, 5), (2, 5), (5, 5), (5, 6), (1, 1), (1, 2), (2, 2), (1, 6), (1, 3), (2, 3), (1, 7), (4, 5), (3, 3), (1, 6), (2, 6), (1, 4), (2, 4), (3, 6), (1, 1), (1, 2), (2, 2), (4, 7), (1, 3), (2, 3), (1, 1), (1, 2), (2, 2), (5, 6), (1, 1), (1, 2), (2, 2), (2, 5), (1, 3), (2, 3), (3, 5), (1, 4), (3, 3), (2, 7), (2, 8), (1, 4), (2, 4), (4, 5), (4, 6), (3, 4), (1, 5), (2, 5), (4, 4), (2, 7), (3, 5), (2, 7), (4, 4), (2, 5), (3, 7), (6, 9), (1, 5), (2, 5), (5, 5), (5, 6), (1, 1), (1, 2), (1, 1), (1, 2), (2, 2), (2, 3), (1, 3), (2, 3), (3, 3), (6, 7), (3, 3), (1, 4), (1, 1), (1, 2), (2, 2), (3, 4), (1, 3), (2, 3), (5, 5), (2, 7), (3, 3), (3, 6), (4, 4), (1, 4), (2, 4), (7, 8), (1, 1), (1, 2), (2, 2), (2, 5), (1, 1), (1, 2), (2, 2), (1, 8), (1, 3), (2, 3), (1, 7), (1, 4)]
private def ws2 : List (ℕ × ℕ) := [(3, 3), (2, 5), (3, 7), (1, 4), (2, 4), (5, 6), (5, 7), (3, 4), (3, 9), (4, 7), (4, 4), (4, 5), (1, 1), (1, 2), (2, 2), (2, 5), (1, 3), (2, 3), (1, 5), (2, 5), (3, 3), (1, 6), (1, 1), (1, 2), (2, 2), (4, 5), (1, 3), (2, 3), (1, 7), (4, 5), (1, 1), (1, 2), (2, 2), (1, 4), (1, 1), (1, 2), (2, 2), (3, 4), (1, 3), (2, 3), (5, 5), (1, 4), (1, 1), (1, 2), (2, 2), (1, 4), (1, 3), (2, 3), (1, 5), (3, 4), (3, 3), (5, 8), (4, 4), (1, 4), (2, 4), (6, 7), (4, 4), (3, 4), (6, 8), (4, 5), (1, 1), (1, 2), (2, 2), (4, 7), (1, 1), (1, 2), (2, 2), (4, 5), (1, 3), (2, 3), (2, 6), (1, 4), (3, 3), (3, 6), (5, 5), (1, 4), (2, 4), (1, 8), (1, 1), (1, 2), (2, 2), (3, 8), (1, 3), (2, 3), (1, 1), (1, 2), (2, 2), (2, 5), (1, 1), (1, 2), (2, 2), (2, 5), (1, 3), (2, 3), (3, 5), (1, 4), (3, 3), (4, 5), (4, 6), (1, 4), (2, 4), (4, 5), (4, 6), (3, 4), (1, 5), (2, 5), (4, 4), (1, 8), (3, 5), (2, 7), (4, 4), (2, 5), (1, 1), (1, 2), (2, 2), (2, 5), (1, 3), (2, 3), (1, 1), (1, 2), (2, 2), (4, 5), (1, 3), (2, 3), (1, 1), (1, 2), (2, 2), (3, 4), (1, 3), (2, 3), (2, 4), (2, 9), (3, 3), (3, 4), (4, 4), (1, 4), (2, 4), (7, 8), (1, 5), (3, 4), (4, 4), (1, 6), (1, 1), (1, 2), (2, 2), (2, 5), (1, 3), (2, 3), (3, 5), (4, 5)]

private def checkRow (n : ℕ) (km : ℕ × ℕ) : Bool :=
  let k := km.1
  let m := km.2
  let s := (2 ^ k - k) + (2 ^ m - m)
  (0 < k) && (k ≤ m) && (s < n) && isPrimeBool (n - s) && (n == (n - s) + s)

private def checkAll (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 1) rest

private theorem ws1_len : ws1.length = 150 := by decide +kernel
private theorem ws2_len : ws2.length = 150 := by decide +kernel
private theorem ws1_ok : checkAll 50151 ws1 = true := by decide +kernel
private theorem ws2_ok : checkAll 50301 ws2 = true := by decide +kernel

private theorem checkAll_exists (l : List (ℕ × ℕ)) (s i : ℕ) (hi : i < l.length)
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

theorem OMA.solution : OMA.R_oeis_a232398_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2
  by_cases hmid : n ≤ 50300
  · let i := n - 50151
    have hi : i < ws1.length := by rw [ws1_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws1 50151 i hi ws1_ok
    have hneq : 50151 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
    exact ⟨n - ((2 ^ w.1 - w.1) + (2 ^ w.2 - w.2)), w.1, w.2, isPrimeBool_sound _ hck.1.2, hck.1.1.1.1, hck.1.1.1.2, by omega⟩
  · let i := n - 50301
    have hi : i < ws2.length := by rw [ws2_len]; omega
    obtain ⟨w, hck⟩ := checkAll_exists ws2 50301 i hi ws2_ok
    have hneq : 50301 + i = n := by omega
    rw [hneq] at hck
    simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
    exact ⟨n - ((2 ^ w.1 - w.1) + (2 ^ w.2 - w.2)), w.1, w.2, isPrimeBool_sound _ hck.1.2, hck.1.1.1.1, hck.1.1.1.2, by omega⟩
