import OMAReductions.R_oeis_a292084_R1_H2_R1_H2_R1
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

private def ws : List ℕ := [3, 3, 11, 7, 7, 3, 7, 3, 47, 7, 23, 3, 31, 7, 3, 3, 7, 23, 7, 3, 3, 7, 11, 131, 3, 3, 3, 3, 7, 3, 7, 3, 11, 67, 3, 11, 3, 23, 47, 3, 7, 11, 3, 7, 23, 3, 3, 3, 19, 3, 3, 127, 3, 11, 7, 3, 11, 103, 7, 3, 7, 3, 3, 7, 23, 83, 3, 3, 59, 19, 3, 3, 103, 7, 23, 3, 7, 3, 19, 47, 3, 31, 31, 47, 7, 3, 71, 19, 11, 3, 3, 7, 3, 67, 3, 11, 3, 3, 11, 3, 7, 3, 3, 11, 23, 3, 3, 23, 7, 7, 3, 3, 3, 47, 7, 7, 3, 31, 7, 3, 19, 11, 71, 7, 3, 23, 3, 19, 11, 3, 3, 23, 3, 11, 47, 7, 7, 3, 7, 3, 3, 3, 11, 107, 3, 3, 11, 31, 11, 359]

private def checkRow (n q : ℕ) : Bool :=
  isPrimeBool q && isPrimeBool (((2 * n - 1) * q - 1) / 2) &&
    (q % 4 == 3) && (q ≤ 4 * n - 3) &&
    (2 * (((2 * n - 1) * q - 1) / 2) + 1 == (2 * n - 1) * q)

private def checkAll (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow n x && checkAll (n + 2) rest

private theorem ws_len : ws.length = 150 := by decide +kernel
private theorem ws_ok : checkAll 153 ws = true := by decide +kernel

private theorem checkAll_exists (l : List ℕ) (s i : ℕ) (hi : i < l.length)
    (h : checkAll s l = true) : ∃ w, checkRow (s + 2 * i) w = true := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons x rest ih =>
    unfold checkAll at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ j =>
      obtain ⟨w, hw⟩ := ih (s + 2) j (by simpa using hi) h.2
      have hidx : s + 2 + 2 * j = s + 2 * (j + 1) := by omega
      exact ⟨w, by rwa [hidx] at hw⟩

theorem OMA.solution : OMA.R_oeis_a292084_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hn2 hm
  let i := (n - 153) / 2
  have hi : i < ws.length := by rw [ws_len]; omega
  obtain ⟨w, hck⟩ := checkAll_exists ws 153 i hi ws_ok
  have hneq : 153 + 2 * i = n := by omega
  rw [hneq] at hck
  simp only [checkRow, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hck
  exact ⟨((2 * n - 1) * w - 1) / 2, w,
    isPrimeBool_sound _ hck.1.1.1.2, isPrimeBool_sound _ hck.1.1.1.1,
    hck.1.1.2, hck.1.2, hck.2⟩
