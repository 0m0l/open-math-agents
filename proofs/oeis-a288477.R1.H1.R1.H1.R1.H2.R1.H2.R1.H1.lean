import OMAReductions.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1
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

private def ws : List ℕ := [2, 2, 3, 5, 4, 2, 2, 2, 9, 3, 1, 2, 1, 1, 1, 4, 2, 5, 5, 3, 2, 3, 3, 9, 1, 4, 2, 2, 1, 4, 2, 3, 1, 1, 7, 1, 4, 2, 1, 1, 2, 2, 1, 18, 1, 1, 2, 8, 1, 1, 3, 3, 1, 1, 4, 1, 2, 5, 1, 1, 1, 2, 2, 2, 3, 3, 4, 1, 2, 3, 1, 3, 1, 9, 1, 1, 4, 1, 6, 1, 1, 7, 3, 2, 4, 2, 12, 1, 5, 1, 3, 3, 2, 2, 9, 4, 2, 1, 2, 3]

private def checkRow (m k : ℕ) : Bool :=
  (1 ≤ k) && isPrimeBool (if k % 2 = 0 then m + 2 ^ k + 1 else m + 2 ^ k - 1)

private def checkAll (m : ℕ) : List ℕ → Bool
  | [] => true
  | x :: rest => checkRow m x && checkAll (m + 12) rest

private theorem ws_len : ws.length = 100 := by decide +kernel
private theorem ws_ok : checkAll 17592 ws = true := by decide +kernel

private theorem checkAll_exists (l : List ℕ) (s i : ℕ) (hi : i < l.length)
    (h : checkAll s l = true) : ∃ w, checkRow (s + 12 * i) w = true := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons x rest ih =>
    unfold checkAll at h
    simp only [Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨x, by simpa using h.1⟩
    | succ j =>
      obtain ⟨w, hw⟩ := ih (s + 12) j (by simpa using hi) h.2
      have hidx : s + 12 + 12 * j = s + 12 * (j + 1) := by omega
      exact ⟨w, by rwa [hidx] at hw⟩

theorem OMA.solution : OMA.R_oeis_a288477_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m hm1 hm2 h4 h3
  let i := (m - 17592) / 12
  have hi : i < ws.length := by rw [ws_len]; omega
  obtain ⟨w, hck⟩ := checkAll_exists ws 17592 i hi ws_ok
  have hmeq : 17592 + 12 * i = m := by omega
  rw [hmeq] at hck
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at hck
  refine ⟨w, hck.1, ?_⟩
  by_cases hw : w % 2 = 0
  · simp [hw] at hck ⊢; exact isPrimeBool_sound _ hck.2
  · simp [hw] at hck ⊢; exact isPrimeBool_sound _ hck.2
