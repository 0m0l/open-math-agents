import OMAReductions.R_oeis_a061357_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a061357_w121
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

private def W : List ℕ :=
  [78, 41, 96, 63, 28, 93, 30, 31, 72, 33, 22, 21, 24, 23, 24, 27, 26, 81, 282, 59, 60, 45, 76, 237, 48, 73, 90, 39, 38, 69, 42, 41, 150, 45, 2, 3, 114, 1, 78, 3, 2, 81, 126, 55, 54, 57, 56, 135, 102, 17, 132, 15, 14, 63, 12, 17, 24, 15, 20, 21, 18, 19, 126, 87, 104, 33, 144, 31, 30, 3, 28, 111, 6, 7, 42, 3, 4, 39, 90, 1, 42, 129, 16, 147, 18, 13, 96, 15, 10, 9, 12, 11, 174, 57, 22, 135, 54, 19, 18, 111, 2, 21, 66, 65, 114, 63, 154, 9, 42, 7, 12, 39, 10, 75, 36, 35, 180, 51, 80, 3, 48, 89, 90, 45, 26, 87, 24, 55, 90, 141, 52, 51, 66, 17, 54, 33, 14, 231, 60, 59, 42, 69, 26, 45, 66, 23, 66, 195, 50, 33, 48, 79, 30, 117, 56, 33, 54, 41, 60, 9, 38, 249, 120, 47, 48, 177, 16, 45, 102, 19, 48, 99, 94, 57, 24, 7, 54, 99, 10, 81, 30, 31, 84, 15, 34, 3, 84, 89, 72, 21, 8, 69, 90, 5, 72, 207, 14, 15, 132, 11, 12, 99, 80, 15, 6, 7, 24, 129, 10, 21, 60, 1, 90, 63, 4, 3, 66, 49, 282, 51, 10, 9, 54, 73, 6, 57, 44, 39, 150, 31, 192, 165, 34, 135, 36, 25, 24, 39, 28, 21, 30, 29, 24, 33, 26, 15, 36, 29, 18, 51, 20, 171, 84, 23, 42, 45, 26, 39, 222, 41, 42, 195, 64, 3, 66, 5, 36, 69, 2, 57, 60, 5, 54, 3, 8, 93, 6, 59, 18, 3, 20, 15, 114, 13, 18, 15, 10, 165, 12, 7, 78, 9, 10, 33, 84, 35, 30, 99, 2, 3]

private def checkAll (lo len : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [] => len == 0
  | k :: rest =>
    match len with
    | 0 => false
    | l + 1 =>
      let n := lo + 1
      (0 < k && k < n && isPrimeBool (n - k) && isPrimeBool (n + k)) && checkAll (lo + 1) l rest

private theorem checkAll_ok : checkAll 16150 300 W = true := by decide +kernel

private theorem checkAll_sound (lo len : ℕ) (w : List ℕ)
    (h : checkAll lo len w = true) (n : ℕ) (h1 : lo < n) (h2 : n ≤ lo + len) :
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (n - k).Prime ∧ (n + k).Prime := by
  induction w generalizing lo len with
  | nil => simp [checkAll] at h; omega
  | cons k tl ih =>
    cases len with
    | zero => simp [checkAll] at h
    | succ l =>
      unfold checkAll at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨h0, hlt⟩, hm⟩, hp⟩, hrest⟩ := h
      by_cases he : n = lo + 1
      · subst he
        exact ⟨k, h0, hlt, isPrimeBool_sound _ hm, isPrimeBool_sound _ hp⟩
      · exact ih (lo + 1) l hrest (by omega) (by omega)
end OMA.P_oeis_a061357_w121

theorem OMA.solution : OMA.R_oeis_a061357_R2_H2_R1_H2_R1.H1 := by
  intro n h1 h2 _
  exact OMA.P_oeis_a061357_w121.checkAll_sound 16150 300 _ OMA.P_oeis_a061357_w121.checkAll_ok n h1 h2
