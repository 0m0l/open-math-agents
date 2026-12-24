import OMAReductions.R_oeis_a240233_R2_H2_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a240233_w123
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

private def W : List ℕ := [7, 127, 11, 19, 17, 11, 499, 421, 43, 19, 7, 7, 43, 103, 67, 7, 17, 5, 43, 37, 97, 7, 23, 5, 67, 31, 317, 241, 13, 7, 31, 5, 61, 149, 163, 421, 67, 31, 89, 31, 71, 7, 41, 53, 73, 5, 17, 151, 23, 53, 37, 97, 5, 83, 47, 17, 67, 113, 19, 47, 41, 67, 31, 29, 17, 17, 5, 71, 193, 59, 191, 157, 23, 19, 7, 5, 7, 11, 23, 61, 97, 157, 163, 19, 37, 101, 79, 13, 29, 7, 37, 37, 43, 83, 19, 7, 47, 41, 23, 11, 5, 5, 43, 383, 19, 11, 239, 13, 53, 13, 401, 17, 11, 59, 29, 47, 5, 11, 79, 13, 17, 59, 53, 19, 7, 191, 29, 31, 19, 151, 5, 7, 83, 149, 101, 251, 59, 71, 173, 41, 211, 29, 23, 83, 13, 5, 89, 43, 53, 11, 5, 59, 43, 73, 23, 11, 5, 13, 113, 11, 41, 139, 11, 5, 7, 61, 109, 331, 139, 43, 31, 19, 281, 43, 13, 127, 107, 43, 19, 7, 7, 5, 151, 149, 59, 67, 47, 233, 13, 43, 7, 149, 173, 19, 113, 7, 67, 31, 19, 13, 47, 7, 443, 193, 23, 17, 59, 71, 163, 23, 11, 59, 11, 53, 7, 257, 17, 163, 59, 41, 11, 7, 43, 73, 11, 31, 19, 5, 13, 19, 31, 359, 53, 23, 11, 17, 5, 23, 113, 37, 5, 97, 103, 29, 61, 167, 67, 5, 59, 31, 137, 47, 83, 23, 23, 11, 59, 11, 5, 41, 137, 97, 313, 73, 11, 251, 137, 53, 53, 41, 17, 29, 5, 13, 53, 137, 47, 101, 19, 31, 67, 17, 5, 5, 19, 37, 17, 11, 79, 11, 31, 19, 53, 103, 7, 17, 67, 41, 29, 47]
private def checkAll (lo len : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [] => len == 0
  | p :: rest =>
    match len with
    | 0 => false
    | l + 1 =>
      let n := lo + 1
      (isPrimeBool p && isPrimeBool (p + 6 * n) && isPrimeBool (p + 12 * n)) && checkAll (lo + 1) l rest
private theorem checkAll_ok : checkAll 6150 300 W = true := by decide +kernel
private theorem checkAll_sound (lo len : ℕ) (w : List ℕ) (h : checkAll lo len w = true)
    (n : ℕ) (h1 : lo < n) (h2 : n ≤ lo + len) :
    ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (p + 6 * n) ∧ Nat.Prime (p + 12 * n) := by
  induction w generalizing lo len with
  | nil => simp [checkAll] at h; omega
  | cons p tl ih =>
    cases len with
    | zero => simp [checkAll] at h
    | succ l =>
      unfold checkAll at h; simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨hp, h6⟩, h12⟩, hrest⟩ := h
      by_cases he : n = lo + 1
      · subst he
        exact ⟨p, isPrimeBool_sound _ hp, isPrimeBool_sound _ h6, isPrimeBool_sound _ h12⟩
      · exact ih (lo + 1) l hrest (by omega) (by omega)
end OMA.P_oeis_a240233_w123

theorem OMA.solution : OMA.R_oeis_a240233_R2_H2_R1_H2_R1.H1 := by
  intro n h1 h2 _
  exact OMA.P_oeis_a240233_w123.checkAll_sound 6150 300 _ OMA.P_oeis_a240233_w123.checkAll_ok n h1 h2
