import OMAReductions.R_oeis_a185091_R2_H1_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a185091_h1_w122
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
  [11, 0, 13, 0, 2, 0, 2, 0, 3, 0, 5, 0, 5, 0, 7, 0, 2, 0, 3, 0, 67, 0, 2, 0, 3, 0, 7, 0, 5, 0, 2, 0, 3, 0, 11, 0, 5, 0, 13, 0, 7, 0, 2, 0, 3, 0, 2, 0, 3, 0, 19, 0, 5, 0, 41, 0, 7, 0, 23, 0, 11, 0, 31, 0, 11, 0, 2, 0, 3, 0, 29, 0, 5, 0, 31, 0, 7, 0, 53, 0, 19, 0, 41, 0, 2, 0, 3, 0, 13, 0, 2, 0, 3, 0, 2, 0, 3, 0, 43, 0, 5, 0, 11, 0, 7, 0, 2, 0, 3, 0, 67, 0, 5, 0, 17, 0, 7, 0, 19, 0, 17, 0, 61, 0, 11, 0, 23, 0, 13, 0, 2, 0, 3, 0, 61, 0, 2, 0, 3, 0, 7, 0, 2, 0, 3, 0, 7, 0, 5, 0, 89, 0, 7, 0, 11, 0, 47, 0, 13, 0, 11, 0, 41, 0, 13, 0, 17, 0, 41, 0, 19, 0, 17, 0, 47, 0, 19, 0, 23, 0, 47, 0, 103, 0, 23, 0, 53, 0, 31, 0, 29, 0, 53, 0, 31, 0, 2, 0, 3, 0, 31, 0, 5, 0, 2, 0, 3, 0, 41, 0, 2, 0, 3, 0, 2, 0, 3, 0, 13, 0, 5, 0, 11, 0, 7, 0, 13, 0, 11, 0, 19, 0, 11, 0, 17, 0, 13, 0, 19, 0, 2, 0, 3, 0, 17, 0, 5, 0, 19, 0, 7, 0, 23, 0, 31, 0, 23, 0, 11, 0, 61, 0, 13, 0, 29, 0, 37, 0, 29, 0, 17, 0, 31, 0, 19, 0, 2, 0, 3, 0, 2, 0, 2, 0, 3, 0, 2, 0, 3, 0, 7, 0, 5, 0, 11, 0, 7, 0, 11, 0]

private def checkAll (lo len : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [] => len == 0
  | q :: rest =>
    match len with
    | 0 => false
    | l + 1 =>
      let N := lo + 1
      (N % 2 == 0 || (2 * q ≤ N && isPrimeBool q && isPrimeBool (N - 2 * q))) && checkAll (lo + 1) l rest

private theorem checkAll_ok : checkAll 40150 300 W = true := by decide +kernel

private theorem checkAll_sound (lo len : ℕ) (w : List ℕ)
    (h : checkAll lo len w = true) (N : ℕ) (h1 : lo < N) (h2 : N ≤ lo + len) (ho : Odd N) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p + 2 * q := by
  induction w generalizing lo len with
  | nil => simp [checkAll] at h; omega
  | cons q tl ih =>
    cases len with
    | zero => simp [checkAll] at h
    | succ l =>
      unfold checkAll at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hhead, hrest⟩ := h
      by_cases he : N = lo + 1
      · subst he
        have hodd : (lo + 1) % 2 = 1 := Nat.odd_iff.mp ho
        have hne : ((lo + 1) % 2 == 0) = false := by simp [hodd]
        simp only [hne, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hhead
        exact ⟨lo + 1 - 2 * q, q, isPrimeBool_sound _ hhead.2, isPrimeBool_sound _ hhead.1.2, by omega⟩
      · exact ih (lo + 1) l hrest (by omega) (by omega)
end OMA.P_oeis_a185091_h1_w122

theorem OMA.solution : OMA.R_oeis_a185091_R2_H1_R1_H4_R1_H2_R1.H1 := by
  intro N h1 h2 ho _
  exact OMA.P_oeis_a185091_h1_w122.checkAll_sound 40150 300 _ OMA.P_oeis_a185091_h1_w122.checkAll_ok N h1 h2 ho
