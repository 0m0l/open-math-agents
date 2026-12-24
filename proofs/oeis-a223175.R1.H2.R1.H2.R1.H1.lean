import OMAReductions.R_oeis_a223175_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a223175_w122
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
  [0, 3, 0, 7, 0, 41, 0, 37, 0, 19, 0, 5, 0, 19, 0, 2, 0, 2, 0, 43, 0, 17, 0, 3, 0, 3, 0, 2, 0, 11, 0, 7, 0, 2, 0, 3, 0, 19, 0, 5, 0, 2, 0, 67, 0, 13, 0, 11, 0, 3, 0, 5, 0, 2, 0, 7, 0, 2, 0, 11, 0, 3, 0, 11, 0, 3, 0, 7, 0, 23, 0, 17, 0, 7, 0, 13, 0, 2, 0, 13, 0, 5, 0, 17, 0, 3, 0, 11, 0, 11, 0, 73, 0, 7, 0, 2, 0, 7, 0, 11, 0, 2, 0, 3, 0, 2, 0, 17, 0, 3, 0, 17, 0, 3, 0, 13, 0, 2, 0, 5, 0, 13, 0, 19, 0, 3, 0, 19, 0, 5, 0, 23, 0, 31, 0, 7, 0, 17, 0, 79, 0, 2, 0, 23, 0, 7, 0, 2, 0, 3, 0, 19, 0, 2, 0, 3, 0, 7, 0, 23, 0, 3, 0, 19, 0, 5, 0, 11, 0, 19, 0, 5, 0, 11, 0, 37, 0, 5, 0, 29, 0, 7, 0, 13, 0, 23, 0, 7, 0, 11, 0, 29, 0, 7, 0, 23, 0, 17, 0, 61, 0, 23, 0, 29, 0, 13, 0, 2, 0, 23, 0, 67, 0, 11, 0, 2, 0, 151, 0, 11, 0, 2, 0, 3, 0, 2, 0, 89, 0, 3, 0, 5, 0, 3, 0, 13, 0, 17, 0, 5, 0, 13, 0, 29, 0, 5, 0, 7, 0, 5, 0, 2, 0, 19, 0, 7, 0, 29, 0, 3, 0, 7, 0, 23, 0, 7, 0, 17, 0, 23, 0, 37, 0, 17, 0, 5, 0, 19, 0, 11, 0, 53, 0, 19, 0, 23, 0, 2, 0, 19, 0, 2, 0, 2, 0, 3, 0, 2, 0, 3]

private def checkAll (lo len : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [] => len == 0
  | q :: rest =>
    match len with
    | 0 => false
    | l + 1 =>
      let m := lo + 1
      (m % 2 == 0 || (8 * q ≤ m && isPrimeBool q && isPrimeBool (m - 8 * q))) && checkAll (lo + 1) l rest

private theorem checkAll_ok : checkAll 40151 300 W = true := by decide +kernel

private theorem checkAll_sound (lo len : ℕ) (w : List ℕ)
    (h : checkAll lo len w = true) (m : ℕ) (h1 : lo < m) (h2 : m ≤ lo + len) (ho : Odd m) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 8 * q := by
  induction w generalizing lo len with
  | nil => simp [checkAll] at h; omega
  | cons q tl ih =>
    cases len with
    | zero => simp [checkAll] at h
    | succ l =>
      unfold checkAll at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hhead, hrest⟩ := h
      by_cases he : m = lo + 1
      · subst he
        have hodd : (lo + 1) % 2 = 1 := Nat.odd_iff.mp ho
        have hne : ((lo + 1) % 2 == 0) = false := by simp [hodd]
        simp only [hne, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hhead
        exact ⟨lo + 1 - 8 * q, q, isPrimeBool_sound _ hhead.2, isPrimeBool_sound _ hhead.1.2, by omega⟩
      · exact ih (lo + 1) l hrest (by omega) (by omega)
end OMA.P_oeis_a223175_w122

theorem OMA.solution : OMA.R_oeis_a223175_R1_H2_R1_H2_R1.H1 := by
  intro m h1 h2 ho _ _ _
  exact OMA.P_oeis_a223175_w122.checkAll_sound 40151 300 _ OMA.P_oeis_a223175_w122.checkAll_ok m h1 h2 ho
