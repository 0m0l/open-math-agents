import OMAReductions.R_oeis_a133802_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a133802_w121
open OMA.S_oeis_a133802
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

private def isCousinBool (p : ℕ) : Bool :=
  isPrimeBool p && (isPrimeBool (p + 4) || (4 < p && isPrimeBool (p - 4)))

private theorem isCousinBool_sound (p : ℕ) (h : isCousinBool p = true) : IsCousinPrime p := by
  unfold isCousinBool at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp, h4 | ⟨hlt, hm4⟩⟩ := h
  · exact ⟨isPrimeBool_sound _ hp, Or.inl (isPrimeBool_sound _ h4)⟩
  · exact ⟨isPrimeBool_sound _ hp, Or.inr ⟨hlt, isPrimeBool_sound _ hm4⟩⟩

private def W : List ℕ :=
  [0, 131, 0, 67, 0, 163, 0, 71, 0, 163, 0, 79, 0, 167, 0, 79, 0, 1489, 0, 83, 0, 1489, 0, 877, 0, 1493, 0, 877, 0, 97, 0, 3, 0, 97, 0, 3, 0, 101, 0, 7, 0, 13, 0, 11, 0, 13, 0, 19, 0, 17, 0, 19, 0, 277, 0, 3, 0, 277, 0, 3, 0, 3, 0, 7, 0, 3, 0, 11, 0, 7, 0, 13, 0, 11, 0, 13, 0, 19, 0, 17, 0, 19, 0, 307, 0, 23, 0, 307, 0, 37, 0, 311, 0, 37, 0, 37, 0, 41, 0, 37, 0, 43, 0, 41, 0, 43, 0, 79, 0, 47, 0, 79, 0, 967, 0, 83, 0, 967, 0, 67, 0, 971, 0, 67, 0, 67, 0, 71, 0, 67, 0, 79, 0, 71, 0, 79, 0, 79, 0, 83, 0, 79, 0, 277, 0, 83, 0, 277, 0, 97, 0, 281, 0, 97, 0, 97, 0, 101, 0, 97, 0, 103, 0, 101, 0, 103, 0, 109, 0, 107, 0, 109, 0, 307, 0, 113, 0, 307, 0, 127, 0, 311, 0, 127, 0, 127, 0, 131, 0, 127, 0, 163, 0, 131, 0, 163, 0, 439, 0, 3, 0, 439, 0, 3, 0, 443, 0, 7, 0, 13, 0, 11, 0, 13, 0, 19, 0, 17, 0, 19, 0, 163, 0, 23, 0, 163, 0, 1009, 0, 3, 0, 1009, 0, 3, 0, 1013, 0, 7, 0, 13, 0, 11, 0, 13, 0, 19, 0, 17, 0, 19, 0, 193, 0, 23, 0, 193, 0, 229, 0, 197, 0, 229, 0, 37, 0, 3, 0, 37, 0, 3, 0, 41, 0, 7, 0, 13, 0, 11, 0, 13, 0, 19, 0, 17, 0, 19, 0, 229, 0, 3, 0, 229, 0, 3, 0, 233, 0, 7, 0, 13]

private def checkAll (lo len : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [] => len == 0
  | p :: rest =>
    match len with
    | 0 => false
    | l + 1 =>
      let n := lo + 1
      (n % 2 == 1 || (p ≤ n && isCousinBool p && isCousinBool (n - p))) && checkAll (lo + 1) l rest

private theorem checkAll_ok : checkAll 10400 300 W = true := by decide +kernel

private theorem checkAll_sound (lo len : ℕ) (w : List ℕ)
    (h : checkAll lo len w = true) (n : ℕ) (h1 : lo < n) (h2 : n ≤ lo + len) (hev : Even n) :
    ∃ p q : ℕ, IsCousinPrime p ∧ IsCousinPrime q ∧ n = p + q := by
  induction w generalizing lo len with
  | nil => simp [checkAll] at h; omega
  | cons p tl ih =>
    cases len with
    | zero => simp [checkAll] at h
    | succ l =>
      unfold checkAll at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hhead, hrest⟩ := h
      by_cases he : n = lo + 1
      · subst he
        have hm0 : (lo + 1) % 2 = 0 := Nat.even_iff.mp hev
        have hne : ((lo + 1) % 2 == 1) = false := by simp [hm0]
        simp only [hne, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hhead
        exact ⟨p, lo + 1 - p, isCousinBool_sound _ hhead.1.2, isCousinBool_sound _ hhead.2, by omega⟩
      · exact ih (lo + 1) l hrest (by omega) (by omega)
end OMA.P_oeis_a133802_w121

theorem OMA.solution : OMA.R_oeis_a133802_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 hev
  exact OMA.P_oeis_a133802_w121.checkAll_sound 10400 300 _ OMA.P_oeis_a133802_w121.checkAll_ok n h1 h2 hev
