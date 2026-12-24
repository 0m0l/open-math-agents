import OMAReductions.R_oeis_a090967_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a090967_w120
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
  [5, 7, 19, 11, 13, 43, 17, 19, 31, 23, 53, 37, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 7, 3, 5, 7, 3, 5, 3, 3, 5, 7, 11, 11, 3, 5, 7, 19, 11, 13, 31, 17, 19, 31, 3, 5, 3, 5, 7, 3, 5, 7, 19, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 43, 3, 5, 7, 29, 11, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 37, 29, 29, 31, 83, 37, 3, 3, 5, 3, 5, 7, 13, 11, 13, 19, 17, 19, 61, 23, 29, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 7, 59, 11, 3, 5, 7, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 29, 17, 19, 41, 23, 37, 41, 29, 31, 3, 5, 7, 3, 5, 7, 59, 11, 13, 3, 5, 7, 71, 11, 13, 83, 17, 3, 5, 7, 37, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 3, 5, 7, 31, 11, 13, 37, 17, 19, 3, 5, 7, 79, 11, 13, 3, 5, 7, 61, 11, 13, 67, 3, 5, 7, 23, 11, 3, 3, 5, 7, 11, 11, 13, 3, 5, 7, 23, 11, 13, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 19, 11, 13, 3, 3, 5, 7, 11, 11, 13, 17, 17, 3, 5, 7, 67, 11, 13, 31, 17, 19, 3, 3, 5, 7, 11, 11, 13, 17, 17, 19, 23, 23, 61, 29, 29, 31, 53, 37, 37, 41, 41, 3, 5, 7, 109, 3, 5, 7, 17, 11, 13, 23, 17, 3, 5, 7, 3, 5, 7, 31, 3, 5, 7, 17, 11, 3]

private def checkAll (lo len : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [] => len == 0
  | p :: rest =>
    match len with
    | 0 => false
    | l + 1 =>
      let n := lo + 1
      (p ≤ 2 * n && isPrimeBool p && isPrimeBool (2 * n - p)) && checkAll (lo + 1) l rest

private theorem checkAll_ok : checkAll 10150 300 W = true := by decide +kernel

private theorem checkAll_sound (lo len : ℕ) (w : List ℕ)
    (h : checkAll lo len w = true) (n : ℕ) (h1 : lo < n) (h2 : n ≤ lo + len) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * n := by
  induction w generalizing lo len with
  | nil => simp [checkAll] at h; omega
  | cons p tl ih =>
    cases len with
    | zero => simp [checkAll] at h
    | succ l =>
      unfold checkAll at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hle, hp⟩, hq⟩, hrest⟩ := h
      by_cases he : n = lo + 1
      · subst he
        exact ⟨p, 2 * (lo + 1) - p, isPrimeBool_sound _ hp, isPrimeBool_sound _ hq, by omega⟩
      · exact ih (lo + 1) l hrest (by omega) (by omega)
end OMA.P_oeis_a090967_w120

theorem OMA.solution : OMA.R_oeis_a090967_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2
  exact OMA.P_oeis_a090967_w120.checkAll_sound 10150 300 _ OMA.P_oeis_a090967_w120.checkAll_ok n h1 h2
