import OMAReductions.R_oeis_a399669_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a399669_r1_w123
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

private def W : List ℕ := [0, 5, 0, 0, 11, 0, 0, 17, 0, 0, 5, 0, 0, 11, 0, 0, 17, 0, 0, 23, 0, 0, 29, 0, 0, 5, 0, 0, 11, 0, 0, 5, 0, 0, 11, 0, 0, 17, 0, 0, 23, 0, 0, 29, 0, 0, 47, 0, 0, 41, 0, 0, 47, 0, 0, 53, 0, 0, 59, 0, 0, 5, 0, 0, 5, 0, 0, 5, 0, 0, 11, 0, 0, 17, 0, 0, 5, 0, 0, 11, 0, 0, 17, 0, 0, 23, 0, 0, 29, 0, 0, 5, 0, 0, 5, 0, 0, 5, 0, 0, 11, 0, 0, 17, 0, 0, 23, 0, 0, 29, 0, 0, 41, 0, 0, 5, 0, 0, 11, 0, 0, 17, 0, 0, 5, 0, 0, 5, 0, 0, 11, 0, 0, 17, 0, 0, 23, 0, 0, 29, 0, 0, 41, 0, 0, 41, 0, 0, 47, 0, 0, 53, 0, 0, 5, 0, 0, 11, 0, 0, 5, 0, 0, 11, 0, 0, 5, 0, 0, 11, 0, 0, 17, 0, 0, 5, 0, 0, 11, 0, 0, 5, 0, 0, 11, 0, 0, 5, 0, 0, 11, 0, 0, 17, 0, 0, 5, 0, 0, 11, 0, 0, 5, 0, 0, 11, 0, 0, 17, 0, 0, 23, 0, 0, 29, 0, 0, 47, 0, 0, 41, 0, 0, 47, 0, 0, 53, 0, 0, 59, 0, 0, 5, 0, 0, 11, 0, 0, 17, 0, 0, 23, 0, 0, 5, 0, 0, 11, 0, 0, 17, 0, 0, 23, 0, 0, 5, 0, 0, 11, 0, 0, 5, 0, 0, 5, 0, 0, 11, 0, 0, 17, 0, 0, 23, 0, 0, 29, 0, 0, 41, 0, 0, 41, 0, 0, 5, 0, 0, 11, 0, 0, 5, 0, 0, 5, 0, 0, 11, 0]
private def checkAll (lo len : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [] => len == 0
  | p :: rest =>
    match len with
    | 0 => false
    | l + 1 =>
      let n := lo + 1
      (n % 3 != 1 || (3 < p && 5 < 2 * n + 2 - p && p ≤ 2 * n + 2 && isPrimeBool p && isPrimeBool (2 * n + 2 - p))) && checkAll (lo + 1) l rest
private theorem checkAll_ok : checkAll 8150 300 W = true := by decide +kernel
private theorem checkAll_sound (lo len : ℕ) (w : List ℕ) (h : checkAll lo len w = true)
    (n : ℕ) (h1 : lo < n) (h2 : n ≤ lo + len) (hm : n % 3 = 1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
  induction w generalizing lo len with
  | nil => simp [checkAll] at h; omega
  | cons p tl ih =>
    cases len with
    | zero => simp [checkAll] at h
    | succ l =>
      unfold checkAll at h; simp only [Bool.and_eq_true] at h
      obtain ⟨hhead, hrest⟩ := h
      by_cases he : n = lo + 1
      · subst he
        have hnm : ((lo + 1) % 3 != 1) = false := by simp [hm]
        simp only [hnm, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hhead
        obtain ⟨⟨⟨⟨h3p, h5q⟩, hle⟩, hp⟩, hq⟩ := hhead
        exact ⟨p, 2 * (lo + 1) + 2 - p, isPrimeBool_sound _ hp, isPrimeBool_sound _ hq, h3p, h5q, by omega⟩
      · exact ih (lo + 1) l hrest (by omega) (by omega)
end OMA.P_oeis_a399669_r1_w123

theorem OMA.solution : OMA.R_oeis_a399669_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n h1 h2 hm
  exact OMA.P_oeis_a399669_r1_w123.checkAll_sound 8150 300 _ OMA.P_oeis_a399669_r1_w123.checkAll_ok n h1 h2 hm
