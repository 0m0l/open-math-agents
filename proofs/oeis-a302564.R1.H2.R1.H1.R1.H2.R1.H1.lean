import OMAReductions.R_oeis_a302564_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a302564_h1_w124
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

private def W : List ℕ := [2, 3, 3, 5, 1, 5, 2, 6, 3, 1, 7, 2, 1, 3, 1, 1, 2, 2, 3, 3, 5, 7, 1, 5, 2, 6, 3, 1, 13, 2, 1, 3, 2, 10, 1, 1, 2, 1, 3, 1, 6, 2, 5, 1, 6, 2, 7, 1, 10, 1, 1, 2, 2, 3, 3, 1, 12, 2, 5, 3, 1, 7, 2, 5, 3, 1, 17, 2, 1, 3, 2, 12, 1, 5, 1, 6, 2, 7, 1, 13, 2, 17, 1, 10, 2, 1, 3, 2, 1, 3, 2, 23, 3, 5, 7, 6, 5, 7, 1, 1, 1, 2, 1, 1, 1, 2, 2, 1, 3, 2, 5, 3, 5, 1, 6, 2, 7, 3, 1, 1, 1, 2, 2, 1, 1, 1, 2, 2, 3, 3, 1, 5, 1, 1, 2, 2, 3, 1, 5, 2, 5, 3, 1, 6, 2, 5, 3, 1, 10, 2, 5, 3, 1, 1, 1, 1, 2, 2, 3, 1, 1, 2, 1, 3, 2, 6, 3, 5, 1, 1, 2, 2, 3, 1, 7, 1, 5, 1, 6, 1, 1, 2, 1, 3, 2, 5, 3, 5, 5, 1, 1, 2, 2, 1, 3, 2, 18, 3, 1, 6, 2, 5, 1, 6, 1, 7, 2, 10, 1, 11, 2, 10, 3, 11, 1, 1, 2, 1, 1, 1, 2, 2, 3, 1, 6, 1, 5, 2, 6, 3, 1, 5, 2, 5, 3, 6, 10, 1, 5, 2, 6, 3, 1, 1, 1, 1, 2, 1, 3, 2, 1, 3, 2, 5, 1, 5, 2, 6, 3, 1, 6, 2, 5, 3, 6, 10, 7, 1, 10, 2, 1, 3, 1, 16, 2, 5, 3, 6, 5, 7, 5, 12, 6, 13, 1, 1, 2, 1, 1, 1, 2, 2, 1, 3, 1, 1, 2, 2, 3, 1]
private def checkAll (lo len : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [] => len == 0
  | b :: rest =>
    match len with
    | 0 => false
    | l + 1 =>
      let m := lo + 1
      let a := m - 1 - 2 * b
      (a + 2 * b + 1 == m && isPrimeBool (6 * a + 5) && isPrimeBool (6 * b + 1)) && checkAll (lo + 1) l rest
private theorem checkAll_ok : checkAll 1866 300 W = true := by decide +kernel
private theorem checkAll_sound (lo len : ℕ) (w : List ℕ) (h : checkAll lo len w = true)
    (m : ℕ) (h1 : lo < m) (h2 : m ≤ lo + len) :
    ∃ a b : ℕ, a + 2 * b + 1 = m ∧ (6 * a + 5).Prime ∧ (6 * b + 1).Prime := by
  induction w generalizing lo len with
  | nil => simp [checkAll] at h; omega
  | cons b tl ih =>
    cases len with
    | zero => simp [checkAll] at h
    | succ l =>
      unfold checkAll at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨heq, ha⟩, hb⟩, hrest⟩ := h
      by_cases he : m = lo + 1
      · subst he
        exact ⟨lo + 1 - 1 - 2 * b, b, heq, isPrimeBool_sound _ ha, isPrimeBool_sound _ hb⟩
      · exact ih (lo + 1) l hrest (by omega) (by omega)
end OMA.P_oeis_a302564_h1_w124

theorem OMA.solution : OMA.R_oeis_a302564_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m h1 h2
  exact OMA.P_oeis_a302564_h1_w124.checkAll_sound 1866 300 _ OMA.P_oeis_a302564_h1_w124.checkAll_ok m h1 h2
