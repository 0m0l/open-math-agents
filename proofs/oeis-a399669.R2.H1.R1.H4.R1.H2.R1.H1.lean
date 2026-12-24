import OMAReductions.R_oeis_a399669_R2_H1_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a399669_r2_w121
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

private theorem isPrimeAux_complete (n d fuel : ℕ) (hd : 2 ≤ d) (hnd : d ≤ n) (hfuel : n < d + fuel)
    (hp : n.Prime) : isPrimeAux n d fuel = true := by
  induction fuel generalizing d with
  | zero => omega
  | succ f ih =>
    unfold isPrimeAux
    split_ifs with hgt hmod
    · rfl
    · exfalso
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hmod)
      have hsq : d * d ≤ n := Nat.le_of_not_lt hgt
      have hlt : d < n := by nlinarith
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega
    · have hlt : d < n := by
        have hsq : d * d ≤ n := Nat.le_of_not_lt hgt
        nlinarith
      exact ih (d + 1) (by omega) (by omega) (by omega)

private theorem isPrimeBool_complete (n : ℕ) (hp : n.Prime) : isPrimeBool n = true := by
  unfold isPrimeBool
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have := isPrimeAux_complete n 2 (n + 1) (le_refl 2) hp.two_le (by omega) hp
  exact ⟨hp.two_le, this⟩

private def W : List ℕ :=
  [11, 13, 0, 0, 19, 0, 0, 11, 0, 0, 11, 0, 59, 7, 0, 11, 13, 0, 17, 19, 0, 23, 7, 0, 11, 7, 0, 11, 13, 0, 17, 19, 0, 0, 31, 0, 29, 11, 0, 41, 17, 0, 41, 23, 0, 0, 7, 0, 11, 11, 0, 0, 17, 0, 23, 11, 0, 29, 17, 0, 83, 23, 0, 0, 29, 0, 47, 7, 0, 11, 13, 0, 17, 19, 0, 23, 7, 0, 11, 13, 0, 17, 19, 0, 0, 7, 0, 11, 11, 0, 17, 17, 0, 23, 23, 0, 0, 7, 0, 11, 7, 0, 11, 13, 0, 17, 7, 0, 0, 13, 0, 17, 11, 0, 0, 17, 0, 29, 11, 0, 47, 7, 0, 11, 13, 0, 0, 19, 0, 0, 7, 0, 11, 11, 0, 17, 17, 0, 0, 23, 0, 29, 11, 0, 53, 17, 0, 41, 7, 0, 11, 13, 0, 17, 19, 0, 23, 41, 0, 29, 31, 0, 71, 37, 0, 0, 43, 0, 0, 11, 0, 0, 11, 0, 0, 11, 0, 101, 11, 0, 0, 17, 0, 113, 11, 0, 83, 7, 0, 11, 7, 0, 11, 13, 0, 17, 7, 0, 0, 13, 0, 0, 11, 0, 23, 7, 0, 11, 7, 0, 11, 13, 0, 0, 19, 0, 23, 11, 0, 29, 17, 0, 41, 23, 0, 41, 29, 0, 0, 59, 0, 0, 11, 0, 59, 11, 0, 71, 7, 0, 0, 13, 0, 17, 11, 0, 23, 17, 0, 29, 23, 0, 101, 7, 0, 11, 7, 0, 0, 13, 0, 17, 11, 0, 0, 17, 0, 29, 11, 0, 0, 7, 0, 11, 11, 0, 0, 7, 0, 0, 11, 0, 17, 11, 0, 0, 7, 0, 11, 11, 0, 17, 7, 0, 11, 13, 0, 17, 7, 0]

private def checkAll (lo len : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [] => len == 0
  | p :: rest =>
    match len with
    | 0 => false
    | l + 1 =>
      let n := lo + 1
      (n % 3 == 0 || isPrimeBool (2 * n - 1) || (5 < p && 5 < 2 * n + 2 - p && p ≤ 2 * n + 2 && isPrimeBool p && isPrimeBool (2 * n + 2 - p))) && checkAll (lo + 1) l rest

private theorem checkAll_ok : checkAll 15150 300 W = true := by decide +kernel

private theorem checkAll_sound (lo len : ℕ) (w : List ℕ)
    (h : checkAll lo len w = true) (n : ℕ) (h1 : lo < n) (h2 : n ≤ lo + len) (h3 : ¬ 3 ∣ n) (hnp : ¬ (2 * n - 1).Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 5 < p ∧ 5 < q ∧ p + q = 2 * n + 2 := by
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
        have hm3 : ((lo + 1) % 3 == 0) = false := by
          simp only [beq_eq_false_iff_ne]; intro hc; exact h3 (Nat.dvd_of_mod_eq_zero hc)
        have hnpb : isPrimeBool (2 * (lo + 1) - 1) = false := by
          cases hb : isPrimeBool (2 * (lo + 1) - 1) <;> [rfl; exact absurd (isPrimeBool_sound _ hb) hnp]
        simp only [hm3, hnpb, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hhead
        obtain ⟨⟨⟨⟨h5p, h5q⟩, hle⟩, hp⟩, hq⟩ := hhead
        exact ⟨p, 2 * (lo + 1) + 2 - p, isPrimeBool_sound _ hp, isPrimeBool_sound _ hq, h5p, h5q, by omega⟩
      · exact ih (lo + 1) l hrest (by omega) (by omega)
end OMA.P_oeis_a399669_r2_w121

theorem OMA.solution : OMA.R_oeis_a399669_R2_H1_R1_H4_R1_H2_R1.H1 := by
  intro n h1 h2 h3 hnp
  exact OMA.P_oeis_a399669_r2_w121.checkAll_sound 15150 300 _ OMA.P_oeis_a399669_r2_w121.checkAll_ok n h1 h2 h3 hnp
