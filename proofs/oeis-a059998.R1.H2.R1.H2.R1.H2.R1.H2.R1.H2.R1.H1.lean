import OMAReductions.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a059998_w120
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

private def W : List (ℕ × ℕ) :=
  [(3, 59), (2, 23), (3, 23), (2, 3), (3, 3), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 11), (3, 11), (2, 11), (3, 11), (2, 13), (3, 13), (2, 17), (3, 17), (2, 17), (3, 17), (2, 19), (3, 19), (2, 3), (3, 3), (2, 5), (3, 5), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 13), (3, 13), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 17), (3, 17), (2, 11), (3, 11), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 19), (3, 19), (2, 11), (3, 11), (2, 13), (3, 13), (2, 37), (3, 37), (2, 17), (3, 17), (2, 19), (3, 19), (2, 31), (3, 31), (2, 23), (3, 23), (2, 43), (3, 43), (2, 37), (3, 37), (2, 29), (3, 29), (2, 31), (3, 31), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 61), (3, 61), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 17), (3, 17), (2, 11), (3, 11), (2, 13), (3, 13), (2, 23), (3, 23), (2, 17), (3, 17), (2, 19), (3, 19), (2, 3), (3, 3), (2, 5), (3, 5), (2, 3), (3, 3), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 11), (3, 11), (2, 11), (3, 11), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 3), (3, 3), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 3), (3, 3), (2, 5), (3, 5), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 13), (3, 13), (2, 11), (3, 11), (2, 13), (3, 13), (2, 19), (3, 19), (2, 17), (3, 17), (2, 19), (3, 19), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 31), (3, 31), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 17), (3, 17), (2, 11), (3, 11), (2, 13), (3, 13), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 29), (3, 29), (2, 11), (3, 11), (2, 13), (3, 13), (2, 53), (3, 53), (2, 17), (3, 17), (2, 19), (3, 19), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 47), (3, 47), (2, 11), (3, 11), (2, 13), (3, 13), (2, 53), (3, 53), (2, 17), (3, 17), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 3), (3, 3), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 11), (3, 11), (2, 11), (3, 11), (2, 13), (3, 13), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 29), (3, 29), (2, 11), (3, 11), (2, 3), (3, 3), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 11), (3, 11), (2, 11), (3, 11), (2, 3), (3, 3), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 17), (3, 17), (2, 11), (3, 11), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 19), (3, 19), (2, 11), (3, 11), (2, 13), (3, 13), (2, 31), (3, 31), (2, 3), (3, 3), (2, 5), (3, 5), (2, 3), (3, 3), (2, 5), (3, 5), (2, 7), (3, 7), (2, 13), (3, 13), (2, 11)]

private def checkAll (lo len : ℕ) (w : List (ℕ × ℕ)) : Bool :=
  match w with
  | [] => len == 0
  | (p, q) :: rest =>
    match len with
    | 0 => false
    | l + 1 =>
      let n := lo + 1
      isPrimeBool p && isPrimeBool q && isPrimeBool (n - p - q) && (p + q ≤ n) && checkAll (lo + 1) l rest

private theorem checkAll_ok : checkAll 6450 300 W = true := by decide +kernel

private theorem checkAll_sound (lo len : ℕ) (w : List (ℕ × ℕ))
    (h : checkAll lo len w = true) (n : ℕ) (h1 : lo < n) (h2 : n ≤ lo + len) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n := by
  induction w generalizing lo len with
  | nil =>
    simp [checkAll] at h; omega
  | cons hd tl ih =>
    obtain ⟨p, q⟩ := hd
    cases len with
    | zero => simp [checkAll] at h
    | succ l =>
      unfold checkAll at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨hp, hq⟩, hr⟩, hle⟩, hrest⟩ := h
      by_cases he : n = lo + 1
      · subst he
        exact ⟨p, q, lo + 1 - p - q, isPrimeBool_sound _ hp, isPrimeBool_sound _ hq, isPrimeBool_sound _ hr, by omega⟩
      · exact ih (lo + 1) l hrest (by omega) (by omega)
end OMA.P_oeis_a059998_w120

theorem OMA.solution : OMA.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 _
  exact OMA.P_oeis_a059998_w120.checkAll_sound 6450 300 _ OMA.P_oeis_a059998_w120.checkAll_ok n h1 h2
