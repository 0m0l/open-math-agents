import OMAReductions.R_oeis_a220091_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a220091_w120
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
  [0, 653, 0, 47, 0, 3, 0, 5, 0, 7, 0, 313, 0, 3, 0, 5, 0, 7, 0, 17, 0, 373, 0, 283, 0, 23, 0, 17, 0, 3, 0, 3, 0, 5, 0, 7, 0, 107, 0, 47, 0, 3, 0, 5, 0, 7, 0, 397, 0, 23, 0, 23, 0, 103, 0, 3, 0, 5, 0, 3, 0, 3, 0, 5, 0, 7, 0, 137, 0, 17, 0, 103, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 47, 0, 17, 0, 283, 0, 443, 0, 17, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 577, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 313, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 397, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 47, 0, 17, 0, 103, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 3, 0, 5, 0, 7, 0, 373, 0, 3, 0, 5, 0, 7, 0, 17, 0, 103, 0, 313, 0, 23, 0, 17, 0, 103, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 103, 0, 47, 0, 17, 0, 577, 0, 17, 0, 23, 0, 283, 0, 3, 0, 5, 0, 3, 0, 5, 0, 7, 0, 103, 0, 137, 0, 17, 0, 3, 0, 3, 0, 5, 0, 7, 0, 23, 0, 443, 0, 3, 0, 5, 0, 7, 0, 3, 0, 3, 0, 5, 0, 7, 0, 17, 0, 47, 0, 3, 0, 5, 0, 7, 0, 397, 0, 23, 0, 23, 0, 3, 0, 3, 0, 5, 0, 3]

private def checkAll (lo len : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [] => len == 0
  | q :: rest =>
    match len with
    | 0 => false
    | l + 1 =>
      let n := lo + 1
      (n % 2 == 1 || (q < n - q && isPrimeBool q && isPrimeBool (n - q) && isPrimeBool (6 * q - 1) && isPrimeBool (6 * q + 1))) && checkAll (lo + 1) l rest

private theorem checkAll_ok : checkAll 8570 300 W = true := by decide +kernel

private theorem checkAll_sound (lo len : ℕ) (w : List ℕ)
    (h : checkAll lo len w = true) (n : ℕ) (h1 : lo < n) (h2 : n ≤ lo + len) (hev : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q < p ∧ (6 * q - 1).Prime ∧ (6 * q + 1).Prime ∧ n = p + q + (n % 2) * q := by
  induction w generalizing lo len with
  | nil => simp [checkAll] at h; omega
  | cons q tl ih =>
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
        obtain ⟨⟨⟨⟨hlt, hq⟩, hp⟩, h6m⟩, h6p⟩ := hhead
        exact ⟨lo + 1 - q, q, isPrimeBool_sound _ hp, isPrimeBool_sound _ hq, hlt,
          isPrimeBool_sound _ h6m, isPrimeBool_sound _ h6p, by rw [hm0]; omega⟩
      · exact ih (lo + 1) l hrest (by omega) (by omega)
end OMA.P_oeis_a220091_w120

theorem OMA.solution : OMA.R_oeis_a220091_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 hc
  rcases hc with ⟨hev, _⟩ | ⟨_, hbig⟩
  · exact OMA.P_oeis_a220091_w120.checkAll_sound 8570 300 _ OMA.P_oeis_a220091_w120.checkAll_ok n h1 h2 hev
  · omega
