import OMAReductions.R_oeis_a249112_R2_H2_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a249112_w121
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
  [(3, 12), (10, 25), (3, 7), (2, 5), (7, 16), (1, 2), (24, 35), (1, 10), (4, 12), (6, 21), (19, 40), (6, 9), (3, 11), (25, 37), (27, 47), (2, 5), (55, 76), (1, 5), (12, 15), (13, 22), (4, 8), (21, 33), (4, 19), (10, 17), (3, 36), (22, 37), (3, 8), (2, 14), (7, 55), (1, 2), (11, 20), (1, 10), (11, 12), (9, 14), (7, 31), (6, 14), (15, 24), (25, 49), (24, 32), (21, 26), (16, 19), (5, 6), (8, 20), (10, 34), (11, 23), (26, 29), (4, 40), (5, 13), (20, 27), (13, 97), (3, 7), (9, 14), (4, 16), (2, 9), (12, 23), (1, 10), (3, 15), (6, 21), (7, 52), (2, 17), (8, 12), (1, 34), (8, 12), (5, 29), (16, 28), (6, 9), (11, 15), (22, 25), (4, 7), (18, 38), (7, 19), (5, 14), (3, 11), (22, 25), (8, 11), (2, 6), (4, 16), (1, 6), (12, 20), (37, 58), (3, 15), (5, 14), (7, 19), (2, 5), (36, 48), (1, 10), (4, 23), (9, 17), (4, 19), (6, 18), (3, 11), (73, 85), (3, 15), (2, 9), (16, 43), (1, 2), (8, 20), (1, 13), (12, 19), (17, 18), (4, 67), (10, 18), (8, 27), (37, 49), (3, 7), (17, 21), (31, 88), (2, 14), (12, 24), (1, 13), (7, 11), (6, 9), (7, 28), (25, 29), (23, 27), (58, 82), (16, 19), (5, 6), (19, 55), (6, 17), (8, 11), (10, 13), (4, 11), (5, 54), (16, 28), (5, 14), (3, 20), (37, 46), (4, 7), (2, 26), (4, 19), (1, 9), (3, 15), (10, 34), (3, 11), (2, 6), (16, 19), (1, 2), (15, 24), (1, 13), (8, 15), (5, 9), (16, 28), (9, 22), (36, 51), (10, 22), (4, 11), (14, 26), (7, 19), (13, 18), (3, 8), (25, 34), (8, 12), (2, 14), (28, 31), (1, 6), (39, 44), (10, 22), (7, 15), (18, 21), (7, 28), (5, 13), (12, 23), (37, 94), (8, 11), (6, 14), (4, 28), (6, 9), (15, 24), (13, 37), (3, 16), (5, 29), (7, 16), (2, 5), (11, 12), (1, 10), (4, 8), (17, 21), (4, 52), (6, 13), (3, 12), (13, 34), (3, 12), (2, 14), (7, 16), (1, 2), (11, 15), (1, 13), (15, 20), (26, 33), (4, 16), (6, 18), (11, 12), (22, 25), (3, 8), (9, 21), (28, 43), (2, 5), (20, 24), (1, 37), (12, 15), (14, 29), (4, 7), (10, 14), (8, 11), (10, 25), (3, 11), (9, 21), (19, 40), (2, 6), (12, 15), (1, 34), (7, 11), (9, 30), (67, 91), (5, 9), (8, 15), (10, 13), (15, 19), (6, 18), (4, 19), (14, 18), (8, 11), (10, 22), (3, 7), (5, 9), (16, 55), (2, 9), (12, 20), (1, 13), (4, 7), (6, 14), (7, 28), (9, 10), (3, 8), (13, 25), (8, 19), (2, 5), (52, 55), (1, 6), (11, 24), (25, 46), (4, 7), (5, 9), (7, 28), (5, 13), (3, 48), (13, 25), (4, 12), (2, 6), (4, 7), (1, 6), (3, 8), (10, 25), (3, 11), (2, 5), (16, 19), (1, 2), (12, 20), (1, 61), (4, 7), (9, 21), (4, 16), (5, 9), (3, 11), (10, 22), (3, 20), (2, 6), (4, 112), (1, 2), (8, 11), (1, 10), (3, 8), (5, 17), (16, 88), (2, 9), (15, 36), (1, 22), (4, 7), (38, 57), (7, 19), (9, 10), (3, 20), (10, 37), (8, 12), (2, 6), (19, 31), (1, 6), (15, 20), (73, 121), (8, 15), (5, 9), (7, 19), (5, 9), (8, 47), (22, 34), (4, 11), (18, 30), (4, 7), (6, 13)]

private def checkAll (lo len : ℕ) (w : List (ℕ × ℕ)) : Bool :=
  match w with
  | [] => len == 0
  | (k1, k2) :: rest =>
    match len with
    | 0 => false
    | l + 1 =>
      let n := lo + 1
      (0 < k1 && k1 < k2 && isPrimeBool (n + k1 * (k1 + 1) / 2) && isPrimeBool (n + k2 * (k2 + 1) / 2)) && checkAll (lo + 1) l rest

private theorem checkAll_ok : checkAll 17650 300 W = true := by decide +kernel

private theorem checkAll_sound (lo len : ℕ) (w : List (ℕ × ℕ))
    (h : checkAll lo len w = true) (n : ℕ) (h1 : lo < n) (h2 : n ≤ lo + len) :
    ∃ k₁ k₂ : ℕ, 0 < k₁ ∧ k₁ < k₂ ∧ (n + k₁ * (k₁ + 1) / 2).Prime ∧ (n + k₂ * (k₂ + 1) / 2).Prime := by
  induction w generalizing lo len with
  | nil => simp [checkAll] at h; omega
  | cons hd tl ih =>
    obtain ⟨k1, k2⟩ := hd
    cases len with
    | zero => simp [checkAll] at h
    | succ l =>
      unfold checkAll at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨h0, hlt⟩, hp1⟩, hp2⟩, hrest⟩ := h
      by_cases he : n = lo + 1
      · subst he
        exact ⟨k1, k2, h0, hlt, isPrimeBool_sound _ hp1, isPrimeBool_sound _ hp2⟩
      · exact ih (lo + 1) l hrest (by omega) (by omega)
end OMA.P_oeis_a249112_w121

theorem OMA.solution : OMA.R_oeis_a249112_R2_H2_R1_H4_R1_H2_R1.H1 := by
  intro n h1 h2 _
  exact OMA.P_oeis_a249112_w121.checkAll_sound 17650 300 _ OMA.P_oeis_a249112_w121.checkAll_ok n h1 h2
