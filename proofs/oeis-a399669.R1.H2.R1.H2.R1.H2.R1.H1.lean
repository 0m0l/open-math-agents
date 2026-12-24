import OMAReductions.R_oeis_a399669_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a399669_w120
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
  [3, 0, 41, 37, 0, 41, 67, 0, 47, 3, 0, 53, 79, 0, 59, 67, 0, 37, 67, 0, 11, 79, 0, 11, 3, 0, 17, 127, 0, 23, 3, 0, 29, 37, 0, 11, 37, 0, 11, 409, 0, 17, 157, 0, 11, 127, 0, 17, 37, 0, 23, 37, 0, 29, 79, 0, 47, 37, 0, 11, 3, 0, 11, 3, 0, 17, 3, 0, 23, 79, 0, 29, 37, 0, 41, 3, 0, 11, 79, 0, 11, 97, 0, 17, 223, 0, 23, 67, 0, 29, 3, 0, 11, 3, 0, 17, 3, 0, 23, 163, 0, 29, 97, 0, 59, 37, 0, 37, 67, 0, 37, 79, 0, 11, 3, 0, 17, 127, 0, 23, 67, 0, 29, 3, 0, 67, 3, 0, 41, 223, 0, 37, 157, 0, 11, 97, 0, 11, 127, 0, 11, 67, 0, 17, 211, 0, 23, 37, 0, 29, 37, 0, 41, 3, 0, 11, 97, 0, 17, 3, 0, 23, 67, 0, 29, 3, 0, 71, 37, 0, 11, 79, 0, 17, 3, 0, 23, 97, 0, 11, 3, 0, 11, 37, 0, 17, 3, 0, 23, 79, 0, 29, 37, 0, 41, 3, 0, 37, 67, 0, 11, 3, 0, 11, 79, 0, 17, 67, 0, 23, 67, 0, 29, 37, 0, 41, 37, 0, 11, 223, 0, 17, 97, 0, 11, 97, 0, 11, 67, 0, 17, 3, 0, 11, 79, 0, 17, 37, 0, 23, 37, 0, 29, 3, 0, 47, 37, 0, 37, 439, 0, 47, 67, 0, 53, 3, 0, 59, 79, 0, 37, 3, 0, 67, 3, 0, 89, 79, 0, 11, 97, 0, 17, 157, 0, 11, 97, 0, 17, 163, 0, 23, 37, 0, 29, 3, 0, 47, 37, 0, 41, 3, 0, 11, 3, 0, 17, 67, 0, 23]

private def checkAll (lo len : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [] => len == 0
  | q :: rest =>
    match len with
    | 0 => false
    | l + 1 =>
      let n := lo + 1
      (n % 3 == 1 || (2 < q && isPrimeBool q && !isPrimeBool (q - 2) && isPrimeBool (2 * n + 2 - q))) && checkAll (lo + 1) l rest

private theorem checkAll_ok : checkAll 8150 300 W = true := by decide +kernel

private theorem checkAll_sound (lo len : ℕ) (w : List ℕ)
    (h : checkAll lo len w = true) (n : ℕ) (h1 : lo < n) (h2 : n ≤ lo + len) (hm : n % 3 ≠ 1) :
    ∃ q : ℕ, 2 < q ∧ q.Prime ∧ ¬ (q - 2).Prime ∧ (2 * n + 2 - q).Prime := by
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
        have hne : ((lo + 1) % 3 == 1) = false := by simp [hm]
        simp only [hne, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hhead
        obtain ⟨⟨⟨h2q, hqp⟩, hnot⟩, hqp2⟩ := hhead
        refine ⟨q, h2q, isPrimeBool_sound _ hqp, ?_, isPrimeBool_sound _ hqp2⟩
        intro hbad
        have := isPrimeBool_complete (q - 2) hbad
        simp [this] at hnot
      · exact ih (lo + 1) l hrest (by omega) (by omega)
end OMA.P_oeis_a399669_w120

theorem OMA.solution : OMA.R_oeis_a399669_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 hm
  exact OMA.P_oeis_a399669_w120.checkAll_sound 8150 300 _ OMA.P_oeis_a399669_w120.checkAll_ok n h1 h2 hm
