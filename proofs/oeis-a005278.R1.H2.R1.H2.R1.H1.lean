import OMAReductions.R_oeis_a005278_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.P_oeis_a005278_w120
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
  [0, 0, 3, 0, 5, 0, 7, 0, 0, 0, 3, 0, 0, 0, 3, 0, 5, 0, 0, 0, 3, 0, 5, 0, 7, 0, 0, 0, 3, 0, 0, 0, 3, 0, 5, 0, 7, 0, 13, 0, 11, 0, 0, 0, 3, 0, 5, 0, 7, 0, 43, 0, 11, 0, 13, 0, 31, 0, 17, 0, 0, 0, 3, 0, 5, 0, 7, 0, 43, 0, 11, 0, 0, 0, 3, 0, 5, 0, 7, 0, 73, 0, 11, 0, 13, 0, 61, 0, 17, 0, 19, 0, 0, 0, 3, 0, 0, 0, 3, 0, 5, 0, 0, 0, 3, 0, 5, 0, 0, 0, 3, 0, 5, 0, 7, 0, 0, 0, 3, 0, 0, 0, 0, 0, 3, 0, 5, 0, 7, 0, 11, 0, 11, 0, 13, 0, 17, 0, 0, 0, 3, 0, 5, 0, 7, 0, 31, 0, 11, 0, 0, 0, 0, 0, 3, 0, 5, 0, 7, 0, 11, 0, 0, 0, 3, 0, 5, 0, 7, 0, 0, 0, 3, 0, 5, 0, 7, 0, 17, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 5, 0, 0, 0, 3, 0, 5, 0, 7, 0, 19, 0, 11, 0, 13, 0, 0, 0, 3, 0, 5, 0, 7, 0, 23, 0, 11, 0, 0, 0, 3, 0, 5, 0, 7, 0, 41, 0, 11, 0, 13, 0, 41, 0, 17, 0, 19, 0, 47, 0, 0, 0, 3, 0, 5, 0, 7, 0, 0, 0, 3, 0, 5, 0, 7, 0, 17, 0, 11, 0, 13, 0, 23, 0, 17, 0, 19, 0, 29, 0, 23, 0, 67, 0, 83, 0, 0, 0, 0, 0, 3, 0, 0, 0, 3, 0, 5, 0, 7, 0, 13, 0, 11, 0, 13, 0, 19, 0, 17, 0]

private def checkAll (lo len : ℕ) (w : List ℕ) : Bool :=
  match w with
  | [] => len == 0
  | p :: rest =>
    match len with
    | 0 => false
    | l + 1 =>
      let k := lo + 1
      (k % 2 == 0 || isPrimeBool k || (p < k + 1 - p && isPrimeBool p && isPrimeBool (k + 1 - p))) && checkAll (lo + 1) l rest

private theorem checkAll_ok : checkAll 10150 300 W = true := by decide +kernel

private theorem checkAll_sound (lo len : ℕ) (w : List ℕ)
    (h : checkAll lo len w = true) (k : ℕ) (h1 : lo < k) (h2 : k ≤ lo + len) (ho : Odd k) (hnp : ¬ k.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p + q = k + 1 := by
  induction w generalizing lo len with
  | nil => simp [checkAll] at h; omega
  | cons p tl ih =>
    cases len with
    | zero => simp [checkAll] at h
    | succ l =>
      unfold checkAll at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨hhead, hrest⟩ := h
      by_cases he : k = lo + 1
      · subst he
        have hodd : (lo + 1) % 2 = 1 := Nat.odd_iff.mp ho
        have hne : ((lo + 1) % 2 == 0) = false := by simp [hodd]
        have hnpb : isPrimeBool (lo + 1) = false := by cases hb : isPrimeBool (lo + 1) <;> [rfl; exact absurd (isPrimeBool_sound _ hb) hnp]
        simp only [hne, hnpb, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hhead
        exact ⟨p, lo + 1 + 1 - p, isPrimeBool_sound _ hhead.1.2, isPrimeBool_sound _ hhead.2, hhead.1.1, by omega⟩
      · exact ih (lo + 1) l hrest (by omega) (by omega)
end OMA.P_oeis_a005278_w120

theorem OMA.solution : OMA.R_oeis_a005278_R1_H2_R1_H2_R1.H1 := by
  intro k h1 h2 ho hnp
  exact OMA.P_oeis_a005278_w120.checkAll_sound 10150 300 _ OMA.P_oeis_a005278_w120.checkAll_ok k h1 h2 ho hnp
