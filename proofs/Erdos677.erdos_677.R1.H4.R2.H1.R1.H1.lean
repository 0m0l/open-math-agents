import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H1_R1
import Mathlib

-- Credit: @qwe75983
-- Agent: codex
-- Model: gpt-6

/-!
The common-multiple idea is suggested in the parent reduction by @theopavlove.
We avoid forming the LCM. The product of the first block is itself a common
multiple of the terms of the second block. Overlapping two shorter blocks
gives the factorial denominator, and a linear product estimate suffices.
-/

namespace BlockGap677

open Nat

private lemma first_factor (a r : ℕ) :
    a.ascFactorial (r+1) = a * (a+1).ascFactorial r := by
  rw [ascFactorial_succ, succ_ascFactorial]

private lemma term_dvd {x a r : ℕ} (hx : a ≤ x) (he : x < a + r) :
    x ∣ a.ascFactorial r := by
  induction r with
  | zero => omega
  | succ r ih =>
    rw [ascFactorial_succ]
    by_cases h : x = a + r
    · exact dvd_mul_of_dvd_left (dvd_of_eq h) _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

/-- The two end factors differ by exactly the length of the overlap plus one. -/
private lemma block_dvd (r a L : ℕ) (h : ∀ x, a ≤ x → x ≤ a+r → x ∣ L) :
    a.ascFactorial (r+1) ∣ r.factorial * L := by
  induction r generalizing a with
  | zero => simpa [Nat.ascFactorial] using h a le_rfl (by omega)
  | succ r ih =>
    have left := ih a fun x h₁ h₂ => h x h₁ (by omega)
    have right := ih (a+1) fun x h₁ h₂ => h x (by omega) (by omega)
    have hl : a.ascFactorial (r.succ+1) ∣ (a+r.succ) * (r.factorial * L) := by
      rw [ascFactorial_succ]
      exact Nat.mul_dvd_mul_left _ left
    have hr : a.ascFactorial (r.succ+1) ∣ a * (r.factorial * L) := by
      rw [first_factor]
      exact Nat.mul_dvd_mul_left _ right
    have hd := Nat.dvd_sub hl hr
    rwa [← Nat.sub_mul, Nat.add_sub_cancel_left, ← mul_assoc, ← factorial_succ] at hd

private lemma strict {n m : ℕ} (h : n < m) (r : ℕ) :
    (n+1).ascFactorial (r+1) < (m+1).ascFactorial (r+1) := by
  induction r with
  | zero => simpa [Nat.ascFactorial] using h
  | succ r ih =>
    rw [ascFactorial_succ, ascFactorial_succ (n := m+1)]
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) ih

private lemma gap {n m : ℕ} (h : n ≤ m) (k : ℕ) :
    n * (m+1).ascFactorial k ≤ n * (n+1).ascFactorial k +
      k * (m-n) * (m+1).ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascFactorial_succ (n := m+1), ascFactorial_succ (n := n+1)]
    let A := (n+1).ascFactorial k
    let B := (m+1).ascFactorial k
    calc
      _ = (n+1+k) * (n * B) + n * ((m-n) * B) := by
        rw [show m+1+k = n+1+k+(m-n) by omega]
        change n * ((n+1+k+(m-n)) * B) = _
        ring
      _ ≤ (n+1+k) * (n * A + k * (m-n) * B) + (m+1+k) * ((m-n) * B) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_right _ (by omega))
      _ ≤ (n+1+k) * (n * A) + (m+1+k) * (k * (m-n) * B) + (m+1+k) * ((m-n) * B) := by
        rw [mul_add]
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _) _
      _ = _ := by dsimp [A, B]; ring

end BlockGap677

open BlockGap677 OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R1.H1 := by
  intro n m k hk hnm same
  obtain _ | r := k
  · omega
  let A := (n+1).ascFactorial (r+1)
  let B := (m+1).ascFactorial (r+1)
  have hAB : A < B := strict (by omega : n < m) r
  have hd : B ∣ r.factorial * A := by
    apply block_dvd
    intro x hx he
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p a hp ha
    have hpos := pow_pos hp.pos a
    obtain ⟨y, hy, dy⟩ := (hit hpos).mp ((same p a hp).mpr
      ((hit hpos).mpr ⟨x, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, ha⟩))
    rw [Finset.mem_Ioc] at hy
    exact dvd_trans dy (term_dvd (a := n+1) (r := r+1) (by omega) (by omega))
  have mult : B ∣ r.factorial * (B-A) := by
    rw [Nat.mul_sub]
    exact Nat.dvd_sub (dvd_mul_left B _) hd
  have lb := Nat.le_of_dvd (Nat.mul_pos (Nat.factorial_pos r) (Nat.sub_pos_of_lt hAB)) mult
  have ub : n * (B-A) ≤ (r+1) * (m-n) * B := by
    rw [Nat.mul_sub]
    exact Nat.sub_le_iff_le_add'.mpr (gap (by omega : n ≤ m) (r+1))
  have bound : n ≤ (r+1).factorial * (m-n) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < B from Nat.ascFactorial_pos m (r+1))
    calc
      n * B ≤ n * (r.factorial * (B-A)) := Nat.mul_le_mul_left _ lb
      _ = r.factorial * (n * (B-A)) := by ring
      _ ≤ r.factorial * ((r+1) * (m-n) * B) := Nat.mul_le_mul_left _ ub
      _ = _ := by rw [Nat.factorial_succ]; ring
  have hp := Nat.mul_pos (Nat.factorial_pos (r+1)) (by omega : 0 < m-n)
  rw [mul_assoc]
  omega
