import OMAReductions.R_oeis_a350072_R2_H2_R1_H2_R2_H1_R1
import Mathlib

/-! A350072, Case A after @aiandcivilization #293399. Eliminate the three smallest odd prime lengths. -/
-- Credit: @pankajarm

open Finset ArithmeticFunction

/-- Write s = kt+1. We can screen the pairs before testing exponents,
since any positive b forces s to divide P^t−1. -/
private def smallScreen (t : ℕ) : Bool :=
  (List.range (t * 2^(t-2))).all fun P =>
    if t ≤ P ∧ P ≠ 4 then
      (List.range (2^(t-1))).all fun k =>
        if P < t*k+1 ∧ t*k+1 ≤ 2*P ∧ (P^t - 1) % (t*k+1) = 0 then
          (List.range 2).all fun a =>
            (List.range (t-1)).all fun b =>
              decide (t^a * (t*k+1)^b * (P-1) ≠ P^t - 1)
        else true
    else true

set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem screen7 : smallScreen 7 := by
  unfold smallScreen
  decide +kernel

private theorem screen5 : smallScreen 5 := by
  unfold smallScreen
  decide +kernel

private theorem screen3 : smallScreen 3 := by
  unfold smallScreen
  decide +kernel

theorem small : ∀ t P s a b : ℕ, t.Prime → P.Prime → s.Prime → 3 ≤ t → t ≤ 7 → t ≤ P →
    P < t * 2^(t-2) → P < s → s ≤ 2*P → t ∣ s-1 → a ≤ 1 → b ≤ t-2 →
    (∑ j ∈ Finset.range t, P ^ j) ≠ t ^ a * s ^ b := by
  intro t P s a b ht hp _ lo hi tp ub ps su dvd ha hb eq
  have ne : P ≠ 4 := fun h => (by decide : ¬ Nat.Prime 4) (h ▸ hp)
  have positive : b ≠ 0 := by
    intro h
    rw [h,pow_zero,mul_one] at eq
    have h₁ : P^2 ≤ ∑ j ∈ Finset.range t, P ^ j :=
      Finset.single_le_sum (f := fun j => P^j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    have h₂ := Nat.pow_le_pow_right (show 0 < t by omega) ha
    rw [pow_one] at h₂
    nlinarith
  obtain ⟨k,hk⟩ := dvd
  have hs : s = t*k+1 := by omega
  have hk' : k < 2^(t-1) := by
    apply Nat.lt_of_mul_lt_mul_left (a := t)
    rw [show t-1=t-2+1 by omega, pow_succ]
    nlinarith
  have good : smallScreen t := by
    interval_cases t
    · exact screen3
    · exact ((by decide : ¬ Nat.Prime 4) ht).elim
    · exact screen5
    · exact ((by decide : ¬ Nat.Prime 6) ht).elim
    · exact screen7
  have geom := geom_sum_mul_of_one_le (show 1 ≤ P by omega) t
  rw [eq] at geom
  have div : s ∣ P^t-1 := geom ▸ (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self s positive) _) _)
  subst s
  unfold smallScreen at good
  have row := List.all_eq_true.mp good P (List.mem_range.mpr ub)
  rw [if_pos (And.intro tp ne)] at row
  have pair := List.all_eq_true.mp row k (List.mem_range.mpr hk')
  rw [if_pos (And.intro ps (And.intro su (Nat.dvd_iff_mod_eq_zero.mp div)))] at pair
  have col := List.all_eq_true.mp pair a (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true (List.all_eq_true.mp col b (List.mem_range.mpr (by omega)))) geom

theorem OMA.solution : OMA.R_oeis_a350072_R2_H2_R1_H2_R2_H1_R1.H3 :=
  small
