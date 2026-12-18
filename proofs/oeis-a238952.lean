import OMAStatements.S_oeis_a238952
import Mathlib

open Finset Nat

theorem OMA.solution : type_of% @OMA.S_oeis_a238952.main := by
  intro n h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 h
  have d : ((Icc 1 ((m+1)/2)).filter (· ∣ m+1)) = (m+1).properDivisors := by
    ext d
    simp only [mem_filter, mem_Icc, mem_properDivisors]
    constructor
    · rintro ⟨⟨_, e⟩, h⟩
      exact ⟨h, by omega⟩
    · rintro ⟨h, e⟩
      have p := Nat.pos_of_dvd_of_pos h (Nat.succ_pos m)
      have b := Nat.eq_of_dvd_of_lt_two_mul (by omega) h
      exact ⟨⟨p, by omega⟩, h⟩
  have c i (hi : i ∈ (m+1).properDivisors) :
      i.divisors.card = i.properDivisors.card + 1 := by
    rw [← insert_self_properDivisors (pos_of_mem_properDivisors hi).ne',
      card_insert_of_notMem self_notMem_properDivisors]
  have s i : (m+1)/i - m/i = if i ∣ m+1 then 1 else 0 := by
    rw [Nat.succ_div]
    exact Nat.add_sub_cancel_left _ _
  simp only [Nat.add_sub_cancel, s, mul_ite,
    mul_one, mul_zero, ← sum_filter, d]
  unfold OMA.S_oeis_a238952.arcs
  rw [← insert_self_properDivisors (Nat.succ_ne_zero m), sum_insert self_notMem_properDivisors,
    sum_congr rfl c, sum_add_distrib]
  simp [add_comm]
