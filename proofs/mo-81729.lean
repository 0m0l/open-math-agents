import OMAStatements.S_mo_81729
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_81729.main := by
  intro n hn
  refine ⟨fun h => ?_, fun h => by rw [h.divisors]; exact Finset.card_le_two.trans (by omega)⟩
  by_contra hp
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h4 : (2 ^ (k + 2) - 1) % 4 = 3 := by rw [pow_succ, pow_succ]; have := k.one_le_two_pow; omega
  set m := 2 ^ (k + 2) - 1
  have := Nat.minFac_sq_le_self (by omega) hp
  have := (Nat.minFac_prime (n := m) (by omega)).one_lt
  obtain ⟨b, hb⟩ := Nat.minFac_dvd m
  set p := m.minFac
  have : p ≠ b := by
    rintro rfl
    rw [hb, Nat.mul_mod] at h4
    have := Nat.mod_lt p four_pos
    interval_cases p % 4 <;> simp_all
  have : p < b := by by_contra!; have : b < p := by omega
                     nlinarith
  have : b < m := by nlinarith
  have := Finset.card_le_card (s := {1, p, b, m}) (t := m.divisors) (by
    intro x; simp; rintro (rfl | rfl | rfl | rfl) <;> simp [hb] <;> omega)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair] at this
  · omega
  all_goals simp; omega
