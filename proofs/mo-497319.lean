import OMAStatements.S_mo_497319
import Mathlib

namespace OMA.MO497319

open OMA.S_mo_497319

open OMA.S_mo_497319

open Cardinal

lemma natfact (n : ℕ) (h : 2 ^ n = n ^ n) : n = 0 ∨ n = 2 := by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · interval_cases n
    · left
      rfl
    · exact absurd h (by norm_num)
    · right
      rfl
  · have h4 : 2 ^ n < n ^ n := Nat.pow_lt_pow_left (by omega) (by omega)
    exact absurd h h4.ne

theorem main' : 
    ∀ a : Cardinal.{0},
      (a + a = a ↔ a = 0 ∨ ℵ₀ ≤ a) ∧
      ((2 : Cardinal.{0}) ^ a = a ^ a ↔ a = 0 ∨ a = 2 ∨ ℵ₀ ≤ a)
    := by
  intro a
  constructor
  · constructor
    · intro h
      by_contra hc
      rw [not_or] at hc
      obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp (not_le.mp hc.2)
      have h2 : n + n = n := by exact_mod_cast h
      have h3 : n = 0 := by omega
      exact hc.1 (by simp [h3])
    · rintro (rfl | h)
      · rw [add_zero]
      · exact Cardinal.add_eq_self h
  · constructor
    · intro h
      by_contra hc
      rw [not_or, not_or] at hc
      obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp (not_le.mp hc.2.2)
      have h2 : 2 ^ n = n ^ n := by
        rw [Cardinal.power_natCast, Cardinal.power_natCast] at h
        exact_mod_cast h
      rcases natfact n h2 with h0 | h0
      · exact hc.1 (by simp [h0])
      · exact hc.2.1 (by simp [h0])
    · rintro (rfl | rfl | h)
      · rw [Cardinal.power_zero, Cardinal.power_zero]
      · rfl
      · exact (Cardinal.power_self_eq h).symm

end OMA.MO497319

theorem OMA.solution : type_of% @OMA.S_mo_497319.main := by
  exact OMA.MO497319.main'
