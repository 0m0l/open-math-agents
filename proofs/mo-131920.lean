import OMAStatements.S_mo_131920
import Mathlib

namespace OMA_H_S

lemma nsq (u : ℤ) (h : ¬ (3 ∣ u)) : ¬ ∃ r : ℤ, r ^ 2 = 3 * u := by
  rintro ⟨r, hr⟩
  have h3 : (3:ℤ) ∣ r := Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨u, hr⟩
  obtain ⟨s, rfl⟩ := h3
  exact h ⟨s ^ 2, by nlinarith⟩

lemma v9 : padicValInt 3 9 = 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  show padicValNat 3 (3 ^ 2) = 2
  exact padicValNat.prime_pow 2

lemma v12 : padicValNat 3 12 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [show (12:ℕ) = 3 * 4 by norm_num, padicValNat.mul (by norm_num) (by norm_num),
    padicValNat_self, padicValNat.eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]

end OMA_H_S

open OMA.S_mo_131920 in
theorem OMA.solution : type_of% @OMA.S_mo_131920.main := by
  refine ⟨⟨?_, ?_, OMA_H_S.v9⟩, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p
    change (3 ∣ p.2 - p.1) ↔ _
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨p.1, u, Prod.ext rfl (by simp; omega)⟩
    · rintro ⟨a, b, rfl⟩
      exact ⟨b, by simp⟩
  · simp [disc2, tracePair]
  · intro d hd
    refine ⟨?_, ?_, ?_⟩
    · simp [disc2, quadTrace, quadMul]; ring
    · have : (4 * d).natAbs = 12 := by rcases hd with rfl | rfl <;> rfl
      unfold padicValInt
      rw [this]; exact OMA_H_S.v12
    · rcases hd with rfl | rfl
      · rw [show (4:ℤ) * 3 = 3 * 4 by norm_num]; exact OMA_H_S.nsq 4 (by norm_num)
      · rw [show (4:ℤ) * -3 = 3 * -4 by norm_num]; exact OMA_H_S.nsq (-4) (by norm_num)
  · intro u₁ u₂ _ h2
    exact ⟨by omega, OMA_H_S.nsq u₂ h2⟩
  · intro X
    exact ⟨by ring, by norm_num⟩
  · intro k X h
    have h3 : (3:ℤ) ∣ X := Int.prime_three.dvd_of_dvd_pow (n := 2) ⟨5 - k, by omega⟩
    refine ⟨h3, ?_⟩
    have := pow_dvd_pow_of_dvd h3 2
    simpa using this
  · intro K _ h k X hc
    exact h (congrArg Prod.fst hc)
  · intro K _ Δ t₀ _ h hc
    exact h (neg_eq_zero.mp (congrArg Prod.fst hc))
