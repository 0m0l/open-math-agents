import OMAStatements.S_mo_467014
import Mathlib

open OMA.S_mo_467014

namespace OMA.P_mo_467014

theorem divSpec (a n : Nat) (ha : 1 ≤ a) :
    hasBitlenDivisor a n = true ↔
      ∃ F : Nat, 2 ^ n ≤ F ∧ F < 2 ^ (n + 1) ∧ F ∣ a := by
  simp only [hasBitlenDivisor, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, lt_min_iff,
    ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨F, ⟨_, hF⟩, hL, hd⟩
    exact ⟨F, hL, hF, hd⟩
  · rintro ⟨F, hL, hF, hd⟩
    exact ⟨F, ⟨by have := Nat.le_of_dvd ha hd; omega, hF⟩, hL, hd⟩

theorem primeDivSpec (a n : Nat) (ha : 1 ≤ a) :
    hasBitlenPrimeDivisor a n = true ↔
      ∃ F : Nat, 2 ^ n ≤ F ∧ F < 2 ^ (n + 1) ∧ isPrimeB F = true ∧ F ∣ a := by
  simp only [hasBitlenPrimeDivisor, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, lt_min_iff,
    ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨F, ⟨_, hF⟩, ⟨hL, hp⟩, hd⟩
    exact ⟨F, hL, hF, hp, hd⟩
  · rintro ⟨F, hL, hF, hp, hd⟩
    exact ⟨F, ⟨by have := Nat.le_of_dvd ha hd; omega, hF⟩, ⟨hL, hp⟩, hd⟩

end OMA.P_mo_467014

open OMA.P_mo_467014

theorem OMA.solution : type_of% @OMA.S_mo_467014.main := by
  refine ⟨divSpec, primeDivSpec, ?_, ?_, by decide⟩
  · intro a n F ha hL hU hd
    have hm : F * (a / F) = a := Nat.mul_div_cancel' hd
    have hG : (a / F) ∣ a := ⟨F, by rw [mul_comm]; exact hm.symm⟩
    refine ⟨hG, hm, ?_, ?_⟩
    · rcases Nat.le_sqrt_of_eq_mul hm.symm with h | h
      · exact Or.inl (Nat.le_sqrt'.mp h)
      · exact Or.inr (Nat.le_sqrt'.mp h)
    · intro h
      by_contra! hnot
      have hmul := Nat.mul_le_mul hL hnot
      rw [hm, ← pow_add, ← two_mul] at hmul
      omega
  · intro a ha h
    have hp : Nat.Prime a := Nat.prime_def_le_sqrt.mpr
      ⟨ha, fun d h2 hs => h d h2 (Nat.le_sqrt'.mp hs)⟩
    have hproper := (Nat.prime_def_lt'.mp hp).2
    constructor
    · unfold isPrimeB
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
      refine ⟨ha, ?_⟩
      intro d hd
      by_cases h2 : d < 2
      · simp [h2]
      · have hn := hproper d (by omega) hd
        have hmod : a % d ≠ 0 := fun he => hn (Nat.dvd_iff_mod_eq_zero.mpr he)
        simp [hmod]
    · intro n hn hbound
      cases he : hasBitlenDivisor a n with
      | false => rfl
      | true =>
        exfalso
        obtain ⟨F, hL, hU, hd⟩ := (divSpec a n (by omega)).mp he
        have ht : (2 : Nat) ≤ 2 ^ n := by
          simpa using Nat.pow_le_pow_right (n := 2) (by decide) hn
        exact hproper F (ht.trans hL) (hU.trans_le hbound) hd
