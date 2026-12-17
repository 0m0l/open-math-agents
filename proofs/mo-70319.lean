import OMAStatements.S_mo_70319
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

theorem OMA.solution : type_of% @OMA.S_mo_70319.main := by
  have hrsa : ∀ (n : ℕ) [NeZero n] (u : (ZMod n)ˣ) (e d : ℕ),
      e * d ≡ 1 [MOD Nat.totient n] → (u ^ e) ^ d = u := by
    intro n _ u e d hmod
    have hphi : u ^ Nat.totient n = 1 := by
      have hcard : Fintype.card (ZMod n)ˣ = Nat.totient n := ZMod.card_units_eq_totient n
      rw [← hcard]
      exact pow_card_eq_one
    have h1 : 1 ≤ e * d ∨ Nat.totient n = 1 := by
      by_cases hφ1 : Nat.totient n = 1
      · exact Or.inr hφ1
      · left
        by_contra h0
        have hed0 : e * d = 0 := by omega
        rw [hed0] at hmod
        have hdvd : Nat.totient n ∣ 1 := Nat.modEq_zero_iff_dvd.mp hmod.symm
        exact hφ1 (Nat.eq_one_of_dvd_one hdvd)
    rcases h1 with hed_pos | hφ1
    · rw [← pow_mul]
      have hdvd : Nat.totient n ∣ (e * d - 1) := by
        have h := (Nat.modEq_iff_dvd' hed_pos).mp hmod.symm
        exact h
      rcases hdvd with ⟨k, hk⟩
      have heq : e * d = 1 + Nat.totient n * k := by omega
      rw [heq, pow_add, pow_one, pow_mul, hphi, one_pow, mul_one]
    · rw [hφ1, pow_one] at hphi
      rw [hphi, one_pow, one_pow]
  refine ⟨?_, ?_, ?_⟩
  · intro G _ m₁ m₂ c
    exact ⟨m₁ - c, m₂ - c, add_sub_cancel c m₁, add_sub_cancel c m₂⟩
  · intro n _ c m₁ m₂ e₁ d₁ e₂ d₂ h1 h2 hm1 hm2
    exact ⟨by rw [← hm1]; exact hrsa n m₁ e₁ d₁ h1, by rw [← hm2]; exact hrsa n m₂ e₂ d₂ h2⟩
  · let c : (ZMod 77)ˣ := ⟨2, 39, by decide, by decide⟩
    let m₁ : (ZMod 77)ˣ := c ^ 43
    let m₂ : (ZMod 77)ˣ := c ^ 37
    have hphi77 : Nat.totient 77 = 60 := by decide
    have h1 : 7 * 43 ≡ 1 [MOD Nat.totient 77] := by rw [hphi77]; decide
    have h2 : 13 * 37 ≡ 1 [MOD Nat.totient 77] := by rw [hphi77]; decide
    have h1' : 43 * 7 ≡ 1 [MOD Nat.totient 77] := by rw [mul_comm]; exact h1
    have h2' : 37 * 13 ≡ 1 [MOD Nat.totient 77] := by rw [mul_comm]; exact h2
    have hne : m₁ ≠ m₂ := by
      intro h
      have hv : (m₁ : ZMod 77) = (m₂ : ZMod 77) := congrArg Units.val h
      have hne_val : ((2 : ZMod 77) ^ 43) ≠ ((2 : ZMod 77) ^ 37) := by decide
      exact hne_val hv
    refine ⟨c, m₁, m₂, 7, 43, 13, 37, hne, h1, h2, ?_, ?_, rfl, rfl⟩
    · exact hrsa 77 c 43 7 h1'
    · exact hrsa 77 c 37 13 h2'
