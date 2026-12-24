import OMAStatements.S_mo_70319
import Mathlib.GroupTheory.OrderOfElement

open OMA.S_mo_70319

namespace OMA.P_mo_70319

theorem recover {n : ℕ} [NeZero n] (m : (ZMod n)ˣ) {e d : ℕ}
    (h : e * d ≡ 1 [MOD Nat.totient n]) : (m ^ e) ^ d = m := by
  classical
  have ht : m ^ Nat.totient n = 1 := by
    rw [← ZMod.card_units_eq_totient n]
    exact pow_card_eq_one
  rw [← pow_mul, pow_eq_pow_of_modEq h ht, pow_one]

end OMA.P_mo_70319

open OMA.P_mo_70319

theorem OMA.solution : type_of% @OMA.S_mo_70319.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ m₁ m₂ c
    exact ⟨-c + m₁, -c + m₂, by simp [← add_assoc], by simp [← add_assoc]⟩
  · intro n _ c m₁ m₂ e₁ d₁ e₂ d₂ h₁ h₂ hc₁ hc₂
    exact ⟨hc₁ ▸ recover m₁ h₁, hc₂ ▸ recover m₂ h₂⟩
  · let c : (ZMod 77)ˣ := ZMod.unitOfCoprime 2 (by decide)
    have h₁ : 7 * 43 ≡ 1 [MOD Nat.totient 77] := by decide +kernel
    have h₂ : 13 * 37 ≡ 1 [MOD Nat.totient 77] := by decide +kernel
    refine ⟨c, c ^ 43, c ^ 37, 7, 43, 13, 37, ?_, h₁, h₂, ?_, ?_, rfl, rfl⟩
    · intro h
      have hv := congrArg (fun u : (ZMod 77)ˣ => (u : ZMod 77)) h
      simp only [Units.val_pow_eq_pow_val, c, ZMod.coe_unitOfCoprime] at hv
      have hd : (2 : ZMod 77) ^ 43 ≠ (2 : ZMod 77) ^ 37 := by decide +kernel
      exact hd hv
    · exact recover c (by simpa only [Nat.mul_comm] using h₁)
    · exact recover c (by simpa only [Nat.mul_comm] using h₂)
