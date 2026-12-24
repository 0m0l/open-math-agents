import OMAStatements.S_mo_462587
import Mathlib

namespace OMA.MO462587

open OMA.S_mo_462587

open OMA.S_mo_462587

open OMA.S_mo_462587
theorem main' : 
    (∀ f : R, t ^ 2 ∣ t * f ↔ t ∣ f) ∧
    (∀ a b : R, t ∣ a - x → t ∣ b - y → ¬ t ^ 2 ∣ a * b) ∧
    (∀ (A : Type) [CommRing A] (e : A), e ^ 2 = 0 →
      ∀ n : ℕ, 2 ≤ n → e ^ n = 0) ∧
    (∀ (A L : Type) [CommRing A] (r : A →+* ℂ) (u : A), r u = 0 →
      ∀ (label : A → L) (special : ℂ → L),
      (∀ z, label z = special (r z)) →
      ∀ n m : ℕ, 0 < n → 0 < m → label (u ^ n) = label (u ^ m))
    := by
  have hx0 : MvPowerSeries.constantCoeff (σ := Bool) (R := ℂ) x = 0 := MvPowerSeries.constantCoeff_X false
  have hy0 : MvPowerSeries.constantCoeff (σ := Bool) (R := ℂ) y = 0 := MvPowerSeries.constantCoeff_X true
  have ht : t = x * y := rfl
  have ht0 : MvPowerSeries.constantCoeff (σ := Bool) (R := ℂ) t = 0 := by
    rw [ht, map_mul, hx0, zero_mul]
  have hdom : IsDomain R := NoZeroDivisors.to_isDomain R
  have hxne : x ≠ 0 := by
    intro h
    have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single false 1)) h
    rw [show x = MvPowerSeries.X false from rfl, MvPowerSeries.coeff_X, if_pos rfl, map_zero] at h1
    exact one_ne_zero h1
  have hyne : y ≠ 0 := by
    intro h
    have h1 := congrArg (MvPowerSeries.coeff (Finsupp.single true 1)) h
    rw [show y = MvPowerSeries.X true from rfl, MvPowerSeries.coeff_X, if_pos rfl, map_zero] at h1
    exact one_ne_zero h1
  have htne : t ≠ 0 := mul_ne_zero hxne hyne
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨c, mul_left_cancel₀ htne (by rw [hc]; ring)⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, by rw [hc]; ring⟩
  · rintro a b ⟨a1, ha⟩ ⟨b1, hb⟩ ⟨c, hc⟩
    have e : t * (1 + x * b1 + y * a1 + t * a1 * b1) = t * (t * c) := by
      have ea : a = x + t * a1 := by linear_combination ha
      have eb : b = y + t * b1 := by linear_combination hb
      rw [ea, eb] at hc
      linear_combination hc + ht
    have h3 := congrArg (MvPowerSeries.constantCoeff (σ := Bool) (R := ℂ)) (mul_left_cancel₀ htne e)
    simp [hx0, hy0, ht0] at h3
  · intro A _ e he n hn
    exact pow_eq_zero_of_le hn he
  · intro A L _ r u hu label special hl n m hn hm
    rw [hl, hl, map_pow, map_pow, hu, zero_pow hn.ne', zero_pow hm.ne']

end OMA.MO462587

theorem OMA.solution : type_of% @OMA.S_mo_462587.main := by
  exact OMA.MO462587.main'
