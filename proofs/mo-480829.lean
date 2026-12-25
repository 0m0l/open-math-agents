import OMAStatements.S_mo_480829
import Mathlib

open OMA.S_mo_480829

theorem OMA.solution : type_of% @OMA.S_mo_480829.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M N _ _ φ u
    exact u.isUnit.map φ
  · intro M _ L w hw
    intro a b hab
    have hval : ((L ^ a.toAdd : Mˣ) : M) = ((L ^ b.toAdd : Mˣ) : M) := congrArg Units.val hab
    have hinv : w ((L⁻¹ : Mˣ) : M) = (w L.1)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← map_mul]; simp)
    have hpow : ∀ k : ℤ, w ((L ^ k : Mˣ) : M) = w L.1 ^ k := fun k => by
      induction k using Int.induction_on with
      | zero => simp
      | succ n ih =>
        rw [zpow_add_one, Units.val_mul, map_mul, ih, zpow_add_one]
      | pred n ih =>
        rw [zpow_sub_one, Units.val_mul, map_mul, ih, hinv, zpow_sub_one]
    have hw_eq : w L.1 ^ a.toAdd = w L.1 ^ b.toAdd := by
      rw [← hpow a.toAdd, ← hpow b.toAdd, hval]
    have hmul : (w L.1).toAdd * a.toAdd = (w L.1).toAdd * b.toAdd := by
      have := congrArg Multiplicative.toAdd hw_eq
      change a.toAdd • (w L.1).toAdd = b.toAdd • (w L.1).toAdd at this
      rw [zsmul_eq_mul, zsmul_eq_mul] at this
      rw [mul_comm (w L.1).toAdd a.toAdd, mul_comm (w L.1).toAdd b.toAdd]
      exact this
    have hne : (w L.1).toAdd ≠ 0 := fun h0 => hw (Multiplicative.toAdd.injective h0)
    exact Multiplicative.toAdd.injective (mul_left_cancel₀ hne hmul)
  · intro M _ χ u
    have h1 : χ u.1 * χ (u⁻¹ : Mˣ).1 = 1 := by
      rw [← map_mul]; simp
    exact Int.eq_one_or_neg_one_of_mul_eq_one h1
  · intro M _ χ x hge hu
    obtain ⟨u, rfl⟩ := hu
    have h1 : χ u.1 * χ (u⁻¹ : Mˣ).1 = 1 := by rw [← map_mul]; simp
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with h | h <;> omega
  · intro M _ p _ χ u h0
    have h1 : χ u.1 * χ (u⁻¹ : Mˣ).1 = 1 := by rw [← map_mul]; simp
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro M _ p d _ χ x hdvd hχ hu
    obtain ⟨u, rfl⟩ := hu
    have h0 : χ u.1 = 0 := by rw [hχ, ZMod.natCast_eq_zero_iff]; exact hdvd
    have h1 : χ u.1 * χ (u⁻¹ : Mˣ).1 = 1 := by rw [← map_mul]; simp
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  · intro a b; exact mul_comm a b
