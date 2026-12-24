import OMAStatements.S_mo_203396
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_203396.main := by
  intro p q r i j hp hq hrp hrq x
  have hd : p^i * q^j ≠ 0 := mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hq)
  constructor
  · intro h
    have : p^i * q^j ∣ x := by
      obtain ⟨k, hk⟩ := h i j
      have h1 : p^i * q^j ∣ p^i * q^j * r * k := ⟨r * k, by ring⟩
      have := dvd_add hk h1
      simpa using this
    obtain ⟨k, hk⟩ := this
    exact ⟨k, hk, fun y hy => mul_left_cancel₀ hd (hy.symm.trans hk)⟩
  · rintro ⟨k, hk, -⟩ a b
    have hc : IsCoprime r (p^a * q^b) := IsCoprime.mul_right hrp.pow_right hrq.pow_right
    obtain ⟨u, v, huv⟩ := hc
    refine ⟨u * k, v * (p^i * q^j * k), ?_⟩
    rw [hk]
    linear_combination (-(p^i * q^j * k)) * huv
