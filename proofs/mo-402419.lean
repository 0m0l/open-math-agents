import OMAStatements.S_mo_402419
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402419.main := by
  intro A _ φ hφ
  constructor
  · intro hc a
    have h := congrArg SemidirectProduct.left
      (hc (SemidirectProduct.inl a) (SemidirectProduct.inr (Multiplicative.ofAdd 1)))
    simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl, SemidirectProduct.right_inl,
      SemidirectProduct.left_inr, SemidirectProduct.right_inr, map_one, hφ] at h
    simp only [MulAut.one_apply, mul_one, MulEquiv.inv_apply, one_mul] at h
    exact mul_eq_one_iff_eq_inv.2 h
  · intro h2
    have hfix : ∀ g a, (φ g) a = a := by
      intro g a
      have hk : ∃ k : ZMod 2, g = Multiplicative.ofAdd k := ⟨Multiplicative.toAdd g, rfl⟩
      obtain ⟨k, hk⟩ := hk
      rw [hk]
      fin_cases k
      · show (φ 1) a = a
        simp
      · show (φ (Multiplicative.ofAdd 1)) a = a
        rw [hφ]
        exact inv_eq_of_mul_eq_one_right (h2 a)
    intro x y
    ext
    · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, hfix, hfix, mul_comm]
    · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, mul_comm]
