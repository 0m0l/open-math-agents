import OMAStatements.S_mo_223138
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_223138.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ι n u a x hx y hy s t hs ht hst ρ
    have h1 := hx ρ
    have h2 := hy ρ
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have e : -a ρ = s * (-a ρ) + t * (-a ρ) := by rw [← add_mul, hst, one_mul]
    rw [e]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hs) (mul_le_mul_of_nonneg_left h2 ht)
  · intro ι n u a k hk x
    refine forall_congr' fun ρ => ?_
    rw [smul_dotProduct, smul_eq_mul, ← mul_neg]
    exact (mul_le_mul_iff_right₀ hk).symm
  · intro ι n u a m x
    refine forall_congr' fun ρ => ?_
    rw [add_dotProduct]
    constructor <;> intro h <;> linarith
  · intro x
    simp [OMA.S_mo_223138.toricPoly, Fin.forall_fin_two, dotProduct]
  · intro m
    constructor
    · rintro ⟨h1, h2⟩
      have a : (-1:ℤ) < m := by exact_mod_cast h1
      have b : m < 1 := by exact_mod_cast h2
      omega
    · rintro rfl
      norm_num
