import OMAStatements.S_mo_355739
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_355739.main := by
  intro n A lam hl hs h
  have nn (v : Fin n → ℝ) : 0 ≤ dotProduct v v :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have pos (v : Fin n → ℝ) : 0 ≤ dotProduct v (A.mulVec v) :=
    (mul_nonneg hl.le (nn v)).trans (h v).1
  have hu : IsUnit A.det := by
    apply (A.isUnit_iff_isUnit_det).mp
    apply mulVec_injective_iff_isUnit.mp
    intro x z hx
    have hz := (h (x - z)).1
    rw [mulVec_sub, hx, sub_self, dotProduct_zero] at hz
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    exact le_antisymm (nonpos_of_mul_nonpos_right hz hl) (nn _)
  refine ⟨hu, by rw [transpose_nonsing_inv, hs], ?_⟩
  intro y
  let x := A⁻¹.mulVec y
  have hx : A.mulVec x = y := by
    unfold x
    rw [mulVec_mulVec, mul_nonsing_inv A hu, one_mulVec]
  have hxy : dotProduct x (A.mulVec y) = dotProduct y y := by
    rw [dotProduct_mulVec, ← hs, vecMul_transpose, hx]
  change lam * dotProduct y y ≤ dotProduct y x ∧ dotProduct y x ≤ lam⁻¹ * dotProduct y y
  constructor
  · have hp := pos (x - lam • y)
    rw [mulVec_sub, hx, mulVec_smul, sub_dotProduct, smul_dotProduct,
      dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, hxy, dotProduct_comm x y] at hp
    have hy := (le_inv_mul_iff₀ hl).mp (h y).2
    linarith only [hp, mul_le_mul_of_nonneg_left hy hl.le]
  · apply (le_inv_mul_iff₀ hl).mpr
    have hp := nn (y - lam • x)
    rw [sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm x y] at hp
    have hh := (h x).1
    rw [hx, dotProduct_comm x y] at hh
    linarith only [hp, mul_le_mul_of_nonneg_left hh hl.le]
