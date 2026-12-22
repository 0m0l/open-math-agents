import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1_H2_R1
import Mathlib

/-!
For `W : y² = x³ + b x` over `ℚ(ζ₄)`, the change of variables `C = (ζ, 0, 0, 0)` with `ζ` a primitive
fourth root of unity fixes `W` (it scales `a₄` by `ζ⁻⁴ = 1` and the other coefficients are zero), and
`C * C = (ζ², 0, 0, 0) = (-1, 0, -a₁, -a₃)`.
-/


open WeierstrassCurve

namespace Q25WBSD

def H2 : Prop :=
  ∀ b : CyclotomicField 4 ℚ, let W : WeierstrassCurve (CyclotomicField 4 ℚ) := ⟨0,0,0,b,0⟩;
    ∃ C : MulAction.stabilizer (VariableChange (CyclotomicField 4 ℚ)) W,
      (C*C).val = ⟨-1,0,-W.a₁,-W.a₃⟩

theorem h2 : H2 := by
  intro b W
  have := CyclotomicField.isCyclotomicExtension 4 ℚ
  obtain ⟨ζ, hζ⟩ : ∃ ζ : CyclotomicField 4 ℚ, IsPrimitiveRoot ζ 4 :=
    ⟨_, @IsCyclotomicExtension.zeta_spec 4 _ ℚ (CyclotomicField 4 ℚ) _ _ _ this⟩
  have h0 : ζ ≠ 0 := hζ.ne_zero (by norm_num)
  have h4 : ζ ^ 4 = 1 := hζ.pow_eq_one
  have h2 : ζ ^ 2 = -1 := by
    have hne : ζ ^ 2 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
    have : (ζ ^ 2 - 1) * (ζ ^ 2 + 1) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · exact eq_neg_of_add_eq_zero_left h
  let u : (CyclotomicField 4 ℚ)ˣ := Units.mk0 ζ h0
  let C0 : VariableChange (CyclotomicField 4 ℚ) := ⟨u, 0, 0, 0⟩
  have hu4 : ((u⁻¹ : (CyclotomicField 4 ℚ)ˣ) : CyclotomicField 4 ℚ) ^ 4 = 1 := by
    rw [Units.val_inv_eq_inv_val, inv_pow, Units.val_mk0, h4, inv_one]
  have hu6 : ((u⁻¹ : (CyclotomicField 4 ℚ)ˣ) : CyclotomicField 4 ℚ) ^ 6 * 0 = 0 := mul_zero _
  have mem : C0 ∈ MulAction.stabilizer (VariableChange (CyclotomicField 4 ℚ)) W := by
    rw [MulAction.mem_stabilizer_iff]
    ext
    · simp [C0, W, variableChange_a₁]
    · simp [C0, W, variableChange_a₂]
    · simp [C0, W, variableChange_a₃]
    · simp only [variableChange_a₄, C0, W]
      rw [hu4]; ring
    · simp [C0, W, variableChange_a₆]
  refine ⟨⟨C0, mem⟩, ?_⟩
  show C0 * C0 = _
  rw [VariableChange.mul_def]
  simp only [C0, W]
  congr 1
  · ext; simp only [Units.val_mul, Units.val_mk0, u, Units.val_neg, Units.val_one]
    rw [← sq, h2]
  · ring
  · ring
  · ring

end Q25WBSD

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1_H2_R1.H2 := Q25WBSD.h2
