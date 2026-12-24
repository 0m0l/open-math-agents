import OMAReductions.R_mo_209527_R1

-- Adapted from the proof of MO 209527 in #276767.
open OMA.S_mo_209527
open Matrix GeneralLinearGroup

namespace DetParity
noncomputable section

def parity : L →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (((GeneralLinearGroup.det g : ℚ_[2]).valuation : ℤ) : ZMod 2)
  map_one' := by simp [Padic.valuation_one]
  map_mul' g h := by
    simp only [map_mul, Units.val_mul,
      Padic.valuation_mul (GeneralLinearGroup.det g).ne_zero (GeneralLinearGroup.det h).ne_zero,
      Int.cast_add]
    rfl

lemma scalar_kernel : Subgroup.center L ≤ parity.ker := by
  rw [center_eq_range_scalar]
  rintro _ ⟨z,rfl⟩
  rw [MonoidHom.mem_ker]
  simp only [parity, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [det_scalar, Fintype.card_fin, pow_two, Units.val_mul, Padic.valuation_mul z.ne_zero z.ne_zero]
  rw [Int.cast_add, ← two_mul]
  norm_num
  left; decide

def character : P →* Multiplicative (ZMod 2) :=
  QuotientGroup.lift _ parity scalar_kernel

lemma integral_unit (u : ℤ_[2]ˣ) :
    ‖algebraMap ℤ_[2] ℚ_[2] (u : ℤ_[2])‖ = 1 := by
  have ht (v : ℤ_[2]ˣ) : ‖algebraMap ℤ_[2] ℚ_[2] (v : ℤ_[2])‖ ≤ 1 :=
    PadicInt.norm_le_one _
  apply le_antisymm (ht u)
  have h := mul_le_mul_of_nonneg_left (ht u⁻¹)
    (norm_nonneg (algebraMap ℤ_[2] ℚ_[2] (u : ℤ_[2])))
  rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one, mul_one] at h
  exact h

lemma unit_val (v : ℚ_[2]ˣ) (h : ‖(v : ℚ_[2])‖ = 1) : (v : ℚ_[2]).valuation = 0 := by
  rw [Padic.norm_eq_zpow_neg_valuation v.ne_zero] at h
  have eq : (2 : ℝ) ^ (-(v : ℚ_[2]).valuation) = 2 ^ (0 : ℤ) := by simpa using h
  have := zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num) eq
  omega

end
end DetParity

open DetParity

theorem OMA.solution : OMA.R_mo_209527_R1.H4 := by
  refine ⟨character, ?_, ?_⟩
  · rintro _ ⟨U,rfl⟩
    let V := GeneralLinearGroup.map (algebraMap ℤ_[2] ℚ_[2]) U
    have h : ‖(GeneralLinearGroup.det V : ℚ_[2])‖ = 1 := by
      unfold V
      rw [GeneralLinearGroup.map_det]
      exact integral_unit _
    change parity V = 1
    simp only [parity, MonoidHom.coe_mk, OneHom.coe_mk, unit_val _ h]
    simp
  let M : Matrix (Fin 2) (Fin 2) ℚ_[2] := !![0,2;1,0]
  have hm : M.det = -2 := by simp [M, Matrix.det_fin_two]
  let X := mkOfDetNeZero M (by rw [hm]; norm_num)
  have hsq : X ^ 2 ∈ Subgroup.center L := by
    rw [center_eq_range_scalar]
    refine ⟨Units.mk0 2 (by norm_num), Units.ext ?_⟩
    change Matrix.scalar (Fin 2) (2 : ℚ_[2]) = M ^ 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply]
  have hfin : IsOfFinOrder (πL X) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨2,by decide,?_⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hsq
  refine ⟨πL X, ⟨Subgroup.zpowers _, hfin.finite_zpowers.isCompact,
    fun n => Subgroup.mem_zpowers_iff.mpr ⟨n,rfl⟩⟩, ?_⟩
  have hx : (GeneralLinearGroup.det X : ℚ_[2]) = -2 := hm
  have neg : (-1 : ℚ_[2]).valuation = 0 :=
    unit_val (-1) (by simp)
  have two : (2 : ℚ_[2]).valuation = 1 := by simp
  change parity X ≠ 1
  have val : (-2 : ℚ_[2]).valuation = 1 := by
    rw [show (-2 : ℚ_[2]) = -1 * 2 by ring, Padic.valuation_mul (by norm_num) (by norm_num), neg, two, zero_add]
  simp only [parity, MonoidHom.coe_mk, OneHom.coe_mk, hx, val]
  simp
