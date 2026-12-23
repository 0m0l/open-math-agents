import OMAStatements.S_mo_356525

/-!
# Local Artin factors for a finite group

The geometric sum gives nonvanishing without choosing eigenvectors.
Averaging the standard Hermitian form identifies the inverse matrix with a
conjugate of the adjoint, even when the given basis is not orthonormal.

The formal target is the determinant identity from the comment on MO 356525.
-/

namespace ArtinFactors
open Matrix
open scoped Matrix ComplexOrder ComplexConjugate

variable {n : ℕ} {G : Type} [Group G] [Fintype G]
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ)

lemma regular (g : G) {t : ℂ} (ht : ‖t‖ < 1) : (1 - t • (ρ g).val).det ≠ 0 := by
  let m := Fintype.card G
  have hp : (ρ g).val ^ m = 1 := by
    rw [← Units.val_pow_eq_pow_val,← map_pow,show g^m = 1 from pow_card_eq_one,map_one]
    rfl
  have ht' : 1 - t ^ m ≠ 0 := by
    intro e
    have lt : ‖t^m‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg t) ht (Fintype.card_pos (α:=G)).ne'
    rw [← sub_eq_zero.mp e,norm_one] at lt
    exact (lt_irrefl _) lt
  have e := congrArg Matrix.det (geom_sum_mul_neg (t • (ρ g).val) m)
  have he : (1 : Matrix (Fin n) (Fin n) ℂ) - t^m • 1 = (1 - t^m) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [sub_smul,one_smul]
  rw [det_mul,smul_pow,hp,he,det_smul,det_one,mul_one] at e
  intro h
  rw [h,mul_zero] at e
  exact pow_ne_zero _ ht' e.symm

lemma inverse_det (g : G) (t : ℂ) :
    (1 - t • ((ρ g)⁻¹).val).det = (1 - t • (ρ g).valᴴ).det := by
  let A (h : G) := (ρ h).valᴴ * (ρ h).val
  let P := ∑ h : G, A h
  have pos : P.PosDef := by
    apply Matrix.posDef_sum Finset.univ_nonempty
    intro h _
    simpa only [A,mul_one] using Matrix.PosDef.one.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit (ρ h).isUnit)
  have inv : (ρ g).valᴴ * P * (ρ g).val = P := by
    unfold P
    rw [Matrix.mul_sum,Matrix.sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight g) A)
    apply Finset.sum_congr rfl
    intro h _
    change (ρ g).valᴴ * A h * (ρ g).val = A (h*g)
    simp only [A,map_mul,Units.val_mul,conjTranspose_mul,mul_assoc]
  have e : (ρ g).valᴴ * P = P * ((ρ g)⁻¹).val := by
    calc
      _ = (ρ g).valᴴ * P * (ρ g).val * ((ρ g)⁻¹).val := by
        rw [mul_assoc _ (ρ g).val,Units.mul_inv,mul_one]
      _ = _ := by rw [inv]
  have k : P * (1 - t • ((ρ g)⁻¹).val) = (1 - t • (ρ g).valᴴ) * P := by
    rw [mul_sub,sub_mul,mul_one,one_mul,Matrix.mul_smul,Matrix.smul_mul,e]
  have d := congrArg Matrix.det k
  rw [det_mul,det_mul,mul_comm _ P.det] at d
  exact mul_left_cancel₀ (Matrix.isUnit_iff_isUnit_det P |>.mp pos.isUnit).ne_zero d

lemma dual_det (M : Matrix (Fin n) (Fin n) ℂ) (t : ℂ) :
    LinearMap.det (LinearMap.id - t • (Matrix.toLin' M).dualMap) = (1 - t • M).det := by
  conv_rhs => rw [← LinearMap.det_toLin',← LinearMap.det_dualMap]
  congr 1
  ext φ x
  simp [LinearMap.dualMap_apply]

lemma scalar {q : ℝ} (hq : 1 < q) (s : ℂ) :
    star ((q : ℂ) ^ (-star s)) = (q : ℂ) ^ (-s) := by
  have h : (q : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (by linarith : 0 ≤ q)]
    exact Real.pi_pos.ne
  simpa only [Complex.star_def,map_neg,Complex.conj_ofReal] using
    (Complex.conj_cpow (q:ℂ) (-s) h).symm

end ArtinFactors

open ArtinFactors

theorem OMA.solution : type_of% @OMA.S_mo_356525.main := by
  intro n G _ _ ρ g q hq s hs
  let t := (q : ℂ)^(-s)
  have ht : ‖t‖ < 1 := by
    unfold t
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < q), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.mpr hs)
  refine ⟨regular ρ g ht,by rw [← map_inv]; exact regular ρ g⁻¹ ht,?_,?_⟩
  · rw [map_inv,dual_det]
  · rw [star_inv₀,← Matrix.det_conjTranspose,Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one,Matrix.conjTranspose_smul,scalar hq,inverse_det]
