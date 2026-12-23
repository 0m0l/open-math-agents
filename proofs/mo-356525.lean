import OMAStatements.S_mo_356525

namespace OMA_Helpers
open Matrix
open scoped ComplexOrder ComplexConjugate

variable {n : ℕ} {G : Type} [Group G] [Fintype G]
  (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) (g : G)

lemma nonzero (t : ℂ) (ht : ‖t‖ < 1) :
    (1 - t • (ρ g).val).det ≠ 0 := by
  let k := Fintype.card G
  have hk : k ≠ 0 := Fintype.card_ne_zero
  have hp : (ρ g).val ^ k = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow,
      show g ^ k = 1 from pow_card_eq_one, map_one, Units.val_one]
  have h : 1 - t ^ k ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hl := pow_lt_one₀ (norm_nonneg t) ht hk
    rw [← norm_pow, ← he, norm_one] at hl
    exact lt_irrefl _ hl
  have he := congrArg Matrix.det (mul_neg_geom_sum (t • (ρ g).val) k)
  rw [det_mul, smul_pow, hp,
    show (1 : Matrix (Fin n) (Fin n) ℂ) - t ^ k • 1 =
      (1 - t ^ k) • (1 : Matrix (Fin n) (Fin n) ℂ) by
        rw [sub_smul, one_smul],
    det_smul, det_one, mul_one] at he
  intro hz
  rw [hz, zero_mul] at he
  exact pow_ne_zero _ h he.symm

lemma adj (t : ℂ) :
    (1 - t • ((ρ g)⁻¹).val).det = (1 - t • (ρ g).valᴴ).det := by
  let M := ∑ x : G, (ρ x).valᴴ * (ρ x).val
  have hm : M.PosDef := by
    refine posDef_sum Finset.univ_nonempty fun x _ => ?_
    simpa using PosDef.one.conjTranspose_mul_mul_same
      (mulVec_injective_of_isUnit (ρ x).isUnit)
  have he : (ρ g).valᴴ * M * (ρ g).val = M := by
    unfold M
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight g)
      (fun x => (ρ x).valᴴ * (ρ x).val))
    simp [conjTranspose_mul, mul_assoc]
  have hi : (ρ g).valᴴ * M = M * ((ρ g)⁻¹).val := by
    simpa [mul_assoc] using congrArg (fun A => A * ((ρ g)⁻¹).val) he
  apply mul_left_cancel₀ hm.det_pos.ne'
  rw [← det_mul, mul_comm M.det, ← det_mul]
  simp only [mul_sub, sub_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul, hi]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_356525.main := by
  intro n G _ _ ρ g q hq s hs t
  have hq' : 0 < q := by linarith
  have ht : ‖t‖ < 1 := by
    unfold t
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hq', Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_neg_of_pos hs)
  refine ⟨OMA_Helpers.nonzero ρ g t ht, ?_, ?_, ?_⟩
  · simpa only [map_inv] using OMA_Helpers.nonzero ρ g⁻¹ t ht
  · rw [map_inv, ← LinearMap.det_toLin']
    conv_rhs => rw [← LinearMap.det_dualMap]
    congr 2
    rw [map_sub, map_smul, Matrix.toLin'_one]
    ext f v
    simp [LinearMap.dualMap_apply]
  · have hc : star ((q : ℂ) ^ (-star s)) = t := by
      change starRingEnd ℂ ((q : ℂ) ^ (-starRingEnd ℂ s)) = _
      rw [← map_neg, Complex.cpow_conj _ _ (by
        rw [Complex.arg_ofReal_of_nonneg hq'.le]
        exact Real.pi_ne_zero.symm)]
      simp [t]
    rw [star_inv₀, ← Matrix.det_conjTranspose, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hc, OMA_Helpers.adj]
