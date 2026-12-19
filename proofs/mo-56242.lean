import OMAStatements.S_mo_56242

namespace OMA.P_mo_56242

open OMA.S_mo_56242
open Matrix Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup
open UpperHalfPlane ModularForm EisensteinSeries Complex Filter Function
open CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold Topology

noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma char_five (n : ℤ) :
    localChar 5 n = quadraticChar (ZMod 5) (n : ZMod 5) := by
  change jacobiSym n 5 = _
  rw [← jacobiSym.legendreSym.to_jacobiSym]
  rfl

private lemma char_single (n : ℤ) :
    character {5} n = quadraticChar (ZMod 5) (n : ZMod 5) := by
  rw [character, Finset.prod_singleton, char_five]

private lemma char_cases (x : ZMod 5) :
    quadraticChar (ZMod 5) x = (if x = 0 then 0 else if x = 1 ∨ x = 4 then 1 else -1) := by
  revert x
  decide

private lemma char_diagonal (a d : ZMod 5) (h : a * d = 1) :
    quadraticChar (ZMod 5) a = quadraticChar (ZMod 5) d := by
  revert a d
  decide

private lemma factor_five : Factorization {5} 5 := by
  refine ⟨by decide, by simp, ?_, ?_⟩
  · intro P hP
    have h : P = 5 := Finset.mem_singleton.mp hP
    subst P
    unfold PrimeDiscriminant
    decide
  · simp

private def mf (f : ℍ → ℂ) : Prop := IsForm 5 {5} 4 f

private def eis (r : ZMod 5) : ℍ → ℂ := eisensteinSeries ![0, r] 4

/-- The quadratic-character projection of the level-five Eisenstein series. -/
private def E : ℍ → ℂ := eis 1 + eis 4 + (-eis 2 + -eis 3)

private lemma mf_add {f g : ℍ → ℂ} (hf : mf f) (hg : mf g) : mf (f + g) := by
  refine ⟨hf.1.add hg.1, fun c hc => (hf.2.1 c hc).add (hg.2.1 c hc), ?_⟩
  intro γ hγ
  rw [SlashAction.add_slash, hf.2.2 γ hγ, hg.2.2 γ hγ, smul_add]

private lemma bounded_smul {f : ℍ → ℂ} {c : OnePoint ℝ} (a : ℂ) (h : c.IsBoundedAt f 4) :
    c.IsBoundedAt (a • f) 4 := by
  intro g hg
  rw [smul_slash]
  exact BoundedAtFilter.smul _ (h g hg)

private lemma mf_smul {f : ℍ → ℂ} (a : ℂ) (hf : mf f) : mf (a • f) := by
  refine ⟨hf.1.const_smul a, fun c hc => bounded_smul a (hf.2.1 c hc), ?_⟩
  intro γ hγ
  rw [SL_smul_slash, hf.2.2 γ hγ, smul_comm]

private lemma eis_holo (r : ZMod 5) : MDiff (eis r) :=
  (eisensteinSeriesMF (by decide : (3 : ℤ) ≤ 4) ![0, r]).holo'

private lemma eis_bounded (r : ZMod 5) (c : OnePoint ℝ) (hc : IsCusp c 𝒮ℒ) :
    c.IsBoundedAt (eis r) 4 :=
  (eisensteinSeriesMF (by decide : (3 : ℤ) ≤ 4) ![0, r]).bdd_at_cusps'
    ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr hc)

private lemma eis_transform (r : ZMod 5) (γ : SL(2, ℤ))
    (hγ : γ ∈ Gamma0 5) : eis r ∣[(4 : ℤ)] γ = eis (r * (γ 1 1 : ZMod 5)) := by
  unfold eis
  rw [eisensteinSeries_slash_apply]
  congr 1
  have hc := Gamma0_mem.mp hγ
  ext i
  fin_cases i <;> simp [vecMul, dotProduct, Fin.sum_univ_two, hc, SL_reduction_mod_hom_val]

private lemma diag_product (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 5) :
    (γ 0 0 : ZMod 5) * (γ 1 1 : ZMod 5) = 1 := by
  have hz : (γ 1 0 : ZMod 5) = 0 := Gamma0_mem.mp hγ
  have hd : γ.val 0 0 * γ.val 1 1 - γ.val 0 1 * γ.val 1 0 = 1 :=
    (Matrix.det_fin_two γ.val).symm.trans γ.property
  have hdet := congrArg (Int.castRingHom (ZMod 5)) hd
  simpa only [map_sub, map_mul, map_one, Int.coe_castRingHom, hz, mul_zero, sub_zero] using hdet

private lemma E_modular : mf E := by
  refine ⟨((eis_holo 1).add (eis_holo 4)).add ((eis_holo 2).neg.add (eis_holo 3).neg),
    fun c hc => ?_, ?_⟩
  · unfold E
    exact ((eis_bounded 1 c hc).add (eis_bounded 4 c hc)).add
      (by simpa only [neg_one_smul] using
        (bounded_smul (-1) (eis_bounded 2 c hc)).add (bounded_smul (-1) (eis_bounded 3 c hc)))
  · intro γ hγ
    unfold E
    simp only [SlashAction.add_slash, SlashAction.neg_slash, eis_transform _ _ hγ, char_single]
    have hd : (γ 1 1 : ZMod 5) ≠ 0 := by
      intro h
      simpa [h] using diag_product γ hγ
    generalize he : (γ 1 1 : ZMod 5) = d at hd ⊢
    fin_cases d
    · exact (hd rfl).elim
    · change eis 1 + eis 4 + (-eis 2 + -eis 3) =
        (↑(quadraticChar (ZMod 5) 1) : ℂ) • (eis 1 + eis 4 + (-eis 2 + -eis 3))
      simp
    · change eis 2 + eis 3 + (-eis 4 + -eis 1) =
        (↑(quadraticChar (ZMod 5) 2) : ℂ) • (eis 1 + eis 4 + (-eis 2 + -eis 3))
      rw [show quadraticChar (ZMod 5) 2 = -1 by decide]
      simp only [Int.cast_neg, Int.cast_one, neg_one_smul]
      abel
    · change eis 3 + eis 2 + (-eis 1 + -eis 4) =
        (↑(quadraticChar (ZMod 5) 3) : ℂ) • (eis 1 + eis 4 + (-eis 2 + -eis 3))
      rw [show quadraticChar (ZMod 5) 3 = -1 by decide]
      simp only [Int.cast_neg, Int.cast_one, neg_one_smul]
      abel
    · change eis 4 + eis 1 + (-eis 3 + -eis 2) =
        (↑(quadraticChar (ZMod 5) 4) : ℂ) • (eis 1 + eis 4 + (-eis 2 + -eis 3))
      rw [show quadraticChar (ZMod 5) 4 = 1 by decide]
      simp only [Int.cast_one, one_smul]
      abel

private def axis (y : ℝ) : ℍ := ⟨Complex.I * (max 1 y : ℝ), by simp⟩

private lemma axis_normSq (v : Fin 2 → ℤ) (y : ℝ) :
    Complex.normSq ((v 0 : ℂ) * (axis y : ℂ) + (v 1 : ℂ)) =
      (v 1 : ℝ)^2 + ((v 0 : ℝ) * max 1 y)^2 := by
  simp [Complex.normSq, axis, Complex.mul_re, Complex.mul_im, pow_two]

private lemma axis_dominated (v : Fin 2 → ℤ) (y : ℝ) :
    ‖eisSummand 4 v (axis y)‖ ≤ ‖eisSummand 4 v (axis 1)‖ := by
  have hn : ‖(v 0 : ℂ) * (axis 1 : ℂ) + (v 1 : ℂ)‖ ≤
      ‖(v 0 : ℂ) * (axis y : ℂ) + (v 1 : ℂ)‖ := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (norm_nonneg _)
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, axis_normSq, axis_normSq,
        max_self, mul_one, mul_pow]
    have hy : (1 : ℝ) ≤ max 1 y := le_max_left _ _
    have hs : 1 ≤ max 1 y ^ 2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (v 0 : ℝ)) (sub_nonneg.mpr hs)]
  simp only [eisSummand, _root_.zpow_neg, zpow_ofNat, norm_inv, norm_pow]
  rcases eq_or_ne ((v 0 : ℂ) * (axis 1 : ℂ) + (v 1 : ℂ)) 0 with hz | hz
  · have hsq := axis_normSq v 1
    rw [hz, Complex.normSq_zero, max_self, mul_one] at hsq
    have h0 : (v 0 : ℝ) = 0 := by nlinarith [sq_nonneg (v 1 : ℝ)]
    have h1 : (v 1 : ℝ) = 0 := by nlinarith [sq_nonneg (v 0 : ℝ)]
    have hv0 : v 0 = 0 := by exact_mod_cast h0
    have hv1 : v 1 = 0 := by exact_mod_cast h1
    simp [hv0, hv1]
  · exact inv_anti₀ (pow_pos (norm_pos_iff.mpr hz) 4)
      (pow_le_pow_left₀ (norm_nonneg _) hn 4)

private lemma axis_summand_limit (v : Fin 2 → ℤ) :
    Tendsto (fun y => eisSummand 4 v (axis y)) atTop
      (𝓝 (if v 0 = 0 then (v 1 : ℂ)^(-4 : ℤ) else 0)) := by
  by_cases h : v 0 = 0
  · simp [eisSummand, h]
  · rw [if_neg h]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have htop : Tendsto (fun y : ℝ => ‖(v 0 : ℂ) * (axis y : ℂ) + (v 1 : ℂ)‖) atTop atTop := by
      refine tendsto_atTop_mono (fun y => ?_) (f := fun y : ℝ => |(v 0 : ℝ)| * y)
        (tendsto_id.const_mul_atTop (abs_pos.mpr (by exact_mod_cast h)))
      calc
        |(v 0 : ℝ)| * y ≤ |(v 0 : ℝ)| * max 1 y :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)
        _ = |((v 0 : ℂ) * (axis y : ℂ) + (v 1 : ℂ)).im| := by
          have hy : 0 < max (1 : ℝ) y := zero_lt_one.trans_le (le_max_left _ _)
          simp [axis, Complex.mul_im, abs_mul, abs_of_pos hy]
        _ ≤ _ := Complex.abs_im_le_norm _
    simpa [eisSummand, norm_zpow, Function.comp_def] using
      (tendsto_zpow_atTop_zero (n := -4) (by decide)).comp htop

private lemma axis_eis_limit (r : ZMod 5) :
    Tendsto (fun y => eis r (axis y)) atTop (𝓝 (∑' v : gammaSet 5 1 ![0, r],
      if v.val 0 = 0 then (v.val 1 : ℂ)^(-4 : ℤ) else 0)) := by
  unfold eis eisensteinSeries
  exact tendsto_tsum_of_dominated_convergence
    ((summable_norm_eisSummand (by decide : (3 : ℤ) ≤ 4) (axis 1)).subtype _)
    (fun v => axis_summand_limit v.val) (Eventually.of_forall fun y v => axis_dominated v.val y)

private def axisLimit (r : ZMod 5) : ℂ :=
  ∑' v : gammaSet 5 1 ![0, r], if v.val 0 = 0 then (v.val 1 : ℂ)^(-4 : ℤ) else 0

private lemma flat_row (r : ZMod 5) (v : gammaSet 5 1 ![0, r]) (h : v.val 0 = 0) :
    (v.val 1 = 1 ∨ v.val 1 = -1) ∧ (v.val 1 : ZMod 5) = r := by
  have hg := v.property.2
  rw [h, Int.gcd_zero_left] at hg
  exact ⟨by omega, congrFun v.property.1 1⟩

private lemma axisLimit_one : axisLimit 1 = 1 := by
  let v : gammaSet 5 1 ![0, (1 : ZMod 5)] := ⟨![0, 1], by
    refine ⟨?_, by decide⟩
    ext i
    fin_cases i <;> simp⟩
  unfold axisLimit
  rw [tsum_eq_single v]
  · norm_num [v]
  · intro u hu
    rw [if_neg]
    intro h
    obtain ⟨hd | hd, hr⟩ := flat_row 1 u h
    · apply hu
      ext i
      fin_cases i <;> simp [v, h, hd]
    · rw [hd] at hr
      exact (by decide : ((-1 : ℤ) : ZMod 5) ≠ 1) hr

private lemma axisLimit_four : axisLimit 4 = 1 := by
  let v : gammaSet 5 1 ![0, (4 : ZMod 5)] := ⟨![0, -1], by
    refine ⟨?_, by decide⟩
    ext i
    fin_cases i
    · simp
    · decide⟩
  unfold axisLimit
  rw [tsum_eq_single v]
  · norm_num [v]
  · intro u hu
    rw [if_neg]
    intro h
    obtain ⟨hd | hd, hr⟩ := flat_row 4 u h
    · rw [hd] at hr
      exact (by decide : ((1 : ℤ) : ZMod 5) ≠ 4) hr
    · apply hu
      ext i
      fin_cases i <;> simp [v, h, hd]

private lemma axisLimit_other (r : ZMod 5) (hr1 : r ≠ 1) (hr4 : r ≠ 4) :
    axisLimit r = 0 := by
  unfold axisLimit
  have hz (v : gammaSet 5 1 ![0, r]) : v.val 0 ≠ 0 := by
    intro h
    obtain ⟨hd | hd, hr⟩ := flat_row r v h <;> rw [hd] at hr
    · exact hr1 hr.symm
    · exact hr4 (hr.symm.trans (by decide))
  simp [hz]

private lemma E_nonzero : E ≠ 0 := by
  have h1 : Tendsto (fun y => eis 1 (axis y)) atTop (𝓝 1) :=
    axisLimit_one ▸ axis_eis_limit 1
  have h4 : Tendsto (fun y => eis 4 (axis y)) atTop (𝓝 1) :=
    axisLimit_four ▸ axis_eis_limit 4
  have h2 : Tendsto (fun y => eis 2 (axis y)) atTop (𝓝 0) :=
    axisLimit_other 2 (by decide) (by decide) ▸ axis_eis_limit 2
  have h3 : Tendsto (fun y => eis 3 (axis y)) atTop (𝓝 0) :=
    axisLimit_other 3 (by decide) (by decide) ▸ axis_eis_limit 3
  have ht : Tendsto (fun y => E (axis y)) atTop (𝓝 2) := by
    convert (h1.add h4).add (h2.neg.add h3.neg) using 2 <;> norm_num [E]
  intro hz
  rw [hz] at ht
  exact (by norm_num : (2 : ℂ) ≠ 0) (tendsto_nhds_unique ht tendsto_const_nhds)


private def fricke : GL (Fin 2) ℚ :=
  mkOfDetNeZero !![0, -1; 5, 0] (by norm_num [Matrix.det_fin_two])

private def gamma : SL(2, ℤ) := ⟨!![3, 1; 5, 2], by norm_num [Matrix.det_fin_two]⟩

private def lower : SL(2, ℤ) := ⟨!![1, 0; 5, 1], by norm_num [Matrix.det_fin_two]⟩

private lemma fricke_rep : IsRepresentative 5 5 fricke := by
  refine ⟨!![0, -1; 5, 0], ?_, by decide, by decide, by decide, by decide⟩
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [fricke]

private lemma second_rep : IsRepresentative 5 5 (mapGL ℚ gamma * fricke) := by
  refine ⟨!![5, -3; 10, -5], ?_, by decide, by decide, by decide, by decide⟩
  ext i j
  simp only [GeneralLinearGroup.coe_mul, mapGL_coe_matrix]
  change (((!![3, 1; 5, 2] : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℚ)) *
    (!![0, -1; 5, 0] : Matrix (Fin 2) (Fin 2) ℚ)) i j = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma real_sl (γ : SL(2, ℤ)) : realGL (mapGL ℚ γ) = mapGL ℝ γ := by
  apply GeneralLinearGroup.ext
  intro i j
  change (((γ i j : ℤ) : ℚ) : ℝ) = ((γ i j : ℤ) : ℝ)
  norm_cast

private lemma fricke_pos : 0 < (realGL fricke).det.val := by
  change 0 < Matrix.det ((realGL fricke).val)
  norm_num [realGL, fricke, Matrix.det_fin_two, GeneralLinearGroup.map_apply]

private lemma fricke_scalar :
    realGL fricke * realGL fricke =
      GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (-5 : ℝ) (by norm_num)) := by
  apply GeneralLinearGroup.ext
  intro i j
  simp only [GeneralLinearGroup.coe_mul]
  change (((!![0, -1; 5, 0] : Matrix (Fin 2) (Fin 2) ℚ).map (Rat.castHom ℝ)) *
    (!![0, -1; 5, 0] : Matrix (Fin 2) (Fin 2) ℚ).map (Rat.castHom ℝ)) i j = _
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.scalar]

private lemma normalized_weight_four (g : GL (Fin 2) ℚ) (f : ℍ → ℂ) :
    atkinSlash 4 5 g f = (1/5 : ℂ) • (f ∣[(4 : ℤ)] realGL g) := by
  unfold atkinSlash
  congr 1
  rw [show (2 - 4 : ℤ) = -2 by decide, _root_.zpow_neg, zpow_ofNat, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

private def W (f : ℍ → ℂ) := atkinSlash 4 5 fricke f

private lemma W_def (f : ℍ → ℂ) : W f = (1/5 : ℂ) • (f ∣[(4 : ℤ)] realGL fricke) :=
  normalized_weight_four _ _

private lemma fricke_square_slash (f : ℍ → ℂ) :
    f ∣[(4 : ℤ)] (realGL fricke * realGL fricke) = (25 : ℂ) • f := by
  rw [fricke_scalar]
  ext z
  rw [slash_apply]
  have hdet :
      (GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (-5 : ℝ) (by norm_num))).det.val = 25 := by
    norm_num [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, Matrix.scalar]
  simp only [hdet, σ, show (0 : ℝ) < 25 by norm_num, if_true, ContinuousAlgEquiv.refl_apply,
    UpperHalfPlane.glScalar_smul, UpperHalfPlane.denom_scalar, Units.val_mk0,
    Pi.smul_apply, smul_eq_mul]
  norm_num
  ring

private lemma W_square (f : ℍ → ℂ) : W (W f) = f := by
  rw [W_def, W_def, smul_slash, σ, if_pos fricke_pos, ContinuousAlgEquiv.refl_apply,
    ← SlashAction.slash_mul, fricke_square_slash, smul_smul, smul_smul]
  norm_num

private lemma W_add (f g : ℍ → ℂ) : W (f + g) = W f + W g := by
  simp [W_def, smul_add]

private lemma rational_cusp (g : GL (Fin 2) ℚ) {c : OnePoint ℝ}
    (hc : IsCusp c 𝒮ℒ) : IsCusp (realGL g • c) 𝒮ℒ := by
  rw [isCusp_SL2Z_iff] at hc ⊢
  obtain ⟨r, rfl⟩ := hc
  exact ⟨g • r, by simpa [realGL] using OnePoint.map_smul (Rat.castHom ℝ) g r⟩

private lemma conjugate_fricke (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 5) :
    ∃ B : SL(2, ℤ), B ∈ Gamma0 5 ∧
      realGL fricke * mapGL ℝ γ = mapGL ℝ B * realGL fricke ∧
      character {5} (B.val 1 1) = character {5} (γ.val 1 1) := by
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  have hd := γ.property
  simp only [Matrix.det_fin_two] at hd
  let B : SL(2, ℤ) :=
    ⟨!![γ 1 1, -c; -5 * γ 0 1, γ 0 0], by
      simp [Matrix.det_fin_two]
      rw [hc] at hd
      convert hd using 1 <;> ring⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · rw [Gamma0_mem]
    change ((-5 * γ 0 1 : ℤ) : ZMod 5) = 0
    push_cast
    simp [show (5 : ZMod 5) = 0 by decide]
  · apply GeneralLinearGroup.ext
    intro i j
    simp only [GeneralLinearGroup.coe_mul, mapGL_coe_matrix]
    change (((!![0, -1; 5, 0] : Matrix (Fin 2) (Fin 2) ℚ).map (Rat.castHom ℝ)) *
      γ.val.map (algebraMap ℤ ℝ)) i j =
      (((!![γ 1 1, -c; -5 * γ 0 1, γ 0 0] : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℝ)) *
        (!![0, -1; 5, 0] : Matrix (Fin 2) (Fin 2) ℚ).map (Rat.castHom ℝ)) i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
    fin_cases i <;> fin_cases j <;> simp [hc] <;> ring
  · simp only [char_single]
    exact char_diagonal _ _ (diag_product γ hγ)

private lemma W_modular {f : ℍ → ℂ} (hf : mf f) : mf (W f) := by
  rw [W_def]
  apply mf_smul
  refine ⟨hf.1.slash 4 _, fun c hc => ?_, ?_⟩
  · exact OnePoint.IsBoundedAt.smul_iff.mp (hf.2.1 _ (rational_cusp fricke hc))
  · intro γ hγ
    obtain ⟨B, hB, hmul, hχ⟩ := conjugate_fricke γ hγ
    change (f ∣[(4 : ℤ)] realGL fricke) ∣[(4 : ℤ)] mapGL ℝ γ = _
    rw [← SlashAction.slash_mul, hmul, SlashAction.slash_mul]
    change (f ∣[(4 : ℤ)] B) ∣[(4 : ℤ)] realGL fricke = _
    rw [hf.2.2 B hB, hχ, smul_slash, σ, if_pos fricke_pos, ContinuousAlgEquiv.refl_apply]

private lemma second_action {f : ℍ → ℂ} (hf : mf f) :
    atkinSlash 4 5 (mapGL ℚ gamma * fricke) f = -W f := by
  have hγ : gamma ∈ Gamma0 5 := by rw [Gamma0_mem]; decide
  have hχ : character {5} (gamma.val 1 1) = -1 := by
    rw [char_single]
    decide
  rw [normalized_weight_four, map_mul, real_sl, SlashAction.slash_mul,
    show (f ∣[(4 : ℤ)] mapGL ℝ gamma) = (f ∣[(4 : ℤ)] gamma) from rfl,
    hf.2.2 gamma hγ, hχ, Int.cast_neg, Int.cast_one, neg_one_smul,
    SlashAction.neg_slash, smul_neg, W_def]

private lemma exists_eigen : ∃ (f : ℍ → ℂ) (d : ℤ),
    mf f ∧ f ≠ 0 ∧ (d = 1 ∨ d = -1) ∧ W f = (d : ℂ) • f := by
  let g := W E
  by_cases h : E + g = 0
  · have hg : g = -E := eq_neg_of_add_eq_zero_right h
    exact ⟨E, -1, E_modular, E_nonzero, Or.inr rfl, by simpa using hg⟩
  · refine ⟨E + g, 1, mf_add E_modular (W_modular E_modular), h, Or.inl rfl, ?_⟩
    simp [W_add, g, W_square, add_comm]


private lemma upper_det (t : ℝ) : (upperRightHom t).det.val = 1 := by
  simp [GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, upperRightHom]

private lemma slash_upper (f : ℍ → ℂ) (t : ℝ) (z : ℍ) :
    (f ∣[(4 : ℤ)] upperRightHom t) z = f (t +ᵥ z) := by
  have hs : upperRightHom t • z = t +ᵥ z := by
    apply UpperHalfPlane.coe_injective
    rw [coe_smul_of_det_pos (by rw [upper_det]; positivity)]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, upperRightHom, coe_vadd, add_comm]
  rw [slash_apply, hs]
  simp [σ, UpperHalfPlane.denom, upperRightHom]

private lemma T_real : mapGL ℝ ModularGroup.T = upperRightHom (1 : ℝ) := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [ModularGroup.coe_T, upperRightHom]

private lemma periodic_one {f : ℍ → ℂ} (hf : mf f) :
    Periodic (f ∘ UpperHalfPlane.ofComplex) 1 := by
  have hγ : ModularGroup.T ∈ Gamma0 5 := by rw [Gamma0_mem]; decide
  have hχ : character {5} (ModularGroup.T.val 1 1) = 1 := by
    rw [char_single]
    decide
  have h := hf.2.2 ModularGroup.T hγ
  rw [hχ, Int.cast_one, one_smul] at h
  change f ∣[(4 : ℤ)] mapGL ℝ ModularGroup.T = f at h
  rw [T_real] at h
  intro z
  by_cases hz : 0 < z.im
  · have hz' : 0 < (z + 1).im := by simpa using hz
    simp only [Function.comp_apply, ofComplex_apply_of_im_pos hz, ofComplex_apply_of_im_pos hz']
    have ht := congrFun h ⟨z, hz⟩
    rw [slash_upper] at ht
    convert ht using 2
    apply UpperHalfPlane.coe_injective
    simp [coe_vadd, add_comm]
  · have hn : z.im ≤ 0 := le_of_not_gt hz
    have hn' : (z + 1).im ≤ 0 := by simpa using hn
    simp [ofComplex_apply_of_im_nonpos hn, ofComplex_apply_of_im_nonpos hn']

private lemma infinity_cusp : IsCusp (OnePoint.infty : OnePoint ℝ) 𝒮ℒ :=
  isCusp_SL2Z_iff'.mpr ⟨1, by simp⟩

private lemma q_shift (r m : ℕ) (z : ℍ) :
    Periodic.qParam 1 ((r / 5 : ℝ) +ᵥ z : ℍ) ^ (5*m) =
      Periodic.qParam 1 (z : ℂ) ^ (5*m) := by
  simp only [Periodic.qParam, coe_vadd, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_ofNat, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul, Nat.cast_mul,
    Nat.cast_ofNat]
  rw [show (5 * (m : ℂ)) * (2 * ↑Real.pi * Complex.I * ((r : ℂ) / 5 + z)) =
    ↑(m*r) * (2 * ↑Real.pi * Complex.I) + (5 * (m : ℂ)) * (2 * ↑Real.pi * Complex.I * z) by
      push_cast
      ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

private lemma shift_from_support {f : ℍ → ℂ} (hf : mf f)
    (hs : ∀ n : ℕ, ¬ 5 ∣ n → (qExpansion 1 f).coeff n = 0) (r : ℕ) :
    f ∣[(4 : ℤ)] upperRightHom (r / 5 : ℝ) = f := by
  have hb : IsBoundedAtImInfty f :=
    OnePoint.isBoundedAt_infty_iff.mp (hf.2.1 _ infinity_cusp)
  ext z
  rw [slash_upper]
  have hsum := UpperHalfPlane.hasSum_qExpansion one_pos (periodic_one hf) hf.1 hb z
  have hsum' := UpperHalfPlane.hasSum_qExpansion one_pos (periodic_one hf) hf.1 hb
    ((r / 5 : ℝ) +ᵥ z)
  rw [← hsum.tsum_eq, ← hsum'.tsum_eq]
  congr 1
  funext n
  by_cases hn : 5 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [q_shift]
  · simp [hs n hn]

/-- A form with Fourier support in the multiples of five is invariant under
translation by one fifth. The resulting transformations force it to vanish. -/
private lemma short_period_zero {f : ℍ → ℂ} (hf : mf f)
    (hs : ∀ n : ℕ, ¬ 5 ∣ n → (qExpansion 1 f).coeff n = 0) : f = 0 := by
  have hl : lower ∈ Gamma0 5 := by rw [Gamma0_mem]; decide
  have hg : gamma ∈ Gamma0 5 := by rw [Gamma0_mem]; decide
  have hχl : character {5} (lower.val 1 1) = 1 := by rw [char_single]; decide
  have hχg : character {5} (gamma.val 1 1) = -1 := by rw [char_single]; decide
  have h1 := hf.2.2 lower hl
  have h2 := hf.2.2 gamma hg
  rw [hχl, Int.cast_one, one_smul] at h1
  rw [hχg, Int.cast_neg, Int.cast_one, neg_one_smul] at h2
  change f ∣[(4 : ℤ)] mapGL ℝ lower = f at h1
  change f ∣[(4 : ℤ)] mapGL ℝ gamma = -f at h2
  have hmul : mapGL ℝ gamma =
      upperRightHom (2/5 : ℝ) * mapGL ℝ lower * upperRightHom (1/5 : ℝ) := by
    apply GeneralLinearGroup.ext
    intro i j
    simp only [GeneralLinearGroup.coe_mul, mapGL_coe_matrix]
    change ((!![3, 1; 5, 2] : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℝ)) i j =
      ((!![1, 2/5; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) *
        (!![1, 0; 5, 1] : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℝ) *
        (!![1, 1/5; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)) i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num
  rw [hmul, SlashAction.slash_mul, SlashAction.slash_mul,
    show f ∣[(4 : ℤ)] upperRightHom (2/5 : ℝ) = f by
      simpa using shift_from_support hf hs 2, h1,
    show f ∣[(4 : ℤ)] upperRightHom (1/5 : ℝ) = f by
      simpa using shift_from_support hf hs 1] at h2
  ext z
  have hz : f z = -(f z) := congrFun h2 z
  change f z = 0
  linear_combination hz / 2

private lemma nonzero_char {n : ℕ} (hn : ¬ 5 ∣ n) :
    localChar 5 (n : ℤ) = 1 ∨ localChar 5 (n : ℤ) = -1 := by
  rw [char_five]
  have hz : ((n : ℤ) : ZMod 5) ≠ 0 := by
    simpa [ZMod.natCast_eq_zero_iff] using hn
  simp only [char_cases, if_neg hz]
  split_ifs <;> simp

private lemma apply_main
    (h : type_of% @OMA.S_mo_56242.main) {f : ℍ → ℂ} (hf : mf f)
    (g : GL (Fin 2) ℚ) (hg : IsRepresentative 5 5 g)
    (d : ℤ) (hd : d = 1 ∨ d = -1)
    (he : atkinSlash 4 5 g f = (d : ℂ) • f) :
    ∀ n : ℕ, localChar 5 (n : ℤ) = -d → (qExpansion 1 f).coeff n = 0 := by
  have hr : ∀ P ∈ ({5} : Finset ℤ), IsRepresentative 5 P.natAbs ((fun _ => g) P) := by
    simpa using hg
  have hd' : ∀ P ∈ ({5} : Finset ℤ), (fun _ => d) P = 1 ∨ (fun _ => d) P = -1 :=
    fun _ _ => hd
  have he' : ∀ P ∈ ({5} : Finset ℤ), atkinSlash 4 P.natAbs g f = (d : ℂ) • f := by
    simpa using he
  exact (h 5 {5} factor_five 4 (fun _ => g) hr (fun _ => d) hd' f hf).mp he' 5 (by simp)

/-- The two representatives differ by a matrix of character minus one.
The proposed eigenspace formula would force both sign conditions on the same form. -/
private lemma false_of_main (h : type_of% @OMA.S_mo_56242.main) : False := by
  obtain ⟨f, d, hf, hne, hd, he⟩ := exists_eigen
  have hd' : -d = 1 ∨ -d = -1 := by rcases hd with rfl | rfl <;> decide
  have he' : atkinSlash 4 5 (mapGL ℚ gamma * fricke) f = ((-d : ℤ) : ℂ) • f := by
    rw [second_action hf, he, Int.cast_neg]
    exact (_root_.neg_smul _ _).symm
  have hs := apply_main h hf fricke fricke_rep d hd he
  have hs' := apply_main h hf (mapGL ℚ gamma * fricke) second_rep (-d) hd' he'
  apply hne (short_period_zero hf ?_)
  intro n hn
  have hn' := nonzero_char hn
  rcases hd with rfl | rfl <;> rcases hn' with hc | hc
  · exact hs' n (by simpa using hc)
  · exact hs n (by simpa using hc)
  · exact hs n (by simpa using hc)
  · exact hs' n (by simpa using hc)

end

end OMA.P_mo_56242

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_56242.main) :=
  OMA.P_mo_56242.false_of_main
