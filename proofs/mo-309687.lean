import OMAStatements.S_mo_309687

open OMA.S_mo_309687
open MeasureTheory

namespace OMA.P_mo_309687

lemma log_cont : Continuous logarithm := by
  have h1 : Continuous (fun z : Torus => (z.1 : ℂ)) :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous (fun z : Torus => (z.2 : ℂ)) :=
    continuous_subtype_val.comp continuous_snd
  have hw : Continuous witness :=
    continuous_const.add (continuous_const.mul (h1.add h2))
  apply hw.norm.log
  intro z hz
  have h := norm_eq_zero.mp hz
  change (3 : ℂ) + Complex.I * ((z.1 : ℂ) + (z.2 : ℂ)) = 0 at h
  have h' : Complex.I * ((z.1 : ℂ) + (z.2 : ℂ)) = -(3 : ℂ) := by
    linear_combination h
  have hn := congrArg norm h'
  rw [norm_mul, Complex.norm_I, one_mul, norm_neg, Complex.norm_ofNat] at hn
  have hb := norm_add_le (z.1 : ℂ) (z.2 : ℂ)
  rw [Circle.norm_coe, Circle.norm_coe] at hb
  linarith

end OMA.P_mo_309687

open OMA.P_mo_309687

theorem OMA.solution : type_of% @OMA.S_mo_309687.main := by
  let g : Torus → ℝ := fun z => max (logarithm z) (logarithm z⁻¹)
  have hg : Continuous g := log_cont.max (log_cont.comp continuous_inv)
  have hi : Integrable logarithm torusHaar :=
    log_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable g torusHaar :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let i : Circle := ⟨Complex.I, by
    exact mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  let z : Torus := (i,i)
  have ha : witness z = 1 := by
    change (3 : ℂ) + Complex.I * (Complex.I + Complex.I) = 1
    rw [mul_add, Complex.I_mul_I]
    norm_num
  have hb : witness z⁻¹ = 5 := by
    change (3 : ℂ) + Complex.I * ((i⁻¹ : Circle) + ((i⁻¹ : Circle) : ℂ)) = 5
    rw [Circle.coe_inv]
    change (3 : ℂ) + Complex.I * (Complex.I⁻¹ + Complex.I⁻¹) = 5
    rw [Complex.inv_I]
    simp only [mul_add, mul_neg, Complex.I_mul_I, neg_neg]
    norm_num
  have hlt : logarithm z < logarithm z⁻¹ := by
    unfold logarithm
    rw [ha, hb, norm_one, Complex.norm_ofNat]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hp : 0 < ∫ x, (g x - logarithm x) ∂torusHaar := by
    apply integral_pos_of_integrable_nonneg_nonzero (hg.sub log_cont) (hgi.sub hi)
    · intro x
      exact sub_nonneg.mpr (le_max_left _ _)
    · exact ne_of_gt (sub_pos.mpr (hlt.trans_le (le_max_right _ _)))
  refine ⟨(∫ x, (g x - logarithm x) ∂torusHaar), hp, ?_⟩
  intro N₁ N₂ P hdeg hinv hP
  have hPi : Integrable P torusHaar :=
    P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : (∫ x, g x ∂torusHaar) ≤ ∫ x, P x ∂torusHaar := by
    apply integral_mono hgi hPi
    intro x
    apply max_le (hP x)
    rw [← hinv x]
    exact hP x⁻¹
  rw [integral_sub hgi hi]
  linarith
