import OMAStatements.S_mo_133780

open OMA.S_mo_133780
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace OMA.P_mo_133780

lemma density {J : Type*} [Fintype J] (v : J → ℝ≥0) (hv : ∀ j, v j ≠ 0) :
    Measure.pi (fun j => gaussianReal 0 (v j)) =
      (volume : Measure (J → ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ j, gaussianPDFReal 0 (v j) (x j))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  let f : (J → ℝ) → ℝ := fun x => ∏ j, gaussianPDFReal 0 (v j) (x j)
  have hf : Integrable f (volume : Measure (J → ℝ)) := by
    exact Integrable.fintype_prod (fun j => integrable_gaussianPDFReal 0 (v j))
  have hn : ∀ x, 0 ≤ f x := fun x => Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _
  change (∫⁻ x in univ.pi s, ENNReal.ofReal (f x)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hf.restrict (ae_of_all _ hn)]
  simp_rw [gaussianReal_apply_eq_integral 0 (hv _)]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => integral_nonneg (gaussianPDFReal_nonneg 0 (v j)))]
  congr 1
  unfold f
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

lemma linear_law {J : Type*} [Fintype J] (v : J → ℝ≥0) (a : J → ℝ) :
    (Measure.pi (fun j => gaussianReal 0 (v j))).map (fun x => ∑ j, a j * x j) =
      gaussianReal 0 (Real.toNNReal (∑ j, a j ^ 2 * (v j : ℝ))) := by
  classical
  let P := Measure.pi (fun j => gaussianReal 0 (v j))
  let L : (J → ℝ) → ℝ := fun x => ∑ j, a j * x j
  have hL : Measurable L := by unfold L; fun_prop
  letI : IsFiniteMeasure (P.map L) := P.isFiniteMeasure_map L
  change P.map L = _
  apply Measure.ext_of_charFun
  funext u
  rw [charFun_apply_real, integral_map hL.aemeasurable (by fun_prop)]
  have he : (fun x => Complex.exp ((u : ℂ) * (L x : ℂ) * Complex.I)) =
      fun x => ∏ j, Complex.exp (((u * a j : ℝ) : ℂ) * (x j : ℂ) * Complex.I) := by
    funext x
    rw [← Complex.exp_sum]
    congr 1
    simp only [L, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he]
  unfold P
  rw [integral_fintype_prod_eq_prod (fun j : J => fun x : ℝ => Complex.exp (((u * a j : ℝ) : ℂ) * (x : ℂ) * Complex.I))]
  simp_rw [← charFun_apply_real, charFun_gaussianReal, ← Complex.exp_sum]
  congr 1
  have hn : 0 ≤ ∑ j, a j ^ 2 * (v j : ℝ) := Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (NNReal.zero_le_coe)
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Real.coe_toNNReal _ hn,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow]
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  ring

end OMA.P_mo_133780

open OMA.P_mo_133780

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_133780.main := by
  classical
  intro n i v hv a t
  let J := {j : Fin n // j ≠ i}
  let p : (J → ℝ) → ℝ := fun x => ∏ j : J, gaussianPDFReal 0 (v j) (x j)
  let L : (J → ℝ) → ℝ := fun x => ∑ j : J, a j * x j
  let S := L ⁻¹' Ioi (-(a i * t))
  let P := Measure.pi (fun j : J => gaussianReal 0 (v j))
  have hp (x : J → ℝ) :
      (∏ j : Fin n, gaussianPDFReal 0 (v j) (if h : j = i then t else x ⟨j,h⟩)) =
        gaussianPDFReal 0 (v i) t * p x := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [dif_pos rfl]
    rw [Finset.prod_subtype _ (by simp : ∀ j : Fin n, j ∈ Finset.univ.erase i ↔ j ≠ i)]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    simp [j.property, p]
  have hl (x : J → ℝ) :
      (∑ j : Fin n, a j * (if h : j = i then t else x ⟨j,h⟩)) = a i * t + L x := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [dif_pos rfl]
    rw [Finset.sum_subtype _ (by simp : ∀ j : Fin n, j ∈ Finset.univ.erase i ↔ j ≠ i)]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp [j.property, L]
  have hL : Measurable L := by unfold L; fun_prop
  have hS : MeasurableSet S := hL measurableSet_Ioi
  have he : (fun x : J → ℝ => (∏ j : Fin n, gaussianPDFReal 0 (v j)
          (if h : j = i then t else x ⟨j,h⟩)) *
        (if 0 < ∑ j : Fin n, a j * (if h : j = i then t else x ⟨j,h⟩) then (1 : ℝ) else 0)) =
      fun x => gaussianPDFReal 0 (v i) t * (p x * S.indicator (1 : (J → ℝ) → ℝ) x) := by
    funext x
    rw [hp, hl, mul_assoc]
    have h : 0 < a i * t + L x ↔ x ∈ S := by
      change 0 < a i * t + L x ↔ -(a i * t) < L x
      constructor <;> intro h <;> linarith only [h]
    simp [h, Set.indicator]
  rw [he, integral_const_mul]
  have hd : P = (volume : Measure (J → ℝ)).withDensity (fun x => ENNReal.ofReal (p x)) :=
    density (fun j : J => v j) (fun j => hv j)
  have hm : Measurable (fun x => ENNReal.ofReal (p x)) := by
    unfold p
    exact Measurable.ennreal_ofReal (Finset.measurable_prod _ fun j _ => (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply j))
  have hi : (∫ x, S.indicator (1 : (J → ℝ) → ℝ) x ∂P) =
      ∫ x, p x * S.indicator (1 : (J → ℝ) → ℝ) x := by
    rw [hd, integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => gaussianPDFReal_nonneg _ _ _), smul_eq_mul]
  rw [← hi, integral_indicator_one hS]
  have hmap : P.map L = gaussianReal 0 (Real.toNNReal (∑ j ∈ Finset.univ.erase i, a j ^ 2 * (v j : ℝ))) := by
    rw [Finset.sum_subtype _ (by simp : ∀ j : Fin n, j ∈ Finset.univ.erase i ↔ j ≠ i)]
    exact linear_law (fun j : J => v j) (fun j : J => a j)
  rw [← hmap, measureReal_def, measureReal_def, Measure.map_apply hL measurableSet_Ioi]
