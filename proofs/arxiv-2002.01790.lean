import OMAStatements.S_arxiv_2002_01790
import Mathlib

namespace OMA.P_arxiv_2002_01790

open MeasureTheory ProbabilityTheory

lemma half_moment :
    ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(t ^ 2) / 2) = 1 := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 1) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have e : ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-(t ^ 2) / 2) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (1 : ℝ) * Real.exp (-(1 / 2) * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    simp only [Real.rpow_one, Real.rpow_two]
    congr 2
    ring
  rw [e, h]
  norm_num

lemma abs_moment :
    ∫ x, |x| ∂(gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) =
      fun x => (fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (t * Real.exp (-(t ^ 2) / 2))) |x| := by
    funext x
    simp only [gaussianPDFReal, smul_eq_mul, sq_abs, sub_zero, NNReal.coe_one, mul_one]
    ring
  rw [e, integral_comp_abs (f := fun t : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (t * Real.exp (-(t ^ 2) / 2))), integral_const_mul, half_moment]
  have h2 : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul (by norm_num) _
  have h3 : Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi :=
    Real.sqrt_div' _ Real.pi_pos.le
  have h4 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h5 : 0 < Real.sqrt 2 := by positivity
  have h6 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  rw [h2, h3]
  field_simp
  nlinarith [h4]

lemma pi_unique_integral {ι : Type} [Unique ι] (f : ℝ → ℝ) :
    ∫ g, f (g default) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∫ x, f x ∂(gaussianReal 0 1) :=
  (measurePreserving_funUnique (gaussianReal 0 1) ι).integral_comp' (g := f)

theorem solution_main : type_of% @OMA.S_arxiv_2002_01790.main := by
  intro F _ _ _ K hK
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  set u : F := ‖v‖⁻¹ • v with hu
  have hu1 : ‖u‖ = 1 := norm_smul_inv_norm hv
  have h := hK 1 (fun _ _ => u)
  have hL : ∫ g, ‖∑ i, ∑ j, g (i, j) • (fun _ _ => u : Fin 1 → Fin 1 → F) i j‖
      ∂(Measure.pi fun _ : Fin 1 × Fin 1 => gaussianReal 0 1) = Real.sqrt (2 / Real.pi) := by
    let _ : Unique (Fin 1 × Fin 1) :=
      { default := (0, 0), uniq := fun x => Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _) }
    have := pi_unique_integral (ι := Fin 1 × Fin 1) (fun x => |x|)
    rw [← abs_moment, ← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp [norm_smul, hu1]
    rfl
  have hR : ∫ p, ‖∑ i, ∑ j, (p.1 i * p.2 j) • (fun _ _ => u : Fin 1 → Fin 1 → F) i j‖
      ∂((Measure.pi fun _ : Fin 1 => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)) =
      Real.sqrt (2 / Real.pi) * Real.sqrt (2 / Real.pi) := by
    have := pi_unique_integral (ι := Fin 1) (fun x => |x|)
    rw [← abs_moment, ← this]
    rw [← integral_prod_mul (fun q : Fin 1 → ℝ => |q default|) (fun q : Fin 1 → ℝ => |q default|)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp [norm_smul, hu1]
  rw [hL, hR] at h
  have hm : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hk : 1 ≤ K * Real.sqrt (2 / Real.pi) := by
    have : Real.sqrt (2 / Real.pi) * 1 ≤ Real.sqrt (2 / Real.pi) * (K * Real.sqrt (2 / Real.pi)) := by
      nlinarith
    exact le_of_mul_le_mul_left this hm
  have hinv : Real.sqrt (Real.pi / 2) = (Real.sqrt (2 / Real.pi))⁻¹ := by
    rw [← Real.sqrt_inv, inv_div]
  constructor
  · rw [hinv, inv_le_iff_one_le_mul₀' hm]
    linarith
  · rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_three]

end OMA.P_arxiv_2002_01790

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_01790.main :=
  OMA.P_arxiv_2002_01790.solution_main
