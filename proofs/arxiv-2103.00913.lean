import OMAStatements.S_arxiv_2103_00913
import Mathlib

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology

namespace ConvexClt

noncomputable def density (x : ℝ) : ℝ := (3 / 2) * ((1 + |x|) ^ 4)⁻¹

noncomputable def badLaw : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (density x))

theorem density_nonneg (x : ℝ) : 0 ≤ density x := by unfold density; positivity

theorem density_continuous : Continuous density := by
  unfold density
  exact continuous_const.mul
    ((continuous_const.add continuous_abs).pow 4 |>.inv₀ fun x => by change (1 + |x|) ^ 4 ≠ 0; positivity)

theorem translated_pow (j : ℝ) (hj : j < -1) :
    IntegrableOn (fun x : ℝ => (x + 1) ^ j) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), (x + 1) ^ j) = -1 / (j + 1) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.addRight (1 : ℝ)).toMeasurableEquiv
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume 1
  have hs : e ⁻¹' Ioi (1 : ℝ) = Ioi 0 := by ext x; change x + 1 > 1 ↔ x > 0; constructor <;> intro h <;> linarith
  constructor
  · change IntegrableOn ((fun x : ℝ => x ^ j) ∘ e) (Ioi 0)
    rw [← hs, he.integrableOn_comp_preimage e.measurableEmbedding]
    exact integrableOn_Ioi_rpow_of_lt hj zero_lt_one
  · change (∫ x in Ioi (0 : ℝ), (fun y : ℝ => y ^ j) (e x)) = _
    calc
      _ = ∫ x in Ioi (1 : ℝ), x ^ j := by
        simpa only [hs] using he.setIntegral_preimage_emb e.measurableEmbedding
          (fun x : ℝ => x ^ j) (Ioi 1)
      _ = _ := by simpa using integral_Ioi_rpow_of_lt hj (c := 1) zero_lt_one

theorem first_piece :
    IntegrableOn (fun x : ℝ => (3 / 2) * ((1 + x) ^ 4)⁻¹) (Ioi 0) ∧
      (∫ x in Ioi (0 : ℝ), (3 / 2) * ((1 + x) ^ 4)⁻¹) = (1 / 2 : ℝ) := by
  have h := translated_pow (-4) (by norm_num)
  have heq : (fun x : ℝ => (3 / 2) * ((1 + x) ^ 4)⁻¹) =
      fun x : ℝ => (3 / 2) * (x + 1) ^ (-4 : ℝ) := by
    ext x
    rw [show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
      zpow_ofNat, add_comm]
  rw [heq]
  exact ⟨h.1.const_mul _, by rw [integral_const_mul, h.2]; norm_num⟩

theorem integral_density : ∫ x, density x = 1 := by
  change (∫ x : ℝ, (fun y : ℝ => (3 / 2) * ((1 + y) ^ 4)⁻¹) |x|) = _
  rw [integral_comp_abs (f := fun y : ℝ => (3 / 2) * ((1 + y) ^ 4)⁻¹), first_piece.2]
  norm_num

theorem integrable_density : Integrable density := by
  by_contra h
  have hp := integral_density
  rw [integral_undef h] at hp
  norm_num at hp

theorem badLaw_probability : IsProbabilityMeasure badLaw := by
  constructor
  rw [badLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal integrable_density
      (ae_of_all _ density_nonneg), integral_density, ENNReal.ofReal_one]

theorem second_piece :
    (∫ x in Ioi (0 : ℝ), (3 / 2) * ((1 + x) ^ 4)⁻¹ * x ^ 2) = (1 / 2 : ℝ) := by
  have h₂ := translated_pow (-2) (by norm_num)
  have h₃ := translated_pow (-3) (by norm_num)
  have h₄ := translated_pow (-4) (by norm_num)
  calc
    _ = ∫ x in Ioi (0 : ℝ), (3 / 2) *
        ((x + 1) ^ (-2 : ℝ) - 2 * (x + 1) ^ (-3 : ℝ) +
          (x + 1) ^ (-4 : ℝ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx' : 0 < x := hx
      dsimp only
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num,
        show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num,
        show (-4 : ℝ) = ((-4 : ℤ) : ℝ) by norm_num,
        Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast]
      simp only [zpow_neg, zpow_ofNat]
      have h : x + 1 ≠ 0 := by positivity
      rw [add_comm (1 : ℝ) x]
      field_simp
      ring
    _ = _ := by
      rw [integral_const_mul]
      have ha := integral_add (h₂.1.sub (h₃.1.const_mul 2)) h₄.1
      have hb := integral_sub h₂.1 (h₃.1.const_mul 2)
      change (∫ x in Ioi (0 : ℝ), (x + 1) ^ (-2 : ℝ) - 2 * (x + 1) ^ (-3 : ℝ) +
        (x + 1) ^ (-4 : ℝ)) = _ at ha
      change (∫ x in Ioi (0 : ℝ), (x + 1) ^ (-2 : ℝ) - 2 * (x + 1) ^ (-3 : ℝ)) = _ at hb
      simp only [Pi.sub_apply] at ha
      rw [ha, hb, integral_const_mul, h₂.2, h₃.2, h₄.2]
      norm_num

theorem density_moment (g : ℝ → ℝ) :
    (∫ x, g x ∂badLaw) = ∫ x, density x * g x := by
  rw [badLaw, integral_withDensity_eq_integral_toReal_smul]
  · simp [ENNReal.toReal_ofReal, density_nonneg, smul_eq_mul]
  · exact density_continuous.measurable.ennreal_ofReal
  · exact ae_of_all _ (by simp)

theorem moment_two : ∫ x, x ^ 2 ∂badLaw = (1 : ℝ) := by
  rw [density_moment]
  calc
    _ = ∫ x : ℝ, (fun y : ℝ => (3 / 2) * ((1 + y) ^ 4)⁻¹ * y ^ 2) |x| := by
      simp [density, sq_abs]
    _ = _ := by rw [integral_comp_abs (f := fun y : ℝ => (3 / 2) * ((1 + y) ^ 4)⁻¹ * y ^ 2), second_piece]; norm_num

theorem integrable_two : Integrable (fun x : ℝ => x ^ 2) badLaw := by
  by_contra h
  have hp := moment_two
  rw [integral_undef h] at hp
  norm_num at hp

theorem integrable_one : Integrable (fun x : ℝ => x) badLaw := by
  let _ := badLaw_probability
  apply ((integrable_const (1 : ℝ)).add integrable_two).mono' (by fun_prop)
  filter_upwards [] with x
  rw [Real.norm_eq_abs]
  change |x| ≤ 1 + x ^ 2
  rw [← sq_abs x]
  nlinarith [sq_nonneg (|x| - 1)]

theorem moment_one : ∫ x, x ∂badLaw = (0 : ℝ) := by
  rw [density_moment]
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    (fun x : ℝ => density x * x)
  change (∫ x : ℝ, density (-x) * (-x)) = _ at h
  have heq : (fun x : ℝ => density (-x) * (-x)) = fun x => -(density x * x) := by
    ext x; simp [density]
  rw [heq, integral_neg] at h
  linarith

theorem quartic_infinite : (∫⁻ x, ENNReal.ofReal (x ^ 4) ∂badLaw) = ⊤ := by
  rw [badLaw, lintegral_withDensity_eq_lintegral_mul]
  · apply top_unique
    calc
      ⊤ = ∫⁻ x : ℝ, Set.indicator (Ioi (1 : ℝ)) (fun _ => ENNReal.ofReal (3/32)) x := by
        rw [lintegral_indicator measurableSet_Ioi, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioi,
          ENNReal.mul_top (by positivity)]
      _ ≤ _ := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ Ioi (1 : ℝ)
        · rw [Set.indicator_of_mem hx]
          change ENNReal.ofReal (3 / 32) ≤ ENNReal.ofReal (density x) * ENNReal.ofReal (x ^ 4)
          rw [← ENNReal.ofReal_mul (density_nonneg x)]
          apply ENNReal.ofReal_le_ofReal
          have hx' : 1 < x := hx
          rw [density, abs_of_pos (by linarith : 0 < x), ← div_eq_mul_inv,
            div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
          have hh : (1 + x) ^ 4 ≤ (2 * x) ^ 4 := by
            gcongr
            linarith
          nlinarith
        · simp [Set.indicator_of_notMem hx]
  · exact density_continuous.measurable.ennreal_ofReal
  · fun_prop

end ConvexClt
namespace ConvexClt

open OMA.S_arxiv_2103_00913

noncomputable def rho (x : ℝ) : ℝ := (2 / 3 : ℝ) ^ (4⁻¹ : ℝ) * (|x| + 1)

theorem rho_positive (x : ℝ) : 0 < rho x := by
  unfold rho
  positivity

theorem rho_continuous : Continuous rho := by
  unfold rho
  fun_prop

theorem rho_convex : ConvexOn ℝ Set.univ rho := by
  unfold rho
  change ConvexOn ℝ Set.univ ((2 / 3 : ℝ) ^ (4⁻¹ : ℝ) • fun x : ℝ => |x| + 1)
  apply ConvexOn.smul (by positivity)
  apply ConvexOn.add_const
  have heq : (abs : ℝ → ℝ) = norm := funext fun x => (Real.norm_eq_abs x).symm
  rw [heq]
  exact convexOn_univ_norm

theorem density_rho (x : ℝ) : rho x ^ (-4 : ℝ) = density x := by
  unfold rho density
  rw [Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0),
    Real.rpow_one, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    mul_inv, add_comm |x| 1]
  norm_num

theorem bad_iso : IsIsotropic badLaw := by
  refine ⟨badLaw_probability, integrable_one, moment_one, ?_⟩
  intro u v
  have h (x : ℝ) : inner ℝ u x * inner ℝ v x = (u*v) * x^2 := by
    simp
    ring
  simp_rw [h]
  constructor
  · exact integrable_two.const_mul _
  · rw [integral_const_mul, moment_two]
    simp [mul_comm]

theorem law_one (μ : Measure ℝ) [IsProbabilityMeasure μ] : normalizedSumLaw μ 1 = μ := by
  unfold normalizedSumLaw
  have h : (fun x : Fin 1 → ℝ => (Real.sqrt (1 : ℝ))⁻¹ • ∑ i, x i) =
      fun x : Fin 1 → ℝ => x 0 := by
    funext x
    simp
  simp only [Nat.cast_one, h]
  exact (measurePreserving_eval (fun _ : Fin 1 => μ) 0).map_eq

end ConvexClt

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace ConvexClt

private theorem cost_integrand (x : ℝ) :
    ENNReal.ofReal (‖x‖ ^ (4 : ℝ)) = ‖x‖ₑ ^ (4 : ℕ) := by
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast,
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem quartic_integrand (x : ℝ) :
    ENNReal.ofReal (x ^ 4) = ‖x‖ₑ ^ (4 : ℕ) := by
  rw [← enorm_pow, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

theorem infinite_quartic_transport (μ ν : Measure ℝ)
    (hμ : (∫⁻ x, ENNReal.ofReal (x ^ 4) ∂μ) = ⊤)
    (hν : MemLp id 4 ν) :
    sInf {v | ∃ π : Measure (ℝ × ℝ),
      π.map Prod.fst = μ ∧ π.map Prod.snd = ν ∧
      v = ∫⁻ z, ENNReal.ofReal (‖z.1 - z.2‖ ^ (4 : ℝ)) ∂π} = ⊤ := by
  apply top_unique
  apply le_sInf
  rintro _ ⟨π, hf, hs, rfl⟩
  by_contra! h
  have exp_four : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by norm_num
  have sub_lp : MemLp (fun z : ℝ × ℝ => z.1 - z.2) 4 π := by
    refine ⟨(continuous_fst.sub continuous_snd).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
    simpa only [exp_four, ENNReal.rpow_natCast, cost_integrand] using h
  rw [← hs] at hν
  have snd_lp : MemLp (fun z : ℝ × ℝ => z.2) 4 π :=
    (memLp_map_measure_iff (g := id) (by fun_prop) measurable_snd.aemeasurable).mp hν
  have fst_lp : MemLp (fun z : ℝ × ℝ => z.1) 4 π := by
    have ha := sub_lp.add snd_lp
    change MemLp (fun z : ℝ × ℝ => z.1 - z.2 + z.2) 4 π at ha
    simpa only [sub_add_cancel] using ha
  have first : MemLp id 4 μ := by
    rw [← hf]
    exact (memLp_map_measure_iff (g := id) (by fun_prop) measurable_fst.aemeasurable).mpr fst_lp
  have finite := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num : (4 : ℝ≥0∞) ≠ 0)
    (by norm_num : (4 : ℝ≥0∞) ≠ ⊤) first.2
  simp only [quartic_integrand] at hμ
  simpa only [id_eq, exp_four, ENNReal.rpow_natCast, hμ, lt_self_iff_false] using finite

theorem normalized_first_law (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (Measure.pi (fun _ : Fin 1 => μ)).map
      (fun x => (Real.sqrt (1 : ℝ))⁻¹ • ∑ i : Fin 1, x i) = μ := by
  simpa [Function.eval, Fin.sum_univ_one] using
    (Measure.pi_map_eval (fun _ : Fin 1 => μ) (0 : Fin 1))

end ConvexClt
open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2103_00913.main) := by
  intro h
  open OMA.S_arxiv_2103_00913 ConvexClt in
  have h' := h ℝ (by simp) (4 : ℝ) rho (by norm_num) rho_continuous rho_convex rho_positive
  have hr : ((volume : Measure ℝ).withDensity
      (fun x => ENNReal.ofReal (ConvexClt.rho x ^ (-4 : ℝ)))) = ConvexClt.badLaw := by
    simp only [ConvexClt.density_rho, ConvexClt.badLaw]
  rw [hr] at h'
  obtain ⟨C, -, hC⟩ := h' ConvexClt.bad_iso 4 (by norm_num)
  have hc := hC 1 (by decide)
  let _ := ConvexClt.badLaw_probability
  rw [ConvexClt.law_one,
    OMA.S_arxiv_2103_00913.wassersteinCost,
    ConvexClt.infinite_quartic_transport _ _ ConvexClt.quartic_infinite
      (IsGaussian.memLp_id (stdGaussian ℝ) 4 (by norm_num))] at hc
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hc)
