import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R3
import Mathlib

-- Credit: @lettucrisp (Mellin transform and kernel decay lemmas from WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H1.R2.H3 and .H2).

/-! The squared-weight partial-sum bound controls the theta series by summation by parts. -/

open MeasureTheory Set Filter Topology

namespace OMA.KernelW

/-- The real one-dimensional factor `e^{σx} exp(-e^x)`. -/
noncomputable def gr (σ : ℝ) (x : ℝ) : ℝ := Real.exp (σ * x) * Real.exp (-Real.exp x)

/-- The complex one-dimensional factor `e^{sx} exp(-e^x)`. -/
noncomputable def gc (s : ℂ) (x : ℝ) : ℂ := Complex.exp (s * x) * (Real.exp (-Real.exp x) : ℂ)

lemma cpow_exp_eq (x : ℝ) (s : ℂ) :
    ((Real.exp x : ℝ) : ℂ) ^ (s - 1) * (Real.exp x : ℂ) = Complex.exp (s * x) := by
  have hne : ((Real.exp x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  ring

lemma gc_eq (s : ℂ) (x : ℝ) :
    |Real.exp x| • (((Real.exp (-(Real.exp x)) : ℝ) : ℂ) * ((Real.exp x : ℝ) : ℂ) ^ (s - 1)) =
      gc s x := by
  rw [abs_of_pos (Real.exp_pos x), Complex.real_smul, gc]
  rw [show ((Real.exp x : ℝ) : ℂ) * (((Real.exp (-(Real.exp x)) : ℝ) : ℂ) *
      ((Real.exp x : ℝ) : ℂ) ^ (s - 1)) = (((Real.exp x : ℝ) : ℂ) ^ (s - 1) *
      (Real.exp x : ℂ)) * ((Real.exp (-(Real.exp x)) : ℝ) : ℂ) by ring, cpow_exp_eq]

lemma gc_integrable_and_integral (s : ℂ) (hs : 0 < s.re) :
    Integrable (gc s) ∧ ∫ x, gc s x = Complex.Gamma s := by
  have himg : Real.exp '' univ = Ioi 0 := by rw [image_univ, Real.range_exp]
  have hd : ∀ x ∈ (univ : Set ℝ), HasDerivWithinAt Real.exp (Real.exp x) univ x :=
    fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt
  have hinj : InjOn Real.exp univ := Real.exp_injective.injOn
  let G : ℝ → ℂ := fun v => ((Real.exp (-v) : ℝ) : ℂ) * (v : ℂ) ^ (s - 1)
  have hG := Complex.GammaIntegral_convergent hs
  constructor
  · have := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ hd hinj G).mp
      (by rw [himg]; exact hG)
    rw [integrableOn_univ] at this
    exact this.congr (ae_of_all _ (fun x => gc_eq s x))
  · have := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hd hinj G
    rw [himg, setIntegral_univ] at this
    rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral]
    rw [this]
    exact (integral_congr_ae (ae_of_all _ (fun x => gc_eq s x))).symm

lemma norm_gc (σ : ℝ) (x : ℝ) : ‖gc σ x‖ = gr σ x := by
  rw [gc, gr, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  simp

lemma gr_integrable (σ : ℝ) (hσ : 0 < σ) : Integrable (gr σ) := by
  have h := (gc_integrable_and_integral σ (by simpa using hσ)).1.norm
  exact h.congr (ae_of_all _ (fun x => norm_gc σ x))

noncomputable def K {n : ℕ} (t : ℝ) (u : Fin n → ℝ) : ℝ :=
  Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))

lemma K_pos {n : ℕ} (t : ℝ) (u : Fin n → ℝ) : 0 < K t u := Real.exp_pos _

lemma K_eq {n : ℕ} (t : ℝ) (u : Fin n → ℝ) :
    K t u = Real.exp (-(t * Real.exp (-(∑ i, u i)))) * ∏ i, Real.exp (-Real.exp (u i)) := by
  rw [K, neg_add, Real.exp_add, ← Real.exp_sum, Finset.sum_neg_distrib]


lemma K_continuous {n : ℕ} : Continuous (fun p : ℝ × (Fin n → ℝ) => K p.1 p.2) := by
  unfold K; fun_prop



lemma prod_gr_integrable (n : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    Integrable (fun u : Fin n → ℝ => ∏ i, gr σ (u i)) :=
  Integrable.fintype_prod (f := fun _ => gr σ) (fun _ => gr_integrable σ hσ)



lemma ofReal_exp_cpow (x : ℝ) (s : ℂ) : ((Real.exp x : ℝ) : ℂ) ^ s = Complex.exp (s * x) := by
  have hne : ((Real.exp x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos x).le, Real.log_exp]
  ring_nf

/-- The inner integral in `t`, complex version. -/
lemma inner_t {n : ℕ} (s : ℂ) (hs : 0 < s.re) (u : Fin n → ℝ) :
    ∫ t in Ioi (0:ℝ), (t : ℂ) ^ (s - 1) * (K t u : ℂ) = Complex.Gamma s * ∏ i, gc s (u i) := by
  have hr : 0 < Real.exp (-(∑ i, u i)) := Real.exp_pos _
  have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hr
  have hpt : ∀ t : ℝ, (t : ℂ) ^ (s - 1) * (K t u : ℂ) =
      ((t : ℂ) ^ (s - 1) * Complex.exp (-((Real.exp (-(∑ i, u i)) : ℝ) * (t : ℂ)))) *
        ((∏ i, Real.exp (-Real.exp (u i)) : ℝ) : ℂ) := by
    intro t
    rw [K_eq, Complex.ofReal_mul, Complex.ofReal_exp]
    push_cast
    ring_nf
  simp_rw [hpt]
  rw [integral_mul_const, h]
  have h1 : (1 / ((Real.exp (-(∑ i, u i)) : ℝ) : ℂ)) = ((Real.exp (∑ i, u i) : ℝ) : ℂ) := by
    rw [Real.exp_neg, Complex.ofReal_inv, one_div, inv_inv]
  rw [h1, ofReal_exp_cpow, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  simp only [gc, Finset.prod_mul_distrib]
  push_cast
  ring

/-- The inner integral in `t`, real version. -/
lemma inner_t_real {n : ℕ} (σ : ℝ) (hσ : 0 < σ) (u : Fin n → ℝ) :
    ∫ t in Ioi (0:ℝ), t ^ (σ - 1) * K t u = Real.Gamma σ * ∏ i, gr σ (u i) := by
  have hr : 0 < Real.exp (-(∑ i, u i)) := Real.exp_pos _
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hσ hr
  have hpt : ∀ t : ℝ, t ^ (σ - 1) * K t u =
      (t ^ (σ - 1) * Real.exp (-(Real.exp (-(∑ i, u i)) * t))) *
        ∏ i, Real.exp (-Real.exp (u i)) := by
    intro t
    rw [K_eq]
    ring_nf
  simp_rw [hpt]
  rw [integral_mul_const, h]
  have h1 : 1 / Real.exp (-(∑ i, u i)) = Real.exp (∑ i, u i) := by
    rw [Real.exp_neg, one_div, inv_inv]
  rw [h1, ← Real.exp_mul, Finset.sum_mul, Real.exp_sum]
  simp only [gr, Finset.prod_mul_distrib]
  rw [show (fun i => Real.exp (u i * σ)) = (fun i => Real.exp (σ * u i)) by
    funext i; ring_nf]
  ring

lemma inner_integrable {n : ℕ} (σ : ℝ) (hσ : 0 < σ) (u : Fin n → ℝ) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * K t u) (Ioi 0) := by
  have hr : 0 < Real.exp (-(∑ i, u i)) := Real.exp_pos _
  have h := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := σ - 1) (p := 1) (by linarith) one_pos
    hr).mul_const (∏ i, Real.exp (-Real.exp (u i)))
  refine IntegrableOn.congr_fun h (fun t _ => ?_) measurableSet_Ioi
  simp only [K_eq, Real.rpow_one, neg_mul]
  ring

lemma F_measurable {n : ℕ} (s : ℂ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => (p.1 : ℂ) ^ (s - 1) * (K p.1 p.2 : ℂ)) := by
  have h1 : Measurable (fun p : ℝ × (Fin n → ℝ) => (p.1 : ℂ) ^ (s - 1)) :=
    (Complex.measurable_ofReal.comp measurable_fst).pow_const _
  have h2 : Measurable (fun p : ℝ × (Fin n → ℝ) => (K p.1 p.2 : ℂ)) :=
    Complex.measurable_ofReal.comp K_continuous.measurable
  exact h1.mul h2

lemma norm_F {n : ℕ} (s : ℂ) (t : ℝ) (ht : 0 < t) (u : Fin n → ℝ) :
    ‖(t : ℂ) ^ (s - 1) * (K t u : ℂ)‖ = t ^ (s.re - 1) * K t u := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (K_pos t u)]
  simp

lemma F_integrable {n : ℕ} (s : ℂ) (hs : 0 < s.re) :
    Integrable (fun p : ℝ × (Fin n → ℝ) => (p.1 : ℂ) ^ (s - 1) * (K p.1 p.2 : ℂ))
      ((volume.restrict (Ioi 0)).prod volume) := by
  rw [integrable_prod_iff' (F_measurable s).aestronglyMeasurable]
  constructor
  · refine ae_of_all _ (fun u => ?_)
    refine (inner_integrable s.re hs u).mono'
      ((F_measurable s).comp measurable_prodMk_right).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ (fun t ht => ?_))
    rw [norm_F s t ht u]
  · have heq : (fun u : Fin n → ℝ => ∫ t in Ioi (0:ℝ), ‖(t : ℂ) ^ (s - 1) * (K t u : ℂ)‖) =
        fun u => Real.Gamma s.re * ∏ i, gr s.re (u i) := by
      funext u
      rw [← inner_t_real s.re hs u]
      exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => norm_F s t ht u)
    rw [heq]
    exact (prod_gr_integrable n s.re hs).const_mul _

lemma W_hasMellin (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    HasMellin (fun t : ℝ => ((∫ u : Fin n → ℝ, K t u : ℝ) : ℂ)) s (Complex.Gamma s ^ (n + 1)) := by
  have hF := F_integrable (n := n) s hs
  have hpt : ∀ t : ℝ, (t : ℂ) ^ (s - 1) • ((∫ u : Fin n → ℝ, K t u : ℝ) : ℂ) =
      ∫ u : Fin n → ℝ, (t : ℂ) ^ (s - 1) * (K t u : ℂ) := by
    intro t
    rw [smul_eq_mul, ← integral_complex_ofReal, integral_const_mul]
  refine ⟨?_, ?_⟩
  · show IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) • ((∫ u : Fin n → ℝ, K t u : ℝ) : ℂ)) (Ioi 0)
    simp_rw [hpt]
    exact hF.integral_prod_left
  · show ∫ t in Ioi (0:ℝ), (t : ℂ) ^ (s - 1) • ((∫ u : Fin n → ℝ, K t u : ℝ) : ℂ) = _
    simp_rw [hpt]
    rw [integral_integral_swap hF]
    simp_rw [inner_t s hs]
    rw [integral_const_mul, integral_fintype_prod_volume_eq_pow (gc s),
      (gc_integrable_and_integral s hs).2, Fintype.card_fin, pow_succ]
    ring

lemma exp_neg_le (σ y : ℝ) (hσ : 0 < σ) (hy : 0 < y) :
    Real.exp (-y) ≤ σ ^ σ * y ^ (-σ) := by
  have h1 : y / σ ≤ Real.exp (y / σ) := by
    have := Real.add_one_le_exp (y / σ); linarith
  have h2 : (y / σ) ^ σ ≤ Real.exp (y / σ) ^ σ :=
    Real.rpow_le_rpow (by positivity) h1 hσ.le
  rw [← Real.exp_mul, div_mul_cancel₀ y hσ.ne', Real.div_rpow hy.le hσ.le] at h2
  have hpos : 0 < y ^ σ / σ ^ σ := by positivity
  rw [Real.exp_neg, Real.rpow_neg hy.le]
  calc (Real.exp y)⁻¹ ≤ (y ^ σ / σ ^ σ)⁻¹ := inv_anti₀ hpos h2
    _ = σ ^ σ * (y ^ σ)⁻¹ := by rw [inv_div, div_eq_mul_inv]

lemma K_le {n : ℕ} (σ t : ℝ) (hσ : 0 < σ) (ht : 0 < t) (u : Fin n → ℝ) :
    K t u ≤ σ ^ σ * t ^ (-σ) * ∏ i, gr σ (u i) := by
  rw [K_eq]
  have hy : 0 < t * Real.exp (-(∑ i, u i)) := mul_pos ht (Real.exp_pos _)
  have h := exp_neg_le σ _ hσ hy
  rw [Real.mul_rpow ht.le (Real.exp_pos _).le, ← Real.exp_mul] at h
  have hP : 0 ≤ ∏ i, Real.exp (-Real.exp (u i)) := Finset.prod_nonneg (fun i _ => by positivity)
  calc Real.exp (-(t * Real.exp (-(∑ i, u i)))) * ∏ i, Real.exp (-Real.exp (u i))
      ≤ σ ^ σ * (t ^ (-σ) * Real.exp (-(∑ i, u i) * -σ)) * ∏ i, Real.exp (-Real.exp (u i)) :=
        mul_le_mul_of_nonneg_right h hP
    _ = σ ^ σ * t ^ (-σ) * ∏ i, gr σ (u i) := by
        rw [show -(∑ i, u i) * -σ = ∑ i, σ * u i by rw [← Finset.mul_sum]; ring, Real.exp_sum]
        simp only [gr, Finset.prod_mul_distrib]
        ring

lemma K_cont_u {n : ℕ} (t : ℝ) : Continuous (fun u : Fin n → ℝ => K t u) := by
  unfold K; fun_prop

lemma K_integrable {n : ℕ} (t : ℝ) (ht : 0 < t) : Integrable (fun u : Fin n → ℝ => K t u) := by
  refine ((prod_gr_integrable n 1 one_pos).const_mul (1 ^ (1:ℝ) * t ^ (-(1:ℝ)))).mono'
    (K_cont_u t).aestronglyMeasurable (ae_of_all _ ?_)
  intro u
  rw [Real.norm_eq_abs, abs_of_pos (K_pos t u)]
  exact K_le 1 t one_pos ht u

/-- Decay: `W t ≤ C t^{-R}` for every `R > 0`. -/
lemma W_decay (n : ℕ) (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → |∫ u : Fin n → ℝ, K t u| ≤ C * t ^ (-R) := by
  refine ⟨R ^ R * ∫ u : Fin n → ℝ, ∏ i, gr R (u i), fun t ht => ?_⟩
  rw [abs_of_nonneg (integral_nonneg (fun u => (K_pos t u).le))]
  calc ∫ u : Fin n → ℝ, K t u ≤ ∫ u : Fin n → ℝ, R ^ R * t ^ (-R) * ∏ i, gr R (u i) :=
        integral_mono (K_integrable t ht) ((prod_gr_integrable n R hR).const_mul _)
          (fun u => K_le R t hR ht u)
    _ = _ := by rw [integral_const_mul]; ring

noncomputable def W (m : ℕ) (t : ℝ) : ℝ := ∫ u : Fin m → ℝ, K t u

lemma W_antitone (m : ℕ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    W m t ≤ W m s := by
  apply integral_mono (K_integrable t (hs.trans_le hst)) (K_integrable s hs)
  intro u
  apply Real.exp_le_exp.mpr
  exact neg_le_neg (add_le_add (mul_le_mul_of_nonneg_right hst (Real.exp_pos _).le) le_rfl)

lemma W_mass (m : ℕ) :
    IntegrableOn (W m) (Ioi 0) ∧ (∫ t in Ioi (0 : ℝ), W m t) = 1 := by
  have h := W_hasMellin m 1 (by simp)
  have hi : IntegrableOn (fun t => (W m t : ℂ)) (Ioi 0) := by
    simpa only [MellinConvergent, sub_self, Complex.cpow_zero, one_smul, W] using h.1
  have hm : (∫ t in Ioi (0 : ℝ), (W m t : ℂ)) = 1 := by
    simpa only [mellin, sub_self, Complex.cpow_zero, one_smul, Complex.Gamma_one, one_pow, W]
      using h.2
  refine ⟨by simpa [IntegrableOn, Function.comp_def] using Complex.reCLM.integrable_comp hi, ?_⟩
  rw [integral_complex_ofReal] at hm
  exact_mod_cast hm

open scoped ENNReal in
private lemma integrable_tsum_of_summable_integral_norm {μ : Measure ℝ}
    {d : ℕ → ℝ → ℂ} (hd : ∀ i, Integrable (d i) μ)
    (h : Summable (fun i => ∫ x, ‖d i x‖ ∂μ)) :
    Integrable (fun x => ∑' i, d i x) μ ∧ ∀ᵐ x ∂μ, Summable (fun i => d i x) := by
  have hm i : AEMeasurable (fun x => ‖d i x‖ₑ) μ := (hd i).aestronglyMeasurable.enorm
  have hlt : (∫⁻ x, ∑' i, ‖d i x‖ₑ ∂μ) < ⊤ := by
    have hnorm (i : ℕ) : (∫⁻ x, ‖d i x‖ₑ ∂μ) = ‖∫ x, ‖d i x‖ ∂μ‖ₑ := by
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hd i), ← ofReal_norm,
        Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg (d i x)))]
    rw [lintegral_tsum hm, lt_top_iff_ne_top, funext hnorm]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 h.abs)
  have hsum : ∀ᵐ x ∂μ, Summable (fun i => d i x) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hlt.ne] with x hx
    exact (tsum_enorm_ne_top_iff_summable_norm.1 hx.ne).of_norm
  refine ⟨⟨?_, hasFiniteIntegral_iff_enorm.2 ?_⟩, hsum⟩
  · apply aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n x => ∑ i ∈ Finset.range n, d i x)
    · intro n
      exact Finset.aestronglyMeasurable_fun_sum _ (fun i _ => (hd i).aestronglyMeasurable)
    · filter_upwards [hsum] with x hx using hx.tendsto_sum_tsum_nat
  · exact lt_of_le_of_lt (lintegral_mono (fun x => enorm_tsum_le_tsum_enorm)) hlt

end OMA.KernelW

set_option maxHeartbeats 800000 in
open OMA.KernelW in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R3.H2 := by
  intro m a ha hS
  change IntegrableOn (fun x => ∑' n : ℕ, a n * (W m (n * x) : ℂ)) (Ioc 0 1)
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let s (n : ℕ) := ∑ k ∈ Finset.range (n + 1), a k
  let V (n : ℕ) (x : ℝ) := W m ((n + 1 : ℝ) * x)
  let D (n : ℕ) (x : ℝ) := s (n + 1) * ((V n x - V (n + 1) x : ℝ) : ℂ)
  let B (n : ℕ) (x : ℝ) := s n * (V n x : ℂ)
  have hs0 : s 0 = 0 := by simpa [s] using ha
  have hs (n : ℕ) : s (n + 1) = s n + a (n + 1) := Finset.sum_range_succ _ _
  have hv (n : ℕ) : Integrable (V n) μ := by
    have hn : 0 < (n + 1 : ℝ) := by positivity
    exact (integrableOn_Ioi_comp_mul_left_iff (W m) 0 hn).2
      (by simpa using (W_mass m).1)
  have hm (n : ℕ) : (∫ x, V n x ∂μ) = (n + 1 : ℝ)⁻¹ := by
    have hn : 0 < (n + 1 : ℝ) := by positivity
    change (∫ x in Ioi (0 : ℝ), W m ((n + 1 : ℝ) * x)) = _
    rw [integral_comp_mul_left_Ioi (W m) 0 hn, mul_zero, (W_mass m).2, smul_eq_mul, mul_one]
  have hd (n : ℕ) : Integrable (D n) μ :=
    (((hv n).sub (hv (n + 1))).ofReal).const_mul _
  have hdiff (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ V n x - V (n + 1) x := by
    apply sub_nonneg.mpr
    exact W_antitone m (by positivity) (by push_cast; gcongr; linarith)
  have hL (n : ℕ) : (∫ x, ‖D n x‖ ∂μ) =
      ‖s (n + 1)‖ * ((n + 1 : ℝ)⁻¹ - (n + 1 + 1 : ℝ)⁻¹) := by
    calc
      (∫ x, ‖D n x‖ ∂μ) = ∫ x, ‖s (n + 1)‖ * (V n x - V (n + 1) x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
        change ‖s (n + 1) * ((V n x - V (n + 1) x : ℝ) : ℂ)‖ = _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hdiff n hx)]
      _ = _ := by
        rw [integral_const_mul, integral_sub (hv n) (hv (n + 1)), hm, hm, Nat.cast_add,
          Nat.cast_one]
  have hLS : Summable (fun n => ∫ x, ‖D n x‖ ∂μ) := by
    have hShift := (summable_nat_add_iff 1).2 hS
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) _
      (hShift.mul_left 2)
    intro n
    rw [hL]
    change ‖s (n + 1)‖ * ((n + 1 : ℝ)⁻¹ - (n + 1 + 1 : ℝ)⁻¹) ≤
      2 * (‖s (n + 1)‖ / (((n + 1 : ℕ) : ℝ) + 1) ^ 2)
    push_cast
    have hn : 0 < (n + 1 : ℝ) := by positivity
    have hnp : 0 < (n + 1 + 1 : ℝ) := by positivity
    calc
      _ ≤ ‖s (n + 1)‖ * (2 / (n + 1 + 1 : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        have heq : (n + 1 : ℝ)⁻¹ - (n + 1 + 1 : ℝ)⁻¹ =
            1 / ((n + 1 : ℝ) * (n + 1 + 1 : ℝ)) := by
          field_simp
          ring
        rw [heq]
        apply (div_le_div_iff₀ (mul_pos hn hnp) (sq_pos_of_pos hnp)).2
        nlinarith [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
      _ = _ := by ring
  obtain ⟨hint, hsum⟩ := integrable_tsum_of_summable_integral_norm hd hLS
  obtain ⟨C, hC⟩ := W_decay m 2 (by norm_num)
  have hB (x : ℝ) (hx : 0 < x) : Summable (fun n => B n x) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _
      (hS.mul_left (C / x ^ 2))
    intro n
    rw [show ‖B n x‖ = ‖s n‖ * |V n x| by
      change ‖s n * (V n x : ℂ)‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]]
    have ht : 0 < (n + 1 : ℝ) * x := by positivity
    have hu := hC _ ht
    rw [Real.rpow_neg ht.le, Real.rpow_two] at hu
    calc
      _ ≤ ‖s n‖ * (C * (((n + 1 : ℝ) * x) ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hu (norm_nonneg _)
      _ = _ := by
        change _ = C / x ^ 2 * (‖s n‖ / (n + 1 : ℝ) ^ 2)
        rw [mul_pow, mul_inv, div_eq_mul_inv, div_eq_mul_inv]
        ring
  apply IntegrableOn.mono_set (t := Ioi (0 : ℝ)) _ (fun _ hx => hx.1)
  apply hint.congr
  filter_upwards [hsum, ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx hpos
  let F (n : ℕ) := a n * (W m (n * x) : ℂ)
  have hF (n : ℕ) : F (n + 1) = D n x + (B (n + 1) x - B n x) := by
    have hV : W m (((n + 1 : ℕ) : ℝ) * x) = V n x := by simp [V]
    simp only [F, hV, D, B, Complex.ofReal_sub, hs n]
    ring
  have hb := hB x hpos
  have hb' := (summable_nat_add_iff 1).2 hb
  have hbfull : (∑' n, B n x) = B 0 x + ∑' n, B (n + 1) x :=
    tsum_eq_zero_add' hb'
  have ht : ∑' n, (B (n + 1) x - B n x) = 0 := by
    rw [hb'.tsum_sub hb, hbfull, show B 0 x = 0 by simp [B, hs0], zero_add, sub_self]
  have hf' : Summable (fun n => F (n + 1)) := by
    simp_rw [hF]
    exact hx.add (hb'.sub hb)
  change (∑' n, D n x) = ∑' n, F n
  rw [tsum_eq_zero_add' hf', show F 0 = 0 by simp [F, ha], zero_add]
  simp_rw [hF]
  rw [hx.tsum_add (hb'.sub hb), ht, add_zero]
