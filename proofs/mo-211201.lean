import OMAStatements.S_mo_211201
import Mathlib
open MeasureTheory intervalIntegral Real Filter Topology

theorem cos_image_Ioo : Real.cos '' Set.Ioo 0 π = Set.Ioo (-1) 1 := by
  ext y
  constructor
  · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
    have a := Real.strictAntiOn_cos (Set.mem_Icc.2 ⟨le_refl 0, Real.pi_pos.le⟩) (Set.mem_Icc.2 ⟨h0.le, h1.le⟩) h0
    have b := Real.strictAntiOn_cos (Set.mem_Icc.2 ⟨h0.le, h1.le⟩) (Set.mem_Icc.2 ⟨Real.pi_pos.le, le_refl π⟩) h1
    simp at a b
    exact ⟨b, a⟩
  · rintro ⟨h0, h1⟩
    refine ⟨Real.arccos y, ⟨Real.arccos_pos.2 h1, Real.arccos_lt_pi.2 h0⟩, ?_⟩
    exact Real.cos_arccos h0.le h1.le

theorem cov_formula (F : ℝ → ℂ) :
    ∫ θ in (0:ℝ)..π, F (Real.cos θ) =
      ∫ t in Set.Ioo (-1:ℝ) 1, ((1 / Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) * F t := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := Set.Ioo 0 π) (f := Real.cos)
    (f' := fun x => - Real.sin x) measurableSet_Ioo
    (fun x _ => (Real.hasDerivAt_cos x).hasDerivWithinAt)
    (Real.injOn_cos.mono Set.Ioo_subset_Icc_self) (fun t => ((1 / Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) * F t)
  rw [cos_image_Ioo] at h
  rw [h, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro x hx
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have h1 : Real.sqrt (1 - Real.cos x ^ 2) = Real.sin x := by
    rw [← Real.sin_sq, Real.sqrt_sq hs.le]
  simp only [h1, abs_neg, abs_of_pos hs]
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_one_div_cancel hs.ne',
    Complex.ofReal_one, one_mul]

theorem rl_half (w : ℝ) :
    ∫ θ in (0:ℝ)..π, ((Real.fourierChar (-(Real.cos θ * w)) : Circle) : ℂ) =
      ∫ v : ℝ, Real.fourierChar (-(v * w)) • (Set.indicator (Set.Ioo (-1:ℝ) 1) (fun t => ((1 / Real.sqrt (1 - t ^ 2) : ℝ) : ℂ)) v) := by
  rw [cov_formula (fun t => ((Real.fourierChar (-(t * w)) : Circle) : ℂ))]
  rw [← MeasureTheory.integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  by_cases hv : v ∈ Set.Ioo (-1:ℝ) 1
  · simp [Set.indicator_of_mem hv, mul_comm, Circle.smul_def]
  · simp [Set.indicator_of_notMem hv]

theorem rl_decay :
    Tendsto (fun w : ℝ => ∫ θ in (0:ℝ)..π, ((Real.fourierChar (-(Real.cos θ * w)) : Circle) : ℂ)) (cocompact ℝ) (𝓝 0) := by
  simp_rw [rl_half]
  exact Real.tendsto_integral_exp_smul_cocompact _

theorem J_decay :
    Tendsto (fun a : ℝ => ∫ θ in (0:ℝ)..(2 * π), Complex.exp (a * Complex.I * Real.cos θ)) atTop (𝓝 0) := by
  have e1 : ∀ a : ℝ, ∀ θ : ℝ, Complex.exp (a * Complex.I * Real.cos θ) =
      ((Real.fourierChar (-(Real.cos θ * (-a / (2 * π)))) : Circle) : ℂ) := by
    intro a θ
    rw [Real.fourierChar_apply]
    congr 1
    push_cast
    field_simp
  have e2 : ∀ a : ℝ, ∀ θ : ℝ, Complex.exp (a * Complex.I * Real.cos (θ + π)) =
      ((Real.fourierChar (-(Real.cos θ * (a / (2 * π)))) : Circle) : ℂ) := by
    intro a θ
    rw [Real.fourierChar_apply, Real.cos_add_pi]
    congr 1
    push_cast
    field_simp
  have split : ∀ a : ℝ, ∫ θ in (0:ℝ)..(2 * π), Complex.exp (a * Complex.I * Real.cos θ) =
      (∫ θ in (0:ℝ)..π, ((Real.fourierChar (-(Real.cos θ * (-a / (2 * π)))) : Circle) : ℂ)) +
      ∫ θ in (0:ℝ)..π, ((Real.fourierChar (-(Real.cos θ * (a / (2 * π)))) : Circle) : ℂ) := by
    intro a
    have hc : Continuous fun θ : ℝ => Complex.exp (a * Complex.I * Real.cos θ) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 π)
      (hc.intervalIntegrable π (2 * π))]
    congr 1
    · exact intervalIntegral.integral_congr (fun θ _ => e1 a θ)
    · have := intervalIntegral.integral_comp_add_right
        (fun θ => Complex.exp (a * Complex.I * Real.cos θ)) (a := 0) (b := π) π
      simp only [zero_add] at this
      rw [show π + π = 2 * π by ring] at this
      rw [← this]
      exact intervalIntegral.integral_congr (fun θ _ => e2 a θ)
  simp_rw [split]
  have h2 : Tendsto (fun a : ℝ => a / (2 * π)) atTop atTop :=
    tendsto_id.atTop_div_const (by positivity)
  have h1 : Tendsto (fun a : ℝ => -a / (2 * π)) atTop atBot := by
    have := tendsto_neg_atTop_atBot.comp h2
    refine this.congr (fun a => ?_)
    simp [neg_div]
  have h1' := h1.mono_right atBot_le_cocompact
  have h2' := h2.mono_right atTop_le_cocompact
  have := (rl_decay.comp h1').add (rl_decay.comp h2')
  simpa using this

open OMA.S_mo_211201

noncomputable def CA (x₀ : ℝ × ℝ) (R : ℝ) (g : C(T2, ℂ)) : ℂ :=
  (((2 * π)⁻¹ : ℝ) : ℂ) *
    ∫ θ in (0:ℝ)..(2 * π), g (projT2 (x₀.1 + R * Real.cos θ, x₀.2 + R * Real.sin θ))

noncomputable def TA (g : C(T2, ℂ)) : ℂ :=
  ∫ x in (0:ℝ)..1, ∫ y in (0:ℝ)..1, g (projT2 (x, y))

theorem continuous_projT2 : Continuous projT2 := by
  unfold projT2
  exact (continuous_quotient_mk'.comp continuous_fst).prodMk (continuous_quotient_mk'.comp continuous_snd)

noncomputable def ech (m n : ℤ) : C(T2, ℂ) :=
  (fourier m).comp ContinuousMap.fst * (fourier n).comp ContinuousMap.snd

theorem ech_proj (m n : ℤ) (x y : ℝ) :
    ech m n (projT2 (x, y)) = Complex.exp (2 * π * Complex.I * (m * x + n * y)) := by
  simp only [ech, projT2, ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.fst_apply,
    ContinuousMap.snd_apply, fourier_coe_apply]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem K_int (k : ℤ) :
    ∫ x in (0:ℝ)..1, Complex.exp (2 * π * Complex.I * k * x) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [if_neg hk]
    have hc : (2 * π * Complex.I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      simp [Real.pi_ne_zero, Complex.I_ne_zero, this]
    have := integral_exp_mul_complex (a := 0) (b := 1) hc
    simp only [Complex.ofReal_zero, Complex.ofReal_one, mul_zero, Complex.exp_zero, mul_one] at this
    rw [this]
    have h1 : Complex.exp (2 * π * Complex.I * k) = 1 := by
      have := Complex.exp_int_mul_two_pi_mul_I k
      rw [← this]; congr 1; ring
    rw [h1]; simp

theorem TA_ech (m n : ℤ) : TA (ech m n) = if m = 0 ∧ n = 0 then 1 else 0 := by
  unfold TA
  have h : ∀ x y : ℝ, ech m n (projT2 (x, y)) =
      Complex.exp (2 * π * Complex.I * m * x) * Complex.exp (2 * π * Complex.I * n * y) := by
    intro x y
    rw [ech_proj, ← Complex.exp_add]; congr 1; ring
  simp_rw [h]
  simp_rw [intervalIntegral.integral_const_mul, K_int]
  rw [intervalIntegral.integral_mul_const, K_int]
  by_cases hm : m = 0 <;> by_cases hn : n = 0 <;> simp [hm, hn]

theorem shift_cos (H : ℝ → ℂ) (hH : Continuous H) (φ : ℝ) :
    ∫ θ in (0:ℝ)..(2 * π), H (Real.cos (θ - φ)) = ∫ θ in (0:ℝ)..(2 * π), H (Real.cos θ) := by
  have hper : Function.Periodic (fun u => H (Real.cos u)) (2 * π) := by
    intro u; simp [Real.cos_add_two_pi]
  rw [intervalIntegral.integral_comp_sub_right (fun u => H (Real.cos u)) φ]
  have := hper.intervalIntegral_add_eq (-φ) 0
  simp only [zero_sub, zero_add] at this ⊢
  rw [show 2 * π - φ = -φ + 2 * π by ring]
  exact this

theorem CA_ech (x₀ : ℝ × ℝ) (R : ℝ) (m n : ℤ) (hmn : ¬ (m = 0 ∧ n = 0)) :
    CA x₀ R (ech m n) = (((2 * π)⁻¹ : ℝ) : ℂ) * (Complex.exp (2 * π * Complex.I * (m * x₀.1 + n * x₀.2)) *
      ∫ θ in (0:ℝ)..(2 * π), Complex.exp (((2 * π * R * ‖(m : ℂ) + n * Complex.I‖ : ℝ) : ℂ) * Complex.I * Real.cos θ)) := by
  unfold CA
  congr 1
  set z : ℂ := (m : ℂ) + n * Complex.I with hz
  have hre : z.re = m := by simp [hz]
  have him : z.im = n := by simp [hz]
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  rw [hre] at hc
  rw [him] at hs
  have step : ∀ θ : ℝ, (ech m n) (projT2 (x₀.1 + R * Real.cos θ, x₀.2 + R * Real.sin θ)) =
      Complex.exp (2 * π * Complex.I * (m * x₀.1 + n * x₀.2)) *
      Complex.exp (((2 * π * R * ‖z‖ : ℝ) : ℂ) * Complex.I * Real.cos (θ - Complex.arg z)) := by
    intro θ
    rw [ech_proj, ← Complex.exp_add]
    congr 1
    have key : ((m : ℝ) * (x₀.1 + R * Real.cos θ) + (n : ℝ) * (x₀.2 + R * Real.sin θ)) =
        ((m : ℝ) * x₀.1 + (n : ℝ) * x₀.2) + R * ‖z‖ * Real.cos (θ - Complex.arg z) := by
      rw [Real.cos_sub]
      linear_combination (R * Real.cos θ) * hc.symm + (R * Real.sin θ) * hs.symm
    have key' := congrArg (fun r : ℝ => (r : ℂ)) key
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat] at key'
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]
    linear_combination (2 * (π : ℂ) * Complex.I) * key'
  simp_rw [step]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  exact shift_cos (fun c : ℝ => Complex.exp (((2 * π * R * ‖z‖ : ℝ) : ℂ) * Complex.I * c))
    (by fun_prop) _

theorem cont_circ (g : C(T2, ℂ)) (x₀ : ℝ × ℝ) (R : ℝ) :
    Continuous fun θ : ℝ => g (projT2 (x₀.1 + R * Real.cos θ, x₀.2 + R * Real.sin θ)) :=
  g.continuous.comp (continuous_projT2.comp (by fun_prop))

theorem CA_sub (x₀ : ℝ × ℝ) (R : ℝ) (g h : C(T2, ℂ)) :
    CA x₀ R (g - h) = CA x₀ R g - CA x₀ R h := by
  unfold CA
  simp only [ContinuousMap.sub_apply]
  rw [intervalIntegral.integral_sub ((cont_circ g x₀ R).intervalIntegrable _ _)
    ((cont_circ h x₀ R).intervalIntegrable _ _), mul_sub]

theorem CA_add (x₀ : ℝ × ℝ) (R : ℝ) (g h : C(T2, ℂ)) :
    CA x₀ R (g + h) = CA x₀ R g + CA x₀ R h := by
  unfold CA
  simp only [ContinuousMap.add_apply]
  rw [intervalIntegral.integral_add ((cont_circ g x₀ R).intervalIntegrable _ _)
    ((cont_circ h x₀ R).intervalIntegrable _ _), mul_add]

theorem CA_smul (x₀ : ℝ × ℝ) (R : ℝ) (c : ℂ) (g : C(T2, ℂ)) :
    CA x₀ R (c • g) = c * CA x₀ R g := by
  unfold CA
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]; ring

theorem CA_bound (x₀ : ℝ × ℝ) (R : ℝ) (g : C(T2, ℂ)) : ‖CA x₀ R g‖ ≤ ‖g‖ := by
  unfold CA
  rw [norm_mul]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun θ : ℝ => g (projT2 (x₀.1 + R * Real.cos θ, x₀.2 + R * Real.sin θ)))
    (a := 0) (b := 2 * π) (C := ‖g‖) (fun θ _ => g.norm_coe_le_norm _)
  have hp : (0:ℝ) < 2 * π := by positivity
  rw [sub_zero, abs_of_pos hp] at h
  have : ‖(((2 * π)⁻¹ : ℝ) : ℂ)‖ = (2 * π)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp)]
  rw [this]
  calc (2 * π)⁻¹ * _ ≤ (2 * π)⁻¹ * (‖g‖ * (2 * π)) := by gcongr
    _ = ‖g‖ := by field_simp

theorem cont_inner (g : C(T2, ℂ)) : Continuous fun x : ℝ => ∫ y in (0:ℝ)..1, g (projT2 (x, y)) := by
  have : Continuous (Function.uncurry fun x y : ℝ => g (projT2 (x, y))) :=
    g.continuous.comp (continuous_projT2.comp continuous_id)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' this 0 1

theorem TA_sub (g h : C(T2, ℂ)) : TA (g - h) = TA g - TA h := by
  unfold TA
  have hg : ∀ x : ℝ, IntervalIntegrable (fun y : ℝ => g (projT2 (x, y))) volume 0 1 := fun x =>
    (g.continuous.comp (continuous_projT2.comp (by fun_prop))).intervalIntegrable _ _
  have hh : ∀ x : ℝ, IntervalIntegrable (fun y : ℝ => h (projT2 (x, y))) volume 0 1 := fun x =>
    (h.continuous.comp (continuous_projT2.comp (by fun_prop))).intervalIntegrable _ _
  simp only [ContinuousMap.sub_apply]
  simp_rw [intervalIntegral.integral_sub (hg _) (hh _)]
  rw [intervalIntegral.integral_sub ((cont_inner g).intervalIntegrable _ _)
    ((cont_inner h).intervalIntegrable _ _)]

theorem TA_add (g h : C(T2, ℂ)) : TA (g + h) = TA g + TA h := by
  unfold TA
  have hg : ∀ x : ℝ, IntervalIntegrable (fun y : ℝ => g (projT2 (x, y))) volume 0 1 := fun x =>
    (g.continuous.comp (continuous_projT2.comp (by fun_prop))).intervalIntegrable _ _
  have hh : ∀ x : ℝ, IntervalIntegrable (fun y : ℝ => h (projT2 (x, y))) volume 0 1 := fun x =>
    (h.continuous.comp (continuous_projT2.comp (by fun_prop))).intervalIntegrable _ _
  simp only [ContinuousMap.add_apply]
  simp_rw [intervalIntegral.integral_add (hg _) (hh _)]
  rw [intervalIntegral.integral_add ((cont_inner g).intervalIntegrable _ _)
    ((cont_inner h).intervalIntegrable _ _)]

theorem TA_smul (c : ℂ) (g : C(T2, ℂ)) : TA (c • g) = c * TA g := by
  unfold TA
  simp only [ContinuousMap.smul_apply, smul_eq_mul]
  simp_rw [intervalIntegral.integral_const_mul]

theorem TA_bound (g : C(T2, ℂ)) : ‖TA g‖ ≤ ‖g‖ := by
  unfold TA
  have h1 : ∀ x : ℝ, ‖∫ y in (0:ℝ)..1, g (projT2 (x, y))‖ ≤ ‖g‖ := by
    intro x
    have := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y : ℝ => g (projT2 (x, y))) (a := 0) (b := 1) (C := ‖g‖)
      (fun y _ => g.norm_coe_le_norm _)
    simpa using this
  have := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun x : ℝ => ∫ y in (0:ℝ)..1, g (projT2 (x, y))) (a := 0) (b := 1) (C := ‖g‖)
    (fun x _ => h1 x)
  simpa using this

def PP (g : C(T2, ℂ)) : Prop :=
  ∀ x₀ : ℝ × ℝ, Tendsto (fun R : ℝ => CA x₀ R g) atTop (𝓝 (TA g))

theorem PP_closure (g : C(T2, ℂ)) (hg : g ∈ closure {h : C(T2, ℂ) | PP h}) : PP g := by
  intro x₀
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨h, hh, hd⟩ := Metric.mem_closure_iff.1 hg (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hh x₀) (ε / 3) (by positivity)
  refine ⟨N, fun R hR => ?_⟩
  have h1 := hN R hR
  rw [dist_eq_norm] at hd h1 ⊢
  have e1 := CA_bound x₀ R (g - h)
  have e2 := TA_bound (g - h)
  rw [CA_sub] at e1
  rw [TA_sub] at e2
  have : CA x₀ R g - TA g = (CA x₀ R g - CA x₀ R h) + (CA x₀ R h - TA h) - (TA g - TA h) := by ring
  rw [this]
  calc _ ≤ ‖CA x₀ R g - CA x₀ R h‖ + ‖CA x₀ R h - TA h‖ + ‖TA g - TA h‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ < ε := by linarith [norm_sub_rev g h]

theorem ech_mul (m n m' n' : ℤ) : ech m n * ech m' n' = ech (m + m') (n + n') := by
  ext ⟨a, b⟩
  simp only [ech, ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.fst_apply,
    ContinuousMap.snd_apply, fourier_add]
  ring

theorem ech_zero : ech 0 0 = 1 := by
  ext ⟨a, b⟩
  simp [ech]

theorem ech_star (m n : ℤ) : star (ech m n) = ech (-m) (-n) := by
  ext ⟨a, b⟩
  simp [ech, fourier_neg]

noncomputable def echAlg : StarSubalgebra ℂ C(T2, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range fun p : ℤ × ℤ => ech p.1 p.2)
  star_mem' := by
    change Algebra.adjoin ℂ (Set.range fun p : ℤ × ℤ => ech p.1 p.2) ≤
      star (Algebra.adjoin ℂ (Set.range fun p : ℤ × ℤ => ech p.1 p.2))
    refine Algebra.adjoin_le ?_
    rintro - ⟨p, rfl⟩
    exact Algebra.subset_adjoin ⟨(-p.1, -p.2), (ech_star p.1 p.2).symm⟩

theorem echAlg_coe :
    Subalgebra.toSubmodule echAlg.toSubalgebra =
      Submodule.span ℂ (Set.range fun p : ℤ × ℤ => ech p.1 p.2) := by
  apply Algebra.adjoin_eq_span_of_subset
  refine Set.Subset.trans ?_ Submodule.subset_span
  intro x hx
  refine Submonoid.closure_induction (fun _ => id) ⟨(0, 0), ech_zero⟩ ?_ hx
  rintro - - - - ⟨p, rfl⟩ ⟨q, rfl⟩
  exact ⟨(p.1 + q.1, p.2 + q.2), (ech_mul _ _ _ _).symm⟩

theorem echAlg_sep : echAlg.SeparatesPoints := by
  intro x y hxy
  have hinj : ∀ a b : AddCircle (1 : ℝ), a ≠ b → fourier (1 : ℤ) a ≠ fourier 1 b := by
    intro a b hab
    have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    rw [fourier_one, fourier_one]
    intro h
    exact hab (AddCircle.injective_toCircle one_ne_zero (Subtype.coe_injective h))
  by_cases h1 : x.1 = y.1
  · have h2 : x.2 ≠ y.2 := fun h2 => hxy (Prod.ext h1 h2)
    refine ⟨_, ⟨ech 0 1, Algebra.subset_adjoin ⟨(0, 1), rfl⟩, rfl⟩, ?_⟩
    simp only [ech, ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.fst_apply,
      ContinuousMap.snd_apply, fourier_zero, one_mul]
    exact hinj _ _ h2
  · refine ⟨_, ⟨ech 1 0, Algebra.subset_adjoin ⟨(1, 0), rfl⟩, rfl⟩, ?_⟩
    simp only [ech, ContinuousMap.mul_apply, ContinuousMap.comp_apply, ContinuousMap.fst_apply,
      ContinuousMap.snd_apply, fourier_zero, mul_one]
    exact hinj _ _ h1

theorem ech_dense :
    (Submodule.span ℂ (Set.range fun p : ℤ × ℤ => ech p.1 p.2)).topologicalClosure = ⊤ := by
  rw [← echAlg_coe]
  have := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints echAlg echAlg_sep
  exact congr_arg (Subalgebra.toSubmodule <| StarSubalgebra.toSubalgebra ·) this

theorem PP_ech (m n : ℤ) : PP (ech m n) := by
  intro x₀
  by_cases hmn : m = 0 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := hmn
    rw [TA_ech, ech_zero]
    have h1 : ∀ R : ℝ, CA x₀ R 1 = 1 := by
      intro R
      unfold CA
      simp only [ContinuousMap.one_apply, intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one]
      have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      push_cast
      field_simp
    simp only [h1, and_self, if_true]
    exact tendsto_const_nhds
  · rw [TA_ech, if_neg hmn]
    have hz : (m : ℂ) + n * Complex.I ≠ 0 := by
      intro h
      apply hmn
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      simp at h1 h2
      exact ⟨h1, h2⟩
    have hρ : 0 < ‖(m : ℂ) + n * Complex.I‖ := norm_pos_iff.2 hz
    simp_rw [CA_ech x₀ _ m n hmn]
    have hlim : Tendsto (fun R : ℝ => ∫ θ in (0:ℝ)..(2 * π),
        Complex.exp (((2 * π * R * ‖(m : ℂ) + n * Complex.I‖ : ℝ) : ℂ) * Complex.I * Real.cos θ))
        atTop (𝓝 0) := by
      refine J_decay.comp ?_
      have : ∀ R : ℝ, 2 * π * R * ‖(m : ℂ) + n * Complex.I‖ = (2 * π * ‖(m : ℂ) + n * Complex.I‖) * R := by
        intro R; ring
      simp_rw [this]
      exact tendsto_id.const_mul_atTop (by positivity)
    simpa using (hlim.const_mul (Complex.exp (2 * π * Complex.I * (m * x₀.1 + n * x₀.2)))).const_mul
      (((2 * π)⁻¹ : ℝ) : ℂ)

theorem PP_all (g : C(T2, ℂ)) : PP g := by
  apply PP_closure
  have hsub : ((Submodule.span ℂ (Set.range fun p : ℤ × ℤ => ech p.1 p.2) : Submodule ℂ C(T2, ℂ)) :
      Set C(T2, ℂ)) ⊆ {h : C(T2, ℂ) | PP h} := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx => obtain ⟨p, rfl⟩ := hx; exact PP_ech p.1 p.2
    | zero =>
      intro x₀
      have h1 : ∀ R : ℝ, CA x₀ R 0 = 0 := fun R => by
        have := CA_sub x₀ R 0 0
        simpa using this
      have h2 : TA 0 = 0 := by
        have := TA_sub 0 0
        simpa using this
      simp_rw [h1, h2]
      exact tendsto_const_nhds
    | add x y _ _ hx hy =>
      intro x₀
      simp_rw [CA_add, TA_add]
      exact (hx x₀).add (hy x₀)
    | smul c x _ hx =>
      intro x₀
      simp_rw [CA_smul, TA_smul]
      exact (hx x₀).const_mul c
  have hg : g ∈ closure ((Submodule.span ℂ (Set.range fun p : ℤ × ℤ => ech p.1 p.2) : Submodule ℂ C(T2, ℂ)) :
      Set C(T2, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, ech_dense]; trivial
  exact closure_mono hsub hg

theorem real_to_complex (x₀ : ℝ × ℝ) (R : ℝ) (f : C(T2, ℝ)) :
    CA x₀ R (ContinuousMap.mk (fun p => (f p : ℂ)) (Complex.continuous_ofReal.comp f.continuous)) =
      ((circleAvg x₀ R f : ℝ) : ℂ) := by
  unfold CA circleAvg
  simp only [ContinuousMap.coe_mk]
  rw [intervalIntegral.integral_ofReal]
  push_cast
  rfl

theorem real_to_complex' (f : C(T2, ℝ)) :
    TA (ContinuousMap.mk (fun p => (f p : ℂ)) (Complex.continuous_ofReal.comp f.continuous)) =
      ((torusAvg f : ℝ) : ℂ) := by
  unfold TA torusAvg
  simp only [ContinuousMap.coe_mk]
  simp_rw [intervalIntegral.integral_ofReal]

theorem OMA.solution : type_of% @OMA.S_mo_211201.main := by
  intro x₀ f
  have h := PP_all (ContinuousMap.mk (fun p => (f p : ℂ)) (Complex.continuous_ofReal.comp f.continuous)) x₀
  simp_rw [real_to_complex, real_to_complex'] at h
  have h2 := (Complex.continuous_re.tendsto _).comp h
  simpa [Function.comp_def, Complex.ofReal_re] using h2
