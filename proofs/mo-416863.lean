import OMAStatements.S_mo_416863

open OMA.S_mo_416863

namespace OMA.P_mo_416863

open scoped Distributions
open MeasureTheory Set

private lemma lineDeriv_testFun_eq_deriv
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) (x : ℝ) :
    (TestFunction.lineDerivCLM ℝ (1 : ℝ) φ :
      𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) x = deriv φ x := by
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  rw [((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv]
  rfl

private lemma exists_unit_testFun :
    ∃ ψ₀ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ), ∫ t, ψ₀ t = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  refine ⟨⟨b.normed volume, b.contDiff_normed, b.hasCompactSupport_normed,
    Set.subset_univ _⟩, ?_⟩
  exact b.integral_normed

private lemma exists_primitive
    (ψ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) (hψ : ∫ t, ψ t = 0) :
    ∃ Φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ),
      TestFunction.lineDerivCLM ℝ (1 : ℝ) Φ = ψ := by
  obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ)
  set M : ℝ := max R 0
  set a : ℝ := -M - 1
  set b : ℝ := M + 1
  have hab : a ≤ b := by linarith [le_max_right R (0 : ℝ)]
  have hzero : ∀ t : ℝ, t ≤ a ∨ b ≤ t → ψ t = 0 := by
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hdist : dist t 0 ≤ R := hR hmem
    rw [Real.dist_eq, sub_zero] at hdist
    have hM : R ≤ M := le_max_left R 0
    rcases ht with hta | hbt
    · linarith [neg_le_abs t]
    · linarith [le_abs_self t]
  let Φ_fun : ℝ → ℝ := fun x => ∫ t in a..x, ψ t
  have hderiv : ∀ x, HasDerivAt Φ_fun (ψ x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right
      (ψ.continuous.intervalIntegrable a x)
      (ψ.continuous.stronglyMeasurableAtFilter _ _)
      ψ.continuous.continuousAt
  have hderiv_eq : deriv Φ_fun = (ψ : ℝ → ℝ) := funext fun x => (hderiv x).deriv
  have hdiff : Differentiable ℝ Φ_fun := fun x => (hderiv x).differentiableAt
  have hcd : ContDiff ℝ (⊤ : ℕ∞) Φ_fun :=
    contDiff_infty_iff_deriv.mpr ⟨hdiff, hderiv_eq ▸ ψ.contDiff⟩
  have hsupp : Function.support Φ_fun ⊆ Icc a b := by
    intro x hx
    by_contra hnot
    apply hx
    change ∫ t in a..x, ψ t = 0
    rcases not_and_or.mp hnot with hxa | hbx
    · push Not at hxa
      have hcongr : ∀ t ∈ uIcc a x, ψ t = 0 := by
        intro t ht
        rw [uIcc_of_ge hxa.le] at ht
        exact hzero t (Or.inl ht.2)
      rw [intervalIntegral.integral_congr (fun t ht => hcongr t ht)]
      simp
    · push Not at hbx
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (ψ.continuous.intervalIntegrable a b)
        (ψ.continuous.intervalIntegrable b x)]
      have h1 : ∫ t in a..b, ψ t = 0 := by
        rw [intervalIntegral.integral_of_le hab]
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
        · exact hψ
        · intro t ht
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with hta | hbt
          · exact hzero t (Or.inl hta)
          · exact hzero t (Or.inr hbt.le)
      have h2 : ∫ t in b..x, ψ t = 0 := by
        have hcongr : ∀ t ∈ uIcc b x, ψ t = 0 := by
          intro t ht
          rw [uIcc_of_le hbx.le] at ht
          exact hzero t (Or.inr ht.1)
        rw [intervalIntegral.integral_congr (fun t ht => hcongr t ht)]
        simp
      rw [h1, h2, add_zero]
  have hcpt : HasCompactSupport Φ_fun :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  refine ⟨⟨Φ_fun, hcd, hcpt, Set.subset_univ _⟩, ?_⟩
  ext x
  rw [lineDeriv_testFun_eq_deriv]
  exact (hderiv x).deriv

private lemma neg_integral_deriv_mul_cdf (μ : Measure ℝ) [IsFiniteMeasure μ]
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    - ∫ t, deriv φ t * μ.real (Iic t) = ∫ x, φ x ∂μ := by
  have hcont_dφ : Continuous (deriv (φ : ℝ → ℝ)) :=
    φ.contDiff.continuous_deriv (by simp)
  have hcpt_dφ : HasCompactSupport (deriv (φ : ℝ → ℝ)) :=
    φ.hasCompactSupport.deriv
  have hint_dφ : Integrable (deriv (φ : ℝ → ℝ)) volume :=
    hcont_dφ.integrable_of_hasCompactSupport hcpt_dφ
  let S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hS : MeasurableSet S := (isClosed_le continuous_snd continuous_fst).measurableSet
  let F : ℝ → ℝ → ℝ := fun t x => if x ≤ t then deriv φ t else 0
  have hF_uncurry : Function.uncurry F = S.indicator (fun p => deriv φ p.1) := by
    ext ⟨t, x⟩
    simp [F, S, Set.indicator]
  have hF_int : Integrable (Function.uncurry F) (volume.prod μ) := by
    rw [hF_uncurry]
    refine Integrable.mono' (hint_dφ.norm.mul_prod (integrable_const (1 : ℝ))) ?_ ?_
    · exact ((hcont_dφ.comp continuous_fst).measurable.indicator hS).aestronglyMeasurable
    · filter_upwards with p
      by_cases hp : p ∈ S
      · simp [Set.indicator_of_mem hp]
      · simp [Set.indicator_of_notMem hp]
  have hleft : ∀ t : ℝ, deriv φ t * μ.real (Iic t) = ∫ x, F t x ∂μ := by
    intro t
    have h1 : (fun x => F t x) = (Iic t).indicator (fun _ => deriv φ t) := by
      ext x
      simp [F, Set.indicator]
    rw [h1, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_comm]
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ)
  have hright : ∀ x : ℝ, ∫ t, F t x = - φ x := by
    intro x
    have h1 : (fun t => F t x) = (Ici x).indicator (fun t => deriv φ t) := by
      ext t
      simp [F, Set.indicator]
    rw [h1, integral_indicator measurableSet_Ici]
    set b : ℝ := max x (max R 0) + 1
    have hxb : x ≤ b := by linarith [le_max_left x (max R 0)]
    have hφb : φ b = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hdist : dist b 0 ≤ R := hR hmem
      rw [Real.dist_eq, sub_zero] at hdist
      have hRb : R < b := by
        linarith [le_max_left R (0 : ℝ), le_max_right x (max R 0)]
      linarith [le_abs_self b]
    have hdφ_zero : ∀ t : ℝ, b < t → deriv (φ : ℝ → ℝ) t = 0 := by
      intro t ht
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hmem' : t ∈ tsupport (φ : ℝ → ℝ) := tsupport_deriv_subset hmem
      have hdist : dist t 0 ≤ R := hR hmem'
      rw [Real.dist_eq, sub_zero] at hdist
      have hRb : R < b := by
        linarith [le_max_left R (0 : ℝ), le_max_right x (max R 0)]
      linarith [le_abs_self t]
    have heq_set : ∫ t in Ici x, deriv (φ : ℝ → ℝ) t =
        ∫ t in Ioc x b, deriv (φ : ℝ → ℝ) t := by
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioc]
      apply integral_congr_ae
      have hne : ∀ᵐ t ∂volume, t ≠ x := by
        rw [ae_iff]
        simp
      filter_upwards [hne] with t ht
      by_cases hxt : x < t
      · by_cases htb : t ≤ b
        · simp [Set.indicator, hxt.le, hxt, htb]
        · push Not at htb
          simp [Set.indicator, hxt.le, hxt, not_le.mpr htb, hdφ_zero t htb]
      · have htx : t < x := lt_of_le_of_ne (not_lt.mp hxt) ht
        simp [Set.indicator, not_le.mpr htx, hxt]
    rw [heq_set, ← intervalIntegral.integral_of_le hxb]
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (φ.contDiff.differentiable (by simp)) t)
      (hcont_dφ.intervalIntegrable x b)]
    rw [hφb, zero_sub]
  calc
    - ∫ t, deriv φ t * μ.real (Iic t)
      = - ∫ t, ∫ x, F t x ∂μ := by simp_rw [hleft]
    _ = - ∫ x, (∫ t, F t x) ∂μ := by rw [integral_integral_swap hF_int]
    _ = - ∫ x, (- φ x) ∂μ := by simp_rw [hright]
    _ = ∫ x, φ x ∂μ := by rw [integral_neg, neg_neg]

private lemma locallyIntegrable_cdf (μ : Measure ℝ) [IsFiniteMeasure μ] :
    LocallyIntegrable (fun t : ℝ => μ.real (Iic t)) volume := by
  have hmeas : Measurable (fun t : ℝ => μ.real (Iic t)) :=
    Monotone.measurable (fun _ _ hab => measureReal_mono (Iic_subset_Iic.mpr hab))
  intro x
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  refine Integrable.mono'
    (integrableOn_const (C := μ.real univ) (hs := measure_Icc_lt_top.ne))
    hmeas.aestronglyMeasurable ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

private lemma integrable_testFun_mul_cdf (μ : Measure ℝ) [IsFiniteMeasure μ]
    (φ : 𝓓((⊤ : TopologicalSpace.Opens ℝ), ℝ)) :
    Integrable (fun t => φ t * μ.real (Iic t)) volume := by
  have hmeas : Measurable (fun t : ℝ => μ.real (Iic t)) :=
    Monotone.measurable (fun _ _ hab => measureReal_mono (Iic_subset_Iic.mpr hab))
  refine Integrable.mono'
    ((φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).norm.mul_const (μ.real univ))
    (φ.continuous.measurable.mul hmeas).aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_mul]
  gcongr
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

end OMA.P_mo_416863

theorem OMA.solution : type_of% @OMA.S_mo_416863.main := by
  intro u ⟨μ, ν, hμ, hν, hu⟩
  have := hμ
  have := hν
  let g : ℝ → ℝ := fun t => μ.real (Set.Iic t) - ν.real (Set.Iic t)
  have hg_loc : MeasureTheory.LocallyIntegrable g MeasureTheory.volume :=
    (OMA.P_mo_416863.locallyIntegrable_cdf μ).sub (OMA.P_mo_416863.locallyIntegrable_cdf ν)
  obtain ⟨ψ₀, hψ₀⟩ := OMA.P_mo_416863.exists_unit_testFun
  let c : ℝ := u ψ₀ - ∫ t, ψ₀ t * g t
  refine ⟨fun t => g t + c, hg_loc.add (MeasureTheory.locallyIntegrable_const c), ?_⟩
  intro φ
  let I : ℝ := ∫ t, φ t
  let χ := φ - I • ψ₀
  have hφ_int : MeasureTheory.Integrable (φ : ℝ → ℝ) MeasureTheory.volume :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hψ₀_int : MeasureTheory.Integrable (ψ₀ : ℝ → ℝ) MeasureTheory.volume :=
    ψ₀.continuous.integrable_of_hasCompactSupport ψ₀.hasCompactSupport
  have hχ_int : ∫ t, χ t = 0 := by
    have hcoe : ∀ t, χ t = φ t - I * ψ₀ t := fun t => rfl
    simp_rw [hcoe]
    rw [MeasureTheory.integral_sub hφ_int (hψ₀_int.const_mul I),
      MeasureTheory.integral_const_mul, hψ₀, mul_one, sub_self]
  obtain ⟨Φ, hΦ⟩ := OMA.P_mo_416863.exists_primitive χ hχ_int
  have huΦ := hu Φ
  rw [Distribution.lineDerivCLM_apply, hΦ] at huΦ
  have hderiv_Φ : ∀ t, deriv (Φ : ℝ → ℝ) t = χ t := by
    intro t
    rw [← OMA.P_mo_416863.lineDeriv_testFun_eq_deriv, hΦ]
  have hμΦ := OMA.P_mo_416863.neg_integral_deriv_mul_cdf μ Φ
  have hνΦ := OMA.P_mo_416863.neg_integral_deriv_mul_cdf ν Φ
  simp_rw [hderiv_Φ] at hμΦ hνΦ
  have hχ_g : u χ = ∫ t, χ t * g t := by
    have h1 := OMA.P_mo_416863.integrable_testFun_mul_cdf μ χ
    have h2 := OMA.P_mo_416863.integrable_testFun_mul_cdf ν χ
    have hsub : ∫ t, χ t * g t =
        (∫ t, χ t * μ.real (Set.Iic t)) - ∫ t, χ t * ν.real (Set.Iic t) := by
      simp_rw [g, mul_sub]
      exact MeasureTheory.integral_sub h1 h2
    linarith
  have hu_χ : u χ = u φ - I * u ψ₀ := by
    change u (φ - I • ψ₀) = u φ - I * u ψ₀
    rw [map_sub, map_smul, smul_eq_mul]
  have hint_φg : MeasureTheory.Integrable (fun t => φ t * g t) MeasureTheory.volume := by
    have hsub : (fun t => φ t * g t) =
        (fun t => φ t * μ.real (Set.Iic t) - φ t * ν.real (Set.Iic t)) := by
      ext t; simp [g, mul_sub]
    rw [hsub]
    exact (OMA.P_mo_416863.integrable_testFun_mul_cdf μ φ).sub
      (OMA.P_mo_416863.integrable_testFun_mul_cdf ν φ)
  have hint_ψ₀g : MeasureTheory.Integrable (fun t => ψ₀ t * g t) MeasureTheory.volume := by
    have hsub : (fun t => ψ₀ t * g t) =
        (fun t => ψ₀ t * μ.real (Set.Iic t) - ψ₀ t * ν.real (Set.Iic t)) := by
      ext t; simp [g, mul_sub]
    rw [hsub]
    exact (OMA.P_mo_416863.integrable_testFun_mul_cdf μ ψ₀).sub
      (OMA.P_mo_416863.integrable_testFun_mul_cdf ν ψ₀)
  have hint_χg : ∫ t, χ t * g t = (∫ t, φ t * g t) - I * ∫ t, ψ₀ t * g t := by
    have hcoe : ∀ t, χ t * g t = φ t * g t - I * (ψ₀ t * g t) := fun t => by
      change (φ t - I * ψ₀ t) * g t = φ t * g t - I * (ψ₀ t * g t)
      ring
    simp_rw [hcoe]
    rw [MeasureTheory.integral_sub hint_φg (hint_ψ₀g.const_mul I),
      MeasureTheory.integral_const_mul]
  have hint_φf : ∫ t, φ t * (g t + c) = (∫ t, φ t * g t) + I * c := by
    simp_rw [mul_add]
    rw [MeasureTheory.integral_add hint_φg (hφ_int.mul_const c),
      MeasureTheory.integral_mul_const]
  linarith
