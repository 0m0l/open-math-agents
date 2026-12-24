import OMAReductions.R_mo_109443_R1
import Mathlib

/-! Fourier kernels for fractional powers: two convergent radial expansions and their local Abel limits.

Source: https://mathoverflow.net/questions/109443. Registered statement by @samuelmichelich; reduction by @bigdegenenergy.
-/
/- Separate radial and angular moments; calibrate the angular constants on the Gaussian. -/
open Filter MeasureTheory Set Metric
open scoped InnerProductSpace Topology
open OMA.S_mo_109443

noncomputable section

private def ang {n : ℕ} (x : Space n) (j : ℕ) : ℂ :=
  ∫ u : sphere (0 : Space n) 1, (⟪x,(u:Space n)⟫_ℝ : ℂ)^j ∂(volume : Measure (Space n)).toSphere

private theorem polar_moment {n : ℕ} [Nontrivial (Space n)] (x : Space n) (j : ℕ) (g : ℝ → ℂ) :
    ∫ ξ : Space n, (⟪x,ξ⟫_ℝ:ℂ)^j * g ‖ξ‖ =
     ang x j * ∫ r in Ioi (0 : ℝ), (r:ℂ)^(n-1+j) * g r := by
  let μ : Measure (Space n) := volume
  let h := homeomorphUnitSphereProd (Space n)
  let f := fun ξ : Space n => (⟪x,ξ⟫_ℝ:ℂ)^j * g ‖ξ‖
  let F := fun ur : sphere (0:Space n) 1 × Ioi (0:ℝ) =>
    (⟪x,(ur.1:Space n)⟫_ℝ:ℂ)^j * ((ur.2:ℝ):ℂ)^j * g ur.2
  have coord (y : ({0}ᶜ : Set (Space n))) : f y = F (h y) := by
    have hy : (y : Space n) ≠ 0 := y.property
    simp [f,F,h, real_inner_smul_right, mul_pow]
    left
    field_simp [norm_ne_zero_iff.mpr hy]
  calc
    _ = ∫ y : ({(0)}ᶜ : Set (Space n)), f y ∂(μ.comap (↑)) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton]
    _ = ∫ ur, F ur ∂(μ.toSphere.prod (.volumeIoiPow (n-1))) := by
        simp_rw [coord]
        simpa [h,finrank_euclideanSpace_fin] using
          μ.measurePreserving_homeomorphUnitSphereProd.integral_comp (Homeomorph.measurableEmbedding _) F
    _ = ang x j * ∫ r : Ioi (0:ℝ), ((r:ℝ):ℂ)^j * g r ∂.volumeIoiPow (n-1) := by
        simpa only [F ,mul_assoc,ang,μ] using
          (integral_prod_mul (μ := μ.toSphere) (ν := .volumeIoiPow (n-1))
            (fun u : sphere (0:Space n) 1 => (⟪x,(u:Space n)⟫_ℝ:ℂ)^j)
            (fun r : Ioi (0:ℝ) => ((r:ℝ):ℂ)^j * g r))
    _ = _ := by
        congr 1
        simp only [Measure.volumeIoiPow, ENNReal.ofReal]
        rw [integral_withDensity_eq_integral_smul]
        · rw [integral_subtype_comap measurableSet_Ioi (fun a : ℝ => Real.toNNReal (a ^ (n-1)) • ((a:ℂ)^j * g a))]
          apply setIntegral_congr_fun measurableSet_Ioi
          intro r hr
          dsimp only
          rw [NNReal.smul_def,Real.coe_toNNReal _ (pow_nonneg hr.out.le _),Complex.real_smul]
          push_cast
          rw [pow_add]; ring
        · exact (measurable_subtype_coe.pow_const _).real_toNNReal

private theorem positive_axis_ext {P Q : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P {w | 0 < w.re}) (hQ : DifferentiableOn ℂ Q {w | 0 < w.re})
    (hR : ∀ a : ℝ, 0 < a → P a = Q a) {z : ℂ} (hz : 0 < z.re) : P z = Q z := by
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcl : (1:ℂ) ∈ closure ({w | P w = Q w} \ {(1:ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let a := 1+ε/2
    have ha : 1 < a := by dsimp [a]; linarith
    refine ⟨(a:ℂ),⟨hR a (by linarith),?_⟩,?_⟩
    · intro hc
      have he : (a:ℂ) = 1 := hc
      have he' : a = 1 := by exact_mod_cast he
      linarith
    · rw [show (1:ℂ) = ((1:ℝ):ℂ) by norm_num,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : 1-a<0)]
      dsimp [a]; linarith
  exact (hP.analyticOnNhd ho).eqOn_of_preconnected_of_mem_closure (hQ.analyticOnNhd ho)
    (convex_halfSpace_re_gt 0).isPreconnected (by change 0 < (1:ℂ).re; norm_num) hcl hz

private theorem complexMoment (j : ℕ) {q : ℝ} (hq : 0 < q) {z : ℂ} (hz : 0 < z.re) :
    (∫ r in Ioi (0 : ℝ), (r:ℂ)^j * Complex.exp (-z * (r^q:ℝ))) =
      z ^ ((-((j:ℝ)+1)/q:ℝ):ℂ) * ((1/q * Real.Gamma (((j:ℝ)+1)/q)):ℝ) := by
  let F := fun (w : ℂ) (r : ℝ) => (r:ℂ)^j * Complex.exp (-w * (r^q:ℝ))
  let D := fun (w : ℂ) (r : ℝ) => F w r * (-(r^q:ℝ):ℂ)
  have fmeas (w : ℂ) : AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) := by dsimp [F]; fun_prop
  have dmeas (w : ℂ) : AEStronglyMeasurable (D w) (volume.restrict (Ioi 0)) := by dsimp [D,F]; fun_prop
  have f_norm (w : ℂ) {r : ℝ} (hr : 0 < r) : ‖F w r‖ = r^j * Real.exp (-w.re * r^q) := by
    simp [F,Complex.norm_exp,Complex.mul_re, Real.norm_eq_abs, abs_of_pos hr]
  have major (s : ℝ) (hs : -1 < s) {a : ℝ} (ha : 0 < a) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow hs hq ha
  apply positive_axis_ext (P := fun w => ∫ r in Ioi (0:ℝ), F w r) (Q := fun w => w ^ ((-((j:ℝ)+1)/q:ℝ):ℂ) * ((1/q * Real.Gamma (((j:ℝ)+1)/q)):ℝ)) _ _ _ hz
  · intro w hw
    change 0 < w.re at hw
    let U := {u : ℂ | w.re/2 < u.re}
    have hU : U ∈ 𝓝 w := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by change w.re/2 < w.re; linarith)
    have hI : IntegrableOn (F w) (Ioi 0) := by
      apply (integrable_norm_iff (fmeas w)).mp
      apply (major j (by linarith [Nat.cast_nonneg (α:=ℝ) j]) hw).congr
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
      rw [f_norm w hr, Real.rpow_natCast]
    have hbound : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), ∀ v ∈ U, ‖D v r‖ ≤
        r ^ ((j:ℝ)+q) * Real.exp (-(w.re/2) * r^q) := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr v hv
      have hr' : 0 < r := hr
      rw [show ‖D v r‖ = ‖F v r‖ * ‖(-((r^q : ℝ):ℂ))‖ by simp [D], f_norm v hr',
        norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr'.le _),
        Real.rpow_add hr', Real.rpow_natCast, mul_right_comm]
      gcongr
      exact le_of_lt hv
    have hd (r : ℝ) (v : ℂ) : HasDerivAt (fun v => F v r) (D v r) v := by
      simpa [F,D,mul_assoc] using ((hasDerivAt_id v).neg.mul_const ((r^q:ℝ):ℂ)).cexp.const_mul ((r:ℂ)^j)
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
      (Eventually.of_forall fmeas) hI (dmeas w) hbound
      (major ((j:ℝ)+q) (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (half_pos hw))
      (ae_of_all _ fun r v _ => hd r v)
    exact h.2.differentiableAt.differentiableWithinAt
  · intro w hw
    exact ((differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).mul_const _).differentiableWithinAt
  · intro a ha
    have h := integral_rpow_mul_exp_neg_mul_rpow hq (by have := Nat.cast_nonneg (α:=ℝ) j; linarith : -1 < (j:ℝ)) ha
    rw [← Complex.ofReal_cpow ha.le, ← Complex.ofReal_mul, ← mul_assoc, ← h, ← integral_complex_ofReal]
    congr 1
    ext r
    simp [F,Real.rpow_natCast,Complex.ofReal_exp]
end
/- Above order one the Fourier exponential may be expanded under the integral. -/
open Filter MeasureTheory Set Metric
open scoped InnerProductSpace Topology
open OMA.S_mo_109443

noncomputable section

private theorem decayMajor {n : ℕ} [Nontrivial (Space n)] {q b K : ℝ}
    (hq : 1 < q) (hb : 0 < b) (hK : 0 ≤ K) :
    Integrable (fun ξ : Space n => Real.exp (K * ‖ξ‖ - b * ‖ξ‖^q)) := by
  obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop (sub_pos.mpr hq)) (2*K/b)
  let A := max 1 T
  have hA : 0 < A := lt_of_lt_of_le one_pos (le_max_left _ _)
  have he (r : ℝ) (hr : 0 ≤ r) : K*r-b*r^q ≤ K*A - (b/2)*r^q := by
    rcases le_or_gt r A with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h hK, Real.rpow_nonneg hr q,
        mul_nonneg hb.le (Real.rpow_nonneg hr q)]
    · have h' := (div_le_iff₀ hb).mp <| hT r ((le_max_right 1 T).trans h.le)
      have hr' : 0 < r := hA.trans h
      rw [show r^q = r^(q-1)*r by rw [← Real.rpow_add_one hr'.ne', sub_add_cancel]]
      nlinarith [mul_le_mul_of_nonneg_right h' hr, mul_nonneg hK hA.le]
  have hi : Integrable (fun ξ : Space n => Real.exp (-(b/2) * ‖ξ‖^q)) := by
    apply (integrable_fun_norm_addHaar (volume : Measure (Space n))
      (f := fun r : ℝ => Real.exp (-(b/2)* r^q))).mpr
    let m := Module.finrank ℝ (Space n)-1
    have H := integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := (m:ℝ)) (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (by linarith : 0<q) (half_pos hb)
    simpa only [Real.rpow_natCast,smul_eq_mul,m] using H
  apply (hi.const_mul (Real.exp (K*A))).mono' (by fun_prop)
  filter_upwards [] with ξ
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _), ← Real.exp_add,Real.exp_le_exp]
  linarith [he ‖ξ‖ (norm_nonneg ξ)]

private theorem symmLaplace {n : ℕ} [Nontrivial (Space n)] (x : Space n)
    {q : ℝ} (hq : 1 < q) (t z : ℂ) (hz : 0 < z.re) :
    (∫ ξ : Space n, Complex.cosh (t*(⟪x,ξ⟫_ℝ:ℂ)) * dampedMultiplier q z ξ) =
      ∫ ξ : Space n, Complex.exp (t*(⟪x,ξ⟫_ℝ:ℂ)) * dampedMultiplier q z ξ := by
  let G := fun (s : ℂ) (ξ : Space n) => Complex.exp (s*(⟪x,ξ⟫_ℝ:ℂ)) * dampedMultiplier q z ξ
  have hi (s : ℂ) : Integrable (G s) := by
    apply (decayMajor hq hz (mul_nonneg (norm_nonneg s) (norm_nonneg x))).mono' (by dsimp [G,dampedMultiplier]; fun_prop)
    filter_upwards [] with ξ
    simp only [G,dampedMultiplier,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have ha := abs_real_inner_le_norm x ξ
    have hb := mul_le_mul (Complex.abs_re_le_norm s) ha (abs_nonneg _) (norm_nonneg _)
    rw [←abs_mul] at hb
    linarith [le_abs_self (s.re*⟪x,ξ⟫_ℝ)]
  have he : (∫ ξ, G (-t) ξ) = ∫ ξ, G t ξ := by
    have h' (ξ : Space n) : G (-t) ξ = G t (-ξ) := by simp [G,dampedMultiplier]
    simp_rw [h']
    exact integral_neg_eq_self (G t) volume
  have pt (ξ : Space n) : Complex.cosh (t*(⟪x,ξ⟫_ℝ:ℂ)) * dampedMultiplier q z ξ = (G t ξ + G (-t) ξ)/2 := by
    simp only [G,Complex.cosh,neg_mul]
    ring
  simp_rw [pt]
  rw [integral_div,integral_add (hi t) (hi (-t)),he]
  ring

private theorem coshMoments {n : ℕ} [Nontrivial (Space n)] (x : Space n) {q : ℝ} (hq : 1 < q)
    (t z : ℂ) (hz : 0 < z.re) :
    HasSum (fun k : ℕ => t^(2*k) / ((2*k).factorial : ℂ) *
        ∫ ξ : Space n, (⟪x,ξ⟫_ℝ:ℂ)^(2*k) * dampedMultiplier q z ξ)
      (∫ ξ : Space n, Complex.exp (t*(⟪x,ξ⟫_ℝ:ℂ)) * dampedMultiplier q z ξ) := by
  let F := fun (k : ℕ) (ξ : Space n) => (t*(⟪x,ξ⟫_ℝ:ℂ))^(2*k) / ((2*k).factorial:ℂ) * dampedMultiplier q z ξ
  let K := ‖t‖ * ‖x‖
  let B := fun (k : ℕ) (ξ : Space n) => (K*‖ξ‖)^(2*k) / ((2*k).factorial:ℝ) * Real.exp (-z.re*‖ξ‖^q)
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have H (ξ : Space n) := (Real.hasSum_cosh (K*‖ξ‖)).mul_right (Real.exp (-z.re*‖ξ‖^q))
  have hbound (k : ℕ) (ξ : Space n) : ‖F k ξ‖ ≤ B k ξ := by
    simp only [F,B,dampedMultiplier, norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.neg_re, K]
    gcongr ?_ * _
    gcongr ?_ / _
    apply pow_le_pow_left₀ (by positivity)
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x ξ) (norm_nonneg t)
  have hsum : Integrable (fun ξ : Space n => ∑' k, B k ξ) := by
    have hval (ξ : Space n) : (∑' k, B k ξ) = Real.cosh (K*‖ξ‖) * Real.exp (-z.re*‖ξ‖^q) := (H ξ).tsum_eq
    simp_rw [hval]
    apply (decayMajor hq hz hK).mono' (by fun_prop)
    filter_upwards [] with ξ
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.cosh_pos _).le (Real.exp_pos _).le), sub_eq_add_neg, ← neg_mul, Real.exp_add]
    gcongr
    rw [Real.cosh_eq]
    have hn := Real.exp_le_exp.mpr (neg_le_self (mul_nonneg hK (norm_nonneg ξ)))
    linarith
  have HS := hasSum_integral_of_dominated_convergence (μ:=volume) B (F:=F)
    (fun k => by dsimp [F,dampedMultiplier]; fun_prop) (fun k => ae_of_all _ (hbound k))
    (ae_of_all _ fun ξ => (H ξ).summable) hsum
    (ae_of_all _ fun ξ => (Complex.hasSum_cosh (t*(⟪x,ξ⟫_ℝ:ℂ))).mul_right (dampedMultiplier q z ξ))
  rw [← symmLaplace x hq t z hz]
  have hc (k : ℕ) : (∫ ξ, F k ξ) = t^(2*k) / ((2*k).factorial : ℂ) * ∫ ξ : Space n, (⟪x,ξ⟫_ℝ:ℂ)^(2*k) * dampedMultiplier q z ξ := by
    rw [← integral_const_mul]
    congr 1
    ext ξ
    simp [F,mul_pow]
    ring
  simpa only [hc] using HS
private theorem coeffUnique (c d : ℕ → ℂ) (f : ℂ → ℂ)
    (hc : ∀ t : ℂ, HasSum (fun k => c k*t^k) (f t))
    (hd : ∀ t : ℂ, HasSum (fun k => d k*t^k) (f t)) : c = d := by
  have H (a : ℕ → ℂ) (h : ∀ t : ℂ, HasSum (fun k => a k*t^k) (f t)) :
      HasFPowerSeriesAt f (.ofScalars ℂ a) 0 := by
    refine ⟨1, ?_, by norm_num, ?_⟩
    · have h1 : Summable (fun k => ‖a k‖) := by simpa using (h 1).summable.norm
      simpa using (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_summable (r:=1)
        (by simpa [FormalMultilinearSeries.ofScalars_norm] using h1)
    · intro t _
      simpa [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm] using h t
  exact FormalMultilinearSeries.ofScalars_series_injective ℂ ℂ ((H c hc).eq_formalMultilinearSeries (H d hd))

private theorem gaussianMom {n : ℕ} [Nontrivial (Space n)] (x : Space n) (k : ℕ) :
    (1 / ((2*k).factorial : ℂ)) * (∫ ξ : Space n, (⟪x,ξ⟫_ℝ:ℂ)^(2*k) * dampedMultiplier 2 1 ξ) =
      (Real.pi : ℂ)^((n:ℂ)/2) * (((‖x‖:ℂ)^2/4)^k / (k.factorial:ℂ)) := by
  let c := fun j : ℕ => 1/((2*j).factorial:ℂ) * ∫ ξ : Space n, (⟪x,ξ⟫_ℝ:ℂ)^(2*j) * dampedMultiplier 2 1 ξ
  let p := (Real.pi : ℂ)^((n:ℂ)/2)
  let r := (‖x‖:ℂ)^2/4
  let d := fun j : ℕ => p * (r^j / (j.factorial:ℂ))
  let f := fun u : ℂ => p * Complex.exp (u*r)
  have hc (u : ℂ) : HasSum (fun j => c j * u^j) (f u) := by
    obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (by decide : 0 < 2)
    have h := coshMoments x (by norm_num : (1:ℝ)<2) t 1 (by norm_num)
    have g := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num : 0 < (1:ℂ).re) t x
    have gg (ξ : Space n) : Complex.exp (t*(⟪x,ξ⟫_ℝ:ℂ)) * dampedMultiplier 2 1 ξ =
        Complex.exp (-(1:ℂ)*(‖ξ‖:ℂ)^2 + t*(⟪x,ξ⟫_ℝ:ℂ)) := by
      rw [dampedMultiplier,Real.rpow_two,Complex.ofReal_pow,←Complex.exp_add]
      congr 1; ring
    simp_rw [gg] at h
    rw [g] at h
    have hh (j : ℕ) : t^(2*j) / ((2*j).factorial : ℂ) * (∫ ξ : Space n, (⟪x,ξ⟫_ℝ:ℂ)^(2*j) * dampedMultiplier 2 1 ξ) =
        c j * (t^2)^j := by dsimp [c]; rw [pow_mul]; ring
    simp_rw [hh] at h
    simpa [f,p,r,finrank_euclideanSpace_fin,mul_div_assoc] using h
  have hd (u : ℂ) : HasSum (fun j => d j * u^j) (f u) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp (u*r)).mul_left p
    have hh (j : ℕ) : p * ((u*r)^j / (j.factorial:ℂ)) = d j * u^j := by dsimp [d]; rw [mul_pow]; ring
    simpa only [hh,f,Complex.exp_eq_exp_ℂ] using h
  exact congrFun (coeffUnique c d f hc hd) k
private theorem allMom {n : ℕ} (hn : 0 < n) [Nontrivial (Space n)] (x : Space n) (k : ℕ)
    {q : ℝ} (hq : 0 < q) (z : ℂ) (hz : 0 < z.re) :
    (∫ ξ : Space n, (⟪x,ξ⟫_ℝ:ℂ)^(2*k) * dampedMultiplier q z ξ) =
      ang x (2*k) * (z ^ ((-((n:ℝ)+2*k)/q:ℝ):ℂ) * ↑(1/q * Real.Gamma (((n:ℝ)+2*k)/q))) := by
  rw [show (fun ξ : Space n => (⟪x,ξ⟫_ℝ:ℂ)^(2*k) * dampedMultiplier q z ξ) =
      (fun ξ : Space n => (⟪x,ξ⟫_ℝ:ℂ)^(2*k) * Complex.exp (-z * (‖ξ‖^q:ℝ))) from rfl,
    polar_moment x (2*k) (fun r : ℝ => Complex.exp (-z*(r^q:ℝ))), complexMoment (n-1+2*k) hq hz]
  have h : ((n-1+2*k:ℕ):ℝ)+1 = n+2*k := by
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  rw [h]

private theorem above (n : ℕ) (hn : 0 < n) {q : ℝ} (hq : 1 < q) (z : ℂ) (hz : 0 < z.re)
    (x : Space n) :
    HasSum (fun k : ℕ => radialTermAbove n q z ‖x‖ k)
      ((1/(2*Real.pi)^n:ℝ) * ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ) := by
  let : Nontrivial (Space n) := Module.nontrivial_of_finrank_pos
    (by simpa [finrank_euclideanSpace_fin] using hn : 0 < Module.finrank ℝ (Space n))
  let C := ((1/(2*Real.pi)^n:ℝ):ℂ)
  have hh := (coshMoments x hq Complex.I z hz).mul_left C
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsq : Real.pi ^ n = (Real.pi ^ ((n : ℝ)/2))^2 := by
    rw [pow_two, ← Real.rpow_add Real.pi_pos, add_halves, Real.rpow_natCast]
  have ha : (1 / (2*Real.pi)^n : ℝ) * Real.pi^((n:ℝ)/2) =
      1 / (2^n * Real.pi^((n:ℝ)/2)) := by
    rw [mul_pow, hsq]; have hp : 0 < Real.pi ^ ((n : ℝ) / 2) := by positivity
    field_simp
  have piC : (Real.pi:ℂ)^((n:ℂ)/2) = ↑(Real.pi^((n:ℝ)/2)) := by
    rw [Complex.ofReal_cpow Real.pi_pos.le]; push_cast; rfl
  have hnorm : C * (Real.pi:ℂ)^((n:ℂ)/2) = ↑(1/(2^n * Real.pi^((n:ℝ)/2)):ℝ) := by
    rw [piC,← ha,Complex.ofReal_mul]
  have hcoeff (k : ℕ) : C * (Complex.I^(2*k) / ((2*k).factorial:ℂ) *
      ∫ ξ : Space n, (⟪x,ξ⟫_ℝ:ℂ)^(2*k) * dampedMultiplier q z ξ) =
      radialTermAbove n q z ‖x‖ k := by
    let a : ℝ := ((n:ℝ)+2*k)/q
    let b : ℝ := (n:ℝ)/2+k
    have hb : 0 < b := by dsimp [b]; positivity
    have bEq : ((n:ℝ)+2*k)/2 = b := by dsimp [b]; ring
    have hg : ((Real.Gamma b:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hb).ne'
    have hm := gaussianMom x k
    rw [allMom hn x k (by norm_num : (0:ℝ)<2) 1 (by norm_num),bEq,Complex.one_cpow,one_mul] at hm
    have hAng : ang x (2*k) / ((2*k).factorial:ℂ) =
        (Real.pi:ℂ)^((n:ℂ)/2) * (((‖x‖:ℂ)^2/4)^k/(k.factorial:ℂ)) * 2 / (Real.Gamma b:ℝ) := by
      push_cast at hm ⊢
      field_simp [hg] at hm ⊢
      linear_combination hm
    rw [allMom hn x k (lt_trans zero_lt_one hq) z hz,pow_mul,Complex.I_sq]
    change C * ((-1 : ℂ)^k / ((2*k).factorial:ℂ) * (ang x (2*k) * (z^((-((n:ℝ)+2*k)/q:ℝ):ℂ) * ↑(1/q * Real.Gamma a)))) = _
    have hexp : -((n:ℝ)+2*k)/q = -a := by dsimp [a]; ring
    rw [hexp]
    calc
      _ = C * ((-1:ℂ)^k * (ang x (2*k)/((2*k).factorial:ℂ)) * (z^(-(a:ℂ)) * ↑(1/q*Real.Gamma a))) := by push_cast; ring
      _ = (C*(Real.pi:ℂ)^((n:ℂ)/2)) * ((-(‖x‖:ℂ)^2/4)^k * 2 * ↑(Real.Gamma a) / (↑q * (k.factorial:ℂ) * ↑(Real.Gamma b))) * z^(-(a:ℂ)) := by
        rw [hAng]
        push_cast
        rw [show -(‖x‖:ℂ)^2/4 = -1*((‖x‖:ℂ)^2/4) by ring,mul_pow]
        ring
      _ = _ := by
        rw [hnorm]
        unfold radialTermAbove
        change _ = ((2/(2^n*Real.pi^((n:ℝ)/2)*q) * (-‖x‖^2/4)^k * Real.Gamma a / ((k.factorial:ℝ)*Real.Gamma b) : ℝ) : ℂ) * z^(-(a:ℂ))
        push_cast; ring
  simpa only [hcoeff,inversePhase,C] using hh
open scoped SchwartzMap

private theorem aboveNorm (n : ℕ) {q : ℝ} (hq : 1 < q) {z w : ℂ} (hw : 0 < ‖w‖)
    (hwz : ‖w‖ ≤ ‖z‖) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (k : ℕ) :
    ‖radialTermAbove n q z r k‖ ≤ ‖radialTermAbove n q w R k‖ := by
  let a := ((n:ℝ)+2*k)/q
  let c := 2/(2^n * Real.pi^((n:ℝ)/2) * q)
  let d := ((k.factorial:ℝ)* Real.Gamma ((n:ℝ)/2+k))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have sqle : r^2 ≤ R^2 := by gcongr
  change ‖((c * (-r^2/4)^k * Real.Gamma a / d : ℝ) : ℂ) * z^(-(a:ℂ))‖ ≤
    ‖((c * (-R^2/4)^k * Real.Gamma a / d : ℝ) : ℂ) * w^(-(a:ℂ))‖
  simp only [norm_mul,←Complex.ofReal_neg,Complex.norm_cpow_real,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_mul,abs_pow,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤4),abs_of_nonneg (sq_nonneg r),abs_of_nonneg (sq_nonneg R)]
  apply mul_le_mul _ (Real.rpow_le_rpow_of_nonpos hw hwz (neg_nonpos.mpr ha)) (by positivity) (by positivity)
  gcongr

private theorem aboveAbel (n : ℕ) (hn : 0 < n) {q : ℝ} (hq : 1 < q) (t : ℝ) (ht : t ≠ 0)
    (φ : 𝓢(Space n, ℂ)) (hφ : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => ∫ x : Space n, explicitKernel n q ((ε:ℂ)-Complex.I*(t:ℂ)) ‖x‖ * φ x)
      (𝓝[Ioi 0] 0) (𝓝 (∫ x : Space n, explicitKernel n q (-Complex.I*(t:ℂ)) ‖x‖ * φ x)) := by
  let : Nontrivial (Space n) := Module.nontrivial_of_finrank_pos
    (by simpa [finrank_euclideanSpace_fin] using hn : 0 < Module.finrank ℝ (Space n))
  let Z := fun p : ℝ => (p:ℂ) - Complex.I*(t:ℂ)
  have gs (p : ℝ) : Z p ∈ Complex.slitPlane := by apply Or.inr; simpa [Z] using ht
  have gabs (p : ℝ) : ‖((|t|:ℝ):ℂ)‖ ≤ ‖Z p‖ := by
    simpa [Z, Complex.norm_real, Real.norm_eq_abs] using Complex.abs_im_le_norm (Z p)
  let T := fun (k : ℕ) (u : ℝ × Space n) => radialTermAbove n q (Z u.1) ‖u.2‖ k
  have hc (k : ℕ) : Continuous (T k) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    let a : ℝ := ((n:ℝ) + 2*k)/q
    have hz : ContinuousAt (fun p : ℝ × Space n => Z p.1) u := by dsimp [Z]; fun_prop
    have hpow := hz.cpow (continuousAt_const (y := -(a:ℂ))) (gs u.1)
    apply ContinuousAt.mul _ hpow
    fun_prop (disch := positivity)
  have hct : Continuous (fun u : ℝ × Space n => ∑' k, T k u) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    let R := ‖u.2‖ + 1
    let U : Set (ℝ × Space n) := {v | ‖v.2‖ < R}
    have hU : U ∈ 𝓝 u := (isOpen_lt continuous_snd.norm continuous_const).mem_nhds (by dsimp [U,R]; linarith)
    obtain ⟨y,hy⟩ := exists_norm_eq (Space n) (show 0 ≤ R by dsimp [R]; positivity)
    have hsum := (above n hn hq (|t|:ℝ) (by simpa using abs_pos.mpr ht) y).summable.norm
    rw [hy] at hsum
    have H := continuousOn_tsum (s:=U) (f:=T) (fun k => (hc k).continuousOn) hsum (fun k v hv =>
      aboveNorm n hq (by simpa using abs_pos.mpr ht) (gabs v.1) (norm_nonneg v.2) (le_of_lt hv) k)
    exact (H u (by dsimp [U,R]; linarith)).continuousAt hU
  let F := fun (p : ℝ) (x : Space n) => explicitKernel n q (Z p) ‖x‖ * φ x
  have hF : Continuous (Function.uncurry F) := by
    change Continuous (fun u : ℝ × Space n => explicitKernel n q (Z u.1) ‖u.2‖ * φ u.2)
    simp only [explicitKernel,if_neg (not_lt.mpr hq.le),if_neg (ne_of_gt hq)]
    exact hct.mul (φ.continuous.comp continuous_snd)
  have hi : ContinuousOn (fun p => ∫ x, F p x) univ :=
    continuousOn_integral_of_compact_support hφ hF.continuousOn
      (fun p x _ hx => by simp [F, image_eq_zero_of_notMem_tsupport hx])
  simpa [ContinuousWithinAt,F,Z,neg_mul] using
    (continuousOn_univ.mp hi).continuousAt.continuousWithinAt (s:=Ioi 0) (x:=(0:ℝ))
end
/- Below order one, regularize with a Gaussian and identify each homogeneous Fourier coefficient by its Mellin integral. -/
open Filter MeasureTheory Set Metric
open scoped InnerProductSpace Topology
open OMA.S_mo_109443

noncomputable section

private def gHeat (p d : ℝ) (z : ℂ) : ℂ :=
  z ^ ((-p:ℝ):ℂ) * Complex.exp (-(d:ℂ)/z)

private theorem gdiff (p d : ℝ) {z : ℂ} (hz : 0 < z.re) : DifferentiableAt ℂ (gHeat p d) z := by
  let h : z ∈ Complex.slitPlane := Or.inl hz
  exact (differentiableAt_id.cpow_const h).mul
    (((differentiableAt_const _).div differentiableAt_id (Complex.slitPlane_ne_zero h)).cexp)

private theorem gbound (p d : ℝ) (hp : 0 ≤ p) (hd : 0 < d) {u : ℝ} (hu : 0 < u) (m : ℕ) :
    ‖iteratedDeriv m (gHeat p d) (u:ℂ)‖ ≤
      ((m.factorial:ℝ)*2^p*2^m) * u^(-p-(m:ℝ)) * Real.exp (-(d/8)/u) := by
  let R := u/2
  have hR : 0 < R := half_pos hu
  have reBound {w : ℂ} (h : ‖w-(u:ℂ)‖ ≤ R) : R ≤ w.re := by
    have H := (Complex.abs_re_le_norm (w-(u:ℂ))).trans h
    rw [Complex.sub_re,Complex.ofReal_re,abs_le] at H
    dsimp [R] at *; linarith
  have incl : closedBall (u:ℂ) R ⊆ {w : ℂ | 0 < w.re} := fun w hw =>
    hR.trans_le (reBound (mem_closedBall_iff_norm.mp hw))
  have hf : DiffContOnCl ℂ (gHeat p d) (ball (u:ℂ) R) :=
    DifferentiableOn.diffContOnCl_ball (fun z hz => (gdiff p d hz).differentiableWithinAt) incl
  have hC (w : ℂ) (hw : w ∈ sphere (u:ℂ) R) :
      ‖gHeat p d w‖ ≤ R^(-p) * Real.exp (-(d/8)/u) := by
    have he := mem_sphere_iff_norm.mp hw
    have hr := reBound he.le
    have hwlo : R ≤ ‖w‖ := hr.trans (Complex.re_le_norm _)
    have hwhi : ‖w‖ ≤ 2*u := by
      have h := norm_add_le (w-(u:ℂ)) (u:ℂ)
      rw [sub_add_cancel,he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu] at h
      dsimp [R] at h; linarith
    have hsq : 0 < ‖w‖^2 := sq_pos_of_pos (hR.trans_le hwlo)
    have hinv : 1/(8*u) ≤ w⁻¹.re := by
      rw [Complex.inv_re,Complex.normSq_eq_norm_sq]
      apply (div_le_div_iff₀ (by positivity) hsq).mpr
      dsimp [R] at hr
      have hsq' := sq_le_sq' (by linarith [norm_nonneg w] : -(2*u) ≤ ‖w‖) hwhi
      nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ 8*u by positivity)]
    simp only [gHeat,norm_mul,Complex.norm_cpow_real,Complex.norm_exp,div_eq_mul_inv,
      Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,zero_mul,sub_zero]
    apply mul_le_mul (Real.rpow_le_rpow_of_nonpos hR hwlo (neg_nonpos.mpr hp)) _ (by positivity) (by positivity)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left hinv hd.le
    simp only [one_div,mul_inv_rev] at h
    linarith
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hR hf hC
  refine h.trans_eq ?_
  dsimp [R]
  rw [Real.div_rpow hu.le (by norm_num), div_pow,Real.rpow_sub hu,Real.rpow_natCast,
    Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,←inv_pow]; ring

private theorem invSub {a d : ℝ} (ha : 0 < a) (hd : 0 < d) :
    IntegrableOn (fun s : ℝ => s^(-a-1)*Real.exp (-d/s)) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), s^(-a-1)*Real.exp (-d/s)) = d^(-a)*Real.Gamma a := by
  let f := fun y : ℝ => y^(a-1)*Real.exp (-d*y)
  have he {t : ℝ} (ht : 0 < t) :
      (|(-1:ℝ)| * t ^ ((-1:ℝ)-1)) • f (t^(-1:ℝ)) = t^(-a-1)*Real.exp (-d/t) := by
    dsimp [f]
    rw [abs_neg,abs_one, one_mul,←mul_assoc, ←Real.rpow_mul ht.le, ←Real.rpow_add ht]
    congr 2
    · ring
    · rw [Real.rpow_neg_one, div_eq_mul_inv]
  have hi : IntegrableOn f (Ioi 0) := by
    simpa [f,Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < a-1) one_pos hd
  constructor
  · have H := (integrableOn_Ioi_comp_rpow_iff f (by norm_num : (-1:ℝ)≠0)).mpr hi
    apply H.congr_fun _ measurableSet_Ioi
    intro t ht
    simpa [abs_neg] using he ht
  · calc
      _ = ∫ s in Ioi (0 : ℝ), (|(-1:ℝ)| * s^((-1:ℝ)-1)) • f (s^(-1:ℝ)) :=
        setIntegral_congr_fun measurableSet_Ioi (fun s hs => (he hs).symm)
      _ = ∫ s in Ioi (0 : ℝ), f s := integral_comp_rpow_Ioi f (by norm_num)
      _ = _ := by
        have h := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hd
        simpa [f,one_div,Real.inv_rpow hd.le,Real.rpow_neg hd.le] using h
private def GD (p d : ℝ) (m : ℕ) (u : ℝ) := iteratedDeriv m (gHeat p d) (u:ℂ)
private def GM (p d b : ℝ) (m : ℕ) :=
  ∫ u in Ioi (0 : ℝ), ((u^((m:ℝ)-b-1):ℝ):ℂ)*GD p d m u
private def gC (p : ℝ) (m : ℕ) : ℝ := (m.factorial:ℝ)*2^p*2^m

private theorem wBound (p d s : ℝ) (hp : 0 ≤ p) (hd : 0 < d) {u : ℝ} (hu : 0 < u) (m : ℕ) :
    ‖((u^s:ℝ):ℂ)*GD p d m u‖ ≤ gC p m * u^(s-p-(m:ℝ)) * Real.exp (-(d/8)/u) := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hu _)]
  refine (mul_le_mul_of_nonneg_left (gbound p d hp hd hu m) (Real.rpow_nonneg hu.le s)).trans_eq ?_
  rw [show s-p-(m:ℝ) = s + (-p-(m:ℝ)) by ring,Real.rpow_add hu]
  dsimp [gC]; ring

private theorem gdDer (p d : ℝ) (m : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (GD p d m) (GD p d (m+1) u) u := by
  have H : AnalyticOnNhd ℂ (gHeat p d) {w : ℂ | 0 < w.re} :=
    DifferentiableOn.analyticOnNhd (fun w hw => (gdiff p d hw).differentiableWithinAt)
      (isOpen_lt continuous_const Complex.continuous_re)
  have he := ((H.iterated_deriv m) (u:ℂ) hu).differentiableAt.hasDerivAt.comp_ofReal
  unfold GD
  simpa only [iteratedDeriv_succ,iteratedDeriv_eq_iterate] using he

private theorem wInt (p d b : ℝ) (hp : 0 < p) (hd : 0 < d) (hpb : 0 < p+b) (m : ℕ) :
    IntegrableOn (fun u : ℝ => ((u^((m:ℝ)-b-1):ℝ):ℂ)*GD p d m u) (Ioi 0) := by
  have h := (invSub hpb (show 0<d/8 by positivity)).1.const_mul (gC p m)
  apply h.mono' ?_ ?_
  · apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
    apply ContinuousOn.mul _ (fun u hu => (gdDer p d m hu).continuousAt.continuousWithinAt)
    intro u hu
    exact (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hu)))).continuousWithinAt
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    simpa only [show (m:ℝ)-b-1-p-m = -(p+b)-1 by ring,mul_assoc]
      using wBound p d ((m:ℝ)-b-1) hp.le hd hu m

private theorem gm_rec (p d b : ℝ) (hp : 0 < p) (hd : 0 < d) (hpb : 0 < p+b) (m : ℕ) :
    GM p d b (m+1) = -((m:ℝ)-b:ℝ) * GM p d b m := by
  let s := (m:ℝ)-b
  let f := fun u : ℝ => ((u^s:ℝ):ℂ)
  let f' := fun u : ℝ => ((s*u^(s-1):ℝ):ℂ)
  let g := GD p d m
  let g' := GD p d (m+1)
  have D (u : ℝ) (hu : u ∈ Ioi (0:ℝ)) : HasDerivAt f (f' u) u := by
    simpa [f,f',mul_comm] using ((Real.hasDerivAt_rpow_const (p:=s) (x:=u) (Or.inl (ne_of_gt hu))).ofReal_comp)
  have hi : IntegrableOn (f*g') (Ioi 0) := by
    simpa only [f,g',Pi.mul_def,Nat.cast_add,Nat.cast_one,show (m:ℝ)+1-b-1=s by dsimp [s]; ring] using wInt p d b hp hd hpb (m+1)
  have eqFG (u : ℝ) : f' u * g u = (s:ℂ)*(((u^(s-1):ℝ):ℂ)*GD p d m u) := by
    dsimp [f',g]; push_cast; ring
  have hi' : IntegrableOn (f'*g) (Ioi 0) := by
    simpa only [IntegrableOn,Pi.mul_def,eqFG,s] using (wInt p d b hp hd hpb m).const_mul (s:ℂ)
  have hb (u : ℝ) (hu : 0<u) : ‖(f*g) u‖ ≤ gC p m * (u^(-(p+b)) * Real.exp (-(d/8)/u)) := by
    simpa only [f,g,Pi.mul_apply,show s-p-(m:ℝ) = -(p+b) by dsimp [s]; ring,mul_assoc] using wBound p d s hp.le hd hu m
  have h0 : Tendsto (f*g) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun u => norm_nonneg _))
      (by filter_upwards [self_mem_nhdsWithin] with u hu; exact hb u hu)
    have L := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p+b) (d/8) (by positivity)).comp tendsto_inv_nhdsGT_zero
    have L' : Tendsto (fun u : ℝ => u^(-(p+b)) * Real.exp (-(d/8)/u)) (𝓝[>] 0) (𝓝 0) := by
      apply L.congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      dsimp
      rw [Real.inv_rpow (le_of_lt (show 0<u from hu)),Real.rpow_neg (le_of_lt (show 0<u from hu)),div_eq_mul_inv]
      rw [div_eq_mul_inv]
    simpa only [mul_zero] using L'.const_mul (gC p m)
  have hInf : Tendsto (f*g) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun u => norm_nonneg _)) ?_
      (by simpa only [mul_zero] using (tendsto_rpow_neg_atTop hpb).const_mul (gC p m))
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    refine (hb u hu).trans ?_
    have hp0 : 0 ≤ gC p m := by dsimp [gC]; positivity
    apply mul_le_mul_of_nonneg_left _ hp0
    apply mul_le_of_le_one_right (Real.rpow_nonneg hu.le _)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity : 0 ≤ d/8)) hu.le
  have IH := integral_Ioi_mul_deriv_eq_deriv_mul D (fun u hu => gdDer p d m hu) hi hi' h0 hInf
  change (∫ u in Ioi (0:ℝ), f u*g' u) = (0:ℂ)-0-∫ u in Ioi (0:ℝ), f' u*g u at IH
  simp_rw [eqFG] at IH
  rw [integral_const_mul] at IH
  simpa only [GM,f,g',Pi.mul_apply,Nat.cast_add,Nat.cast_one,show (m:ℝ)+1-b-1=s by dsimp [s]; ring,sub_zero,zero_sub,neg_mul] using IH

private theorem gm_zero (p d b : ℝ) (hd : 0 < d) (hp : 0<p+b) :
    GM p d b 0 = ((d^(-(p+b))*Real.Gamma (p+b):ℝ):ℂ) := by
  rw [← (invSub hp hd).2,← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only [GD]
  simp only [gHeat,Nat.cast_zero,zero_sub,iteratedDeriv_zero,Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg]
  rw [←Complex.ofReal_neg,←Complex.ofReal_cpow (le_of_lt (show 0<u from hu)),←mul_assoc,←Complex.ofReal_mul,←Real.rpow_add (show 0<u from hu),show -b-1+-p = -(p+b)-1 by ring]
open Filter MeasureTheory Set
open scoped Topology SchwartzMap InnerProductSpace
open OMA.S_mo_109443

private noncomputable def heat (n : ℕ) (z : ℂ) (r : ℝ) : ℂ :=
  (1 / (2 ^ n * Real.pi ^ ((n : ℝ) / 2)) : ℝ) *
    z ^ (-((n : ℝ) / 2 : ℝ) : ℂ) * Complex.exp (-(r : ℂ) ^ 2 / (4 * z))

private theorem scale_pi (n : ℕ) (z : ℂ) (hz : 0 < z.re) :
    (Real.pi / z : ℂ) ^ ((n : ℂ)/2) =
      (Real.pi ^ ((n : ℝ)/2) : ℝ) * z ^ (-((n : ℝ)/2 : ℝ) : ℂ) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hs : z ∈ Complex.slitPlane := Or.inl hz
  obtain ⟨ha,hz0⟩ := Complex.mem_slitPlane_iff_arg.mp hs
  rw [Complex.ofReal_cpow Real.pi_pos.le, div_eq_mul_inv (↑Real.pi : ℂ) z]
  push_cast
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hπ (inv_ne_zero hz0)),
    Complex.log_ofReal_mul Real.pi_pos (inv_ne_zero hz0), Complex.log_inv _ ha,
    Complex.cpow_def_of_ne_zero hπ, Complex.cpow_def_of_ne_zero hz0, ← Complex.exp_add]
  congr 1
  rw [← Complex.ofReal_log Real.pi_pos.le]
  ring

private theorem gauss (n : ℕ) (z : ℂ) (hz : 0 < z.re) (x : Space n) :
    heat n z ‖x‖ = (1 / (2 * Real.pi) ^ n : ℝ) *
      ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 2 z ξ := by
  have he : (∫ ξ : Space n, inversePhase x ξ * dampedMultiplier 2 z ξ) =
      (Real.pi / z : ℂ) ^ ((n : ℂ)/2) * Complex.exp (-(‖x‖ : ℂ)^2 / (4*z)) := by
    calc
      _ = ∫ ξ : Space n, Complex.exp (-z * (‖ξ‖ : ℂ) ^ 2 +
          Complex.I * (⟪x,ξ⟫_ℝ : ℂ)) := by
        apply integral_congr_ae
        filter_upwards [] with ξ
        simp only [inversePhase,dampedMultiplier,Real.rpow_two,Complex.ofReal_pow,← Complex.exp_add]
        rw [add_comm]
      _ = _ := by
        simpa only [Fintype.card_fin, Complex.I_sq, neg_one_mul] using
          GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace hz Complex.I x
  rw [he, scale_pi n z hz]
  have hsq : Real.pi ^ n = (Real.pi ^ ((n : ℝ)/2))^2 := by
    rw [pow_two, ← Real.rpow_add Real.pi_pos, add_halves, Real.rpow_natCast]
  have ha : (1 / (2*Real.pi)^n : ℝ) * Real.pi^((n:ℝ)/2) =
      1 / (2^n * Real.pi^((n:ℝ)/2)) := by
    rw [mul_pow, hsq]
    have hp : 0 < Real.pi ^ ((n : ℝ) / 2) := by positivity
    field_simp
  unfold heat
  rw [← ha, Complex.ofReal_mul]
  ring

private theorem weighted {n : ℕ} [Nontrivial (Space n)] (α q b : ℝ)
    (hα : 0 ≤ α) (hq : 0 < q) (hb : 0 < b) :
    Integrable (fun ξ : Space n => ‖ξ‖^α * Real.exp (-b*‖ξ‖^q)) := by
  apply (integrable_fun_norm_addHaar (volume : Measure (Space n))
    (f:=fun r : ℝ => r^α * Real.exp (-b*r^q))).mpr
  let m := Module.finrank ℝ (Space n)-1
  apply (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(m:ℝ)+α) (by linarith [Nat.cast_nonneg (α:=ℝ) m]) hq hb).congr_fun _ measurableSet_Ioi
  intro r hr
  simp only [Real.rpow_add (show 0<r from hr),Real.rpow_natCast,smul_eq_mul,m,mul_assoc]

private def J {n : ℕ} (x : Space n) (m : ℕ) (z : ℂ) : ℂ :=
 (1/(2*Real.pi)^n:ℝ) * ∫ ξ : Space n, inversePhase x ξ * (-(‖ξ‖:ℂ)^2)^m * dampedMultiplier 2 z ξ

private theorem JD {n : ℕ} [Nontrivial (Space n)] (x : Space n) (m : ℕ) (z : ℂ) (hz : 0 < z.re) :
    HasDerivAt (J x m) (J x (m+1) z) z := by
  let F := fun (k : ℕ) (w : ℂ) (ξ : Space n) => inversePhase x ξ * (-(‖ξ‖:ℂ)^2)^k * dampedMultiplier 2 w ξ
  have hn (k : ℕ) (w : ℂ) (ξ : Space n) : ‖F k w ξ‖ = ‖ξ‖^(2*k) * Real.exp (-w.re*‖ξ‖^2) := by
    simp only [F,inversePhase,dampedMultiplier,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,Real.exp_zero,one_mul,norm_pow,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_norm,Complex.neg_re,Real.rpow_two,pow_mul]
  have fm (k : ℕ) (w : ℂ) : Continuous (F k w) := by dsimp [F,inversePhase,dampedMultiplier]; fun_prop (disch := norm_num)
  have hi (k : ℕ) {w : ℂ} (hw : 0 < w.re) : Integrable (F k w) := by
    apply (integrable_norm_iff (fm k w).aestronglyMeasurable).mp
    simp_rw [hn]
    simpa only [Real.rpow_natCast,Real.rpow_two] using (weighted (n:=n) ((2*k:ℕ):ℝ) 2 w.re (by positivity) two_pos hw)
  let U := {w : ℂ | z.re/2 < w.re}
  have hU : U ∈ 𝓝 z := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by change z.re/2 < z.re; linarith)
  have bound : ∀ᵐ ξ : Space n ∂volume, ∀ w ∈ U, ‖F (m+1) w ξ‖ ≤ ‖ξ‖^(2*(m+1)) * Real.exp (-(z.re/2)*‖ξ‖^2) := by
    filter_upwards [] with ξ w hw
    rw [hn]; gcongr; exact le_of_lt hw
  have major := weighted (n:=n) ((2*(m+1):ℕ):ℝ) 2 (z.re/2) (by positivity) two_pos (half_pos hz)
  simp only [Real.rpow_natCast,Real.rpow_two] at major
  have D (ξ : Space n) (w : ℂ) : HasDerivAt (fun w => F m w ξ) (F (m+1) w ξ) w := by
    have H := ((hasDerivAt_id w).neg.mul_const ((‖ξ‖:ℂ)^2)).cexp.const_mul (inversePhase x ξ * (-(‖ξ‖:ℂ)^2)^m)
    convert! H using 1
    · simp [F,dampedMultiplier]
    · simp [F,dampedMultiplier,pow_succ]; ring
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    (Eventually.of_forall fun w => (fm m w).aestronglyMeasurable) (hi m hz)
    (fm (m+1) z).aestronglyMeasurable bound major (ae_of_all _ fun ξ w _ => D ξ w)
  exact H.2.const_mul _

private def hcN (n : ℕ) : ℝ := 1/(2^n * Real.pi^((n:ℝ)/2))
private theorem heatJ {n : ℕ} [Nontrivial (Space n)] (x : Space n) (m : ℕ) (z : ℂ) (hz : 0 < z.re) :
  J x m z = (hcN n:ℝ)*iteratedDeriv m (gHeat ((n:ℝ)/2) (‖x‖^2/4)) z := by
  let U := {w : ℂ | 0 < w.re}
  have hopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  induction m generalizing z with
  | zero =>
    have H := gauss n z hz x
    simp only [J,pow_zero,mul_one,iteratedDeriv_zero]
    rw [←H]
    unfold heat gHeat hcN
    have h : -(‖x‖:ℂ)^2/(4*z) = -((‖x‖^2/4:ℝ):ℂ)/z := by push_cast; ring
    rw [h, mul_assoc,Complex.ofReal_neg]
  | succ m IH =>
    have he : J x m =ᶠ[𝓝 z] (fun w => (hcN n:ℝ)*iteratedDeriv m (gHeat ((n:ℝ)/2) (‖x‖^2/4)) w) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact IH w hw
    have h := (JD x m z hz).congr_of_eventuallyEq he.symm
    rw [iteratedDeriv_succ]
    have hg : DifferentiableAt ℂ (iteratedDeriv m (gHeat ((n:ℝ)/2) (‖x‖^2/4))) z := by
      have A : AnalyticOnNhd ℂ (gHeat ((n:ℝ)/2) (‖x‖^2/4)) U :=
        DifferentiableOn.analyticOnNhd (fun w hw => (gdiff _ _ hw).differentiableWithinAt) hopen
      simpa only [iteratedDeriv_eq_iterate] using ((A.iterated_deriv m) z hz).differentiableAt
    exact h.unique (hg.hasDerivAt.const_mul _)
private def SM (p d b : ℝ) (m : ℕ) (e : ℝ) :=
  ∫ t in Ioi (0 : ℝ), ((t^((m:ℝ)-b-1):ℝ):ℂ)*GD p d m (e+t)

private theorem smCtrl (p d b : ℝ) (m : ℕ) (hp : 0<p) (hd : 0<d) (hpb : 0<p+b) (hm : 0 ≤ (m:ℝ)-b-1) :
    Tendsto (SM p d b m) (𝓝[>] 0) (𝓝 (GM p d b m)) ∧
    ∀ e : ℝ, 0 ≤ e → ‖SM p d b m e‖ ≤ gC p m * ((d/8)^(-(p+b)) * Real.Gamma (p+b)) := by
  let s := (m:ℝ)-b-1
  let F := fun (e u : ℝ) => (Ioi e).indicator (fun v => (((v-e)^s:ℝ):ℂ) * GD p d m v) u
  let B := fun u : ℝ => gC p m * (u^(-(p+b)-1)*Real.exp (-(d/8)/u))
  have hi : IntegrableOn B (Ioi 0) := (invSub hpb (by positivity : 0<d/8)).1.const_mul _
  have E (e : ℝ) (he : 0≤e) : SM p d b m e = ∫ u in Ioi (0:ℝ), F e u := by
    have H (t : ℝ) : (Ioi (0:ℝ)).indicator (fun u => ((u^s:ℝ):ℂ)*GD p d m (e+u)) t = F e (e+t) := by
      by_cases ht : 0<t
      · have hb : e<e+t := by linarith
        simp [F, ht,hb, Set.indicator, add_sub_cancel_left]
      · have hb : ¬e<e+t := by linarith
        simp [F, ht,hb, Set.indicator]
    calc
      _ = ∫ t, (Ioi (0:ℝ)).indicator (fun u => ((u^s:ℝ):ℂ)*GD p d m (e+u)) t := (integral_indicator measurableSet_Ioi).symm
      _ = ∫ t, F e (e+t) := by simp_rw [H]
      _ = ∫ t, F e t := integral_add_left_eq_self (F e) e
      _ = _ := by
        dsimp only [F]
        rw [integral_indicator measurableSet_Ioi,setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi he)]
  have bound (e : ℝ) (he : 0≤e) (u : ℝ) (hu : 0<u) : ‖F e u‖ ≤ B u := by
    by_cases h : e<u
    · simp only [F,Set.indicator_of_mem (show u ∈ Ioi e from h),norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos (sub_pos.mpr h) _)]
      refine (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (sub_nonneg.mpr h.le) (sub_le_self _ he) hm) (norm_nonneg (GD p d m u))).trans ?_
      simpa only [s,show (m:ℝ)-b-1-p-m = -(p+b)-1 by ring,mul_assoc,B,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hu _)] using wBound p d s hp.le hd hu m
    · simp only [F,Set.indicator_of_notMem (show u ∉ Ioi e from h),norm_zero,B]
      dsimp [gC]; positivity
  have meas (e : ℝ) (he : 0≤e) : AEStronglyMeasurable (F e) (volume.restrict (Ioi 0)) := by
    have h : ContinuousOn (fun u : ℝ => (((u-e)^s:ℝ):ℂ)*GD p d m u) (Ioi e) := by
      apply ContinuousOn.mul _ (fun u hu => (gdDer p d m (lt_of_le_of_lt he hu)).continuousAt.continuousWithinAt)
      intro u hu
      apply ContinuousAt.continuousWithinAt
      exact Complex.continuous_ofReal.continuousAt.comp ((Real.continuousAt_rpow_const _ _ (Or.inr hm)).comp (continuousAt_id.sub continuousAt_const))
    apply AEStronglyMeasurable.mono_measure _ Measure.restrict_le_self
    exact (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr (h.aestronglyMeasurable measurableSet_Ioi)
  constructor
  · have H := tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi 0)) (F:=F) (l:=𝓝[>] (0:ℝ)) B
      (by filter_upwards [self_mem_nhdsWithin] with e he; exact meas e (le_of_lt he))
      (by filter_upwards [self_mem_nhdsWithin] with e he; filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu; exact bound e (le_of_lt he) u hu)
      hi (f:=fun u => ((u^s:ℝ):ℂ)*GD p d m u) (by
        filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
        have h : ContinuousAt (fun e : ℝ => (((u-e)^s:ℝ):ℂ)*GD p d m u) 0 :=
          (Complex.continuous_ofReal.continuousAt.comp ((Real.continuousAt_rpow_const _ _ (Or.inr hm)).comp (continuousAt_const.sub continuousAt_id))).mul continuousAt_const
        have L := h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
        simp only [sub_zero] at L
        apply L.congr'
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<u from hu))] with e he
        simp only [F,Set.indicator_of_mem (show u ∈ Ioi e from he)])
    exact H.congr' (by filter_upwards [self_mem_nhdsWithin] with e he; exact (E e (le_of_lt he)).symm)
  · intro e he
    rw [E e he]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hF := hi.mono' (meas e he) (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu; exact bound e he u hu)
    refine (integral_mono_ae hF.norm hi (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu; exact bound e he u hu)).trans_eq ?_
    dsimp only [B]
    rw [integral_const_mul,(invSub hpb (show 0<d/8 by positivity)).2]

private theorem gm_normed (p d b : ℝ) (hp : 0<p) (hd : 0<d) (hb : 0≤b) (m : ℕ) :
    ((-1:ℂ)^m / (Real.Gamma ((m:ℝ)-b):ℝ)) * GM p d b m =
      (((Real.Gamma (-b))⁻¹ * d^(-(p+b)) * Real.Gamma (p+b):ℝ):ℂ) := by
  have hpb : 0<p+b := by linarith
  induction m with
  | zero =>
    rw [gm_zero p d b hd hpb]
    push_cast; simp only [pow_zero,zero_sub,one_div]; ring
  | succ m IH =>
    have h (s : ℝ) : ((Real.Gamma s:ℝ):ℂ)⁻¹ = (s:ℂ) * ((Real.Gamma (s+1):ℝ):ℂ)⁻¹ := by
      have H := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s:ℂ)
      simpa only [← Complex.ofReal_one,← Complex.ofReal_add, Complex.Gamma_ofReal] using H
    rw [gm_rec p d b hp hd hpb,pow_succ,← IH]
    push_cast
    rw [show (m:ℝ)+1-b=(m:ℝ)-b+1 by ring,div_eq_mul_inv,div_eq_mul_inv,h ((m:ℝ)-b)]
    push_cast; ring

private theorem inv_gam (b : ℝ) (hb : 0 ≤ b) :
    (Real.Gamma (-b))⁻¹ = -Real.sin (Real.pi*b) * Real.Gamma (1+b) / Real.pi := by
  have H := Real.Gamma_mul_Gamma_one_sub (-b)
  rw [sub_neg_eq_add,mul_neg,Real.sin_neg,div_neg] at H
  have hG := (Real.Gamma_pos_of_pos (by linarith : 0<1+b)).ne'
  by_cases hs : Real.sin (Real.pi*b) = 0
  · simp [hs,hG] at H ⊢
    exact H
  · have hGb : Real.Gamma (-b) ≠ 0 := by intro h; rw [h,zero_mul] at H; exact (neg_ne_zero.mpr (div_ne_zero Real.pi_ne_zero hs)) H.symm
    have HH : Real.Gamma (-b) * Real.Gamma (1+b) * Real.sin (Real.pi*b) = -Real.pi := by rw [H,neg_mul,div_mul_cancel₀ _ hs]
    rw [inv_eq_one_div, div_eq_div_iff hGb Real.pi_ne_zero]; linarith [HH]
private def RM {n : ℕ} (x : Space n) (b e : ℝ) : ℂ :=
 (1/(2*Real.pi)^n:ℝ) * ∫ ξ : Space n, inversePhase x ξ * ((‖ξ‖^(2*b)*Real.exp (-e*‖ξ‖^2):ℝ):ℂ)

private theorem scalarW (m : ℕ) {b e r : ℝ} (hb : b < m) (hr : 0<r) :
    (∫ t in Ioi (0 : ℝ), t^((m:ℝ)-b-1) * (r^(2*m)*Real.exp (-(e+t)*r^2))) =
      Real.Gamma ((m:ℝ)-b) * (r^(2*b) * Real.exp (-e*r^2)) := by
  let a := (m:ℝ)-b
  have H := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=a) (r:=r^2) (sub_pos.mpr hb) (sq_pos_of_pos hr)
  have he (t : ℝ) : t^((m:ℝ)-b-1) * (r^(2*m)*Real.exp (-(e+t)*r^2)) =
     (r^(2*m)*Real.exp (-e*r^2)) * (t^(a-1)*Real.exp (-(r^2*t))) := by
    rw [show -(e+t)*r^2 = -e*r^2 + -(r^2*t) by ring,Real.exp_add]; dsimp [a]; ring
  simp_rw [he]
  rw [integral_const_mul,H]
  have hpow : r^(2*m) * (1/r^2)^a = r^(2*b) := by
    rw [one_div,Real.inv_rpow (sq_nonneg _),←Real.rpow_neg (sq_nonneg _),←Real.rpow_natCast_mul hr.le,
      ←Real.rpow_natCast r (2*m),←Real.rpow_add hr]
    congr 1; dsimp [a]; push_cast; ring
  linear_combination Real.Gamma a * Real.exp (-e*r^2) * hpow

private theorem fracRM {n : ℕ} [Nontrivial (Space n)] (x : Space n) (m : ℕ) {b e : ℝ} (hb : 0 ≤ b) (hm : b < (m:ℝ)) (he : 0<e) :
    RM x b e = ((-1:ℂ)^m / (Real.Gamma ((m:ℝ)-b):ℝ)) * (hcN n:ℝ) *
      SM ((n:ℝ)/2) (‖x‖^2/4) b m e := by
  let C := ((1/(2*Real.pi)^n:ℝ):ℂ)
  let a := (m:ℝ)-b
  have ha : 0 < a := sub_pos.mpr hm
  let W := fun (t : ℝ) (r : ℝ) => t^(a-1) * (r^(2*m)*Real.exp (-(e+t)*r^2))
  let F := fun (t : ℝ) (ξ : Space n) => inversePhase x ξ * ((W t ‖ξ‖:ℝ):ℂ)
  have fm : Measurable (Function.uncurry F) := by dsimp [F,W,inversePhase,Function.uncurry]; fun_prop
  have normF (t : ℝ) (ht : 0<t) (ξ : Space n) : ‖F t ξ‖ = W t ‖ξ‖ := by
    simp only [F,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hn : ‖inversePhase x ξ‖=1 := by simp [inversePhase,Complex.norm_exp,Complex.mul_re]
    rw [hn,one_mul,abs_of_nonneg]; dsimp [W]; positivity
  have hrow (ξ : Space n) (hξ : ξ≠0) : (∫ t in Ioi (0:ℝ), ‖F t ξ‖) = Real.Gamma a * (‖ξ‖^(2*b)*Real.exp (-e*‖ξ‖^2)) :=
    (setIntegral_congr_fun measurableSet_Ioi (fun t ht => normF t ht ξ)).trans (scalarW m hm (norm_pos_iff.mpr hξ))
  have integr : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod volume) := by
    apply (integrable_prod_iff' fm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [volume.ae_ne (0:Space n)] with ξ hξ
      apply (integrable_norm_iff ((fm.comp measurable_prodMk_right).aestronglyMeasurable)).mp
      apply Integrable.of_integral_ne_zero
      change (∫ t in Ioi (0:ℝ), ‖F t ξ‖) ≠ 0
      rw [hrow ξ hξ]
      exact (mul_pos (Real.Gamma_pos_of_pos ha) (mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ) _) (Real.exp_pos _))).ne'
    · have h := (weighted (n:=n) (2*b) 2 e (by positivity) two_pos he).const_mul (Real.Gamma a)
      simp only [Real.rpow_two] at h
      apply h.congr
      filter_upwards [volume.ae_ne (0:Space n)] with ξ hξ
      exact (hrow ξ hξ).symm
  have left (ξ : Space n) (hξ : ξ≠0) : (∫ t in Ioi (0:ℝ), F t ξ) =
      (Real.Gamma a:ℝ) * (inversePhase x ξ * ((‖ξ‖^(2*b)*Real.exp (-e*‖ξ‖^2):ℝ):ℂ)) := by
    simp only [F,integral_const_mul,integral_complex_ofReal]
    rw [show (∫ t in Ioi (0:ℝ),W t ‖ξ‖) = _ from scalarW m hm (norm_pos_iff.mpr hξ),Complex.ofReal_mul]
    ring
  have right (t : ℝ) (ht : 0<t) : C*(∫ ξ, F t ξ) =
      (-1:ℂ)^m * (hcN n:ℝ) * (((t^(a-1):ℝ):ℂ)*GD ((n:ℝ)/2) (‖x‖^2/4) m (e+t)) := by
    have H := heatJ x m ((e+t:ℝ):ℂ) (by change 0<e+t; linarith)
    change C*(∫ ξ : Space n, inversePhase x ξ * (-(‖ξ‖:ℂ)^2)^m * dampedMultiplier 2 ((e+t:ℝ):ℂ) ξ) = (hcN n:ℝ)*GD ((n:ℝ)/2) (‖x‖^2/4) m (e+t) at H
    have HF (ξ : Space n) : F t ξ = ((-1:ℂ)^m * ((t^(a-1):ℝ):ℂ)) *
        (inversePhase x ξ * (-(‖ξ‖:ℂ)^2)^m * dampedMultiplier 2 ((e+t:ℝ):ℂ) ξ) := by
      rw [show (-(‖ξ‖:ℂ)^2)^m = (-1:ℂ)^m*((‖ξ‖:ℂ)^2)^m by rw [←mul_pow,neg_one_mul]]
      simp only [F,W,dampedMultiplier,Real.rpow_two,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,pow_mul]
      have hsign : (-1:ℂ)^m*(-1)^m=1 := by rw [←mul_pow]; norm_num
      linear_combination inversePhase x ξ * (↑(t^(a-1):ℝ)) * ((‖ξ‖:ℂ)^2)^m * Complex.exp (-(↑(e+t:ℝ):ℂ)*(‖ξ‖:ℂ)^2) * hsign.symm
    simp_rw [HF,integral_const_mul]
    linear_combination ((-1:ℂ)^m * ((t^(a-1):ℝ):ℂ)) * H
  have EQ : (Real.Gamma a:ℝ)*RM x b e =
      (-1:ℂ)^m * (hcN n:ℝ) * SM ((n:ℝ)/2) (‖x‖^2/4) b m e := by
    calc
      _ = C * ∫ ξ : Space n, ∫ t in Ioi (0:ℝ), F t ξ := by
        unfold RM
        rw [mul_left_comm,←integral_const_mul]
        congr 1
        exact integral_congr_ae (show ∀ᵐ ξ : Space n ∂volume, _ from by filter_upwards [volume.ae_ne (0:Space n)] with ξ hξ; exact (left ξ hξ).symm)
      _ = ∫ t in Ioi (0:ℝ), C * ∫ ξ : Space n, F t ξ := by rw [←integral_integral_swap integr,integral_const_mul]
      _ = _ := by rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => right t ht),integral_const_mul]; rfl
  have hg := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos ha).ne'
  change RM x b e = (-1:ℂ)^m / (Real.Gamma a:ℝ) * (hcN n:ℝ) * SM ((n:ℝ)/2) (‖x‖^2/4) b m e
  field_simp [hg]
  linear_combination EQ
private def mi (b : ℝ) : ℕ := ⌊b⌋₊+2

private theorem miRange {b : ℝ} (hb : 0 ≤ b) : b+1 < (mi b:ℝ) ∧ (mi b:ℝ) ≤ b+2 := by
  dsimp [mi];push_cast
  constructor <;> linarith [Nat.floor_le hb,Nat.lt_floor_add_one b]

private theorem rieszLim {n : ℕ} (hn : 0<n) [Nontrivial (Space n)] (x : Space n) (hx : x≠0) (b : ℝ) (hb : 0≤b) :
    Tendsto (RM x b) (𝓝[>] 0) (𝓝 (((hcN n * (Real.Gamma (-b))⁻¹ *
      (‖x‖^2/4)^(-((n:ℝ)/2+b)) * Real.Gamma ((n:ℝ)/2+b):ℝ):ℂ))) := by
  let p := (n:ℝ)/2
  let d := ‖x‖^2/4
  let m := mi b
  have hp : 0<p := by dsimp [p]; positivity
  have hd : 0<d := by dsimp [d]; positivity
  have hmb := (miRange hb).1
  have H := (smCtrl p d b m hp hd (by positivity) (by change 0 ≤ (mi b:ℝ)-b-1;linarith)).1
  have L := H.const_mul (((-1:ℂ)^m / (Real.Gamma ((m:ℝ)-b):ℝ)) * (hcN n:ℝ))
  have he : (((-1:ℂ)^m / (Real.Gamma ((m:ℝ)-b):ℝ)) * (hcN n:ℝ)) * GM p d b m =
      ((hcN n * (Real.Gamma (-b))⁻¹*d^(-(p+b))*Real.Gamma (p+b):ℝ):ℂ) := by
    rw [mul_right_comm,gm_normed p d b hp hd hb]
    push_cast; ring
  rw [he] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with e he
  exact (fracRM x m hb (by change b<(mi b:ℝ); linarith) he).symm

private theorem normRiesz {n : ℕ} (hn : 0<n) [Nontrivial (Space n)] (x : Space n) (hx : x≠0) :
    ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ (b e : ℝ), 0≤b → 0<e →
      ‖RM x b e‖ ≤ A * B^b * ((mi b).factorial:ℝ) * Real.Gamma ((n:ℝ)/2+b) := by
  let p := (n:ℝ)/2
  let d := ‖x‖^2/4
  have hp : 0<p := by dsimp [p]; positivity
  have hd : 0<d := by dsimp [d]; positivity
  have hd8 : 0<d/8 := by positivity
  have hC : 0<hcN n := by dsimp [hcN]; positivity
  obtain ⟨y,hy,hmin⟩ := Real.exists_isMinOn_Gamma_Ioi
  have hgy := Real.Gamma_pos_of_pos (zero_lt_one.trans hy.1)
  let A := hcN n * 2^p * (d/8)^(-p) * 4 / Real.Gamma y
  let B := 2*(d/8)⁻¹
  refine ⟨A,B, by dsimp [A];positivity,by dsimp [B];positivity,?_⟩
  intro b e hb he
  let m := mi b
  have ⟨hm1,hm2⟩ := miRange hb
  have hmb : 0 < (m:ℝ)-b := by dsimp [m]; linarith
  have H := (smCtrl p d b m hp hd (by positivity) (by change 0≤(mi b:ℝ)-b-1;linarith)).2 e he.le
  rw [fracRM x m hb (sub_pos.mp hmb) he,norm_mul,norm_mul,norm_div,norm_pow]
  simp only [norm_neg,norm_one,one_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,abs_of_pos (Real.Gamma_pos_of_pos hmb)]
  have hden : 1/Real.Gamma ((m:ℝ)-b) ≤ 1/Real.Gamma y :=
    one_div_le_one_div_of_le hgy (hmin hmb)
  have he2 : (2:ℝ)^m ≤ 4*2^b := by
    rw [←Real.rpow_natCast]
    calc
       _ ≤ (2:ℝ)^(b+2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm2
       _ = _ := by rw [Real.rpow_add (by norm_num),Real.rpow_two];ring
  have hgeo : (d/8)^(-(p+b)) = (d/8)^(-p) * ((d/8)⁻¹)^b := by
    rw [show -(p+b) = -p + -b by ring,Real.rpow_add hd8,Real.rpow_neg_eq_inv_rpow (d/8) b]
  have hB : B ^ b = (2:ℝ)^b * ((d/8)⁻¹)^b := Real.mul_rpow (by norm_num) (inv_nonneg.mpr hd8.le)
  calc
    _ ≤ (1/Real.Gamma y)*hcN n * (gC p m * ((d/8)^(-(p+b))*Real.Gamma (p+b))) := by gcongr
    _ ≤ (1/Real.Gamma y)*hcN n * (((m.factorial:ℝ)*2^p*(4*2^b)) * ((d/8)^(-(p+b))*Real.Gamma (p+b))) := by dsimp [gC];gcongr
    _ = _ := by rw [hgeo,hB]; dsimp [A,m,p];ring
private def Cut {n : ℕ} (x : Space n) (q : ℝ) (z : ℂ) (e : ℝ) :=
  ((1/(2*Real.pi)^n:ℝ):ℂ) * ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ * (Real.exp (-e*‖ξ‖^2):ℝ)

private theorem regSum {n : ℕ} [Nontrivial (Space n)] (x : Space n) {q : ℝ} (hq : 0<q) (hq' : q<1) (z : ℂ) {e : ℝ} (he : 0<e) :
    HasSum (fun k : ℕ => (-z)^k/(k.factorial:ℂ) * RM x (q*k/2) e) (Cut x q z e) := by
  let F := fun (k : ℕ) (ξ : Space n) => inversePhase x ξ * ((-z*((‖ξ‖^q:ℝ):ℂ))^k / (k.factorial:ℂ)) * (Real.exp (-e*‖ξ‖^2):ℝ)
  let B := fun (k : ℕ) (ξ : Space n) => (‖z‖*‖ξ‖^q)^k / (k.factorial:ℝ) * Real.exp (-e*‖ξ‖^2)
  have HB (ξ : Space n) : HasSum (fun k => B k ξ) (Real.exp (‖z‖*‖ξ‖^q)*Real.exp (-e*‖ξ‖^2)) := by
    simpa only [B,Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (‖z‖*‖ξ‖^q)).mul_right (Real.exp (-e*‖ξ‖^2))
  have hrpow (r : ℝ) (hr : 0≤r) : r^q ≤ 1+r := by
    rcases le_or_gt r 1 with h|h
    · linarith [Real.rpow_le_one hr h hq.le]
    · have h' := Real.rpow_le_rpow_of_exponent_le h.le hq'.le
      rw [Real.rpow_one] at h'; linarith
  have intB : Integrable (fun ξ : Space n => ∑' k, B k ξ) := by
    simp_rw [(HB _).tsum_eq]
    have H := (decayMajor (n:=n) (q:=2) (by norm_num) he (norm_nonneg z)).const_mul (Real.exp ‖z‖)
    simp only [Real.rpow_two] at H
    apply H.mono' (by fun_prop)
    filter_upwards [] with ξ
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _)),←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left (hrpow ‖ξ‖ (norm_nonneg ξ)) (norm_nonneg z)]
  have hs (ξ : Space n) : HasSum (fun k => F k ξ) (inversePhase x ξ * dampedMultiplier q z ξ * (Real.exp (-e*‖ξ‖^2):ℝ)) := by
    simpa only [F,dampedMultiplier,Complex.exp_eq_exp_ℂ] using
      (((NormedSpace.expSeries_div_hasSum_exp (-z*((‖ξ‖^q:ℝ):ℂ))).mul_left (inversePhase x ξ)).mul_right ((Real.exp (-e*‖ξ‖^2):ℝ):ℂ))
  have hnP (ξ : Space n) : ‖inversePhase x ξ‖=1 := by simp [inversePhase,Complex.norm_exp,Complex.mul_re]
  have hnorm (k : ℕ) (ξ : Space n) : ‖F k ξ‖ = B k ξ := by
    simp only [F,B,norm_mul,hnP,one_mul,norm_div,norm_pow,norm_neg,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg ξ) q),abs_of_pos (Real.exp_pos _)]
  have H := hasSum_integral_of_dominated_convergence (μ:=volume) B (F:=F)
    (fun k => by dsimp [F,inversePhase]; fun_prop) (fun k => ae_of_all _ (fun ξ => (hnorm k ξ).le))
    (ae_of_all _ (fun ξ => (HB ξ).summable)) intB (ae_of_all _ hs)
  let C := ((1/(2*Real.pi)^n:ℝ):ℂ)
  have heq (k : ℕ) : C*(∫ ξ : Space n, F k ξ) = (-z)^k/(k.factorial:ℂ) * RM x (q*k/2) e := by
    have pt (ξ : Space n) : F k ξ = (-z)^k/(k.factorial:ℂ) * (inversePhase x ξ * ((‖ξ‖^(2*(q*k/2))*Real.exp (-e*‖ξ‖^2):ℝ):ℂ)) := by
      rw [show 2*(q*(k:ℝ)/2)=q*(k:ℝ) by ring,Real.rpow_mul_natCast (norm_nonneg ξ)]
      simp only [F,mul_pow,Complex.ofReal_mul,Complex.ofReal_pow]
      ring
    simp_rw [pt,integral_const_mul]
    dsimp [RM,C];ring
  simpa only [heq,Cut] using H.mul_left C

private theorem cutLim {n : ℕ} [Nontrivial (Space n)] (x : Space n) {q : ℝ} (hq : 0<q) (z : ℂ) (hz : 0<z.re) :
    Tendsto (Cut x q z) (𝓝[>] 0) (𝓝 (((1/(2*Real.pi)^n:ℝ):ℂ) *
      ∫ ξ : Space n, inversePhase x ξ * dampedMultiplier q z ξ)) := by
  let f := fun ξ : Space n => inversePhase x ξ * dampedMultiplier q z ξ
  have hnorm (ξ : Space n) : ‖f ξ‖ = Real.exp (-z.re*‖ξ‖^q) := by
    simp [f,inversePhase,dampedMultiplier,Complex.norm_exp,Complex.mul_re]
  have hi := weighted (n:=n) 0 q z.re le_rfl hq hz
  simp only [Real.rpow_zero,one_mul] at hi
  let F := fun (e : ℝ) (ξ : Space n) => f ξ * (Real.exp (-e*‖ξ‖^2):ℝ)
  have H := tendsto_integral_filter_of_dominated_convergence (μ:=volume) (l:=𝓝[>] (0:ℝ)) (F:=F) (f:=f)
    (fun ξ => Real.exp (-z.re*‖ξ‖^q)) (Eventually.of_forall (fun e => by dsimp [F,f,inversePhase,dampedMultiplier];fun_prop))
    (by filter_upwards [self_mem_nhdsWithin] with e he; exact ae_of_all _ (fun ξ => by
          simp only [F,norm_mul,hnorm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt he)) (sq_nonneg _)))))
    hi (ae_of_all _ (fun ξ => by
      have h : ContinuousAt (fun e : ℝ => F e ξ) 0 := by dsimp [F];fun_prop
      simpa [ContinuousWithinAt,F] using h.continuousWithinAt (s:=Ioi 0)))
  exact H.const_mul _
end
/- Gamma bounds give a summable majorant independent of the heat cutoff. Normal convergence away from the origin gives the Abel limit. -/
open Filter MeasureTheory Set Metric
open scoped InnerProductSpace Topology
open OMA.S_mo_109443

noncomputable section

private theorem gammaSeries {p q L : ℝ} (hp : 0<p) (hq : 0<q) (hq' : q<1) (hL : 0≤L) :
    Summable (fun k : ℕ => Real.Gamma (p+q*k) * L^k / (k.factorial:ℝ)) := by
  let F := fun (k : ℕ) (u : ℝ) => (L*u^q)^k/(k.factorial:ℝ) * (u^(p-1)*Real.exp (-u))
  let G := fun u : ℝ => Real.exp (L*u^q)*(u^(p-1)*Real.exp (-u))
  have hs (u : ℝ) : HasSum (fun k => F k u) (G u) := by
    simpa [F,G,Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (L*u^q)).mul_right (u^(p-1)*Real.exp (-u))
  obtain ⟨T, hT⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop (sub_pos.mpr hq')) (2*L)
  let A := max 1 T
  have hA : 0<A := lt_of_lt_of_le one_pos (le_max_left _ _)
  have he (u : ℝ) (hu : 0<u) : L*u^q-u ≤ L*A^q-(1/2)*u := by
    rcases le_or_gt u A with h | h
    · nlinarith [mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.le h hq.le) hL]
    · have h' := mul_le_mul_of_nonneg_right (hT u ((le_max_right 1 T).trans h.le)) (Real.rpow_nonneg hu.le q)
      rw [←Real.rpow_add hu,sub_add_cancel,Real.rpow_one] at h'
      nlinarith [mul_nonneg hL (Real.rpow_nonneg hA.le q)]
  have hi : IntegrableOn G (Ioi 0) := by
    have H := (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=p-1) (b:=1/2) (by linarith) one_pos (by norm_num)).const_mul (Real.exp (L*A^q))
    apply H.mono' (by dsimp [G];fun_prop) ?_
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
    have h' := Real.exp_le_exp.mpr (he u hu)
    simp only [sub_eq_add_neg,Real.exp_add,←neg_mul] at h'
    simp only [G,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.rpow_nonneg (le_of_lt (show 0<u from hu)) _) (Real.exp_pos _).le)), Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg (le_of_lt (show 0<u from hu)) (p-1))]
  have H := hasSum_integral_of_dominated_convergence (μ:=volume.restrict (Ioi 0)) (F:=F) (f:=G) F
    (fun k => by dsimp [F]; fun_prop) (fun k => by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with u hu
      rw [Real.norm_eq_abs,abs_of_nonneg]; dsimp [F]; have : 0<u := hu; positivity)
    (ae_of_all _ (fun u => (hs u).summable)) (by simpa only [(hs _).tsum_eq,IntegrableOn] using hi)
    (ae_of_all _ hs)
  have hterm (k : ℕ) : (∫ u in Ioi (0 : ℝ), F k u) = Real.Gamma (p+q*k)*L^k/(k.factorial:ℝ) := by
    have hp' : 0<p+q*k := by positivity
    rw [Real.Gamma_eq_integral hp']
    rw [div_eq_mul_inv,mul_assoc,←integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hpow : (u^q)^k * u^(p-1) = u^(p+q*k-1) := by
      rw [← Real.rpow_mul_natCast (show 0≤u from le_of_lt hu), ← Real.rpow_add (show 0<u from hu)]
      congr 1;ring
    dsimp [F]
    rw [mul_pow,←hpow]; ring
  simpa only [hterm] using H.summable
private theorem majSum {n : ℕ} (hn : 0<n) [Nontrivial (Space n)] (x : Space n) (hx : x≠0)
    {q : ℝ} (hq : 0<q) (hq' : q<1) (z : ℂ) :
    ∃ B : ℕ → ℝ, Summable B ∧ ∀ (e : ℝ), 0<e → ∀ k : ℕ,
      ‖((-z)^k / (k.factorial:ℂ)) * RM x (q*k/2) e‖ ≤ B k := by
  obtain ⟨A,H,hA,hH,hbd⟩ := normRiesz hn x hx
  let p := (n:ℝ)/2
  have hp : 0<p := by dsimp [p]; positivity
  let b := fun k : ℕ => q*k/2
  let N := p+3
  let L := ‖z‖ * H^(q/2)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let B := fun k : ℕ => A*(L^k/(k.factorial:ℝ)) * ((mi (b k)).factorial:ℝ) * Real.Gamma (p+b k)
  refine ⟨B,?_,?_⟩
  · have hs := (gammaSeries (p:=2*N) (L:=L) (by dsimp [N]; positivity) hq hq' hL).mul_left (A*Real.sqrt Real.pi)
    apply hs.of_norm_bounded_eventually_nat
    have hlim : Tendsto b atTop atTop := by
      apply ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_mul_const (by positivity : 0<q/2)).congr
      intro k; dsimp [b];ring
    filter_upwards [hlim.eventually_ge_atTop 2] with k hk
    have hb : 0≤b k := by dsimp [b]; positivity
    have hmlo : (2:ℝ)≤ mi (b k) := by dsimp [mi];push_cast;linarith [Nat.cast_nonneg (α:=ℝ) ⌊b k⌋₊]
    have hm := (miRange hb).2
    have hD1 : ((mi (b k)).factorial:ℝ) ≤ Real.Gamma (N+b k) := by
      rw [←Real.Gamma_nat_eq_factorial]
      apply Real.Gamma_strictMonoOn_Ici.monotoneOn <;> simp only [mem_Ici,N] <;> linarith
    have hD2 : Real.Gamma (p+b k) ≤ Real.Gamma (N+b k+1/2) := by
      apply Real.Gamma_strictMonoOn_Ici.monotoneOn <;> simp only [mem_Ici,N] <;> linarith
    have hG : 0<Real.Gamma (p+b k) := Real.Gamma_pos_of_pos (by positivity)
    have hG' : 0<Real.Gamma (N+b k) := Real.Gamma_pos_of_pos (by dsimp [N];positivity)
    have hD := mul_le_mul hD1 hD2 hG.le hG'.le
    rw [Real.Gamma_mul_Gamma_add_half] at hD
    have htwo : (2:ℝ)^(1-2*(N+b k)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by dsimp [N];linarith)
    have hpos : 0 ≤ Real.Gamma (2*(N+b k)) := (Real.Gamma_pos_of_pos (by dsimp [N]; positivity)).le
    have hh := hD.trans <| mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hpos htwo) (Real.sqrt_nonneg _)
    have Hpos : 0 ≤ B k := by dsimp [B]; positivity
    rw [Real.norm_eq_abs,abs_of_nonneg Hpos]
    have h_arg : 2*(N+b k) = 2*N+q*k := by dsimp [b];ring
    rw [h_arg] at hh
    dsimp only [B]
    calc
      _ = (A*(L^k/(k.factorial:ℝ)))*(((mi (b k)).factorial:ℝ)*Real.Gamma (p+b k)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
  · intro e he k
    have hb : 0 ≤ b k := by dsimp [b];positivity
    have Hk := hbd (b k) e hb he
    have heq : H^(b k) = (H^(q/2))^k := by rw [←Real.rpow_mul_natCast hH.le]; dsimp [b];congr 1;ring
    simp only [norm_mul,norm_div,norm_pow,norm_neg,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left Hk (by positivity)).trans_eq ?_
    dsimp only [B,L,p]
    rw [heq,mul_pow]
    ring
private theorem belowFactor (n : ℕ) {q : ℝ} (hq : 0<q) (z : ℂ) {r : ℝ} (hr : 0<r) (k : ℕ) :
    let b := q*(k:ℝ)/2
    (-z)^k / (k.factorial:ℂ) * ((hcN n * (Real.Gamma (-b))⁻¹ *
      (r^2/4)^(-((n:ℝ)/2+b)) * Real.Gamma ((n:ℝ)/2+b):ℝ):ℂ) =
      radialTermBelow n q z r k := by
  let b := q*(k:ℝ)/2
  let p := (n:ℝ)/2
  have hb : 0≤b := by dsimp [b]; positivity
  have four : (4:ℝ)^p = (2:ℝ)^n := by
    rw [show (4:ℝ) = 2^(2:ℕ) by norm_num,←Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
    have H : ((2:ℕ):ℝ)*p = n := by dsimp [p];ring
    rw [H,Real.rpow_natCast]
  have hD : (r^2/4)^(-(p+b)) = (2:ℝ)^n * (4:ℝ)^b / r^((n:ℝ)+2*b) := by
    rw [Real.rpow_neg (by positivity),Real.div_rpow (sq_nonneg r) (by norm_num),inv_div,Real.rpow_add (by norm_num : (0:ℝ)<4),four,←Real.rpow_natCast_mul hr.le]
    congr 2; dsimp [p];ring
  have H : hcN n * (Real.Gamma (-b))⁻¹ * (r^2/4)^(-(p+b)) * Real.Gamma (p+b) /(k.factorial:ℝ) =
      -Real.sin (Real.pi*b) * Real.Gamma (1+b) * Real.Gamma (p+b) * 4^b /
      (Real.pi^(p+1) * (k.factorial:ℝ) * r^((n:ℝ)+2*b)) := by
    rw [inv_gam b hb,hD,Real.rpow_add_one Real.pi_ne_zero]
    dsimp [hcN,p]
    have hπ := (Real.rpow_pos_of_pos Real.pi_pos ((n:ℝ)/2)).ne'
    have hR := (Real.rpow_pos_of_pos hr ((n:ℝ)+2*b)).ne'
    field_simp [Real.pi_ne_zero,hπ,hR]
  change _ = ((_ : ℝ):ℂ)*(-z)^k
  rw [←H]
  push_cast; dsimp [p,b];ring

private theorem below (n : ℕ) (hn : 0<n) {q : ℝ} (hq : 0<q) (hq' : q<1) (z : ℂ) (hz : 0<z.re) (x : Space n) (hx : x≠0) :
    HasSum (fun k : ℕ => radialTermBelow n q z ‖x‖ (k+1))
      (((1/(2*Real.pi)^n:ℝ):ℂ)*∫ ξ : Space n, inversePhase x ξ*dampedMultiplier q z ξ) := by
  let : Nontrivial (Space n) := Module.nontrivial_of_finrank_pos
    (by simpa [finrank_euclideanSpace_fin] using hn : 0 < Module.finrank ℝ (Space n))
  let f := fun (e : ℝ) (k : ℕ) => (-z)^k/(k.factorial:ℂ)*RM x (q*k/2) e
  let g := fun k : ℕ => radialTermBelow n q z ‖x‖ k
  have hlim (k : ℕ) : Tendsto (fun e => f e k) (𝓝[>] 0) (𝓝 (g k)) := by
    simpa only [f,g,belowFactor n hq z (norm_pos_iff.mpr hx) k] using
      (rieszLim hn x (by assumption) (q*k/2) (by positivity)).const_mul ((-z)^k/(k.factorial:ℂ))
  obtain ⟨B,hB,hb⟩ := majSum hn x hx hq hq' z
  have hbd : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ k, ‖f e k‖ ≤ B k := by
    filter_upwards [self_mem_nhdsWithin] with e he; exact hb e he
  have hs : Summable g := hB.of_norm_bounded (fun k => le_of_tendsto (hlim k).norm <| hbd.mono fun e he => he k)
  have L := tendsto_tsum_of_dominated_convergence hB hlim hbd
  have L' : Tendsto (Cut x q z) (𝓝[>] 0) (𝓝 (∑' k, g k)) := by
    apply L.congr'
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (regSum x hq hq' z he).tsum_eq
  have he := tendsto_nhds_unique L' (cutLim x hq z hz)
  have H := (hasSum_nat_add_iff' (f:=g) 1).2 hs.hasSum
  rw [he] at H
  simpa [g,radialTermBelow] using H
open scoped SchwartzMap

private theorem belowNorm (n : ℕ) {q : ℝ} (hq : 0<q) {z w : ℂ} (hzw : ‖z‖ ≤ ‖w‖)
    {r δ : ℝ} (hδ : 0<δ) (hr : δ ≤ r) (k : ℕ) :
    ‖radialTermBelow n q z r k‖ ≤ ‖radialTermBelow n q w δ k‖ := by
  let b := q*(k:ℝ)/2
  let A := -Real.sin (Real.pi*b)*Real.Gamma (1+b)*Real.Gamma ((n:ℝ)/2+b)*4^b
  let C := Real.pi^((n:ℝ)/2+1)*(k.factorial:ℝ)
  let a := (n:ℝ)+2*b
  have ha : 0 ≤ a := by dsimp [a,b];positivity
  have hC : 0<C := by dsimp [C];positivity
  change ‖((A/(C*r^a):ℝ):ℂ)*(-z)^k‖ ≤ ‖((A/(C*δ^a):ℝ):ℂ)*(-w)^k‖
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs, norm_pow,norm_neg,abs_div,abs_of_pos (mul_pos hC (Real.rpow_pos_of_pos hδ _)),abs_of_pos (mul_pos hC (Real.rpow_pos_of_pos (hδ.trans_le hr) _))]
  apply mul_le_mul _ (pow_le_pow_left₀ (norm_nonneg _) hzw _) (by positivity) (by positivity)
  apply div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
  gcongr

private theorem belowAbel (n : ℕ) (hn : 0<n) {q : ℝ} (hq : 0<q) (hq' : q<1) (t : ℝ)
    (φ : 𝓢(Space n, ℂ)) (hφ : HasCompactSupport φ) (h0 : 0 ∉ tsupport φ) :
    Tendsto (fun ε : ℝ => ∫ x : Space n, explicitKernel n q ((ε:ℂ)-Complex.I*(t:ℂ)) ‖x‖ * φ x)
      (𝓝[Ioi 0] 0) (𝓝 (∫ x : Space n, explicitKernel n q (-Complex.I*(t:ℂ)) ‖x‖ * φ x)) := by
  let : Nontrivial (Space n) := Module.nontrivial_of_finrank_pos
    (by simpa [finrank_euclideanSpace_fin] using hn : 0 < Module.finrank ℝ (Space n))
  let Z := fun p : ℝ => (p:ℂ)-Complex.I*(t:ℂ)
  have hcZ : Continuous Z := by dsimp [Z];fun_prop
  let F := fun (e : ℝ) (x : Space n) => explicitKernel n q (Z e) ‖x‖ * φ x
  have hF : Continuous (Function.uncurry F) := by
    apply continuous_iff_continuousAt.mpr
    intro u
    by_cases hmem : u.2 ∈ tsupport φ
    · have hnx : u.2 ≠ 0 := by intro h; rw [h] at hmem; exact h0 hmem
      let δ := ‖u.2‖/2
      let R := ‖Z u.1‖+1
      have hδ : 0<δ := half_pos (norm_pos_iff.mpr hnx)
      have hR : 0<R := by dsimp [R]; positivity
      let U : Set (ℝ × Space n) := {v | δ < ‖v.2‖ ∧ ‖Z v.1‖ < R}
      have hu : u ∈ U := by dsimp [U,δ,R];constructor <;> linarith [norm_pos_iff.mpr hnx]
      have hU : U ∈ 𝓝 u := ((isOpen_lt continuous_const continuous_snd.norm).inter (isOpen_lt (hcZ.comp continuous_fst).norm continuous_const)).mem_nhds hu
      obtain ⟨y,hy⟩ := exists_norm_eq (Space n) hδ.le
      have hy0 : y ≠ 0 := norm_pos_iff.mp (by rwa [hy])
      have hsum := (below n hn hq hq' (R:ℂ) hR y hy0).summable.norm
      rw [hy] at hsum
      let T := fun (k : ℕ) (v : ℝ × Space n) => radialTermBelow n q (Z v.1) ‖v.2‖ (k+1)
      have hc (k : ℕ) : ContinuousOn (T k) U := by
        intro v hv
        apply ContinuousAt.continuousWithinAt
        let b := q*((k+1:ℕ):ℝ)/2
        let A := -Real.sin (Real.pi*b)*Real.Gamma (1+b)*Real.Gamma ((n:ℝ)/2+b)*4^b
        let a := (n:ℝ)+2*b
        let C := Real.pi^((n:ℝ)/2+1)*((k+1).factorial:ℝ)
        change ContinuousAt (fun v : ℝ × Space n => ((A/(C*‖v.2‖^a):ℝ):ℂ)*(-(Z v.1))^(k+1)) v
        have hvr : 0<‖v.2‖ := hδ.trans (show δ < ‖v.2‖ from hv.1)
        have hden : 0<C*‖v.2‖^a := by dsimp [C];positivity
        have hnrm : ContinuousAt (fun v : ℝ × Space n => ‖v.2‖) v := continuous_snd.norm.continuousAt
        have hpow : ContinuousAt (fun w : ℝ × Space n => ‖w.2‖^a) v :=
          (Real.continuousAt_rpow_const _ _ (Or.inl hvr.ne')).comp (f := fun w : ℝ × Space n => ‖w.2‖) hnrm
        have hr : ContinuousAt (fun w : ℝ × Space n => A / (C*‖w.2‖^a)) v :=
          continuousAt_const.div (continuousAt_const.mul hpow) hden.ne'
        exact (Complex.continuous_ofReal.continuousAt.comp hr).mul (((hcZ.comp continuous_fst).continuousAt.neg).pow _)
      have hts : ContinuousOn (fun v => ∑' k, T k v) U := continuousOn_tsum hc hsum (fun k v hv =>
        belowNorm n hq (by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] using hv.2.le) hδ hv.1.le (k+1))
      change ContinuousAt (fun v : ℝ × Space n => explicitKernel n q (Z v.1) ‖v.2‖ * φ v.2) u
      simp only [explicitKernel,if_pos hq']
      exact ((hts u hu).continuousAt hU).mul (φ.continuous.comp continuous_snd).continuousAt
    · apply (continuousAt_congr (g:=fun _ => (0:ℂ)) ?_).mpr continuousAt_const
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds ((isClosed_tsupport φ).isOpen_compl.mem_nhds hmem)] with v hv
      change explicitKernel n q (Z v.1) ‖v.2‖ * φ v.2 = 0
      rw [image_eq_zero_of_notMem_tsupport hv,mul_zero]
  have hi : ContinuousOn (fun p => ∫ x, F p x) univ :=
    continuousOn_integral_of_compact_support hφ hF.continuousOn
      (fun p x _ hx => by simp [F, image_eq_zero_of_notMem_tsupport hx])
  simpa [ContinuousWithinAt,F,Z,neg_mul] using
    (continuousOn_univ.mp hi).continuousAt.continuousWithinAt (s:=Ioi 0) (x:=(0:ℝ))
end
theorem OMA.solution : OMA.R_mo_109443_R1.H4 := by
  intro n hn q hq h1 _h2
  refine ⟨?_, ?_, ?_⟩
  · intro z hz x hlow hx
    exact below n hn hq hlow z hz x hx
  · intro z hz x hhigh
    exact above n hn hhigh z hz x
  · intro t ht φ hφ h0
    rcases lt_or_gt_of_ne h1 with hlo | hhi
    · exact belowAbel n hn hq hlo t φ hφ (h0 hlo)
    · exact aboveAbel n hn hhi t ht φ hφ
