import OMAStatements.S_mo_260045

namespace OMA.P_mo_260045

open OMA.S_mo_260045 MeasureTheory Metric Set Filter FourierTransform
open scoped FourierTransform ComplexConjugate RealInnerProductSpace SchwartzMap ContDiff

noncomputable section

private abbrev H := Lp (α := ℂ) ℂ 2

private lemma pl {f : ℂ → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2) :
    ⇑(𝓕 (h₂.toLp f) : H) =ᵐ[volume] 𝓕 f := by
  let u := h₂.toLp f
  have hcont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ h₁
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp (𝓕 u : H)).locallyIntegrable (by norm_num))
    hcont.locallyIntegrable
  intro g hgc hgs
  have h₀ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgs.comp_left rfl
  have h₀' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := h₀.toSchwartzMap h₀'
  have hdist := congrArg (fun T : TemperedDistribution ℂ ℂ => T φ) (Lp.fourier_toTemperedDistribution_eq u)
  have hs : (∫ x, (𝓕 (φ : ℂ → ℂ)) x • f x) = ∫ x, φ x • (𝓕 f) x := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℂ)
      Real.continuous_fourierChar continuous_inner φ.integrable h₁)
  calc
    _ = (Lp.toTemperedDistribution (𝓕 u : H)) φ := by simp [φ]
    _ = (Lp.toTemperedDistribution u) (𝓕 φ) := hdist.symm
    _ = ∫ x, (𝓕 (φ : ℂ → ℂ)) x • f x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [show u x = f x from hx]
      rfl
    _ = _ := by simpa [φ] using hs

private lemma radial (r : ℝ) {v w : ℂ} (h : ‖v‖ = ‖w‖) : 𝓕 (disk r) v = 𝓕 (disk r) w := by
  let A := (ℝ ∙ (v-w))ᗮ.reflection
  have ha : A v = w := Submodule.reflection_sub h
  have hd : disk r ∘ A = disk r := by
    ext x
    by_cases hx : ‖x‖ < r <;> simp [disk,Function.comp_def,mem_ball,dist_zero_right,hx]
  simpa only [hd,ha] using Real.fourier_comp_linearIsometry A (disk r) v

private lemma scaled {R : ℝ} (hR : 0 < R) (a : ℂ) :
    𝓕 (disk 1) (R • a) = ((R:ℂ)^2)⁻¹ * 𝓕 (disk R) a := by
  have hh (x : ℂ) : disk R (R • x) = disk 1 x := by
    have hlt : R * ‖x‖ < R ↔ ‖x‖ < 1 := by
      constructor <;> intro h <;> nlinarith
    have hm : R • x ∈ ball (0 : ℂ) R ↔ x ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hR] using hlt
    by_cases h : x ∈ ball (0 : ℂ) 1
    · simp only [disk,indicator_of_mem h,indicator_of_mem (hm.mpr h)]
    · simp only [disk,indicator_of_notMem h,indicator_of_notMem (mt hm.mp h)]
  have hh' := Measure.integral_comp_smul_of_nonneg volume
    (fun x : ℂ => 𝐞 (-⟪x,a⟫) • disk R x) R (hR := hR.le)
  simp only [hh,real_inner_smul_left, Complex.finrank_real_complex] at hh'
  rw [Real.fourier_eq, Real.fourier_eq]
  simp_rw [real_inner_smul_right]
  convert hh' using 1
  simp [Complex.real_smul]

private lemma ker_eq {R : ℝ} (hR : 0 < R) {a : ℂ} (ha : a ≠ 0) :
    kernel (2*Real.pi*R) a = (R:ℂ)⁻¹ * 𝓕 (disk R) a := by
  have ht : 2*Real.pi*R*‖a‖ / (2*Real.pi) = R*‖a‖ := by field_simp
  have hr : 𝓕 (disk 1) ((R*‖a‖ : ℝ) : ℂ) = 𝓕 (disk 1) (R • a) := by
    apply radial
    simp [norm_smul,Real.norm_eq_abs,abs_of_pos hR,abs_of_nonneg (mul_nonneg hR.le (norm_nonneg a))]
  rw [kernel,besselOne,ht,hr,scaled hR]
  push_cast
  field_simp [hR.ne',ha]


private def phase (s : ℝ) : ℂ := (𝐞 s : Circle)

private lemma phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  simp only [phase,AddChar.map_add_eq_mul,Circle.coe_mul]

private lemma phase_conj (t : ℝ) : conj (phase t) = phase (-t) := by
  simp only [phase,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

private def modDisk (R : ℝ) (k x : ℂ) : ℂ := phase ⟪x,k⟫ * disk R x

private lemma mod_ind (R : ℝ) (k : ℂ) : modDisk R k =
    (ball (0:ℂ) R).indicator (fun x => phase ⟪x,k⟫) := by
  ext x
  by_cases h : x ∈ ball (0:ℂ) R <;> simp [modDisk,disk,h]

private lemma mod_Lp (R : ℝ) (k : ℂ) (p : ENNReal) : MemLp (modDisk R k) p := by
  have hc : Continuous (fun x : ℂ => phase ⟪x,k⟫) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
  rw [mod_ind]
  refine (memLp_indicator_const (s := ball (0:ℂ) R) p measurableSet_ball (1:ℝ) (Or.inr measure_ball_ne_top)).mono' 
    (hc.aestronglyMeasurable.indicator measurableSet_ball) ?_
  filter_upwards with x
  by_cases h : x ∈ ball (0:ℂ) R <;> simp [h,phase,Circle.norm_coe]

private lemma mod_F (R : ℝ) (k a : ℂ) :
    conj (𝓕 (modDisk R k) a) = 𝓕 (disk R) (k-a) := by
  simp only [Real.fourier_eq,← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  change conj (phase (-⟪x,a⟫) * (phase ⟪x,k⟫ * disk R x)) =
    phase (-⟪x,k-a⟫) * disk R x
  have hd : conj (disk R x) = disk R x := by
    by_cases h : x ∈ ball (0:ℂ) R <;> simp [disk,h]
  rw [map_mul,map_mul,phase_conj,phase_conj,hd,neg_neg,← mul_assoc,← phase_add,inner_sub_right]
  congr 2
  ring

private lemma sqnorm (f : H) : (∫ x, ‖f x‖^2) = ‖f‖^2 := by
  have he := MeasureTheory.L2.inner_def (𝕜 := ℂ) f f
  simp only [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, integral_ofReal] at he
  exact_mod_cast he.symm

private lemma cut_norm {s : Set ℂ} (hs : MeasurableSet s) (f : H) :
    ‖((Lp.memLp f).indicator hs).toLp (s.indicator (⇑f))‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [((Lp.memLp f).indicator hs).coeFn_toLp] with x hx
  rw [hx]
  by_cases h : x ∈ s <;> simp [h]

private lemma conv_repr {R : ℝ} (hR : 0 < R) (v : H)
    (hv : ⇑v =ᵐ[volume] exterior.indicator (𝓕 (disk R))) (k : ℂ) :
    IntegrableOn (fun a => kernel (2*Real.pi*R) a * kernel (2*Real.pi*R) (k-a)) exterior ∧
    conv (2*Real.pi*R) k = ((R:ℂ)⁻¹)^2 * 𝓕 ((ball (0:ℂ) R).indicator (⇑(𝓕⁻ v : H))) k := by
  classical
  let hm := mod_Lp R k 2
  let m : H := hm.toLp (modDisk R k)
  have hext : MeasurableSet exterior := measurableSet_le measurable_const continuous_norm.measurable
  have hmF : ⇑(𝓕 m : H) =ᵐ[volume] 𝓕 (modDisk R k) :=
    pl (memLp_one_iff_integrable.mp (mod_Lp R k 1)) hm
  have he : exterior.indicator (fun a => kernel (2*Real.pi*R) a * kernel (2*Real.pi*R) (k-a)) =ᵐ[volume]
      (fun a => ((R:ℂ)⁻¹)^2 * inner ℂ ((𝓕 m : H) a) (v a)) := by
    filter_upwards [hv,hmF,Measure.ae_ne (volume : Measure ℂ) 0,Measure.ae_ne (volume : Measure ℂ) k] with a hva hma ha hak
    rw [hva,hma,RCLike.inner_apply,mod_F]
    by_cases ha' : a ∈ exterior
    · rw [indicator_of_mem ha',indicator_of_mem ha',ker_eq hR ha,ker_eq hR (sub_ne_zero.mpr hak.symm)]
      ring
    · simp [ha']
  have hi := (L2.integrable_inner (𝕜 := ℂ) (𝓕 m : H) v).const_mul (((R:ℂ)⁻¹)^2)
  refine ⟨(integrable_indicator_iff hext).mp (hi.congr he.symm), ?_⟩
  rw [conv,← integral_indicator hext,integral_congr_ae he,integral_const_mul,← L2.inner_def]
  have hi' : inner ℂ (𝓕 m : H) v = inner ℂ m (𝓕⁻ v : H) := by
    simpa using Lp.inner_fourier_eq m (𝓕⁻ v : H)
  rw [hi',L2.inner_def,Real.fourier_eq]
  congr 1
  apply integral_congr_ae
  filter_upwards [hm.coeFn_toLp] with x hx
  rw [show m x = modDisk R k x from hx]
  by_cases h : x ∈ ball (0:ℂ) R
  · simp only [modDisk,disk,indicator_of_mem h,mul_one,RCLike.inner_apply,phase_conj]
    change (𝓕⁻ v : H) x * phase (-⟪x,k⟫) = phase (-⟪x,k⟫) * (𝓕⁻ v : H) x
    ring
  · simp [modDisk,disk,h]

private lemma estimate {R : ℝ} (hR : 0 < R) :
    (∀ k : ℂ, IntegrableOn (fun a => kernel (2*Real.pi*R) a * kernel (2*Real.pi*R) (k-a)) exterior) ∧
    IntegrableOn (fun k => ‖conv (2*Real.pi*R) k‖^2) exterior ∧
    (∫ k in exterior, ‖conv (2*Real.pi*R) k‖^2) ≤ Real.pi / R^2 := by
  have h₂ : MemLp (disk R) 2 := memLp_indicator_const _ measurableSet_ball _ (Or.inr measure_ball_ne_top)
  have h₁ : Integrable (disk R) := memLp_one_iff_integrable.mp
    (memLp_indicator_const 1 measurableSet_ball _ (Or.inr measure_ball_ne_top))
  let d : H := h₂.toLp (disk R)
  have hext : MeasurableSet exterior := measurableSet_le measurable_const continuous_norm.measurable
  let hd := (Lp.memLp (𝓕 d : H)).indicator hext
  let v : H := hd.toLp _
  have hv : ⇑v =ᵐ[volume] exterior.indicator (𝓕 (disk R)) := by
    filter_upwards [hd.coeFn_toLp,pl h₁ h₂] with x hx hfx
    change v x = _ 
    rw [show v x = _ from hx]
    by_cases h : x ∈ exterior
    · simpa only [indicator_of_mem h] using hfx
    · simp only [indicator_of_notMem h]
  let u : H := 𝓕⁻ v
  let s := ball (0:ℂ) R
  let hm := (Lp.memLp u).indicator (s := s) measurableSet_ball
  let M : H := hm.toLp _
  have hmi : Integrable (s.indicator (⇑u)) := (integrable_indicator_iff measurableSet_ball).2
    (integrableOn_Lp_of_measure_ne_top u (by norm_num) measure_ball_ne_top)
  have hval : (fun k => ‖conv (2*Real.pi*R) k‖^2) =ᵐ[volume]
      (fun k => R⁻¹^4 * ‖(𝓕 M : H) k‖^2) := by
    filter_upwards [pl hmi hm] with k hk
    rw [(conv_repr hR v hv k).2,show (𝓕 M : H) k = _ from hk]
    simp only [norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    ring
  have hi : Integrable (fun k => ‖conv (2*Real.pi*R) k‖^2) :=
    (((Lp.memLp (𝓕 M : H)).norm.integrable_sq).const_mul _).congr hval.symm
  refine ⟨fun k => (conv_repr hR v hv k).1,hi.integrableOn,?_⟩
  apply (setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)).trans
  rw [integral_congr_ae hval,integral_const_mul,sqnorm,Lp.norm_fourier_eq]
  have hn : ‖M‖ ≤ ‖d‖ := calc
    ‖M‖ ≤ ‖u‖ := cut_norm measurableSet_ball u
    _ = ‖v‖ := by simpa [u] using (Lp.norm_fourier_eq u).symm
    _ ≤ ‖𝓕 d‖ := cut_norm hext (𝓕 d)
    _ = _ := Lp.norm_fourier_eq d
  have hdisk : ‖d‖^2 = R^2*Real.pi := by
    rw [← sqnorm]
    calc
      _ = ∫ x, s.indicator (fun _ => (1:ℝ)) x := by
        apply integral_congr_ae
        filter_upwards [h₂.coeFn_toLp] with x hx
        rw [show d x = disk R x from hx]
        by_cases h : x ∈ s <;> simp [disk,← show s = ball (0:ℂ) R from rfl,h]
      _ = _ := by simp [s, integral_indicator measurableSet_ball,Measure.real,Complex.volume_ball,hR.le]
  calc
    _ ≤ R⁻¹^4 * ‖d‖^2 := by gcongr
    _ = _ := by rw [hdisk]; field_simp

end

end OMA.P_mo_260045

open OMA.S_mo_260045 OMA.P_mo_260045 in
theorem OMA.solution : type_of% @OMA.S_mo_260045.main := by
  refine ⟨Real.pi*(2*Real.pi)^2,by positivity,fun ρ hρ => ?_⟩
  let R := ρ/(2*Real.pi)
  have hR : 0 < R := div_pos (by linarith) (by positivity)
  have he : 2*Real.pi*R = ρ := by dsimp [R]; field_simp
  obtain ⟨h₁,h₂,h₃⟩ := estimate hR
  rw [he] at h₁ h₂ h₃
  refine ⟨h₁,h₂,h₃.trans_eq ?_⟩
  dsimp [R]
  field_simp


