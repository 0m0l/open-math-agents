import OMAStatements.S_mo_297180
import Mathlib

/-!
# MO-297180: proof

Notation as in the statement: `a = dX φ z = Dφ(1)`, `b = dY φ z = Dφ(i)`.

* Clause 2 rests on two identities, valid for all vectors `a b`:
  `e - ω = ‖b - i a‖² / 2` and `e + ω = ‖b + i a‖² / 2`.
* Clause 1 is the Cauchy-Riemann equation `b = i a` (Mathlib) plus analytic ⇒ harmonic.
* Clause 3: for every real-linear functional `ℓ`, the real function `ℓ ∘ φ` is harmonic, so its
  complex partial `g_ℓ = ∂ₓ(ℓ∘φ) - i ∂ᵧ(ℓ∘φ)` is holomorphic (Mathlib).  With
  `w = b - i a` (the Cauchy-Riemann defect) one has, on `U`,
  `ℓ(w) + i ℓ(i w) = i g_ℓ - g_{ℓ(i ·)}`, a holomorphic function vanishing at every complex point.
  The identity theorem kills it on the connected set `U`; choosing `ℓ = Re⟪w(z), ·⟫` gives
  `w ≡ 0` on `U`, i.e. `φ` is holomorphic.
* Clause 4: at every point `b / a ∈ {i, -i}`; this quotient is continuous on the connected set
  `U`, hence constant; then Cauchy-Riemann holds for `f` or for `conj ∘ f`.
* Clause 5: `z ↦ (z, z̄)` is a real-linear map, harmonic by composition with the identity.
-/

namespace OMA.P_mo_297180

open Complex OMA.S_mo_297180 Topology Filter Set InnerProductSpace

section algebra

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma norm_I_smul (u : E) : ‖I • u‖ = ‖u‖ := by
  rw [norm_smul]; simp

lemma metric_I_self (u : E) : metric u (I • u) = 0 := by
  unfold metric
  rw [inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp [Complex.mul_re, ← ofReal_pow]

lemma re_inner_swap (u v : E) : (inner ℂ u v).re = (inner ℂ v u).re := by
  rw [← inner_conj_symm v u]; exact (Complex.conj_re _).symm

lemma energy_sub (a b : E) :
    (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 - kahlerForm a b = ‖b - I • a‖ ^ 2 / 2 := by
  rw [@norm_sub_sq ℂ, norm_I_smul]
  unfold kahlerForm metric
  rw [re_inner_swap (I • a) b]
  simp only [RCLike.re_to_complex]
  ring

lemma energy_add (a b : E) :
    (‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 + kahlerForm a b = ‖b + I • a‖ ^ 2 / 2 := by
  rw [@norm_add_sq ℂ, norm_I_smul]
  unfold kahlerForm metric
  rw [re_inner_swap (I • a) b]
  simp only [RCLike.re_to_complex]
  ring

theorem clause2 (φ : ℂ → E) (z : ℂ) :
    kahlerForm (dX φ z) (dY φ z) ≤ energy φ z ∧
    (kahlerForm (dX φ z) (dY φ z) = energy φ z ↔ IsComplexPoint φ z) ∧
    -energy φ z ≤ kahlerForm (dX φ z) (dY φ z) ∧
    (kahlerForm (dX φ z) (dY φ z) = -energy φ z ↔ IsAntiComplexPoint φ z) := by
  have h1 := energy_sub (dX φ z) (dY φ z)
  have h2 := energy_add (dX φ z) (dY φ z)
  have he : energy φ z = (‖dX φ z‖ ^ 2 + ‖dY φ z‖ ^ 2) / 2 := rfl
  have s1 := sq_nonneg ‖dY φ z - I • dX φ z‖
  have s2 := sq_nonneg ‖dY φ z + I • dX φ z‖
  refine ⟨by linarith, ⟨fun h => ?_, fun h => ?_⟩, by linarith, ⟨fun h => ?_, fun h => ?_⟩⟩
  · have h0 : ‖dY φ z - I • dX φ z‖ ^ 2 = 0 := by linarith
    have := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0)
    exact sub_eq_zero.mp this
  · have h0 : dY φ z - I • dX φ z = 0 := sub_eq_zero.mpr h
    rw [h0, norm_zero] at h1
    linarith
  · have h0 : ‖dY φ z + I • dX φ z‖ ^ 2 = 0 := by linarith
    have := norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h0)
    exact eq_neg_of_add_eq_zero_left this
  · have h0 : dY φ z + I • dX φ z = 0 := by
      unfold IsAntiComplexPoint at h; rw [h, neg_add_cancel]
    rw [h0, norm_zero] at h2
    linarith

end algebra

section clause1

theorem clause1 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (φ : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hd : DifferentiableOn ℂ φ U) :
    HarmonicOnNhd φ U ∧ ∀ z ∈ U, IsConformalAt φ z := by
  refine ⟨fun z hz => (hd.analyticAt (hU.mem_nhds hz)).harmonicAt, fun z hz => ?_⟩
  have hdz : DifferentiableAt ℂ φ z := hd.differentiableAt (hU.mem_nhds hz)
  have hY : dY φ z = I • dX φ z :=
    (differentiableAt_complex_iff_differentiableAt_real.1 hdz).2
  exact ⟨by rw [hY, norm_I_smul], by rw [hY, metric_I_self]⟩

end clause1

section clause3

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real-linear functional `w ↦ Re ⟪v, w⟫`. -/
noncomputable def reInner (v : E) : E →L[ℝ] ℝ :=
  Complex.reCLM.comp ((innerSL ℂ v).restrictScalars ℝ)

lemma reInner_apply (v w : E) : reInner v w = (inner ℂ v w).re := by
  simp [reInner]

/-- Multiplication by `i`, as a real-linear map. -/
noncomputable def mulI : E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℂ I

lemma mulI_apply (v : E) : mulI v = I • v := by
  simp [mulI]

/-- Cauchy-Riemann defect. -/
noncomputable def crDefect (φ : ℂ → E) (z : ℂ) : E := dY φ z - I • dX φ z

/-- Complex partial of a real function. -/
noncomputable def cpart (u : ℂ → ℝ) (z : ℂ) : ℂ := fderiv ℝ u z 1 - I * fderiv ℝ u z I

lemma cpart_comp (φ : ℂ → E) (ℓ : E →L[ℝ] ℝ) (z : ℂ) (hz : DifferentiableAt ℝ φ z) :
    cpart (ℓ ∘ φ) z = (ℓ (dX φ z) : ℂ) - I * (ℓ (dY φ z) : ℂ) := by
  have h : fderiv ℝ (ℓ ∘ φ) z = ℓ.comp (fderiv ℝ φ z) :=
    (ℓ.hasFDerivAt.comp z hz.hasFDerivAt).fderiv
  simp [cpart, h, dX, dY]

/-- The holomorphic witness `ℓ(w) + i ℓ(i w)`. -/
noncomputable def witness (φ : ℂ → E) (ℓ : E →L[ℝ] ℝ) (z : ℂ) : ℂ :=
  (ℓ (crDefect φ z) : ℂ) + I * (ℓ (I • crDefect φ z) : ℂ)

lemma witness_eq (φ : ℂ → E) (ℓ : E →L[ℝ] ℝ) (z : ℂ) (hz : DifferentiableAt ℝ φ z) :
    witness φ ℓ z = I * cpart (ℓ ∘ φ) z - cpart ((ℓ.comp mulI) ∘ φ) z := by
  rw [cpart_comp φ ℓ z hz, cpart_comp φ (ℓ.comp mulI) z hz]
  simp only [ContinuousLinearMap.comp_apply, mulI_apply, witness, crDefect, map_sub, smul_sub,
    smul_smul, I_mul_I, neg_one_smul, map_neg]
  push_cast
  ring_nf
  rw [I_sq]
  ring

lemma harmonic_diff {φ : ℂ → E} {z : ℂ} (h : HarmonicAt φ z) : DifferentiableAt ℝ φ z :=
  h.1.differentiableAt (by norm_num)

lemma witness_analytic (φ : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hφ : HarmonicOnNhd φ U)
    (ℓ : E →L[ℝ] ℝ) : AnalyticOnNhd ℂ (witness φ ℓ) U := by
  intro z hz
  have h1 : AnalyticAt ℂ (cpart (ℓ ∘ φ)) z :=
    HarmonicAt.analyticAt_complex_partial ((hφ z hz).comp_CLM ℓ)
  have h2 : AnalyticAt ℂ (cpart ((ℓ.comp mulI) ∘ φ)) z :=
    HarmonicAt.analyticAt_complex_partial ((hφ z hz).comp_CLM (ℓ.comp mulI))
  have h3 : AnalyticAt ℂ (fun y => I * cpart (ℓ ∘ φ) y - cpart ((ℓ.comp mulI) ∘ φ) y) z :=
    (analyticAt_const.mul h1).sub h2
  refine h3.congr ?_
  filter_upwards [hU.mem_nhds hz] with y hy
  exact (witness_eq φ ℓ y (harmonic_diff (hφ y hy))).symm

lemma witness_zero_of_complex {φ : ℂ → E} {z : ℂ} (h : IsComplexPoint φ z) (ℓ : E →L[ℝ] ℝ) :
    witness φ ℓ z = 0 := by
  have : crDefect φ z = 0 := sub_eq_zero.mpr h
  simp [witness, this]

theorem clause3a (φ : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hφ : HarmonicOnNhd φ U) (h : ∃ z₀ ∈ U, ∃ᶠ z in 𝓝[≠] z₀, IsComplexPoint φ z) :
    DifferentiableOn ℂ φ U := by
  obtain ⟨z₀, hz₀, hfr⟩ := h
  have hw : ∀ ℓ : E →L[ℝ] ℝ, EqOn (witness φ ℓ) 0 U := fun ℓ =>
    (witness_analytic φ U hU hφ ℓ).eqOn_zero_of_preconnected_of_frequently_eq_zero hUc hz₀
      (hfr.mono fun z hz => witness_zero_of_complex hz ℓ)
  intro z hz
  have hdef : crDefect φ z = 0 := by
    have h0 := hw (reInner (crDefect φ z)) hz
    have hre := congrArg Complex.re h0
    simp only [witness, Pi.zero_apply, add_re, ofReal_re, mul_re, I_re, ofReal_im, zero_mul,
      I_im, one_mul, sub_self, add_zero, zero_re, reInner_apply] at hre
    rw [inner_self_eq_norm_sq_to_K] at hre
    have : ‖crDefect φ z‖ ^ 2 = 0 := by
      rw [← hre]; simp [← ofReal_pow]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  have hd := harmonic_diff (hφ z hz)
  exact (differentiableAt_complex_iff_differentiableAt_real.2
    ⟨hd, sub_eq_zero.mp hdef⟩).differentiableWithinAt

theorem clause3b (φ : ℂ → E) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hφ : HarmonicOnNhd φ U)
    (h : ∃ V : Set ℂ, IsOpen V ∧ V.Nonempty ∧ V ⊆ U ∧ DifferentiableOn ℂ φ V) :
    DifferentiableOn ℂ φ U := by
  obtain ⟨V, hV, ⟨z₀, hz₀⟩, hVU, hd⟩ := h
  refine clause3a φ U hU hUc hφ ⟨z₀, hVU hz₀, ?_⟩
  have hev : ∀ᶠ z in 𝓝 z₀, IsComplexPoint φ z := by
    filter_upwards [hV.mem_nhds hz₀] with z hz
    exact (differentiableAt_complex_iff_differentiableAt_real.1
      (hd.differentiableAt (hV.mem_nhds hz))).2
  exact (hev.filter_mono nhdsWithin_le_nhds).frequently

end clause3

section clause4

lemma conformal_dichotomy (a b : ℂ) (ha : a ≠ 0) (hn : ‖a‖ = ‖b‖)
    (hm : (inner ℂ a b).re = 0) : b / a = I ∨ b / a = -I := by
  have hm' : a.re * b.re + a.im * b.im = 0 := by
    have h := hm
    simp [RCLike.inner_apply, Complex.mul_re] at h
    linarith
  have hn2 : a.re ^ 2 + a.im ^ 2 = b.re ^ 2 + b.im ^ 2 := by
    have := congrArg (fun r : ℝ => r ^ 2) hn
    simp only [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith [this]
  have hpos : 0 < a.re ^ 2 + a.im ^ 2 := by
    rcases (ne_or_eq a.re 0) with h | h
    · positivity
    · have : a.im ≠ 0 := by
        intro h'; exact ha (Complex.ext h h')
      positivity
  set s := a.re * b.im - a.im * b.re with hs
  have hss : s ^ 2 = (a.re ^ 2 + a.im ^ 2) ^ 2 := by
    have : s ^ 2 = (a.re ^ 2 + a.im ^ 2) * (b.re ^ 2 + b.im ^ 2)
        - (a.re * b.re + a.im * b.im) ^ 2 := by rw [hs]; ring
    rw [this, hm', ← hn2]; ring
  have hcases : s = a.re ^ 2 + a.im ^ 2 ∨ s = -(a.re ^ 2 + a.im ^ 2) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hss with h | h
    · exact Or.inl h
    · exact Or.inr h
  rcases hcases with h | h
  · left
    have e1 : (b.re + a.im) ^ 2 + (b.im - a.re) ^ 2 = 0 := by nlinarith [h, hn2]
    have r1 : b.re = -a.im := by nlinarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
    have r2 : b.im = a.re := by nlinarith [sq_nonneg (b.re + a.im), sq_nonneg (b.im - a.re)]
    rw [div_eq_iff ha]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, r1, r2]
  · right
    have e1 : (b.re - a.im) ^ 2 + (b.im + a.re) ^ 2 = 0 := by nlinarith [h, hn2]
    have r1 : b.re = a.im := by nlinarith [sq_nonneg (b.re - a.im), sq_nonneg (b.im + a.re)]
    have r2 : b.im = -a.re := by nlinarith [sq_nonneg (b.re - a.im), sq_nonneg (b.im + a.re)]
    rw [div_eq_iff ha]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, r1, r2]

theorem clause4 (f : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U)
    (hf : ContDiffOn ℝ 1 f U) (hc : ∀ z ∈ U, IsConformalAt f z ∧ dX f z ≠ 0) :
    DifferentiableOn ℂ f U ∨ DifferentiableOn ℂ (fun z => (starRingEnd ℂ) (f z)) U := by
  rcases U.eq_empty_or_nonempty with hE | ⟨x₀, hx₀⟩
  · left; rw [hE]; exact differentiableOn_empty
  have hfd : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hX : ContinuousOn (dX f) U := hfd.clm_apply continuousOn_const
  have hY : ContinuousOn (dY f) U := hfd.clm_apply continuousOn_const
  have hq : ContinuousOn (fun z => dY f z / dX f z) U :=
    hY.div hX (fun z hz => (hc z hz).2)
  have hmap : MapsTo (fun z => dY f z / dX f z) U ({I, -I} : Set ℂ) := by
    intro z hz
    obtain ⟨⟨hn, hm⟩, h0⟩ := hc z hz
    rcases conformal_dichotomy (dX f z) (dY f z) h0 hn hm with h | h
    · simp [h]
    · simp [h]
  have hconst : ∀ z ∈ U, dY f z / dX f z = dY f x₀ / dX f x₀ := fun z hz =>
    hUc.constant_of_mapsTo (Set.toFinite _).isDiscrete hq hmap hz hx₀
  have hdiffR : ∀ z ∈ U, DifferentiableAt ℝ f z := fun z hz =>
    (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
  rcases hmap hx₀ with h0 | h0
  · left
    intro z hz
    have hq' : dY f z / dX f z = I := (hconst z hz).trans h0
    have hcr : dY f z = I • dX f z := by
      rw [smul_eq_mul, ← hq', div_mul_cancel₀ _ (hc z hz).2]
    exact (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hdiffR z hz, hcr⟩).differentiableWithinAt
  · right
    intro z hz
    have hq' : dY f z / dX f z = -I := (hconst z hz).trans (by simpa using h0)
    have hcr : dY f z = -I * dX f z := by
      rw [← hq', div_mul_cancel₀ _ (hc z hz).2]
    have hfun : (fun z => (starRingEnd ℂ) (f z)) = (conjCLE : ℂ →L[ℝ] ℂ) ∘ f := by
      funext y; simp
    have hder : HasFDerivAt (fun z => (starRingEnd ℂ) (f z))
        ((conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ f z)) z := by
      rw [hfun]
      exact (conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z (hdiffR z hz).hasFDerivAt
    refine (differentiableAt_complex_iff_differentiableAt_real.2
      ⟨hder.differentiableAt, ?_⟩).differentiableWithinAt
    rw [hder.fderiv]
    have hcr' : fderiv ℝ f z I = -I * fderiv ℝ f z 1 := hcr
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, conjCLE_apply,
      hcr', map_mul, map_neg, conj_I, smul_eq_mul]
    ring

end clause4

section clause5

noncomputable def zzbarL : ℂ →ₗ[ℝ] EuclideanSpace ℂ (Fin 2) where
  toFun := zzbar
  map_add' x y := by
    ext i; fin_cases i <;> simp [zzbar]
  map_smul' r x := by
    ext i; fin_cases i <;> simp [zzbar]

noncomputable def zzbarCLM : ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap zzbarL

lemma zzbar_eq : zzbar = ⇑zzbarCLM ∘ id := by
  funext z; rfl

lemma zzbar_fderiv (z : ℂ) : fderiv ℝ zzbar z = zzbarCLM := by
  rw [zzbar_eq]
  exact zzbarCLM.fderiv

lemma dX_zzbar (z : ℂ) : dX zzbar z = zzbar 1 := by
  rw [dX, zzbar_fderiv]; rfl

lemma dY_zzbar (z : ℂ) : dY zzbar z = zzbar I := by
  rw [dY, zzbar_fderiv]; rfl

theorem clause5 : HarmonicOnNhd zzbar Set.univ ∧
    ∀ z : ℂ, IsConformalAt zzbar z ∧ dX zzbar z ≠ 0 ∧
      ¬ IsComplexPoint zzbar z ∧ ¬ IsAntiComplexPoint zzbar z := by
  refine ⟨fun x _ => ?_, fun z => ?_⟩
  · rw [zzbar_eq]
    exact (analyticAt_id (𝕜 := ℂ) (z := x)).harmonicAt.comp_CLM zzbarCLM
  · unfold IsConformalAt IsComplexPoint IsAntiComplexPoint
    rw [dX_zzbar, dY_zzbar]
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp [EuclideanSpace.norm_eq, zzbar, Fin.sum_univ_two]
    · simp [metric, zzbar, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
    · intro h
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
      simp [zzbar] at this
    · intro h
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 1) h
      simp [zzbar] at this
      have := congrArg Complex.im this
      simp at this
      norm_num at this
    · intro h
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
      simp [zzbar] at this
      have := congrArg Complex.im this
      simp at this
      norm_num at this

end clause5

end OMA.P_mo_297180

open OMA.P_mo_297180 in
theorem OMA.solution : type_of% @OMA.S_mo_297180.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E _ _ _ φ U hU hd
    exact clause1 φ U hU hd
  · intro E _ _ φ z
    exact clause2 φ z
  · intro E _ _ φ U hU hUc hφ
    exact ⟨clause3a φ U hU hUc hφ, clause3b φ U hU hUc hφ⟩
  · intro f U hU hUc hf hc
    exact clause4 f U hU hUc hf hc
  · exact clause5
