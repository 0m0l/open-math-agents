import OMAReductions.R_mo_338437_R1

/-!
# Necessary constraints on recoverable planar colorings

Two independently variable rotations give a uniform local outer-measure bound
for a nonempty disagreement that traps the rooted configuration. The same
geometry excludes nonempty meagre trapping sets. Translation continuity in local outer
measure and a Baire category argument then rule out the regular colorings.
-/

namespace DistinguishedPoint
open Set MeasureTheory
open scoped symmDiff
abbrev Plane := OMA.S_mo_338437.Plane

/-- The two pullback colorings disagree on the distinguished site alone. -/
def CanToggle (S : Set Plane) (s : Plane) (A : Set Plane) : Prop :=
  ∃ e₁ e₂ : Plane ≃ᵢ Plane, (S ∩ e₁ ⁻¹' A) ∆ (S ∩ e₂ ⁻¹' A) = {s}

theorem toggle_iff {S A : Set Plane} {s : Plane} (hs : s ∈ S) : CanToggle S s A ↔
    ∃ e₁ e₂ : Plane ≃ᵢ Plane, (e₁ s ∈ A ↔ e₂ s ∉ A) ∧
      ∀ z ∈ S \ {s}, (e₁ z ∈ A ↔ e₂ z ∈ A) := by
  constructor
  · rintro ⟨e₁,e₂,h⟩
    have h₀ : s ∈ (S ∩ e₁ ⁻¹' A) ∆ (S ∩ e₂ ⁻¹' A) := by simp [h]
    have h₁ : ∀ z ∈ S \ {s}, z ∉ (S ∩ e₁ ⁻¹' A) ∆ (S ∩ e₂ ⁻¹' A) := by
      rw [h]
      exact fun z hz => hz.2
    refine ⟨e₁,e₂,?_,?_⟩
    · simp only [Set.mem_symmDiff,Set.mem_inter_iff,hs,true_and,Set.mem_preimage] at h₀
      tauto
    · intro z hz
      specialize h₁ z hz
      simp only [Set.mem_symmDiff,Set.mem_inter_iff,hz.1,true_and,Set.mem_preimage] at h₁
      tauto
  · rintro ⟨e₁,e₂,h₀,h₁⟩
    refine ⟨e₁,e₂,?_⟩
    ext z
    simp only [Set.mem_symmDiff,Set.mem_inter_iff,Set.mem_preimage,Set.mem_singleton_iff]
    by_cases hz : z = s
    · subst z
      simp only [hs,true_and]
      tauto
    · have h : z ∉ ({s} : Set Plane) := by simpa using hz
      by_cases hS : z ∈ S
      · specialize h₁ z ⟨hS,h⟩
        tauto
      · tauto

/-- Unless a distinguished toggle exists, there is one deterministic Boolean rule
for recovering the distinguished color from the pattern on the other sites. -/
theorem no_toggle_iff_rule {S A : Set Plane} {s : Plane} (hs : s ∈ S) :
    ¬ CanToggle S s A ↔
    ∃ F : Set ↥(S \ {s}) → Prop,
      ∀ e : Plane ≃ᵢ Plane, e s ∈ A ↔ F {x | e x.val ∈ A} := by
  classical
  constructor
  · intro h
    rw [toggle_iff hs] at h
    let F := fun p : Set ↥(S \ {s}) =>
      ∃ e : Plane ≃ᵢ Plane, e s ∈ A ∧ {x : ↥(S \ {s}) | e x.val ∈ A} = p
    refine ⟨F,fun e => ⟨fun he => ⟨e,he,rfl⟩,?_⟩⟩
    rintro ⟨e',he',hp⟩
    by_contra hbad
    apply h
    refine ⟨e',e,by tauto,fun z hz => ?_⟩
    exact Set.ext_iff.mp hp ⟨z,hz⟩
  · rintro ⟨F,hF⟩ h
    obtain ⟨e₁,e₂,h₀,h₁⟩ := (toggle_iff hs).mp h
    have hp : ({x : ↥(S \ {s}) | e₁ x.val ∈ A} : Set ↥(S \ {s})) =
        {x | e₂ x.val ∈ A} := Set.ext (fun z => h₁ z.val z.property)
    have he := (hF e₁).trans (hp ▸ (hF e₂).symm)
    tauto

/-- A set traps a rooted configuration if every congruent copy whose root
is in the set contains a second point of the set. -/
def Traps (S : Set Plane) (s : Plane) (E : Set Plane) : Prop :=
  ∀ e : Plane ≃ᵢ Plane, e s ∈ E → ∃ z ∈ S \ {s}, e z ∈ E

/-- Compare a copy with its image by a relative motion. If the root flips,
then a non-root color also flips whenever the original task fails. -/
theorem difference_traps {S A : Set Plane} {s : Plane} (hs : s ∈ S)
    (h : ¬ CanToggle S s A) (g : Plane ≃ᵢ Plane) :
    Traps S s (A ∆ (g ⁻¹' A)) := by
  classical
  intro e he
  by_contra! hno
  apply h
  apply (toggle_iff hs).mpr
  refine ⟨e,e.trans g,?_,?_⟩
  · simp only [Set.mem_symmDiff,Set.mem_preimage] at he
    change e s ∈ A ↔ g (e s) ∉ A
    tauto
  · intro z hz
    specialize hno z hz
    simp only [Set.mem_symmDiff,Set.mem_preimage] at hno
    change e z ∈ A ↔ g (e z) ∈ A
    tauto

/-- An isolation theorem for nonempty disagreement sets proves the target
once a nontrivial disagreement of the relevant kind can be produced. -/
theorem toggle_of_isolating_difference {S A : Set Plane} {s : Plane} (hs : s ∈ S)
    {g : Plane ≃ᵢ Plane} (h : ¬ Traps S s (A ∆ (g ⁻¹' A))) : CanToggle S s A := by
  by_contra hbad
  exact h (difference_traps hs hbad g)

end DistinguishedPoint

namespace DistinguishedPoint
open Set MeasureTheory MeasureTheory.Measure

variable {I P Q X : Type*} [Fintype I]

omit [Fintype I] in
/-- No measurability is needed for the trapping set. The two trapping
steps cover the entire pair-parameter space by finitely many preimages. -/
theorem two_step_cover (L : I → P → X → X) (R : I → Q → X → X) {E : Set X}
    (hL : ∀ x ∈ E, ∀ p, ∃ i, L i p x ∈ E) (hR : ∀ x ∈ E, ∀ q, ∃ i, R i q x ∈ E)
    {x : X} (hx : x ∈ E) :
    (⋃ i : I, ⋃ j : I, {p : P × Q | R j p.2 (L i p.1 x) ∈ E}) = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨p,q⟩
  obtain ⟨i,hi⟩ := hL x hx p
  obtain ⟨j,hj⟩ := hR (L i p x) hi q
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,hj⟩⟩

/-- This is an outer-measure estimate, not an application of Fubini to
an indicator of a possibly nonmeasurable set. -/
theorem two_step_sum [MeasurableSpace (P × Q)] (ν : Measure (P × Q))
    (L : I → P → X → X) (R : I → Q → X → X) {E : Set X}
    (hL : ∀ x ∈ E, ∀ p, ∃ i, L i p x ∈ E) (hR : ∀ x ∈ E, ∀ q, ∃ i, R i q x ∈ E)
    {x : X} (hx : x ∈ E) :
    ν Set.univ ≤ ∑ i : I, ∑ j : I, ν {p : P × Q | R j p.2 (L i p.1 x) ∈ E} := by
  rw [← two_step_cover L R hL hR hx]
  exact (measure_iUnion_fintype_le ν _).trans (Finset.sum_le_sum fun _ _ =>
    measure_iUnion_fintype_le ν _)

/-- Finite collections of two-step quasi-measure-preserving maps prevent
any nonempty outer-null set from trapping all the first and second steps. -/
theorem no_null_two_step [MeasurableSpace (P × Q)] [MeasurableSpace X]
    (ν : Measure (P × Q)) [NeZero ν] (μ : Measure X)
    (L : I → P → X → X) (R : I → Q → X → X) {E : Set X}
    (hL : ∀ x ∈ E, ∀ p, ∃ i, L i p x ∈ E) (hR : ∀ x ∈ E, ∀ q, ∃ i, R i q x ∈ E)
    (hq : ∀ x ∈ E, ∀ i j, QuasiMeasurePreserving (fun p : P × Q => R j p.2 (L i p.1 x)) ν μ)
    (hn : μ E = 0) : E = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have h := two_step_sum ν L R hL hR hx
  have he (i j : I) : ν {p : P × Q | R j p.2 (L i p.1 x) ∈ E} = 0 :=
    (hq x hx i j).preimage_null hn
  simp only [he, Finset.sum_const_zero, nonpos_iff_eq_zero] at h
  exact (NeZero.ne ν) (Measure.measure_univ_eq_zero.mp h)

end DistinguishedPoint

namespace DistinguishedPoint
open Set Filter MeasureTheory MeasureTheory.Measure ENNReal
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A uniform nonzero Jacobian and injectivity give an outer-measure
bound on preimages without any measurability assumption on the target. -/
theorem restrict_preimage_mul_le_of_jacobian
    (μ : Measure E) [IsAddHaarMeasure μ]
    {f : E → E} (hf : Measurable f) {D : E → E →L[ℝ] E} {U : Set E}
    (hU : MeasurableSet U) (hinj : InjOn f U)
    (hD : ∀ x ∈ U, HasFDerivAt f (D x) x)
    {δ : ℝ} (_hδ : 0 < δ) (hdet : ∀ x ∈ U, δ ≤ |(D x).det|) (B : Set E) :
    ENNReal.ofReal δ * μ.restrict U (f ⁻¹' B) ≤ μ B := by
  let B' := toMeasurable μ B
  have hB' : MeasurableSet B' := measurableSet_toMeasurable _ _
  let S := f ⁻¹' B' ∩ U
  have hS : MeasurableSet S := (hB'.preimage hf).inter hU
  have hmon : μ.restrict U (f ⁻¹' B) ≤ μ S := by
    refine (measure_mono (Set.preimage_mono (subset_toMeasurable μ B))).trans_eq ?_
    exact Measure.restrict_apply (hB'.preimage hf)
  have hL : (∫⁻ _ in S, ENNReal.ofReal δ ∂μ) ≤
      ∫⁻ x in S, ENNReal.ofReal |(D x).det| ∂μ := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with x hx
    exact ENNReal.ofReal_le_ofReal (hdet x hx.2)
  rw [setLIntegral_const,lintegral_abs_det_fderiv_eq_addHaar_image μ hS
    (fun x hx => (hD x hx.2).hasFDerivWithinAt) (hinj.mono inter_subset_right)] at hL
  calc
    ENNReal.ofReal δ * μ.restrict U (f ⁻¹' B) ≤ ENNReal.ofReal δ * μ S := mul_le_mul' le_rfl hmon
    _ ≤ μ (f '' S) := hL
    _ ≤ μ B' := measure_mono (image_subset_iff.mpr inter_subset_left)
    _ = μ B := measure_toMeasurable B

/-- Put an injective neighborhood and a positive Jacobian bound around a
point with invertible derivative. -/
theorem positive_jacobian_local {f : E → E} {D : E → E →L[ℝ] E} {x : E}
    (hf : ContDiff ℝ 1 f) (hD : ∀ y, HasFDerivAt f (D y) y) (hc : Continuous D)
    (he : Function.Bijective (D x)) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ InjOn f U ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ U, δ ≤ |(D y).det| := by
  let e : E ≃L[ℝ] E := (LinearEquiv.ofBijective (D x).toLinearMap he).toContinuousLinearEquiv
  have hdx : HasFDerivAt f (e : E →L[ℝ] E) x := hD x
  let H := hf.contDiffAt.toOpenPartialHomeomorph f hdx (by decide : (1 : WithTop ℕ∞) ≠ 0)
  have hHe : (H : E → E) = f := hf.contDiffAt.toOpenPartialHomeomorph_coe hdx _
  have hx : x ∈ H.source := hf.contDiffAt.mem_toOpenPartialHomeomorph_source hdx _
  have hc' : Continuous (fun y => |(D y).det|) :=
    (ContinuousLinearMap.continuous_det.comp hc).abs
  have hdet : 0 < |(D x).det| := abs_pos.mpr (by
    change (LinearMap.det (e : E →ₗ[ℝ] E)) ≠ 0
    simpa only [LinearEquiv.coe_det] using (Units.ne_zero (LinearEquiv.det e.toLinearEquiv)))
  let δ := |(D x).det| / 2
  let U := H.source ∩ {y | δ < |(D y).det|}
  have hU : IsOpen U := H.open_source.inter (isOpen_lt continuous_const hc')
  refine ⟨U,hU,⟨hx,by dsimp [δ]; linarith⟩,?_,δ,by dsimp [δ]; linarith,?_⟩
  · rw [← hHe]
    exact H.injOn.mono inter_subset_left
  · intro y hy
    exact hy.2.le

end DistinguishedPoint

namespace DistinguishedPoint
open Set Filter MeasureTheory MeasureTheory.Measure ENNReal
open scoped Topology symmDiff
noncomputable section

/-- Rigid rotation around zero, written in complex coordinates. -/
def cis (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

@[simp] theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := by
  simp [cis, Complex.norm_exp, Complex.mul_re]

@[simp] theorem zero_cis : cis 0 = 1 := by simp [cis]

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

theorem contDiff_cis : ContDiff ℝ 1 cis := by
  unfold cis
  simp only [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  exact (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).add
    ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).mul contDiff_const)

private def tangent (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight a + Complex.imCLM.smulRight b

@[simp] private theorem tangent_apply (a b z : ℂ) :
    tangent a b z = z.re • a + z.im • b := rfl

private def wedge (a b : ℂ) : ℝ := a.re * b.im - a.im * b.re

private theorem tangent_bijective {a b : ℂ} (h : wedge a b ≠ 0) :
    Function.Bijective (tangent a b) := by
  constructor
  · change Function.Injective (tangent a b).toLinearMap
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro z hz
    change tangent a b z = 0 at hz
    have hr := congrArg Complex.re hz
    have hi := congrArg Complex.im hz
    simp only [tangent_apply,Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,
      smul_eq_mul,Complex.zero_re,Complex.zero_im] at hr hi
    have hzr : z.re * wedge a b = 0 := by unfold wedge; linear_combination b.im * hr - b.re * hi
    have hzi : z.im * wedge a b = 0 := by unfold wedge; linear_combination a.re * hi - a.im * hr
    exact Complex.ext ((mul_eq_zero.mp hzr).resolve_right h) ((mul_eq_zero.mp hzi).resolve_right h)
  · intro z
    refine ⟨⟨(z.re*b.im-z.im*b.re)/wedge a b,(a.re*z.im-a.im*z.re)/wedge a b⟩,?_⟩
    rw [tangent_apply]
    apply Complex.ext <;>
      simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;>
      field_simp [h] <;> unfold wedge <;> ring

private theorem norm_mul_quotient_eq_one {a b : ℂ} {w : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hw : ‖w‖ = 1) (h : wedge a (w*b) = 0) :
    w = (((‖b‖ / ‖a‖ : ℝ) : ℂ) * a) / b ∨
      w = -((((‖b‖ / ‖a‖ : ℝ) : ℂ) * a) / b) := by
  let u := (w*b)/a
  have hmul : u * a = w*b := div_mul_cancel₀ _ ha
  have hr : u.im * ‖a‖ ^ 2 = 0 := by
    have h' := h
    rw [← hmul] at h'
    unfold wedge at h'
    simp only [Complex.mul_im,Complex.mul_re] at h'
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    linear_combination h'
  have him : u.im = 0 := (mul_eq_zero.mp hr).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))
  have hreal : (u.re : ℂ) = u := by apply Complex.ext <;> simp [him]
  have hnorm : ‖u‖ = ‖b‖ / ‖a‖ := by simp [u,hw]
  have hnr : |u.re| = ‖b‖ / ‖a‖ := by
    calc
      |u.re| = ‖(u.re : ℂ)‖ := by rw [Complex.norm_real,Real.norm_eq_abs]
      _ = _ := by rw [hreal,hnorm]
  have hw' : w = (u * a) / b := (eq_div_iff hb).mpr hmul.symm
  rw [← hreal] at hw'
  rcases le_total 0 u.re with hp | hp
  · rw [abs_of_nonneg hp] at hnr
    exact Or.inl (by simpa only [hnr] using hw')
  · have hcoord : u.re = -(‖b‖ / ‖a‖) := by linarith [abs_of_nonpos hp]
    exact Or.inr (by simpa only [hcoord,Complex.ofReal_neg,neg_mul,neg_div] using hw')

/-- A finite family of nonzero vectors admits a common change of angle
making every mixed pair of tangents linearly independent. -/
private theorem choose_turn {I : Type*} [Fintype I] (v : I → ℂ) (hv : ∀ i, v i ≠ 0) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ i j, wedge (v i) (w * v j) ≠ 0 := by
  classical
  let b (i j : I) : ℂ := (((‖v j‖ / ‖v i‖ : ℝ) : ℂ) * v i) / v j
  let S : Set ℂ := (Set.range fun p : I × I => b p.1 p.2) ∪
    (Set.range fun p : I × I => -b p.1 p.2)
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hC : {w : ℂ | ‖w‖ = 1}.Infinite := by
    let f (x : ℝ) : ℂ := ⟨x,Real.sqrt (1-x^2)⟩
    have hf : Function.Injective f := fun a b h => congrArg Complex.re h
    have hi : (Ioo (0:ℝ) 1).Infinite := Set.Ioo_infinite zero_lt_one
    apply (hi.image hf.injOn).mono
    rintro w ⟨t,ht,rfl⟩
    have hnon : 0 ≤ 1-t^2 := by nlinarith [ht.1,ht.2]
    have he := Complex.normSq_eq_norm_sq (f t)
    simp only [f,Complex.normSq_apply] at he
    have hs := Real.sq_sqrt hnon
    change ‖f t‖ = 1
    change t * t + Real.sqrt (1-t^2) * Real.sqrt (1-t^2) = ‖f t‖^2 at he
    nlinarith [norm_nonneg (f t)]
  obtain ⟨w,hw,hn⟩ := hC.exists_notMem_finset hS.toFinset
  have hw' : ‖w‖ = 1 := hw
  refine ⟨w,hw',fun i j h => hn (hS.mem_toFinset.mpr ?_)⟩
  rcases norm_mul_quotient_eq_one (hv i) (hv j) hw' h with h | h
  · exact Or.inl ⟨(i,j),h.symm⟩
  · exact Or.inr ⟨(i,j),h.symm⟩

private def twice (a b z : ℂ) : ℂ := cis z.re * a + cis z.im * b
private def twiceD (a b z : ℂ) : ℂ →L[ℝ] ℂ :=
  tangent (Complex.I * cis z.re * a) (Complex.I * cis z.im * b)

private theorem deriv_cis (t : ℝ) : HasDerivAt cis (Complex.I * cis t) t := by
  unfold cis
  have he := Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)
  have hi : HasDerivAt (fun z : ℂ => z * Complex.I) Complex.I (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).mul_const Complex.I
  have hc := he.comp (t : ℂ) hi
  simpa [Function.comp_def,mul_comm] using hc.comp_ofReal

private theorem twice_deriv (a b z : ℂ) : HasFDerivAt (twice a b) (twiceD a b z) z := by
  have h₁ := (deriv_cis z.re).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt
  have h₂ := (deriv_cis z.im).hasFDerivAt.comp z Complex.imCLM.hasFDerivAt
  have hd := (h₁.mul_const a).add (h₂.mul_const b)
  have hm : a • ((ContinuousLinearMap.toSpanSingleton ℝ (Complex.I * cis z.re)).comp Complex.reCLM) +
      b • ((ContinuousLinearMap.toSpanSingleton ℝ (Complex.I * cis z.im)).comp Complex.imCLM) = twiceD a b z := by
    ext w
    simp [twiceD,Complex.real_smul]
    ring
  rw [hm] at hd
  exact hd

private theorem continuous_twiceD (a b : ℂ) : Continuous (twiceD a b) := by
  unfold twiceD tangent
  exact ((ContinuousLinearMap.smulRightL _ _ _ Complex.reCLM).continuous.comp
    (continuous_cis.comp Complex.continuous_re |>.const_mul _ |>.mul_const _)).add
    ((ContinuousLinearMap.smulRightL _ _ _ Complex.imCLM).continuous.comp
    (continuous_cis.comp Complex.continuous_im |>.const_mul _ |>.mul_const _))

private theorem wedge_I (a b : ℂ) : wedge (Complex.I*a) (Complex.I*b) = wedge a b := by
  simp [wedge,Complex.mul_re,Complex.mul_im]
  ring

/-- A set is hit again under every rooted unit rotation whenever its root lies
in the set. Such a set has uniformly positive outer measure in each suitable
ball around one of its points. -/
theorem local_outer_bound {I : Type*} [Fintype I] [Nonempty I] (v : I → ℂ)
    (hv : ∀ i, v i ≠ 0) :
    ∃ (c : ℝ≥0∞) (r : ℝ), 0 < c ∧ 0 < r ∧
      ∀ E : Set ℂ,
        (∀ x ∈ E, ∀ u : ℂ, ‖u‖ = 1 → ∃ i, x + u * v i ∈ E) →
        ∀ x ∈ E, c ≤ volume (E ∩ Metric.ball x r) := by
  classical
  obtain ⟨w,hw,hangle⟩ := choose_turn v hv
  have hloc (p : I × I) : ∃ U : Set ℂ, IsOpen U ∧ (0:ℂ) ∈ U ∧
      InjOn (twice (v p.1) (w * v p.2)) U ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ U, δ ≤ |(twiceD (v p.1) (w*v p.2) z).det| := by
    apply positive_jacobian_local
    · unfold twice
      exact ((contDiff_cis.comp Complex.reCLM.contDiff).mul contDiff_const).add
        ((contDiff_cis.comp Complex.imCLM.contDiff).mul contDiff_const)
    · exact fun z => twice_deriv _ _ z
    · exact continuous_twiceD _ _
    · apply tangent_bijective
      simp only [Complex.zero_re,Complex.zero_im,zero_cis, mul_one, wedge_I]
      exact hangle _ _
  choose U ho hU hi δ hδ hd using hloc
  have H : ∀ᶠ z in 𝓝 (0:ℂ), ∀ p : I × I, z ∈ U p :=
    Filter.eventually_all.mpr (fun p => (ho p).mem_nhds (hU p))
  obtain ⟨a,ha,hball⟩ := Metric.mem_nhds_iff.mp H
  let V := Metric.ball (0:ℂ) a
  let η := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (I × I)).Nonempty) δ
  have hη : 0 < η := (Finset.lt_inf'_iff _).mpr (fun p _ => hδ p)
  let K : ℝ≥0∞ := (Fintype.card I : ℝ≥0∞)^2
  have K₀ : K ≠ 0 := by positivity
  have Ktop : K ≠ ⊤ := by simp [K]
  let r := 1 + 2 * (∑ i : I, ‖v i‖)
  have hr : 0 < r := by dsimp [r]; positivity
  let c := ENNReal.ofReal η * volume V / K
  have hVpos : 0 < volume V := Metric.measure_ball_pos volume 0 ha
  have hc : 0 < c := ENNReal.div_pos (ne_of_gt (ENNReal.mul_pos
    (ne_of_gt (ENNReal.ofReal_pos.mpr hη)) (ne_of_gt hVpos))) Ktop
  refine ⟨c,r,hc,hr,?_⟩
  intro E hE x hx
  let N := E ∩ Metric.ball x r
  let f (i j : I) (z : ℂ) := x + twice (v i) (w*v j) z
  have near (i j : I) (z : ℂ) : f i j z ∈ Metric.ball x r := by
    rw [Metric.mem_ball]
    have ha' : ‖v i‖ ≤ ∑ k : I, ‖v k‖ := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    have hb' : ‖v j‖ ≤ ∑ k : I, ‖v k‖ := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    have norm' : dist (f i j z) x ≤ ‖v i‖ + ‖v j‖ := by
      rw [dist_eq_norm]
      simpa [f,twice,add_sub_cancel_left,norm_mul,hw] using
        norm_add_le (cis z.re * v i) (cis z.im * (w * v j))
    exact norm'.trans_lt (by dsimp [r]; linarith)
  have cov : (⋃ i : I, ⋃ j : I, f i j ⁻¹' N) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨i,hi⟩ := hE x hx (cis z.re) (norm_cis _)
    obtain ⟨j,hj⟩ := hE _ hi (cis z.im * w) (by simp [hw])
    have he : f i j z ∈ E := by simpa only [f,twice,mul_assoc,← add_assoc] using hj
    exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,he,near i j z⟩⟩
  have msum : volume V ≤ ∑ i : I, ∑ j : I, (volume.restrict V) (f i j ⁻¹' N) := by
    rw [← Measure.restrict_apply_univ,← cov]
    exact (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun _ _ => measure_iUnion_fintype_le _ _)
  have each (i j : I) : ENNReal.ofReal η * (volume.restrict V) (f i j ⁻¹' N) ≤ volume N := by
    have hV : V ⊆ U (i,j) := fun z hz => hball hz (i,j)
    have hinj : InjOn (f i j) V := by
      intro a ha b hb hab
      apply hi (i,j) (hV ha) (hV hb)
      exact add_left_cancel hab
    have hf : Measurable (f i j) := by
      unfold f twice
      apply Continuous.measurable
      exact ((continuous_cis.comp Complex.continuous_re |>.mul_const _).add
        (continuous_cis.comp Complex.continuous_im |>.mul_const _)).const_add _
    apply restrict_preimage_mul_le_of_jacobian volume hf measurableSet_ball hinj
      (D := twiceD (v i) (w*v j)) (fun t _ => (twice_deriv _ _ t).const_add x) hη _ N
    intro z hz
    exact (Finset.inf'_le δ (Finset.mem_univ (i,j))).trans (hd (i,j) z (hV hz))
  apply (ENNReal.div_le_iff K₀ Ktop).mpr
  calc
    ENNReal.ofReal η * volume V ≤ ENNReal.ofReal η *
        ∑ i : I, ∑ j : I, (volume.restrict V) (f i j ⁻¹' N) := mul_le_mul' le_rfl msum
    _ = ∑ i : I, ∑ j : I, ENNReal.ofReal η * (volume.restrict V) (f i j ⁻¹' N) := by
      simp_rw [Finset.mul_sum]
    _ ≤ ∑ _ : I, ∑ _ : I, volume N := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => each i j
    _ = volume N * K := by simp [K,pow_two,nsmul_eq_mul,mul_comm,mul_assoc]


/-- The same two-circle geometry gives a category obstruction. No nonempty
set hitting every copy rooted in it is meager. -/
theorem not_meagre_of_circle_steps {I : Type*} [Fintype I] (v : I → ℂ)
    (hvn : ∀ i, v i ≠ 0) {E : Set ℂ} (hx : E.Nonempty)
    (step : ∀ x ∈ E, ∀ u : ℂ, ‖u‖ = 1 → ∃ i, x + u*v i ∈ E) : ¬ IsMeagre E := by
  classical
  intro hE
  obtain ⟨x,hx⟩ := hx
  obtain ⟨w,hw,hangle⟩ := choose_turn v hvn
  let f (p : I × I) (z : ℂ) := twice (v p.1) (w*v p.2) z + x
  have hcd (p : I × I) : ContDiff ℝ 1 (f p) := by
    unfold f twice
    exact (((contDiff_cis.comp Complex.reCLM.contDiff).mul contDiff_const).add
      ((contDiff_cis.comp Complex.imCLM.contDiff).mul contDiff_const)).add contDiff_const
  have hbij (p : I × I) : Function.Bijective (twiceD (v p.1) (w*v p.2) 0) := by
    apply tangent_bijective
    simp only [Complex.zero_re,Complex.zero_im,zero_cis,mul_one,wedge_I]
    exact hangle _ _
  let L (p : I × I) : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (twiceD (v p.1) (w*v p.2) 0).toLinearMap (hbij p)).toContinuousLinearEquiv
  have hd (p : I × I) : HasFDerivAt (f p) (L p : ℂ →L[ℝ] ℂ) 0 :=
    (twice_deriv _ _ _).add_const x
  let H (p : I × I) : OpenPartialHomeomorph ℂ ℂ :=
    (hcd p).contDiffAt.toOpenPartialHomeomorph (f p) (hd p) (by decide)
  have hHs (p : I × I) : (0:ℂ) ∈ (H p).source :=
    (hcd p).contDiffAt.mem_toOpenPartialHomeomorph_source (hd p) _
  have hHe (p : I × I) : (H p : ℂ → ℂ) = f p :=
    (hcd p).contDiffAt.toOpenPartialHomeomorph_coe (hd p) _
  let U := ⋂ p : I × I, (H p).source
  have hU : IsOpen U := isOpen_iInter_of_finite fun p => (H p).open_source
  have h0 : (0:ℂ) ∈ U := mem_iInter.mpr hHs
  let _ : Nonempty U := ⟨⟨0,h0⟩⟩
  let _ : BaireSpace U := hU.baireSpace
  have each (p : I × I) : IsMeagre {z : U | f p z ∈ E} := by
    let e : U → (H p).source := fun z => ⟨z,mem_iInter.mp z.property p⟩
    have hec : Continuous e := continuous_subtype_val.subtype_mk _
    have heo : IsOpenMap e := (hU.isOpenMap_subtype_val).subtype_mk _
    let m : (H p).source → ℂ := fun z => (H p).toHomeomorphSourceTarget z
    have hmc : Continuous m := continuous_subtype_val.comp (H p).toHomeomorphSourceTarget.continuous
    have hmo : IsOpenMap m := (H p).open_target.isOpenMap_subtype_val.comp
      (H p).toHomeomorphSourceTarget.isOpenMap
    have hh := hE.preimage_of_isOpenMap (hmc.comp hec) (hmo.comp heo)
    change IsMeagre (((H p : ℂ → ℂ) ∘ Subtype.val) ⁻¹' E) at hh
    rw [hHe] at hh
    exact hh
  have cov : (⋃ p : I × I, {z : U | f p z ∈ E}) = univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨i,hi⟩ := step x hx (cis (z : ℂ).re) (norm_cis _)
    obtain ⟨j,hj⟩ := step _ hi (cis (z : ℂ).im * w) (by simp [hw])
    refine mem_iUnion.mpr ⟨(i,j), ?_⟩
    change f (i,j) z ∈ E
    rw [show f (i,j) z = x + cis (z : ℂ).re * v i + (cis (z : ℂ).im * w) * v j by
      dsimp [f,twice]; ring]
    exact hj
  have hm := isMeagre_iUnion each
  rw [cov] at hm
  exact (not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty) hm

end
end DistinguishedPoint

namespace DistinguishedPoint
open Set MeasureTheory Filter ENNReal
open scoped Topology symmDiff
noncomputable section

private def fromC : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

private def rot (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ᵢ ℂ := by
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  refine ⟨⟨(u * ·),(u⁻¹ * ·),?_,?_⟩,?_⟩
  · intro z
    simp [hn]
  · intro z
    simp [hn]
  · apply Isometry.of_dist_eq
    intro a b
    change dist (u*a) (u*b) = dist a b
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,hu,one_mul]

private theorem meas_preimage_fromC (S : Set Plane) :
    volume (fromC ⁻¹' S) = volume S := by
  have hm := fromC.measurePreserving.map_eq
  have he : MeasurableEmbedding (fun z : ℂ => fromC z) :=
    fromC.toIsometryEquiv.toHomeomorph.measurableEmbedding
  calc
    volume (fromC ⁻¹' S) = (Measure.map (fun z => fromC z) volume) S := (he.map_apply volume S).symm
    _ = volume S := congrArg (fun μ : Measure Plane => μ S) hm

private def copy (s : Plane) (x u : ℂ) (hu : ‖u‖ = 1) : Plane ≃ᵢ Plane :=
  (fromC.symm.toIsometryEquiv.trans (IsometryEquiv.addRight (-fromC.symm s))).trans
    ((rot u hu).trans ((IsometryEquiv.addRight x).trans fromC.toIsometryEquiv))

private theorem copy_eval (s p : Plane) (x u : ℂ) (hu : ‖u‖ = 1) :
    copy s x u hu p = fromC (x + u * (fromC.symm p - fromC.symm s)) := by
  change fromC (u * (fromC.symm p + -fromC.symm s) + x) = _
  rw [sub_eq_add_neg,add_comm x]

/-- This bound concerns the outer measure of the set, regardless of whether
membership can be represented by a measurable function. -/
theorem plane_outer_bound {S : Set Plane} (hS : S.Finite) {s : Plane}
    (hT : (S \ {s}).Nonempty) :
    ∃ (c : ℝ≥0∞) (r : ℝ), 0 < c ∧ 0 < r ∧
      ∀ E : Set Plane, Traps S s E → ∀ x ∈ E, c ≤ volume (E ∩ Metric.ball x r) := by
  let I := ↥(S \ {s})
  let : Fintype I := hS.sdiff.fintype
  let : Nonempty I := ⟨⟨hT.choose,hT.choose_spec⟩⟩
  let v (i : I) : ℂ := fromC.symm i.val - fromC.symm s
  have hnv (i : I) : v i ≠ 0 := by
    intro hz
    have he : i.val = s := fromC.symm.injective (sub_eq_zero.mp hz)
    exact i.property.2 (Set.mem_singleton_iff.mpr he)
  obtain ⟨c,r,hc,hr,H⟩ := local_outer_bound v hnv
  refine ⟨c,r,hc,hr,?_⟩
  intro E hE x hx
  have hw (z : ℂ) (hz : z ∈ fromC ⁻¹' E) (u : ℂ) (hu : ‖u‖ = 1) :
      ∃ i, z + u * v i ∈ fromC ⁻¹' E := by
    let e := copy s z u hu
    have he : e s ∈ E := by simpa [e,copy_eval] using hz
    obtain ⟨q,hq,hqe⟩ := hE e he
    exact ⟨⟨q,hq⟩,by simpa [e,v,copy_eval] using hqe⟩
  have hh := H (fromC ⁻¹' E) hw (fromC.symm x) (by simpa using hx)
  have hb : Metric.ball (fromC.symm x) r = fromC ⁻¹' Metric.ball x r := by
    ext z
    simp only [Metric.mem_ball,Set.mem_preimage]
    have hd := fromC.isometry.dist_eq z (fromC.symm x)
    rw [LinearIsometryEquiv.apply_symm_apply] at hd
    rw [hd]
  rw [hb,← preimage_inter,meas_preimage_fromC] at hh
  exact hh

private theorem toggle_singleton {A : Set Plane} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (s : Plane) : CanToggle {s} s A := by
  obtain ⟨x,hx⟩ := hA
  obtain ⟨y,hy⟩ := hAc
  refine (toggle_iff (Set.mem_singleton s)).mpr ⟨IsometryEquiv.addRight (x-s),
    IsometryEquiv.addRight (y-s),?_,?_⟩
  · have hz : s + (x-s) = x := by abel
    have hw : s + (y-s) = y := by abel
    change s+(x-s) ∈ A ↔ s+(y-s) ∉ A
    rw [hz,hw]
    exact iff_of_true hx hy
  · simp

end
end DistinguishedPoint

namespace DistinguishedPoint
open Set MeasureTheory Filter ENNReal
open scoped Topology symmDiff
noncomputable section

private def shifted (A : Set Plane) (v : Plane) : Set Plane :=
  A ∆ ((fun x => x + v) ⁻¹' A)

/-- No measurability of A is needed in this statement. It is enough that
translations near zero are continuous in outer measure after restriction
to each ball. -/
def ShiftContinuous (A : Set Plane) : Prop :=
  ∀ x r, Tendsto (fun v => volume (shifted A v ∩ Metric.ball x r)) (𝓝 0) (𝓝 0)

private theorem toggle_singleton' {A : Set Plane} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (s : Plane) : CanToggle {s} s A := by
  obtain ⟨x,hx⟩ := hA
  obtain ⟨y,hy⟩ := hAc
  refine (toggle_iff (Set.mem_singleton s)).mpr ⟨IsometryEquiv.addRight (x-s),
    IsometryEquiv.addRight (y-s),?_,?_⟩
  · have hz : s + (x-s) = x := by abel
    have hw : s + (y-s) = y := by abel
    change s+(x-s) ∈ A ↔ s+(y-s) ∉ A
    rw [hz,hw]
    exact iff_of_true hx hy
  · simp

private theorem find_step (A : Set Plane) {x y : Plane} (hx : x ∈ A) (hy : y ∉ A)
    {n : ℕ} (hn : 0 < n) : ∃ j < n,
    x + (j : ℝ) • ((n : ℝ)⁻¹ • (y-x)) ∈ shifted A ((n : ℝ)⁻¹ • (y-x)) := by
  let h := (n : ℝ)⁻¹ • (y - x)
  let p (j : ℕ) := x + (j : ℝ) • h
  have hp : ∀ j, p (j+1) = p j + h := by
    intro j
    simp only [p,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
    abel
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpn : p n = y := by
    simp only [p,h,smul_smul,mul_inv_cancel₀ hn',one_smul]
    abel
  change ∃ j < n, p j ∈ shifted A h
  by_contra! no
  have ha : ∀ j ≤ n, p j ∈ A := by
    intro j
    induction j with
    | zero => intro _; simpa [p] using hx
    | succ j ih =>
      intro hj
      have hj' : j < n := Nat.lt_of_succ_le hj
      have h0 := ih hj'.le
      have hs := no j hj'
      change ¬(p j ∈ A ∧ p j + h ∉ A ∨ p j + h ∈ A ∧ p j ∉ A) at hs
      rw [hp]
      tauto
  exact hy (hpn ▸ ha n le_rfl)

/-- A small motion flipping some point on a fixed compact segment, together
with the uniform outer bound, proves the geometric claim for sets continuous
in local outer measure under small translations. -/
theorem toggle_of_shiftContinuous {S : Set Plane} (hS : S.Finite) {s : Plane} (hs : s ∈ S)
    {A : Set Plane} (hA : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hcont : ShiftContinuous A) : CanToggle S s A := by
  classical
  by_cases hT : (S \ {s}).Nonempty
  · obtain ⟨c,r,hc,hr,H⟩ := plane_outer_bound hS hT
    by_contra hbad
    obtain ⟨x,hx⟩ := hA
    obtain ⟨y,hy⟩ := hAc
    let g := fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹ • (y - x)
    have ht : Tendsto g atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      simpa only [g,Function.comp_apply,zero_smul] using h.smul_const (y - x)
    have hv := (hcont x (‖y-x‖+r)).comp ht
    obtain ⟨ε,hε,hεc⟩ := exists_between hc
    have he := (ENNReal.tendsto_nhds_zero.mp hv) ε hε
    obtain ⟨n,hn⟩ := he.exists
    obtain ⟨j,hj,hjp⟩ := find_step A hx hy (Nat.succ_pos n)
    let p := x + (j:ℝ) • g n
    have hp : p ∈ shifted A (g n) := hjp
    have ht' : Traps S s (shifted A (g n)) :=
      difference_traps hs hbad (IsometryEquiv.addRight (g n))
    have hdist : dist p x ≤ ‖y-x‖ := by
      rw [dist_eq_norm]
      change ‖x + (j:ℝ) • g n - x‖ ≤ _
      rw [add_sub_cancel_left]
      unfold g
      have hn' : 0 < ((n+1 : ℕ):ℝ) := by positivity
      rw [smul_smul, norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      apply mul_le_of_le_one_left (norm_nonneg _)
      rw [← div_eq_mul_inv]
      exact (div_le_one hn').mpr (by exact_mod_cast hj.le)
    have hsub : Metric.ball p r ⊆ Metric.ball x (‖y-x‖+r) := by
      intro z hz
      change dist z p < r at hz
      change dist z x < ‖y-x‖ + r
      linarith [dist_triangle z p x]
    have hb : shifted A (g n) ∩ Metric.ball p r ⊆ shifted A (g n) ∩ Metric.ball x (‖y-x‖+r) :=
      fun z hz => ⟨hz.1,hsub hz.2⟩
    exact (not_lt_of_ge ((H _ ht' p hp).trans (measure_mono hb))) (hn.trans_lt hεc)
  · have he : S = {s} := by
      ext x
      constructor
      · intro hx
        by_contra h
        exact hT ⟨x,hx,h⟩
      · intro hx
        simpa [Set.mem_singleton_iff.mp hx] using hs
    rw [he]
    exact toggle_singleton' hA hAc s

private def shiftCM (v : Plane) : C(Plane,Plane) := ⟨fun z => z+v,continuous_id.add continuous_const⟩

private theorem shiftCM_cont : Continuous shiftCM := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : Plane × Plane => p.2 + p.1)
  fun_prop

private theorem small_shift_finite {B : Set Plane} (hB : NullMeasurableSet B volume)
    (hf : volume B ≠ ⊤) : Tendsto (fun v => volume (shifted B v)) (𝓝 0) (𝓝 0) := by
  have h0 : shiftCM 0 = ContinuousMap.id Plane := by ext t; simp [shiftCM]
  have ht : Tendsto shiftCM (𝓝 0) (𝓝 (ContinuousMap.id Plane)) :=
    h0 ▸ shiftCM_cont.continuousAt
  have hm (t : Plane) : MeasurePreserving (shiftCM t) volume volume := measurePreserving_add_right volume t
  have HH := tendsto_measure_symmDiff_preimage_nhds_zero ht (Filter.Eventually.of_forall hm)
    (MeasurePreserving.id volume) hB hf
  simpa only [shifted,shiftCM,ContinuousMap.coe_mk,ContinuousMap.coe_id,Set.preimage_id,symmDiff_comm] using HH

/-- Local translation continuity for any Lebesgue-null-measurable set, even
when it has infinite measure. A bounded clipping set suffices. -/
theorem shiftContinuous_of_nullMeasurable {A : Set Plane} (hA : NullMeasurableSet A volume) :
    ShiftContinuous A := by
  intro x r
  let U := Metric.ball x (r+1)
  let B := A ∩ U
  have hB : NullMeasurableSet B volume := hA.inter Metric.isOpen_ball.measurableSet.nullMeasurableSet
  have hsmallB : volume B < ⊤ := (measure_mono (s := B) (t := U) inter_subset_right).trans_lt
    (Metric.isBounded_ball.measure_lt_top (μ := volume))
  have hlim := small_shift_finite hB hsmallB.ne
  rw [ENNReal.tendsto_nhds_zero] at hlim ⊢
  intro ε hε
  have hsmall : ∀ᶠ v : Plane in 𝓝 0, ‖v‖ < 1 := by
    filter_upwards [Metric.ball_mem_nhds (0:Plane) (by norm_num : (0:ℝ)<1)] with v hv
    simpa [Metric.mem_ball,dist_zero_right] using hv
  filter_upwards [hlim ε hε,hsmall] with v hv hsmall'
  refine le_trans (measure_mono ?_) hv
  rintro z ⟨hz,hball⟩
  change dist z x < r at hball
  have hzU : z ∈ U := by
    change dist z x < r+1
    linarith
  have hzvU : z + v ∈ U := by
    change dist (z+v) x < r+1
    have hd := dist_triangle (z+v) z x
    have hdz : dist (z+v) z = ‖v‖ := by rw [dist_eq_norm,add_sub_cancel_left]
    rw [hdz] at hd
    linarith
  simp only [shifted,Set.mem_symmDiff,Set.mem_preimage] at hz ⊢
  simp only [B,Set.mem_inter_iff,hzU,hzvU,and_true]
  exact hz

/-- The measurable case of the main planar problem. -/
theorem nullMeasurable_case {S : Set Plane} (hS : S.Finite) {s : Plane} (hs : s ∈ S)
    {A : Set Plane} (hA : NullMeasurableSet A volume)
    (hpos : volume A ≠ 0) (hposC : volume Aᶜ ≠ 0) : CanToggle S s A := by
  apply toggle_of_shiftContinuous hS hs _ _ (shiftContinuous_of_nullMeasurable hA)
  · apply Set.nonempty_iff_ne_empty.mpr
    intro H
    simp [H] at hpos
  · apply Set.nonempty_iff_ne_empty.mpr
    intro H
    simp [H] at hposC

end
end DistinguishedPoint

namespace DistinguishedPoint
open Set Filter
open scoped Topology symmDiff
noncomputable section

private def C : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

private def category_rot (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ᵢ ℂ := by
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  refine ⟨⟨(u * ·),(u⁻¹ * ·),?_,?_⟩,?_⟩
  · intro z; simp [hn]
  · intro z; simp [hn]
  · apply Isometry.of_dist_eq
    intro a b
    change dist (u*a) (u*b) = dist a b
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,norm_mul,hu,one_mul]

private def category_copy (s : Plane) (x u : ℂ) (hu : ‖u‖ = 1) : Plane ≃ᵢ Plane :=
  (C.symm.toIsometryEquiv.trans (IsometryEquiv.addRight (-C.symm s))).trans
    ((category_rot u hu).trans ((IsometryEquiv.addRight x).trans C.toIsometryEquiv))

private theorem category_copy_eval (s p : Plane) (x u : ℂ) (hu : ‖u‖ = 1) :
    category_copy s x u hu p = C (x + u * (C.symm p - C.symm s)) := by
  change C (u * (C.symm p + -C.symm s) + x) = _
  rw [sub_eq_add_neg,add_comm x]

/-- A nonempty meager set cannot hit every rigid category_copy rooted in the set. -/
theorem not_traps_of_meagre {S E : Set Plane} {s : Plane} (hS : S.Finite)
    (hE : IsMeagre E) (hne : E.Nonempty) : ¬ Traps S s E := by
  classical
  intro ht
  let I := ↥(S \ {s})
  let _ : Fintype I := hS.sdiff.fintype
  let v (i : I) := C.symm i.val - C.symm s
  have hv (i : I) : v i ≠ 0 := by
    intro he
    exact i.property.2 (C.symm.injective (sub_eq_zero.mp he))
  have hhE : IsMeagre (C ⁻¹' E) := hE.preimage_of_isOpenMap C.continuous
    C.toIsometryEquiv.toHomeomorph.isOpenMap
  obtain ⟨p,hp⟩ := hne
  have hne' : (C ⁻¹' E).Nonempty := ⟨C.symm p,by simpa using hp⟩
  apply not_meagre_of_circle_steps v hv hne' _ hhE
  intro x hx u hu
  let e := category_copy s x u hu
  have hroot : e s ∈ E := by simpa [e,category_copy_eval] using hx
  obtain ⟨q,hq,heq⟩ := ht e hroot
  exact ⟨⟨q,hq⟩,by simpa [e,category_copy_eval,v] using heq⟩

private theorem toggle_meagre {S A : Set Plane} {s : Plane} (hS : S.Finite) (hs : s ∈ S)
    (hm : IsMeagre A) (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) : CanToggle S s A := by
  by_contra bad
  obtain ⟨x,hx⟩ := hA
  obtain ⟨y,hy⟩ := hAc
  let g := IsometryEquiv.addRight (y-x)
  let E := A ∆ (g ⁻¹' A)
  have hEy : x ∈ E := by
    have he : g x = y := by simp [g,sub_eq_add_neg]
    simpa [E,Set.mem_symmDiff,he,hx,show y ∉ A from hy]
  have hm' : IsMeagre (g ⁻¹' A) := hm.preimage_of_isOpenMap g.continuous g.toHomeomorph.isOpenMap
  have hE : IsMeagre E := (hm.union hm').mono (fun z hz => by
    change z ∈ A ∆ (g ⁻¹' A) at hz
    rw [Set.mem_symmDiff] at hz
    rcases hz with h|h
    · exact Or.inl h.1
    · exact Or.inr h.1)
  exact not_traps_of_meagre hS hE ⟨x,hEy⟩ (difference_traps hs bad g)

private theorem toggle_compl {S A : Set Plane} {s : Plane} (hs : s ∈ S) :
    CanToggle S s Aᶜ → CanToggle S s A := by
  rintro H
  obtain ⟨e₁,e₂,hroot,hanchors⟩ := (toggle_iff hs).mp H
  exact (toggle_iff hs).mpr ⟨e₁,e₂,by simpa [Set.mem_compl_iff] using hroot.not,fun t ht =>
    by simpa [Set.mem_compl_iff] using (hanchors t ht).not⟩

private theorem isMeagre_frontier_open {V : Set Plane} (hV : IsOpen V) : IsMeagre (frontier V) := by
  have hm : IsNowhereDense (frontier V) := by
    change interior (closure (frontier V)) = ∅
    rw [isClosed_frontier.closure_eq,← frontier_compl]
    exact interior_frontier hV.isClosed_compl
  exact hm.isMeagre

/-- The distinguished toggle is possible for all sets with the property of
Baire, including many sets which need not be Lebesgue measurable. -/
theorem baire_case {S A : Set Plane} {s : Plane} (hS : S.Finite) (hs : s ∈ S)
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) (hB : BaireMeasurableSet A) : CanToggle S s A := by
  classical
  obtain ⟨U,hU,hAU⟩ := hB.residualEq_isOpen
  let V := interior (closure U)
  have hV : IsOpen V := isOpen_interior
  have hUV : U ⊆ V := interior_maximal subset_closure hU
  have hcl : closure V = closure U :=
    Subset.antisymm (closure_minimal interior_subset isClosed_closure) (closure_mono hUV)
  have hVr : interior (closure V) = V := by rw [hcl]
  have hVEq : V =ᵇ closure U := by
    simpa only [V,closure_compl,compl_compl] using
      (closure_residualEq (s := (closure U)ᶜ) (isClosed_closure.isOpen_compl.isLocallyClosed)).compl
  have hAV : A =ᵇ V := hAU.trans ((closure_residualEq hU.isLocallyClosed).symm.trans hVEq.symm)
  by_cases hV0 : V = ∅
  · have hm : IsMeagre A := by
      change ∀ᶠ x in residual Plane, x ∉ A
      simpa [hV0,eventuallyEq_set] using hAV
    exact toggle_meagre hS hs hm hA hAc
  by_cases hV1 : V = univ
  · have hm : IsMeagre Aᶜ := by
      rw [IsMeagre,compl_compl]
      change ∀ᶠ x in residual Plane, x ∈ A
      simpa [hV1,eventuallyEq_set] using hAV
    exact toggle_compl hs (toggle_meagre hS hs hm hAc (by simpa using hA))
  let W := (closure V)ᶜ
  have hW : IsOpen W := isClosed_closure.isOpen_compl
  have hbne : (frontier V).Nonempty := nonempty_frontier_iff.mpr ⟨nonempty_iff_ne_empty.mpr hV0,hV1⟩
  obtain ⟨e,hNo⟩ := not_forall.mp
    (not_traps_of_meagre (s := s) hS (isMeagre_frontier_open hV) hbne)
  obtain ⟨he,hrest⟩ := _root_.not_imp.mp hNo
  -- Pick an isometry centered at a boundary point whose other sites avoid the boundary.
  push_neg at hrest
  let T := ↥(S \ {s})
  let _ : Fintype T := hS.sdiff.fintype
  let L := ↥S
  let _ : Fintype L := hS.fintype
  have hnear (q : T) : ∀ᶠ w in 𝓝 (0 : Plane), e q.val + w ∈ V ↔ e q.val ∈ V := by
    by_cases heq : e q.val ∈ V
    · have H : ∀ᶠ w in 𝓝 (0 : Plane), e q.val + w ∈ V := by
        have hh : ContinuousAt (fun w : Plane => e q.val + w) (0 : Plane) :=
          (continuous_const.add continuous_id).continuousAt
        exact hh.eventually_mem (by simpa using hV.mem_nhds heq)
      simpa [heq] using H
    · have heqW : e q.val ∈ W := by
        have hh := hrest q.val q.property
        rw [frontier, hV.interior_eq] at hh
        exact fun hc => hh ⟨hc,heq⟩
      have H : ∀ᶠ w in 𝓝 (0 : Plane), e q.val + w ∈ W := by
        have hh : ContinuousAt (fun w : Plane => e q.val + w) (0 : Plane) :=
          (continuous_const.add continuous_id).continuousAt
        exact hh.eventually_mem (by simpa using hW.mem_nhds heqW)
      exact H.mono fun w hw => iff_of_false (fun h => hw (subset_closure h)) heq
  obtain ⟨r,hr,hrall⟩ := Metric.mem_nhds_iff.mp (Filter.eventually_all.mpr hnear)
  have hrootV : e s ∈ closure V := he.1
  have hrootW : e s ∈ closure W := by
    rw [show W = (closure V)ᶜ by rfl,closure_compl,hVr]
    exact fun h => he.2 (hV.interior_eq.symm ▸ h)
  have pick_near {O : Set Plane} (ho : IsOpen O) (hroot : e s ∈ closure O) :
      ∃ w ∈ Metric.ball (0 : Plane) r, e s + w ∈ O ∧
        ∀ q : L, e q.val + w ∈ A ↔ e q.val + w ∈ V := by
    let R := {w : Plane | ∀ q : L, e q.val + w ∈ A ↔ e q.val + w ∈ V}
    have hR : R ∈ residual Plane := by
      refine Filter.eventually_all.mpr ?_
      intro q
      let g := (IsometryEquiv.addLeft (e q.val)).toHomeomorph
      exact (tendsto_residual_of_isOpenMap g.continuous g.isOpenMap).eventually (Filter.eventuallyEq_set.mp hAV)
    let B := Metric.ball (0 : Plane) r ∩ (fun w => e s + w) ⁻¹' O
    have hBo : IsOpen B := Metric.isOpen_ball.inter (ho.preimage (continuous_const.add continuous_id))
    have hBne : B.Nonempty := by
      obtain ⟨z,hz,hrz⟩ := Metric.mem_closure_iff.mp hroot r hr
      refine ⟨z-e s,?_,?_⟩
      · simpa [Metric.mem_ball,dist_eq_norm,norm_sub_rev] using hrz
      · change e s + (z-e s) ∈ O
        convert hz using 1 <;> abel
    obtain ⟨w,hw,hR⟩ := (dense_of_mem_residual hR).inter_open_nonempty B hBo hBne
    exact ⟨w,hw.1,hw.2,hR⟩
  obtain ⟨w₁,hw₁,h₁,hG₁⟩ := pick_near hV hrootV
  obtain ⟨w₂,hw₂,h₂,hG₂⟩ := pick_near hW hrootW
  let e₁ := e.trans (IsometryEquiv.addRight w₁)
  let e₂ := e.trans (IsometryEquiv.addRight w₂)
  apply (toggle_iff hs).mpr
  refine ⟨e₁,e₂,?_,?_⟩
  · have H₁ := (hG₁ ⟨s,hs⟩).mpr h₁
    have H₂ : e s + w₂ ∉ A := fun h => h₂ (subset_closure ((hG₂ ⟨s,hs⟩).mp h))
    exact iff_of_true H₁ H₂
  · intro q hq
    exact (hG₁ ⟨q,hq.1⟩).trans ((hrall hw₁ ⟨q,hq⟩).trans
      ((hrall hw₂ ⟨q,hq⟩).symm.trans (hG₂ ⟨q,hq.1⟩).symm))

end
end DistinguishedPoint

open Set MeasureTheory
open scoped ENNReal symmDiff

theorem OMA.solution : OMA.R_mo_338437_R1.H1 := by
  classical
  intro S hS s hs A hA hAc hRule
  have hbad : ¬ DistinguishedPoint.CanToggle S s A :=
    (DistinguishedPoint.no_toggle_iff_rule hs).mpr hRule
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    exact hbad (DistinguishedPoint.toggle_of_shiftContinuous hS hs hA hAc
      (DistinguishedPoint.shiftContinuous_of_nullMeasurable hn))
  · intro hb
    exact hbad (DistinguishedPoint.baire_case hS hs hA hAc hb)
  · have hT : (S \ {s}).Nonempty := by
      by_contra hT
      have he : S = {s} := by
        apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr hs)
        intro t ht
        change t = s
        by_contra hne
        exact hT ⟨t, ht, by simpa using hne⟩
      exact hbad (by
        rw [he]
        exact DistinguishedPoint.toggle_singleton hA hAc s)
    obtain ⟨c, r, hc, hr, hbound⟩ := DistinguishedPoint.plane_outer_bound hS hT
    exact ⟨c, r, hc, hr, fun g ↦ hbound _ (DistinguishedPoint.difference_traps hs hbad g)⟩
