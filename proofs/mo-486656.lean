import OMAStatements.S_mo_486656

/-! Separate the elementary necessity and area identity from smooth division by
a submersion and the planar flow-box theorem. -/
namespace GeneratingConditions
noncomputable section
open OMA.S_mo_486656 Filter
open scoped Topology ContDiff

def H1 : Prop := ∀ φ : GermFun, Generates φ → Criterion φ

/-- Smooth division in submersion coordinates (Hadamard's lemma). -/
def H2 : Prop := ∀ φ : GermFun, smooth φ → Criterion φ →
  ∃ a p q : GermFun, smooth a ∧ smooth p ∧ smooth q ∧ a 0 = 0 ∧
    (p 0 ≠ 0 ∨ q 0 ≠ 0) ∧ ∀ᶠ z in 𝓝 (0 : Plane),
      A φ z = a z * p z ∧ B φ z = a z * q z

/-- Every nonsingular smooth planar one-form is locally a multiple of dv. -/
def H3 : Prop := ∀ p q : GermFun, smooth p → smooth q → (p 0 ≠ 0 ∨ q 0 ≠ 0) →
  ∃ h v : GermFun, smooth h ∧ smooth v ∧ v 0 = 0 ∧
    ∀ᶠ z in 𝓝 (0 : Plane), p z = h z * dx v z ∧ q z = h z * dy v z

/-- Take the exterior derivative of x dy - dφ = u dv. -/
def H4 : Prop := ∀ φ u v : GermFun, smooth φ → smooth u → smooth v →
  (∀ᶠ z in 𝓝 (0 : Plane), A φ z = u z * dx v z ∧ B φ z = u z * dy v z) →
    ∀ᶠ z in 𝓝 (0 : Plane), jac u v z = 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_486656.main := by
  intro necessity division coordinates area φ hφ
  refine ⟨necessity φ, ?_⟩
  intro criterion
  obtain ⟨a,p,q,ha,hp,hq,ha0,hn,hcoeff⟩ := division φ hφ criterion
  obtain ⟨h,v,hh,hv,hv0,hrep⟩ := coordinates p q hp hq hn
  let u : GermFun := fun z => a z * h z
  have hu : smooth u := (ha.and hh).mono (fun _ hx => hx.1.mul hx.2)
  have hboth : ∀ᶠ z in 𝓝 (0 : Plane), A φ z = u z * dx v z ∧ B φ z = u z * dy v z := by
    filter_upwards [hcoeff,hrep] with z hz hz'
    exact ⟨by change A φ z = (a z * h z) * dx v z; rw [hz.1,hz'.1,mul_assoc], by change B φ z = (a z * h z) * dy v z; rw [hz.2,hz'.2,mul_assoc]⟩
  refine ⟨u,v,hu,hv,by simp [u,ha0],hv0,?_⟩
  exact (area φ u v hφ hu hv hboth).and hboth

end
end GeneratingConditions


/- The zero-set test follows by taking a regular coefficient in the factorization
   of the one-form proposed in Robert Bryant's comments on MathOverflow 486656. -/
open OMA.S_mo_486656 Filter
open scoped ContDiff Topology

private theorem partialDifferentiable (f : GermFun) (v : Plane) (hf : smooth f) :
    DifferentiableAt ℝ (fun x => fderiv ℝ f x v) 0 := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) 0 := (contDiffAt_infty.mp hf.self_of_nhds 2).fderiv_right (by norm_num)
  exact hd.differentiableAt (by simp) |>.clm_apply (differentiableAt_const v)

private theorem coefficientTest (a b u p q : GermFun) (hu : DifferentiableAt ℝ u 0)
    (hp : DifferentiableAt ℝ p 0) (u0 : u 0 = 0) (p0 : p 0 ≠ 0)
    (du : fderiv ℝ u 0 ≠ 0) (ha : a =ᶠ[𝓝 0] u * p) (hb : b =ᶠ[𝓝 0] u * q) : Tests a b := by
  constructor
  · rw [ha.fderiv_eq, fderiv_mul hu hp,u0,zero_smul,zero_add]
    exact smul_ne_zero p0 du
  · filter_upwards [ha,hb,hp.continuousAt.eventually_ne p0] with z hz ht hn
    intro h
    have prod0 : u z * p z = 0 := hz.symm.trans h
    have uz := (mul_eq_zero.mp prod0).resolve_right hn
    simpa [Pi.mul_apply,uz] using ht

theorem GeneratingConditions.proof1 : GeneratingConditions.H1 := by
  intro φ g
  obtain ⟨u,v,hu,hv,uz,_,h⟩ := g
  obtain ⟨hj,ha0,hb0⟩ := h.self_of_nhds
  have ha : A φ =ᶠ[𝓝 0] u * dx v := h.mono (fun _ hx => hx.2.1)
  have hb : B φ =ᶠ[𝓝 0] u * dy v := h.mono (fun _ hx => hx.2.2)
  refine ⟨by simpa [uz] using ha0,by simpa [uz] using hb0,?_⟩
  have du : fderiv ℝ u 0 ≠ 0 := by
    intro hz
    simp [jac,dx,dy,hz] at hj
  have ud : DifferentiableAt ℝ u 0 := hu.self_of_nhds.differentiableAt (by simp)
  by_cases p : dx v 0 ≠ 0
  · exact Or.inl (coefficientTest _ _ _ _ _ ud (partialDifferentiable v (1,0) hv) uz p du ha hb)
  · have q : dy v 0 ≠ 0 := by
      intro hq
      simp [jac,not_ne_iff.mp p,hq] at hj
    exact Or.inr (coefficientTest _ _ _ _ _ ud (partialDifferentiable v (0,1) hv) uz q du hb ha)

/- Compact-interval integration lemmas adapted from OpenAI's ThreeTorus.PositiveLaws,
   commit 3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0. -/
noncomputable section
namespace GeneratingDivision
open OMA.S_mo_486656 MeasureTheory Set Filter Metric
open scoped ContDiff Topology
/-- Compact-parameter differentiation, used by the exact passage near epsilon=0. -/
lemma hasFDerivAt_compact_integral
    {E : Type} {G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : E × ℝ → G} (hF : ContDiff ℝ 1 F) (a b : ℝ) (x : E) :
    HasFDerivAt (fun y => ∫ t in a..b, F (y,t))
      (∫ t in a..b, (fderiv ℝ F (x,t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) x := by
  let D : E × ℝ → E →L[ℝ] G := fun p =>
    (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)
  have hD : Continuous D := hF.continuous_fderiv (by norm_num) |>.clm_comp continuous_const
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hD.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le''
    (F := fun y t => F (y,t)) (F' := fun y t => D (y,t))
    (bound := fun _ => C) (Metric.closedBall_mem_nhds x (by norm_num : (0:ℝ)<1)) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_
  · exact Eventually.of_forall (fun y => (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    intro y hy
    exact hC (y,t) ⟨hy,uIoc_subset_uIcc ht⟩
  · exact Eventually.of_forall (fun t y _ => by
      simpa [D,Function.comp_def] using ((hF.differentiable one_ne_zero ((ContinuousLinearMap.inl ℝ E ℝ) y+(0,t))).hasFDerivAt).comp y
        ((ContinuousLinearMap.inl ℝ E ℝ).hasFDerivAt.add_const (0,t)))

/-- Smooth parameter integration over a fixed compact interval. -/
lemma contDiff_compact_integral
    {E : Type} {G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (n : ℕ) {F : E × ℝ → G} (hF : ContDiff ℝ n F) (a b : ℝ) :
    ContDiff ℝ n (fun y => ∫ t in a..b, F (y,t)) := by
  induction n generalizing G with
  | zero =>
    apply contDiff_zero.mpr
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous (Function.uncurry (fun y t => F (y,t))) from hF.continuous) a b
  | succ n ih =>
    let D : E × ℝ → E →L[ℝ] G := fun p =>
      (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ E ℝ)
    have hD : ContDiff ℝ n D := (hF.fderiv_right (by simp)).clm_comp contDiff_const
    have hder (x : E) := hasFDerivAt_compact_integral (hF.of_le (by exact_mod_cast Nat.succ_pos n)) a b x
    rw [show ((n+1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞)+1 by simp, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hder x).differentiableAt, ?_, ?_⟩
    · simp
    · have heq : fderiv ℝ (fun y => ∫ t in a..b, F (y,t)) =
          fun y => ∫ t in a..b, D (y,t) := by
        funext y
        exact (hder y).fderiv
      rw [heq]
      exact ih hD

lemma smooth_compact_integral
    {E : Type} {G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {F : E × ℝ → G} (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (a b : ℝ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => ∫ t in a..b, F (y,t)) := by
  rw [contDiff_infty]
  intro n
  exact contDiff_compact_integral n (hF.of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))) a b


end GeneratingDivision
end

noncomputable section
namespace GeneratingDivision
open OMA.S_mo_486656 MeasureTheory Set Filter
open scoped ContDiff Topology

theorem extendGerm {f : GermFun} (h : smooth f) :
    ∃ F : GermFun, ContDiff ℝ ∞ F ∧ F =ᶠ[𝓝 0] f := by
  obtain ⟨c,hc,_,cs,_,c0⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) h
  let β : ContDiffBump (1 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have b0 : β (0:ℝ)=0 := β.zero_of_le_dist (by change (1/2:ℝ) ≤ dist 0 1;norm_num [Real.dist_eq])
  refine ⟨fun z => β (c z) * f z,contDiff_iff_contDiffAt.mpr (fun z => ?_),?_⟩
  · by_cases hz : z ∈ tsupport c
    · exact (β.contDiff.comp cs).contDiffAt.mul (hc hz)
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      change c y=0 at hy
      simp [hy,b0]
  · have ct : Tendsto c (𝓝 0) (𝓝 1) := c0 ▸ cs.continuous.continuousAt
    filter_upwards [ct.eventually β.eventuallyEq_one] with y hy
    change β (c y)=1 at hy
    simp [hy]

theorem regularChart (a : GermFun) (ha : smooth a) (a0 : a 0=0) (ne : fderiv ℝ a 0 ≠ 0) :
    ∃ (L : Plane →L[ℝ] ℝ) (v : Plane) (F G : Plane → Plane), L v = 1 ∧ F 0=0 ∧ G 0=0 ∧
      (∀ z, L (F z)=a z) ∧ (∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ F z) ∧
      (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ G y) ∧
      (∀ᶠ z in 𝓝 0, G (F z)=z) ∧ (∀ᶠ y in 𝓝 0, F (G y)=y) := by
  let L := fderiv ℝ a 0
  have nv : ∃ w, L w ≠ 0 := by
    by_contra! h
    apply ne
    apply ContinuousLinearMap.ext
    intro x
    exact h x
  obtain ⟨w,hw⟩ := nv
  let v := (L w)⁻¹ • w
  have lv : L v = 1 := by simp [v,hw]
  let F (z : Plane) := z + (a z - L z) • v
  have f0 : F 0=0 := by simp [F,a0]
  have lf (z : Plane) : L (F z)=a z := by simp [F,lv]
  have fs : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ F z := ha.mono (fun _ hx => contDiffAt_id.add ((hx.sub L.contDiff.contDiffAt).smul contDiffAt_const))
  let I := ContinuousLinearEquiv.refl ℝ Plane
  have fd : HasFDerivAt F (I : Plane →L[ℝ] Plane) 0 := by
    have ad : HasFDerivAt a L 0 := (ha.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have zd := (ad.sub L.hasFDerivAt).smul_const v
    simpa [F,I,Pi.add_def] using (hasFDerivAt_id (𝕜 := ℝ) (0:Plane)).add zd
  let e := fs.self_of_nhds.toOpenPartialHomeomorph F fd (by simp)
  have co : (e : Plane → Plane)=F := rfl
  have src : (0:Plane)∈e.source := fs.self_of_nhds.mem_toOpenPartialHomeomorph_source fd (by simp)
  have tgt : (0:Plane)∈e.target := by rw [← f0];exact e.map_source src
  have g0 : e.symm 0=0 := by simpa only [co,f0] using e.left_inv src
  have gt : Tendsto e.symm (𝓝 0) (𝓝 0) := by simpa only [g0] using (e.symm.continuousAt tgt).tendsto
  have hunit : IsUnit (fderiv ℝ F 0) := by rw [fd.fderiv];exact isUnit_one
  have eu : ∀ᶠ z in 𝓝 0, IsUnit (fderiv ℝ F z) :=
    (fs.self_of_nhds.continuousAt_fderiv (by simp)).eventually (Units.isOpen.mem_nhds hunit)
  refine ⟨L,v,F,e.symm,lv,f0,g0,lf,fs,?_,e.eventually_left_inverse src,?_⟩
  · filter_upwards [e.open_target.mem_nhds tgt,gt.eventually fs,gt.eventually eu] with y hy fy yu
    let d := fderiv ℝ F (e.symm y)
    have bij := ContinuousLinearMap.isUnit_iff_bijective.mp yu
    let A := ContinuousLinearEquiv.ofBijective d (LinearMap.ker_eq_bot.mpr bij.1) (LinearMap.range_eq_top.mpr bij.2)
    have hD : HasFDerivAt F (A : Plane →L[ℝ] Plane) (e.symm y) := (fy.differentiableAt (by simp)).hasFDerivAt
    exact e.contDiffAt_symm hy hD fy
  · simpa only [co,f0] using e.eventually_right_inverse' src
end GeneratingDivision
end

noncomputable section
namespace GeneratingDivision
open OMA.S_mo_486656 MeasureTheory Set Filter
open scoped ContDiff Topology

theorem lineDivide (H : GermFun) (hH : ContDiff ℝ ∞ H) (L : Plane →L[ℝ] ℝ) (v : Plane) :
    ∃ B : GermFun, ContDiff ℝ ∞ B ∧ ∀ z, H z-H (z-L z • v) = L z * B z := by
  let P (z : Plane) := z-L z • v
  let X (z : Plane × ℝ) := P z.1 + (z.2 * L z.1) • v
  have pSmooth : ContDiff ℝ ∞ P := contDiff_id.sub (L.contDiff.smul contDiff_const)
  have xSmooth : ContDiff ℝ ∞ X := (pSmooth.comp contDiff_fst).add
    ((contDiff_snd.mul (L.contDiff.comp contDiff_fst)).smul contDiff_const)
  let U (z : Plane × ℝ) : ℝ := fderiv ℝ H (X z) v
  have uSmooth : ContDiff ℝ ∞ U := by
    have dh : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
    exact (dh.comp xSmooth).clm_apply contDiff_const
  let B (z : Plane) := ∫ t in (0:ℝ)..1, U (z,t)
  refine ⟨B,smooth_compact_integral uSmooth 0 1,fun z => ?_⟩
  have deriv (t : ℝ) : HasDerivAt (fun t => H (X (z,t))) (L z * U (z,t)) t := by
    have path : HasDerivAt (fun t : ℝ => X (z,t)) (L z • v) t := by
      simpa [X] using (((hasDerivAt_id t).mul_const (L z)).smul_const v).const_add (P z)
    have hd := ((hH.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t path
    simpa [U,Function.comp_def,smul_eq_mul] using hd
  have ct : Continuous (fun t : ℝ => L z * U (z,t)) := continuous_const.mul (uSmooth.continuous.comp (continuous_const.prodMk continuous_id))
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => deriv t) (ct.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at integral
  simpa [B,X,P] using integral.symm
end GeneratingDivision
end

noncomputable section
namespace GeneratingDivision
open OMA.S_mo_486656 MeasureTheory Set Filter
open scoped ContDiff Topology

theorem regularDivide (a b : GermFun) (ha : smooth a) (hb : smooth b) (a0 : a 0=0)
    (test : Tests a b) : ∃ q : GermFun, smooth q ∧ ∀ᶠ z in 𝓝 0, b z=a z*q z := by
  obtain ⟨L,v,F,G,lv,f0,g0,lf,fs,gs,gf,fg⟩ := regularChart a ha a0 test.1
  have ft : Tendsto F (𝓝 0) (𝓝 0) := by simpa only [f0] using fs.self_of_nhds.continuousAt.tendsto
  have gt : Tendsto G (𝓝 0) (𝓝 0) := by simpa only [g0] using gs.self_of_nhds.continuousAt.tendsto
  have hs : smooth (b ∘ G) := by
    filter_upwards [gs,gt.eventually hb] with z gz bz
    exact bz.comp z gz
  obtain ⟨H,hH,agree⟩ := extendGerm hs
  obtain ⟨Q,hQ,hform⟩ := lineDivide H hH L v
  let P (y : Plane) := y-L y • v
  have pt : Tendsto P (𝓝 0) (𝓝 0) := by
    have cp : Continuous P := continuous_id.sub (L.continuous.smul continuous_const)
    simpa [P] using cp.continuousAt (x := 0) |>.tendsto
  have zero : ∀ᶠ y in 𝓝 0, H (P y)=0 := by
    filter_upwards [pt.eventually agree,pt.eventually fg,(gt.comp pt).eventually test.2] with y eq inv vanish
    change H (P y)=b (G (P y)) at eq
    rw [eq]
    apply vanish
    have val := lf (G (P y))
    rw [inv] at val
    simpa [P,lv] using val.symm
  refine ⟨Q ∘ F, fs.mono (fun z hz => hQ.contDiffAt.comp z hz),?_⟩
  filter_upwards [ft.eventually agree,ft.eventually zero,gf] with z eq zr inv
  change H (F z)=b (G (F z)) at eq
  rw [inv] at eq
  have h := hform (F z)
  change H ((F z)-L (F z) • v)=0 at zr
  rw [zr,sub_zero,eq,lf] at h
  exact h

private theorem smoothPart (f : GermFun) (v : Plane) (hf : smooth f) :
    smooth (fun x => fderiv ℝ f x v) := by
  filter_upwards [hf] with z hz
  exact (hz.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
end GeneratingDivision

open OMA.S_mo_486656 GeneratingDivision Filter
open scoped Topology ContDiff

theorem GeneratingConditions.proof2 : GeneratingConditions.H2 := by
  intro φ hφ criterion
  obtain ⟨a0,b0,test⟩ := criterion
  have ha : smooth (A φ) := (smoothPart φ (1,0) hφ).mono (fun _ hx => hx.neg)
  have hb : smooth (B φ) := (smoothPart φ (0,1) hφ).mono (fun _ hx => contDiffAt_fst.sub hx)
  have one : smooth (fun _ => 1) := Eventually.of_forall (fun _ => contDiffAt_const)
  rcases test with t|t
  · obtain ⟨q,hq,eq⟩ := regularDivide _ _ ha hb a0 t
    exact ⟨_,_,_,ha,one,hq,a0,Or.inl one_ne_zero,eq.mono (fun z hz => ⟨(mul_one _).symm,hz⟩)⟩
  · obtain ⟨q,hq,eq⟩ := regularDivide _ _ hb ha b0 t
    exact ⟨_,_,_,hb,hq,one,b0,Or.inr one_ne_zero,eq.mono (fun z hz => ⟨hz,(mul_one _).symm⟩)⟩
end

/- The smooth global flow for compactly supported vector fields is adapted from
   the Antigravity Hilbert-Arnold formalization in the shared proof collection. -/

namespace GeneratingFlow

open Set Filter Topology Metric

open scoped ContDiff RealInnerProductSpace BigOperators NNReal
open Set Filter Topology Metric MeasureTheory intervalIntegral
open Set Filter Topology Metric MeasureTheory
open Set Filter Topology Metric TopologicalSpace

noncomputable section

def TendstoJet {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : Filter ι) (m : ℕ) (K : Set E) (f : ι → E → F) (f₀ : E → F) : Prop :=
  ∀ j ≤ m, TendstoUniformlyOn (fun i x => iteratedFDeriv ℝ j (f i) x)
    (iteratedFDeriv ℝ j f₀) l K

lemma tendstoJet_mono_order {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {K : Set E} {f : ι → E → F} {f₀ : E → F}
    (h : TendstoJet l m₂ K f f₀) : TendstoJet l m₁ K f f₀ :=
  fun j hj => h j (le_trans hj hm)

lemma tendstoJet_mono_set {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {m : ℕ} {K₁ K₂ : Set E} (hK : K₁ ⊆ K₂) {f : ι → E → F} {f₀ : E → F}
    (h : TendstoJet l m K₂ f f₀) : TendstoJet l m K₁ f f₀ :=
  fun j hj => (h j hj).mono hK

lemma tendstoJet_zero_iff {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {K : Set E} {f : ι → E → F} {f₀ : E → F} :
    TendstoJet l 0 K f f₀ ↔ TendstoUniformlyOn f f₀ l K := by
  simp only [TendstoJet, Nat.le_zero, forall_eq, Metric.tendstoUniformlyOn_iff, dist_eq_norm]
  refine forall₂_congr fun ε _ => Filter.eventually_congr (Eventually.of_forall fun i => ?_)
  refine forall₂_congr fun x _ => ?_
  have hsub : iteratedFDeriv ℝ 0 f₀ x - iteratedFDeriv ℝ 0 (f i) x =
      (continuousMultilinearCurryFin0 ℝ E F).symm (f₀ x - f i x) := by
    ext
    simp [iteratedFDeriv_zero_eq_comp]
  rw [hsub, LinearIsometryEquiv.norm_map]

lemma tendstoJet_succ_iff {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {m : ℕ} {K : Set E} {f : ι → E → F} {f₀ : E → F} :
    TendstoJet l (m + 1) K f f₀ ↔
      TendstoUniformlyOn f f₀ l K ∧
      TendstoJet l m K (fun i => fderiv ℝ (f i)) (fderiv ℝ f₀) := by
  have hnorm_eq : ∀ (j : ℕ) (a b : E → F) (x : E),
      ‖iteratedFDeriv ℝ (j + 1) a x - iteratedFDeriv ℝ (j + 1) b x‖ =
      ‖iteratedFDeriv ℝ j (fderiv ℝ a) x - iteratedFDeriv ℝ j (fderiv ℝ b) x‖ := by
    intro j a b x
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
    simp only [Function.comp_apply]
    rw [← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
  constructor
  · intro h
    refine ⟨tendstoJet_zero_iff.mp (tendstoJet_mono_order (Nat.zero_le _) h), fun j hj => ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h (j + 1) (Nat.add_le_add_right hj 1)) ε hε]
      with i hi x hx
    simpa [dist_eq_norm, hnorm_eq] using hi x hx
  · rintro ⟨h0, hf⟩ j hj
    rcases j with _ | j
    · exact tendstoJet_zero_iff.mpr h0 0 le_rfl
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp
        (hf j (Nat.le_of_succ_le_succ hj)) ε hε] with i hi x hx
      simpa [dist_eq_norm, hnorm_eq] using hi x hx

lemma tendstoJet_const {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (l : Filter ι) (m : ℕ) (K : Set E) (f₀ : E → F) :
    TendstoJet l m K (fun _ => f₀) f₀ := by
  intro j _
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact Eventually.of_forall fun _ _ _ => by simpa using hε

lemma tendstoJet_congr_eventually {ι E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {m : ℕ} {K U₀ : Set E} (hU₀ : IsOpen U₀) (hKU₀ : K ⊆ U₀)
    {f g : ι → E → F} {f₀ g₀ : E → F}
    (hfg : ∀ᶠ i in l, EqOn (f i) (g i) U₀) (hfg₀ : EqOn f₀ g₀ U₀)
    (hf : TendstoJet l m K f f₀) : TendstoJet l m K g g₀ := by
  intro j hj
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hfg, Metric.tendstoUniformlyOn_iff.mp (hf j hj) ε hε] with i hi hdist x hx
  have hx_nhds : U₀ ∈ 𝓝 x := hU₀.mem_nhds (hKU₀ hx)
  have heq_i : iteratedFDeriv ℝ j (g i) x = iteratedFDeriv ℝ j (f i) x :=
    (Filter.EventuallyEq.iteratedFDeriv ℝ (Filter.eventuallyEq_of_mem hx_nhds hi.symm) j).eq_of_nhds
  have heq_0 : iteratedFDeriv ℝ j g₀ x = iteratedFDeriv ℝ j f₀ x :=
    (Filter.EventuallyEq.iteratedFDeriv ℝ
      (Filter.eventuallyEq_of_mem hx_nhds hfg₀.symm) j).eq_of_nhds
  rw [heq_i, heq_0]
  exact hdist x hx

lemma tendstoJet_clm_postcomp {ι E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {m : ℕ} {K U₀ : Set E} (hU₀ : IsOpen U₀) (hKU₀ : K ⊆ U₀)
    (L : F →L[ℝ] G) {f : ι → E → F} {f₀ : E → F}
    (hf_cd : ∀ᶠ i in l, ContDiffOn ℝ m (f i) U₀)
    (hf₀_cd : ContDiffOn ℝ m f₀ U₀)
    (hf : TendstoJet l m K f f₀) :
    TendstoJet l m K (fun i x => L (f i x)) (fun x => L (f₀ x)) := by
  intro j hj
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hf_cd, Metric.tendstoUniformlyOn_iff.mp (hf j hj) (ε / (‖L‖ + 1))
    (div_pos hε (by positivity))] with i hfi hi x hx
  have hx_nhds : U₀ ∈ 𝓝 x := hU₀.mem_nhds (hKU₀ hx)
  have h1 : iteratedFDeriv ℝ j (⇑L ∘ f₀) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j f₀ x) :=
    L.iteratedFDeriv_comp_left (hf₀_cd.contDiffAt hx_nhds) (mod_cast hj)
  have h2 : iteratedFDeriv ℝ j (⇑L ∘ f i) x =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (f i) x) :=
    L.iteratedFDeriv_comp_left (hfi.contDiffAt hx_nhds) (mod_cast hj)
  change dist ((iteratedFDeriv ℝ j (⇑L ∘ f₀)) x) ((iteratedFDeriv ℝ j (⇑L ∘ f i)) x) < ε
  rw [dist_eq_norm, h1, h2]
  have hsub : L.compContinuousMultilinearMap (iteratedFDeriv ℝ j f₀ x) -
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j (f i) x) =
      L.compContinuousMultilinearMap (iteratedFDeriv ℝ j f₀ x - iteratedFDeriv ℝ j (f i) x) := by
    ext v
    simp
  rw [hsub]
  calc ‖L.compContinuousMultilinearMap (iteratedFDeriv ℝ j f₀ x - iteratedFDeriv ℝ j (f i) x)‖
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j f₀ x - iteratedFDeriv ℝ j (f i) x‖ :=
      L.norm_compContinuousMultilinearMap_le _
    _ ≤ (‖L‖ + 1) * ‖iteratedFDeriv ℝ j f₀ x - iteratedFDeriv ℝ j (f i) x‖ := by
      gcongr; linarith
    _ < (‖L‖ + 1) * (ε / (‖L‖ + 1)) := by
      have hdist := hi x hx
      rw [dist_eq_norm] at hdist
      exact mul_lt_mul_of_pos_left hdist (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

lemma tendstoJet_add {ι E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ι} {m : ℕ} {K U₀ : Set E} (hU₀ : IsOpen U₀) (hKU₀ : K ⊆ U₀)
    {f g : ι → E → F} {f₀ g₀ : E → F}
    (hf_cd : ∀ᶠ i in l, ContDiffOn ℝ m (f i) U₀)
    (hg_cd : ∀ᶠ i in l, ContDiffOn ℝ m (g i) U₀)
    (hf₀_cd : ContDiffOn ℝ m f₀ U₀)
    (hg₀_cd : ContDiffOn ℝ m g₀ U₀)
    (hf : TendstoJet l m K f f₀) (hg : TendstoJet l m K g g₀) :
    TendstoJet l m K (fun i x => f i x + g i x) (fun x => f₀ x + g₀ x) := by
  intro j hj
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hf_cd, hg_cd,
    Metric.tendstoUniformlyOn_iff.mp (hf j hj) (ε / 2) (half_pos hε),
    Metric.tendstoUniformlyOn_iff.mp (hg j hj) (ε / 2) (half_pos hε)]
    with i hfi hgi hif hig x hx
  have hx_nhds : U₀ ∈ 𝓝 x := hU₀.mem_nhds (hKU₀ hx)
  have h_add0 : iteratedFDeriv ℝ j (fun y => f₀ y + g₀ y) x =
      iteratedFDeriv ℝ j f₀ x + iteratedFDeriv ℝ j g₀ x :=
    iteratedFDeriv_add_apply ((hf₀_cd.contDiffAt hx_nhds).of_le (mod_cast hj))
      ((hg₀_cd.contDiffAt hx_nhds).of_le (mod_cast hj))
  have h_addi : iteratedFDeriv ℝ j (fun y => f i y + g i y) x =
      iteratedFDeriv ℝ j (f i) x + iteratedFDeriv ℝ j (g i) x :=
    iteratedFDeriv_add_apply ((hfi.contDiffAt hx_nhds).of_le (mod_cast hj))
      ((hgi.contDiffAt hx_nhds).of_le (mod_cast hj))
  rw [dist_eq_norm, h_add0, h_addi, add_sub_add_comm]
  have h1 := hif x hx
  have h2 := hig x hx
  rw [dist_eq_norm] at h1 h2
  linarith [norm_add_le (iteratedFDeriv ℝ j f₀ x - iteratedFDeriv ℝ j (f i) x)
    (iteratedFDeriv ℝ j g₀ x - iteratedFDeriv ℝ j (g i) x)]

lemma tendstoJet_prodMk {ι E F₁ F₂ : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {l : Filter ι} {m : ℕ} {K U₀ : Set E} (hU₀ : IsOpen U₀) (hKU₀ : K ⊆ U₀)
    {f : ι → E → F₁} {g : ι → E → F₂} {f₀ : E → F₁} {g₀ : E → F₂}
    (hf_cd : ∀ᶠ i in l, ContDiffOn ℝ m (f i) U₀)
    (hg_cd : ∀ᶠ i in l, ContDiffOn ℝ m (g i) U₀)
    (hf₀_cd : ContDiffOn ℝ m f₀ U₀)
    (hg₀_cd : ContDiffOn ℝ m g₀ U₀)
    (hf : TendstoJet l m K f f₀) (hg : TendstoJet l m K g g₀) :
    TendstoJet l m K (fun i x => (f i x, g i x)) (fun x => (f₀ x, g₀ x)) := by
  have hsum := tendstoJet_add hU₀ hKU₀
    (by filter_upwards [hf_cd] with i hi
        exact (ContinuousLinearMap.inl ℝ F₁ F₂).contDiff.comp_contDiffOn hi)
    (by filter_upwards [hg_cd] with i hi
        exact (ContinuousLinearMap.inr ℝ F₁ F₂).contDiff.comp_contDiffOn hi)
    ((ContinuousLinearMap.inl ℝ F₁ F₂).contDiff.comp_contDiffOn hf₀_cd)
    ((ContinuousLinearMap.inr ℝ F₁ F₂).contDiff.comp_contDiffOn hg₀_cd)
    (tendstoJet_clm_postcomp hU₀ hKU₀ (ContinuousLinearMap.inl ℝ F₁ F₂) hf_cd hf₀_cd hf)
    (tendstoJet_clm_postcomp hU₀ hKU₀ (ContinuousLinearMap.inr ℝ F₁ F₂) hg_cd hg₀_cd hg)
  refine tendstoJet_congr_eventually hU₀ hKU₀ ?_ ?_ hsum
  · exact Eventually.of_forall fun i x _ => Prod.ext (by simp) (by simp)
  · exact fun x _ => Prod.ext (by simp) (by simp)

lemma tendstoUniformlyOn_bilin {ι E F₁ F₂ G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {B : F₁ × F₂ → G} (hB : IsBoundedBilinearMap ℝ B)
    {l : Filter ι} {K : Set E} (hK : IsCompact K)
    {f : ι → E → F₁} {g : ι → E → F₂} {f₀ : E → F₁} {g₀ : E → F₂}
    (hf₀ : ContinuousOn f₀ K) (hg₀ : ContinuousOn g₀ K)
    (hf : TendstoUniformlyOn f f₀ l K) (hg : TendstoUniformlyOn g g₀ l K) :
    TendstoUniformlyOn (fun i x => B (f i x, g i x)) (fun x => B (f₀ x, g₀ x)) l K := by
  obtain ⟨C, hC_pos, hB_le⟩ := hB.bound
  obtain ⟨Mf, hMf⟩ := hK.exists_bound_of_continuousOn hf₀
  obtain ⟨Mg, hMg⟩ := hK.exists_bound_of_continuousOn hg₀
  let M : ℝ := max 1 (max Mf Mg + 1)
  have hM_pos : 0 < M := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ := min 1 (ε / (2 * C * M))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf δ hδ_pos,
    Metric.tendstoUniformlyOn_iff.mp hg δ hδ_pos] with i hfi hgi x hx
  have hdf : ‖f i x - f₀ x‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hfi x hx
  have hdg : ‖g i x - g₀ x‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hgi x hx
  have hfi_norm : ‖f i x‖ ≤ M := by
    have h1 := hMf x hx
    have h2 : ‖f i x‖ ≤ ‖f₀ x‖ + ‖f i x - f₀ x‖ := norm_le_insert' _ _
    have h3 : δ ≤ 1 := min_le_left _ _
    have h4a : Mf ≤ max Mf Mg := le_max_left _ _
    have h4b : max Mf Mg + 1 ≤ M := le_max_right _ _
    linarith
  have hg₀_norm : ‖g₀ x‖ ≤ M := by
    have h1 := hMg x hx
    have h4a : Mg ≤ max Mf Mg := le_max_right _ _
    have h4b : max Mf Mg + 1 ≤ M := le_max_right _ _
    linarith
  have hsplit : B (f₀ x, g₀ x) - B (f i x, g i x) =
      B (f₀ x - f i x, g₀ x) + B (f i x, g₀ x - g i x) := by
    simp only [hB.map_sub_left, hB.map_sub_right, sub_add_sub_cancel]
  rw [dist_eq_norm, hsplit]
  have hb1 : ‖B (f₀ x - f i x, g₀ x)‖ ≤ C * ‖f₀ x - f i x‖ * ‖g₀ x‖ := hB_le _ _
  have hb2 : ‖B (f i x, g₀ x - g i x)‖ ≤ C * ‖f i x‖ * ‖g₀ x - g i x‖ := hB_le _ _
  rw [norm_sub_rev (f₀ x) (f i x)] at hb1
  rw [norm_sub_rev (g₀ x) (g i x)] at hb2
  have hδ_le : δ ≤ ε / (2 * C * M) := min_le_right _ _
  have hterm1 : C * ‖f i x - f₀ x‖ * ‖g₀ x‖ < ε / 2 := by
    calc C * ‖f i x - f₀ x‖ * ‖g₀ x‖
      _ ≤ C * ‖f i x - f₀ x‖ * M := by gcongr
      _ < C * δ * M := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hdf hC_pos) hM_pos
      _ ≤ C * (ε / (2 * C * M)) * M := by gcongr
      _ = ε / 2 := by field_simp
  have hterm2 : C * ‖f i x‖ * ‖g i x - g₀ x‖ < ε / 2 := by
    calc C * ‖f i x‖ * ‖g i x - g₀ x‖
      _ ≤ C * M * ‖g i x - g₀ x‖ := by gcongr
      _ < C * M * δ := mul_lt_mul_of_pos_left hdg (mul_pos hC_pos hM_pos)
      _ ≤ C * M * (ε / (2 * C * M)) := by gcongr
      _ = ε / 2 := by field_simp
  linarith [norm_add_le (B (f₀ x - f i x, g₀ x)) (B (f i x, g₀ x - g i x))]

lemma tendstoJet_bilin {m : ℕ} :
    ∀ {ι E F₁ F₂ G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
      [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      {B : F₁ × F₂ → G}, IsBoundedBilinearMap ℝ B →
      ∀ {l : Filter ι} {K U₀ : Set E}, IsCompact K → IsOpen U₀ → K ⊆ U₀ →
      ∀ {f : ι → E → F₁} {g : ι → E → F₂} {f₀ : E → F₁} {g₀ : E → F₂},
      (∀ᶠ i in l, ContDiffOn ℝ m (f i) U₀) →
      (∀ᶠ i in l, ContDiffOn ℝ m (g i) U₀) →
      ContDiffOn ℝ m f₀ U₀ →
      ContDiffOn ℝ m g₀ U₀ →
      TendstoJet l m K f f₀ → TendstoJet l m K g g₀ →
      TendstoJet l m K (fun i x => B (f i x, g i x)) (fun x => B (f₀ x, g₀ x)) := by
  induction m with
  | zero =>
    intro ι E F₁ F₂ G _ _ _ _ _ _ _ _ B hB l K U₀ hK _ hKU₀ f g f₀ g₀ _ _ hf₀_cd hg₀_cd hf hg
    exact tendstoJet_zero_iff.mpr (tendstoUniformlyOn_bilin hB hK
      (hf₀_cd.continuousOn.mono hKU₀) (hg₀_cd.continuousOn.mono hKU₀)
      (tendstoJet_zero_iff.mp hf) (tendstoJet_zero_iff.mp hg))
  | succ m ih =>
    intro ι E F₁ F₂ G _ _ _ _ _ _ _ _ B hB l K U₀ hK hU₀ hKU₀ f g f₀ g₀
      hf_cd hg_cd hf₀_cd hg₀_cd hf hg
    rw [tendstoJet_succ_iff]
    obtain ⟨hf0, hfd⟩ := tendstoJet_succ_iff.mp hf
    obtain ⟨hg0, hgd⟩ := tendstoJet_succ_iff.mp hg
    refine ⟨tendstoUniformlyOn_bilin hB hK (hf₀_cd.continuousOn.mono hKU₀)
      (hg₀_cd.continuousOn.mono hKU₀) hf0 hg0, ?_⟩
    let B₁ : F₁ × (E →L[ℝ] F₂) → (E →L[ℝ] G) := fun p =>
      (hB.toContinuousLinearMap p.1).comp p.2
    let B₂ : (E →L[ℝ] F₁) × F₂ → (E →L[ℝ] G) := fun p =>
      (hB.toContinuousLinearMap.flip p.2).comp p.1
    have hB₁ : IsBoundedBilinearMap ℝ B₁ :=
      (ContinuousLinearMap.compL ℝ E F₂ G ∘L hB.toContinuousLinearMap).isBoundedBilinearMap
    have hB₂ : IsBoundedBilinearMap ℝ B₂ :=
      { add_left := fun x₁ x₂ y => by ext v; simp [B₂]
        smul_left := fun c x y => by ext v; simp [B₂]
        add_right := fun x y₁ y₂ => by ext v; simp [B₂]
        smul_right := fun c x y => by ext v; simp [B₂]
        bound := ⟨‖hB.toContinuousLinearMap.flip‖ + 1, by positivity, fun x y => by
          calc ‖(hB.toContinuousLinearMap.flip y).comp x‖
            _ ≤ ‖hB.toContinuousLinearMap.flip y‖ * ‖x‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ (‖hB.toContinuousLinearMap.flip‖ * ‖y‖) * ‖x‖ := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
            _ ≤ ((‖hB.toContinuousLinearMap.flip‖ + 1) * ‖y‖) * ‖x‖ := by
              gcongr; linarith
            _ = (‖hB.toContinuousLinearMap.flip‖ + 1) * ‖x‖ * ‖y‖ := by ring⟩ }
    have hne : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by norm_cast
    have hfderiv_eq : ∀ (a : E → F₁) (b : E → F₂),
        ContDiffOn ℝ (m + 1 : ℕ) a U₀ → ContDiffOn ℝ (m + 1 : ℕ) b U₀ →
        EqOn (fun x => B₁ (a x, fderiv ℝ b x) + B₂ (fderiv ℝ a x, b x))
          (fderiv ℝ (fun x => B (a x, b x))) U₀ := by
      intro a b ha hb x hx
      have hx_nhds : U₀ ∈ 𝓝 x := hU₀.mem_nhds hx
      have hda : HasFDerivAt a (fderiv ℝ a x) x :=
        ((ha.contDiffAt hx_nhds).differentiableAt hne).hasFDerivAt
      have hdb : HasFDerivAt b (fderiv ℝ b x) x :=
        ((hb.contDiffAt hx_nhds).differentiableAt hne).hasFDerivAt
      have hdB : HasFDerivAt (fun y => B (a y, b y)) (hB.deriv (a x, b x) ∘L
          (fderiv ℝ a x).prod (fderiv ℝ b x)) x :=
        (hB.hasFDerivAt (a x, b x)).comp x (hda.prodMk hdb)
      rw [hdB.fderiv]
      ext v
      simp [B₁, B₂, IsBoundedBilinearMap.deriv]
    have hf_cd_m : ∀ᶠ i in l, ContDiffOn ℝ m (f i) U₀ := by
      filter_upwards [hf_cd] with i hi; exact hi.of_le (by norm_cast; omega)
    have hg_cd_m : ∀ᶠ i in l, ContDiffOn ℝ m (g i) U₀ := by
      filter_upwards [hg_cd] with i hi; exact hi.of_le (by norm_cast; omega)
    have hfd_cd_m : ∀ᶠ i in l, ContDiffOn ℝ m (fderiv ℝ (f i)) U₀ := by
      filter_upwards [hf_cd] with i hi
      exact hi.fderiv_of_isOpen hU₀ (by norm_cast)
    have hgd_cd_m : ∀ᶠ i in l, ContDiffOn ℝ m (fderiv ℝ (g i)) U₀ := by
      filter_upwards [hg_cd] with i hi
      exact hi.fderiv_of_isOpen hU₀ (by norm_cast)
    have hf₀_cd_m : ContDiffOn ℝ m f₀ U₀ := hf₀_cd.of_le (by norm_cast; omega)
    have hg₀_cd_m : ContDiffOn ℝ m g₀ U₀ := hg₀_cd.of_le (by norm_cast; omega)
    have hfd₀_cd_m : ContDiffOn ℝ m (fderiv ℝ f₀) U₀ :=
      hf₀_cd.fderiv_of_isOpen hU₀ (by norm_cast)
    have hgd₀_cd_m : ContDiffOn ℝ m (fderiv ℝ g₀) U₀ :=
      hg₀_cd.fderiv_of_isOpen hU₀ (by norm_cast)
    have hj1 := ih hB₁ hK hU₀ hKU₀ hf_cd_m hgd_cd_m hf₀_cd_m hgd₀_cd_m
      (tendstoJet_mono_order (Nat.le_succ m) hf) hgd
    have hj2 := ih hB₂ hK hU₀ hKU₀ hfd_cd_m hg_cd_m hfd₀_cd_m hg₀_cd_m
      hfd (tendstoJet_mono_order (Nat.le_succ m) hg)
    have hsum := tendstoJet_add hU₀ hKU₀
      (by filter_upwards [hf_cd_m, hgd_cd_m] with i ha hb
          exact hB₁.contDiff.comp_contDiffOn (ha.prodMk hb))
      (by filter_upwards [hfd_cd_m, hg_cd_m] with i ha hb
          exact hB₂.contDiff.comp_contDiffOn (ha.prodMk hb))
      (hB₁.contDiff.comp_contDiffOn (hf₀_cd_m.prodMk hgd₀_cd_m))
      (hB₂.contDiff.comp_contDiffOn (hfd₀_cd_m.prodMk hg₀_cd_m))
      hj1 hj2
    refine tendstoJet_congr_eventually hU₀ hKU₀ ?_ (hfderiv_eq f₀ g₀ hf₀_cd hg₀_cd) hsum
    filter_upwards [hf_cd, hg_cd] with i hfi hgi
    exact hfderiv_eq (f i) (g i) hfi hgi

lemma tendstoUniformlyOn_comp {ι E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {l : Filter ι} {K : Set E} {K' : Set F}
    (hK : IsCompact K) (hK' : IsCompact K')
    {f : ι → E → F} {f₀ : E → F} {g : ι → F → G} {g₀ : F → G}
    (hf₀_cont : ContinuousOn f₀ K) (hg₀_cont : ContinuousOn g₀ K')
    (hmap : f₀ '' K ⊆ interior K')
    (hf : TendstoUniformlyOn f f₀ l K) (hg : TendstoUniformlyOn g g₀ l K') :
    TendstoUniformlyOn (fun i x => g i (f i x)) (fun x => g₀ (f₀ x)) l K := by
  have hev_mem : ∀ᶠ i in l, ∀ x ∈ K, f i x ∈ K' := by
    rcases K.eq_empty_or_nonempty with rfl | _
    · exact Eventually.of_forall fun _ _ hx => False.elim hx
    · obtain ⟨δ, hδ, hthick⟩ := (hK.image_of_continuousOn hf₀_cont).exists_thickening_subset_open
        isOpen_interior hmap
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hf δ hδ] with i hi x hx
      have hmem_th : f i x ∈ Metric.thickening δ (f₀ '' K) :=
        Metric.mem_thickening_iff.mpr ⟨f₀ x, mem_image_of_mem f₀ hx, by
          simpa [dist_comm] using hi x hx⟩
      exact interior_subset (hthick hmem_th)
  have huc : UniformContinuousOn g₀ K' := hK'.uniformContinuousOn_of_continuous hg₀_cont
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  filter_upwards [hev_mem,
    Metric.tendstoUniformlyOn_iff.mp hf δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hg (ε / 2) (half_pos hε)] with i hmem hfi hgi x hx
  have hfx_K' : f₀ x ∈ K' := interior_subset (hmap (mem_image_of_mem f₀ hx))
  have hfix_K' : f i x ∈ K' := hmem x hx
  have h1 : dist (g₀ (f₀ x)) (g₀ (f i x)) < ε / 2 :=
    huc_δ (f₀ x) hfx_K' (f i x) hfix_K' (hfi x hx)
  have h2 : dist (g₀ (f i x)) (g i (f i x)) < ε / 2 := hgi (f i x) hfix_K'
  linarith [dist_triangle (g₀ (f₀ x)) (g₀ (f i x)) (g i (f i x))]

lemma tendstoJet_comp {m : ℕ} :
    ∀ {ι E F G : Type}
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      {l : Filter ι} {K U₀ : Set E} {K' U' : Set F},
      IsCompact K → IsOpen U₀ → K ⊆ U₀ →
      IsCompact K' → IsOpen U' → K' ⊆ U' →
      ∀ {f : ι → E → F} {f₀ : E → F} {g : ι → F → G} {g₀ : F → G},
      (∀ᶠ i in l, ContDiffOn ℝ m (f i) U₀) →
      ContDiffOn ℝ m f₀ U₀ →
      (∀ᶠ i in l, ContDiffOn ℝ m (g i) U') →
      ContDiffOn ℝ m g₀ U' →
      (∀ᶠ i in l, MapsTo (f i) U₀ U') →
      MapsTo f₀ U₀ U' →
      f₀ '' K ⊆ interior K' →
      TendstoJet l m K f f₀ → TendstoJet l m K' g g₀ →
      TendstoJet l m K (fun i x => g i (f i x)) (fun x => g₀ (f₀ x)) := by
  induction m with
  | zero =>
    intro ι E F G _ _ _ _ _ _ l K _ K' _ hK _ hKU₀ hK' _ hK'U' f f₀ g g₀
      _ hf₀_cd _ hg₀_cd _ _ hmap hf hg
    exact tendstoJet_zero_iff.mpr (tendstoUniformlyOn_comp hK hK'
      (hf₀_cd.continuousOn.mono hKU₀) (hg₀_cd.continuousOn.mono hK'U') hmap
      (tendstoJet_zero_iff.mp hf) (tendstoJet_zero_iff.mp hg))
  | succ m ih =>
    intro ι E F G _ _ _ _ _ _ l K U₀ K' U' hK hU₀ hKU₀ hK' hU' hK'U' f f₀ g g₀
      hf_cd hf₀_cd hg_cd hg₀_cd hmap_U hmap₀_U hmap hf hg
    rw [tendstoJet_succ_iff]
    obtain ⟨hf0, hfd⟩ := tendstoJet_succ_iff.mp hf
    obtain ⟨hg0, hgd⟩ := tendstoJet_succ_iff.mp hg
    refine ⟨tendstoUniformlyOn_comp hK hK' (hf₀_cd.continuousOn.mono hKU₀)
      (hg₀_cd.continuousOn.mono hK'U') hmap hf0 hg0, ?_⟩
    have hne : ((m + 1 : ℕ) : WithTop ℕ∞) ≠ 0 := by norm_cast
    have hf_cd_m : ∀ᶠ i in l, ContDiffOn ℝ m (f i) U₀ := by
      filter_upwards [hf_cd] with i hi; exact hi.of_le (by norm_cast; omega)
    have hfd_cd_m : ∀ᶠ i in l, ContDiffOn ℝ m (fderiv ℝ (f i)) U₀ := by
      filter_upwards [hf_cd] with i hi; exact hi.fderiv_of_isOpen hU₀ (by norm_cast)
    have hgd_cd_m : ∀ᶠ i in l, ContDiffOn ℝ m (fderiv ℝ (g i)) U' := by
      filter_upwards [hg_cd] with i hi; exact hi.fderiv_of_isOpen hU' (by norm_cast)
    have hf₀_cd_m : ContDiffOn ℝ m f₀ U₀ := hf₀_cd.of_le (by norm_cast; omega)
    have hfd₀_cd_m : ContDiffOn ℝ m (fderiv ℝ f₀) U₀ :=
      hf₀_cd.fderiv_of_isOpen hU₀ (by norm_cast)
    have hgd₀_cd_m : ContDiffOn ℝ m (fderiv ℝ g₀) U' :=
      hg₀_cd.fderiv_of_isOpen hU' (by norm_cast)
    have hcomp_inner := ih hK hU₀ hKU₀ hK' hU' hK'U' hf_cd_m hf₀_cd_m hgd_cd_m hgd₀_cd_m
      hmap_U hmap₀_U hmap (tendstoJet_mono_order (Nat.le_succ m) hf) hgd
    have hbilin := tendstoJet_bilin isBoundedBilinearMap_comp hK hU₀ hKU₀
      (by filter_upwards [hgd_cd_m, hf_cd_m, hmap_U] with i hgi hfi hmi
          exact hgi.comp hfi hmi)
      hfd_cd_m
      (hgd₀_cd_m.comp hf₀_cd_m hmap₀_U)
      hfd₀_cd_m
      hcomp_inner hfd
    have hchain : ∀ (a : E → F) (b : F → G),
        ContDiffOn ℝ (m + 1 : ℕ) a U₀ → ContDiffOn ℝ (m + 1 : ℕ) b U' → MapsTo a U₀ U' →
        EqOn (fun x => (fderiv ℝ b (a x)).comp (fderiv ℝ a x))
          (fderiv ℝ (fun x => b (a x))) U₀ := by
      intro a b ha hb hma x hx
      have hx_nhds : U₀ ∈ 𝓝 x := hU₀.mem_nhds hx
      have hax_nhds : U' ∈ 𝓝 (a x) := hU'.mem_nhds (hma hx)
      exact (fderiv_comp x ((hb.contDiffAt hax_nhds).differentiableAt hne)
        ((ha.contDiffAt hx_nhds).differentiableAt hne)).symm
    refine tendstoJet_congr_eventually hU₀ hKU₀ ?_ (hchain f₀ g₀ hf₀_cd hg₀_cd hmap₀_U) hbilin
    filter_upwards [hf_cd, hg_cd, hmap_U] with i hfi hgi hmi
    exact hchain (f i) (g i) hfi hgi hmi

def IsNiceVF {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E → E) : Prop :=
  ContDiff ℝ ∞ V ∧ HasCompactSupport V

lemma isNiceVF_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} (hV : IsNiceVF V) : IsNiceVF (-V) :=
  ⟨hV.1.neg, hV.2.neg⟩

lemma isNiceVF_bounds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → E} (hV : IsNiceVF V) :
    ∃ (M L : ℝ≥0), (∀ x, ‖V x‖ ≤ M) ∧ (∀ x, ‖fderiv ℝ V x‖ ≤ L) ∧ LipschitzWith L V := by
  obtain ⟨M₀, hM₀⟩ := hV.2.exists_bound_of_continuous hV.1.continuous
  have hf_supp : HasCompactSupport (fderiv ℝ V) := hV.2.fderiv ℝ
  have hf_cont : Continuous (fderiv ℝ V) :=
    (hV.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv one_ne_zero
  obtain ⟨L₀, hL₀⟩ := hf_supp.exists_bound_of_continuous hf_cont
  let M : ℝ≥0 := ⟨max M₀ 0, le_max_right _ _⟩
  let L : ℝ≥0 := ⟨max L₀ 0, le_max_right _ _⟩
  have hM : ∀ x, ‖V x‖ ≤ M := fun x => le_trans (hM₀ x) (le_max_left _ _)
  have hL : ∀ x, ‖fderiv ℝ V x‖ ≤ L := fun x => le_trans (hL₀ x) (le_max_left _ _)
  have hLip : LipschitzWith L V :=
    lipschitzWith_of_nnnorm_fderiv_le (hV.1.differentiable (by simp)) fun x => hL x
  exact ⟨M, L, hM, hL, hLip⟩

lemma lipschitzWith_neg_vf {E : Type} [NormedAddCommGroup E] {L : ℝ≥0} {V : E → E}
    (hLip : LipschitzWith L V) : LipschitzWith L (-V) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa [Pi.neg_apply, dist_neg_neg] using hLip.dist_le_mul x y

lemma iteratedFDeriv_zero_map {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) (x : E) :
    iteratedFDeriv ℝ j (0 : E → F) x = 0 :=
  congr_fun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := E) (F := F) (n := j)) x

def globalFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E → E) (p : E × ℝ) : E :=
  by
    classical
    exact if h : ∃ γ : ℝ → E, γ 0 = p.1 ∧ ∀ t, HasDerivAt γ (V (γ t)) t
      then Classical.choose h p.2 else p.1

lemma exists_global_integral_curve {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) (x₀ : E) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧ ∀ t, HasDerivAt γ (V (γ t)) t := by
  obtain ⟨M, L, hM, _, hLip⟩ := isNiceVF_bounds hV
  have hlocal : ∀ N : ℕ, ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Ioo (-(N + 2 : ℝ)) (N + 2 : ℝ), HasDerivAt α (V (α t)) t := by
    intro N
    let T : ℝ := N + 2
    have hT_pos : 0 < T := by positivity
    let t₀ : Icc (-T) T := ⟨0, by linarith, by linarith⟩
    let TN : ℝ≥0 := ⟨T, hT_pos.le⟩
    let a : ℝ≥0 := M * TN + 1
    have hpl : IsPicardLindelof (fun _ : ℝ => V) t₀ x₀ a 0 M L :=
      { lipschitzOnWith := fun _ _ => hLip.lipschitzOnWith
        continuousOn := fun _ _ => continuousOn_const
        norm_le := fun _ _ x _ => hM x
        mul_max_le := by
          change (M : ℝ) * max (T - 0) (0 - -T) ≤ (a : ℝ) - 0
          have hmax : max (T - 0) (0 - -T) = T := by
            simp only [sub_zero, zero_sub, neg_neg, max_self]
          rw [hmax]
          change (M : ℝ) * T ≤ (M : ℝ) * T + 1 - 0
          linarith }
    obtain ⟨α, hα0, hαd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    refine ⟨α, hα0, fun t ht => ?_⟩
    exact (hαd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  choose α hα0 hαd using hlocal
  have h_agree : ∀ (N₁ N₂ : ℕ), N₁ ≤ N₂ →
      EqOn (α N₁) (α N₂) (Ioo (-(N₁ + 2 : ℝ)) (N₁ + 2 : ℝ)) := by
    intro N₁ N₂ hle
    have hpos1 : (0 : ℝ) < (N₁ : ℝ) + 2 := by positivity
    have h0_mem : (0 : ℝ) ∈ Ioo (-(N₁ + 2 : ℝ)) (N₁ + 2 : ℝ) := ⟨by linarith, hpos1⟩
    have hsub : Ioo (-(N₁ + 2 : ℝ)) (N₁ + 2 : ℝ) ⊆ Ioo (-(N₂ + 2 : ℝ)) (N₂ + 2 : ℝ) := by
      intro s hs
      have hleR : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.mpr hle
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact ODE_solution_unique_of_mem_Ioo (s := fun _ => univ)
      (fun _ _ => hLip.lipschitzOnWith) h0_mem
      (fun s hs => ⟨hαd N₁ s hs, trivial⟩)
      (fun s hs => ⟨hαd N₂ s (hsub hs), trivial⟩)
      ((hα0 N₁).trans (hα0 N₂).symm)
  let γ : ℝ → E := fun t => α ⌊|t|⌋₊ t
  refine ⟨γ, ?_, fun t => ?_⟩
  · simp [γ, hα0 0]
  · let N : ℕ := ⌊|t|⌋₊ + 1
    have ht_lt : |t| < (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one |t|
    have ht_Ioo : t ∈ Ioo (-(N : ℝ)) (N : ℝ) := abs_lt.mp ht_lt
    have hIoo_sub : Ioo (-(N : ℝ)) (N : ℝ) ⊆ Ioo (-(N + 2 : ℝ)) (N + 2 : ℝ) :=
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hev : γ =ᶠ[𝓝 t] α N := by
      filter_upwards [Ioo_mem_nhds ht_Ioo.1 ht_Ioo.2] with s hs
      have hs_abs : |s| < (N : ℝ) := abs_lt.mpr hs
      have hs_floor : ⌊|s|⌋₊ ≤ N := Nat.floor_le_of_le hs_abs.le
      have hs_mem_floor : s ∈ Ioo (-(⌊|s|⌋₊ + 2 : ℝ)) (⌊|s|⌋₊ + 2 : ℝ) := by
        have hlt_s : |s| < (⌊|s|⌋₊ : ℝ) + 2 := by
          linarith [Nat.lt_floor_add_one |s|]
        exact abs_lt.mp hlt_s
      exact h_agree ⌊|s|⌋₊ N hs_floor hs_mem_floor
    have hdN : HasDerivAt (α N) (V (α N t)) t := hαd N t (hIoo_sub ht_Ioo)
    have hγt : γ t = α N t := hev.eq_of_nhds
    rw [hγt]
    exact hdN.congr_of_eventuallyEq hev

lemma globalFlow_spec {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} (hV : IsNiceVF V) (x₀ : E) :
    globalFlow V (x₀, 0) = x₀ ∧
    ∀ t, HasDerivAt (fun s => globalFlow V (x₀, s)) (V (globalFlow V (x₀, t))) t := by
  classical
  have hex := exists_global_integral_curve hV x₀
  have hfun : ∀ s, globalFlow V (x₀, s) = Classical.choose hex s := by
    intro s
    simp [globalFlow, hex]
  have hfun_eq : (fun s => globalFlow V (x₀, s)) = Classical.choose hex := funext hfun
  refine ⟨(hfun 0).trans (Classical.choose_spec hex).1, fun t => ?_⟩
  rw [hfun t, hfun_eq]
  exact (Classical.choose_spec hex).2 t

lemma globalFlow_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} (hV : IsNiceVF V) (x₀ : E) :
    globalFlow V (x₀, 0) = x₀ :=
  (globalFlow_spec hV x₀).1

lemma hasDerivAt_globalFlow_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) (x₀ : E) (t : ℝ) :
    HasDerivAt (fun s => globalFlow V (x₀, s)) (V (globalFlow V (x₀, t))) t :=
  (globalFlow_spec hV x₀).2 t

lemma globalFlow_eq_of_sol_Icc_right {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) {γ : ℝ → E} {t₀ T : ℝ}
    (hcont : ContinuousOn γ (Icc t₀ T))
    (hderiv : ∀ t ∈ Ico t₀ T, HasDerivWithinAt γ (V (γ t)) (Ici t) t) :
    ∀ t ∈ Icc t₀ T, γ t = globalFlow V (γ t₀, t - t₀) := by
  obtain ⟨_, L, _, _, hLip⟩ := isNiceVF_bounds hV
  let g : ℝ → E := fun t => globalFlow V (γ t₀, t - t₀)
  have hg_deriv : ∀ t, HasDerivAt g (V (g t)) t := by
    intro t
    have h1 := hasDerivAt_globalFlow_time hV (γ t₀) (t - t₀)
    have h2 : HasDerivAt (fun s => s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    exact (h1.scomp t h2).congr_deriv (one_smul ℝ _)
  have hg_cont : ContinuousOn g (Icc t₀ T) :=
    (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn
  have heq0 : γ t₀ = g t₀ := by simp [g, globalFlow_zero hV]
  exact ODE_solution_unique (fun _ => hLip) hcont hderiv hg_cont
    (fun t _ => (hg_deriv t).hasDerivWithinAt) heq0

lemma globalFlow_eq_of_sol_Icc_left {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) {γ : ℝ → E} {t₀ T : ℝ}
    (hcont : ContinuousOn γ (Icc T t₀))
    (hderiv : ∀ t ∈ Ioc T t₀, HasDerivWithinAt γ (V (γ t)) (Iic t) t) :
    ∀ t ∈ Icc T t₀, γ t = globalFlow V (γ t₀, t - t₀) := by
  obtain ⟨_, L, _, _, hLip⟩ := isNiceVF_bounds hV
  let g : ℝ → E := fun t => globalFlow V (γ t₀, t - t₀)
  have hg_deriv : ∀ t, HasDerivAt g (V (g t)) t := by
    intro t
    have h1 := hasDerivAt_globalFlow_time hV (γ t₀) (t - t₀)
    have h2 : HasDerivAt (fun s => s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    exact (h1.scomp t h2).congr_deriv (one_smul ℝ _)
  have hg_cont : ContinuousOn g (Icc T t₀) :=
    (continuous_iff_continuousAt.mpr fun t => (hg_deriv t).continuousAt).continuousOn
  have heq0 : γ t₀ = g t₀ := by simp [g, globalFlow_zero hV]
  exact ODE_solution_unique_of_mem_Icc_left (s := fun _ => univ)
    (fun _ _ => hLip.lipschitzOnWith) hcont hderiv (fun _ _ => trivial)
    hg_cont (fun t _ => (hg_deriv t).hasDerivWithinAt) (fun _ _ => trivial) heq0

lemma globalFlow_eq_of_sol_univ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) {γ : ℝ → E}
    (hderiv : ∀ t, HasDerivAt γ (V (γ t)) t) (t : ℝ) :
    γ t = globalFlow V (γ 0, t) := by
  obtain ⟨_, L, _, _, hLip⟩ := isNiceVF_bounds hV
  have heq := ODE_solution_unique_univ (s := fun _ => univ) (t₀ := 0)
    (fun _ => hLip.lipschitzOnWith)
    (fun s => ⟨hderiv s, trivial⟩)
    (fun s => ⟨hasDerivAt_globalFlow_time hV (γ 0) s, trivial⟩)
    (globalFlow_zero hV (γ 0)).symm
  exact congr_fun heq t

lemma globalFlow_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} (hV : IsNiceVF V) (x : E) (s t : ℝ) :
    globalFlow V (globalFlow V (x, s), t) = globalFlow V (x, s + t) := by
  let γ : ℝ → E := fun r => globalFlow V (x, s + r)
  have hderiv : ∀ r, HasDerivAt γ (V (γ r)) r := by
    intro r
    have h1 := hasDerivAt_globalFlow_time hV x (s + r)
    have h2 : HasDerivAt (fun u => s + u) 1 r := (hasDerivAt_id r).const_add s
    exact (h1.scomp r h2).congr_deriv (by simp [γ])
  have h0 : γ 0 = globalFlow V (x, s) := by simp [γ]
  have := globalFlow_eq_of_sol_univ hV hderiv t
  simpa [γ, h0] using this.symm

lemma globalFlow_neg_vf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {V : E → E} (hV : IsNiceVF V) (x : E) (t : ℝ) :
    globalFlow (-V) (x, t) = globalFlow V (x, -t) := by
  let γ : ℝ → E := fun r => globalFlow V (x, -r)
  have hderiv : ∀ r, HasDerivAt γ ((-V) (γ r)) r := by
    intro r
    have h1 := hasDerivAt_globalFlow_time hV x (-r)
    have h2 : HasDerivAt (fun u : ℝ => -u) (-1) r := hasDerivAt_neg r
    exact (h1.scomp r h2).congr_deriv (by simp [γ])
  have h0 : γ 0 = x := by simp [γ, globalFlow_zero hV]
  have := globalFlow_eq_of_sol_univ (isNiceVF_neg hV) hderiv t
  simpa [γ, h0] using this.symm

lemma globalFlow_dist_le_nonneg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V W : E → E} (hV : IsNiceVF V) (hW : IsNiceVF W)
    {L : ℝ≥0} (hLipV : LipschitzWith L V) (ε : ℝ)
    (hdiff : ∀ z, ‖W z - V z‖ ≤ ε) (x y : E) {t : ℝ} (ht : 0 ≤ t) :
    dist (globalFlow W (y, t)) (globalFlow V (x, t)) ≤
      gronwallBound (dist y x) L ε t := by
  let f : ℝ → E := fun s => globalFlow W (y, s)
  let g : ℝ → E := fun s => globalFlow V (x, s)
  have hf_cont : ContinuousOn f (Icc 0 t) :=
    (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_globalFlow_time hW y s).continuousAt).continuousOn
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (continuous_iff_continuousAt.mpr fun s =>
      (hasDerivAt_globalFlow_time hV x s).continuousAt).continuousOn
  have hbound := dist_le_of_approx_trajectories_ODE (v := fun _ => V) (K := L)
    (f := f) (g := g) (f' := fun s => W (f s)) (g' := fun s => V (g s))
    (εf := ε) (εg := 0) (δ := dist y x) (a := 0) (b := t)
    (fun _ => hLipV) hf_cont
    (fun s _ => (hasDerivAt_globalFlow_time hW y s).hasDerivWithinAt)
    (fun s _ => by simpa [dist_eq_norm] using hdiff (f s))
    hg_cont
    (fun s _ => (hasDerivAt_globalFlow_time hV x s).hasDerivWithinAt)
    (fun s _ => by simp)
    (by simp [f, g, globalFlow_zero hW, globalFlow_zero hV])
    t ⟨ht, le_rfl⟩
  simpa using hbound

lemma continuous_globalFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {V : E → E} (hV : IsNiceVF V) :
    Continuous (globalFlow V) := by
  obtain ⟨M, L, hM, _, hLip⟩ := isNiceVF_bounds hV
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, t₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  let T : ℝ := |t₀| + 2
  let C_exp : ℝ := Real.exp ((L : ℝ) * T)
  have hC_pos : 0 < C_exp := Real.exp_pos _
  let δ_x : ℝ := ε / (2 * C_exp)
  let δ_t : ℝ := min 1 (ε / (2 * ((M : ℝ) + 1)))
  have hδ_pos : 0 < min δ_x δ_t := lt_min (div_pos hε (by positivity))
    (lt_min zero_lt_one (div_pos hε (by positivity)))
  refine ⟨min δ_x δ_t, hδ_pos, ?_⟩
  rintro ⟨x, t⟩ hdist
  have hdx : dist x x₀ < δ_x := lt_of_le_of_lt (le_max_left _ _)
    (lt_of_lt_of_le hdist (min_le_left _ _))
  have hdt : |t - t₀| < δ_t := by
    have : dist t t₀ < δ_t := lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le hdist (min_le_right _ _))
    simpa [Real.dist_eq] using this
  have ht_abs : |t| ≤ T := by
    have : δ_t ≤ 1 := min_le_left _ _
    linarith [abs_sub_abs_le_abs_sub t t₀]
  have hstep1 : dist (globalFlow V (x, t)) (globalFlow V (x₀, t)) < ε / 2 := by
    rcases le_or_gt 0 t with ht_nonneg | ht_neg
    · have hb := globalFlow_dist_le_nonneg hV hV hLip (0 : ℝ)
        (fun z => by rw [sub_self, norm_zero]) x₀ x ht_nonneg
      rw [gronwallBound_ε0] at hb
      have hexp : Real.exp ((L : ℝ) * t) ≤ C_exp := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (le_trans (le_abs_self t) ht_abs) L.coe_nonneg
      calc dist (globalFlow V (x, t)) (globalFlow V (x₀, t))
        _ ≤ dist x x₀ * Real.exp ((L : ℝ) * t) := hb
        _ ≤ dist x x₀ * C_exp := mul_le_mul_of_nonneg_left hexp dist_nonneg
        _ < δ_x * C_exp := mul_lt_mul_of_pos_right hdx hC_pos
        _ = ε / 2 := by have := hC_pos.ne'; simp only [δ_x]; field_simp
    · have ht_pos : 0 ≤ -t := by linarith
      have hLip_neg : LipschitzWith L (-V) := lipschitzWith_neg_vf hLip
      have hb := globalFlow_dist_le_nonneg (isNiceVF_neg hV) (isNiceVF_neg hV)
        hLip_neg (0 : ℝ) (fun z => by rw [sub_self, norm_zero]) x₀ x ht_pos
      rw [globalFlow_neg_vf hV, globalFlow_neg_vf hV, neg_neg, gronwallBound_ε0] at hb
      have hexp : Real.exp ((L : ℝ) * (-t)) ≤ C_exp := by
        apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_left (le_trans (neg_le_abs t) ht_abs) L.coe_nonneg
      calc dist (globalFlow V (x, t)) (globalFlow V (x₀, t))
        _ ≤ dist x x₀ * Real.exp ((L : ℝ) * (-t)) := hb
        _ ≤ dist x x₀ * C_exp := mul_le_mul_of_nonneg_left hexp dist_nonneg
        _ < δ_x * C_exp := mul_lt_mul_of_pos_right hdx hC_pos
        _ = ε / 2 := by have := hC_pos.ne'; simp only [δ_x]; field_simp
  have hstep2 : dist (globalFlow V (x₀, t)) (globalFlow V (x₀, t₀)) < ε / 2 := by
    have hLip_t : LipschitzWith M (fun s => globalFlow V (x₀, s)) := by
      refine lipschitzWith_of_nnnorm_deriv_le
        (fun s => (hasDerivAt_globalFlow_time hV x₀ s).differentiableAt) fun s => ?_
      rw [(hasDerivAt_globalFlow_time hV x₀ s).deriv]
      exact hM _
    calc dist (globalFlow V (x₀, t)) (globalFlow V (x₀, t₀))
      _ ≤ (M : ℝ) * dist t t₀ := hLip_t.dist_le_mul t t₀
      _ ≤ ((M : ℝ) + 1) * |t - t₀| := by
        rw [Real.dist_eq]
        gcongr
        linarith
      _ < ((M : ℝ) + 1) * δ_t := mul_lt_mul_of_pos_left hdt (by positivity)
      _ ≤ ((M : ℝ) + 1) * (ε / (2 * ((M : ℝ) + 1))) := by
        gcongr
        exact min_le_right _ _
      _ = ε / 2 := by field_simp
  linarith [dist_triangle (globalFlow V (x, t)) (globalFlow V (x₀, t)) (globalFlow V (x₀, t₀))]

lemma tendstoUniformlyOn_globalFlow {ι E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {l : Filter ι} {K_supp : Set E}
    {W : ι → E → E} {V : E → E}
    (hW : ∀ᶠ i in l, IsNiceVF (W i) ∧ tsupport (W i) ⊆ K_supp)
    (hV : IsNiceVF V) (hV_supp : tsupport V ⊆ K_supp)
    (hconv : TendstoUniformlyOn W V l K_supp)
    (S : Set E) {T : ℝ} (_hT : 0 < T) :
    TendstoUniformlyOn (fun i => globalFlow (W i)) (globalFlow V) l (S ×ˢ Icc (-T) T) := by
  obtain ⟨_, L, _, _, hLip⟩ := isNiceVF_bounds hV
  let L₁ : ℝ≥0 := L + 1
  have hL₁_pos : (0 : ℝ) < L₁ := by positivity
  have hLip₁ : LipschitzWith L₁ V := hLip.weaken (by exact_mod_cast le_add_of_nonneg_right zero_le_one)
  have hLip₁_neg : LipschitzWith L₁ (-V) := lipschitzWith_neg_vf hLip₁
  let C_gr : ℝ := Real.exp ((L₁ : ℝ) * T) + 1
  have hC_pos : 0 < C_gr := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ : ℝ := ε * (L₁ : ℝ) / (2 * C_gr)
  have hδ_pos : 0 < δ := div_pos (mul_pos hε hL₁_pos) (by positivity)
  filter_upwards [hW, Metric.tendstoUniformlyOn_iff.mp hconv δ hδ_pos] with i ⟨hWi, hWi_supp⟩ hWi_close
  rintro ⟨x, t⟩ ⟨_, ht⟩
  have hdiff_all : ∀ z : E, ‖W i z - V z‖ ≤ δ := by
    intro z
    by_cases hz : z ∈ K_supp
    · exact le_of_lt (by simpa [dist_eq_norm, norm_sub_rev] using hWi_close z hz)
    · have hWz : W i z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hWi_supp hm)
      have hVz : V z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hV_supp hm)
      simp [hWz, hVz, hδ_pos.le]
  have hgr_bound : ∀ s : ℝ, 0 ≤ s → s ≤ T → gronwallBound 0 L₁ δ s < ε := by
    intro s hs_nonneg hs_le
    rw [gronwallBound_of_K_ne_0 hL₁_pos.ne']
    simp only [zero_mul, zero_add]
    have hexp_le : Real.exp ((L₁ : ℝ) * s) - 1 ≤ C_gr := by
      have : Real.exp ((L₁ : ℝ) * s) ≤ Real.exp ((L₁ : ℝ) * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le L₁.coe_nonneg)
      linarith
    calc δ / (L₁ : ℝ) * (Real.exp ((L₁ : ℝ) * s) - 1)
      _ ≤ δ / (L₁ : ℝ) * C_gr := mul_le_mul_of_nonneg_left hexp_le (div_nonneg hδ_pos.le hL₁_pos.le)
      _ = ε / 2 := by
        simp only [δ]
        field_simp
      _ < ε := half_lt_self hε
  rw [dist_comm]
  rcases le_or_gt 0 t with ht_nonneg | ht_neg
  · exact lt_of_le_of_lt
      (by simpa using globalFlow_dist_le_nonneg hV hWi hLip₁ δ hdiff_all x x ht_nonneg)
      (hgr_bound t ht_nonneg ht.2)
  · have ht_pos : 0 ≤ -t := by linarith
    have ht_le : -t ≤ T := by linarith [ht.1]
    have hdiff_neg : ∀ z : E, ‖(-W i) z - (-V) z‖ ≤ δ := by
      intro z
      have heq : (-W i) z - (-V) z = -(W i z - V z) := by simp [Pi.neg_apply]; abel
      rw [heq, norm_neg]
      exact hdiff_all z
    have hb := globalFlow_dist_le_nonneg (isNiceVF_neg hV) (isNiceVF_neg hWi)
      hLip₁_neg δ hdiff_neg x x ht_pos
    rw [globalFlow_neg_vf hWi, globalFlow_neg_vf hV, neg_neg, dist_self] at hb
    exact lt_of_le_of_lt hb (hgr_bound (-t) ht_pos ht_le)

def tangentCutoffVF {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (R_x R_Y : ℝ) (hRx : 0 < R_x) (hRY : 0 < R_Y) (W : E → E) :
    E × (E →L[ℝ] E) → E × (E →L[ℝ] E) :=
  let χ_x : ContDiffBump (0 : E) := ⟨R_x, 2 * R_x, hRx, by linarith⟩
  let χ_Y : ContDiffBump (0 : E →L[ℝ] E) := ⟨R_Y, 2 * R_Y, hRY, by linarith⟩
  fun p => (χ_x p.1 * χ_Y p.2) • (W p.1, (fderiv ℝ W p.1).comp p.2)

lemma isNiceVF_tangentCutoffVF {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {R_x R_Y : ℝ} (hRx : 0 < R_x) (hRY : 0 < R_Y) {W : E → E} (hW : IsNiceVF W) :
    IsNiceVF (tangentCutoffVF R_x R_Y hRx hRY W) ∧
    tsupport (tangentCutoffVF R_x R_Y hRx hRY W) ⊆
      closedBall 0 (2 * R_x) ×ˢ closedBall 0 (2 * R_Y) := by
  let χ_x : ContDiffBump (0 : E) := ⟨R_x, 2 * R_x, hRx, by linarith⟩
  let χ_Y : ContDiffBump (0 : E →L[ℝ] E) := ⟨R_Y, 2 * R_Y, hRY, by linarith⟩
  have hcd_fderiv : ContDiff ℝ ∞ (fderiv ℝ W) :=
    hW.1.fderiv_right (m := ∞) (by simp)
  have hcd_comp : ContDiff ℝ ∞ (fun p : E × (E →L[ℝ] E) => (fderiv ℝ W p.1).comp p.2) :=
    (hcd_fderiv.comp contDiff_fst).clm_comp contDiff_snd
  have hcd_scalar : ContDiff ℝ ∞ (fun p : E × (E →L[ℝ] E) => χ_x p.1 * χ_Y p.2) :=
    (χ_x.contDiff.comp contDiff_fst).mul (χ_Y.contDiff.comp contDiff_snd)
  have hcd : ContDiff ℝ ∞ (tangentCutoffVF R_x R_Y hRx hRY W) :=
    hcd_scalar.smul ((hW.1.comp contDiff_fst).prodMk hcd_comp)
  have htsupp : tsupport (tangentCutoffVF R_x R_Y hRx hRY W) ⊆
      closedBall 0 (2 * R_x) ×ˢ closedBall 0 (2 * R_Y) := by
    refine closure_minimal ?_ (isClosed_closedBall.prod isClosed_closedBall)
    intro p hp
    have hne : χ_x p.1 * χ_Y p.2 ≠ 0 := by
      intro hz
      apply hp
      simp [tangentCutoffVF, χ_x, χ_Y, hz]
    have hx : p.1 ∈ closedBall 0 (2 * R_x) := by
      by_contra hnx
      have : 2 * R_x ≤ dist p.1 0 := le_of_lt (not_le.mp (by simpa [mem_closedBall] using hnx))
      exact hne (by simp [χ_x.zero_of_le_dist this])
    have hY : p.2 ∈ closedBall 0 (2 * R_Y) := by
      by_contra hnY
      have : 2 * R_Y ≤ dist p.2 0 := le_of_lt (not_le.mp (by simpa [mem_closedBall] using hnY))
      exact hne (by simp [χ_Y.zero_of_le_dist this])
    exact ⟨hx, hY⟩
  have hcomp : IsCompact (closedBall (0 : E) (2 * R_x) ×ˢ closedBall (0 : E →L[ℝ] E) (2 * R_Y)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  exact ⟨⟨hcd, hcomp.of_isClosed_subset (isClosed_tsupport _) htsupp⟩, htsupp⟩

lemma tangentCutoffVF_traj_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {W : E → E} (hW : IsNiceVF W) (M₁ L₁ : ℝ)
    (hM₁ : ∀ z, ‖W z‖ ≤ M₁) (hL₁ : ∀ z, ‖fderiv ℝ W z‖ ≤ L₁) (hM₁_pos : 0 ≤ M₁) (hL₁_pos : 0 < L₁)
    (r₀ T R_x R_Y : ℝ) (hT : 0 ≤ T)
    (hRx : 0 < R_x) (hRY : 0 < R_Y)
    (hRx_big : r₀ + M₁ * T ≤ R_x)
    (hRY_big : ‖ContinuousLinearMap.id ℝ E‖ * Real.exp (L₁ * T) ≤ R_Y)
    {x : E} (hx : ‖x‖ ≤ r₀) :
    let TW := tangentCutoffVF R_x R_Y hRx hRY W
    let Z : ℝ → E × (E →L[ℝ] E) := fun t =>
      globalFlow TW ((x, ContinuousLinearMap.id ℝ E), t)
    (∀ t ∈ Icc (-T) T, (Z t).1 = globalFlow W (x, t)) ∧
    (∀ t ∈ Icc (-T) T, ‖(Z t).2‖ ≤ R_Y) ∧
    (∀ t ∈ Icc (-T) T,
      HasDerivAt (fun s => (Z s).2) ((fderiv ℝ W (globalFlow W (x, t))).comp (Z t).2) t) := by
  intro TW Z
  have hTW : IsNiceVF TW := (isNiceVF_tangentCutoffVF hRx hRY hW).1
  let χ_x : ContDiffBump (0 : E) := ⟨R_x, 2 * R_x, hRx, by linarith⟩
  let χ_Y : ContDiffBump (0 : E →L[ℝ] E) := ⟨R_Y, 2 * R_Y, hRY, by linarith⟩
  have hχ_le : ∀ p : E × (E →L[ℝ] E), ‖χ_x p.1 * χ_Y p.2‖ ≤ 1 := by
    intro p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg χ_x.nonneg χ_Y.nonneg)]
    exact mul_le_one₀ χ_x.le_one χ_Y.nonneg χ_Y.le_one
  have hZ0 : Z 0 = (x, ContinuousLinearMap.id ℝ E) := globalFlow_zero hTW _
  have hZd : ∀ t, HasDerivAt Z (TW (Z t)) t :=
    fun t => hasDerivAt_globalFlow_time hTW (x, ContinuousLinearMap.id ℝ E) t
  have hZ1d : ∀ t, HasDerivAt (fun s => (Z s).1) ((χ_x (Z t).1 * χ_Y (Z t).2) • W (Z t).1) t :=
    fun t => (hZd t).fst
  have hZ2d : ∀ t, HasDerivAt (fun s => (Z s).2)
      ((χ_x (Z t).1 * χ_Y (Z t).2) • (fderiv ℝ W (Z t).1).comp (Z t).2) t :=
    fun t => (hZd t).snd
  have hZ1_bound : ∀ t ∈ Icc (-T) T, ‖(Z t).1‖ ≤ R_x := by
    have hLip1 : LipschitzWith ⟨M₁, hM₁_pos⟩ (fun s => (Z s).1) := by
      refine lipschitzWith_of_nnnorm_deriv_le (fun s => (hZ1d s).differentiableAt) fun s => ?_
      rw [(hZ1d s).deriv]
      change ‖(χ_x (Z s).1 * χ_Y (Z s).2) • W (Z s).1‖ ≤ M₁
      rw [norm_smul]
      calc ‖χ_x (Z s).1 * χ_Y (Z s).2‖ * ‖W (Z s).1‖
        _ ≤ 1 * M₁ := mul_le_mul (hχ_le (Z s)) (hM₁ _) (norm_nonneg _) zero_le_one
        _ = M₁ := one_mul _
    intro t ht
    have hdist : dist ((Z t).1) ((Z 0).1) ≤ M₁ * dist t 0 := hLip1.dist_le_mul t 0
    have h01 : (Z 0).1 = x := congr_arg Prod.fst hZ0
    rw [h01, dist_eq_norm, Real.dist_eq, sub_zero] at hdist
    have habs : |t| ≤ T := abs_le.mpr ht
    have hnorm : ‖(Z t).1‖ ≤ ‖x‖ + ‖(Z t).1 - x‖ := norm_le_insert' _ _
    have hmt : M₁ * |t| ≤ M₁ * T := mul_le_mul_of_nonneg_left habs hM₁_pos
    linarith
  have hZ2_deriv_norm : ∀ t, ‖(χ_x (Z t).1 * χ_Y (Z t).2) • (fderiv ℝ W (Z t).1).comp (Z t).2‖ ≤
      L₁ * ‖(Z t).2‖ + 0 := by
    intro t
    rw [add_zero, norm_smul]
    calc ‖χ_x (Z t).1 * χ_Y (Z t).2‖ * ‖(fderiv ℝ W (Z t).1).comp (Z t).2‖
      _ ≤ 1 * (‖fderiv ℝ W (Z t).1‖ * ‖(Z t).2‖) :=
        mul_le_mul (hχ_le (Z t)) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
      _ ≤ L₁ * ‖(Z t).2‖ := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (hL₁ _) (norm_nonneg _)
  have hZ2_bound : ∀ t ∈ Icc (-T) T, ‖(Z t).2‖ ≤ R_Y := by
    intro t ht
    have h02 : (Z 0).2 = ContinuousLinearMap.id ℝ E := congr_arg Prod.snd hZ0
    rcases le_or_gt 0 t with ht_pos | ht_neg
    · have hcont2 : ContinuousOn (fun s => (Z s).2) (Icc 0 t) :=
        (continuous_iff_continuousAt.mpr fun s => (hZ2d s).continuousAt).continuousOn
      have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
        (δ := ‖ContinuousLinearMap.id ℝ E‖) (K := L₁) (ε := 0) hcont2
        (fun s _ => (hZ2d s).hasDerivWithinAt)
        (by rw [h02])
        (fun s _ => hZ2_deriv_norm s)
        t ⟨ht_pos, le_rfl⟩
      rw [sub_zero, gronwallBound_ε0] at hgr
      have hexp : Real.exp (L₁ * t) ≤ Real.exp (L₁ * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hL₁_pos.le)
      exact le_trans hgr (le_trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)) hRY_big)
    · have ht_pos' : 0 ≤ -t := by linarith
      let Y_rev : ℝ → E →L[ℝ] E := fun s => (Z (-s)).2
      have hY_rev_d : ∀ s, HasDerivAt Y_rev
          (-((χ_x (Z (-s)).1 * χ_Y (Z (-s)).2) • (fderiv ℝ W (Z (-s)).1).comp (Z (-s)).2)) s := by
        intro s
        exact ((hZ2d (-s)).scomp s (hasDerivAt_neg s)).congr_deriv (by simp)
      have hcont2 : ContinuousOn Y_rev (Icc 0 (-t)) :=
        (continuous_iff_continuousAt.mpr fun s => (hY_rev_d s).continuousAt).continuousOn
      have hY0_eq : Y_rev 0 = ContinuousLinearMap.id ℝ E := by
        change (Z (-0)).2 = _
        rw [neg_zero, h02]
      have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
        (δ := ‖ContinuousLinearMap.id ℝ E‖) (K := L₁) (ε := 0) hcont2
        (fun s _ => (hY_rev_d s).hasDerivWithinAt)
        (by rw [hY0_eq])
        (fun s _ => by
          rw [norm_neg]
          exact hZ2_deriv_norm (-s))
        (-t) ⟨ht_pos', le_rfl⟩
      rw [sub_zero, gronwallBound_ε0] at hgr
      have hZt_eq : (Z t).2 = Y_rev (-t) := by simp [Y_rev]
      rw [hZt_eq]
      have hexp : Real.exp (L₁ * (-t)) ≤ Real.exp (L₁ * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.1]) hL₁_pos.le)
      exact le_trans hgr (le_trans (mul_le_mul_of_nonneg_left hexp (norm_nonneg _)) hRY_big)
  have hχ_one : ∀ t ∈ Icc (-T) T, χ_x (Z t).1 * χ_Y (Z t).2 = 1 := by
    intro t ht
    have hx1 : χ_x (Z t).1 = 1 :=
      χ_x.one_of_mem_closedBall (by simpa using hZ1_bound t ht)
    have hY1 : χ_Y (Z t).2 = 1 :=
      χ_Y.one_of_mem_closedBall (by simpa using hZ2_bound t ht)
    rw [hx1, hY1, mul_one]
  have hZ1_eq : ∀ t ∈ Icc (-T) T, (Z t).1 = globalFlow W (x, t) := by
    have hZ1_d_on : ∀ t ∈ Icc (-T) T, HasDerivAt (fun s => (Z s).1) (W (Z t).1) t := by
      intro t ht
      have := hZ1d t
      rwa [hχ_one t ht, one_smul] at this
    have h01 : (Z 0).1 = x := congr_arg Prod.fst hZ0
    intro t ht
    rcases le_or_gt 0 t with ht_pos | ht_neg
    · have hcont : ContinuousOn (fun s => (Z s).1) (Icc 0 T) :=
        (continuous_iff_continuousAt.mpr fun s => (hZ1d s).continuousAt).continuousOn
      have := globalFlow_eq_of_sol_Icc_right hW hcont
        (fun s hs => (hZ1_d_on s ⟨by linarith [hs.1], hs.2.le⟩).hasDerivWithinAt)
        t ⟨ht_pos, ht.2⟩
      simpa [h01] using this
    · have hcont : ContinuousOn (fun s => (Z s).1) (Icc (-T) 0) :=
        (continuous_iff_continuousAt.mpr fun s => (hZ1d s).continuousAt).continuousOn
      have := globalFlow_eq_of_sol_Icc_left hW hcont
        (fun s hs => (hZ1_d_on s ⟨hs.1.le, by linarith [hs.2]⟩).hasDerivWithinAt)
        t ⟨ht.1, ht_neg.le⟩
      simpa [h01] using this
  refine ⟨hZ1_eq, hZ2_bound, fun t ht => ?_⟩
  have hd2 := hZ2d t
  rw [hχ_one t ht, one_smul, hZ1_eq t ht] at hd2
  exact hd2

lemma hasFDerivAt_globalFlow_space_nonneg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {W : E → E} (hW : IsNiceVF W) {Y : ℝ → E →L[ℝ] E} {x : E} {T : ℝ}
    (hY0 : Y 0 = ContinuousLinearMap.id ℝ E)
    (hYd : ∀ s ∈ Icc 0 T, HasDerivAt Y ((fderiv ℝ W (globalFlow W (x, s))).comp (Y s)) s) :
    ∀ t ∈ Icc 0 T, HasFDerivAt (fun y => globalFlow W (y, t)) (Y t) x := by
  obtain ⟨_, L, _, hL, hLip⟩ := isNiceVF_bounds hW
  let L₁ : ℝ := (L : ℝ) + 1
  have hL₁_pos : 0 < L₁ := by positivity
  let C_lip : ℝ := Real.exp ((L : ℝ) * max T 0)
  have hC_pos : 0 < C_lip := Real.exp_pos _
  have hf_uc : UniformContinuous (fderiv ℝ W) :=
    (hW.2.fderiv ℝ).uniformContinuous_of_continuous
      ((hW.1.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuous_fderiv one_ne_zero)
  intro t ht
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc_pos
  let C_gr : ℝ := (Real.exp (L₁ * max T 0) + 1) / L₁
  have hCgr_pos : 0 < C_gr := by positivity
  let η : ℝ := c / (2 * C_lip * C_gr)
  have hη_pos : 0 < η := div_pos hc_pos (by positivity)
  obtain ⟨δ_uc, hδ_uc_pos, huc⟩ := Metric.uniformContinuous_iff.mp hf_uc η hη_pos
  let δ_h : ℝ := δ_uc / (2 * C_lip)
  have hδ_h_pos : 0 < δ_h := div_pos hδ_uc_pos (by positivity)
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ_h_pos] with h hh_ball
  have hh_norm : ‖h‖ < δ_h := by simpa using hh_ball
  rcases eq_or_ne h 0 with rfl | hh_ne
  · simp
  · have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh_ne
    let Δ : ℝ → E := fun s => globalFlow W (x + h, s) - globalFlow W (x, s) - Y s h
    have hΔ0 : Δ 0 = 0 := by
      simp [Δ, globalFlow_zero hW, hY0]
    have hΔ_deriv : ∀ s ∈ Icc 0 t, HasDerivAt Δ
        (W (globalFlow W (x + h, s)) - W (globalFlow W (x, s)) -
          fderiv ℝ W (globalFlow W (x, s)) (Y s h)) s := by
      intro s hs
      have hd1 := hasDerivAt_globalFlow_time hW (x + h) s
      have hd2 := hasDerivAt_globalFlow_time hW x s
      have hd3 : HasDerivAt (fun r => Y r h) (((fderiv ℝ W (globalFlow W (x, s))).comp (Y s)) h) s := by
        let evCLM : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E h
        exact evCLM.hasFDerivAt.comp_hasDerivAt s (hYd s ⟨hs.1, le_trans hs.2 ht.2⟩)
      exact (hd1.sub hd2).sub hd3
    have hΔ_cont : ContinuousOn Δ (Icc 0 t) :=
      fun s hs => (hΔ_deriv s hs).continuousAt.continuousWithinAt
    have hsep : ∀ s ∈ Icc 0 t,
        ‖globalFlow W (x + h, s) - globalFlow W (x, s)‖ ≤ C_lip * ‖h‖ := by
      intro s hs
      have hb := globalFlow_dist_le_nonneg hW hW hLip 0
        (fun z => by rw [sub_self, norm_zero]) x (x + h) hs.1
      rw [gronwallBound_ε0, dist_eq_norm, dist_eq_norm, add_sub_cancel_left] at hb
      have hexp : Real.exp ((L : ℝ) * s) ≤ C_lip :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (le_trans (le_trans hs.2 ht.2) (le_max_left T 0)) L.coe_nonneg)
      calc ‖globalFlow W (x + h, s) - globalFlow W (x, s)‖
        _ ≤ ‖h‖ * Real.exp ((L : ℝ) * s) := hb
        _ ≤ ‖h‖ * C_lip := mul_le_mul_of_nonneg_left hexp (norm_nonneg h)
        _ = C_lip * ‖h‖ := mul_comm _ _
    have hrem : ∀ s ∈ Icc 0 t,
        ‖W (globalFlow W (x + h, s)) - W (globalFlow W (x, s)) -
          fderiv ℝ W (globalFlow W (x, s)) (globalFlow W (x + h, s) - globalFlow W (x, s))‖ ≤
        η * (C_lip * ‖h‖) := by
      intro s hs
      let y₀ := globalFlow W (x, s)
      let y₁ := globalFlow W (x + h, s)
      have hy_dist : ‖y₁ - y₀‖ < δ_uc := by
        calc ‖y₁ - y₀‖
          _ ≤ C_lip * ‖h‖ := hsep s hs
          _ < C_lip * δ_h := mul_lt_mul_of_pos_left hh_norm hC_pos
          _ = δ_uc / 2 := by simp only [δ_h]; field_simp
          _ < δ_uc := half_lt_self hδ_uc_pos
      let g_lin : E → E := fun z => W z - fderiv ℝ W y₀ z
      have hg_diff : Differentiable ℝ g_lin :=
        (hW.1.differentiable (by simp)).sub (fderiv ℝ W y₀).differentiable
      have hconv_ball : Convex ℝ (ball y₀ δ_uc) := convex_ball y₀ δ_uc
      have hy₀_mem : y₀ ∈ ball y₀ δ_uc := mem_ball_self hδ_uc_pos
      have hy₁_mem : y₁ ∈ ball y₀ δ_uc := by simpa [dist_eq_norm] using hy_dist
      have hfd_le : ∀ z ∈ ball y₀ δ_uc, ‖fderivWithin ℝ g_lin (ball y₀ δ_uc) z‖ ≤ η := by
        intro z hz
        rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hz) (hg_diff z)]
        have hfg : fderiv ℝ g_lin z = fderiv ℝ W z - fderiv ℝ W y₀ := by
          have hdW : HasFDerivAt W (fderiv ℝ W z) z :=
            (hW.1.differentiable (by simp) z).hasFDerivAt
          exact (hdW.sub (fderiv ℝ W y₀).hasFDerivAt).fderiv
        rw [hfg]
        exact le_of_lt (by simpa [dist_eq_norm] using huc hz)
      have hmvt := hconv_ball.norm_image_sub_le_of_norm_fderivWithin_le
        hg_diff.differentiableOn hfd_le hy₀_mem hy₁_mem
      have hsimp : g_lin y₁ - g_lin y₀ = W y₁ - W y₀ - fderiv ℝ W y₀ (y₁ - y₀) := by
        simp [g_lin, map_sub]
        abel
      rw [hsimp] at hmvt
      exact le_trans hmvt (mul_le_mul_of_nonneg_left (hsep s hs) hη_pos.le)
    have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
      (δ := 0) (K := L₁) (ε := η * (C_lip * ‖h‖)) hΔ_cont
      (fun s hs => (hΔ_deriv s ⟨hs.1, le_of_lt hs.2⟩).hasDerivWithinAt)
      (by simp [hΔ0])
      (fun s hs => by
        let y₀ := globalFlow W (x, s)
        let y₁ := globalFlow W (x + h, s)
        have hsplit : W y₁ - W y₀ - fderiv ℝ W y₀ (Y s h) =
            fderiv ℝ W y₀ (Δ s) + (W y₁ - W y₀ - fderiv ℝ W y₀ (y₁ - y₀)) := by
          simp [Δ, y₀, y₁, map_sub]
        rw [hsplit]
        have h1 : ‖fderiv ℝ W y₀ (Δ s)‖ ≤ L₁ * ‖Δ s‖ := by
          calc ‖fderiv ℝ W y₀ (Δ s)‖
            _ ≤ ‖fderiv ℝ W y₀‖ * ‖Δ s‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (L : ℝ) * ‖Δ s‖ := mul_le_mul_of_nonneg_right (hL y₀) (norm_nonneg _)
            _ ≤ L₁ * ‖Δ s‖ := by gcongr; linarith
        have h2 : ‖W y₁ - W y₀ - fderiv ℝ W y₀ (y₁ - y₀)‖ ≤ η * (C_lip * ‖h‖) :=
          hrem s ⟨hs.1, le_of_lt hs.2⟩
        linarith [norm_add_le (fderiv ℝ W y₀ (Δ s)) (W y₁ - W y₀ - fderiv ℝ W y₀ (y₁ - y₀))])
      t ⟨ht.1, le_rfl⟩
    rw [sub_zero, gronwallBound_of_K_ne_0 hL₁_pos.ne'] at hgr
    simp only [zero_mul, zero_add] at hgr
    have hexp_le : (Real.exp (L₁ * t) - 1) / L₁ ≤ C_gr := by
      have : Real.exp (L₁ * t) ≤ Real.exp (L₁ * max T 0) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (le_trans ht.2 (le_max_left T 0)) hL₁_pos.le)
      have : Real.exp (L₁ * t) - 1 ≤ Real.exp (L₁ * max T 0) + 1 := by linarith
      exact div_le_div_of_nonneg_right this hL₁_pos.le
    calc ‖Δ t‖
      _ ≤ η * (C_lip * ‖h‖) / L₁ * (Real.exp (L₁ * t) - 1) := hgr
      _ = η * C_lip * ‖h‖ * ((Real.exp (L₁ * t) - 1) / L₁) := by ring
      _ ≤ η * C_lip * ‖h‖ * C_gr :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = (c / 2) * ‖h‖ := by
        simp only [η]
        field_simp
      _ ≤ c * ‖h‖ := by
        gcongr
        linarith

lemma hasStrictFDerivAt_globalFlow_via_tangent {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {W : E → E} (hW : IsNiceVF W) (M₁ L₁ : ℝ)
    (hM₁ : ∀ z, ‖W z‖ ≤ M₁) (hL₁ : ∀ z, ‖fderiv ℝ W z‖ ≤ L₁) (hM₁_pos : 0 ≤ M₁) (hL₁_pos : 0 < L₁)
    (r₀ T R_x R_Y : ℝ) (hT : 0 < T)
    (hRx : 0 < R_x) (hRY : 0 < R_Y)
    (hRx_big : r₀ + M₁ * T ≤ R_x)
    (hRY_big : ‖ContinuousLinearMap.id ℝ E‖ * Real.exp (L₁ * T) ≤ R_Y) :
    let TW := tangentCutoffVF R_x R_Y hRx hRY W
    ∀ p ∈ ball (0 : E) r₀ ×ˢ Ioo (-T) T,
      HasStrictFDerivAt (globalFlow W)
        (((globalFlow TW ((p.1, ContinuousLinearMap.id ℝ E), p.2)).2).comp
            (ContinuousLinearMap.fst ℝ E ℝ) +
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (W (globalFlow W p))).comp
            (ContinuousLinearMap.snd ℝ E ℝ)) p := by
  intro TW p hp
  have hTW : IsNiceVF TW := (isNiceVF_tangentCutoffVF hRx hRY hW).1
  let f₁ : E → ℝ → E →L[ℝ] E := fun x t =>
    (globalFlow TW ((x, ContinuousLinearMap.id ℝ E), t)).2
  let f₂ : E → ℝ → ℝ →L[ℝ] E := fun x t =>
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (W (globalFlow W (x, t)))
  have hdf₁ : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun x => globalFlow W (x, q.2)) (f₁ q.1 q.2) q.1 := by
    have hopen : IsOpen (ball (0 : E) r₀ ×ˢ Ioo (-T) T) := isOpen_ball.prod isOpen_Ioo
    filter_upwards [hopen.mem_nhds hp] with ⟨x, t⟩ ⟨hx_ball, ht_Ioo⟩
    have hx_le : ‖x‖ ≤ r₀ := le_of_lt (by simpa using hx_ball)
    obtain ⟨_, _, hYd⟩ := tangentCutoffVF_traj_eq hW M₁ L₁ hM₁ hL₁ hM₁_pos hL₁_pos r₀ T R_x R_Y
      hT.le hRx hRY hRx_big hRY_big hx_le
    rcases le_or_gt 0 t with ht_pos | ht_neg
    · exact hasFDerivAt_globalFlow_space_nonneg hW
        (congr_arg Prod.snd (globalFlow_zero hTW _))
        (fun s hs => hYd s ⟨by linarith [hs.1], hs.2⟩) t ⟨ht_pos, ht_Ioo.2.le⟩
    · have ht_pos' : 0 ≤ -t := by linarith
      let Y_neg : ℝ → E →L[ℝ] E := fun s => f₁ x (-s)
      have hY_neg0 : Y_neg 0 = ContinuousLinearMap.id ℝ E := by
        simp [Y_neg, f₁, globalFlow_zero hTW]
      have hY_negd : ∀ s ∈ Icc 0 T,
          HasDerivAt Y_neg ((fderiv ℝ (-W) (globalFlow (-W) (x, s))).comp (Y_neg s)) s := by
        intro s hs
        have hd_orig := hYd (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
        have hd_comp := hd_orig.scomp s (hasDerivAt_neg s)
        have hfn : fderiv ℝ (-W) (globalFlow (-W) (x, s)) = - fderiv ℝ W (globalFlow W (x, -s)) := by
          rw [globalFlow_neg_vf hW]
          exact fderiv_neg
        exact hd_comp.congr_deriv (by ext w; simp [Y_neg, f₁, hfn, TW])
      have hd_space := hasFDerivAt_globalFlow_space_nonneg (isNiceVF_neg hW)
        hY_neg0 hY_negd (-t) ⟨ht_pos', by linarith [ht_Ioo.1]⟩
      have heq_flow : (fun y => globalFlow (-W) (y, -t)) = (fun y => globalFlow W (y, t)) := by
        funext y
        rw [globalFlow_neg_vf hW, neg_neg]
      have heq_Y : Y_neg (-t) = f₁ x t := by simp [Y_neg]
      rwa [heq_flow, heq_Y] at hd_space
  have hdf₂ : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun t => globalFlow W (q.1, t)) (f₂ q.1 q.2) q.2 := by
    refine Eventually.of_forall fun ⟨x, t⟩ => ?_
    have hd := (hasDerivAt_globalFlow_time hW x t).hasFDerivAt
    have heq_clm : ContinuousLinearMap.toSpanSingleton ℝ (W (globalFlow W (x, t))) = f₂ x t :=
      ContinuousLinearMap.ext fun _ => by simp [f₂]
    rwa [← heq_clm]
  have hcf₁ : ContinuousAt (Function.uncurry f₁) p := by
    have hcont : Continuous (Function.uncurry f₁) := by
      have hc := continuous_globalFlow hTW
      exact continuous_snd.comp (hc.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
    exact hcont.continuousAt
  have hcf₂ : ContinuousAt (Function.uncurry f₂) p := by
    let smulCLM : E →L[ℝ] (ℝ →L[ℝ] E) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ E) (1 : ℝ →L[ℝ] ℝ)
    have hcont : Continuous (Function.uncurry f₂) :=
      smulCLM.continuous.comp (hW.1.continuous.comp (continuous_globalFlow hW))
    exact hcont.continuousAt
  have hstrict := hasStrictFDerivAt_uncurry_coprod (u := p)
    (f := fun x t => globalFlow W (x, t)) (f₁ := f₁) (f₂ := f₂) hdf₁ hdf₂ hcf₁ hcf₂
  have hcoprod_eq : (f₁ p.1 p.2).coprod (f₂ p.1 p.2) =
      (f₁ p.1 p.2).comp (ContinuousLinearMap.fst ℝ E ℝ) +
      (f₂ p.1 p.2).comp (ContinuousLinearMap.snd ℝ E ℝ) :=
    ContinuousLinearMap.ext fun ⟨dx, dt⟩ => by simp
  change HasStrictFDerivAt (globalFlow W) ((f₁ p.1 p.2).coprod (f₂ p.1 p.2)) p at hstrict
  rwa [hcoprod_eq] at hstrict

theorem globalFlow_contDiff_and_tendstoJet {m : ℕ} :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {V : E → E}, IsNiceVF V →
      ContDiff ℝ m (globalFlow V) ∧
      ∀ {ι : Type} {l : Filter ι} {K_supp K₀ : Set E} {T : ℝ} {W : ι → E → E},
        IsCompact K_supp → IsCompact K₀ → 0 < T →
        tsupport V ⊆ K_supp →
        (∀ᶠ i in l, IsNiceVF (W i) ∧ tsupport (W i) ⊆ K_supp) →
        TendstoJet l m K_supp W V →
        TendstoJet l m (K₀ ×ˢ Icc (-T) T) (fun i => globalFlow (W i)) (globalFlow V) := by
  induction m with
  | zero =>
    intro E _ _ _ V hV
    refine ⟨contDiff_zero.mpr (continuous_globalFlow hV), ?_⟩
    intro ι l K_supp K₀ T W _ _ hT hV_supp hW hjet
    exact tendstoJet_zero_iff.mpr (tendstoUniformlyOn_globalFlow hW hV hV_supp
      (tendstoJet_zero_iff.mp hjet) K₀ hT)
  | succ m ih =>
    intro E _ _ _ V hV
    obtain ⟨M₀, L₀, hM₀, hL₀, _⟩ := isNiceVF_bounds hV
    have hle_m_top : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := mod_cast (le_top : (m : ℕ∞) ≤ ⊤)
    have hdiff_V : Differentiable ℝ (globalFlow V) := by
      intro p
      let r₀ : ℝ := ‖p.1‖ + 1
      let T₀ : ℝ := |p.2| + 1
      have hT₀ : 0 < T₀ := by positivity
      let M₁ : ℝ := (M₀ : ℝ) + 1
      let L₁ : ℝ := (L₀ : ℝ) + 1
      let R_x : ℝ := r₀ + M₁ * T₀ + 1
      let R_Y : ℝ := ‖ContinuousLinearMap.id ℝ E‖ * Real.exp (L₁ * T₀) + 1
      have hRx : 0 < R_x := by positivity
      have hRY : 0 < R_Y := by positivity
      have hp_mem : p ∈ ball (0 : E) r₀ ×ˢ Ioo (-T₀) T₀ :=
        ⟨by simp [r₀], abs_lt.mp (by simp [T₀])⟩
      exact (hasStrictFDerivAt_globalFlow_via_tangent hV M₁ L₁
        (fun z => le_trans (hM₀ z) (by linarith))
        (fun z => le_trans (hL₀ z) (by linarith))
        (by positivity) (by positivity) r₀ T₀ R_x R_Y hT₀ hRx hRY
        (by linarith) (by linarith) p hp_mem).differentiableAt
    have hfderiv_cd : ContDiff ℝ m (fderiv ℝ (globalFlow V)) := by
      rw [contDiff_iff_contDiffAt]
      intro p
      let r₀ : ℝ := ‖p.1‖ + 1
      let T₀ : ℝ := |p.2| + 1
      have hT₀ : 0 < T₀ := by positivity
      let M₁ : ℝ := (M₀ : ℝ) + 1
      let L₁ : ℝ := (L₀ : ℝ) + 1
      let R_x : ℝ := r₀ + M₁ * T₀ + 1
      let R_Y : ℝ := ‖ContinuousLinearMap.id ℝ E‖ * Real.exp (L₁ * T₀) + 1
      have hRx : 0 < R_x := by positivity
      have hRY : 0 < R_Y := by positivity
      let TW := tangentCutoffVF R_x R_Y hRx hRY V
      have hTW_nice : IsNiceVF TW := (isNiceVF_tangentCutoffVF hRx hRY hV).1
      have hTW_flow_cd : ContDiff ℝ m (globalFlow TW) := (ih hTW_nice).1
      have hV_flow_cd : ContDiff ℝ m (globalFlow V) := (ih hV).1
      let spanCLM : E →L[ℝ] (ℝ →L[ℝ] E) :=
        (ContinuousLinearMap.smulRightL ℝ ℝ E) (1 : ℝ →L[ℝ] ℝ)
      let compFst : (E →L[ℝ] E) →L[ℝ] (E × ℝ →L[ℝ] E) :=
        (ContinuousLinearMap.compL ℝ (E × ℝ) E E).flip (ContinuousLinearMap.fst ℝ E ℝ)
      let compSnd : (ℝ →L[ℝ] E) →L[ℝ] (E × ℝ →L[ℝ] E) :=
        (ContinuousLinearMap.compL ℝ (E × ℝ) ℝ E).flip (ContinuousLinearMap.snd ℝ E ℝ)
      let F_expr : E × ℝ → (E × ℝ →L[ℝ] E) := fun q =>
        compFst ((globalFlow TW ((q.1, ContinuousLinearMap.id ℝ E), q.2)).2) +
        compSnd (spanCLM (V (globalFlow V q)))
      have hF_cd : ContDiff ℝ m F_expr := by
        have h1 : ContDiff ℝ m (fun q : E × ℝ =>
            (globalFlow TW ((q.1, ContinuousLinearMap.id ℝ E), q.2)).2) :=
          contDiff_snd.comp (hTW_flow_cd.comp
            ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
        have h2 : ContDiff ℝ m (fun q : E × ℝ => spanCLM (V (globalFlow V q))) :=
          spanCLM.contDiff.comp ((hV.1.of_le hle_m_top).comp hV_flow_cd)
        exact (compFst.contDiff.comp h1).add (compSnd.contDiff.comp h2)
      have hp_mem : p ∈ ball (0 : E) r₀ ×ˢ Ioo (-T₀) T₀ :=
        ⟨by simp [r₀], abs_lt.mp (by simp [T₀])⟩
      have hev : fderiv ℝ (globalFlow V) =ᶠ[𝓝 p] F_expr := by
        filter_upwards [(isOpen_ball.prod isOpen_Ioo).mem_nhds hp_mem] with q hq
        exact (hasStrictFDerivAt_globalFlow_via_tangent hV M₁ L₁
          (fun z => le_trans (hM₀ z) (by linarith))
          (fun z => le_trans (hL₀ z) (by linarith))
          (by positivity) (by positivity) r₀ T₀ R_x R_Y hT₀ hRx hRY
          (by linarith) (by linarith) q hq).hasFDerivAt.fderiv
      exact hF_cd.contDiffAt.congr_of_eventuallyEq hev
    have hV_cd_succ : ContDiff ℝ (m + 1 : ℕ) (globalFlow V) := by
      change ContDiff ℝ ((m : WithTop ℕ∞) + 1) (globalFlow V)
      rw [contDiff_succ_iff_fderiv]
      exact ⟨hdiff_V, fun h => by simp at h, hfderiv_cd⟩
    refine ⟨hV_cd_succ, ?_⟩
    intro ι l K_supp K₀ T W hK_supp hK₀ hT hV_supp hW hjet
    obtain ⟨R₀_raw, hK₀_sub⟩ := hK₀.isBounded.subset_ball (0 : E)
    let r₀ : ℝ := max R₀_raw 1 + 1
    have hr₀_pos : 0 < r₀ := by positivity
    have hK₀_ball : K₀ ⊆ ball (0 : E) (r₀ - 1) := by
      intro x hx
      have hd : dist x 0 < R₀_raw := hK₀_sub hx
      have hle : R₀_raw ≤ r₀ - 1 := by simp [r₀]
      exact Metric.mem_ball.mpr (lt_of_lt_of_le hd hle)
    let T₁ : ℝ := T + 1
    have hT₁_pos : 0 < T₁ := by positivity
    let U₀ : Set (E × ℝ) := ball (0 : E) r₀ ×ˢ Ioo (-T₁) T₁
    have hU₀_open : IsOpen U₀ := isOpen_ball.prod isOpen_Ioo
    have hK_prod_U₀ : K₀ ×ˢ Icc (-T) T ⊆ U₀ := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      have hx' : x ∈ ball (0 : E) (r₀ - 1) := hK₀_ball hx
      refine ⟨Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hx') (by linarith)), ?_⟩
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    let M₁ : ℝ := (M₀ : ℝ) + 1
    let L₁ : ℝ := (L₀ : ℝ) + 1
    let R_x : ℝ := r₀ + M₁ * T₁ + 1
    let R_Y : ℝ := ‖ContinuousLinearMap.id ℝ E‖ * Real.exp (L₁ * T₁) + 1
    have hRx : 0 < R_x := by positivity
    have hRY : 0 < R_Y := by positivity
    obtain ⟨hW0, hWd⟩ := tendstoJet_succ_iff.mp hjet
    have hWd0 := tendstoJet_zero_iff.mp (tendstoJet_mono_order (Nat.zero_le m) hWd)
    have hW_bounds : ∀ᶠ i in l, (∀ z, ‖W i z‖ ≤ M₁) ∧ (∀ z, ‖fderiv ℝ (W i) z‖ ≤ L₁) := by
      filter_upwards [hW,
        Metric.tendstoUniformlyOn_iff.mp hW0 1 zero_lt_one,
        Metric.tendstoUniformlyOn_iff.mp hWd0 1 zero_lt_one] with i ⟨_, hWi_supp⟩ hc0 hc1
      refine ⟨fun z => ?_, fun z => ?_⟩
      · by_cases hz : z ∈ K_supp
        · have hd : ‖W i z - V z‖ < 1 := by simpa [dist_eq_norm, norm_sub_rev] using hc0 z hz
          have h1 := hM₀ z
          have h2 := norm_le_insert' (W i z) (V z)
          linarith
        · have hWz : W i z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hWi_supp hm)
          simp [hWz]; positivity
      · by_cases hz : z ∈ K_supp
        · have hd : ‖fderiv ℝ (W i) z - fderiv ℝ V z‖ < 1 := by
            simpa [dist_eq_norm, norm_sub_rev] using hc1 z hz
          have h1 := hL₀ z
          have h2 := norm_le_insert' (fderiv ℝ (W i) z) (fderiv ℝ V z)
          linarith
        · have hnot : z ∉ tsupport (W i) := fun hm => hz (hWi_supp hm)
          have hzero_ev : W i =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport (W i)).isOpen_compl.mem_nhds hnot] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          have hfd0 : fderiv ℝ (W i) z = 0 := by
            rw [hzero_ev.fderiv_eq]
            simp
          simp [hfd0]; positivity
    
    have hjet_any : ∀ S : Set E, TendstoJet l (m + 1) S W V := by
      intro S j hj
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [hW, Metric.tendstoUniformlyOn_iff.mp (hjet j hj) ε hε]
        with i ⟨_, hWi_supp⟩ hji x _
      by_cases hx : x ∈ K_supp
      · exact hji x hx
      · have hzW : iteratedFDeriv ℝ j (W i) x = 0 := by
          have hev : W i =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport (W i)).isOpen_compl.mem_nhds
              (fun hm => hx (hWi_supp hm))] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev j).eq_of_nhds]
          exact iteratedFDeriv_zero_map j x
        have hzV : iteratedFDeriv ℝ j V x = 0 := by
          have hev : V =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport V).isOpen_compl.mem_nhds
              (fun hm => hx (hV_supp hm))] with y hy
            exact image_eq_zero_of_notMem_tsupport hy
          rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev j).eq_of_nhds]
          exact iteratedFDeriv_zero_map j x
        simp [hzW, hzV, hε]
    rw [tendstoJet_succ_iff]
    refine ⟨tendstoUniformlyOn_globalFlow hW hV hV_supp hW0 K₀ hT, ?_⟩
    let K'_supp : Set (E × (E →L[ℝ] E)) :=
      closedBall (0 : E) (2 * R_x) ×ˢ closedBall (0 : E →L[ℝ] E) (2 * R_Y)
    have hK'_comp : IsCompact K'_supp := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    let TW_fn : ι → E × (E →L[ℝ] E) → E × (E →L[ℝ] E) :=
      fun i => tangentCutoffVF R_x R_Y hRx hRY (W i)
    let TV : E × (E →L[ℝ] E) → E × (E →L[ℝ] E) :=
      tangentCutoffVF R_x R_Y hRx hRY V
    let fstE : E × (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)
    have hjet_W_fst : TendstoJet l m K'_supp (fun i p => W i p.1) (fun p => V p.1) := by
      refine tendstoJet_comp hK'_comp isOpen_univ (subset_univ _)
        (isCompact_closedBall (0 : E) (2 * R_x + 1)) isOpen_univ (subset_univ _)
        (Eventually.of_forall fun _ => (fstE.contDiff (n := m)).contDiffOn)
        (fstE.contDiff (n := m)).contDiffOn
        (by filter_upwards [hW] with i hi; exact (hi.1.1.of_le hle_m_top).contDiffOn)
        (hV.1.of_le hle_m_top).contDiffOn
        (Eventually.of_forall fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)
        ?_ (tendstoJet_const l m K'_supp fstE)
        (tendstoJet_mono_order (Nat.le_succ m) (hjet_any _))
      rintro _ ⟨p, hp, rfl⟩
      rw [interior_closedBall _ (by positivity)]
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hp.1) (by linarith))
    have hjet_fdW_fst : TendstoJet l m K'_supp
        (fun i p => fderiv ℝ (W i) p.1) (fun p => fderiv ℝ V p.1) := by
      refine tendstoJet_comp hK'_comp isOpen_univ (subset_univ _)
        (isCompact_closedBall (0 : E) (2 * R_x + 1)) isOpen_univ (subset_univ _)
        (Eventually.of_forall fun _ => (fstE.contDiff (n := m)).contDiffOn)
        (fstE.contDiff (n := m)).contDiffOn
        (by filter_upwards [hW] with i hi
            exact ((hi.1.1.fderiv_right (m := ∞) (by simp)).of_le hle_m_top).contDiffOn)
        ((hV.1.fderiv_right (m := ∞) (by simp)).of_le hle_m_top).contDiffOn
        (Eventually.of_forall fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)
        ?_ (tendstoJet_const l m K'_supp fstE)
        (tendstoJet_succ_iff.mp (hjet_any _)).2
      rintro _ ⟨p, hp, rfl⟩
      rw [interior_closedBall _ (by positivity)]
      exact Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hp.1) (by linarith))
    let χ_x : ContDiffBump (0 : E) := ⟨R_x, 2 * R_x, hRx, by linarith⟩
    let χ_Y : ContDiffBump (0 : E →L[ℝ] E) := ⟨R_Y, 2 * R_Y, hRY, by linarith⟩
    let bump_fn : E × (E →L[ℝ] E) → ℝ := fun p => χ_x p.1 * χ_Y p.2
    have hbump_cd : ContDiffOn ℝ m bump_fn univ :=
      (((χ_x.contDiff.comp contDiff_fst).mul (χ_Y.contDiff.comp contDiff_snd)).of_le
        hle_m_top).contDiffOn
    have hcd_comp_fn : ∀ H : E → E, ContDiff ℝ ∞ H →
        ContDiffOn ℝ m (fun p : E × (E →L[ℝ] E) => (fderiv ℝ H p.1).comp p.2) univ := by
      intro H hH
      exact (((((hH.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).clm_comp
        contDiff_snd)).of_le hle_m_top).contDiffOn
    have hjet_compY : TendstoJet l m K'_supp
        (fun i p => (fderiv ℝ (W i) p.1).comp p.2) (fun p => (fderiv ℝ V p.1).comp p.2) :=
      tendstoJet_bilin (isBoundedBilinearMap_comp (𝕜 := ℝ) (E := E) (F := E) (G := E))
        hK'_comp isOpen_univ (subset_univ _)
        (by filter_upwards [hW] with i hi
            exact (((hi.1.1.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).of_le
              hle_m_top).contDiffOn)
        (Eventually.of_forall fun _ => contDiff_snd.contDiffOn)
        (((hV.1.fderiv_right (m := ∞) (by simp)).comp contDiff_fst).of_le
          hle_m_top).contDiffOn
        contDiff_snd.contDiffOn
        hjet_fdW_fst (tendstoJet_const l m K'_supp Prod.snd)
    have hjet_pair := tendstoJet_prodMk isOpen_univ (subset_univ K'_supp)
      (by filter_upwards [hW] with i hi
          exact ((hi.1.1.comp contDiff_fst).of_le hle_m_top).contDiffOn)
      (by filter_upwards [hW] with i hi; exact hcd_comp_fn (W i) hi.1.1)
      ((hV.1.comp contDiff_fst).of_le hle_m_top).contDiffOn
      (hcd_comp_fn V hV.1)
      hjet_W_fst hjet_compY
    have hjet_TW : TendstoJet l m K'_supp TW_fn TV :=
      tendstoJet_bilin isBoundedBilinearMap_smul hK'_comp isOpen_univ (subset_univ _)
        (Eventually.of_forall fun _ => hbump_cd)
        (by filter_upwards [hW] with i hi
            exact (((hi.1.1.comp contDiff_fst).of_le hle_m_top).contDiffOn).prodMk
              (hcd_comp_fn (W i) hi.1.1))
        hbump_cd
        ((((hV.1.comp contDiff_fst).of_le hle_m_top).contDiffOn).prodMk (hcd_comp_fn V hV.1))
        (tendstoJet_const l m K'_supp bump_fn) hjet_pair
    have hTV_nice := isNiceVF_tangentCutoffVF hRx hRY hV
    have hTW_nice_ev : ∀ᶠ i in l, IsNiceVF (TW_fn i) ∧ tsupport (TW_fn i) ⊆ K'_supp := by
      filter_upwards [hW] with i hi
      exact isNiceVF_tangentCutoffVF hRx hRY hi.1
    let emb : E × ℝ → (E × (E →L[ℝ] E)) × ℝ := fun q => ((q.1, ContinuousLinearMap.id ℝ E), q.2)
    have hemb_cd : ContDiff ℝ ∞ emb :=
      (contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
    let K₀_T_fat : Set (E × (E →L[ℝ] E)) :=
      closedBall (0 : E) (r₀ + 1) ×ˢ closedBall (ContinuousLinearMap.id ℝ E) 1
    have hK₀_T_fat_comp : IsCompact K₀_T_fat :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hflow_TW_fat : TendstoJet l m (K₀_T_fat ×ˢ Icc (-T₁) T₁)
        (fun i => globalFlow (TW_fn i)) (globalFlow TV) :=
      (ih hTV_nice.1).2 hK'_comp hK₀_T_fat_comp hT₁_pos hTV_nice.2 hTW_nice_ev hjet_TW
    have hemb_int : emb '' (K₀ ×ˢ Icc (-T) T) ⊆ interior (K₀_T_fat ×ˢ Icc (-T₁) T₁) := by
      rw [interior_prod_eq, interior_prod_eq, interior_closedBall _ (by positivity),
        interior_closedBall _ one_ne_zero, interior_Icc]
      rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have hx_b : x ∈ ball (0 : E) (r₀ - 1) := hK₀_ball hx
      refine ⟨⟨Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hx_b) (by linarith)),
        mem_ball_self zero_lt_one⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
    have hY_jet : TendstoJet l m (K₀ ×ˢ Icc (-T) T)
        (fun i q => (globalFlow (TW_fn i) (emb q)).2)
        (fun q => (globalFlow TV (emb q)).2) := by
      have h1 := tendstoJet_comp (hK₀.prod isCompact_Icc) hU₀_open hK_prod_U₀
        (hK₀_T_fat_comp.prod isCompact_Icc) isOpen_univ (subset_univ _)
        (Eventually.of_forall fun _ => (hemb_cd.of_le hle_m_top).contDiffOn)
        (hemb_cd.of_le hle_m_top).contDiffOn
        (by filter_upwards [hTW_nice_ev] with i hi; exact (ih hi.1).1.contDiffOn)
        (ih hTV_nice.1).1.contDiffOn
        (Eventually.of_forall fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)
        hemb_int (tendstoJet_const l m (K₀ ×ˢ Icc (-T) T) emb) hflow_TW_fat
      exact tendstoJet_clm_postcomp hU₀_open hK_prod_U₀
        (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E))
        (by filter_upwards [hTW_nice_ev] with i hi
            exact ((ih hi.1).1.comp (hemb_cd.of_le hle_m_top)).contDiffOn)
        ((ih hTV_nice.1).1.comp (hemb_cd.of_le hle_m_top)).contDiffOn h1
    have hflow_W_m : TendstoJet l m (closedBall (0 : E) r₀ ×ˢ Icc (-T₁) T₁)
        (fun i => globalFlow (W i)) (globalFlow V) :=
      (ih hV).2 hK_supp (isCompact_closedBall _ _) hT₁_pos hV_supp hW
        (tendstoJet_mono_order (Nat.le_succ m) hjet)
    obtain ⟨R_im, hR_im⟩ := (((isCompact_closedBall (0 : E) r₀).prod isCompact_Icc).image
      (continuous_globalFlow hV)).isBounded.subset_ball (0 : E)
    let R_out : ℝ := max R_im 1 + 1
    have hWV_jet : TendstoJet l m (K₀ ×ˢ Icc (-T) T)
        (fun i q => W i (globalFlow (W i) q))
        (fun q => V (globalFlow V q)) := by
      refine tendstoJet_comp (hK₀.prod isCompact_Icc) hU₀_open hK_prod_U₀
        (isCompact_closedBall (0 : E) R_out) isOpen_univ (subset_univ _)
        (by filter_upwards [hW] with i hi; exact (ih hi.1).1.contDiffOn)
        (ih hV).1.contDiffOn
        (by filter_upwards [hW] with i hi; exact (hi.1.1.of_le hle_m_top).contDiffOn)
        (hV.1.of_le hle_m_top).contDiffOn
        (Eventually.of_forall fun _ => mapsTo_univ _ _) (mapsTo_univ _ _)
        ?_ (tendstoJet_mono_set (hK_prod_U₀.trans
          (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)) hflow_W_m)
        (tendstoJet_mono_order (Nat.le_succ m) (hjet_any _))
      rintro _ ⟨q, hq, rfl⟩
      rw [interior_closedBall _ (by positivity)]
      have hq' : q ∈ closedBall (0 : E) r₀ ×ˢ Icc (-T₁) T₁ :=
        (hK_prod_U₀.trans (prod_mono ball_subset_closedBall Ioo_subset_Icc_self)) hq
      have hd : dist (globalFlow V q) 0 < R_im := hR_im (mem_image_of_mem _ hq')
      have hle : R_im ≤ R_out := by dsimp [R_out]; linarith [le_max_left R_im 1]
      exact Metric.mem_ball.mpr (lt_of_lt_of_le hd hle)
    let spanCLM : E →L[ℝ] (ℝ →L[ℝ] E) :=
      (ContinuousLinearMap.smulRightL ℝ ℝ E) (1 : ℝ →L[ℝ] ℝ)
    let compFst : (E →L[ℝ] E) →L[ℝ] (E × ℝ →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ (E × ℝ) E E).flip (ContinuousLinearMap.fst ℝ E ℝ)
    let compSnd : (ℝ →L[ℝ] E) →L[ℝ] (E × ℝ →L[ℝ] E) :=
      (ContinuousLinearMap.compL ℝ (E × ℝ) ℝ E).flip (ContinuousLinearMap.snd ℝ E ℝ)
    have hterm1 := tendstoJet_clm_postcomp hU₀_open hK_prod_U₀ compFst
      (by filter_upwards [hTW_nice_ev] with i hi
          exact (contDiff_snd.comp ((ih hi.1).1.comp
            (hemb_cd.of_le hle_m_top))).contDiffOn)
      (contDiff_snd.comp ((ih hTV_nice.1).1.comp
        (hemb_cd.of_le hle_m_top))).contDiffOn
      hY_jet
    have hterm2 := tendstoJet_clm_postcomp hU₀_open hK_prod_U₀ (compSnd.comp spanCLM)
      (by filter_upwards [hW] with i hi
          exact ((hi.1.1.of_le hle_m_top).comp (ih hi.1).1).contDiffOn)
      ((hV.1.of_le hle_m_top).comp (ih hV).1).contDiffOn
      hWV_jet
    have hsum := tendstoJet_add hU₀_open hK_prod_U₀
      (by filter_upwards [hTW_nice_ev] with i hi
          exact ((compFst.contDiff (n := m)).comp
            (contDiff_snd.comp ((ih hi.1).1.comp (hemb_cd.of_le hle_m_top)))).contDiffOn)
      (by filter_upwards [hW] with i hi
          exact (((compSnd.comp spanCLM).contDiff (n := m)).comp
            ((hi.1.1.of_le hle_m_top).comp (ih hi.1).1)).contDiffOn)
      ((compFst.contDiff (n := m)).comp
        (contDiff_snd.comp ((ih hTV_nice.1).1.comp (hemb_cd.of_le hle_m_top)))).contDiffOn
      (((compSnd.comp spanCLM).contDiff (n := m)).comp
        ((hV.1.of_le hle_m_top).comp (ih hV).1)).contDiffOn
      hterm1 hterm2
    refine tendstoJet_congr_eventually hU₀_open hK_prod_U₀ ?_ ?_ hsum
    · filter_upwards [hW, hW_bounds] with i ⟨hWi, _⟩ ⟨hWi_M, hWi_L⟩ q hq
      exact (hasStrictFDerivAt_globalFlow_via_tangent hWi M₁ L₁ hWi_M hWi_L
        (by positivity) (by positivity) r₀ T₁ R_x R_Y hT₁_pos hRx hRY
        (by linarith) (by linarith) q hq).hasFDerivAt.fderiv.symm
    · intro q hq
      exact (hasStrictFDerivAt_globalFlow_via_tangent hV M₁ L₁
        (fun z => le_trans (hM₀ z) (by linarith))
        (fun z => le_trans (hL₀ z) (by linarith))
        (by positivity) (by positivity) r₀ T₁ R_x R_Y hT₁_pos hRx hRY
        (by linarith) (by linarith) q hq).hasFDerivAt.fderiv.symm

lemma contDiff_infty_globalFlow {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {V : E → E} (hV : IsNiceVF V) :
    ContDiff ℝ ∞ (globalFlow V) :=
  contDiff_infty.mpr fun _ => (globalFlow_contDiff_and_tendstoJet hV).1
end
end GeneratingFlow

noncomputable section
namespace GeneratingFlow
open OMA.S_mo_486656 Set Filter
open scoped ContDiff Topology

def returnCoord (W : Plane→Plane) (L M : Plane→L[ℝ]ℝ) (z : Plane) :=
  L (globalFlow W (z,-M z))

theorem returnFacts (W : Plane → Plane) (nice : IsNiceVF W) (L M : Plane →L[ℝ] ℝ)
    (e : Plane) (le1 : L e = 1) (me : M e = 0) :
    let v := returnCoord W L M
    ContDiff ℝ ∞ v ∧ v 0 = 0 ∧ fderiv ℝ v 0 e = 1 ∧
      ∀ z, M (W z) = 1 → fderiv ℝ v z (W z) = 0 := by
  let v := returnCoord W L M
  have vs : ContDiff ℝ ∞ v := L.contDiff.comp ((contDiff_infty_globalFlow nice).comp (contDiff_id.prodMk M.contDiff.neg))
  refine ⟨vs,by simp [returnCoord,globalFlow_zero nice],?_,?_⟩
  · have eq (t : ℝ) : v (t • e)=t := by simp [v,returnCoord,me,globalFlow_zero nice,le1]
    have rv := (vs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0:ℝ) ((hasDerivAt_id (0:ℝ)).smul_const e)
    have rv' : HasDerivAt (fun t : ℝ => t) (fderiv ℝ v 0 e) 0 := by simpa [Function.comp_def,eq] using rv
    exact rv'.unique (hasDerivAt_id 0)
  · intro z hz
    let γ (s : ℝ) := globalFlow W (z,s)
    have g0 : γ 0=z := globalFlow_zero nice _
    have dg : HasDerivAt γ (W z) 0 := by simpa only [globalFlow_zero nice] using hasDerivAt_globalFlow_time nice z 0
    have du : HasDerivAt (fun s : ℝ => s-M (γ s)) 0 0 := by
      simpa only [Function.comp_def,Pi.sub_def,id_eq,hz,sub_self] using (hasDerivAt_id (0:ℝ)).sub (M.hasFDerivAt.comp_hasDerivAt 0 dg)
    have de := (hasDerivAt_globalFlow_time nice z (0-M (γ 0))).scomp 0 du
    have dh := L.hasFDerivAt.comp_hasDerivAt 0 de
    have dv := (vs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 dg
    have eq (s : ℝ) : v (γ s) = L (globalFlow W (z,s-M (γ s))) := by
      rw [show v (γ s)= L (globalFlow W (globalFlow W (z,s),-M (γ s))) from rfl,globalFlow_add nice];rfl
    have dv' : HasDerivAt (fun s : ℝ => L (globalFlow W (z,s-M (γ s)))) (fderiv ℝ v z (W z)) 0 := by
      simpa only [Function.comp_def,eq,g0] using dv
    exact dv'.unique (by simpa [Function.comp_def] using dh)
end GeneratingFlow
end

noncomputable section
namespace GeneratingDivision
open OMA.S_mo_486656 Set Filter
open scoped ContDiff Topology

theorem cutoff : ∃ c : GermFun, ContDiff ℝ ∞ c ∧ HasCompactSupport c ∧ c =ᶠ[𝓝 0] 1 := by
  obtain ⟨f,_,hc,hs,_,h0⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (univ_mem (f := 𝓝 (0:Plane)))
  let β : ContDiffBump (1 : ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have b0 : β (0:ℝ)=0 := β.zero_of_le_dist (by change (1/2:ℝ) ≤ dist 0 1;norm_num [Real.dist_eq])
  refine ⟨fun z => β (f z),β.contDiff.comp hs,?_,?_⟩
  · apply hc.mono
    intro x h
    by_contra! hz
    exact h (by simp [Function.notMem_support.mp hz,b0])
  · have ft : Tendsto f (𝓝 0) (𝓝 1) := by simpa only [h0] using (hs.continuous.continuousAt (x := 0)).tendsto
    exact ft.eventually β.eventuallyEq_one
end GeneratingDivision
end

noncomputable section
namespace GeneratingFlow
open OMA.S_mo_486656 GeneratingDivision Set Filter
open scoped ContDiff Topology

theorem represent (a b : GermFun) (ha : smooth a) (hb : smooth b) (a0 : a 0 ≠ 0)
    (L M : Plane →L[ℝ] ℝ) (e f : Plane) (le1 : L e = 1) (me : M e=0) (mf : M f=1) :
    ∃ h v : GermFun, smooth h ∧ smooth v ∧ v 0=0 ∧ ∀ᶠ z in 𝓝 0,
      a z=h z*fderiv ℝ v z e ∧ b z=h z*fderiv ℝ v z f := by
  have an : ∀ᶠ z in 𝓝 0, a z ≠ 0 := ha.self_of_nhds.continuousAt.eventually_ne a0
  have rat : smooth (fun z => -(b z / a z)) := by
    filter_upwards [hb,ha,an] with z hB hA nz
    exact (hB.div hA nz).neg
  obtain ⟨k,ks,keq⟩ := extendGerm rat
  obtain ⟨c,cs,comp,ceq⟩ := cutoff
  let W (z : Plane) := c z • (k z • e + f)
  have nice : IsNiceVF W := ⟨cs.smul ((ks.smul contDiff_const).add contDiff_const),comp.smul_right⟩
  let v := returnCoord W L M
  obtain ⟨vs,v0,v1,ann⟩ := returnFacts W nice L M e le1 me
  let p (z : Plane) := fderiv ℝ v z e
  have ps : ContDiff ℝ ∞ p := (vs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have pn : ∀ᶠ z in 𝓝 0, p z ≠ 0 := ps.continuous.continuousAt.eventually_ne (by change fderiv ℝ v 0 e ≠ 0;rw [v1];norm_num)
  refine ⟨fun z => a z / p z,v,?_,Eventually.of_forall (fun _ => vs.contDiffAt),v0,?_⟩
  · filter_upwards [ha,pn] with z hz nz
    exact hz.div ps.contDiffAt nz
  · filter_upwards [keq,ceq,an,pn] with z heq hc az pz
    change k z= -(b z / a z) at heq
    change c z=1 at hc
    have wz : W z = -(b z / a z) • e + f := by simp [W,hc,heq]
    have mw : M (W z)=1 := by simp [wz,me,mf]
    have orth := ann z mw
    rw [wz,map_add,map_smul] at orth
    change -(b z/a z)*p z+fderiv ℝ v z f=0 at orth
    constructor
    · change a z = a z/p z*p z;field_simp
    · field_simp [az,pz] at orth ⊢
      linarith only [orth]
end GeneratingFlow

open OMA.S_mo_486656 GeneratingFlow

theorem GeneratingConditions.proof3 : GeneratingConditions.H3 := by
  intro p q hp hq hn
  rcases hn with h|h
  · exact represent p q hp hq h (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
      (1,0) (0,1) rfl rfl rfl
  · obtain ⟨a,v,ha,hv,v0,eq⟩ := represent q p hq hp h (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
      (0,1) (1,0) rfl rfl rfl
    exact ⟨a,v,ha,hv,v0,eq.mono (fun _ z => z.symm)⟩
end

/- Taking the exterior derivative of the coefficient identity is the necessity
   calculation in Robert Bryant's comments to MathOverflow 486656. -/
open OMA.S_mo_486656 Filter
open scoped ContDiff Topology

private theorem areaPartialDifferentiable (f : GermFun) (z v : Plane)
    (hf : ContDiffAt ℝ ∞ f z) : DifferentiableAt ℝ (fun x => fderiv ℝ f x v) z := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) z := (contDiffAt_infty.mp hf 2).fderiv_right (by norm_num)
  exact hd.differentiableAt (by simp) |>.clm_apply (differentiableAt_const v)

private theorem partialFormula (f : GermFun) (z v w : Plane) (hf : ContDiffAt ℝ ∞ f z) :
    fderiv ℝ (fun x => fderiv ℝ f x v) z w = fderiv ℝ (fderiv ℝ f) z w v := by
  have hd : ContDiffAt ℝ 1 (fderiv ℝ f) z := (contDiffAt_infty.mp hf 2).fderiv_right (by norm_num)
  rw [fderiv_clm_apply (hd.differentiableAt (by simp)) (differentiableAt_const (c := v))]
  simp

private theorem mixedPartials (f : GermFun) (z : Plane) (hf : ContDiffAt ℝ ∞ f z) :
    dx (dy f) z = dy (dx f) z := by
  unfold dx dy
  rw [partialFormula _ _ _ _ hf,partialFormula _ _ _ _ hf]
  exact (contDiffAt_infty.mp hf 2).isSymmSndFDerivAt (by simp) _ _

theorem GeneratingConditions.proof4 : GeneratingConditions.H4 := by
  intro φ u v hφ hu hv hcoeff
  filter_upwards [hφ,hu,hv,hcoeff.eventually_nhds] with z hf hU hV h
  have ha : A φ =ᶠ[𝓝 z] u * dx v := h.mono (fun _ hx => hx.1)
  have hb : B φ =ᶠ[𝓝 z] u * dy v := h.mono (fun _ hx => hx.2)
  have hy := congrArg (fun l : Plane →L[ℝ] ℝ => l (0,1)) (ha.fderiv_eq (𝕜 := ℝ))
  have hx := congrArg (fun l : Plane →L[ℝ] ℝ => l (1,0)) (hb.fderiv_eq (𝕜 := ℝ))
  change fderiv ℝ (-(dx φ)) z (0,1) = fderiv ℝ (u * dx v) z (0,1) at hy
  change fderiv ℝ ((Prod.fst : GermFun) - dy φ) z (1,0) = fderiv ℝ (u * dy v) z (1,0) at hx
  have hdx : DifferentiableAt ℝ (dx v) z := areaPartialDifferentiable v _ (1,0) hV
  have hdy : DifferentiableAt ℝ (dy v) z := areaPartialDifferentiable v _ (0,1) hV
  have hφy : DifferentiableAt ℝ (dy φ) z := areaPartialDifferentiable φ _ (0,1) hf
  rw [fderiv_neg,fderiv_mul (hU.differentiableAt (by simp)) hdx] at hy
  rw [fderiv_sub differentiableAt_fst hφy,fderiv_fst,
      fderiv_mul (hU.differentiableAt (by simp)) hdy] at hx
  change -(dy (dx φ) z) = u z * dy (dx v) z + dx v z * dy u z at hy
  change 1 - dx (dy φ) z = u z * dx (dy v) z + dy v z * dx u z at hx
  rw [mixedPartials φ z hf,mixedPartials v z hV] at hx
  dsimp [jac]
  linear_combination hy - hx

theorem OMA.solution : type_of% @OMA.S_mo_486656.main :=
  GeneratingConditions.main GeneratingConditions.proof1 GeneratingConditions.proof2
    GeneratingConditions.proof3 GeneratingConditions.proof4
