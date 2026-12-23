import OMAReductions.R_mo_486656_R1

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

theorem OMA.solution : OMA.R_mo_486656_R1.H2 := by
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
