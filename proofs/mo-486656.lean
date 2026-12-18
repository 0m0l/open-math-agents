import OMAStatements.S_mo_486656

namespace OMA.S_mo_486656
noncomputable section
open Filter
open scoped Topology ContDiff

lemma infty_add_one_le : ((∞ : WithTop ℕ∞) + 1) ≤ ∞ := by
  exact le_of_eq rfl

lemma cdx {f : GermFun} {z : Plane} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (dx f) z :=
  (h.fderiv_right infty_add_one_le).clm_apply contDiffAt_const

lemma cdy {f : GermFun} {z : Plane} (h : ContDiffAt ℝ ∞ f z) :
    ContDiffAt ℝ ∞ (dy f) z :=
  (h.fderiv_right infty_add_one_le).clm_apply contDiffAt_const

lemma smooth.dx {f : GermFun} (h : smooth f) : smooth (dx f) := h.mono fun _ hz => cdx hz
lemma smooth.dy {f : GermFun} (h : smooth f) : smooth (dy f) := h.mono fun _ hz => cdy hz

/-- smoothness at all points near z -/
lemma smooth_nhds {f : GermFun} (h : smooth f) :
    ∀ᶠ z in 𝓝 (0 : Plane), ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w := h.eventually_nhds

lemma dx_mul {f g : GermFun} {z : Plane} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dx (fun w => f w * g w) z = dx f z * g z + f z * dx g z := by
  unfold dx; rw [fderiv_fun_mul hf hg]; simp; ring

lemma dy_mul {f g : GermFun} {z : Plane} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    dy (fun w => f w * g w) z = dy f z * g z + f z * dy g z := by
  unfold dy; rw [fderiv_fun_mul hf hg]; simp; ring

lemma dx_congr {f g : GermFun} {z : Plane} (h : f =ᶠ[𝓝 z] g) : dx f z = dx g z := by
  unfold dx; rw [h.fderiv_eq]

lemma dy_congr {f g : GermFun} {z : Plane} (h : f =ᶠ[𝓝 z] g) : dy f z = dy g z := by
  unfold dy; rw [h.fderiv_eq]

lemma dxdy_symm {f : GermFun} {z : Plane} (h : ContDiffAt ℝ ∞ f z) :
    dx (dy f) z = dy (dx f) z := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    (h.fderiv_right infty_add_one_le).differentiableAt (by simp)
  have hs := h.isSymmSndFDerivAt (by simp; exact WithTop.coe_le_coe.2 (le_top : (2:ℕ∞) ≤ ⊤))
  unfold dx dy
  rw [fderiv_clm_apply h2 (differentiableAt_const _),
    fderiv_clm_apply h2 (differentiableAt_const _)]
  simp
  exact hs.eq _ _

/-- the jacobian computation -/
lemma jac_eq_one {φ u v : GermFun} (hφ : smooth φ) (hu : smooth u) (hv : smooth v)
    (h : ∀ᶠ z in 𝓝 (0 : Plane), A φ z = u z * dx v z ∧ B φ z = u z * dy v z) :
    ∀ᶠ z in 𝓝 (0 : Plane), jac u v z = 1 := by
  filter_upwards [hφ.eventually_nhds, hu.eventually_nhds, hv.eventually_nhds,
    h.eventually_nhds] with z hφz hux hvz hz
  have hA : A φ =ᶠ[𝓝 z] fun w => u w * dx v w := hz.mono fun w hw => hw.1
  have hB : B φ =ᶠ[𝓝 z] fun w => u w * dy v w := hz.mono fun w hw => hw.2
  have hφ0 := hφz.self_of_nhds
  have hu0 := hux.self_of_nhds
  have hv0 := hvz.self_of_nhds
  have e1 := dy_congr hA
  have e2 := dx_congr hB
  rw [dy_mul (hu0.differentiableAt (by simp)) ((cdx hv0).differentiableAt (by simp))] at e1
  rw [dx_mul (hu0.differentiableAt (by simp)) ((cdy hv0).differentiableAt (by simp))] at e2
  have eA : dy (A φ) z = - dy (dx φ) z := by
    unfold A dy
    rw [fderiv_fun_neg]; simp
  have eB : dx (B φ) z = 1 - dx (dy φ) z := by
    unfold B
    have : (fun w : Plane => w.1 - dy φ w) = fun w => w.1 - dy φ w := rfl
    unfold dx
    rw [fderiv_fun_sub (differentiableAt_fst) ((cdy hφ0).differentiableAt (by simp))]
    simp [fderiv_fst]
  rw [eA] at e1; rw [eB] at e2
  have s1 := dxdy_symm hφ0
  have s2 := dxdy_symm hv0
  rw [s2] at e2
  unfold jac
  linarith

lemma fderiv_ne_zero_of_jac {u v : GermFun} {z : Plane} (h : jac u v z = 1) :
    fderiv ℝ u z ≠ 0 := by
  intro h0
  unfold jac dx dy at h
  rw [h0] at h
  simp at h

lemma tests_of_gen {φ u v : GermFun} (hu : smooth u) (hv : smooth v) (hu0 : u 0 = 0)
    (hj : jac u v 0 = 1)
    (hev : ∀ᶠ z in 𝓝 (0 : Plane), A φ z = u z * dx v z ∧ B φ z = u z * dy v z)
    (hvx : dx v 0 ≠ 0) : Tests (A φ) (B φ) := by
  have hu' := hu.self_of_nhds
  have hv' := hv.self_of_nhds
  constructor
  · have hA : A φ =ᶠ[𝓝 0] fun w => u w * dx v w := hev.mono fun w hw => hw.1
    rw [hA.fderiv_eq, fderiv_fun_mul (hu'.differentiableAt (by simp))
      ((cdx hv').differentiableAt (by simp))]
    rw [hu0, zero_smul, zero_add]
    intro h0
    rcases smul_eq_zero.1 h0 with h1 | h1
    · exact hvx h1
    · exact fderiv_ne_zero_of_jac hj h1
  · have hc : ContinuousAt (dx v) 0 := (cdx hv').continuousAt
    have hne : ∀ᶠ z in 𝓝 (0 : Plane), dx v z ≠ 0 := hc.eventually_ne hvx
    filter_upwards [hne, hev] with z hz hz2
    intro ha
    rw [hz2.1] at ha
    rw [hz2.2, (mul_eq_zero.1 ha).resolve_right hz, zero_mul]

lemma tests_of_gen' {φ u v : GermFun} (hu : smooth u) (hv : smooth v) (hu0 : u 0 = 0)
    (hj : jac u v 0 = 1)
    (hev : ∀ᶠ z in 𝓝 (0 : Plane), A φ z = u z * dx v z ∧ B φ z = u z * dy v z)
    (hvy : dy v 0 ≠ 0) : Tests (B φ) (A φ) := by
  have hu' := hu.self_of_nhds
  have hv' := hv.self_of_nhds
  constructor
  · have hB : B φ =ᶠ[𝓝 0] fun w => u w * dy v w := hev.mono fun w hw => hw.2
    rw [hB.fderiv_eq, fderiv_fun_mul (hu'.differentiableAt (by simp))
      ((cdy hv').differentiableAt (by simp))]
    rw [hu0, zero_smul, zero_add]
    intro h0
    rcases smul_eq_zero.1 h0 with h1 | h1
    · exact hvy h1
    · exact fderiv_ne_zero_of_jac hj h1
  · have hc : ContinuousAt (dy v) 0 := (cdy hv').continuousAt
    have hne : ∀ᶠ z in 𝓝 (0 : Plane), dy v z ≠ 0 := hc.eventually_ne hvy
    filter_upwards [hne, hev] with z hz hz2
    intro ha
    rw [hz2.2] at ha
    rw [hz2.1, (mul_eq_zero.1 ha).resolve_right hz, zero_mul]

lemma gen_to_crit {φ : GermFun} (h : Generates φ) : Criterion φ := by
  obtain ⟨u, v, hu, hv, hu0, hv0, hev⟩ := h
  have h0 := hev.self_of_nhds
  have hev' : ∀ᶠ z in 𝓝 (0 : Plane), A φ z = u z * dx v z ∧ B φ z = u z * dy v z :=
    hev.mono fun z hz => hz.2
  refine ⟨by rw [h0.2.1, hu0, zero_mul], by rw [h0.2.2, hu0, zero_mul], ?_⟩
  by_cases hx : dx v 0 = 0
  · right
    apply tests_of_gen' hu hv hu0 h0.1 hev'
    intro hy
    have := h0.1
    unfold jac at this
    rw [hx, hy] at this
    simp at this
  · left
    exact tests_of_gen hu hv hu0 h0.1 hev' hx

section CL
abbrev UI := unitInterval
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def applyLin (L : C(UI, F →L[ℝ] G)) : C(UI, F) →L[ℝ] C(UI, G) :=
  LinearMap.mkContinuous
    { toFun := fun h => ⟨fun s => L s (h s), by fun_prop⟩
      map_add' := fun a b => by ext s; simp
      map_smul' := fun c a => by ext s; simp } ‖L‖ (by
      intro h
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro s
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      calc ‖L s (h s)‖ ≤ ‖L s‖ * ‖h s‖ := (L s).le_opNorm _
        _ ≤ ‖L‖ * ‖h‖ := by
          gcongr
          · exact L.norm_coe_le_norm s
          · exact h.norm_coe_le_norm s)

def applyC : C(UI, F →L[ℝ] G) →L[ℝ] C(UI, F) →L[ℝ] C(UI, G) :=
  LinearMap.mkContinuous
    { toFun := applyLin (F := F) (G := G)
      map_add' := fun a b => ContinuousLinearMap.ext fun h => ContinuousMap.ext fun s => by
        simp [applyLin]
      map_smul' := fun c a => ContinuousLinearMap.ext fun h => ContinuousMap.ext fun s => by
        simp [applyLin] } 1 (by
      intro L
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      unfold applyLin
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg L) _)

lemma applyC_apply (L : C(UI, F →L[ℝ] G)) (h : C(UI, F)) (s : UI) :
    applyC L h s = L s (h s) := by simp [applyC, applyLin]

def compC (H : C(F, G)) : C(UI, F) → C(UI, G) := fun γ => H.comp γ

omit [NormedSpace ℝ F] [NormedSpace ℝ G] in
@[simp] lemma compC_apply (H : C(F, G)) (γ : C(UI, F)) (s : UI) : compC H γ s = H (γ s) := rfl

lemma hasFDerivAt_compC [ProperSpace F] (H : F → G) (hH : ContDiff ℝ 1 H) (γ : C(UI, F)) :
    HasFDerivAt (compC ⟨H, hH.continuous⟩)
      (applyC (compC ⟨fderiv ℝ H, hH.continuous_fderiv one_ne_zero⟩ γ)) γ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  have hK : IsCompact (Set.range γ) := isCompact_range γ.continuous
  have hKt : IsCompact (Metric.cthickening 1 (Set.range γ)) := hK.cthickening
  have huc := hKt.uniformContinuousOn_of_continuous
    (hH.continuous_fderiv one_ne_zero).continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ'⟩ := huc c hc
  filter_upwards [Metric.ball_mem_nhds (0 : C(UI, F)) (lt_min hδ one_pos)] with h hh
  rw [mem_ball_zero_iff] at hh
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro s
  simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, compC_apply,
    applyC_apply, ContinuousMap.coe_mk]
  have hs : ‖h s‖ < min δ 1 := lt_of_le_of_lt (h.norm_coe_le_norm s) hh
  have bound : ∀ x ∈ Metric.ball (γ s) (min δ 1),
      ‖fderiv ℝ H x - fderiv ℝ H (γ s)‖ ≤ c := by
    intro x hx
    rw [Metric.mem_ball] at hx
    have hx1 : x ∈ Metric.cthickening 1 (Set.range γ) :=
      Metric.mem_cthickening_of_dist_le x (γ s) 1 _ (Set.mem_range_self s)
        (le_of_lt (lt_of_lt_of_le hx (min_le_right _ _)))
    have hx2 : γ s ∈ Metric.cthickening 1 (Set.range γ) :=
      Metric.self_subset_cthickening _ (Set.mem_range_self s)
    have := hδ' x hx1 (γ s) hx2 (lt_of_lt_of_le hx (min_le_left _ _))
    rw [dist_eq_norm] at this
    exact this.le
  have key := Convex.norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ => (hH.differentiable one_ne_zero x)) bound (convex_ball _ _)
    (Metric.mem_ball_self (lt_min hδ one_pos)) (y := γ s + h s)
    (by rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hs)
  rw [add_sub_cancel_left] at key
  calc _ ≤ c * ‖h s‖ := key
    _ ≤ c * ‖h‖ := by gcongr; exact h.norm_coe_le_norm s

omit [NormedAddCommGroup G] [NormedSpace ℝ G] in
theorem contDiff_compC_nat [ProperSpace F] (n : ℕ) : ∀ {G' : Type} [NormedAddCommGroup G']
    [NormedSpace ℝ G'] (H : F → G') (hH : ContDiff ℝ ∞ H),
    ContDiff ℝ n (compC (⟨H, hH.continuous⟩ : C(F, G')) : C(UI, F) → C(UI, G')) := by
  induction n with
  | zero =>
    intro G' _ _ H hH
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun γ =>
      (hasFDerivAt_compC H (hH.of_le (by norm_cast)) γ).continuousAt
  | succ n ih =>
    intro G' _ _ H hH
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    have hH1 : ContDiff ℝ 1 H := hH.of_le (by norm_cast)
    have hH' : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right infty_add_one_le
    refine ⟨fun γ => applyC (compC ⟨fderiv ℝ H, hH1.continuous_fderiv one_ne_zero⟩ γ), ?_,
      fun γ => hasFDerivAt_compC H hH1 γ⟩
    have hA : ContDiff ℝ n (applyC (F := F) (G := G')) := by
      exact ContinuousLinearMap.contDiff _
    exact hA.comp (ih (fderiv ℝ H) hH')

theorem contDiff_compC [ProperSpace F] (H : F → G) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (compC (⟨H, hH.continuous⟩ : C(F, G)) : C(UI, F) → C(UI, G)) :=
  contDiff_infty.2 fun n => contDiff_compC_nat n H hH

end CL

section IFT
variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace P] in
lemma eventually_isInvertible (Φ : P × E → E) (u : P × E) (hΦ : ContDiffAt ℝ ∞ Φ u)
    (h : (fderiv ℝ Φ u ∘L .inr ℝ P E).IsInvertible) :
    ∀ᶠ q in 𝓝 u, (fderiv ℝ Φ q ∘L .inr ℝ P E).IsInvertible := by
  have hc : ContinuousAt (fun q => fderiv ℝ Φ q ∘L .inr ℝ P E) u :=
    (hΦ.fderiv_right infty_add_one_le).continuousAt.clm_comp continuousAt_const
  have ho := ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := E) (F := E)
  obtain ⟨e, he⟩ := h
  have hmem : (fderiv ℝ Φ u ∘L .inr ℝ P E) ∈ Set.range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) :=
    ⟨e, he⟩
  filter_upwards [hc.preimage_mem_nhds (ho.mem_nhds hmem)] with q hq
  obtain ⟨e', he'⟩ := hq
  exact ⟨e', he'⟩

lemma ift_smooth_nhds (Φ : P × E → E) (u : P × E) (hΦ : ∀ᶠ q in 𝓝 u, ContDiffAt ℝ ∞ Φ q)
    (hinv0 : (fderiv ℝ Φ u ∘L .inr ℝ P E).IsInvertible) :
    ∃ Y : P → E, Y u.1 = u.2 ∧ (∀ᶠ p in 𝓝 u.1, ContDiffAt ℝ ∞ Y p) ∧
      (∀ᶠ p in 𝓝 u.1, Φ (p, Y p) = Φ u) ∧ (∀ᶠ q in 𝓝 u, Φ q = Φ u ↔ Y q.1 = q.2) := by
  have pn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hinv := eventually_isInvertible Φ u hΦ.self_of_nhds hinv0
  have cd := hΦ.self_of_nhds
  set Y := cd.implicitFunction pn hinv.self_of_nhds with hY
  have hY0 : Y u.1 = u.2 := cd.implicitFunction_apply_self pn _
  have hYs : ContDiffAt ℝ ∞ Y u.1 := cd.contDiffAt_implicitFunction pn _
  have hev := cd.eventually_apply_implicitFunction pn hinv.self_of_nhds
  have huniq := cd.eventually_apply_eq_iff_implicitFunction pn hinv.self_of_nhds
  refine ⟨Y, hY0, ?_, hev, huniq⟩
  have hY1 : ∀ᶠ p in 𝓝 u.1, ContDiffAt ℝ 1 Y p :=
    (hYs.of_le (by norm_cast)).eventually (by simp)
  have hcont : ContinuousAt (fun p => (p, Y p)) u.1 :=
    continuousAt_id.prodMk hYs.continuousAt
  have hmap : Tendsto (fun p => (p, Y p)) (𝓝 u.1) (𝓝 u) := by
    have := hcont.tendsto; simpa [hY0] using this
  have h1 := hmap.eventually hinv
  have h1' := hmap.eventually hΦ
  filter_upwards [h1, h1', hev, hY1, hev.eventually_nhds] with p hp1 hp1' hp3 hp4 hp5
  set q : P × E := (p, Y p)
  have cdq : ContDiffAt ℝ ∞ Φ q := hp1'
  set Z := cdq.implicitFunction pn hp1
  have hZs : ContDiffAt ℝ ∞ Z p := cdq.contDiffAt_implicitFunction pn hp1
  apply hZs.congr_of_eventuallyEq
  have hq : Φ q = Φ u := hp3
  have hcq : ContinuousAt (fun p' => (p', Y p')) p :=
    continuousAt_id.prodMk hp4.continuousAt
  have hqu := cdq.eventually_apply_eq_iff_implicitFunction pn hp1
  have h3 := hcq.tendsto.eventually hqu
  filter_upwards [h3, hp5] with p' h3' h5'
  exact ((h3'.1 (h5'.trans hq.symm))).symm
end IFT

lemma exists_global (f : Plane → ℝ) (hf : smooth f) :
    ∃ f' : Plane → ℝ, ContDiff ℝ ∞ f' ∧ f' =ᶠ[𝓝 0] f := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hf
  let ψ : ContDiffBump (0 : Plane) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun z => ψ z * f z, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : dist z 0 < r
    · exact ψ.contDiff.contDiffAt.mul (hball hz)
    · have hzs : z ∉ tsupport ψ := by
        rw [ψ.tsupport_eq]
        intro h
        rw [Metric.mem_closedBall] at h
        have : ψ.rOut = r / 2 := rfl
        linarith
      have : (fun z => ψ z * f z) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(notMem_tsupport_iff_eventuallyEq).1 hzs] with w hw
        simp [hw]
      exact contDiffAt_const.congr_of_eventuallyEq this
  · filter_upwards [Metric.ball_mem_nhds (0 : Plane) (by positivity : 0 < r / 4)] with z hz
    rw [ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_mul]

lemma contIcc (f : C(UI, ℝ)) : Continuous fun r : ℝ => f (Set.projIcc 0 1 zero_le_one r) :=
  f.continuous.comp continuous_projIcc

def Jfun (f : C(UI, ℝ)) : C(UI, ℝ) :=
  ⟨fun s => ∫ r in (0:ℝ)..(s:ℝ), f (Set.projIcc 0 1 zero_le_one r),
    (intervalIntegral.continuous_primitive
      (fun a b => (contIcc f).intervalIntegrable a b) 0).comp continuous_subtype_val⟩

def Jop : C(UI, ℝ) →L[ℝ] C(UI, ℝ) :=
  LinearMap.mkContinuous
    { toFun := Jfun
      map_add' := fun a b => by
        ext s
        simp only [Jfun, ContinuousMap.coe_mk, ContinuousMap.add_apply]
        exact intervalIntegral.integral_add ((contIcc a).intervalIntegrable _ _)
          ((contIcc b).intervalIntegrable _ _)
      map_smul' := fun c a => by
        ext s
        simp only [Jfun, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        exact intervalIntegral.integral_const_mul _ _ } 1 (by
      intro f
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
      intro s
      simp only [Jfun, LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0:ℝ)) (b := (s:ℝ)) (C := ‖f‖)
        (f := fun r => f (Set.projIcc 0 1 zero_le_one r))
        (fun x _ => f.norm_coe_le_norm _)
      have h2 : |(s:ℝ) - 0| ≤ 1 := by
        rw [sub_zero, abs_of_nonneg s.2.1]; exact s.2.2
      calc _ ≤ ‖f‖ * |(s:ℝ) - 0| := h1
        _ ≤ ‖f‖ * 1 := by gcongr
        _ = ‖f‖ := mul_one _)

lemma Jop_apply (f : C(UI, ℝ)) (s : UI) :
    Jop f s = ∫ r in (0:ℝ)..(s:ℝ), f (Set.projIcc 0 1 zero_le_one r) := by
  simp [Jop, Jfun]

def pairC : ℝ × C(UI, ℝ) →L[ℝ] C(UI, Plane) :=
  LinearMap.mkContinuous
    { toFun := fun p => ⟨fun s => (p.2 s, p.1 * s), by fun_prop⟩
      map_add' := fun a b => by ext s <;> simp [add_mul]
      map_smul' := fun c a => by ext s <;> simp [mul_assoc] } 1 (by
      intro p
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
      intro s
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      rw [Prod.norm_def, Prod.norm_def, max_comm ‖p.1‖]
      apply max_le_max (p.2.norm_coe_le_norm s)
      rw [norm_mul]
      have : ‖(s:ℝ)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg s.2.1]; exact s.2.2
      nlinarith [norm_nonneg p.1])

lemma pairC_apply (p : ℝ × C(UI, ℝ)) (s : UI) : pairC p s = (p.2 s, p.1 * s) := by
  simp [pairC]

section ODE
def pr (r : ℝ) : UI := Set.projIcc 0 1 zero_le_one r

lemma pr_val {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (pr r : ℝ) = r := by
  simp [pr, Set.projIcc_of_mem _ ⟨h0, h1⟩]

lemma pr_coe (t : UI) : pr t = t := by simp [pr]

def oneU : UI := ⟨1, unitInterval.one_mem⟩


def Phi (g : Plane → ℝ) (hg : Continuous g) (q : Plane × C(UI, ℝ)) : C(UI, ℝ) :=
  q.2 - q.1.1 • (1 : C(UI, ℝ)) + q.1.2 • Jop (compC ⟨g, hg⟩ (pairC (q.1.2, q.2)))

lemma Phi_apply (g : Plane → ℝ) (hg : Continuous g) (q : Plane × C(UI, ℝ)) (s : UI) :
    Phi g hg q s = q.2 s - q.1.1 + q.1.2 *
      ∫ r in (0:ℝ)..(s:ℝ), g (q.2 (pr r), q.1.2 * (pr r : ℝ)) := by
  simp [Phi, Jop_apply, pairC_apply, pr]

lemma Phi_contDiff (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (Phi g hg.continuous) := by
  unfold Phi
  have h1 : ContDiff ℝ ∞ (fun q : Plane × C(UI, ℝ) => q.2) := contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun q : Plane × C(UI, ℝ) => q.1.1 • (1 : C(UI, ℝ))) :=
    (contDiff_fst.comp contDiff_fst).smul contDiff_const
  have h3 : ContDiff ℝ ∞ (fun q : Plane × C(UI, ℝ) => (q.1.2, q.2)) :=
    (contDiff_snd.comp contDiff_fst).prodMk contDiff_snd
  have h4 : ContDiff ℝ ∞ (fun q : Plane × C(UI, ℝ) =>
      Jop (compC ⟨g, hg.continuous⟩ (pairC (q.1.2, q.2)))) := by
    have hJ : ContDiff ℝ ∞ (Jop) := Jop.contDiff
    have hP : ContDiff ℝ ∞ (pairC) := pairC.contDiff
    exact hJ.comp ((contDiff_compC g hg).comp (hP.comp h3))
  exact (h1.sub h2).add ((contDiff_snd.comp contDiff_fst).smul h4)

lemma Phi_zero (g : Plane → ℝ) (hg : Continuous g) : Phi g hg ((0, 0), 0) = 0 := by
  simp [Phi]

lemma Phi_inr (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) :
    (fderiv ℝ (Phi g hg.continuous) ((0, 0), 0) ∘L .inr ℝ Plane C(UI, ℝ)).IsInvertible := by
  have hd : HasFDerivAt (Phi g hg.continuous) (fderiv ℝ (Phi g hg.continuous) ((0, 0), 0))
      ((0, 0), 0) :=
    ((Phi_contDiff g hg).differentiable (by simp) _).hasFDerivAt
  have hi : HasFDerivAt (fun Y : C(UI, ℝ) => (((0 : Plane)), Y))
      (ContinuousLinearMap.inr ℝ Plane C(UI, ℝ)) 0 :=
    (ContinuousLinearMap.inr ℝ Plane C(UI, ℝ)).hasFDerivAt
  have hc := hd.comp (0 : C(UI, ℝ)) hi
  have heq : (Phi g hg.continuous ∘ Prod.mk ((0 : ℝ), (0 : ℝ))) = id := by
    funext Y; simp [Phi]
  rw [heq] at hc
  have := hc.unique (hasFDerivAt_id 0)
  rw [this]
  exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ C(UI, ℝ))

lemma flow_raw (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) :
    ∃ Y : Plane → C(UI, ℝ), Y 0 = 0 ∧ (∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ Y p) ∧
      (∀ᶠ p in 𝓝 (0 : Plane), ∀ s : UI, Y p s = p.1 - p.2 *
        ∫ r in (0:ℝ)..(s:ℝ), g (Y p (pr r), p.2 * (pr r : ℝ))) ∧
      (∀ᶠ p in 𝓝 (0 : Plane), ∀ t : UI, Y (p.1, p.2 * t) oneU = Y p t) := by
  obtain ⟨Y, hY0, hYs, hev, huniq⟩ := ift_smooth_nhds (Phi g hg.continuous) ((0, 0), 0)
    (Eventually.of_forall fun q => (Phi_contDiff g hg).contDiffAt) (Phi_inr g hg)
  simp only [Phi_zero] at hev huniq hY0 hYs
  have hE : ∀ᶠ p in 𝓝 (0 : Plane), ∀ s : UI, Y p s = p.1 - p.2 *
      ∫ r in (0:ℝ)..(s:ℝ), g (Y p (pr r), p.2 * (pr r : ℝ)) := by
    filter_upwards [hev] with p hp s
    have := congrArg (fun f : C(UI, ℝ) => f s) hp
    simp only [Phi_apply, ContinuousMap.zero_apply] at this
    linarith
  refine ⟨Y, hY0, hYs, hE, ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 huniq
  have hYc : ContinuousAt Y 0 := hYs.self_of_nhds.continuousAt
  have hsmall : ∀ᶠ p in 𝓝 (0 : Plane), ‖Y p‖ < ε := by
    have := hYc.eventually (Metric.ball_mem_nhds (Y 0) hε)
    filter_upwards [this] with p hp
    have hY0' : Y 0 = 0 := hY0
    rw [hY0'] at hp; simpa using hp
  filter_upwards [hE, hsmall, Metric.ball_mem_nhds (0 : Plane) hε] with p hp hpY hpb t
  rw [Metric.mem_ball, dist_zero_right] at hpb
  -- the reparametrized curve
  let Z : C(UI, ℝ) := ⟨fun s => Y p (pr (t * s)), by
    unfold pr; fun_prop⟩
  have hZ : Phi g hg.continuous ((p.1, p.2 * t), Z) = 0 := by
    ext s
    rw [Phi_apply]
    simp only [ContinuousMap.zero_apply]
    have hts0 : 0 ≤ (t:ℝ) * s := mul_nonneg t.2.1 s.2.1
    have hts1 : (t:ℝ) * s ≤ 1 := mul_le_one₀ t.2.2 s.2.1 s.2.2
    have e1 := hp (pr (t * s))
    rw [pr_val hts0 hts1] at e1
    have e2 : (t:ℝ) * ∫ r in (0:ℝ)..(s:ℝ), g (Z (pr r), p.2 * t * (pr r : ℝ)) =
        ∫ r in (0:ℝ)..(t * s : ℝ), g (Y p (pr r), p.2 * (pr r : ℝ)) := by
      have hm := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := (s:ℝ)) (c := (t:ℝ))
        (f := fun r => g (Y p (pr r), p.2 * (pr r : ℝ)))
      rw [mul_zero] at hm
      rw [← hm]
      congr 1
      apply intervalIntegral.integral_congr
      intro r hr
      rw [Set.uIcc_of_le s.2.1] at hr
      have hr0 : 0 ≤ r := hr.1
      have hr1 : r ≤ 1 := le_trans hr.2 s.2.2
      have htr0 : 0 ≤ (t:ℝ) * r := mul_nonneg t.2.1 hr0
      have htr1 : (t:ℝ) * r ≤ 1 := mul_le_one₀ t.2.2 hr0 hr1
      simp only [Z, ContinuousMap.coe_mk]
      rw [pr_val hr0 hr1, pr_val htr0 htr1, mul_assoc]
    rw [mul_assoc (p.2) (t:ℝ), e2]
    change (Y p) (pr (t * s)) - p.1 + p.2 * _ = 0
    rw [e1]
    ring
  have hq : dist (((p.1, p.2 * t), Z) : Plane × C(UI, ℝ)) ((0, 0), 0) < ε := by
    rw [dist_eq_norm]
    change ‖((p.1, p.2 * t), Z) - 0‖ < ε
    rw [sub_zero, Prod.norm_def]
    apply max_lt
    · apply lt_of_le_of_lt _ hpb
      rw [Prod.norm_def, Prod.norm_def]
      apply max_le_max le_rfl
      rw [norm_mul]
      have : ‖(t:ℝ)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg t.2.1]; exact t.2.2
      nlinarith [norm_nonneg p.2]
    · apply lt_of_le_of_lt _ hpY
      exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun s => (Y p).norm_coe_le_norm _
  have := (hball hq).1 (by rw [hZ])
  simp only at this
  rw [this]
  simp only [Z, ContinuousMap.coe_mk, oneU]
  congr 1
  apply Subtype.ext
  rw [pr_val] <;> simp [t.2.1, t.2.2]

lemma flow (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) :
    ∃ X : Plane → ℝ, (∀ᶠ p in 𝓝 0, ContDiffAt ℝ ∞ X p) ∧ (∀ᶠ w in 𝓝 (0:ℝ), X (w, 0) = w) ∧
      (∀ᶠ p in 𝓝 (0 : Plane), HasDerivAt (fun y => X (p.1, y)) (-g (X p, p.2)) p.2) := by
  obtain ⟨Y, hY0, hYs, hE, hS⟩ := flow_raw g hg
  set X : Plane → ℝ := fun p => Y p oneU with hXdef
  have hXs : ∀ᶠ p in 𝓝 (0 : Plane), ContDiffAt ℝ ∞ X p := by
    filter_upwards [hYs] with p hp
    exact ((ContinuousMap.evalCLM ℝ oneU).contDiff.contDiffAt).comp p hp
  have hone : ((oneU : UI) : ℝ) = 1 := rfl
  have hX0 : ∀ᶠ w in 𝓝 (0:ℝ), X (w, 0) = w := by
    have ht : Tendsto (fun w : ℝ => ((w, 0) : Plane)) (𝓝 0) (𝓝 0) := by
      exact (continuous_id.prodMk continuous_const).tendsto' (0:ℝ) (0 : Plane) rfl
    filter_upwards [ht.eventually hE] with w hw
    have := hw oneU
    simp only [zero_mul, sub_zero] at this
    exact this
  have hF : ∀ᶠ p in 𝓝 (0 : Plane), X p = p.1 - ∫ q in (0:ℝ)..p.2, g (X (p.1, q), q) := by
    filter_upwards [hE, hS] with p hp hs
    have e := hp oneU
    rw [hone] at e
    simp only [hXdef]
    rw [e]
    congr 1
    have hm := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (c := p.2)
      (f := fun q => g (Y (p.1, q) oneU, q))
    rw [mul_zero, mul_one] at hm
    rw [← hm]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    simp only
    rw [← hs (pr r), pr_val hr.1 hr.2]
  refine ⟨X, hXs, hX0, ?_⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hF.and hXs)
  filter_upwards [Metric.ball_mem_nhds (0 : Plane) hρ] with p0 hp0
  rw [Metric.mem_ball, dist_zero_right] at hp0
  set k : ℝ → ℝ := fun q => g (X (p0.1, q), q) with hk
  set S : Set ℝ := {q | ‖((p0.1, q) : Plane)‖ < ρ} with hSdef
  have hSo : IsOpen S :=
    isOpen_lt (continuous_norm.comp (continuous_const.prodMk continuous_id)) continuous_const
  have hSb : ∀ q ∈ S, X (p0.1, q) = p0.1 - (∫ q' in (0:ℝ)..q, g (X (p0.1, q'), q')) ∧
      ContDiffAt ℝ ∞ X (p0.1, q) := by
    intro q hq
    have := hball (y := (p0.1, q)) (by rw [dist_zero_right]; exact hq)
    exact this
  have hkc : ContinuousOn k S := by
    intro q hq
    apply ContinuousAt.continuousWithinAt
    have hXc : ContinuousAt X (p0.1, q) := (hSb q hq).2.continuousAt
    exact hg.continuous.continuousAt.comp
      ((hXc.comp (continuousAt_const.prodMk continuousAt_id)).prodMk continuousAt_id)
  have hp0S : p0.2 ∈ S := by
    show ‖((p0.1, p0.2) : Plane)‖ < ρ
    simpa using hp0
  have hseg : Set.uIcc 0 p0.2 ⊆ S := by
    intro q hq
    show ‖((p0.1, q) : Plane)‖ < ρ
    apply lt_of_le_of_lt _ hp0
    rw [Prod.norm_def, Prod.norm_def]
    apply max_le_max le_rfl
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact Set.abs_sub_left_of_mem_uIcc hq |>.trans_eq' (by simp) |>.trans (le_of_eq (by simp))
  have hint : IntervalIntegrable k MeasureTheory.volume 0 p0.2 :=
    (hkc.mono hseg).intervalIntegrable
  have hmeas := hkc.stronglyMeasurableAtFilter hSo p0.2 hp0S
    (μ := MeasureTheory.volume)
  have hftc := intervalIntegral.integral_hasDerivAt_right hint hmeas
    ((hkc p0.2 hp0S).continuousAt (hSo.mem_nhds hp0S))
  have hd := (hasDerivAt_const p0.2 p0.1).sub hftc
  rw [zero_sub] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [hSo.mem_nhds hp0S] with y hy
  exact (hSb y hy).1

end ODE

lemma clm_plane (L : Plane →L[ℝ] ℝ) (a b : ℝ) : L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  have : ((a, b) : Plane) = a • ((1:ℝ), (0:ℝ)) + b • ((0:ℝ), (1:ℝ)) := by
    ext <;> simp
  rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

lemma first_integral (g : Plane → ℝ) (hg : smooth g) :
    ∃ v : GermFun, smooth v ∧ v 0 = 0 ∧
      ∀ᶠ z in 𝓝 (0 : Plane), dx v z ≠ 0 ∧ dy v z = g z * dx v z := by
  obtain ⟨g', hg', hgeq⟩ := exists_global g hg
  obtain ⟨X, hXs, hX0, hXd⟩ := flow g' hg'
  let Φ2 : Plane × ℝ → ℝ := fun q => X (q.2, q.1.2) - q.1.1
  have hm : Continuous (fun q : Plane × ℝ => ((q.2, q.1.2) : Plane)) := by fun_prop
  have hm0 : Tendsto (fun q : Plane × ℝ => ((q.2, q.1.2) : Plane)) (𝓝 ((0, 0), 0)) (𝓝 0) :=
    hm.tendsto' _ _ rfl
  have hΦs : ∀ᶠ q in 𝓝 (((0, 0), 0) : Plane × ℝ), ContDiffAt ℝ ∞ Φ2 q := by
    filter_upwards [hm0.eventually hXs] with q hq
    exact (hq.comp q (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffAt).sub (contDiffAt_fst.comp q contDiffAt_fst)
  have hX00 : X (0, 0) = 0 := hX0.self_of_nhds
  have hinv : (fderiv ℝ Φ2 ((0, 0), 0) ∘L .inr ℝ Plane ℝ).IsInvertible := by
    have hd : HasFDerivAt Φ2 (fderiv ℝ Φ2 ((0, 0), 0)) ((0, 0), 0) :=
      (hΦs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hi : HasFDerivAt (Prod.mk ((0:ℝ), (0:ℝ))) (ContinuousLinearMap.inr ℝ Plane ℝ) 0 :=
      (ContinuousLinearMap.inr ℝ Plane ℝ).hasFDerivAt
    have hc := hd.comp (0 : ℝ) hi
    have heq : (Φ2 ∘ Prod.mk ((0:ℝ), (0:ℝ))) =ᶠ[𝓝 0] id := by
      filter_upwards [hX0] with w hw
      simp [Φ2, hw]
    have := hc.unique ((hasFDerivAt_id (0:ℝ)).congr_of_eventuallyEq heq)
    rw [this]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ ℝ)
  obtain ⟨V, hV0, hVs, hVe, -⟩ := ift_smooth_nhds Φ2 ((0, 0), 0) hΦs hinv
  have hΦu : Φ2 ((0, 0), 0) = 0 := by simp [Φ2, hX00]
  rw [hΦu] at hVe
  refine ⟨V, hVs, hV0, ?_⟩
  -- points p = (V z, z.2) are near 0
  have hVc : ContinuousAt V 0 := hVs.self_of_nhds.continuousAt
  have hp : Tendsto (fun z : Plane => ((V z, z.2) : Plane)) (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun z : Plane => ((V z, z.2) : Plane)) 0 :=
      hVc.prodMk continuous_snd.continuousAt
    have h2 := this.tendsto
    have h3 : ((V 0, (0:Plane).2) : Plane) = 0 := by
      rw [show V 0 = 0 from hV0]; rfl
    rwa [h3] at h2
  filter_upwards [hVs, hVe.eventually_nhds, hp.eventually hXs, hp.eventually hXd, hgeq, hVe]
    with z hVz hVez hXz hXdz hgz hVez0
  have hVez0' : X (V z, z.2) = z.1 := by
    have := hVez0; simp only [Φ2] at this; linarith
  set p : Plane := (V z, z.2)
  have hXdiff : HasFDerivAt X (fderiv ℝ X p) p :=
    (hXz.differentiableAt (by simp)).hasFDerivAt
  have hVdiff : HasFDerivAt V (fderiv ℝ V z) z :=
    (hVz.differentiableAt (by simp)).hasFDerivAt
  -- partial derivative in y
  have hline : HasFDerivAt (fun y : ℝ => ((p.1, y) : Plane))
      (ContinuousLinearMap.inr ℝ ℝ ℝ) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hXy : fderiv ℝ X p (0, 1) = -g' (X p, p.2) := by
    have h1 := (hXdiff.comp p.2 hline).hasDerivAt
    have h2 := hXdz
    have := h1.unique h2
    simpa using this
  rw [hVez0'] at hXy
  -- differentiate the identity
  have hcomp : HasFDerivAt (fun z' : Plane => X (V z', z'.2))
      ((fderiv ℝ X p).comp ((fderiv ℝ V z).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))) z := by
    have := hXdiff.comp z (hVdiff.prodMk (hasFDerivAt_snd (p := z)))
    exact this
  have hid : HasFDerivAt (fun z' : Plane => X (V z', z'.2)) (ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    apply (hasFDerivAt_fst (p := z)).congr_of_eventuallyEq
    filter_upwards [hVez] with z' hz'
    simp only [Φ2] at hz'; linarith
  have huq := hcomp.unique hid
  have e1 := congrArg (fun L => L (1, 0)) huq
  have e2 := congrArg (fun L => L (0, 1)) huq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst'] at e1 e2
  rw [clm_plane] at e1 e2
  have hgz' : g' z = g z := hgz
  have hgz'' : g' (z.1, z.2) = g z := hgz
  rw [hgz''] at hXy
  rw [hXy] at e1 e2
  unfold dx dy
  constructor
  · intro h0
    rw [h0] at e1
    simp at e1
  · have : fderiv ℝ V z (1, 0) * fderiv ℝ X p (1, 0) = 1 := by linarith
    have h3 : fderiv ℝ V z (0, 1) * fderiv ℝ X p (1, 0) = g z := by linarith
    calc fderiv ℝ V z (0, 1) = fderiv ℝ V z (0, 1) * (fderiv ℝ V z (1, 0) * fderiv ℝ X p (1, 0)) := by
          rw [this, mul_one]
      _ = g z * fderiv ℝ V z (1, 0) := by rw [← h3]; ring


def lineC : Plane →L[ℝ] C(UI, Plane) :=
  LinearMap.mkContinuous
    { toFun := fun w => ⟨fun r => ((r:ℝ) * w.1, w.2), by fun_prop⟩
      map_add' := fun a b => by ext s <;> simp [mul_add]
      map_smul' := fun c a => by ext s <;> simp; ring } 1 (by
      intro w
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
      intro s
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      rw [Prod.norm_def, Prod.norm_def]
      apply max_le_max _ le_rfl
      rw [norm_mul]
      have : ‖(s:ℝ)‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg s.2.1]; exact s.2.2
      nlinarith [norm_nonneg w.1])

lemma lineC_apply (w : Plane) (r : UI) : lineC w r = ((r:ℝ) * w.1, w.2) := by
  simp [lineC]

lemma hadamard1 (f : GermFun) (hf : smooth f) (h0 : ∀ᶠ t in 𝓝 (0:ℝ), f (0, t) = 0) :
    ∃ c : GermFun, smooth c ∧ ∀ᶠ z in 𝓝 (0 : Plane), f z = z.1 * c z := by
  obtain ⟨h', hh', hheq⟩ := exists_global (dx f) hf.dx
  let c : GermFun := fun w => Jop (compC ⟨h', hh'.continuous⟩ (lineC w)) oneU
  have hc : ContDiff ℝ ∞ c :=
    (ContinuousMap.evalCLM (α := UI) (M := ℝ) ℝ oneU).contDiff.comp
      ((Jop.contDiff).comp ((contDiff_compC h' hh').comp lineC.contDiff))
  have hcv : ∀ w : Plane, c w = ∫ r in (0:ℝ)..1, h' (r * w.1, w.2) := by
    intro w
    simp only [c]
    rw [Jop_apply, show ((oneU : UI) : ℝ) = 1 from rfl]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le zero_le_one] at hr
    simp only [compC_apply, ContinuousMap.coe_mk, lineC_apply]
    have : ((Set.projIcc 0 1 zero_le_one r : UI) : ℝ) = r := by
      simp [Set.projIcc_of_mem _ ⟨hr.1, hr.2⟩]
    rw [this]
  refine ⟨c, Eventually.of_forall fun _ => hc.contDiffAt, ?_⟩
  -- a ball where everything holds
  have ht0 : Tendsto (fun z : Plane => z.2) (𝓝 0) (𝓝 0) := continuous_snd.tendsto' _ _ rfl
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1
    ((hf.and hheq).and (ht0.eventually h0))
  filter_upwards [Metric.ball_mem_nhds (0 : Plane) hρ] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hseg : ∀ q ∈ Set.uIcc 0 z.1, dist ((q, z.2) : Plane) 0 < ρ := by
    intro q hq
    rw [dist_zero_right]
    apply lt_of_le_of_lt _ hz
    rw [Prod.norm_def, Prod.norm_def]
    apply max_le_max _ le_rfl
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    rcases le_total 0 z.1 with h | h
    · rw [Set.uIcc_of_le h] at hq
      rw [abs_of_nonneg hq.1, abs_of_nonneg h]; exact hq.2
    · rw [Set.uIcc_of_ge h] at hq
      rw [abs_of_nonpos hq.2, abs_of_nonpos h]; linarith [hq.1]
  have hderiv : ∀ q ∈ Set.uIcc 0 z.1, HasDerivAt (fun q' => f (q', z.2)) (h' (q, z.2)) q := by
    intro q hq
    have hb := hball (hseg q hq)
    have hfd : HasFDerivAt f (fderiv ℝ f (q, z.2)) (q, z.2) :=
      (hb.1.1.differentiableAt (by simp)).hasFDerivAt
    have hl : HasFDerivAt (fun q' : ℝ => ((q', z.2) : Plane))
        (ContinuousLinearMap.inl ℝ ℝ ℝ) q :=
      (hasFDerivAt_id q).prodMk (hasFDerivAt_const _ _)
    have := (hfd.comp q hl).hasDerivAt
    rw [hb.1.2]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at this
    exact this
  have hcont : ContinuousOn (fun q => h' (q, z.2)) (Set.uIcc 0 z.1) :=
    (hh'.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable)
  have hz0 : f (0, z.2) = 0 := (hball (hseg 0 Set.left_mem_uIcc)).2
  rw [hz0, sub_zero] at hftc
  rw [← hftc, hcv]
  have hm := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (c := z.1)
    (f := fun q => h' (q, z.2))
  rw [mul_zero, mul_one] at hm
  rw [← hm]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  simp only
  ring_nf

def sw : Plane ≃L[ℝ] Plane := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ

lemma sw_apply (z : Plane) : sw z = z.swap := rfl

lemma smooth_sw {f : GermFun} (hf : smooth f) : smooth (fun z => f z.swap) := by
  have ht : Tendsto (fun z : Plane => z.swap) (𝓝 0) (𝓝 0) :=
    continuous_swap.tendsto' _ _ rfl
  filter_upwards [ht.eventually hf] with z hz
  exact hz.comp z (sw.contDiff.contDiffAt)

lemma dx_sw (f : GermFun) (z : Plane) : dx (fun w => f w.swap) z = dy f z.swap := by
  have := sw.comp_right_fderiv (f := f) (x := z)
  unfold dx dy
  change fderiv ℝ (f ∘ sw) z (1, 0) = _
  rw [this]; rfl

lemma dy_sw (f : GermFun) (z : Plane) : dy (fun w => f w.swap) z = dx f z.swap := by
  have := sw.comp_right_fderiv (f := f) (x := z)
  unfold dx dy
  change fderiv ℝ (f ∘ sw) z (0, 1) = _
  rw [this]; rfl

lemma hadamard_x (a b : GermFun) (ha : smooth a) (hb : smooth b) (ha0 : a 0 = 0)
    (hda : dx a 0 ≠ 0) (hz : ∀ᶠ z in 𝓝 (0 : Plane), a z = 0 → b z = 0) :
    ∃ c : GermFun, smooth c ∧ ∀ᶠ z in 𝓝 (0 : Plane), b z = a z * c z := by
  let Φ : Plane × ℝ → ℝ := fun q => a (q.2, q.1.2) - q.1.1
  have hm : Continuous (fun q : Plane × ℝ => ((q.2, q.1.2) : Plane)) := by fun_prop
  have hm0 : Tendsto (fun q : Plane × ℝ => ((q.2, q.1.2) : Plane)) (𝓝 ((0, 0), 0)) (𝓝 0) :=
    hm.tendsto' _ _ rfl
  have hΦs : ∀ᶠ q in 𝓝 (((0, 0), 0) : Plane × ℝ), ContDiffAt ℝ ∞ Φ q := by
    filter_upwards [hm0.eventually ha] with q hq
    exact (hq.comp q (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst)).contDiffAt).sub
      (contDiffAt_fst.comp q contDiffAt_fst)
  have hinv : (fderiv ℝ Φ ((0, 0), 0) ∘L .inr ℝ Plane ℝ).IsInvertible := by
    have hd : HasFDerivAt Φ (fderiv ℝ Φ ((0, 0), 0)) ((0, 0), 0) :=
      (hΦs.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hi : HasFDerivAt (Prod.mk ((0:ℝ), (0:ℝ))) (ContinuousLinearMap.inr ℝ Plane ℝ) 0 :=
      (ContinuousLinearMap.inr ℝ Plane ℝ).hasFDerivAt
    have hc := hd.comp (0 : ℝ) hi
    have hfa : HasFDerivAt a (fderiv ℝ a 0) ((0:ℝ), (0:ℝ)) :=
      (ha.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have hline : HasFDerivAt (fun x : ℝ => ((x, (0:ℝ)) : Plane))
        (ContinuousLinearMap.inl ℝ ℝ ℝ) (0:ℝ) :=
      (hasFDerivAt_id (0:ℝ)).prodMk (hasFDerivAt_const _ _)
    have h2 := (HasFDerivAt.comp (g := a) (f := fun x : ℝ => ((x, (0:ℝ)) : Plane)) (0:ℝ) hfa hline).sub_const (0:ℝ)
    have heq : (Φ ∘ Prod.mk ((0:ℝ), (0:ℝ))) = fun x => a (x, 0) - 0 := by
      funext x; simp [Φ]
    rw [heq] at hc
    have := hc.unique h2
    rw [this]
    let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (dx a 0) hda)
    refine ⟨e, ?_⟩
    ext
    simp [e, dx]
  obtain ⟨X, hX0, hXs, hXe, hXu⟩ := ift_smooth_nhds Φ ((0, 0), 0) hΦs hinv
  have hΦu : Φ ((0, 0), 0) = 0 := by simp [Φ]; exact ha0
  rw [hΦu] at hXe hXu
  have hX0' : X 0 = 0 := hX0
  have hXc : ContinuousAt X 0 := hXs.self_of_nhds.continuousAt
  -- the map p ↦ (X p, p.2)
  have hp : Tendsto (fun p : Plane => ((X p, p.2) : Plane)) (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun p : Plane => ((X p, p.2) : Plane)) 0 :=
      hXc.prodMk continuous_snd.continuousAt
    have h2 := this.tendsto
    have h3 : ((X 0, (0:Plane).2) : Plane) = 0 := by rw [hX0']; rfl
    rwa [h3] at h2
  let f : GermFun := fun p => b (X p, p.2)
  have hf : smooth f := by
    filter_upwards [hXs, hp.eventually hb] with p hXp hbp
    exact hbp.comp p (hXp.prodMk contDiffAt_snd)
  have hline0 : Tendsto (fun t : ℝ => ((0, t) : Plane)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto' _ _ rfl
  have hf0 : ∀ᶠ t in 𝓝 (0:ℝ), f (0, t) = 0 := by
    filter_upwards [hline0.eventually (hp.eventually hz), hline0.eventually hXe] with t h1 h2
    apply h1
    simpa [Φ] using h2
  obtain ⟨c, hc, hfc⟩ := hadamard1 f hf hf0
  have hq : Tendsto (fun z : Plane => ((a z, z.2) : Plane)) (𝓝 0) (𝓝 0) := by
    have : ContinuousAt (fun z : Plane => ((a z, z.2) : Plane)) 0 :=
      ha.self_of_nhds.continuousAt.prodMk continuous_snd.continuousAt
    have h2 := this.tendsto
    have h3 : ((a 0, (0:Plane).2) : Plane) = 0 := by rw [ha0]; rfl
    rwa [h3] at h2
  have hq2 : Tendsto (fun z : Plane => (((a z, z.2), z.1) : Plane × ℝ)) (𝓝 0)
      (𝓝 ((0, 0), 0)) := by
    have := hq.prodMk_nhds (continuous_fst.tendsto' (0:Plane) (0:ℝ) rfl)
    exact this
  refine ⟨fun z => c (a z, z.2), ?_, ?_⟩
  · filter_upwards [ha, hq.eventually hc] with z haz hcz
    exact hcz.comp z (haz.prodMk contDiffAt_snd)
  · filter_upwards [hq2.eventually hXu, hq.eventually hfc] with z h1 h2
    have hXz : X (a z, z.2) = z.1 := h1.1 (by simp [Φ])
    have := h2
    simp only [f, hXz] at this
    simpa using this

lemma dx_or_dy {a : GermFun} (h : fderiv ℝ a 0 ≠ 0) : dx a 0 ≠ 0 ∨ dy a 0 ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply h
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨x, y⟩ := w
  rw [clm_plane]
  simp only [dx, dy] at hc
  rw [hc.1, hc.2]; simp

lemma tendsto_swap0 : Tendsto (fun z : Plane => z.swap) (𝓝 0) (𝓝 0) :=
  continuous_swap.tendsto' _ _ rfl

lemma hadamard (a b : GermFun) (ha : smooth a) (hb : smooth b) (ha0 : a 0 = 0)
    (hda : fderiv ℝ a 0 ≠ 0) (hz : ∀ᶠ z in 𝓝 (0 : Plane), a z = 0 → b z = 0) :
    ∃ c : GermFun, smooth c ∧ ∀ᶠ z in 𝓝 (0 : Plane), b z = a z * c z := by
  rcases dx_or_dy hda with h | h
  · exact hadamard_x a b ha hb ha0 h hz
  · obtain ⟨c, hc, hbc⟩ := hadamard_x (fun z => a z.swap) (fun z => b z.swap) (smooth_sw ha)
      (smooth_sw hb) ha0 (by rw [dx_sw]; exact h) (tendsto_swap0.eventually hz)
    refine ⟨fun z => c z.swap, smooth_sw hc, ?_⟩
    filter_upwards [tendsto_swap0.eventually hbc] with z hz
    simpa using hz

lemma smooth_A {φ : GermFun} (hφ : smooth φ) : smooth (A φ) :=
  hφ.dx.mono fun _ hz => hz.neg

lemma smooth_B {φ : GermFun} (hφ : smooth φ) : smooth (B φ) :=
  hφ.dy.mono fun _ hz => contDiffAt_fst.sub hz

lemma gen_of {φ u v : GermFun} (hφ : smooth φ) (hu : smooth u) (hv : smooth v)
    (hu0 : u 0 = 0) (hv0 : v 0 = 0)
    (h : ∀ᶠ z in 𝓝 (0 : Plane), A φ z = u z * dx v z ∧ B φ z = u z * dy v z) :
    Generates φ :=
  ⟨u, v, hu, hv, hu0, hv0, (jac_eq_one hφ hu hv h).and h⟩

lemma crit_to_gen {φ : GermFun} (hφ : smooth φ) (h : Criterion φ) : Generates φ := by
  obtain ⟨hA0, hB0, hT | hT⟩ := h
  · obtain ⟨c, hc, hbc⟩ := hadamard _ _ (smooth_A hφ) (smooth_B hφ) hA0 hT.1 hT.2
    obtain ⟨v, hv, hv0, hvd⟩ := first_integral c hc
    refine gen_of (u := fun z => A φ z / dx v z) (v := v) hφ ?_ hv (by simp [hA0]) hv0 ?_
    · filter_upwards [smooth_A hφ, hv, hvd] with z h1 h2 h3
      exact h1.div (cdx h2) h3.1
    · filter_upwards [hbc, hvd] with z h1 h2
      constructor
      · rw [div_mul_cancel₀ _ h2.1]
      · rw [h1, h2.2]; field_simp [h2.1]
  · obtain ⟨c, hc, hbc⟩ := hadamard _ _ (smooth_B hφ) (smooth_A hφ) hB0 hT.1 hT.2
    obtain ⟨v', hv', hv0', hvd'⟩ := first_integral (fun z => c z.swap) (smooth_sw hc)
    have hvd := tendsto_swap0.eventually hvd'
    refine gen_of (u := fun z => B φ z / dy (fun w => v' w.swap) z)
      (v := fun w => v' w.swap) hφ ?_ (smooth_sw hv') (by simp [hB0]) (by simpa using hv0') ?_
    · filter_upwards [smooth_B hφ, smooth_sw hv', hvd] with z h1 h2 h3
      refine h1.div (cdy h2) ?_
      rw [dy_sw]; exact h3.1
    · filter_upwards [hbc, hvd] with z h1 h2
      rw [dx_sw, dy_sw]
      simp only [Prod.swap_swap] at h2
      constructor
      · rw [h1, h2.2]; field_simp [h2.1]
      · rw [div_mul_cancel₀ _ h2.1]

end
end OMA.S_mo_486656

theorem OMA.solution : type_of% @OMA.S_mo_486656.main := by
  intro φ hφ
  exact ⟨OMA.S_mo_486656.gen_to_crit, OMA.S_mo_486656.crit_to_gen hφ⟩
