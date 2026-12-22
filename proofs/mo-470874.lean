import OMAStatements.S_mo_470874

open MeasureTheory Set Filter Metric Complex InnerProductSpace
open scoped Topology ComplexConjugate
open OMA.S_mo_470874

namespace Green470874

private def layer (Ω : Set ℂ) (r : ℝ) := Ω ∩ {y | depth Ω y ≤ r}
private noncomputable def mass (Ω : Set ℂ) (G : ℂ → ℂ → ℝ) (r : ℝ) (x : ℂ) :=
  ∫ y in layer Ω r, G x y

private lemma depth_c (Ω : Set ℂ) : Continuous (depth Ω) := continuous_infDist_pt _
private lemma layer_m {Ω : Set ℂ} (ho : IsOpen Ω) (r : ℝ) : MeasurableSet (layer Ω r) :=
  ho.measurableSet.inter (isClosed_le (depth_c Ω) continuous_const).measurableSet

private lemma ball_core {Ω : Set ℂ} {x : ℂ} {r : ℝ} (hr : 0<r) (hx : 2*r<depth Ω x) :
    closedBall x |r| ⊆ Ω ∧ ∀ y ∈ layer Ω r, closedBall x |r| ⊆ Ω \ {y} := by
  have sub : closedBall x |r| ⊆ Ω :=
    (closedBall_subset_ball (show |r| < depth Ω x by rw [abs_of_pos hr]; linarith)).trans ball_infDist_compl_subset
  refine ⟨sub,fun y hy w hw => ⟨sub hw,?_⟩⟩
  intro he
  have eq : w=y := he
  subst w
  have hd := infDist_le_infDist_add_dist (s := Ωᶜ) (x := x) (y := y)
  have hy' : depth Ω y ≤ r := hy.2
  have hdist := Metric.mem_closedBall.mp hw
  rw [dist_comm,abs_of_pos hr] at hdist
  change depth Ω x ≤ depth Ω y + dist x y at hd
  linarith

private lemma circle_sq (x : ℂ) (r : ℝ) :
    Real.circleAverage (fun w : ℂ => ‖w‖^2) x r = ‖x‖^2+r^2 := by
  let H := fun w : ℂ => (((2:ℂ)*w*conj x) + (r^2-‖x‖^2:ℝ)).re
  have hh : HarmonicOnNhd H (closedBall x |r|) := by
    intro z _
    apply AnalyticAt.harmonicAt_re
    fun_prop
  calc Real.circleAverage (fun w : ℂ => ‖w‖^2) x r = Real.circleAverage H x r := by
        apply Real.circleAverage_congr_sphere
        intro w hw
        have hd : ‖w-x‖=|r| := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hw
        have eq := Complex.normSq_sub w x
        simp only [Complex.normSq_eq_norm_sq,hd,sq_abs] at eq
        dsimp only [H]; rw [mul_assoc,add_re,ofReal_re]; norm_num [mul_re] at *; linarith
    _ = H x := hh.circleAverage_eq
    _ = _ := by dsimp only [H]; rw [mul_assoc,mul_conj,add_re,ofReal_re,mul_re,ofReal_im,ofReal_re,Complex.normSq_eq_norm_sq]; norm_num; ring

private lemma mass_le {Ω : Set ℂ} {G : ℂ → ℂ → ℝ} {C : ℝ}
    (g : IsGreen Ω G) (hT : ∀ x ∈ Ω, IntegrableOn (G x) Ω ∧ (∫ y in Ω, G x y) ≤ C*Real.sqrt (depth Ω x))
    (r : ℝ) {x : ℂ} (hx : x∈Ω) : mass Ω G r x ≤ C*Real.sqrt (depth Ω x) := by
  apply le_trans _ (hT x hx).2
  exact setIntegral_mono_set (hT x hx).1 (.of_forall (g.nonneg x)) (ae_of_all _ (fun _ h => h.1))

private lemma circle_mass {Ω : Set ℂ} {G : ℂ → ℂ → ℝ} {C M r : ℝ} (ho : IsOpen Ω)
    (g : IsGreen Ω G) (hT : ∀ x ∈ Ω, IntegrableOn (G x) Ω ∧ (∫ y in Ω, G x y) ≤ C*Real.sqrt (depth Ω x))
    (hM : ∀ x ∈ Ω, C*Real.sqrt (depth Ω x) ≤ M)
    {x : ℂ} (hr : 0<r) (hx : 2*r<depth Ω x) :
    CircleIntegrable (mass Ω G r) x r ∧ Real.circleAverage (mass Ω G r) x r = mass Ω G r x := by
  let s := layer Ω r
  let m := (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))
  let v := (volume : Measure ℂ).restrict s
  let F := fun (t : ℝ) (y : ℂ) => G (circleMap x r t) y
  have core := ball_core hr hx
  have inΩ (t : ℝ) : circleMap x r t ∈ Ω := core.1 (sphere_subset_closedBall (circleMap_mem_sphere' x r t))
  have mF : Measurable F.uncurry := g.measurable_kernel.comp ((continuous_circleMap _ _).measurable.comp measurable_fst |>.prodMk measurable_snd)
  have hi : Integrable F.uncurry (m.prod v) := by
    apply (integrable_prod_iff mF.aestronglyMeasurable).2
    refine ⟨.of_forall (fun t => (hT _ (inΩ t)).1.mono_set inter_subset_left),?_⟩
    apply (integrable_const M).mono' (mF.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
    filter_upwards with t
    simp only [F,Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (g.nonneg _ _)]
    rw [abs_of_nonneg (integral_nonneg (g.nonneg _))]
    exact (mass_le g hT r (inΩ t)).trans (hM _ (inΩ t))
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mpr hi.integral_prod_left
  · rw [Real.circleAverage_def,intervalIntegral.integral_of_le Real.two_pi_pos.le]
    change (2*Real.pi)⁻¹ • (∫ t, ∫ y, F t y ∂v ∂m) = ∫ y, G x y ∂v
    rw [integral_integral_swap hi,← integral_smul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℂ)) (layer_m ho r)] with y hy
    have H := ((g.harmonic y hy.1).mono (core.2 y hy)).circleAverage_eq
    simpa [Real.circleAverage_def,intervalIntegral.integral_of_le Real.two_pi_pos.le,F,m] using H


private lemma uniform_layer {Ω : Set ℂ} {G : ℂ → ℂ → ℝ} {C : ℝ} (ho : IsOpen Ω)
    (hΩ : Bornology.IsBounded Ω) (g : IsGreen Ω G) (hC : 0<C)
    (hT : ∀ x ∈ Ω, IntegrableOn (G x) Ω ∧ (∫ y in Ω, G x y) ≤ C*Real.sqrt (depth Ω x))
    {r : ℝ} (hr : 0<r) {x : ℂ} (hx : x∈Ω) :
    mass Ω G r x ≤ C*Real.sqrt (2*r) := by
  obtain ⟨L,hL,Lsub⟩ := hΩ.subset_ball_lt 0 (0:ℂ)
  have bound (y : ℂ) (hy : y∈Ω) : ‖y‖≤L := by simpa using (Metric.mem_ball.mp (Lsub hy)).le
  have out : (L:ℂ)∈Ωᶜ := by
    intro h
    have HH := Metric.mem_ball.mp (Lsub h)
    simpa [abs_of_pos hL] using HH
  have hM (y : ℂ) (hy : y∈Ω) : C*Real.sqrt (depth Ω y) ≤ C*Real.sqrt (2*L) := by
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt _) hC.le
    calc depth Ω y ≤ dist y (L:ℂ) := infDist_le_dist_of_mem out
       _ ≤ ‖y‖+‖(L:ℂ)‖ := by simpa [dist_eq_norm] using norm_sub_le y (L:ℂ)
       _ ≤ 2*L := by simp [abs_of_pos hL]; linarith [bound y hy]
  let U := mass Ω G r
  let A := C*Real.sqrt (2*r)
  have approx (δ : ℝ) (hδ : 0<δ) : U x ≤ A+δ*L^2 := by
    let V := fun w : ℂ => U w + δ*‖w‖^2
    let S := sSup (V '' Ω)
    have hV (w : ℂ) (hw : w∈Ω) : V w ≤ C*Real.sqrt (2*L)+δ*L^2 :=
      add_le_add ((mass_le g hT r hw).trans (hM w hw))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) (bound w hw) 2) hδ.le)
    have hs : BddAbove (V '' Ω) := ⟨_,by rintro _ ⟨w,hw,rfl⟩; exact hV w hw⟩
    have hsup (w : ℂ) (hw : w∈Ω) : V w ≤ S := le_csSup hs ⟨w,hw,rfl⟩
    have H : S ≤ max (A+δ*L^2) (S-δ*r^2) := by
      apply csSup_le ((show Ω.Nonempty from ⟨x,hx⟩).image V)
      rintro _ ⟨w,hw,rfl⟩
      by_cases hd : depth Ω w ≤ 2*r
      · apply le_trans _ (le_max_left _ _)
        exact add_le_add ((mass_le g hT r hw).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) hC.le))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) (bound w hw) 2) hδ.le)
      · obtain ⟨hU,havg⟩ := circle_mass ho g hT hM hr (lt_of_not_ge hd)
        have hq : CircleIntegrable (fun z : ℂ => δ • ‖z‖^2) w r := (by fun_prop : Continuous (fun z : ℂ => δ • ‖z‖^2)).continuousOn.circleIntegrable'
        have hbound := Real.circleAverage_mono_on_of_le_circle (a := S) (hU.add hq)
          (fun y hy => hsup y ((ball_core hr (lt_of_not_ge hd)).1 (sphere_subset_closedBall hy)))
        change Real.circleAverage (fun z : ℂ => mass Ω G r z+δ • ‖z‖^2) w r ≤ S at hbound
        rw [Real.circleAverage_fun_add hU hq,Real.circleAverage_fun_smul,circle_sq,havg,smul_eq_mul] at hbound
        apply le_trans _ (le_max_right _ _)
        dsimp only [V,U] at *
        linarith
    have HL : S ≤ A+δ*L^2 := (le_max_iff.mp H).resolve_right (by nlinarith [mul_pos hδ (sq_pos_of_pos hr)])
    have HH := (hsup x hx).trans HL
    dsimp [V] at HH
    linarith [mul_nonneg hδ.le (sq_nonneg ‖x‖)]
  by_contra! bad
  have HH := approx ((U x-A)/(2*L^2)) (div_pos (sub_pos.mpr bad) (by positivity))
  have eq : ((U x-A)/(2*L^2))*L^2 = (U x-A)/2 := by field_simp [hL.ne']
  rw [eq] at HH
  change A<U x at bad
  linarith


private lemma estimate {Ω : Set ℂ} {G : ℂ → ℂ → ℝ} {C β : ℝ} (ho : IsOpen Ω)
    (hΩ : Bornology.IsBounded Ω) (g : IsGreen Ω G) (hC : 0<C) (hb : 0<β) (hb' : β<1/2)
    (hT : ∀ x ∈ Ω, IntegrableOn (G x) Ω ∧ (∫ y in Ω, G x y) ≤ C*Real.sqrt (depth Ω x))
    {x : ℂ} (hx : x∈Ω) :
    IntegrableOn (fun y => (depth Ω y)^(-β) * G x y) Ω ∧
    weighted Ω G β x ≤ C*(1+Real.sqrt 2*(2*β)/(1-2*β))*(depth Ω x)^(1/2-β) := by
  have co : Ωᶜ.Nonempty := by
    obtain ⟨L,hL,hsub⟩ := hΩ.subset_ball_lt 0 (0:ℂ)
    refine ⟨(L:ℂ),fun h => ?_⟩
    have := Metric.mem_ball.mp (hsub h)
    simpa [abs_of_pos hL] using this
  have pos (y : ℂ) (hy : y∈Ω) : 0<depth Ω y :=
    (ho.isClosed_compl.notMem_iff_infDist_pos co).1 (by simpa)
  let W := fun y => (depth Ω y)^(-β)
  let d := depth Ω x
  let a := d^(-β)
  let k := -(1/(2*β))
  let m := (volume : Measure ℝ).restrict (Ioi 0)
  let v := (volume : Measure ℂ).restrict Ω
  let F := fun (t : ℝ) (y : ℂ) => if t≤W y then G x y else 0
  let J := fun t => ∫ y, F t y ∂v
  have hd : 0<d := pos x hx
  have ha : 0<a := Real.rpow_pos_of_pos hd _
  have hk : k < -1 := by
    dsimp [k]; have H : 1 < 1/(2*β) := (lt_div_iff₀ (by positivity)).2 (by linarith)
    linarith
  have hW : Measurable W := (depth_c Ω).measurable.pow_const _
  have mG : Measurable (G x) := g.measurable_kernel.comp (measurable_const.prodMk measurable_id)
  have mF : Measurable F.uncurry := by
    dsimp [F,Function.uncurry]
    exact (mG.comp measurable_snd).ite (measurableSet_le measurable_fst (hW.comp measurable_snd)) measurable_const
  have pF (t : ℝ) (y : ℂ) : 0≤F t y := by dsimp [F]; split <;> first | exact g.nonneg _ _ | rfl
  have lF (t : ℝ) (y : ℂ) : F t y ≤ G x y := by dsimp [F]; split <;> first | rfl | exact g.nonneg _ _
  have iF (t : ℝ) : Integrable (F t) v := by
    apply (hT x hx).1.mono' ((mF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    filter_upwards with y
    simpa [Real.norm_eq_abs,abs_of_nonneg (pF t y),abs_of_nonneg (g.nonneg x y)] using lF t y
  have hJ : Measurable J := (mF.stronglyMeasurable.integral_prod_right' (ν := v)).measurable
  have pJ (t : ℝ) : 0≤J t := integral_nonneg (pF _)
  have bJ (t : ℝ) : J t ≤ C*Real.sqrt d :=
    (integral_mono (iF t) (hT x hx).1 (lF t)).trans (hT x hx).2
  have tail (t : ℝ) (ht : 0<t) : J t ≤ (C*Real.sqrt 2)*t^k := by
    let r := t^(-(1/β))
    have hr : 0<r := Real.rpow_pos_of_pos ht _
    have hle (y : ℂ) (hy : y∈Ω) (hty : t≤W y) : depth Ω y ≤ r := by
      have hh := Real.rpow_le_rpow_of_nonpos ht hty (show -(1/β)≤0 from neg_nonpos.mpr (by positivity))
      dsimp only [W] at hh
      rw [← Real.rpow_mul (pos y hy).le,show -β * -(1/β) = 1 by field_simp,Real.rpow_one] at hh
      exact hh
    have hFle : J t ≤ mass Ω G r x := by
      have mS : MeasurableSet {y | t≤W y} := measurableSet_le measurable_const hW
      change (∫ y in Ω, {y | t≤W y}.indicator (G x) y) ≤ _
      rw [integral_indicator mS,Measure.restrict_restrict mS]
      apply setIntegral_mono_set ((hT x hx).1.mono_set inter_subset_left) (.of_forall (g.nonneg x))
      exact .of_forall fun y hy => ⟨hy.2,hle y hy.2 hy.1⟩
    refine hFle.trans ((uniform_layer ho hΩ g hC hT hr hx).trans_eq ?_)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),show Real.sqrt r=t^(-(1/β)*(1/2)) by dsimp only [r]; rw [Real.sqrt_eq_rpow,← Real.rpow_mul ht.le]]
    dsimp only [k]
    rw [show -(1/β)*(1/2:ℝ) = -(1/(2*β)) by ring]
    ring
  have iA : IntegrableOn J (Ioc 0 a) := by
    apply (integrableOn_const (C := C*Real.sqrt d) (by simp)).mono' hJ.aestronglyMeasurable
    exact .of_forall fun t => by simpa [Real.norm_eq_abs,abs_of_nonneg (pJ t)] using bJ t
  have iK : IntegrableOn (fun t : ℝ => (C*Real.sqrt 2)*t^k) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt hk ha).const_mul _
  have iB : IntegrableOn J (Ioi a) := by
    apply iK.mono' hJ.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi] with t ht
    simpa [Real.norm_eq_abs,abs_of_nonneg (pJ t)] using tail t (ha.trans ht)
  have iJ : Integrable J m := by
    change IntegrableOn J (Ioi 0); rw [← Ioc_union_Ioi_eq_Ioi ha.le]; exact iA.union iB
  have prodI : Integrable F.uncurry (m.prod v) := by
    apply (integrable_prod_iff mF.aestronglyMeasurable).2
    refine ⟨.of_forall iF,?_⟩
    simpa only [Function.uncurry,Real.norm_eq_abs,abs_of_nonneg (pF _ _)] using iJ
  have inner (y : ℂ) : (∫ t, F t y ∂m) = W y * G x y := by
    have he : (fun t => F t y) = (Iic (W y)).indicator (fun _ : ℝ => G x y) := by
      funext t; simp [F,Set.indicator,Set.mem_Iic]
    rw [he,integral_indicator measurableSet_Iic]
    dsimp only [m]
    rw [Measure.restrict_restrict measurableSet_Iic,inter_comm]
    change (∫ _ in Ioc 0 (W y), G x y) = _
    have hWy : 0≤W y := Real.rpow_nonneg infDist_nonneg _
    rw [setIntegral_const,Real.volume_real_Ioc_of_le (a := 0) (b := W y) hWy,sub_zero,smul_eq_mul]
  refine ⟨?_,?_⟩
  · change Integrable (fun y => W y * G x y) v
    simpa only [Function.uncurry,inner] using prodI.integral_prod_right
  · have swap := integral_integral_swap prodI
    simp only [inner] at swap
    change (∫ y, W y * G x y ∂v) ≤ _
    rw [← swap]
    change (∫ t in Ioi 0, J t) ≤ _
    rw [← Ioc_union_Ioi_eq_Ioi ha.le,setIntegral_union (s := Ioc 0 a) (t := Ioi a) (Set.disjoint_left.2 (fun _ hp hq => (not_lt_of_ge hp.2) hq))
      measurableSet_Ioi iA iB]
    have bA : (∫ t in Ioc 0 a, J t) ≤ a*(C*Real.sqrt d) := by
      calc _ ≤ ∫ _ in Ioc 0 a, C*Real.sqrt d := integral_mono iA (integrableOn_const (by simp)) bJ
           _ = _ := by rw [setIntegral_const,Real.volume_real_Ioc_of_le ha.le,sub_zero,smul_eq_mul]
    have bB : (∫ t in Ioi a, J t) ≤ (C*Real.sqrt 2)*(-a^(k+1)/(k+1)) := by
      rw [← integral_Ioi_rpow_of_lt hk ha,← integral_const_mul]
      apply integral_mono_ae iB iK
      filter_upwards [ae_restrict_mem (μ := (volume:Measure ℝ)) measurableSet_Ioi] with t ht
      exact tail t (ha.trans ht)
    apply (add_le_add bA bB).trans_eq
    have e₁ : a*Real.sqrt d=d^(1/2-β) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_add hd]; congr 1; ring
    have e₂ : a^(k+1)=d^(1/2-β) := by
      dsimp [a,k]; rw [← Real.rpow_mul hd.le]; congr 1; field_simp; ring
    change _ = C * _ * d^_
    rw [e₂,show a*(C*Real.sqrt d)=C*(a*Real.sqrt d) by ring,e₁]
    have hk' : k+1 = -(1-2*β)/(2*β) := by dsimp [k]; field_simp; ring
    rw [hk',div_div_eq_mul_div,div_neg,neg_mul]
    ring

end Green470874

theorem OMA.solution : type_of% @OMA.S_mo_470874.main := by
  intro Ω G C β ho hΩ _ g hC hb hb' hT
  have H := fun {x : ℂ} (hx : x∈Ω) => Green470874.estimate ho hΩ g hC hb hb' hT hx
  refine ⟨fun _ hx => H hx,?_⟩
  intro b hbΩ
  have db : depth Ω b = 0 := infDist_zero_of_mem (s := Ωᶜ) ((ho.frontier_eq ▸ hbΩ : b∈closure Ω \ Ω).2)
  have lim : Tendsto (fun x : ℂ => C * (1+Real.sqrt 2*(2*β)/(1-2*β))*(depth Ω x)^(1/2-β))
      (𝓝[Ω] b) (𝓝 0) := by
    have hh := ((Real.continuous_rpow_const (by linarith : 0≤1/2-β)).comp (Green470874.depth_c Ω)).const_mul
      (C * (1+Real.sqrt 2*(2*β)/(1-2*β)))
    simpa only [Function.comp_apply,db,Real.zero_rpow (by linarith : 1/2-β≠0),mul_zero] using
      (hh.continuousAt (x := b)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ω))
  apply squeeze_zero' _ _ lim
  · exact .of_forall fun x => integral_nonneg (fun y => mul_nonneg (Real.rpow_nonneg infDist_nonneg _) (g.nonneg x y))
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (H hx).2

