import OMAStatements.S_mo_253876

-- Adapted from the Apache-2.0 open batch PR #188543 by xor2k.
open OMA.S_mo_253876
open Set

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma sphere_norm (x : Sphere) : ‖(x : E3)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

private lemma sphere_neg_ne (x : Sphere) : -x ≠ x := by
  intro h
  have he : -(x : E3) = (x : E3) := congrArg Subtype.val h
  have hz : (x : E3) ≠ 0 := by
    intro hz
    simpa [hz] using sphere_norm x
  have hs : (2 : ℝ) • (x : E3) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp he.symm
  exact hz ((smul_eq_zero.mp hs).resolve_left (by norm_num))

private instance : Fact (Module.finrank ℝ E3 = 2 + 1) :=
  ⟨by simp [E3, finrank_euclideanSpace]⟩

private lemma punctured_ball (y : E2) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (Metric.ball y r \ {y}) := by
  have hd : 1 < Module.rank ℝ E2 := by
    rw [← Module.finrank_eq_rank]
    norm_num [E2, finrank_euclideanSpace]
  let f : ℝ × E2 → E2 := fun z => y + z.1 • z.2
  have hfc : Continuous f :=
    continuous_const.add (continuous_fst.smul continuous_snd)
  have hc : IsPathConnected (f '' (Ioo 0 r ×ˢ Metric.sphere (0 : E2) 1)) :=
    (((convex_Ioo (𝕜 := ℝ) (0 : ℝ) r).isPathConnected
    ⟨r / 2, by constructor <;> linarith⟩).prod
      (isPathConnected_sphere hd 0 (show (0 : ℝ) ≤ 1 by norm_num))).image hfc
  have he : f '' (Ioo 0 r ×ˢ Metric.sphere (0 : E2) 1) =
      Metric.ball y r \ {y} := by
    ext z
    constructor
    · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
      have hvn := mem_sphere_zero_iff_norm.mp hv
      have hn : ‖y + t • v - y‖ = t := by
        rw [add_sub_cancel_left, norm_smul, hvn, mul_one, Real.norm_of_nonneg ht.1.le]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, hn]
        exact ht.2
      · intro hh
        have h : y + t • v = y := hh
        rw [h, sub_self, norm_zero] at hn
        linarith [ht.1]
    · rintro ⟨hz, hzy⟩
      have hw : z - y ≠ 0 := sub_ne_zero.mpr (fun h => hzy h)
      have hn : 0 < ‖z - y‖ := norm_pos_iff.mpr hw
      have hh : ‖z - y‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      refine ⟨(‖z - y‖, ‖z - y‖⁻¹ • (z - y)), ⟨⟨hn, hh⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le),
          inv_mul_cancel₀ hn.ne']
      · change y + ‖z - y‖ • (‖z - y‖⁻¹ • (z - y)) = z
        rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
        abel
  rw [← he]
  exact (IsPathConnected.isConnected hc).isPreconnected

private lemma chartComplex (b : Sphere) :
    ∃ e : OpenPartialHomeomorph Sphere ℂ,
      e.source = {b}ᶜ ∧ e.target = univ ∧ e (-b) = 0 ∧
        ∀ x : Sphere, x ≠ b → -x ≠ b → ∃ k : ℝ, 0 < k ∧ e (-x) = -(k • e x) := by
  have hb : (b : E3) ≠ 0 := by
    intro h
    simpa [h] using sphere_norm b
  let L : (ℝ ∙ (b : E3))ᗮ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofFinrankEq _ _ (by
      rw [Submodule.finrank_orthogonal_span_singleton (n := 2) hb,
        Complex.finrank_real_complex])).toContinuousLinearEquiv
  let e := (stereographic (sphere_norm b)).transHomeomorph L.toHomeomorph
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · simp [e, OpenPartialHomeomorph.transHomeomorph_source, stereographic_source]
  · simp [e, OpenPartialHomeomorph.transHomeomorph_target, stereographic_target]
  · change L (stereographic (sphere_norm b) (-b)) = 0
    rw [stereographic_apply_neg, map_zero]
  · intro x hx hnx
    have hpos (z : Sphere) (hz : z ≠ b) : 0 < 1 - inner ℝ (b : E3) (z : E3) := by
      have hsub : (b : E3) - (z : E3) ≠ 0 :=
        sub_ne_zero.mpr (fun h => hz (Subtype.ext h.symm))
      have hp := norm_pos_iff.mpr hsub
      have he := norm_sub_sq_real (b : E3) (z : E3)
      rw [sphere_norm b, sphere_norm z] at he
      nlinarith
    let u : ℝ := 2 / (1 - inner ℝ (b : E3) (x : E3))
    let v : ℝ := 2 / (1 - inner ℝ (b : E3) ((-x : Sphere) : E3))
    have hu : 0 < u := div_pos (by norm_num) (hpos x hx)
    have hv : 0 < v := div_pos (by norm_num) (hpos (-x) hnx)
    refine ⟨v / u, div_pos hv hu, ?_⟩
    change L (stereographic (sphere_norm b) (-x)) =
      -((v / u) • L (stereographic (sphere_norm b) x))
    rw [stereographic_apply, stereographic_apply]
    change L (v • (ℝ ∙ (b : E3))ᗮ.orthogonalProjectionOnto (-(x : E3))) =
      -((v / u) • L (u • (ℝ ∙ (b : E3))ᗮ.orthogonalProjectionOnto (x : E3)))
    rw [map_neg, smul_neg, map_neg, map_smul, map_smul, smul_smul, div_mul_cancel₀ _ hu.ne']

private lemma circle_compl_dense (c : Circle → Sphere) (hc : Topology.IsEmbedding c) :
    Dense (range c)ᶜ := by
  classical
  rw [dense_iff_inter_open]
  intro W hW hWne
  by_contra hn
  have hsub : W ⊆ range c := by
    intro x hx
    by_contra hx'
    exact hn ⟨x, hx, hx'⟩
  obtain ⟨w, hw⟩ := hWne
  obtain ⟨z, rfl⟩ := hsub hw
  have hzW : c z ∈ W := hw
  obtain ⟨e, he, heq⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph ((z : ℂ).arg)
  have hzE : z ∈ e.target := by
    rw [← Circle.exp_arg z, heq]
    exact e.map_source he
  obtain ⟨T, hT, hTe⟩ := hc.isInducing.isOpen_iff.mp e.open_target
  have hzT : c z ∈ T := by
    change z ∈ c ⁻¹' T
    rw [hTe]
    exact hzE
  let d := stereographic' 2 (-(c z))
  have hdS : d.source = {-(c z)}ᶜ := stereographic'_source _
  have hdT : d.target = univ := stereographic'_target _
  have hzd : c z ∈ d.source := by
    rw [hdS]
    exact fun h => sphere_neg_ne (c z) h.symm
  let Q := (W ∩ T) ∩ d.source
  have hQ : IsOpen Q := (hW.inter hT).inter d.open_source
  have hQd : Q ⊆ d.source := fun _ h => h.2
  obtain ⟨r, hr, hrQ⟩ := Metric.isOpen_iff.mp
    (d.isOpen_image_of_subset_source hQ hQd) (d (c z)) ⟨c z, ⟨⟨hzW, hzT⟩, hzd⟩, rfl⟩
  let D := Metric.ball (d (c z)) r
  let S := d.symm '' D
  have hDt : D ⊆ d.target := by simp [hdT]
  have hS : IsOpen S := d.symm.isOpen_image_of_subset_source Metric.isOpen_ball hDt
  have hzS : c z ∈ S := ⟨d (c z), Metric.mem_ball_self hr, d.left_inv hzd⟩
  have hSQ : S ⊆ Q := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hrQ hv
    rwa [d.left_inv (hQd hx)]
  have hSr : S ⊆ range c := fun x hx => hsub (hSQ hx).1.1
  let J := c ⁻¹' S
  have hJe : J ⊆ e.target := by
    intro u hu
    rw [← hTe]
    exact (hSQ hu).1.2
  have hJ : IsOpen J := hS.preimage hc.continuous
  let j := e.symm z
  have hj : j ∈ e.symm '' J := ⟨z, hzS, rfl⟩
  obtain ⟨ε, hε, hεJ⟩ := Metric.isOpen_iff.mp
    (e.symm.isOpen_image_of_subset_source hJ hJe) j hj
  let P := D \ {d (c z)}
  have hP : IsPreconnected P := punctured_ball _ hr
  let h := hc.toHomeomorph
  let g : P → Sphere := fun v => d.symm v.1
  have hgs (v : P) : g v ∈ S := ⟨v.1, v.2.1, rfl⟩
  have hgc : Continuous g := d.continuousOn_symm.comp_continuous continuous_subtype_val
    (fun v => hDt v.2.1)
  let u : P → Circle := fun v => h.symm ⟨g v, hSr (hgs v)⟩
  have huc : Continuous u := h.symm.continuous.comp (hgc.subtype_mk _)
  have hu (v : P) : c (u v) = g v :=
    congrArg Subtype.val (h.apply_symm_apply ⟨g v, hSr (hgs v)⟩)
  let F : P → ℝ := fun v => e.symm (u v)
  have hFe (v : P) : u v ∈ e.target := hJe (show c (u v) ∈ S by rw [hu]; exact hgs v)
  have hFc : Continuous F := e.continuousOn_symm.comp_continuous huc hFe
  have hFP : IsPreconnected (range F) := by
    have : PreconnectedSpace P := isPreconnected_iff_preconnectedSpace.mp hP
    exact isPreconnected_range hFc
  have hnj : j ∉ range F := by
    rintro ⟨v, hv⟩
    have heq' : u v = z := e.symm.injOn (hFe v) hzE hv
    have hgz : g v = c z := by rw [← hu, heq']
    apply v.2.2
    exact (d.right_inv (hDt v.2.1)).symm.trans (congrArg d hgz)
  have hmem (t : ℝ) (ht : t ∈ e.symm '' J) (htj : t ≠ j) : t ∈ range F := by
    obtain ⟨w, hw, rfl⟩ := ht
    obtain ⟨v, hv, hvw⟩ := (show c w ∈ S from hw)
    have hvz : v ∉ ({d (c z)} : Set E2) := by
      intro hvz
      have hh : v = d (c z) := hvz
      rw [hh, d.left_inv hzd] at hvw
      exact htj (congrArg e.symm (hc.injective hvw.symm))
    let vp : P := ⟨v, hv, hvz⟩
    exact ⟨vp, congrArg e.symm (hc.injective ((hu vp).trans hvw))⟩
  have hjlo : j - ε / 2 ∈ range F := hmem _ (hεJ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)) (by linarith)
  have hjhi : j + ε / 2 ∈ range F := hmem _ (hεJ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith)) (by linarith)
  exact hnj (hFP.ordConnected.out hjlo hjhi ⟨by linarith, by linarith⟩)

private lemma first_escape {b : Sphere} (e : OpenPartialHomeomorph Sphere ℂ)
    (hs : e.source = {b}ᶜ) (ht : e.target = univ) (β : Path (-b) b) (R : ℝ) :
    ∃ T : unitInterval, (∀ t : unitInterval, t ≤ T → β t ∈ e.source) ∧ R < ‖e (β T)‖ := by
  let Z : Set ℝ := Icc 0 1 ∩ β.extend ⁻¹' {b}
  have hZc : IsCompact Z :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage β.continuous_extend)
  have hZne : Z.Nonempty := ⟨1, ⟨by norm_num, le_rfl⟩, β.extend_one⟩
  let τ := sInf Z
  have hτ : τ ∈ Z := hZc.sInf_mem hZne
  have hτp : β.extend τ = b := hτ.2
  have hτpos : 0 < τ := by
    refine lt_of_le_of_ne hτ.1.1 ?_
    intro h
    rw [← h, β.extend_zero] at hτp
    exact sphere_neg_ne b hτp
  let K := e.symm '' Metric.closedBall (0 : ℂ) R
  have hKs : K ⊆ e.source := by
    rintro _ ⟨v, _, rfl⟩
    exact e.map_target (by simp [ht])
  have hK : IsClosed K := ((isCompact_closedBall (0 : ℂ) R).image_of_continuousOn
    (e.continuousOn_symm.mono (by simp [ht]))).isClosed
  have hτK : β.extend τ ∉ K := by
    rw [hτp]
    intro h
    have hh := hKs h
    simp [hs] at hh
  have hnear : ∃ T ∈ Ioo 0 τ, β.extend T ∉ K := by
    by_contra! h
    have hc : IsClosed (β.extend ⁻¹' K) := hK.preimage β.continuous_extend
    apply hτK
    have hcl := hc.closure_subset_iff.mpr (show Ioo 0 τ ⊆ β.extend ⁻¹' K from h)
    rw [closure_Ioo hτpos.ne] at hcl
    exact hcl ⟨hτpos.le, le_rfl⟩
  obtain ⟨T, hT, hTK⟩ := hnear
  have hTI : T ∈ Icc (0 : ℝ) 1 := ⟨hT.1.le, hT.2.le.trans hτ.1.2⟩
  let T' : unitInterval := ⟨T, hTI⟩
  have hsafe (t : unitInterval) (hle : t ≤ T') : β t ∈ e.source := by
    rw [hs]
    intro h
    have hz : (t : ℝ) ∈ Z := ⟨t.2, (β.extend_apply t.2).trans h⟩
    exact (hT.2.not_ge ((csInf_le hZc.bddBelow hz).trans hle))
  refine ⟨T', hsafe, ?_⟩
  by_contra! h
  apply hTK
  rw [β.extend_apply hTI]
  exact ⟨e (β T'), mem_closedBall_zero_iff.mpr h, e.left_inv (hsafe T' le_rfl)⟩

private noncomputable def direction (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨z / (‖z‖ : ℂ), by
    have hunit : ‖z / (‖z‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz)]
    simpa [Submonoid.unitSphere] using hunit⟩

private lemma direction_congr {z w : ℂ} (h : z = w) (hz : z ≠ 0) (hw : w ≠ 0) :
    direction z hz = direction w hw := by
  subst w
  rfl

private lemma direction_neg_pos (z : ℂ) (hz : z ≠ 0) {k : ℝ} (hk : 0 < k)
    (h : -(k • z) ≠ 0) : direction (-(k • z)) h = -direction z hz := by
  apply Circle.ext
  change -(k • z) / (‖-(k • z)‖ : ℂ) = -(z / (‖z‖ : ℂ))
  rw [norm_neg, norm_smul, Real.norm_of_nonneg hk.le, Complex.ofReal_mul,
    Complex.real_smul, neg_div, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hk.ne')]

private lemma lift_direction_homotopy {X : Type} [TopologicalSpace X]
    (F : unitInterval × X → ℂ) (hF : Continuous F) (hn : ∀ y, F y ≠ 0)
    (g : X → ℝ) (hg : Continuous g)
    (h0 : ∀ x, direction (F (0, x)) (hn (0, x)) = Circle.exp (g x)) :
    ∃ l : X → ℝ, Continuous l ∧
      ∀ x, Circle.exp (l x) = direction (F (1, x)) (hn (1, x)) := by
  have hc : Continuous (fun y => direction (F y) (hn y)) := by
    apply Continuous.subtype_mk
    exact hF.div (Complex.continuous_ofReal.comp hF.norm)
      (fun y => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hn y)))
  let H : C(unitInterval × X, Circle) := ⟨_, hc⟩
  let G : C(X, ℝ) := ⟨g, hg⟩
  let L := Circle.isCoveringMap_exp.liftHomotopy H G h0
  refine ⟨fun x => L (1, x), L.continuous.comp (continuous_const.prodMk continuous_id), ?_⟩
  intro x
  exact congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts H G h0) (1, x)

private lemma no_odd_lift {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (n : X → X) (hn : Continuous n) (hni : Function.Involutive n)
    (l : X → ℝ) (hl : Continuous l)
    (ho : ∀ x, Circle.exp (l (n x)) = -Circle.exp (l x)) : False := by
  let d : X → ℝ := fun x => l (n x) - l x
  have hd : Continuous d := (hl.comp hn).sub hl
  have hpre := (isPreconnected_range hd).ordConnected
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hnxd : d (n x) = -d x := by dsimp [d]; rw [hni]; ring
  have h0 : (0 : ℝ) ∈ range d := by
    by_cases h : d x ≤ 0
    · exact hpre.out ⟨x, rfl⟩ ⟨n x, rfl⟩ ⟨h, by linarith⟩
    · exact hpre.out ⟨n x, rfl⟩ ⟨x, rfl⟩ ⟨by linarith, by linarith⟩
  obtain ⟨y, hy⟩ := h0
  have he : l (n y) = l y := sub_eq_zero.mp hy
  have hneg := ho y
  rw [he] at hneg
  have hh : (↑(Circle.exp (l y)) : ℂ) = -(↑(Circle.exp (l y)) : ℂ) := by
    simpa only [Circle.coe_neg] using congrArg (fun z : Circle => (z : ℂ)) hneg
  have hnorm := Circle.norm_coe (Circle.exp (l y))
  have hz : (↑(Circle.exp (l y)) : ℂ) = 0 := by
    linear_combination hh / 2
  rw [hz, norm_zero] at hnorm
  exact zero_ne_one hnorm

private lemma antipodal_obstruction {b : Sphere} (K : Set Sphere) (hK : IsCompact K)
    (hcK : IsConnected K) (hnK : ∀ x ∈ K, -x ∈ K)
    (β : Path (-b) b) (hβ : ∀ t, β t ∉ K) : False := by
  obtain ⟨e, hs, ht, he0, heodd⟩ := chartComplex b
  have hb : b ∉ K := by simpa only [β.target] using hβ 1
  have hnb : -b ∉ K := by simpa only [β.source] using hβ 0
  have hKs : K ⊆ e.source := by
    intro x hx
    rw [hs]
    exact fun h => hb (h ▸ hx)
  let w : K → ℂ := fun x => e x
  have hw : Continuous w :=
    e.continuousOn.comp_continuous continuous_subtype_val (fun x => hKs x.2)
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (e.continuousOn.mono hKs)
  obtain ⟨T, hTs, hT⟩ := first_escape e hs ht β R
  let z := e (β T)
  let F : unitInterval × K → ℂ := fun y => (y.1 : ℝ) • w y.2 - z
  have hF : Continuous F :=
    ((continuous_subtype_val.comp continuous_fst).smul (hw.comp continuous_snd)).sub
      continuous_const
  have hFn (y : unitInterval × K) : F y ≠ 0 := by
    intro h
    have hh : (y.1 : ℝ) • w y.2 = z := sub_eq_zero.mp h
    have hnorm : ‖(y.1 : ℝ) • w y.2‖ ≤ R := by
      rw [norm_smul, Real.norm_of_nonneg (unitInterval.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (unitInterval.le_one _)).trans (hR _ y.2.2)
    rw [hh] at hnorm
    exact hT.not_ge hnorm
  have hF0 (x : K) : F (0, x) = -z := by simp [F]
  obtain ⟨x₀, hx₀⟩ := hcK.nonempty
  let x₀' : K := ⟨x₀, hx₀⟩
  let a := (direction (F (0, x₀')) (hFn (0, x₀')) : ℂ).arg
  have ha (x : K) : direction (F (0, x)) (hFn (0, x)) = Circle.exp a := by
    rw [Circle.exp_arg]
    apply Circle.ext
    change F (0, x) / (‖F (0, x)‖ : ℂ) = _
    simp only [direction, hF0]
  obtain ⟨l₁, hl₁, h₁⟩ := lift_direction_homotopy F hF hFn (fun _ => a) continuous_const ha
  let j : unitInterval → unitInterval := fun t =>
    ⟨(1 - (t : ℝ)) * (T : ℝ), unitInterval.mul_mem
      (show 1 - (t : ℝ) ∈ unitInterval from ⟨by linarith [t.2.2], by linarith [t.2.1]⟩) T.2⟩
  have hj : Continuous j :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).subtype_mk _
  have hjT (t : unitInterval) : j t ≤ T := by
    change (1 - (t : ℝ)) * (T : ℝ) ≤ (T : ℝ)
    exact mul_le_of_le_one_left (unitInterval.nonneg _) (by linarith [unitInterval.nonneg t])
  have hj0 : j 0 = T := by apply Subtype.ext; change (1 - (0 : ℝ)) * (T : ℝ) = _; simp
  have hj1 : j 1 = 0 := by apply Subtype.ext; change (1 - (1 : ℝ)) * (T : ℝ) = 0; simp
  let G : unitInterval × K → ℂ := fun y => w y.2 - e (β (j y.1))
  have hG : Continuous G :=
    (hw.comp continuous_snd).sub
      ((e.continuousOn.comp_continuous (β.continuous.comp hj)
        (fun t => hTs (j t) (hjT t))).comp continuous_fst)
  have hGn (y : unitInterval × K) : G y ≠ 0 := by
    intro h
    have h' := e.injOn (hKs y.2.2) (hTs (j y.1) (hjT y.1)) (sub_eq_zero.mp h)
    exact hβ (j y.1) (h' ▸ y.2.2)
  have hinit (x : K) : direction (G (0, x)) (hGn (0, x)) = Circle.exp (l₁ x) := by
    rw [h₁]
    have hh : G (0, x) = F (1, x) := by simp [G, F, hj0, z]
    exact direction_congr hh _ _
  obtain ⟨l, hl, h₂⟩ := lift_direction_homotopy G hG hGn l₁ hl₁ hinit
  have hend (x : K) : G (1, x) = w x := by simp [G, hj1, β.source, he0]
  have : ConnectedSpace K := isConnected_iff_connectedSpace.mp hcK
  let n : K → K := fun x => ⟨-x.1, hnK x.1 x.2⟩
  have hn : Continuous n := continuous_subtype_val.neg.subtype_mk _
  refine no_odd_lift n hn (fun x => Subtype.ext (neg_neg x.1)) l hl (fun x => ?_)
  rw [h₂, h₂]
  have hxb : (x : Sphere) ≠ b := fun h => hb (h ▸ x.2)
  have hxnb : -(x : Sphere) ≠ b := by
    intro h
    apply hnb
    have hh : -b = (x : Sphere) := by simpa only [neg_neg] using congrArg Neg.neg h.symm
    rw [hh]
    exact x.2
  obtain ⟨k, hk, hodd⟩ := heodd x hxb hxnb
  have hrel : G (1, n x) = -(k • G (1, x)) := by
    rw [hend, hend]
    exact hodd
  have hne : -(k • G (1, x)) ≠ 0 := fun h => hGn (1, n x) (hrel.trans h)
  exact (direction_congr hrel _ hne).trans (direction_neg_pos _ _ hk hne)

private lemma enlarged_component {D A B : Set Sphere} (hD : Dense D)
    (hA : IsOpen A) (hAc : IsPathConnected A) (hAB : A ∪ B = D)
    (havoid : ∀ x ∈ A, -x ∉ B) :
    IsPathConnected (A ∪ (fun x : Sphere => -x) ⁻¹' A) := by
  have hn : Continuous (fun x : Sphere => -x) := continuous_neg
  let A' := (fun x : Sphere => -x) ⁻¹' A
  have hA' : A' = (fun x : Sphere => -x) '' A := by
    ext x
    constructor
    · intro hx
      exact ⟨-x, hx, neg_neg x⟩
    · rintro ⟨y, hy, rfl⟩
      change -(-y) ∈ A
      rwa [neg_neg]
  have hA'c : IsPathConnected A' := hA' ▸ hAc.image hn
  refine hAc.union hA'c ?_
  have hA'ne : A'.Nonempty := hA'.symm ▸ hAc.nonempty.image _
  obtain ⟨y, hyD, hyA'⟩ := hD.exists_mem_open (hA.preimage hn) hA'ne
  have hyA : y ∈ A := by
    have hyAB : y ∈ A ∪ B := by rwa [hAB]
    exact hyAB.resolve_right (fun hyB => havoid (-y) hyA' (by rwa [neg_neg]))
  exact ⟨y, hyA, hyA'⟩

theorem OMA.solution : type_of% @OMA.S_mo_253876.main := by
  classical
  intro c hc p hp q hq A B hne hAB
  have hpA : p ∈ A := mem_connectedComponentIn hp
  have hqB : q ∈ B := mem_connectedComponentIn hq
  have hdis : Disjoint A B := disjoint_left.mpr (by
    intro x hxA hxB
    exact hne ((connectedComponentIn_eq hxA).trans (connectedComponentIn_eq hxB).symm))
  by_contra hnone
  have havoidA (x : Sphere) (hx : x ∈ A) : -x ∉ B := fun hx' => hnone ⟨x, hx, hx'⟩
  have havoidB (x : Sphere) (hx : x ∈ B) : -x ∉ A := by
    intro hx'
    exact havoidA (-x) hx' (by rwa [neg_neg])
  let D := (range c)ᶜ
  have : LocallyPathConnectedSpace Sphere := ChartedSpace.locallyPathConnectedSpace E2 Sphere
  have hDo : IsOpen D := (isCompact_range hc.continuous).isClosed.isOpen_compl
  have hAo : IsOpen A := hDo.connectedComponentIn
  have hBo : IsOpen B := hDo.connectedComponentIn
  have hAc : IsPathConnected A := hAo.isConnected_iff_isPathConnected.mp
    ⟨⟨p, hpA⟩, isPreconnected_connectedComponentIn⟩
  have hBc : IsPathConnected B := hBo.isConnected_iff_isPathConnected.mp
    ⟨⟨q, hqB⟩, isPreconnected_connectedComponentIn⟩
  have hD : Dense D := circle_compl_dense c hc
  let U := A ∪ (fun x : Sphere => -x) ⁻¹' A
  let V := B ∪ (fun x : Sphere => -x) ⁻¹' B
  have hUc : IsPathConnected U := enlarged_component hD hAo hAc hAB havoidA
  have hVc : IsPathConnected V := enlarged_component hD hBo hBc
    (by rw [union_comm]; exact hAB) havoidB
  have hUV : Disjoint U V := by
    refine disjoint_left.mpr (fun x hxU hxV => ?_)
    rcases hxU with hxA | hxA <;> rcases hxV with hxB | hxB
    · exact disjoint_left.mp hdis hxA hxB
    · exact havoidA x hxA hxB
    · exact havoidB x hxB hxA
    · exact disjoint_left.mp hdis hxA hxB
  have hUneg (x : Sphere) (hx : x ∈ U) : -x ∈ U := by
    rcases hx with hx | hx
    · exact Or.inr (show -(-x) ∈ A by rwa [neg_neg])
    · exact Or.inl hx
  have hγ := hUc.joinedIn p (Or.inl hpA) (-p) (hUneg p (Or.inl hpA))
  have hβ := hVc.joinedIn (-q) (Or.inr (show -(-q) ∈ B by rwa [neg_neg])) q (Or.inl hqB)
  let γ := hγ.somePath
  let f : unitInterval → Sphere := fun t => -γ t
  let K := range γ ∪ range f
  have hf : Continuous f := γ.continuous.neg
  have hK : IsCompact K := (isCompact_range γ.continuous).union (isCompact_range hf)
  have hcK : IsConnected K := by
    refine IsConnected.union ?_ (isConnected_range γ.continuous) (isConnected_range hf)
    exact ⟨-p, ⟨1, γ.target⟩, ⟨0, congrArg Neg.neg γ.source⟩⟩
  have hnK (x : Sphere) (hx : x ∈ K) : -x ∈ K := by
    rcases hx with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact Or.inr ⟨t, rfl⟩
    · exact Or.inl ⟨t, (neg_neg _).symm⟩
  have hKU : K ⊆ U := by
    rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact hγ.somePath_mem t
    · exact hUneg _ (hγ.somePath_mem t)
  exact antipodal_obstruction K hK hcK hnK hβ.somePath
    (fun t ht => disjoint_left.mp hUV (hKU ht) (hβ.somePath_mem t))
