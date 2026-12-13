import OMAStatements.S_mo_449753

namespace OMA.S_mo_449753
open Set MeasureTheory Filter Topology
open scoped BoundedContinuousFunction

lemma L2 {f : ℝ → ℝ} (hf : MemLp f 2 halfVolume) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫⁻ t in Ioc a b, ‖f t‖ₑ ≤ eLpNorm f 2 halfVolume * ENNReal.ofReal (b - a) ^ (1/2 : ℝ) := by
  have hsub : volume.restrict (Ioc a b) ≤ halfVolume := by
    unfold halfVolume
    exact Measure.restrict_mono (fun t ht => lt_of_le_of_lt ha ht.1) le_rfl
  have hm : AEStronglyMeasurable f (volume.restrict (Ioc a b)) :=
    hf.aestronglyMeasurable.mono_measure hsub
  rw [← eLpNorm_one_eq_lintegral_enorm]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hm
  rw [Measure.restrict_apply_univ, Real.volume_Ioc] at h
  refine h.trans ?_
  have : (1 / (1:ENNReal).toReal - 1 / (2:ENNReal).toReal) = (1/2 : ℝ) := by norm_num
  rw [this]
  exact mul_le_mul_left (eLpNorm_mono_measure _ hsub) _

lemma L1 {u : HalfLine → ℝ} {g : ℝ → ℝ} (h : SobolevPair u g) {x y : HalfLine} (hxy : x ≤ y) :
    ‖u y - u x‖ₑ ≤ ∫⁻ t in Ioc (x:ℝ) y, ‖g t‖ₑ := by
  rw [h.2.2 x y hxy, intervalIntegral.integral_of_le hxy]
  exact enorm_integral_le_lintegral_enorm _

lemma L3 {u : HalfLine → ℝ} {g : ℝ → ℝ} (h : SobolevPair u g) (x : HalfLine) :
    ‖u x‖ₑ ≤ eLpNorm (extendZero u) 2 halfVolume + eLpNorm g 2 halfVolume := by
  have hx : (0:ℝ) ≤ x := x.2
  set C := ∫⁻ t in Ioc (x:ℝ) (x+1), ‖g t‖ₑ
  have hpt : ∀ t ∈ Ioc (x:ℝ) (x+1), ‖u x‖ₑ ≤ ‖extendZero u t‖ₑ + C := by
    intro t ht
    have ht0 : 0 ≤ t := hx.trans ht.1.le
    have hxt : x ≤ (⟨t, ht0⟩ : HalfLine) := ht.1.le
    have e1 := L1 h hxt
    have e2 : ∫⁻ s in Ioc (x:ℝ) t, ‖g s‖ₑ ≤ C :=
      lintegral_mono_set (Ioc_subset_Ioc le_rfl ht.2)
    have e3 : extendZero u t = u ⟨t, ht0⟩ := by simp [extendZero, ht0]
    rw [e3]
    calc ‖u x‖ₑ = ‖u ⟨t, ht0⟩ - (u ⟨t, ht0⟩ - u x)‖ₑ := by ring_nf
      _ ≤ ‖u ⟨t, ht0⟩‖ₑ + ‖u ⟨t, ht0⟩ - u x‖ₑ := enorm_sub_le
      _ ≤ _ := by gcongr; exact e1.trans e2
  have hvol : volume (Ioc (x:ℝ) (x+1)) = 1 := by simp
  calc ‖u x‖ₑ = ∫⁻ _ in Ioc (x:ℝ) (x+1), ‖u x‖ₑ := by
        rw [setLIntegral_const, hvol, mul_one]
    _ ≤ ∫⁻ t in Ioc (x:ℝ) (x+1), (‖extendZero u t‖ₑ + C) :=
        setLIntegral_mono' measurableSet_Ioc hpt
    _ = (∫⁻ t in Ioc (x:ℝ) (x+1), ‖extendZero u t‖ₑ) + C := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol, mul_one]
    _ ≤ _ := by
        have a1 := L2 h.1 hx (by linarith : (x:ℝ) ≤ x + 1)
        have a2 := L2 h.2.1 hx (by linarith : (x:ℝ) ≤ x + 1)
        simp only [add_sub_cancel_left, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one] at a1 a2
        exact add_le_add a1 a2

lemma bound {u : HalfLine → ℝ} {g : ℝ → ℝ} (h : SobolevPair u g) (x : HalfLine) :
    |u x| ≤ sobolevNorm u g := by
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h.1.eLpNorm_ne_top, h.2.1.eLpNorm_ne_top⟩)
    (L3 h x)
  rw [ENNReal.toReal_add h.1.eLpNorm_ne_top h.2.1.eLpNorm_ne_top, toReal_enorm] at this
  exact this

lemma holder {u : HalfLine → ℝ} {g : ℝ → ℝ} (h : SobolevPair u g) {x y : HalfLine} (hxy : x ≤ y) :
    |u y - u x| ≤ sobolevNorm u g * Real.sqrt (y - x) := by
  have e := (L1 h hxy).trans (L2 h.2.1 x.2 hxy)
  have hne : eLpNorm g 2 halfVolume * ENNReal.ofReal ((y:ℝ) - x) ^ (1/2:ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top h.2.1.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
  have := ENNReal.toReal_mono hne e
  rw [toReal_enorm, ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (sub_nonneg.2 hxy), ← Real.sqrt_eq_rpow] at this
  refine this.trans ?_
  gcongr
  unfold sobolevNorm
  have : 0 ≤ (eLpNorm (extendZero u) 2 halfVolume).toReal := ENNReal.toReal_nonneg
  linarith

noncomputable def ext (f : HalfLine →ᵇ ℝ) (p : OnePoint HalfLine) : ℝ := p.elim 0 f

lemma nearInf (S : Set (HalfLine →ᵇ ℝ)) (K : ℝ) (hK : 0 ≤ K)
    (hdecay : ∀ f ∈ S, ∀ x : HalfLine, |f x| ≤ K / (1 + x)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (OnePoint.infty : OnePoint HalfLine), ∀ f ∈ S, |ext f p| < ε := by
  set s : Set HalfLine := {x | (x:ℝ) ≤ K / ε}
  have hsc : IsClosed s := isClosed_le continuous_subtype_val continuous_const
  have hsk : IsCompact s := by
    have := (isClosed_Ici (a := (0:ℝ))).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_Icc (a := (0:ℝ)) (b := K / ε))
    convert this using 1
    ext x; simp [s]; intro _; exact x.2
  filter_upwards [OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hsc, hsk⟩] with p hp f hf
  rcases hp with ⟨x, hx, rfl⟩ | hp
  · simp only [ext, OnePoint.elim_some]
    have hx' : K / ε < x := lt_of_not_ge hx
    have hx0 : (0:ℝ) ≤ x := x.2
    refine (hdecay f hf x).trans_lt ?_
    rw [div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ hε] at hx'
    nlinarith
  · rw [Set.mem_singleton_iff] at hp
    subst hp
    simp [ext, OnePoint.elim_infty, hε]

lemma ext_cont (S : Set (HalfLine →ᵇ ℝ)) (K : ℝ) (hK : 0 ≤ K)
    (hdecay : ∀ f ∈ S, ∀ x : HalfLine, |f x| ≤ K / (1 + x)) (f : HalfLine →ᵇ ℝ) (hf : f ∈ S) :
    Continuous (ext f) := by
  rw [continuous_iff_continuousAt]
  intro p
  induction p using OnePoint.rec with
  | infty =>
    unfold ContinuousAt
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [nearInf S K hK hdecay ε hε] with p hp
    have : ext f OnePoint.infty = 0 := rfl
    rw [this, Real.dist_eq, sub_zero]
    exact hp f hf
  | coe x =>
    rw [OnePoint.continuousAt_coe]
    exact f.continuous.continuousAt

lemma key (S : Set (HalfLine →ᵇ ℝ)) (K : ℝ) (hK : 0 ≤ K)
    (hdecay : ∀ f ∈ S, ∀ x : HalfLine, |f x| ≤ K / (1 + x))
    (hequi : Equicontinuous ((↑) : S → HalfLine → ℝ)) : IsCompact (closure S) := by
  let E : S → (OnePoint HalfLine →ᵇ ℝ) := fun f =>
    BoundedContinuousFunction.mkOfCompact ⟨ext f.1, ext_cont S K hK hdecay f.1 f.2⟩
  have hE : ∀ f p, E f p = ext f.1 p := fun f p => rfl
  let A := range E
  have hA : IsCompact (closure A) := by
    refine BoundedContinuousFunction.arzela_ascoli (Icc (-K) K) isCompact_Icc A ?_ ?_
    · rintro _ p ⟨f, rfl⟩
      rw [hE, mem_Icc, ← abs_le]
      induction p using OnePoint.rec with
      | infty => simpa [ext] using hK
      | coe x =>
        simp only [ext, OnePoint.elim_some]
        refine (hdecay f.1 f.2 x).trans ?_
        have hx0 : (0:ℝ) ≤ x := x.2
        exact div_le_self hK (by linarith)
    · intro p
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      induction p using OnePoint.rec with
      | infty =>
        filter_upwards [nearInf S K hK hdecay ε hε] with q hq
        rintro ⟨_, ⟨f, rfl⟩⟩
        show dist (E f OnePoint.infty) (E f q) < ε
        rw [hE, hE, Real.dist_eq]
        have : ext f.1 OnePoint.infty = 0 := rfl
        rw [this, zero_sub, abs_neg]
        exact hq f.1 f.2
      | coe x =>
        have h1 := (Metric.equicontinuousAt_iff_right.1 (hequi x)) ε hε
        rw [← OnePoint.isOpenEmbedding_coe.map_nhds_eq, Filter.eventually_map]
        filter_upwards [h1] with y hy
        rintro ⟨_, ⟨f, rfl⟩⟩
        exact hy f
  let res : (OnePoint HalfLine →ᵇ ℝ) → (HalfLine →ᵇ ℝ) := fun F =>
    F.compContinuous ⟨(↑), OnePoint.continuous_coe⟩
  have hres : Continuous res :=
    (BoundedContinuousFunction.lipschitz_compContinuous _).continuous
  have hcK : IsCompact (res '' closure A) := hA.image hres
  have hsub : closure S ⊆ res '' closure A := by
    refine closure_minimal ?_ hcK.isClosed
    intro f hf
    refine ⟨E ⟨f, hf⟩, subset_closure ⟨⟨f, hf⟩, rfl⟩, ?_⟩
    ext x; rfl
  exact hcK.of_isClosed_subset isClosed_closure hsub

lemma sn_nonneg (u : HalfLine → ℝ) (g : ℝ → ℝ) : 0 ≤ sobolevNorm u g := by
  unfold sobolevNorm; positivity

lemma holder' {u : HalfLine → ℝ} {g : ℝ → ℝ} (h : SobolevPair u g) (x y : HalfLine) :
    |u y - u x| ≤ sobolevNorm u g * Real.sqrt |(y:ℝ) - x| := by
  rcases le_total x y with hxy | hxy
  · have := holder h hxy
    rwa [abs_of_nonneg (sub_nonneg.2 (show (x:ℝ) ≤ y from hxy))]
  · have := holder h hxy
    rwa [abs_sub_comm, abs_sub_comm (y:ℝ), abs_of_nonneg (sub_nonneg.2 (show (y:ℝ) ≤ x from hxy))]

lemma ucont {u : HalfLine → ℝ} {g : ℝ → ℝ} (h : SobolevPair u g) : Continuous u := by
  rw [Metric.continuous_iff]
  intro b ε hε
  set M := sobolevNorm u g
  have hM := sn_nonneg u g
  refine ⟨(ε / (M + 1)) ^ 2, by positivity, fun a hab => ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq] at hab
  rw [Real.dist_eq]
  have h1 := holder' h b a
  have h2 : Real.sqrt |(a:ℝ) - b| < ε / (M + 1) := by
    rw [Real.sqrt_lt' (by positivity)]; exact hab
  have h3 : M * Real.sqrt |(a:ℝ) - b| ≤ (M + 1) * Real.sqrt |(a:ℝ) - b| := by
    gcongr; linarith
  have h4 : (M + 1) * Real.sqrt |(a:ℝ) - b| < ε := by
    rw [lt_div_iff₀ (by linarith)] at h2; linarith
  linarith

noncomputable def W (x : HalfLine) : ℝ := 1 / (1 + (x:ℝ))

lemma W_pos (x : HalfLine) : 0 < W x := by
  have : (0:ℝ) ≤ x := x.2
  unfold W; positivity

lemma W_le (x : HalfLine) : W x ≤ 1 := by
  have : (0:ℝ) ≤ x := x.2
  unfold W; rw [div_le_one (by linarith)]; linarith

lemma W_cont : Continuous W := by
  unfold W
  refine continuous_const.div (continuous_const.add continuous_subtype_val) ?_
  intro x; have : (0:ℝ) ≤ x := x.2; linarith

lemma W_lip (x y : HalfLine) : |W x - W y| ≤ |(x:ℝ) - y| := by
  have hx : (0:ℝ) ≤ x := x.2
  have hy : (0:ℝ) ≤ y := y.2
  have : W x - W y = ((y:ℝ) - x) / ((1 + x) * (1 + y)) := by
    unfold W; field_simp; ring
  rw [this, abs_div, abs_of_pos (show (0:ℝ) < (1 + x) * (1 + y) by positivity), abs_sub_comm (y:ℝ)]
  exact div_le_self (abs_nonneg ((x:ℝ) - y)) (by nlinarith)

lemma Jcont (u : Sobolev) : Continuous fun x => W x * u.1 x :=
  W_cont.mul (ucont u.2.choose_spec)

lemma Jbound (u : Sobolev) : ∀ x, ‖W x * u.1 x‖ ≤ sobolevNorm u.1 u.2.choose := by
  intro x
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (W_pos x)]
  have := bound u.2.choose_spec x
  have := W_le x
  have := W_pos x
  nlinarith [abs_nonneg (u.1 x)]

noncomputable def JJ (u : Sobolev) : HalfLine →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup _ (Jcont u) _ (Jbound u)

lemma JJ_apply (u : Sobolev) (x : HalfLine) : JJ u x = W x * u.1 x := rfl

end OMA.S_mo_449753

open OMA.S_mo_449753 in
theorem OMA.solution : type_of% @OMA.S_mo_449753.main := by
  refine ⟨W, JJ, W_cont, W_pos, JJ_apply, ?_, ?_, ?_⟩
  · intro u v huv
    apply Subtype.ext
    funext x
    have := congrArg (fun f : BoundedContinuousFunction HalfLine ℝ => f x) huv
    simp only [JJ_apply] at this
    exact mul_left_cancel₀ (W_pos x).ne' this
  · intro u g hg
    refine (BoundedContinuousFunction.norm_le (sn_nonneg _ _)).2 fun x => ?_
    rw [JJ_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (W_pos x)]
    have := bound hg x
    have := W_le x
    have := W_pos x
    nlinarith [abs_nonneg (u.1 x)]
  · intro R
    apply key _ |R| (abs_nonneg R)
    · rintro _ ⟨u, ⟨g, hg, hR⟩, rfl⟩ x
      have hx : (0:ℝ) ≤ x := x.2
      rw [JJ_apply, abs_mul, abs_of_pos (W_pos x)]
      have := bound hg x
      unfold W
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right (by linarith [le_abs_self R]) (by linarith)
    · intro x
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      set R' := |R| + 1
      have hR' : 0 < R' := by positivity
      refine ⟨min 1 ((ε / (2 * R')) ^ 2), by positivity, fun y hy => ?_⟩
      rintro ⟨_, ⟨u, ⟨g, hg, hR⟩, rfl⟩⟩
      show dist (JJ u x) (JJ u y) < ε
      rw [Subtype.dist_eq, Real.dist_eq] at hy
      rw [Real.dist_eq, JJ_apply, JJ_apply]
      set d := |(y:ℝ) - x|
      have hd1 : d < 1 := lt_of_lt_of_le hy (min_le_left _ _)
      have hd2 : Real.sqrt d < ε / (2 * R') := by
        rw [Real.sqrt_lt' (by positivity)]; exact lt_of_lt_of_le hy (min_le_right _ _)
      have hd0 : 0 ≤ d := abs_nonneg _
      have hdd : d ≤ Real.sqrt d := by
        have := Real.sqrt_nonneg d
        have h5 : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd0
        have h6 : Real.sqrt d ≤ 1 := by
          rw [Real.sqrt_le_one]; exact hd1.le
        nlinarith
      set M := sobolevNorm u.1 g
      have hM := sn_nonneg u.1 g
      have hMR : M ≤ R' := by linarith [le_abs_self R]
      have hu := bound hg x
      have hh := holder' hg x y
      have hw := W_lip x y
      have hwy := W_pos y
      have hwy1 := W_le y
      have e : W x * u.1 x - W y * u.1 y = (W x - W y) * u.1 x + W y * (u.1 x - u.1 y) := by ring
      rw [e]
      have t1 : |(W x - W y) * u.1 x| ≤ d * M := by
        rw [abs_mul]
        have : |(W x:ℝ) - W y| ≤ d := hw.trans (le_of_eq (abs_sub_comm _ _))
        exact mul_le_mul this hu (abs_nonneg _) hd0
      have t2 : |W y * (u.1 x - u.1 y)| ≤ M * Real.sqrt d := by
        rw [abs_mul, abs_of_pos hwy, abs_sub_comm]
        calc W y * |u.1 y - u.1 x| ≤ 1 * |u.1 y - u.1 x| := by
              gcongr
          _ ≤ M * Real.sqrt d := by rw [one_mul]; exact hh
      have t3 : d * M + M * Real.sqrt d ≤ 2 * R' * Real.sqrt d := by
        have := Real.sqrt_nonneg d
        nlinarith
      have t4 : 2 * R' * Real.sqrt d < ε := by
        rw [lt_div_iff₀ (by positivity)] at hd2; linarith
      calc _ ≤ |(W x - W y) * u.1 x| + |W y * (u.1 x - u.1 y)| := abs_add_le _ _
        _ < ε := by linarith
