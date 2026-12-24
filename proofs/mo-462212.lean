import OMAStatements.S_mo_462212

open MeasureTheory Filter Topology Set
open scoped ContDiff Manifold Real

namespace OMA.S_mo_462212.Disproof

/-!
Section 1: The 7-torus as a compact smooth manifold
-/

/-- The period `2π`. -/
noncomputable abbrev per : ℝ := 2 * Real.pi

instance fact_per_pos : Fact (0 < per) := ⟨Real.two_pi_pos⟩

/-- The circle of circumference `2π`. -/
abbrev S1 : Type := AddCircle per

/-- The 7-torus `(ℝ / 2πℤ)^7`. -/
abbrev T7 : Type := Fin 7 → S1

/-- Coordinate projection `E 7 → ℝ` as a continuous linear map. -/
noncomputable def coordCLM (i : Fin 7) : E 7 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

/-- Continuous linear equivalence between `E 7` and `Fin 7 → ℝ`. -/
noncomputable def e7Equiv : E 7 ≃L[ℝ] (Fin 7 → ℝ) :=
  (EuclideanSpace.equiv (Fin 7) ℝ).toContinuousLinearEquiv

/-- Open chart on `T7` with target `∏ i, (a i, a i + 2π)`. -/
noncomputable def torusChart (a : Fin 7 → ℝ) : OpenPartialHomeomorph T7 (E 7) :=
  (OpenPartialHomeomorph.pi fun i => (AddCircle.openPartialHomeomorphCoe per (a i)).symm).trans
    e7Equiv.symm.toHomeomorph.toOpenPartialHomeomorph

/-- Canonical quotient map `E 7 → T7`. -/
noncomputable def mkT7 (z : E 7) : T7 := fun i => ((z i : ℝ) : S1)

lemma torusChart_symm_apply (a : Fin 7 → ℝ) (z : E 7) :
    (torusChart a).symm z = mkT7 z := by
  ext i
  simp [torusChart, e7Equiv, mkT7]

lemma torusChart_apply_coord (a : Fin 7 → ℝ) (x : T7) (i : Fin 7) :
    (torusChart a x) i = (AddCircle.equivIco per (a i) (x i) : ℝ) := by
  simp [torusChart, e7Equiv]

lemma torusChart_source (a : Fin 7 → ℝ) :
    (torusChart a).source = Set.univ.pi (fun i : Fin 7 => ({((a i : ℝ) : S1)}ᶜ : Set S1)) := by
  ext x
  simp [torusChart, Set.mem_pi]

lemma torusChart_target (a : Fin 7 → ℝ) :
    (torusChart a).target = {z : E 7 | ∀ i : Fin 7, z i ∈ Set.Ioo (a i) (a i + per)} := by
  ext z
  simp [torusChart, e7Equiv, Set.mem_pi]

/-- Choice of basepoint for the preferred chart at `x : T7`. -/
noncomputable def chartBase (x : T7) : Fin 7 → ℝ :=
  fun i => (AddCircle.equivIco per 0 (x i) : ℝ) - Real.pi

lemma mem_torusChart_source_self (x : T7) : x ∈ (torusChart (chartBase x)).source := by
  rw [torusChart_source]
  intro i _
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
  set r : ℝ := (AddCircle.equivIco per 0 (x i) : ℝ)
  have hx : x i = (r : S1) := ((AddCircle.equivIco per 0).symm_apply_apply (x i)).symm
  rw [hx]
  intro h
  have h1 : r - chartBase x i ∈ AddSubgroup.zmultiples per := by
    have hq := QuotientAddGroup.eq.mp h.symm
    simpa [sub_eq_add_neg, add_comm] using hq
  have h2 : Real.pi ∈ AddSubgroup.zmultiples per := by
    simpa [chartBase, r, sub_sub_cancel] using h1
  rcases h2 with ⟨k, hk⟩
  dsimp only at hk
  rw [zsmul_eq_mul] at hk
  have hpi : 0 < Real.pi := Real.pi_pos
  have hk2 : (2 : ℝ) * (k : ℝ) = 1 := by
    have : (k : ℝ) * (2 * Real.pi) = 1 * Real.pi := by simpa [per] using hk
    nlinarith
  have hkint : (2 : ℤ) * k = 1 := by exact_mod_cast hk2
  omega

noncomputable instance instChartedSpaceT7 : ChartedSpace (E 7) T7 where
  atlas := Set.range torusChart
  chartAt x := torusChart (chartBase x)
  mem_chart_source x := mem_torusChart_source_self x
  chart_mem_atlas x := ⟨chartBase x, rfl⟩

lemma equivIco_coe_locally_add (b t : ℝ) (ht : ((t : ℝ) : S1) ≠ ((b : ℝ) : S1)) :
    ∃ (c : ℝ) (ε : ℝ), 0 < ε ∧ ∀ s : ℝ, |s - t| < ε →
      (AddCircle.equivIco per b ((s : ℝ) : S1) : ℝ) = s + c := by
  set y : ℝ := (AddCircle.equivIco per b ((t : ℝ) : S1) : ℝ) with hy_def
  have hy_mem : y ∈ Set.Ico b (b + per) := (AddCircle.equivIco per b ((t : ℝ) : S1)).2
  have hy_coe : (y : S1) = (t : S1) := (AddCircle.equivIco per b).symm_apply_apply (t : S1)
  have hy_ne_b : y ≠ b := by
    intro h
    apply ht
    rw [← hy_coe, h]
  have hy_Ioo : y ∈ Set.Ioo b (b + per) := ⟨lt_of_le_of_ne hy_mem.1 hy_ne_b.symm, hy_mem.2⟩
  have hdiff : y - t ∈ AddSubgroup.zmultiples per := by
    have hq := QuotientAddGroup.eq.mp hy_coe.symm
    simpa [sub_eq_add_neg, add_comm] using hq
  rcases hdiff with ⟨k, hk⟩
  dsimp only at hk
  rw [zsmul_eq_mul] at hk
  set c : ℝ := (k : ℝ) * per with hc_def
  have hy_eq : y = t + c := by linarith
  set ε : ℝ := min (y - b) (b + per - y) with hε_def
  have hε_pos : 0 < ε := lt_min (by linarith [hy_Ioo.1]) (by linarith [hy_Ioo.2])
  refine ⟨c, ε, hε_pos, fun s hs => ?_⟩
  have hs1 : b < s + c := by
    have := (abs_lt.mp hs).1
    have : ε ≤ y - b := min_le_left _ _
    linarith
  have hs2 : s + c < b + per := by
    have := (abs_lt.mp hs).2
    have : ε ≤ b + per - y := min_le_right _ _
    linarith
  have hsc_coe : ((s + c : ℝ) : S1) = (s : S1) := by
    rw [hc_def, QuotientAddGroup.eq]
    refine ⟨-k, ?_⟩
    dsimp only
    rw [zsmul_eq_mul]
    push_cast
    ring
  have hmem_Ico : s + c ∈ Set.Ico b (b + per) := ⟨hs1.le, hs2⟩
  rw [← hsc_coe]
  exact congrArg Subtype.val ((AddCircle.equivIco per b).apply_symm_apply ⟨s + c, hmem_Ico⟩)

lemma torusChart_trans_eventuallyEq_add (a b : Fin 7 → ℝ) {z : E 7}
    (hz : z ∈ ((torusChart a).symm ≫ₕ torusChart b).source) :
    ∃ c : E 7, ∀ᶠ w in 𝓝 z, ((torusChart a).symm ≫ₕ torusChart b) w = w + c := by
  have hz_b : mkT7 z ∈ (torusChart b).source := by
    have h1 := hz.2
    simp only [OpenPartialHomeomorph.symm_symm, Set.mem_preimage] at h1
    rwa [torusChart_symm_apply] at h1
  rw [torusChart_source] at hz_b
  have hcoord : ∀ i : Fin 7, ∃ (ci : ℝ) (εi : ℝ), 0 < εi ∧ ∀ s : ℝ, |s - z i| < εi →
      (AddCircle.equivIco per (b i) ((s : ℝ) : S1) : ℝ) = s + ci := by
    intro i
    have hi : ((z i : ℝ) : S1) ≠ ((b i : ℝ) : S1) := by
      simpa [mkT7] using hz_b i trivial
    exact equivIco_coe_locally_add (b i) (z i) hi
  choose c ε hε_pos hε using hcoord
  set δ : ℝ := Finset.univ.inf' Finset.univ_nonempty ε with hδ_def
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr (fun i _ => hε_pos i)
  refine ⟨e7Equiv.symm c, ?_⟩
  filter_upwards [Metric.ball_mem_nhds z hδ_pos] with w hw
  ext i
  have hwi : |w i - z i| < ε i := by
    have h1 : |w i - z i| ≤ dist w z := by
      rw [dist_eq_norm, ← Real.norm_eq_abs]
      simpa using PiLp.norm_apply_le (w - z) i
    have h2 : dist w z < δ := Metric.mem_ball.mp hw
    have h3 : δ ≤ ε i := Finset.inf'_le ε (Finset.mem_univ i)
    linarith
  have hcomp : ((torusChart a).symm ≫ₕ torusChart b) w = torusChart b (mkT7 w) := by
    simp [OpenPartialHomeomorph.trans_apply, torusChart_symm_apply]
  rw [hcomp, torusChart_apply_coord]
  simpa [mkT7, e7Equiv] using hε i (w i) hwi

instance instIsManifoldT7 : IsManifold (I 7) ∞ T7 := by
  refine isManifold_of_contDiffOn (I 7) ∞ T7 fun e e' he he' => ?_
  rcases he with ⟨a, rfl⟩
  rcases he' with ⟨b, rfl⟩
  intro z hz
  have hz' : z ∈ ((torusChart a).symm ≫ₕ torusChart b).source := by
    simpa [I] using hz.1
  obtain ⟨c, hfc⟩ := torusChart_trans_eventuallyEq_add a b hz'
  have hcd : ContDiffAt ℝ ∞ ((torusChart a).symm ≫ₕ torusChart b) z :=
    (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hfc
  simpa [I] using hcd.contDiffWithinAt

lemma extChartAt_T7_eq (x : T7) :
    extChartAt (I 7) x = (torusChart (chartBase x)).toPartialEquiv := by
  refine PartialEquiv.ext (fun _ => rfl) (fun _ => rfl) ?_
  simp only [extChartAt, I, OpenPartialHomeomorph.extend_source]
  rfl

lemma extChartAt_T7_symm (x : T7) (z : E 7) :
    (extChartAt (I 7) x).symm z = mkT7 z := by
  rw [extChartAt_T7_eq]
  exact torusChart_symm_apply (chartBase x) z

lemma tangentCoordChange_T7 (x₀ y : T7) (hy : y ∈ (extChartAt (I 7) x₀).source) :
    tangentCoordChange (I 7) x₀ y y = ContinuousLinearMap.id ℝ (E 7) := by
  rw [tangentCoordChange_def]
  simp only [I, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  have hEq : extChartAt (I 7) y ∘ (extChartAt (I 7) x₀).symm =
      ((torusChart (chartBase x₀)).symm ≫ₕ torusChart (chartBase y)) := by
    ext z i
    rw [Function.comp_apply, extChartAt_T7_eq, extChartAt_T7_eq]
    rfl
  rw [hEq]
  set z : E 7 := extChartAt (I 7) x₀ y
  have hy' : y ∈ (torusChart (chartBase x₀)).source := by
    rw [extChartAt_T7_eq] at hy
    exact hy
  have hz_eq : z = torusChart (chartBase x₀) y := by
    simp only [z, extChartAt_T7_eq]
    rfl
  have hz : z ∈ ((torusChart (chartBase x₀)).symm ≫ₕ torusChart (chartBase y)).source := by
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage, hz_eq]
    refine ⟨(torusChart (chartBase x₀)).map_source hy', ?_⟩
    rw [(torusChart (chartBase x₀)).left_inv hy']
    exact mem_torusChart_source_self y
  obtain ⟨c, hfc⟩ := torusChart_trans_eventuallyEq_add (chartBase x₀) (chartBase y) hz
  have hfd : HasFDerivAt (fun w : E 7 => w + c) (ContinuousLinearMap.id ℝ (E 7)) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).add_const c
  exact (hfd.congr_of_eventuallyEq hfc).fderiv

/-!
Section 2: Periodic functions lifted to `S1` / `T7` and the warped metric
-/

/-- Lift a `2π`-periodic function `ℝ → ℝ` to `S1 = AddCircle (2π)`. -/
noncomputable def liftPer (f : ℝ → ℝ) : S1 → ℝ :=
  AddCircle.liftIco per 0 f

lemma liftPer_coe {f : ℝ → ℝ} (hf : Function.Periodic f per) (t : ℝ) :
    liftPer f (t : S1) = f t := by
  unfold liftPer AddCircle.liftIco
  set y : ℝ := (AddCircle.equivIco per 0 (t : S1) : ℝ)
  have hy_coe : (y : S1) = (t : S1) := (AddCircle.equivIco per 0).symm_apply_apply (t : S1)
  have hdiff : y - t ∈ AddSubgroup.zmultiples per := by
    have hq := QuotientAddGroup.eq.mp hy_coe.symm
    simpa [sub_eq_add_neg, add_comm] using hq
  rcases hdiff with ⟨k, hk⟩
  dsimp only at hk
  rw [zsmul_eq_mul] at hk
  have hy_eq : y = t + (k : ℝ) * per := by linarith
  change f y = f t
  rw [hy_eq]
  exact hf.int_mul k t

/-- Lift a `2π`-periodic function on `ℝ` to `T7` via coordinate `0`. -/
noncomputable def liftT7 (f : ℝ → ℝ) : T7 → ℝ :=
  fun x => liftPer f (x 0)

lemma inChart_liftT7 {f : ℝ → ℝ} (hf : Function.Periodic f per) (x₀ : T7) (z : E 7) :
    inChart x₀ (liftT7 f) z = f (z 0) := by
  simp only [inChart, extChartAt_T7_symm, liftT7, mkT7]
  exact liftPer_coe hf (z 0)

lemma continuous_liftPer {f : ℝ → ℝ} (hf_per : Function.Periodic f per)
    (hf_cont : Continuous f) : Continuous (liftPer f) := by
  have hcomp : liftPer f ∘ ((↑) : ℝ → S1) = f := funext (liftPer_coe hf_per)
  have hquot : IsQuotientMap ((↑) : ℝ → S1) := QuotientAddGroup.isQuotientMap_mk _
  exact hquot.continuous_iff.mpr (by rw [hcomp]; exact hf_cont)

lemma contMDiff_liftT7 {f : ℝ → ℝ} (hf_per : Function.Periodic f per)
    (hf_sm : ContDiff ℝ ∞ f) :
    ContMDiff (I 7) 𝓘(ℝ, ℝ) ∞ (liftT7 f) := by
  rw [contMDiff_iff]
  refine ⟨(continuous_liftPer hf_per hf_sm.continuous).comp (continuous_apply 0), ?_⟩
  intro x y
  have hEq : (extChartAt 𝓘(ℝ, ℝ) y) ∘ (liftT7 f) ∘ (extChartAt (I 7) x).symm =
      fun z : E 7 => f (z 0) := by
    ext z
    simp only [Function.comp_apply, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
    exact inChart_liftT7 hf_per x z
  have hcd : ContDiff ℝ ∞ (fun z : E 7 => f (z 0)) := hf_sm.comp (coordCLM 0).contDiff
  rw [hEq]
  exact hcd.contDiffOn

/-- The warping function `a(t) = 2 + cos t`. -/
noncomputable def aFn (t : ℝ) : ℝ := 2 + Real.cos t

lemma aFn_per : Function.Periodic aFn per := by
  intro t
  simp [aFn, per, Real.cos_add_two_pi]

lemma aFn_smooth : ContDiff ℝ ∞ aFn :=
  contDiff_const.add Real.contDiff_cos

lemma aFn_ge_one (t : ℝ) : 1 ≤ aFn t := by
  unfold aFn
  linarith [Real.neg_one_le_cos t]

lemma aFn_pos (t : ℝ) : 0 < aFn t := by linarith [aFn_ge_one t]

lemma aFn_ne_zero (t : ℝ) : aFn t ≠ 0 := (aFn_pos t).ne'

/-- Diagonal bilinear form on `E 7` with weights `w`. -/
noncomputable def diagBilin (w : Fin 7 → ℝ) : E 7 →L[ℝ] E 7 →L[ℝ] ℝ :=
  ∑ i : Fin 7, w i • ((coordCLM i).smulRight (coordCLM i))

lemma diagBilin_apply (w : Fin 7 → ℝ) (u v : E 7) :
    diagBilin w u v = ∑ i : Fin 7, w i * (u i * v i) := by
  simp [diagBilin, coordCLM]

/-- The warped product metric `dx₀² + a(x₀)² dx₁² + dx₂² + ... + dx₆²` on `T7`. -/
noncomputable def gMetric : MetricDatum 7 T7 :=
  fun x => diagBilin (fun i => if i = 1 then (liftPer aFn (x 0)) ^ 2 else 1)

lemma gMetric_apply (x : T7) (u v : E 7) :
    gMetric x u v = ∑ i : Fin 7, (if i = 1 then (liftPer aFn (x 0)) ^ 2 else 1) * (u i * v i) :=
  diagBilin_apply _ u v

/-- The explicit coordinate matrix of `gMetric` at `z : E 7`. -/
noncomputable def Gmat (z : E 7) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.diagonal (fun i : Fin 7 => if i = 1 then (aFn (z 0)) ^ 2 else 1)

lemma coordMetric_gMetric_eq (x₀ : T7) {z : E 7} (hz : z ∈ (extChartAt (I 7) x₀).target) :
    coordMetric gMetric x₀ z = Gmat z := by
  set y : T7 := (extChartAt (I 7) x₀).symm z
  have hy : y ∈ (extChartAt (I 7) x₀).source := (extChartAt (I 7) x₀).map_target hz
  have htcc : tangentCoordChange (I 7) x₀ y y = ContinuousLinearMap.id ℝ (E 7) :=
    tangentCoordChange_T7 x₀ y hy
  ext i j
  simp only [coordMetric, Matrix.of_apply, y, htcc, ContinuousLinearMap.id_apply, gMetric_apply,
    Gmat, Matrix.diagonal_apply]
  have hy0 : ((extChartAt (I 7) x₀).symm z) 0 = ((z 0 : ℝ) : S1) := by
    rw [extChartAt_T7_symm]; rfl
  rw [hy0, liftPer_coe aFn_per]
  simp only [e, PiLp.single_apply]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h; exact (h (Finset.mem_univ i)).elim
  · rw [if_neg hij]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hbi : b = i
    · subst hbi
      simp [hij]
    · simp [hbi]

lemma coordMetric_gMetric_eventuallyEq (x₀ : T7) {z : E 7} (hz : z ∈ (extChartAt (I 7) x₀).target) :
    coordMetric gMetric x₀ =ᶠ[𝓝 z] Gmat := by
  have hopen : IsOpen (extChartAt (I 7) x₀).target := by
    rw [extChartAt_T7_eq]
    exact (torusChart (chartBase x₀)).open_target
  filter_upwards [hopen.mem_nhds hz] with w hw
  exact coordMetric_gMetric_eq x₀ hw

lemma gAt_gMetric (x₀ : T7) :
    gAt gMetric x₀ = Gmat (extChartAt (I 7) x₀ x₀) :=
  coordMetric_gMetric_eq x₀ (mem_extChartAt_target (I := I 7) x₀)

lemma isSmoothRiemannianMetric_gMetric : IsSmoothRiemannianMetric gMetric := by
  refine ⟨?_, ?_, ?_⟩
  · intro x u v
    simp only [gMetric_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro x u hu
    have hnorm : 0 < ∑ i : Fin 7, (u i) ^ 2 := by
      have h1 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
      have h2 : ‖u‖ ^ 2 = ∑ i : Fin 7, (u i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Real.norm_eq_abs, sq_abs]
      linarith
    have hle : ∑ i : Fin 7, (u i) ^ 2 ≤ gMetric x u u := by
      rw [gMetric_apply]
      refine Finset.sum_le_sum fun i _ => ?_
      have hsq : u i * u i = (u i) ^ 2 := (sq (u i)).symm
      rw [hsq]
      split_ifs
      · have hx0 : 1 ≤ liftPer aFn (x 0) := by
          rcases QuotientAddGroup.mk_surjective (x 0) with ⟨t, ht⟩
          rw [← ht, liftPer_coe aFn_per]
          exact aFn_ge_one t
        have h1 : 1 ≤ (liftPer aFn (x 0)) ^ 2 := by nlinarith
        nlinarith [sq_nonneg (u i)]
      · linarith
    linarith
  · intro x₀ i j
    have hEq : Set.EqOn (fun z => (coordMetric gMetric x₀ z) i j) (fun z => (Gmat z) i j)
        (extChartAt (I 7) x₀).target := fun z hz => by
      dsimp only
      rw [coordMetric_gMetric_eq x₀ hz]
    refine ContDiffOn.congr ?_ hEq
    have hcd : ContDiff ℝ ∞ (fun z : E 7 => (Gmat z) i j) := by
      simp only [Gmat, Matrix.diagonal_apply]
      split_ifs
      · exact (aFn_smooth.comp (coordCLM 0).contDiff).pow 2
      · exact contDiff_const
      · exact contDiff_const
    exact hcd.contDiffOn

/-!
Section 3: Derivatives, curvature tensors, and `sigmaV` for coordinate-0 functions
-/

lemma pd_comp_coord0 {f : ℝ → ℝ} {f' : ℝ} {z : E 7} (hf : HasDerivAt f f' (z 0)) (i : Fin 7) :
    pd (fun w : E 7 => f (w 0)) i z = if i = 0 then f' else 0 := by
  unfold pd
  have h1 : HasFDerivAt (fun w : E 7 => f (w 0)) (f' • coordCLM 0) z :=
    hf.comp_hasFDerivAt z (coordCLM 0).hasFDerivAt
  rw [h1.fderiv]
  change f' * (e i).ofLp 0 = if i = 0 then f' else 0
  simp only [e, PiLp.single_apply]
  by_cases hi : i = 0
  · subst hi; simp
  · simp [hi, Ne.symm hi]

lemma pd_congr_of_eventuallyEq {f g : E 7 → ℝ} {z : E 7} (h : f =ᶠ[𝓝 z] g) (i : Fin 7) :
    pd f i z = pd g i z := by
  unfold pd
  rw [h.fderiv_eq]

lemma Gmat_inv (z : E 7) :
    (Gmat z)⁻¹ = Matrix.diagonal (fun i : Fin 7 => if i = 1 then ((aFn (z 0)) ^ 2)⁻¹ else 1) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Gmat, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij hi
  · exact mul_inv_cancel₀ (pow_ne_zero 2 (aFn_ne_zero (z 0)))
  · ring
  · rfl

/-- Explicit Christoffel symbol formula for `Gmat`. -/
noncomputable def gammaExp (k i j : Fin 7) (z : E 7) : ℝ :=
  if k = 0 ∧ i = 1 ∧ j = 1 then aFn (z 0) * Real.sin (z 0)
  else if k = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then -(Real.sin (z 0) / aFn (z 0))
  else 0

lemma hasDerivAt_aFn (t : ℝ) : HasDerivAt aFn (-Real.sin t) t := by
  have h : HasDerivAt (fun s => (2 : ℝ) + Real.cos s) (-Real.sin t) t :=
    (Real.hasDerivAt_cos t).const_add 2
  exact h

lemma hasDerivAt_aFn_sq (t : ℝ) : HasDerivAt (fun s => (aFn s) ^ 2) (-2 * aFn t * Real.sin t) t := by
  have h := (hasDerivAt_aFn t).pow 2
  exact h.congr_deriv (by ring)

lemma pd_Gmat (i j k : Fin 7) (z : E 7) :
    pd (fun w => Gmat w i j) k z =
      if i = 1 ∧ j = 1 ∧ k = 0 then -2 * aFn (z 0) * Real.sin (z 0) else 0 := by
  by_cases h1 : i = 1 ∧ j = 1
  · rcases h1 with ⟨rfl, rfl⟩
    have hfun : (fun w : E 7 => Gmat w 1 1) = fun w => (aFn (w 0)) ^ 2 := by
      ext w; simp [Gmat]
    rw [hfun, pd_comp_coord0 (hasDerivAt_aFn_sq (z 0)) k]
    by_cases hk : k = 0 <;> simp [hk]
  · have hconst : (fun w : E 7 => Gmat w i j) = fun _ => (if i = j then (1 : ℝ) else 0) := by
      ext w
      simp only [Gmat, Matrix.diagonal_apply]
      split_ifs with hij hi
      · subst hij; exact (h1 ⟨hi, hi⟩).elim
      · rfl
      · rfl
    rw [hconst]
    have h0 : pd (fun _ : E 7 => if i = j then (1 : ℝ) else 0) k z = 0 := by
      simp [pd]
    rw [h0]
    have : ¬ (i = 1 ∧ j = 1 ∧ k = 0) := fun ⟨hi, hj, _⟩ => h1 ⟨hi, hj⟩
    simp [this]

lemma christoffel_gMetric_eq (x₀ : T7) (k i j : Fin 7) {z : E 7}
    (hz : z ∈ (extChartAt (I 7) x₀).target) :
    christoffel gMetric x₀ k i j z = gammaExp k i j z := by
  have hev := coordMetric_gMetric_eventuallyEq x₀ hz
  have hcm : coordMetric gMetric x₀ z = Gmat z := coordMetric_gMetric_eq x₀ hz
  unfold christoffel
  rw [hcm, Gmat_inv]
  have hpd : ∀ a b c : Fin 7,
      pd (fun w => coordMetric gMetric x₀ w a b) c z = pd (fun w => Gmat w a b) c z := by
    intro a b c
    exact pd_congr_of_eventuallyEq (hev.mono fun w hw => by rw [hw]) c
  simp_rw [hpd, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single k]
  · simp only [ite_true]
    rw [pd_Gmat, pd_Gmat, pd_Gmat]
    have ha : aFn (z 0) ≠ 0 := aFn_ne_zero (z 0)
    unfold gammaExp
    fin_cases k <;> fin_cases i <;> fin_cases j <;> simp <;> field_simp
  · intro l _ hlk
    simp [hlk.symm]
  · intro h; exact (h (Finset.mem_univ k)).elim

lemma christoffel_gMetric_eventuallyEq (x₀ : T7) (k i j : Fin 7) {z : E 7}
    (hz : z ∈ (extChartAt (I 7) x₀).target) :
    christoffel gMetric x₀ k i j =ᶠ[𝓝 z] gammaExp k i j := by
  have hopen : IsOpen (extChartAt (I 7) x₀).target := by
    rw [extChartAt_T7_eq]
    exact (torusChart (chartBase x₀)).open_target
  filter_upwards [hopen.mem_nhds hz] with w hw
  exact christoffel_gMetric_eq x₀ k i j hw

lemma hasDerivAt_gamma011 (t : ℝ) :
    HasDerivAt (fun s => aFn s * Real.sin s) (aFn t * Real.cos t - (Real.sin t) ^ 2) t := by
  exact ((hasDerivAt_aFn t).mul (Real.hasDerivAt_sin t)).congr_deriv (by ring)

lemma hasDerivAt_gamma101 (t : ℝ) :
    HasDerivAt (fun s => -(Real.sin s / aFn s))
      (-(Real.cos t * aFn t + (Real.sin t) ^ 2) / (aFn t) ^ 2) t := by
  have ha := aFn_ne_zero t
  refine (((Real.hasDerivAt_sin t).div (hasDerivAt_aFn t) ha).neg).congr_deriv ?_
  field_simp [ha]
  ring

lemma pd_gammaExp (l i j p : Fin 7) (z : E 7) :
    pd (gammaExp l i j) p z =
      if p = 0 then
        if l = 0 ∧ i = 1 ∧ j = 1 then aFn (z 0) * Real.cos (z 0) - (Real.sin (z 0)) ^ 2
        else if l = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) then
          -(Real.cos (z 0) * aFn (z 0) + (Real.sin (z 0)) ^ 2) / (aFn (z 0)) ^ 2
        else 0
      else 0 := by
  by_cases h1 : l = 0 ∧ i = 1 ∧ j = 1
  · have hfun : gammaExp l i j = fun w : E 7 => aFn (w 0) * Real.sin (w 0) := by
      ext w; simp [gammaExp, h1]
    rw [hfun, pd_comp_coord0 (hasDerivAt_gamma011 (z 0)) p]
    by_cases hp : p = 0 <;> simp [hp, h1]
  · by_cases h2 : l = 1 ∧ ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0))
    · have hfun : gammaExp l i j = fun w : E 7 => -(Real.sin (w 0) / aFn (w 0)) := by
        ext w; simp [gammaExp, h2]
      rw [hfun, pd_comp_coord0 (hasDerivAt_gamma101 (z 0)) p]
      by_cases hp : p = 0 <;> simp [hp, h2]
    · have hfun : gammaExp l i j = fun _ : E 7 => (0 : ℝ) := by
        ext w; simp [gammaExp, h1, h2]
      rw [hfun]
      simp [pd, h1, h2]

/-- Gaussian curvature `K(t) = cos t / (2 + cos t)`. -/
noncomputable def KFn (t : ℝ) : ℝ := Real.cos t / aFn t

lemma ricci_gMetric (x₀ : T7) :
    ricci gMetric x₀ =
      Matrix.diagonal (fun i : Fin 7 =>
        if i = 0 then KFn ((extChartAt (I 7) x₀ x₀) 0)
        else if i = 1 then aFn ((extChartAt (I 7) x₀ x₀) 0) * Real.cos ((extChartAt (I 7) x₀ x₀) 0)
        else 0) := by
  set z₀ : E 7 := extChartAt (I 7) x₀ x₀ with hz₀_def
  have hz₀ : z₀ ∈ (extChartAt (I 7) x₀).target := mem_extChartAt_target (I := I 7) x₀
  have ha : aFn (z₀ 0) ≠ 0 := aFn_ne_zero (z₀ 0)
  ext j k
  simp only [ricci, Matrix.of_apply, riemann, Matrix.diagonal_apply, ← hz₀_def]
  have hstep : ∀ i : Fin 7,
      pd (christoffel gMetric x₀ i j k) i z₀ - pd (christoffel gMetric x₀ i i k) j z₀ +
        ∑ m : Fin 7, (christoffel gMetric x₀ i i m z₀ * christoffel gMetric x₀ m j k z₀ -
          christoffel gMetric x₀ i j m z₀ * christoffel gMetric x₀ m i k z₀) =
      pd (gammaExp i j k) i z₀ - pd (gammaExp i i k) j z₀ +
        ∑ m : Fin 7, (gammaExp i i m z₀ * gammaExp m j k z₀ -
          gammaExp i j m z₀ * gammaExp m i k z₀) := by
    intro i
    rw [pd_congr_of_eventuallyEq (christoffel_gMetric_eventuallyEq x₀ i j k hz₀) i,
        pd_congr_of_eventuallyEq (christoffel_gMetric_eventuallyEq x₀ i i k hz₀) j]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [christoffel_gMetric_eq x₀ i i m hz₀, christoffel_gMetric_eq x₀ m j k hz₀,
        christoffel_gMetric_eq x₀ i j m hz₀, christoffel_gMetric_eq x₀ m i k hz₀]
  simp_rw [hstep, pd_gammaExp]
  simp only [Fin.sum_univ_seven, gammaExp, KFn]
  fin_cases j <;> fin_cases k <;> simp <;> (try field_simp [ha]) <;> (try ring)

lemma scalarCurv_gMetric (x₀ : T7) :
    scalarCurv gMetric x₀ = 2 * KFn ((extChartAt (I 7) x₀ x₀) 0) := by
  set z₀ : E 7 := extChartAt (I 7) x₀ x₀ with hz₀_def
  have ha : aFn (z₀ 0) ≠ 0 := aFn_ne_zero (z₀ 0)
  unfold scalarCurv
  rw [gAt_gMetric, Gmat_inv, ricci_gMetric]
  simp only [← hz₀_def, Fin.sum_univ_seven, Matrix.diagonal_apply, KFn, Fin.isValue,
    Fin.reduceEq, ite_true, ite_false]
  field_simp [ha]
  ring

lemma schouten_gMetric (x₀ : T7) :
    (gAt gMetric x₀)⁻¹ * schouten gMetric x₀ =
      Matrix.diagonal (fun i : Fin 7 =>
        if i = 0 ∨ i = 1 then KFn ((extChartAt (I 7) x₀ x₀) 0) / 6
        else -KFn ((extChartAt (I 7) x₀ x₀) 0) / 30) := by
  set z₀ : E 7 := extChartAt (I 7) x₀ x₀ with hz₀_def
  have ha : aFn (z₀ 0) ≠ 0 := aFn_ne_zero (z₀ 0)
  unfold schouten
  rw [gAt_gMetric, Gmat_inv, ricci_gMetric, scalarCurv_gMetric]
  simp only [← hz₀_def, Gmat, Nat.cast_ofNat]
  rw [← Matrix.diagonal_smul, Matrix.diagonal_sub, ← Matrix.diagonal_smul,
      Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, KFn]
  fin_cases i <;> simp <;> field_simp [ha] <;> ring

lemma dv_liftT7 {f f' : ℝ → ℝ} (hf_per : Function.Periodic f per)
    (hf' : ∀ t, HasDerivAt f (f' t) t) (x₀ : T7) (i : Fin 7) :
    dv x₀ (liftT7 f) i = if i = 0 then f' ((extChartAt (I 7) x₀ x₀) 0) else 0 := by
  unfold dv
  have hfun : inChart x₀ (liftT7 f) = fun z : E 7 => f (z 0) :=
    funext (inChart_liftT7 hf_per x₀)
  rw [hfun]
  exact pd_comp_coord0 (hf' _) i

lemma hess_liftT7 {f f' f'' : ℝ → ℝ} (hf_per : Function.Periodic f per)
    (hf' : ∀ t, HasDerivAt f (f' t) t) (hf'' : ∀ t, HasDerivAt f' (f'' t) t) (x₀ : T7) :
    hess gMetric x₀ (liftT7 f) =
      Matrix.diagonal (fun i : Fin 7 =>
        if i = 0 then f'' ((extChartAt (I 7) x₀ x₀) 0)
        else if i = 1 then -aFn ((extChartAt (I 7) x₀ x₀) 0) * Real.sin ((extChartAt (I 7) x₀ x₀) 0) *
            f' ((extChartAt (I 7) x₀ x₀) 0)
        else 0) := by
  set z₀ : E 7 := extChartAt (I 7) x₀ x₀ with hz₀_def
  have hz₀ : z₀ ∈ (extChartAt (I 7) x₀).target := mem_extChartAt_target (I := I 7) x₀
  have hfun : inChart x₀ (liftT7 f) = fun z : E 7 => f (z 0) :=
    funext (inChart_liftT7 hf_per x₀)
  ext i j
  simp only [hess, Matrix.of_apply, Matrix.diagonal_apply, ← hz₀_def]
  have hpdj : pd (inChart x₀ (liftT7 f)) j = fun z : E 7 => if j = 0 then f' (z 0) else 0 := by
    ext z
    rw [hfun]
    exact pd_comp_coord0 (hf' (z 0)) j
  rw [hpdj]
  have hpd2 : pd (fun z : E 7 => if j = 0 then f' (z 0) else 0) i z₀ =
      if i = 0 ∧ j = 0 then f'' (z₀ 0) else 0 := by
    by_cases hj : j = 0
    · subst hj
      simp only [ite_true]
      rw [pd_comp_coord0 (hf'' (z₀ 0)) i]
      by_cases hi : i = 0 <;> simp [hi]
    · simp only [hj, ite_false, and_false, pd]
      simp
  rw [hpd2]
  have hsum : ∑ k : Fin 7, christoffel gMetric x₀ k i j z₀ * dv x₀ (liftT7 f) k =
      gammaExp 0 i j z₀ * f' (z₀ 0) := by
    rw [Finset.sum_eq_single (0 : Fin 7)]
    · rw [christoffel_gMetric_eq x₀ 0 i j hz₀, dv_liftT7 hf_per hf' x₀ 0]
      simp only [ite_true, ← hz₀_def]
    · intro k _ hk
      rw [dv_liftT7 hf_per hf' x₀ k, if_neg hk, mul_zero]
    · intro h; exact (h (Finset.mem_univ 0)).elim
  rw [hsum]
  simp only [gammaExp]
  by_cases hij : i = j
  · subst hij
    by_cases hi0 : i = 0
    · subst hi0; simp
    · by_cases hi1 : i = 1
      · subst hi1; simp
      · simp [hi0, hi1]
  · simp only [hij, ite_false]
    have h00 : ¬ (i = 0 ∧ j = 0) := fun ⟨hi, hj⟩ => hij (hi.trans hj.symm)
    have h11 : ¬ (i = 1 ∧ j = 1) := fun ⟨hi, hj⟩ => hij (hi.trans hj.symm)
    simp [h00, h11]

lemma gradSq_liftT7 {f f' : ℝ → ℝ} (hf_per : Function.Periodic f per)
    (hf' : ∀ t, HasDerivAt f (f' t) t) (x₀ : T7) :
    gradSq gMetric x₀ (liftT7 f) = (f' ((extChartAt (I 7) x₀ x₀) 0)) ^ 2 := by
  unfold gradSq
  rw [gAt_gMetric, Gmat_inv]
  simp_rw [dv_liftT7 hf_per hf' x₀]
  simp [Matrix.diagonal_apply, sq]

/-- Eigenvalues of `(g₀)⁻¹ V` for `v(x) = f(x 0)`. -/
noncomputable def eig0 (f f' f'' : ℝ → ℝ) (t : ℝ) : ℝ :=
  -f'' t + (6 / 5 : ℝ) * (f' t) ^ 2 / f t + (5 / 12 : ℝ) * f t * KFn t

noncomputable def eig1 (f f' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.sin t / aFn t) * f' t - (1 / 5 : ℝ) * (f' t) ^ 2 / f t + (5 / 12 : ℝ) * f t * KFn t

noncomputable def eigr (f f' : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(1 / 5 : ℝ) * (f' t) ^ 2 / f t - (1 / 12 : ℝ) * f t * KFn t

lemma gAtInv_mul_Vten_liftT7 {f f' f'' : ℝ → ℝ} (hf_per : Function.Periodic f per)
    (hf' : ∀ t, HasDerivAt f (f' t) t) (hf'' : ∀ t, HasDerivAt f' (f'' t) t) (x₀ : T7) :
    (gAt gMetric x₀)⁻¹ * Vten gMetric x₀ (liftT7 f) =
      Matrix.diagonal (fun i : Fin 7 =>
        let t := (extChartAt (I 7) x₀ x₀) 0
        if i = 0 then eig0 f f' f'' t
        else if i = 1 then eig1 f f' t
        else eigr f f' t) := by
  set z₀ : E 7 := extChartAt (I 7) x₀ x₀ with hz₀_def
  set t : ℝ := z₀ 0 with ht_def
  have ha : aFn t ≠ 0 := aFn_ne_zero t
  have hval : liftT7 f x₀ = f t := by
    have hx : x₀ = (extChartAt (I 7) x₀).symm z₀ :=
      ((extChartAt (I 7) x₀).left_inv (mem_extChartAt_source (I := I 7) x₀)).symm
    conv_lhs => rw [hx]
    exact inChart_liftT7 hf_per x₀ z₀
  have hdv_mat : Matrix.of (fun i j : Fin 7 => dv x₀ (liftT7 f) i * dv x₀ (liftT7 f) j) =
      Matrix.diagonal (fun i : Fin 7 => if i = 0 then (f' t) ^ 2 else 0) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_apply, dv_liftT7 hf_per hf' x₀, ← hz₀_def, ← ht_def]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, sq]
    · exact fun h => (hj h.symm).elim
  unfold Vten
  rw [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_neg,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, schouten_gMetric]
  rw [hess_liftT7 hf_per hf' hf'' x₀, gradSq_liftT7 hf_per hf' x₀, hval, hdv_mat]
  have hGinvG : (gAt gMetric x₀)⁻¹ * gAt gMetric x₀ = Matrix.diagonal (fun _ : Fin 7 => (1 : ℝ)) := by
    rw [gAt_gMetric, Gmat_inv, Gmat, Matrix.diagonal_mul_diagonal]
    congr 1; ext i
    split_ifs
    · exact inv_mul_cancel₀ (pow_ne_zero 2 (aFn_ne_zero _))
    · ring
  rw [hGinvG, gAt_gMetric, Gmat_inv]
  simp only [← hz₀_def, ← ht_def, Nat.cast_ofNat]
  rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_neg, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
      Matrix.diagonal_add, Matrix.diagonal_sub, Matrix.diagonal_add]
  congr 1
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, eig0, eig1, eigr]
  fin_cases i <;> simp <;> (try field_simp [ha]) <;> ring

/-- 3rd elementary symmetric polynomial of `(L0, L1, Lr, Lr, Lr, Lr, Lr)`. -/
noncomputable def sig3Formula (L0 L1 Lr : ℝ) : ℝ :=
  10 * Lr ^ 3 + 10 * Lr ^ 2 * (L0 + L1) + 5 * Lr * L0 * L1

lemma charpoly_coeff_4_diag7 (L0 L1 Lr : ℝ) :
    (-1 : ℝ) ^ 3 *
      (Matrix.diagonal (fun i : Fin 7 => if i = 0 then L0 else if i = 1 then L1 else Lr)).charpoly.coeff 4 =
      sig3Formula L0 L1 Lr := by
  rw [Matrix.charpoly_diagonal]
  simp only [Fin.prod_univ_seven, Fin.isValue, ite_true, Fin.reduceEq, ite_false]
  have hpoly :
      (Polynomial.X - Polynomial.C L0) * (Polynomial.X - Polynomial.C L1) *
      (Polynomial.X - Polynomial.C Lr) * (Polynomial.X - Polynomial.C Lr) *
      (Polynomial.X - Polynomial.C Lr) * (Polynomial.X - Polynomial.C Lr) *
      (Polynomial.X - Polynomial.C Lr) =
      (Polynomial.X - Polynomial.C L0) * (Polynomial.X - Polynomial.C L1) *
      (Polynomial.X - Polynomial.C Lr) ^ 5 := by ring
  rw [hpoly]
  have hp2 : (Polynomial.X - Polynomial.C L0) * (Polynomial.X - Polynomial.C L1) =
      Polynomial.X ^ 2 - Polynomial.C (L0 + L1) * Polynomial.X + Polynomial.C (L0 * L1) := by
    simp only [map_add, map_mul]
    ring
  have hp5 : (Polynomial.X - Polynomial.C Lr) ^ 5 =
      Polynomial.X ^ 5 - Polynomial.C (5 * Lr) * Polynomial.X ^ 4 +
      Polynomial.C (10 * Lr ^ 2) * Polynomial.X ^ 3 -
      Polynomial.C (10 * Lr ^ 3) * Polynomial.X ^ 2 +
      Polynomial.C (5 * Lr ^ 4) * Polynomial.X -
      Polynomial.C (Lr ^ 5) := by
    simp only [map_mul, map_pow, map_ofNat]
    ring
  rw [hp2, hp5]
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num [sig3Formula]
  ring

lemma sigmaV_liftT7 {f f' f'' : ℝ → ℝ} (hf_per : Function.Periodic f per)
    (hf' : ∀ t, HasDerivAt f (f' t) t) (hf'' : ∀ t, HasDerivAt f' (f'' t) t) (x₀ : T7) :
    sigmaV gMetric 3 (liftT7 f) x₀ =
      sig3Formula (eig0 f f' f'' ((extChartAt (I 7) x₀ x₀) 0))
                  (eig1 f f' ((extChartAt (I 7) x₀ x₀) 0))
                  (eigr f f' ((extChartAt (I 7) x₀ x₀) 0)) := by
  unfold sigmaV
  rw [gAtInv_mul_Vten_liftT7 hf_per hf' hf'' x₀]
  exact charpoly_coeff_4_diag7 _ _ _

lemma liftPer_coord0_eq {g : ℝ → ℝ} (hg : Function.Periodic g per) (x₀ : T7) :
    g ((extChartAt (I 7) x₀ x₀) 0) = liftPer g (x₀ 0) := by
  have hx : x₀ = (extChartAt (I 7) x₀).symm (extChartAt (I 7) x₀ x₀) :=
    ((extChartAt (I 7) x₀).left_inv (mem_extChartAt_source (I := I 7) x₀)).symm
  conv_rhs => rw [hx, extChartAt_T7_symm]
  exact (liftPer_coe hg _).symm

/-!
Section 4: Riemannian volume measure `μ` and integral reduction
-/

/-- Product Lebesgue measure on `T7`. -/
noncomputable def mu0 : Measure T7 :=
  Measure.pi (fun _ : Fin 7 => (volume : Measure S1))

/-- The Riemannian volume measure of `(T7, gMetric)`. -/
noncomputable def mu : Measure T7 :=
  mu0.withDensity (fun x => ENNReal.ofReal (liftPer aFn (x 0)))

lemma measurable_openChart_symm (a : ℝ) :
    Measurable ((AddCircle.openPartialHomeomorphCoe per a).symm : S1 → ℝ) :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco per a).measurable

lemma pi_restrict_univ_pi {α : Fin 7 → Type*} [∀ i, MeasurableSpace (α i)]
    (ν : ∀ i, Measure (α i)) [∀ i, SigmaFinite (ν i)]
    (s : ∀ i, Set (α i)) (_hs : ∀ i, MeasurableSet (s i)) :
    (Measure.pi ν).restrict (Set.univ.pi s) = Measure.pi (fun i => (ν i).restrict (s i)) := by
  symm
  refine Measure.pi_eq fun t ht => ?_
  have hint : Set.univ.pi t ∩ Set.univ.pi s = Set.univ.pi (fun i => t i ∩ s i) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_true_left]
    exact forall_and.symm
  rw [Measure.restrict_apply (MeasurableSet.univ_pi ht), hint, Measure.pi_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Measure.restrict_apply (ht i)]

lemma volume_addCircle_openChart (a : ℝ) :
    ((volume : Measure S1).restrict ({((a : ℝ) : S1)}ᶜ)).map
      (AddCircle.openPartialHomeomorphCoe per a).symm =
    (volume : Measure ℝ).restrict (Set.Ioo a (a + per)) := by
  set e := (AddCircle.openPartialHomeomorphCoe per a).symm
  have hmeas_e : Measurable e := measurable_openChart_symm a
  ext s hs
  rw [Measure.map_apply hmeas_e hs, Measure.restrict_apply (hmeas_e hs),
      Measure.restrict_apply hs]
  have hIoo_ae : (volume : Measure ℝ).restrict (Set.Ioo a (a + per)) =
      (volume : Measure ℝ).restrict (Set.Ioc a (a + per)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hcoe_map : ((volume : Measure ℝ).restrict (Set.Ioo a (a + per))).map ((↑) : ℝ → S1) =
      (volume : Measure S1) := by
    rw [hIoo_ae]
    exact (AddCircle.measurePreserving_mk per a).map_eq
  rw [← hcoe_map, Measure.map_apply AddCircle.measurable_mk'
      ((hmeas_e hs).inter isClosed_singleton.isOpen_compl.measurableSet),
      Measure.restrict_apply (AddCircle.measurable_mk'
      ((hmeas_e hs).inter isClosed_singleton.isOpen_compl.measurableSet))]
  congr 1
  ext t
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨ht1, _⟩, ht2⟩
    have hlt : e ((t : ℝ) : S1) = t := (AddCircle.openPartialHomeomorphCoe per a).left_inv ht2
    rw [hlt] at ht1
    exact ⟨ht1, ht2⟩
  · rintro ⟨ht1, ht2⟩
    have hlt : e ((t : ℝ) : S1) = t := (AddCircle.openPartialHomeomorphCoe per a).left_inv ht2
    have hne : ((t : ℝ) : S1) ≠ ((a : ℝ) : S1) :=
      (AddCircle.openPartialHomeomorphCoe per a).map_source ht2
    exact ⟨⟨by rwa [hlt], hne⟩, ht2⟩

lemma mu0_map_torusChart (a : Fin 7 → ℝ) :
    (mu0.restrict (torusChart a).source).map (torusChart a) =
      (volume : Measure (E 7)).restrict (torusChart a).target := by
  set c : ∀ i : Fin 7, S1 → ℝ := fun i => (AddCircle.openPartialHomeomorphCoe per (a i)).symm
  have hc_meas : ∀ i, Measurable (c i) := fun i => measurable_openChart_symm (a i)
  have hpi_mp : MeasurePreserving (fun x : T7 => fun i => c i (x i))
      (Measure.pi fun i => (volume : Measure S1).restrict ({((a i : ℝ) : S1)}ᶜ))
      (Measure.pi fun i => (volume : Measure ℝ).restrict (Set.Ioo (a i) (a i + per))) := by
    refine measurePreserving_pi _ _ fun i => ?_
    exact ⟨hc_meas i, volume_addCircle_openChart (a i)⟩
  have hpi_src : mu0.restrict (torusChart a).source =
      Measure.pi fun i => (volume : Measure S1).restrict ({((a i : ℝ) : S1)}ᶜ) := by
    rw [torusChart_source, mu0, pi_restrict_univ_pi]
    intro i
    exact isClosed_singleton.isOpen_compl.measurableSet
  have hpi_tgt : (volume : Measure (Fin 7 → ℝ)).restrict
      (Set.univ.pi fun i => Set.Ioo (a i) (a i + per)) =
      Measure.pi fun i => (volume : Measure ℝ).restrict (Set.Ioo (a i) (a i + per)) := by
    change (Measure.pi fun _ : Fin 7 => (volume : Measure ℝ)).restrict _ = _
    rw [pi_restrict_univ_pi]
    intro i; exact isOpen_Ioo.measurableSet
  have hcomp : (torusChart a : T7 → E 7) = e7Equiv.symm ∘ (fun x : T7 => fun i => c i (x i)) := by
    ext x i
    simp [torusChart, e7Equiv, c]
  have hfun_meas : Measurable (fun x : T7 => fun i : Fin 7 => c i (x i)) :=
    measurable_pi_lambda _ fun i => (hc_meas i).comp (measurable_pi_apply i)
  rw [hpi_src, hcomp, ← Measure.map_map e7Equiv.symm.continuous.measurable hfun_meas,
      hpi_mp.map_eq, ← hpi_tgt]
  have hme : MeasurePreserving (e7Equiv.symm : (Fin 7 → ℝ) → E 7) volume volume := by
    have h0 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 7)).symm
    exact h0
  have hpre : (e7Equiv.symm : (Fin 7 → ℝ) → E 7) ⁻¹' (torusChart a).target =
      Set.univ.pi fun i => Set.Ioo (a i) (a i + per) := by
    ext z
    simp [torusChart_target, e7Equiv, Set.mem_pi]
  rw [← hpre]
  exact (hme.restrict_preimage_emb e7Equiv.symm.toHomeomorph.measurableEmbedding
    (torusChart a).target).map_eq

lemma isRiemannianVolume_mu : IsRiemannianVolume gMetric mu := by
  intro x₀
  rw [extChartAt_T7_eq]
  set e := torusChart (chartBase x₀)
  have he_meas : Measurable (e : T7 → E 7) := by
    have hcomp : (e : T7 → E 7) =
        e7Equiv.symm ∘ (fun x : T7 => fun i => (AddCircle.openPartialHomeomorphCoe per (chartBase x₀ i)).symm (x i)) := by
      ext x i; simp [e, torusChart, e7Equiv]
    rw [hcomp]
    exact e7Equiv.symm.continuous.measurable.comp
      (measurable_pi_lambda _ fun i => (measurable_openChart_symm (chartBase x₀ i)).comp (measurable_pi_apply i))
  have hdet_eq : ∀ z ∈ e.target,
      ENNReal.ofReal (Real.sqrt (coordMetric gMetric x₀ z).det) =
      ENNReal.ofReal (aFn (z 0)) := by
    intro z hz
    have hz' : z ∈ (extChartAt (I 7) x₀).target := by
      rw [extChartAt_T7_eq]; exact hz
    rw [coordMetric_gMetric_eq x₀ hz', Gmat, Matrix.det_diagonal]
    have hprod : (∏ i : Fin 7, if i = 1 then (aFn (z 0)) ^ 2 else 1) = (aFn (z 0)) ^ 2 := by
      simp
    rw [hprod, Real.sqrt_sq (aFn_pos (z 0)).le]
  have hdens : (mu.restrict e.source).map e =
      ((mu0.restrict e.source).map e).withDensity (fun z => ENNReal.ofReal (aFn (z 0))) := by
    unfold mu
    rw [restrict_withDensity e.open_source.measurableSet]
    ext s hs
    have ha_e7 : Measurable (fun z : E 7 => ENNReal.ofReal (aFn (z 0))) :=
      ENNReal.measurable_ofReal.comp (aFn_smooth.continuous.comp (coordCLM 0).continuous).measurable
    rw [Measure.map_apply he_meas hs,
        withDensity_apply _ (he_meas hs),
        withDensity_apply _ hs,
        setLIntegral_map hs ha_e7 he_meas,
        Measure.restrict_restrict (he_meas hs)]
    refine setLIntegral_congr_fun ((he_meas hs).inter e.open_source.measurableSet) fun x hx => ?_
    have hsymm : e.symm (e x) = x := e.left_inv hx.2
    have hx0 : x 0 = (((e x) 0 : ℝ) : S1) := by
      conv_lhs => rw [← hsymm, torusChart_symm_apply]
      rfl
    rw [hx0, liftPer_coe aFn_per]
  change (mu.restrict e.source).map e = _
  rw [hdens, mu0_map_torusChart]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with z hz
  exact (hdet_eq z hz).symm

lemma integral_T7_coord0 {F : ℝ → ℝ} (hF_per : Function.Periodic F per)
    (hF_cont : Continuous F) :
    ∫ x : T7, liftT7 F x ∂mu = per ^ 6 * ∫ t in (0 : ℝ)..per, F t * aFn t := by
  have ha_cont : Continuous (liftPer aFn) := continuous_liftPer aFn_per aFn_smooth.continuous
  have hF_S1_cont : Continuous (liftPer F) := continuous_liftPer hF_per hF_cont
  have hdens_meas : Measurable (fun x : T7 => ENNReal.ofReal (liftPer aFn (x 0))) :=
    ENNReal.measurable_ofReal.comp (ha_cont.comp (continuous_apply 0)).measurable
  unfold mu
  rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hsmul : (fun x : T7 => (ENNReal.ofReal (liftPer aFn (x 0))).toReal • liftT7 F x) =
      fun x : T7 => liftPer F (x 0) * liftPer aFn (x 0) := by
    ext x
    have ha_nn : 0 ≤ liftPer aFn (x 0) := by
      rcases QuotientAddGroup.mk_surjective (x 0) with ⟨t, ht⟩
      rw [← ht, liftPer_coe aFn_per]
      exact (aFn_pos t).le
    simp only [ENNReal.toReal_ofReal ha_nn, smul_eq_mul, liftT7, mul_comm]
  rw [hsmul]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 7 => (volume : Measure S1)) (0 : Fin 7)
  have hsplit : ∫ x : T7, liftPer F (x 0) * liftPer aFn (x 0) ∂mu0 =
      ∫ p : S1 × (Fin 6 → S1), liftPer F p.1 * liftPer aFn p.1
        ∂((volume : Measure S1).prod (Measure.pi fun _ : Fin 6 => (volume : Measure S1))) := by
    unfold mu0
    rw [← hmp.integral_comp' (g := fun p : S1 × (Fin 6 → S1) => liftPer F p.1 * liftPer aFn p.1)]
    rfl
  rw [hsplit]
  have hint_prod : Integrable (fun p : S1 × (Fin 6 → S1) => liftPer F p.1 * liftPer aFn p.1)
      ((volume : Measure S1).prod (Measure.pi fun _ : Fin 6 => (volume : Measure S1))) :=
    ((hF_S1_cont.mul ha_cont).comp continuous_fst).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hint_prod]
  simp only [integral_const, smul_eq_mul]
  have hvol6 : ((Measure.pi fun _ : Fin 6 => (volume : Measure S1)).real Set.univ) = per ^ 6 := by
    rw [Measure.real, Measure.pi_univ]
    simp [per, AddCircle.measure_univ, ENNReal.toReal_ofReal Real.pi_pos.le]
  rw [hvol6, integral_const_mul]
  congr 1
  rw [← AddCircle.intervalIntegral_preimage per 0 (fun y => liftPer F y * liftPer aFn y)]
  simp only [zero_add]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [liftPer_coe hF_per, liftPer_coe aFn_per]

/-!
Section 5: Disproof via `φ₁ ≡ 1` (forcing `c = 1`) and `φ₂(t) = 4 cos² t + cos t - 2`
-/

/-- The unperturbed `σ₃(λ(V))` at `v = 1`. -/
noncomputable def sig3Zero (t : ℝ) : ℝ :=
  -35 * (Real.cos t) ^ 3 / (1728 * (aFn t) ^ 3)

lemma sig3Zero_per : Function.Periodic sig3Zero per := by
  intro t; simp [sig3Zero, aFn_per t, per, Real.cos_add_two_pi]

lemma sig3Zero_cont : Continuous sig3Zero := by
  unfold sig3Zero
  exact (continuous_const.mul (Real.continuous_cos.pow 3)).div
    (continuous_const.mul (aFn_smooth.continuous.pow 3))
    (fun t => mul_ne_zero (by norm_num) (pow_ne_zero 3 (aFn_ne_zero t)))

lemma sig3_const (s : ℝ) (t : ℝ) :
    sig3Formula (eig0 (fun _ => s) (fun _ => 0) (fun _ => 0) t)
                (eig1 (fun _ => s) (fun _ => 0) t)
                (eigr (fun _ => s) (fun _ => 0) t) =
      s ^ 3 * sig3Zero t := by
  have ha : aFn t ≠ 0 := aFn_ne_zero t
  simp only [sig3Formula, eig0, eig1, eigr, sig3Zero, KFn]
  by_cases hs : s = 0
  · subst hs; simp
  · field_simp [ha, hs]; ring

lemma sig3Zero_lt_one (t : ℝ) : sig3Zero t < 1 := by
  unfold sig3Zero
  have ha1 : 1 ≤ aFn t := aFn_ge_one t
  have ha3 : 1 ≤ (aFn t) ^ 3 := one_le_pow₀ ha1
  have hc1 : -1 ≤ Real.cos t := Real.neg_one_le_cos t
  have hc2 : Real.cos t ≤ 1 := Real.cos_le_one t
  have hc3 : -(1 : ℝ) ≤ (Real.cos t) ^ 3 := by nlinarith [sq_nonneg (Real.cos t)]
  rw [div_lt_one (by positivity)]
  nlinarith

lemma integral_sig3Zero_sub_one_lt_zero :
    ∫ t in (0 : ℝ)..per, (sig3Zero t - 1) * aFn t < 0 := by
  have hcont : Continuous (fun t => (1 - sig3Zero t) * aFn t) :=
    (continuous_const.sub sig3Zero_cont).mul aFn_smooth.continuous
  have hpos : 0 < ∫ t in (0 : ℝ)..per, (1 - sig3Zero t) * aFn t := by
    refine intervalIntegral.integral_pos Real.two_pi_pos hcont.continuousOn
      (fun t _ => mul_nonneg (by linarith [sig3Zero_lt_one t]) (aFn_pos t).le)
      ⟨0, ⟨le_refl 0, Real.two_pi_pos.le⟩, mul_pos (by linarith [sig3Zero_lt_one 0]) (aFn_pos 0)⟩
  have hneg : ∫ t in (0 : ℝ)..per, (sig3Zero t - 1) * aFn t =
      -(∫ t in (0 : ℝ)..per, (1 - sig3Zero t) * aFn t) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ => by ring
  linarith

/-- Step A: Testing `v = 1`, `φ = 1` forces `c = 1`. -/
lemma c_eq_one {c : ℝ}
    (h1 : HasDerivAt (fun t : ℝ => Jfun gMetric mu 3 (fun _ => (1 : ℝ) + t * 1))
      (c * ∫ x : T7, (Lop gMetric 3 (fun _ => (1 : ℝ)) x -
        (1 : ℝ) ^ (((7 : ℝ) + 2) / ((7 : ℝ) - 2))) * 1 ∂mu) 0) :
    c = 1 := by
  set I1 : ℝ := ∫ t in (0 : ℝ)..per, sig3Zero t * aFn t with hI1_def
  set I0 : ℝ := ∫ t in (0 : ℝ)..per, 1 * aFn t with hI0_def
  have hJ_eq : ∀ t : ℝ, -1 / 2 < t →
      Jfun gMetric mu 3 (fun _ => (1 : ℝ) + t * 1) =
        per ^ 6 * ((5 / 2 : ℝ) * (1 + t) ^ ((2 : ℝ) / 5) * I1 -
          (5 / 14 : ℝ) * (1 + t) ^ ((14 : ℝ) / 5) * I0) := by
    intro t ht
    have ht_pos : 0 < 1 + t := by linarith
    have hconst_fn : (fun _ : T7 => (1 : ℝ) + t * 1) = liftT7 (fun _ => 1 + t) := by
      ext x; simp [liftT7, liftPer, AddCircle.liftIco]
    rw [hconst_fn]
    unfold Jfun
    simp only [Nat.cast_ofNat]
    have h1_int : ∫ x : T7, (liftT7 (fun _ => 1 + t) x) ^
        (2 * (7 : ℝ) / ((7 : ℝ) - 2) - (3 : ℝ) * (((7 : ℝ) + 2) / ((7 : ℝ) - 2))) *
        sigmaV gMetric 3 (liftT7 (fun _ => 1 + t)) x ∂mu =
        (1 + t) ^ ((2 : ℝ) / 5) * (per ^ 6 * I1) := by
      have hEq : (fun x : T7 => (liftT7 (fun _ => 1 + t) x) ^
          (2 * (7 : ℝ) / ((7 : ℝ) - 2) - (3 : ℝ) * (((7 : ℝ) + 2) / ((7 : ℝ) - 2))) *
          sigmaV gMetric 3 (liftT7 (fun _ => 1 + t)) x) =
          fun x : T7 => (1 + t) ^ ((2 : ℝ) / 5) * liftT7 sig3Zero x := by
        ext x
        rw [sigmaV_liftT7 (fun _ => rfl) (fun s => hasDerivAt_const s (1 + t))
            (fun s => hasDerivAt_const s (0 : ℝ)) x, sig3_const,
            liftPer_coord0_eq sig3Zero_per x]
        have hlt : liftT7 (fun _ => 1 + t) x = 1 + t := by simp [liftT7, liftPer, AddCircle.liftIco]
        rw [hlt]
        have hexp : 2 * (7 : ℝ) / ((7 : ℝ) - 2) - (3 : ℝ) * (((7 : ℝ) + 2) / ((7 : ℝ) - 2)) =
            -(13 : ℝ) / 5 := by norm_num
        rw [hexp, ← Real.rpow_natCast (1 + t) 3, ← mul_assoc, ← Real.rpow_add ht_pos]
        have hadd : -(13 : ℝ) / 5 + (3 : ℕ) = (2 : ℝ) / 5 := by norm_num
        rw [hadd]
        rfl
      rw [hEq, integral_const_mul, integral_T7_coord0 sig3Zero_per sig3Zero_cont]
    have h2_int : ∫ x : T7, (liftT7 (fun _ => 1 + t) x) ^
        (2 * (7 : ℝ) / ((7 : ℝ) - 2)) ∂mu =
        (1 + t) ^ ((14 : ℝ) / 5) * (per ^ 6 * I0) := by
      have hEq : (fun x : T7 => (liftT7 (fun _ => 1 + t) x) ^ (2 * (7 : ℝ) / ((7 : ℝ) - 2))) =
          fun x : T7 => (1 + t) ^ ((14 : ℝ) / 5) * liftT7 (fun _ => 1) x := by
        ext x
        have hlt : liftT7 (fun _ => 1 + t) x = 1 + t := by simp [liftT7, liftPer, AddCircle.liftIco]
        have hlt1 : liftT7 (fun _ => (1 : ℝ)) x = 1 := by simp [liftT7, liftPer, AddCircle.liftIco]
        rw [hlt, hlt1, mul_one]
        norm_num
      rw [hEq, integral_const_mul, integral_T7_coord0 (fun _ => rfl) continuous_const]
    rw [h1_int, h2_int]
    norm_num
    ring
  have hderiv_calc : HasDerivAt (fun t : ℝ => Jfun gMetric mu 3 (fun _ => (1 : ℝ) + t * 1))
      (per ^ 6 * (I1 - I0)) 0 := by
    have hev : (fun t : ℝ => Jfun gMetric mu 3 (fun _ => (1 : ℝ) + t * 1)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => per ^ 6 * ((5 / 2 : ℝ) * (1 + t) ^ ((2 : ℝ) / 5) * I1 -
          (5 / 14 : ℝ) * (1 + t) ^ ((14 : ℝ) / 5) * I0) := by
      filter_upwards [Ioi_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)] with t ht
      exact hJ_eq t ht
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hd_lin : HasDerivAt (fun t : ℝ => 1 + t) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add 1
    have hd1 : HasDerivAt (fun t : ℝ => (1 + t) ^ ((2 : ℝ) / 5)) ((2 : ℝ) / 5) 0 := by
      have h := hd_lin.rpow_const (p := (2 : ℝ) / 5) (Or.inl (by norm_num))
      exact h.congr_deriv (by norm_num)
    have hd2 : HasDerivAt (fun t : ℝ => (1 + t) ^ ((14 : ℝ) / 5)) ((14 : ℝ) / 5) 0 := by
      have h := hd_lin.rpow_const (p := (14 : ℝ) / 5) (Or.inl (by norm_num))
      exact h.congr_deriv (by norm_num)
    have hcomb := (((hd1.const_mul (5 / 2 : ℝ)).mul_const I1).sub
      ((hd2.const_mul (5 / 14 : ℝ)).mul_const I0)).const_mul (per ^ 6)
    exact hcomb.congr_deriv (by ring)
  have hrhs_eq : ∫ x : T7, (Lop gMetric 3 (fun _ => (1 : ℝ)) x -
      (1 : ℝ) ^ (((7 : ℝ) + 2) / ((7 : ℝ) - 2))) * 1 ∂mu = per ^ 6 * (I1 - I0) := by
    have hsub_per : Function.Periodic (fun t => sig3Zero t - 1) per :=
      sig3Zero_per.sub (fun _ => rfl)
    have hEq : (fun x : T7 => (Lop gMetric 3 (fun _ => (1 : ℝ)) x -
        (1 : ℝ) ^ (((7 : ℝ) + 2) / ((7 : ℝ) - 2))) * 1) =
        liftT7 (fun t => sig3Zero t - 1) := by
      ext x
      have hconst1 : (fun _ : T7 => (1 : ℝ)) = liftT7 (fun _ => 1) := by
        ext y; simp [liftT7, liftPer, AddCircle.liftIco]
      unfold Lop
      rw [hconst1, sigmaV_liftT7 (fun _ => rfl) (fun s => hasDerivAt_const s 1)
          (fun s => hasDerivAt_const s 0) x, sig3_const, liftPer_coord0_eq sig3Zero_per x]
      have hlt : liftT7 (fun _ => (1 : ℝ)) x = 1 := by simp [liftT7, liftPer, AddCircle.liftIco]
      rw [hlt]
      rcases QuotientAddGroup.mk_surjective (x 0) with ⟨t, ht⟩
      simp only [liftT7, ← ht, liftPer_coe hsub_per, liftPer_coe sig3Zero_per]
      simp
    rw [hEq, integral_T7_coord0 hsub_per (sig3Zero_cont.sub continuous_const)]
    congr 1
    have hi1 : IntervalIntegrable (fun t => sig3Zero t * aFn t) volume 0 per :=
      (sig3Zero_cont.mul aFn_smooth.continuous).intervalIntegrable 0 per
    have hi0 : IntervalIntegrable (fun t => (1 : ℝ) * aFn t) volume 0 per :=
      (continuous_const.mul aFn_smooth.continuous).intervalIntegrable 0 per
    rw [hI1_def, hI0_def, ← intervalIntegral.integral_sub hi1 hi0]
    refine intervalIntegral.integral_congr fun t _ => by ring
  have huniq := h1.unique hderiv_calc
  rw [hrhs_eq] at huniq
  have hne : per ^ 6 * (I1 - I0) ≠ 0 := by
    have hneg : I1 - I0 < 0 := by
      have hi1 : IntervalIntegrable (fun t => sig3Zero t * aFn t) volume 0 per :=
        (sig3Zero_cont.mul aFn_smooth.continuous).intervalIntegrable 0 per
      have hi0 : IntervalIntegrable (fun t => (1 : ℝ) * aFn t) volume 0 per :=
        (continuous_const.mul aFn_smooth.continuous).intervalIntegrable 0 per
      have hsub_int : I1 - I0 = ∫ t in (0 : ℝ)..per, (sig3Zero t - 1) * aFn t := by
        rw [hI1_def, hI0_def, ← intervalIntegral.integral_sub hi1 hi0]
        refine intervalIntegral.integral_congr fun t _ => by ring
      rw [hsub_int]
      exact integral_sig3Zero_sub_one_lt_zero
    exact mul_ne_zero (pow_ne_zero 6 Real.two_pi_pos.ne') hneg.ne
  exact mul_right_cancel₀ hne (by simpa using huniq)

/-- Test variation `φ₀(t) = 4 cos² t + cos t - 2 = cos t + 2 cos(2t)`. -/
noncomputable def phi0 (t : ℝ) : ℝ := 4 * (Real.cos t) ^ 2 + Real.cos t - 2
noncomputable def phi0' (t : ℝ) : ℝ := -8 * Real.cos t * Real.sin t - Real.sin t
noncomputable def phi0'' (t : ℝ) : ℝ := 8 * (Real.sin t) ^ 2 - 8 * (Real.cos t) ^ 2 - Real.cos t

lemma phi0_per : Function.Periodic phi0 per := by
  intro t; simp [phi0, per, Real.cos_add_two_pi]

lemma phi0_smooth : ContDiff ℝ ∞ phi0 :=
  ((contDiff_const.mul (Real.contDiff_cos.pow 2)).add Real.contDiff_cos).sub contDiff_const

lemma phi0'_cont : Continuous phi0' := by
  unfold phi0'
  exact ((continuous_const.mul Real.continuous_cos).mul Real.continuous_sin).sub Real.continuous_sin

lemma phi0''_cont : Continuous phi0'' := by
  unfold phi0''
  exact ((continuous_const.mul (Real.continuous_sin.pow 2)).sub
    (continuous_const.mul (Real.continuous_cos.pow 2))).sub Real.continuous_cos

lemma hasDerivAt_phi0 (t : ℝ) : HasDerivAt phi0 (phi0' t) t := by
  have h : HasDerivAt (fun x => 4 * (Real.cos x) ^ 2 + Real.cos x - 2)
      (4 * (2 * (Real.cos t) ^ 1 * (-Real.sin t)) + (-Real.sin t)) t :=
    ((((Real.hasDerivAt_cos t).pow 2).const_mul 4).add (Real.hasDerivAt_cos t)).sub_const 2
  exact h.congr_deriv (by unfold phi0'; ring)

lemma hasDerivAt_phi0' (t : ℝ) : HasDerivAt phi0' (phi0'' t) t := by
  have h : HasDerivAt (fun x => -8 * Real.cos x * Real.sin x - Real.sin x)
      (-8 * (-Real.sin t * Real.sin t + Real.cos t * Real.cos t) - Real.cos t) t := by
    have h1 := (((Real.hasDerivAt_cos t).const_mul (-8)).mul (Real.hasDerivAt_sin t)).sub
      (Real.hasDerivAt_sin t)
    exact h1.congr_deriv (by ring)
  exact h.congr_deriv (by unfold phi0''; ring)

lemma phi0_abs_le (t : ℝ) : |phi0 t| ≤ 7 := by
  unfold phi0
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  have h3 : (Real.cos t) ^ 2 ≤ 1 := by nlinarith
  have h4 : 0 ≤ (Real.cos t) ^ 2 := sq_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-- Perturbed function `v_s(t) = 1 + s * phi0 t`. -/
noncomputable def vs (s t : ℝ) : ℝ := 1 + s * phi0 t
noncomputable def vs' (s t : ℝ) : ℝ := s * phi0' t
noncomputable def vs'' (s t : ℝ) : ℝ := s * phi0'' t

lemma vs_pos {s : ℝ} (hs : |s| ≤ 1 / 14) (t : ℝ) : 1 / 2 ≤ vs s t := by
  unfold vs
  have h1 : |s * phi0 t| ≤ (1 / 14) * 7 := by
    rw [abs_mul]
    exact mul_le_mul hs (phi0_abs_le t) (abs_nonneg _) (by norm_num)
  have h2 := (abs_le.mp h1).1
  linarith

/-- The 1D integrand of `J(1 + s * phi0)` (up to the `(2π)^6` factor). -/
noncomputable def Jint (s t : ℝ) : ℝ :=
  ((5 / 2 : ℝ) * (vs s t) ^ (-(13 : ℝ) / 5) *
      sig3Formula (eig0 (vs s) (vs' s) (vs'' s) t)
                  (eig1 (vs s) (vs' s) t)
                  (eigr (vs s) (vs' s) t) -
    (5 / 14 : ℝ) * (vs s t) ^ ((14 : ℝ) / 5)) * aFn t

/-- Exact `s`-derivative of `Jint s t` at arbitrary `s` with `|s| ≤ 1/14`. -/
noncomputable def dJint (s t : ℝ) : ℝ :=
  let v := vs s t
  let vp := vs' s t
  let L0 := eig0 (vs s) (vs' s) (vs'' s) t
  let L1 := eig1 (vs s) (vs' s) t
  let Lr := eigr (vs s) (vs' s) t
  let dL0 := -phi0'' t + (6 / 5 : ℝ) * (2 * vp * phi0' t * v - vp ^ 2 * phi0 t) / v ^ 2 +
      (5 / 12 : ℝ) * phi0 t * KFn t
  let dL1 := (Real.sin t / aFn t) * phi0' t -
      (1 / 5 : ℝ) * (2 * vp * phi0' t * v - vp ^ 2 * phi0 t) / v ^ 2 +
      (5 / 12 : ℝ) * phi0 t * KFn t
  let dLr := -(1 / 5 : ℝ) * (2 * vp * phi0' t * v - vp ^ 2 * phi0 t) / v ^ 2 -
      (1 / 12 : ℝ) * phi0 t * KFn t
  let dsig3 := (30 * Lr ^ 2 + 20 * Lr * (L0 + L1) + 5 * L0 * L1) * dLr +
      (10 * Lr ^ 2 + 5 * Lr * L1) * dL0 + (10 * Lr ^ 2 + 5 * Lr * L0) * dL1
  ((5 / 2 : ℝ) * ((-(13 : ℝ) / 5) * v ^ (-(13 : ℝ) / 5 - 1) * phi0 t * sig3Formula L0 L1 Lr +
      v ^ (-(13 : ℝ) / 5) * dsig3) -
    (5 / 14 : ℝ) * ((14 : ℝ) / 5 * v ^ ((14 : ℝ) / 5 - 1) * phi0 t)) * aFn t

lemma continuous_dJint_zero : Continuous (fun t => dJint 0 t) := by
  have hK : Continuous KFn := Real.continuous_cos.div aFn_smooth.continuous aFn_ne_zero
  have hL0 : Continuous (fun t => eig0 (vs 0) (vs' 0) (vs'' 0) t) := by
    have hEq : (fun t => eig0 (vs 0) (vs' 0) (vs'' 0) t) = fun t => (5 / 12 : ℝ) * KFn t := by
      ext t; simp [eig0, vs, vs', vs'']
    rw [hEq]; exact continuous_const.mul hK
  have hL1 : Continuous (fun t => eig1 (vs 0) (vs' 0) t) := by
    have hEq : (fun t => eig1 (vs 0) (vs' 0) t) = fun t => (5 / 12 : ℝ) * KFn t := by
      ext t; simp [eig1, vs, vs']
    rw [hEq]; exact continuous_const.mul hK
  have hLr : Continuous (fun t => eigr (vs 0) (vs' 0) t) := by
    have hEq : (fun t => eigr (vs 0) (vs' 0) t) = fun t => -(1 / 12 : ℝ) * KFn t := by
      ext t; simp [eigr, vs, vs']
    rw [hEq]; exact continuous_const.mul hK
  have hsig : Continuous (fun t => sig3Formula (eig0 (vs 0) (vs' 0) (vs'' 0) t)
      (eig1 (vs 0) (vs' 0) t) (eigr (vs 0) (vs' 0) t)) := by
    unfold sig3Formula
    exact ((continuous_const.mul (hLr.pow 3)).add
      ((continuous_const.mul (hLr.pow 2)).mul (hL0.add hL1))).add
      (((continuous_const.mul hLr).mul hL0).mul hL1)
  have hdL0 : Continuous (fun t => -phi0'' t + (5 / 12 : ℝ) * phi0 t * KFn t) :=
    phi0''_cont.neg.add ((continuous_const.mul phi0_smooth.continuous).mul hK)
  have hdL1 : Continuous (fun t => Real.sin t / aFn t * phi0' t + (5 / 12 : ℝ) * phi0 t * KFn t) :=
    ((Real.continuous_sin.div aFn_smooth.continuous aFn_ne_zero).mul phi0'_cont).add
      ((continuous_const.mul phi0_smooth.continuous).mul hK)
  have hdLr : Continuous (fun t => -((1 / 12 : ℝ) * phi0 t * KFn t)) :=
    ((continuous_const.mul phi0_smooth.continuous).mul hK).neg
  have hdsig : Continuous (fun t =>
      (30 * (eigr (vs 0) (vs' 0) t) ^ 2 +
        20 * eigr (vs 0) (vs' 0) t * (eig0 (vs 0) (vs' 0) (vs'' 0) t + eig1 (vs 0) (vs' 0) t) +
        5 * eig0 (vs 0) (vs' 0) (vs'' 0) t * eig1 (vs 0) (vs' 0) t) *
        (-((1 / 12 : ℝ) * phi0 t * KFn t)) +
      (10 * (eigr (vs 0) (vs' 0) t) ^ 2 +
        5 * eigr (vs 0) (vs' 0) t * eig1 (vs 0) (vs' 0) t) *
        (-phi0'' t + (5 / 12 : ℝ) * phi0 t * KFn t) +
      (10 * (eigr (vs 0) (vs' 0) t) ^ 2 +
        5 * eigr (vs 0) (vs' 0) t * eig0 (vs 0) (vs' 0) (vs'' 0) t) *
        (Real.sin t / aFn t * phi0' t + (5 / 12 : ℝ) * phi0 t * KFn t)) :=
    (((((continuous_const.mul (hLr.pow 2)).add
      ((continuous_const.mul hLr).mul (hL0.add hL1))).add
      ((continuous_const.mul hL0).mul hL1)).mul hdLr).add
      (((continuous_const.mul (hLr.pow 2)).add
        ((continuous_const.mul hLr).mul hL1)).mul hdL0)).add
      (((continuous_const.mul (hLr.pow 2)).add
        ((continuous_const.mul hLr).mul hL0)).mul hdL1)
  have hmain : Continuous (fun t =>
      ((5 / 2 : ℝ) * ((-(13 : ℝ) / 5) * phi0 t *
          sig3Formula (eig0 (vs 0) (vs' 0) (vs'' 0) t) (eig1 (vs 0) (vs' 0) t) (eigr (vs 0) (vs' 0) t) +
        ((30 * (eigr (vs 0) (vs' 0) t) ^ 2 +
          20 * eigr (vs 0) (vs' 0) t * (eig0 (vs 0) (vs' 0) (vs'' 0) t + eig1 (vs 0) (vs' 0) t) +
          5 * eig0 (vs 0) (vs' 0) (vs'' 0) t * eig1 (vs 0) (vs' 0) t) *
          (-((1 / 12 : ℝ) * phi0 t * KFn t)) +
        (10 * (eigr (vs 0) (vs' 0) t) ^ 2 +
          5 * eigr (vs 0) (vs' 0) t * eig1 (vs 0) (vs' 0) t) *
          (-phi0'' t + (5 / 12 : ℝ) * phi0 t * KFn t) +
        (10 * (eigr (vs 0) (vs' 0) t) ^ 2 +
          5 * eigr (vs 0) (vs' 0) t * eig0 (vs 0) (vs' 0) (vs'' 0) t) *
          (Real.sin t / aFn t * phi0' t + (5 / 12 : ℝ) * phi0 t * KFn t))) -
        (5 / 14 : ℝ) * ((14 : ℝ) / 5 * phi0 t)) * aFn t) :=
    ((continuous_const.mul (((continuous_const.mul phi0_smooth.continuous).mul hsig).add hdsig)).sub
      (continuous_const.mul (continuous_const.mul phi0_smooth.continuous))).mul aFn_smooth.continuous
  refine hmain.congr fun t => ?_
  dsimp only [dJint]
  simp only [vs, vs', zero_mul, add_zero, zero_pow two_ne_zero, mul_zero, zero_div,
    sub_zero, one_pow, Real.one_rpow, one_mul, mul_one]
  ring

lemma hasDerivAt_Jint {s : ℝ} (hs : |s| ≤ 1 / 14) (t : ℝ) :
    HasDerivAt (fun u => Jint u t) (dJint s t) s := by
  have hv_pos : 0 < vs s t := by linarith [vs_pos hs t]
  have hv_ne : vs s t ≠ 0 := hv_pos.ne'
  have hdv : HasDerivAt (fun u => vs u t) (phi0 t) s := by
    have h := ((hasDerivAt_id s).mul_const (phi0 t)).const_add 1
    exact h.congr_deriv (by ring)
  have hdvp : HasDerivAt (fun u => vs' u t) (phi0' t) s := by
    have h := (hasDerivAt_id s).mul_const (phi0' t)
    exact h.congr_deriv (by ring)
  have hdvpp : HasDerivAt (fun u => vs'' u t) (phi0'' t) s := by
    have h := (hasDerivAt_id s).mul_const (phi0'' t)
    exact h.congr_deriv (by ring)
  have hq : HasDerivAt (fun u => (vs' u t) ^ 2 / vs u t)
      ((2 * vs' s t * phi0' t * vs s t - (vs' s t) ^ 2 * phi0 t) / (vs s t) ^ 2) s := by
    have h1 : HasDerivAt (fun u => (vs' u t) ^ 2) (2 * vs' s t * phi0' t) s :=
      (hdvp.pow 2).congr_deriv (by ring)
    exact h1.div hdv hv_ne
  have hdL0 : HasDerivAt (fun u => eig0 (vs u) (vs' u) (vs'' u) t)
      (-phi0'' t + (6 / 5 : ℝ) * (2 * vs' s t * phi0' t * vs s t - (vs' s t) ^ 2 * phi0 t) / (vs s t) ^ 2 +
        (5 / 12 : ℝ) * phi0 t * KFn t) s := by
    have h := (hdvpp.neg.add (hq.const_mul (6 / 5 : ℝ))).add ((hdv.const_mul (5 / 12 : ℝ)).mul_const (KFn t))
    have hfun : (fun u => eig0 (vs u) (vs' u) (vs'' u) t) =
        fun u => -vs'' u t + (6 / 5 : ℝ) * ((vs' u t) ^ 2 / vs u t) + (5 / 12 : ℝ) * vs u t * KFn t := by
      ext u; unfold eig0; ring
    rw [hfun]
    exact h.congr_deriv (by ring)
  have hdL1 : HasDerivAt (fun u => eig1 (vs u) (vs' u) t)
      ((Real.sin t / aFn t) * phi0' t -
        (1 / 5 : ℝ) * (2 * vs' s t * phi0' t * vs s t - (vs' s t) ^ 2 * phi0 t) / (vs s t) ^ 2 +
        (5 / 12 : ℝ) * phi0 t * KFn t) s := by
    have h := ((hdvp.const_mul (Real.sin t / aFn t)).sub (hq.const_mul (1 / 5 : ℝ))).add
      ((hdv.const_mul (5 / 12 : ℝ)).mul_const (KFn t))
    have hfun : (fun u => eig1 (vs u) (vs' u) t) =
        fun u => (Real.sin t / aFn t) * vs' u t - (1 / 5 : ℝ) * ((vs' u t) ^ 2 / vs u t) +
          (5 / 12 : ℝ) * vs u t * KFn t := by
      ext u; unfold eig1; ring
    rw [hfun]
    exact h.congr_deriv (by ring)
  have hdLr : HasDerivAt (fun u => eigr (vs u) (vs' u) t)
      (-(1 / 5 : ℝ) * (2 * vs' s t * phi0' t * vs s t - (vs' s t) ^ 2 * phi0 t) / (vs s t) ^ 2 -
        (1 / 12 : ℝ) * phi0 t * KFn t) s := by
    have h := (hq.const_mul (-(1 / 5 : ℝ))).sub ((hdv.const_mul (1 / 12 : ℝ)).mul_const (KFn t))
    have hfun : (fun u => eigr (vs u) (vs' u) t) =
        fun u => -(1 / 5 : ℝ) * ((vs' u t) ^ 2 / vs u t) - (1 / 12 : ℝ) * vs u t * KFn t := by
      ext u; unfold eigr; ring
    rw [hfun]
    exact h.congr_deriv (by ring)
  have hdsig3 : HasDerivAt (fun u => sig3Formula
      (eig0 (vs u) (vs' u) (vs'' u) t) (eig1 (vs u) (vs' u) t) (eigr (vs u) (vs' u) t))
      ((30 * (eigr (vs s) (vs' s) t) ^ 2 +
        20 * eigr (vs s) (vs' s) t * (eig0 (vs s) (vs' s) (vs'' s) t + eig1 (vs s) (vs' s) t) +
        5 * eig0 (vs s) (vs' s) (vs'' s) t * eig1 (vs s) (vs' s) t) *
        (-(1 / 5 : ℝ) * (2 * vs' s t * phi0' t * vs s t - (vs' s t) ^ 2 * phi0 t) / (vs s t) ^ 2 -
          (1 / 12 : ℝ) * phi0 t * KFn t) +
       (10 * (eigr (vs s) (vs' s) t) ^ 2 +
        5 * eigr (vs s) (vs' s) t * eig1 (vs s) (vs' s) t) *
        (-phi0'' t + (6 / 5 : ℝ) * (2 * vs' s t * phi0' t * vs s t - (vs' s t) ^ 2 * phi0 t) / (vs s t) ^ 2 +
          (5 / 12 : ℝ) * phi0 t * KFn t) +
       (10 * (eigr (vs s) (vs' s) t) ^ 2 +
        5 * eigr (vs s) (vs' s) t * eig0 (vs s) (vs' s) (vs'' s) t) *
        ((Real.sin t / aFn t) * phi0' t -
          (1 / 5 : ℝ) * (2 * vs' s t * phi0' t * vs s t - (vs' s t) ^ 2 * phi0 t) / (vs s t) ^ 2 +
          (5 / 12 : ℝ) * phi0 t * KFn t)) s := by
    have h1 := ((hdLr.pow 3).const_mul 10).add
      (((hdLr.pow 2).const_mul 10).mul (hdL0.add hdL1))
    have h2 := h1.add (((hdLr.const_mul 5).mul hdL0).mul hdL1)
    refine h2.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
    ring
  have hrp1 : HasDerivAt (fun u => (vs u t) ^ (-(13 : ℝ) / 5))
      ((-(13 : ℝ) / 5) * (vs s t) ^ (-(13 : ℝ) / 5 - 1) * phi0 t) s :=
    (hdv.rpow_const (p := -(13 : ℝ) / 5) (Or.inl hv_ne)).congr_deriv (by ring)
  have hrp2 : HasDerivAt (fun u => (vs u t) ^ ((14 : ℝ) / 5))
      (((14 : ℝ) / 5) * (vs s t) ^ ((14 : ℝ) / 5 - 1) * phi0 t) s :=
    (hdv.rpow_const (p := (14 : ℝ) / 5) (Or.inl hv_ne)).congr_deriv (by ring)
  have hfinal := (((hrp1.mul hdsig3).const_mul (5 / 2 : ℝ)).sub (hrp2.const_mul (5 / 14 : ℝ))).mul_const (aFn t)
  have hfun : (fun u => Jint u t) = fun u =>
      ((5 / 2 : ℝ) * ((vs u t) ^ (-(13 : ℝ) / 5) *
          sig3Formula (eig0 (vs u) (vs' u) (vs'' u) t) (eig1 (vs u) (vs' u) t) (eigr (vs u) (vs' u) t)) -
        (5 / 14 : ℝ) * (vs u t) ^ ((14 : ℝ) / 5)) * aFn t := by
    ext u; unfold Jint; ring
  rw [hfun]
  exact hfinal.congr_deriv (by dsimp only [dJint])

/-- The periodic antiderivative `F(t)` for integration by parts. -/
noncomputable def Fanti (t : ℝ) : ℝ :=
  -25 * (8 * (Real.cos t) ^ 3 + (Real.cos t) ^ 2 - 2 * Real.cos t + 8) *
    Real.sin t * Real.cos t / (96 * (aFn t) ^ 2)

/-- The Euler-Lagrange discrepancy density `-25 * phi0(t)^2 / (24 * aFn(t)^3)`. -/
noncomputable def ELdens (t : ℝ) : ℝ :=
  -25 * (phi0 t) ^ 2 / (24 * (aFn t) ^ 3)

lemma hasDerivAt_Fanti (t : ℝ) :
    HasDerivAt Fanti (dJint 0 t - (sig3Zero t - 1) * phi0 t * aFn t - ELdens t) t := by
  have ha : aFn t ≠ 0 := aFn_ne_zero t
  have hnum : HasDerivAt
      (fun x => -25 * (8 * (Real.cos x) ^ 3 + (Real.cos x) ^ 2 - 2 * Real.cos x + 8) *
        Real.sin x * Real.cos x)
      ((-25 * (24 * (Real.cos t) ^ 2 * (-Real.sin t) + 2 * Real.cos t * (-Real.sin t) -
          2 * (-Real.sin t))) * Real.sin t * Real.cos t +
       (-25 * (8 * (Real.cos t) ^ 3 + (Real.cos t) ^ 2 - 2 * Real.cos t + 8)) *
          ((Real.cos t) ^ 2 - (Real.sin t) ^ 2)) t := by
    have hp : HasDerivAt (fun x => 8 * (Real.cos x) ^ 3 + (Real.cos x) ^ 2 - 2 * Real.cos x + 8)
        (24 * (Real.cos t) ^ 2 * (-Real.sin t) + 2 * Real.cos t * (-Real.sin t) - 2 * (-Real.sin t)) t := by
      have h1 := (((Real.hasDerivAt_cos t).pow 3).const_mul 8).add ((Real.hasDerivAt_cos t).pow 2)
      have h2 := (h1.sub ((Real.hasDerivAt_cos t).const_mul 2)).add_const 8
      exact h2.congr_deriv (by ring)
    have hsc : HasDerivAt (fun x => Real.sin x * Real.cos x) ((Real.cos t) ^ 2 - (Real.sin t) ^ 2) t :=
      ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    have hmul := (hp.const_mul (-25)).mul hsc
    have hfun : (fun x => -25 * (8 * (Real.cos x) ^ 3 + (Real.cos x) ^ 2 - 2 * Real.cos x + 8) *
        Real.sin x * Real.cos x) =
        fun x => (-25 * (8 * (Real.cos x) ^ 3 + (Real.cos x) ^ 2 - 2 * Real.cos x + 8)) *
          (Real.sin x * Real.cos x) := by ext x; ring
    rw [hfun]
    exact hmul.congr_deriv (by ring)
  have hden : HasDerivAt (fun x => 96 * (aFn x) ^ 2) (-192 * aFn t * Real.sin t) t :=
    ((hasDerivAt_aFn_sq t).const_mul 96).congr_deriv (by ring)
  have hq := hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 2 ha))
  refine hq.congr_deriv ?_
  dsimp only [dJint, vs, vs', vs'', eig0, eig1, eigr, sig3Formula, sig3Zero, ELdens,
    phi0, phi0', phi0'', KFn, aFn]
  simp only [zero_mul, add_zero, zero_pow two_ne_zero, zero_div, mul_zero, sub_zero,
    Real.one_rpow, one_mul, mul_one, one_pow]
  have ha' : 2 + Real.cos t ≠ 0 := ha
  set c := Real.cos t
  set s := Real.sin t
  have hs2 : s ^ 2 + c ^ 2 - 1 = 0 := by linarith [Real.sin_sq_add_cos_sq t]
  have hdiff :
      ((-25 * (24 * c ^ 2 * -s + 2 * c * -s - 2 * -s) * s * c +
          -25 * (8 * c ^ 3 + c ^ 2 - 2 * c + 8) * (c ^ 2 - s ^ 2)) * (96 * (2 + c) ^ 2) -
        -25 * (8 * c ^ 3 + c ^ 2 - 2 * c + 8) * s * c * (-192 * (2 + c) * s)) /
          (96 * (2 + c) ^ 2) ^ 2 -
      ((5 / 2 *
          (-13 / 5 * (4 * c ^ 2 + c - 2) *
              (10 * (-(1 / 12 * (c / (2 + c)))) ^ 3 +
                10 * (-(1 / 12 * (c / (2 + c)))) ^ 2 *
                  (5 / 12 * (c / (2 + c)) + 5 / 12 * (c / (2 + c))) +
                5 * -(1 / 12 * (c / (2 + c))) * (5 / 12 * (c / (2 + c))) *
                  (5 / 12 * (c / (2 + c)))) +
            ((30 * (-(1 / 12 * (c / (2 + c)))) ^ 2 +
                20 * -(1 / 12 * (c / (2 + c))) *
                  (5 / 12 * (c / (2 + c)) + 5 / 12 * (c / (2 + c))) +
                5 * (5 / 12 * (c / (2 + c))) * (5 / 12 * (c / (2 + c)))) *
                -(1 / 12 * (4 * c ^ 2 + c - 2) * (c / (2 + c))) +
              (10 * (-(1 / 12 * (c / (2 + c)))) ^ 2 +
                5 * -(1 / 12 * (c / (2 + c))) * (5 / 12 * (c / (2 + c)))) *
                (-(8 * s ^ 2 - 8 * c ^ 2 - c) +
                  5 / 12 * (4 * c ^ 2 + c - 2) * (c / (2 + c))) +
              (10 * (-(1 / 12 * (c / (2 + c)))) ^ 2 +
                5 * -(1 / 12 * (c / (2 + c))) * (5 / 12 * (c / (2 + c)))) *
                (s / (2 + c) * (-8 * c * s - s) +
                  5 / 12 * (4 * c ^ 2 + c - 2) * (c / (2 + c))))) -
        5 / 14 * (14 / 5 * (4 * c ^ 2 + c - 2))) * (2 + c) -
      (-35 * c ^ 3 / (1728 * (2 + c) ^ 3) - 1) * (4 * c ^ 2 + c - 2) * (2 + c) -
      -25 * (4 * c ^ 2 + c - 2) ^ 2 / (24 * (2 + c) ^ 3)) =
      (s ^ 2 + c ^ 2 - 1) * ((100 * c ^ 4 + 25 * c ^ 3 - 450 * c ^ 2 - 100 * c + 200) /
        (24 * (2 + c) ^ 4)) := by
    field_simp [ha']
    ring
  rw [hs2, zero_mul] at hdiff
  linarith

lemma integral_diff_lt_zero :
    ∫ t in (0 : ℝ)..per, (dJint 0 t - (sig3Zero t - 1) * phi0 t * aFn t) < 0 := by
  have hEL_cont : Continuous ELdens := by
    unfold ELdens
    exact (continuous_const.mul (phi0_smooth.continuous.pow 2)).div
      (continuous_const.mul (aFn_smooth.continuous.pow 3))
      (fun t => mul_ne_zero (by norm_num) (pow_ne_zero 3 (aFn_ne_zero t)))
  have hEL_neg : ∫ t in (0 : ℝ)..per, ELdens t < 0 := by
    have hpos : 0 < ∫ t in (0 : ℝ)..per, -ELdens t := by
      refine intervalIntegral.integral_pos Real.two_pi_pos hEL_cont.neg.continuousOn
        (fun t _ => ?_) ⟨0, ⟨le_refl 0, Real.two_pi_pos.le⟩, ?_⟩
      · unfold ELdens
        have ha3 : 0 < 24 * (aFn t) ^ 3 := by positivity [aFn_pos t]
        have : 0 ≤ 25 * (phi0 t) ^ 2 / (24 * (aFn t) ^ 3) := by positivity
        linarith [show -(-25 * (phi0 t) ^ 2 / (24 * (aFn t) ^ 3)) =
          25 * (phi0 t) ^ 2 / (24 * (aFn t) ^ 3) by ring]
      · unfold ELdens phi0 aFn
        simp [Real.cos_zero]
        norm_num
    rw [intervalIntegral.integral_neg] at hpos
    linarith
  have hd_cont : Continuous (fun t => dJint 0 t - (sig3Zero t - 1) * phi0 t * aFn t - ELdens t) :=
    (continuous_dJint_zero.sub (((sig3Zero_cont.sub continuous_const).mul phi0_smooth.continuous).mul
      aFn_smooth.continuous)).sub hEL_cont
  have hftc : ∫ t in (0 : ℝ)..per, (dJint 0 t - (sig3Zero t - 1) * phi0 t * aFn t - ELdens t) =
      Fanti per - Fanti 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_Fanti t)
      (hd_cont.intervalIntegrable 0 per)
  have hF0 : Fanti per - Fanti 0 = 0 := by
    simp [Fanti, per, Real.sin_two_pi, Real.sin_zero]
  rw [hF0] at hftc
  have hsplit : ∫ t in (0 : ℝ)..per, (dJint 0 t - (sig3Zero t - 1) * phi0 t * aFn t) =
      (∫ t in (0 : ℝ)..per, (dJint 0 t - (sig3Zero t - 1) * phi0 t * aFn t - ELdens t)) +
      ∫ t in (0 : ℝ)..per, ELdens t := by
    rw [← intervalIntegral.integral_add (hd_cont.intervalIntegrable 0 per) (hEL_cont.intervalIntegrable 0 per)]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hsplit, hftc, zero_add]
  exact hEL_neg

lemma Jfun_phi0_eq {s : ℝ} (hs : |s| ≤ 1 / 14) :
    Jfun gMetric mu 3 (fun x => (1 : ℝ) + s * liftT7 phi0 x) =
      per ^ 6 * ∫ t in (0 : ℝ)..per, Jint s t := by
  have hvs_per : Function.Periodic (vs s) per := by
    intro t; simp [vs, phi0_per t]
  have hvs_eq : (fun x : T7 => (1 : ℝ) + s * liftT7 phi0 x) = liftT7 (vs s) := by
    ext x
    rcases QuotientAddGroup.mk_surjective (x 0) with ⟨t, ht⟩
    simp only [liftT7, ← ht, liftPer_coe phi0_per, liftPer_coe hvs_per]
    rfl
  have hvs_d1 : ∀ t, HasDerivAt (vs s) (vs' s t) t := fun t =>
    (((hasDerivAt_phi0 t).const_mul s).const_add 1).congr_deriv (by unfold vs'; ring)
  have hvs_d2 : ∀ t, HasDerivAt (vs' s) (vs'' s t) t := fun t =>
    ((hasDerivAt_phi0' t).const_mul s).congr_deriv (by unfold vs''; ring)
  have hvs_pos : ∀ t, 0 < vs s t := fun t => by linarith [vs_pos hs t]
  have hvs_ne : ∀ t, vs s t ≠ 0 := fun t => (hvs_pos t).ne'
  have hvs_cont : Continuous (vs s) := continuous_const.add (continuous_const.mul phi0_smooth.continuous)
  have hvs'_cont : Continuous (vs' s) := continuous_const.mul phi0'_cont
  have hvs''_cont : Continuous (vs'' s) := continuous_const.mul phi0''_cont
  have hK_cont : Continuous KFn := Real.continuous_cos.div aFn_smooth.continuous aFn_ne_zero
  have hq_cont : Continuous (fun t => (vs' s t) ^ 2 / vs s t) :=
    (hvs'_cont.pow 2).div hvs_cont hvs_ne
  have hL0_cont : Continuous (eig0 (vs s) (vs' s) (vs'' s)) := by
    have h : Continuous (fun t => -vs'' s t + (6 / 5 : ℝ) * ((vs' s t) ^ 2 / vs s t) +
        (5 / 12 : ℝ) * vs s t * KFn t) :=
      (hvs''_cont.neg.add (continuous_const.mul hq_cont)).add
        ((continuous_const.mul hvs_cont).mul hK_cont)
    exact h.congr fun t => by unfold eig0; ring
  have hL1_cont : Continuous (eig1 (vs s) (vs' s)) := by
    have h : Continuous (fun t => (Real.sin t / aFn t) * vs' s t -
        (1 / 5 : ℝ) * ((vs' s t) ^ 2 / vs s t) + (5 / 12 : ℝ) * vs s t * KFn t) :=
      (((Real.continuous_sin.div aFn_smooth.continuous aFn_ne_zero).mul hvs'_cont).sub
        (continuous_const.mul hq_cont)).add ((continuous_const.mul hvs_cont).mul hK_cont)
    exact h.congr fun t => by unfold eig1; ring
  have hLr_cont : Continuous (eigr (vs s) (vs' s)) := by
    have h : Continuous (fun t => -(1 / 5 : ℝ) * ((vs' s t) ^ 2 / vs s t) -
        (1 / 12 : ℝ) * vs s t * KFn t) :=
      (continuous_const.mul hq_cont).sub ((continuous_const.mul hvs_cont).mul hK_cont)
    exact h.congr fun t => by unfold eigr; ring
  have hF1_per : Function.Periodic (fun t => (vs s t) ^ (-(13 : ℝ) / 5) *
      sig3Formula (eig0 (vs s) (vs' s) (vs'' s) t) (eig1 (vs s) (vs' s) t) (eigr (vs s) (vs' s) t)) per := by
    intro t
    have hcos : Real.cos (t + per) = Real.cos t := by simp [per, Real.cos_add_two_pi]
    have hsin : Real.sin (t + per) = Real.sin t := by simp [per, Real.sin_add_two_pi]
    simp [vs, vs', vs'', eig0, eig1, eigr, sig3Formula, KFn, aFn, phi0, phi0', phi0'', hcos, hsin]
  have hF1_cont : Continuous (fun t => (vs s t) ^ (-(13 : ℝ) / 5) *
      sig3Formula (eig0 (vs s) (vs' s) (vs'' s) t) (eig1 (vs s) (vs' s) t) (eigr (vs s) (vs' s) t)) := by
    have hsig : Continuous (fun t => sig3Formula (eig0 (vs s) (vs' s) (vs'' s) t)
        (eig1 (vs s) (vs' s) t) (eigr (vs s) (vs' s) t)) := by
      unfold sig3Formula
      exact ((continuous_const.mul (hLr_cont.pow 3)).add
        ((continuous_const.mul (hLr_cont.pow 2)).mul (hL0_cont.add hL1_cont))).add
        (((continuous_const.mul hLr_cont).mul hL0_cont).mul hL1_cont)
    exact (hvs_cont.rpow_const fun t => Or.inl (hvs_ne t)).mul hsig
  have hF2_per : Function.Periodic (fun t => (vs s t) ^ ((14 : ℝ) / 5)) per := by
    intro t; simp [hvs_per t]
  have hF2_cont : Continuous (fun t => (vs s t) ^ ((14 : ℝ) / 5)) :=
    hvs_cont.rpow_const fun t => Or.inl (hvs_ne t)
  rw [hvs_eq]
  unfold Jfun
  simp only [Nat.cast_ofNat]
  have hI1 : ∫ x : T7, (liftT7 (vs s) x) ^
      (2 * (7 : ℝ) / ((7 : ℝ) - 2) - (3 : ℝ) * (((7 : ℝ) + 2) / ((7 : ℝ) - 2))) *
      sigmaV gMetric 3 (liftT7 (vs s)) x ∂mu =
      per ^ 6 * ∫ t in (0 : ℝ)..per, (vs s t) ^ (-(13 : ℝ) / 5) *
        sig3Formula (eig0 (vs s) (vs' s) (vs'' s) t) (eig1 (vs s) (vs' s) t) (eigr (vs s) (vs' s) t) *
        aFn t := by
    have hEq : (fun x : T7 => (liftT7 (vs s) x) ^
        (2 * (7 : ℝ) / ((7 : ℝ) - 2) - (3 : ℝ) * (((7 : ℝ) + 2) / ((7 : ℝ) - 2))) *
        sigmaV gMetric 3 (liftT7 (vs s)) x) =
        liftT7 (fun t => (vs s t) ^ (-(13 : ℝ) / 5) *
          sig3Formula (eig0 (vs s) (vs' s) (vs'' s) t) (eig1 (vs s) (vs' s) t) (eigr (vs s) (vs' s) t)) := by
      ext x
      rw [sigmaV_liftT7 hvs_per hvs_d1 hvs_d2 x]
      have hexp : 2 * (7 : ℝ) / ((7 : ℝ) - 2) - (3 : ℝ) * (((7 : ℝ) + 2) / ((7 : ℝ) - 2)) =
          -(13 : ℝ) / 5 := by norm_num
      rw [hexp]
      have hx : x = (extChartAt (I 7) x).symm (extChartAt (I 7) x x) :=
        ((extChartAt (I 7) x).left_inv (mem_extChartAt_source (I := I 7) x)).symm
      set t₀ := (extChartAt (I 7) x x) 0
      have hx0 : x 0 = ((t₀ : ℝ) : S1) := by
        have h := congrFun hx 0
        rw [extChartAt_T7_symm] at h
        exact h
      simp only [liftT7, hx0, liftPer_coe hvs_per, liftPer_coe hF1_per]
    rw [hEq, integral_T7_coord0 hF1_per hF1_cont]
  have hI2 : ∫ x : T7, (liftT7 (vs s) x) ^ (2 * (7 : ℝ) / ((7 : ℝ) - 2)) ∂mu =
      per ^ 6 * ∫ t in (0 : ℝ)..per, (vs s t) ^ ((14 : ℝ) / 5) * aFn t := by
    have hEq : (fun x : T7 => (liftT7 (vs s) x) ^ (2 * (7 : ℝ) / ((7 : ℝ) - 2))) =
        liftT7 (fun t => (vs s t) ^ ((14 : ℝ) / 5)) := by
      ext x
      have hexp : 2 * (7 : ℝ) / ((7 : ℝ) - 2) = (14 : ℝ) / 5 := by norm_num
      rw [hexp]
      rcases QuotientAddGroup.mk_surjective (x 0) with ⟨t, ht⟩
      simp only [liftT7, ← ht, liftPer_coe hvs_per, liftPer_coe hF2_per]
    rw [hEq, integral_T7_coord0 hF2_per hF2_cont]
  rw [hI1, hI2]
  have hc1 : ((7 : ℝ) - 2) / (2 * (7 : ℝ) - 4 * (3 : ℝ)) = 5 / 2 := by norm_num
  have hc2 : ((7 : ℝ) - 2) / (2 * (7 : ℝ)) = 5 / 14 := by norm_num
  rw [hc1, hc2]
  have hlin : (5 / 2 : ℝ) * (per ^ 6 * ∫ t in (0 : ℝ)..per, (vs s t) ^ (-(13 : ℝ) / 5) *
        sig3Formula (eig0 (vs s) (vs' s) (vs'' s) t) (eig1 (vs s) (vs' s) t) (eigr (vs s) (vs' s) t) *
        aFn t) -
      (5 / 14 : ℝ) * (per ^ 6 * ∫ t in (0 : ℝ)..per, (vs s t) ^ ((14 : ℝ) / 5) * aFn t) =
      per ^ 6 * ((∫ t in (0 : ℝ)..per, (5 / 2 : ℝ) * ((vs s t) ^ (-(13 : ℝ) / 5) *
        sig3Formula (eig0 (vs s) (vs' s) (vs'' s) t) (eig1 (vs s) (vs' s) t) (eigr (vs s) (vs' s) t) *
        aFn t)) -
        ∫ t in (0 : ℝ)..per, (5 / 14 : ℝ) * ((vs s t) ^ ((14 : ℝ) / 5) * aFn t)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hlin]
  congr 1
  have hint1 : IntervalIntegrable (fun t => (5 / 2 : ℝ) * ((vs s t) ^ (-(13 : ℝ) / 5) *
      sig3Formula (eig0 (vs s) (vs' s) (vs'' s) t) (eig1 (vs s) (vs' s) t) (eigr (vs s) (vs' s) t) *
      aFn t)) volume 0 per :=
    (continuous_const.mul (hF1_cont.mul aFn_smooth.continuous)).intervalIntegrable 0 per
  have hint2 : IntervalIntegrable (fun t => (5 / 14 : ℝ) * ((vs s t) ^ ((14 : ℝ) / 5) * aFn t))
      volume 0 per :=
    (continuous_const.mul (hF2_cont.mul aFn_smooth.continuous)).intervalIntegrable 0 per
  rw [← intervalIntegral.integral_sub hint1 hint2]
  refine intervalIntegral.integral_congr fun t _ => ?_
  unfold Jint
  ring

/-- The compact parameter rectangle `[-1/14, 1/14] × [0, 2π]`. -/
noncomputable def Krect : Set (ℝ × ℝ) :=
  Set.Icc (-(1 / 14 : ℝ)) (1 / 14) ×ˢ Set.Icc (0 : ℝ) per

lemma continuousOn_Jint_and_dJint :
    ContinuousOn (fun p : ℝ × ℝ => Jint p.1 p.2) Krect ∧
    ContinuousOn (fun p : ℝ × ℝ => dJint p.1 p.2) Krect := by
  have hc_phi0 : Continuous (fun p : ℝ × ℝ => phi0 p.2) := phi0_smooth.continuous.comp continuous_snd
  have hc_phi0' : Continuous (fun p : ℝ × ℝ => phi0' p.2) := phi0'_cont.comp continuous_snd
  have hc_phi0'' : Continuous (fun p : ℝ × ℝ => phi0'' p.2) := phi0''_cont.comp continuous_snd
  have hc_aFn : Continuous (fun p : ℝ × ℝ => aFn p.2) := aFn_smooth.continuous.comp continuous_snd
  have hc_KFn : Continuous (fun p : ℝ × ℝ => KFn p.2) :=
    (Real.continuous_cos.comp continuous_snd).div hc_aFn (fun p => aFn_ne_zero p.2)
  have hc_vs : Continuous (fun p : ℝ × ℝ => vs p.1 p.2) :=
    continuous_const.add (continuous_fst.mul hc_phi0)
  have hc_vs' : Continuous (fun p : ℝ × ℝ => vs' p.1 p.2) := continuous_fst.mul hc_phi0'
  have hc_vs'' : Continuous (fun p : ℝ × ℝ => vs'' p.1 p.2) := continuous_fst.mul hc_phi0''
  have hne1 : ∀ p ∈ Krect, vs p.1 p.2 ≠ 0 := fun p hp => by
    have hs : |p.1| ≤ 1 / 14 := abs_le.mpr hp.1
    linarith [vs_pos hs p.2]
  have hc_q : ContinuousOn (fun p : ℝ × ℝ => (vs' p.1 p.2) ^ 2 / vs p.1 p.2) Krect :=
    (hc_vs'.pow 2).continuousOn.div hc_vs.continuousOn hne1
  have hc_dq : ContinuousOn (fun p : ℝ × ℝ =>
      (2 * vs' p.1 p.2 * phi0' p.2 * vs p.1 p.2 - (vs' p.1 p.2) ^ 2 * phi0 p.2) /
        (vs p.1 p.2) ^ 2) Krect :=
    ((((continuous_const.mul hc_vs').mul hc_phi0').mul hc_vs).sub
      ((hc_vs'.pow 2).mul hc_phi0)).continuousOn.div
      ((hc_vs.pow 2).continuousOn) (fun p hp => pow_ne_zero 2 (hne1 p hp))
  have hc_L0 : ContinuousOn (fun p : ℝ × ℝ => eig0 (vs p.1) (vs' p.1) (vs'' p.1) p.2) Krect := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ =>
        -vs'' p.1 p.2 + (6 / 5 : ℝ) * ((vs' p.1 p.2) ^ 2 / vs p.1 p.2) +
          (5 / 12 : ℝ) * vs p.1 p.2 * KFn p.2) Krect :=
      (hc_vs''.neg.continuousOn.add (continuousOn_const.mul hc_q)).add
        ((continuous_const.mul hc_vs).mul hc_KFn).continuousOn
    exact h1.congr fun p _ => by unfold eig0; ring
  have hc_L1 : ContinuousOn (fun p : ℝ × ℝ => eig1 (vs p.1) (vs' p.1) p.2) Krect := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ =>
        (Real.sin p.2 / aFn p.2) * vs' p.1 p.2 -
          (1 / 5 : ℝ) * ((vs' p.1 p.2) ^ 2 / vs p.1 p.2) +
          (5 / 12 : ℝ) * vs p.1 p.2 * KFn p.2) Krect :=
      ((((Real.continuous_sin.comp continuous_snd).div hc_aFn (fun p => aFn_ne_zero p.2)).mul hc_vs').continuousOn.sub
        (continuousOn_const.mul hc_q)).add ((continuous_const.mul hc_vs).mul hc_KFn).continuousOn
    exact h1.congr fun p _ => by unfold eig1; ring
  have hc_Lr : ContinuousOn (fun p : ℝ × ℝ => eigr (vs p.1) (vs' p.1) p.2) Krect := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ =>
        -(1 / 5 : ℝ) * ((vs' p.1 p.2) ^ 2 / vs p.1 p.2) -
          (1 / 12 : ℝ) * vs p.1 p.2 * KFn p.2) Krect :=
      (continuousOn_const.mul hc_q).sub ((continuous_const.mul hc_vs).mul hc_KFn).continuousOn
    exact h1.congr fun p _ => by unfold eigr; ring
  have hc_dL0 : ContinuousOn (fun p : ℝ × ℝ =>
      -phi0'' p.2 + (6 / 5 : ℝ) * (2 * vs' p.1 p.2 * phi0' p.2 * vs p.1 p.2 -
        (vs' p.1 p.2) ^ 2 * phi0 p.2) / (vs p.1 p.2) ^ 2 + (5 / 12 : ℝ) * phi0 p.2 * KFn p.2) Krect := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => -phi0'' p.2 +
        (6 / 5 : ℝ) * ((2 * vs' p.1 p.2 * phi0' p.2 * vs p.1 p.2 -
          (vs' p.1 p.2) ^ 2 * phi0 p.2) / (vs p.1 p.2) ^ 2) +
        (5 / 12 : ℝ) * phi0 p.2 * KFn p.2) Krect :=
      (hc_phi0''.neg.continuousOn.add (continuousOn_const.mul hc_dq)).add
        ((continuous_const.mul hc_phi0).mul hc_KFn).continuousOn
    exact h1.congr fun p _ => by ring
  have hc_dL1 : ContinuousOn (fun p : ℝ × ℝ =>
      (Real.sin p.2 / aFn p.2) * phi0' p.2 -
        (1 / 5 : ℝ) * (2 * vs' p.1 p.2 * phi0' p.2 * vs p.1 p.2 -
          (vs' p.1 p.2) ^ 2 * phi0 p.2) / (vs p.1 p.2) ^ 2 +
        (5 / 12 : ℝ) * phi0 p.2 * KFn p.2) Krect := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ =>
        (Real.sin p.2 / aFn p.2) * phi0' p.2 -
          (1 / 5 : ℝ) * ((2 * vs' p.1 p.2 * phi0' p.2 * vs p.1 p.2 -
            (vs' p.1 p.2) ^ 2 * phi0 p.2) / (vs p.1 p.2) ^ 2) +
          (5 / 12 : ℝ) * phi0 p.2 * KFn p.2) Krect :=
      ((((Real.continuous_sin.comp continuous_snd).div hc_aFn (fun p => aFn_ne_zero p.2)).mul hc_phi0').continuousOn.sub
        (continuousOn_const.mul hc_dq)).add ((continuous_const.mul hc_phi0).mul hc_KFn).continuousOn
    exact h1.congr fun p _ => by ring
  have hc_dLr : ContinuousOn (fun p : ℝ × ℝ =>
      -(1 / 5 : ℝ) * (2 * vs' p.1 p.2 * phi0' p.2 * vs p.1 p.2 -
        (vs' p.1 p.2) ^ 2 * phi0 p.2) / (vs p.1 p.2) ^ 2 -
        (1 / 12 : ℝ) * phi0 p.2 * KFn p.2) Krect := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ =>
        -(1 / 5 : ℝ) * ((2 * vs' p.1 p.2 * phi0' p.2 * vs p.1 p.2 -
          (vs' p.1 p.2) ^ 2 * phi0 p.2) / (vs p.1 p.2) ^ 2) -
          (1 / 12 : ℝ) * phi0 p.2 * KFn p.2) Krect :=
      (continuousOn_const.mul hc_dq).sub ((continuous_const.mul hc_phi0).mul hc_KFn).continuousOn
    exact h1.congr fun p _ => by ring
  have hc_sig3 : ContinuousOn (fun p : ℝ × ℝ =>
      sig3Formula (eig0 (vs p.1) (vs' p.1) (vs'' p.1) p.2)
        (eig1 (vs p.1) (vs' p.1) p.2) (eigr (vs p.1) (vs' p.1) p.2)) Krect := by
    unfold sig3Formula
    exact (((continuousOn_const.mul (hc_Lr.pow 3)).add
      ((continuousOn_const.mul (hc_Lr.pow 2)).mul (hc_L0.add hc_L1))).add
      (((continuousOn_const.mul hc_Lr).mul hc_L0).mul hc_L1))
  have hc_dsig3 : ContinuousOn (fun p : ℝ × ℝ =>
      (30 * (eigr (vs p.1) (vs' p.1) p.2) ^ 2 +
        20 * eigr (vs p.1) (vs' p.1) p.2 * (eig0 (vs p.1) (vs' p.1) (vs'' p.1) p.2 + eig1 (vs p.1) (vs' p.1) p.2) +
        5 * eig0 (vs p.1) (vs' p.1) (vs'' p.1) p.2 * eig1 (vs p.1) (vs' p.1) p.2) *
        (-(1 / 5 : ℝ) * (2 * vs' p.1 p.2 * phi0' p.2 * vs p.1 p.2 - (vs' p.1 p.2) ^ 2 * phi0 p.2) / (vs p.1 p.2) ^ 2 -
          (1 / 12 : ℝ) * phi0 p.2 * KFn p.2) +
      (10 * (eigr (vs p.1) (vs' p.1) p.2) ^ 2 +
        5 * eigr (vs p.1) (vs' p.1) p.2 * eig1 (vs p.1) (vs' p.1) p.2) *
        (-phi0'' p.2 + (6 / 5 : ℝ) * (2 * vs' p.1 p.2 * phi0' p.2 * vs p.1 p.2 - (vs' p.1 p.2) ^ 2 * phi0 p.2) / (vs p.1 p.2) ^ 2 +
          (5 / 12 : ℝ) * phi0 p.2 * KFn p.2) +
      (10 * (eigr (vs p.1) (vs' p.1) p.2) ^ 2 +
        5 * eigr (vs p.1) (vs' p.1) p.2 * eig0 (vs p.1) (vs' p.1) (vs'' p.1) p.2) *
        ((Real.sin p.2 / aFn p.2) * phi0' p.2 -
          (1 / 5 : ℝ) * (2 * vs' p.1 p.2 * phi0' p.2 * vs p.1 p.2 - (vs' p.1 p.2) ^ 2 * phi0 p.2) / (vs p.1 p.2) ^ 2 +
          (5 / 12 : ℝ) * phi0 p.2 * KFn p.2)) Krect :=
    (((((continuousOn_const.mul (hc_Lr.pow 2)).add
      ((continuousOn_const.mul hc_Lr).mul (hc_L0.add hc_L1))).add
      ((continuousOn_const.mul hc_L0).mul hc_L1)).mul hc_dLr).add
      (((continuousOn_const.mul (hc_Lr.pow 2)).add
        ((continuousOn_const.mul hc_Lr).mul hc_L1)).mul hc_dL0)).add
      (((continuousOn_const.mul (hc_Lr.pow 2)).add
        ((continuousOn_const.mul hc_Lr).mul hc_L0)).mul hc_dL1)
  have hc_rp1 : ContinuousOn (fun p : ℝ × ℝ => (vs p.1 p.2) ^ (-(13 : ℝ) / 5)) Krect :=
    hc_vs.continuousOn.rpow_const fun p hp => Or.inl (hne1 p hp)
  have hc_rp1' : ContinuousOn (fun p : ℝ × ℝ => (vs p.1 p.2) ^ (-(13 : ℝ) / 5 - 1)) Krect :=
    hc_vs.continuousOn.rpow_const fun p hp => Or.inl (hne1 p hp)
  have hc_rp2 : ContinuousOn (fun p : ℝ × ℝ => (vs p.1 p.2) ^ ((14 : ℝ) / 5)) Krect :=
    hc_vs.continuousOn.rpow_const fun p hp => Or.inl (hne1 p hp)
  have hc_rp2' : ContinuousOn (fun p : ℝ × ℝ => (vs p.1 p.2) ^ ((14 : ℝ) / 5 - 1)) Krect :=
    hc_vs.continuousOn.rpow_const fun p hp => Or.inl (hne1 p hp)
  constructor
  · unfold Jint
    exact (((continuousOn_const.mul hc_rp1).mul hc_sig3).sub (continuousOn_const.mul hc_rp2)).mul
      hc_aFn.continuousOn
  · unfold dJint
    exact ((continuousOn_const.mul
      ((((continuousOn_const.mul hc_rp1').mul hc_phi0.continuousOn).mul hc_sig3).add
        (hc_rp1.mul hc_dsig3))).sub
      (continuousOn_const.mul ((continuousOn_const.mul hc_rp2').mul hc_phi0.continuousOn))).mul
      hc_aFn.continuousOn

lemma exists_bound_dJint :
    ∃ M : ℝ, ∀ s ∈ Metric.ball (0 : ℝ) (1 / 14), ∀ t ∈ Set.Icc (0 : ℝ) per, ‖dJint s t‖ ≤ M := by
  have hK_comp : IsCompact Krect := isCompact_Icc.prod isCompact_Icc
  obtain ⟨_, hdJ_contOn⟩ := continuousOn_Jint_and_dJint
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hdJ_contOn
  refine ⟨M, fun s hs t ht => hM (s, t) ⟨?_, ht⟩⟩
  have h1 : |s| < 1 / 14 := by simpa [Real.dist_eq] using hs
  exact abs_le.mp h1.le

lemma continuousOn_Jint_slice {s : ℝ} (hs : s ∈ Metric.ball (0 : ℝ) (1 / 14)) :
    ContinuousOn (fun t => Jint s t) (Set.Icc (0 : ℝ) per) := by
  obtain ⟨hJ_contOn, _⟩ := continuousOn_Jint_and_dJint
  have h1 : |s| < 1 / 14 := by simpa [Real.dist_eq] using hs
  have hsI : s ∈ Set.Icc (-(1 / 14 : ℝ)) (1 / 14) := abs_le.mp h1.le
  have hpair : ContinuousOn (fun t : ℝ => (s, t)) (Set.Icc (0 : ℝ) per) :=
    (continuous_const.prodMk continuous_id).continuousOn
  exact ContinuousOn.comp (g := fun p : ℝ × ℝ => Jint p.1 p.2) (f := fun t : ℝ => (s, t))
    (s := Set.Icc (0 : ℝ) per) (t := Krect) hJ_contOn hpair (fun t ht => ⟨hsI, ht⟩)

lemma hasDerivAt_integral_Jint :
    HasDerivAt (fun x : ℝ => ∫ t in (0 : ℝ)..per, Jint x t) (∫ t in (0 : ℝ)..per, dJint 0 t) 0 := by
  obtain ⟨M, hM⟩ := exists_bound_dJint
  have hsub : Set.uIoc (0 : ℝ) per ⊆ Set.Icc (0 : ℝ) per := by
    rw [Set.uIoc_of_le Real.two_pi_pos.le]
    exact Set.Ioc_subset_Icc_self
  have h0ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (1 / 14) := by
    simp [Metric.mem_ball]
  have hF_meas : ∀ᶠ s in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (Jint s) (volume.restrict (Set.uIoc (0 : ℝ) per)) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 14 by norm_num)] with s hs
    exact ((continuousOn_Jint_slice hs).mono hsub).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (Jint 0) volume 0 per :=
    (continuousOn_Jint_slice h0ball).intervalIntegrable_of_Icc Real.two_pi_pos.le
  have hF'_meas : AEStronglyMeasurable (dJint 0) (volume.restrict (Set.uIoc (0 : ℝ) per)) :=
    continuous_dJint_zero.aestronglyMeasurable
  have h_bound : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) per →
      ∀ s ∈ Metric.ball (0 : ℝ) (1 / 14), ‖dJint s t‖ ≤ M :=
    ae_of_all _ fun t ht s hs => hM s hs t (hsub ht)
  have h_diff : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) per →
      ∀ s ∈ Metric.ball (0 : ℝ) (1 / 14), HasDerivAt (fun u => Jint u t) (dJint s t) s :=
    ae_of_all _ fun t _ s hs => by
      have h1 : |s| < 1 / 14 := by simpa [Real.dist_eq] using hs
      exact hasDerivAt_Jint h1.le t
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) (by norm_num)) hF_meas hF_int hF'_meas h_bound
    intervalIntegrable_const h_diff).2

lemma hasDerivAt_Jfun_phi0 :
    HasDerivAt (fun s : ℝ => Jfun gMetric mu 3 (fun x => (1 : ℝ) + s * liftT7 phi0 x))
      (per ^ 6 * ∫ t in (0 : ℝ)..per, dJint 0 t) 0 := by
  have hev : (fun s : ℝ => Jfun gMetric mu 3 (fun x => (1 : ℝ) + s * liftT7 phi0 x)) =ᶠ[𝓝 (0 : ℝ)]
      fun s => per ^ 6 * ∫ t in (0 : ℝ)..per, Jint s t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 14 by norm_num)] with s hs
    exact Jfun_phi0_eq (le_of_lt (by simpa [Real.dist_eq] using hs))
  exact (hasDerivAt_integral_Jint.const_mul (per ^ 6)).congr_of_eventuallyEq hev

end OMA.S_mo_462212.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462212.main) := by
  intro h
  obtain ⟨c, _, hall⟩ := h 7 (by norm_num) 3 (by norm_num) (by norm_num)
  open OMA.S_mo_462212 OMA.S_mo_462212.Disproof in
  have hbase := hall T7 gMetric isSmoothRiemannianMetric_gMetric mu isRiemannianVolume_mu
    (fun _ => (1 : ℝ)) contMDiff_const (fun _ => by norm_num)
  have h1 := hbase (fun _ => (1 : ℝ)) contMDiff_const
  simp only [Nat.cast_ofNat] at h1
  have hc : c = 1 := c_eq_one h1
  subst hc
  have hphi := hbase (liftT7 phi0) (contMDiff_liftT7 phi0_per phi0_smooth)
  simp only [Nat.cast_ofNat] at hphi
  have hcalc := hasDerivAt_Jfun_phi0
  have huniq := hphi.unique hcalc
  have hsub_per : Function.Periodic (fun t => (sig3Zero t - 1) * phi0 t) per :=
    (sig3Zero_per.sub (fun _ => rfl)).mul phi0_per
  have hrhs : ∫ x : T7, (Lop gMetric 3 (fun _ => (1 : ℝ)) x -
      (1 : ℝ) ^ (((7 : ℝ) + 2) / ((7 : ℝ) - 2))) * liftT7 phi0 x ∂mu =
      per ^ 6 * ∫ t in (0 : ℝ)..per, (sig3Zero t - 1) * phi0 t * aFn t := by
    have hEq : (fun x : T7 => (Lop gMetric 3 (fun _ => (1 : ℝ)) x -
        (1 : ℝ) ^ (((7 : ℝ) + 2) / ((7 : ℝ) - 2))) * liftT7 phi0 x) =
        liftT7 (fun t => (sig3Zero t - 1) * phi0 t) := by
      ext x
      have hconst1 : (fun _ : T7 => (1 : ℝ)) = liftT7 (fun _ => 1) := by
        ext y; simp [liftT7, liftPer, AddCircle.liftIco]
      unfold Lop
      rw [hconst1, sigmaV_liftT7 (fun _ => rfl) (fun s => hasDerivAt_const s 1)
          (fun s => hasDerivAt_const s 0) x, sig3_const, liftPer_coord0_eq sig3Zero_per x]
      have hlt : liftT7 (fun _ => (1 : ℝ)) x = 1 := by simp [liftT7, liftPer, AddCircle.liftIco]
      rw [hlt]
      rcases QuotientAddGroup.mk_surjective (x 0) with ⟨t, ht⟩
      simp only [liftT7, ← ht, liftPer_coe sig3Zero_per, liftPer_coe phi0_per,
        liftPer_coe hsub_per]
      simp
    rw [hEq]
    exact integral_T7_coord0 hsub_per ((sig3Zero_cont.sub continuous_const).mul phi0_smooth.continuous)
  rw [one_mul, hrhs] at huniq
  have hcancel : ∫ t in (0 : ℝ)..per, (sig3Zero t - 1) * phi0 t * aFn t =
      ∫ t in (0 : ℝ)..per, dJint 0 t :=
    mul_left_cancel₀ (pow_ne_zero 6 Real.two_pi_pos.ne') huniq
  have hzero : ∫ t in (0 : ℝ)..per, (dJint 0 t - (sig3Zero t - 1) * phi0 t * aFn t) = 0 := by
    have hi1 : IntervalIntegrable (fun t => dJint 0 t) volume 0 per :=
      continuous_dJint_zero.intervalIntegrable 0 per
    have hi2 : IntervalIntegrable (fun t => (sig3Zero t - 1) * phi0 t * aFn t) volume 0 per :=
      (((sig3Zero_cont.sub continuous_const).mul phi0_smooth.continuous).mul
        aFn_smooth.continuous).intervalIntegrable 0 per
    rw [intervalIntegral.integral_sub hi1 hi2, hcancel, sub_self]
  linarith [integral_diff_lt_zero]
