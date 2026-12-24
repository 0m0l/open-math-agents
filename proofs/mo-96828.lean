import OMAStatements.S_mo_96828

open Filter Set Topology MeasureTheory ContinuousAlternatingMap OMA.S_mo_96828

namespace OMA.S_mo_96828.Proof

noncomputable section

private lemma SmoothForm.ext {n k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin n → ℂ) X]
    {α β : SmoothForm n X k} (h : ∀ x, α.toFun x = β.toFun x) : α = β := by
  cases α; cases β; congr; funext x; exact h x

/-! ### Section 1: The flat complex 3-torus T3 = (R / Z)^6 -/

/-- The underlying space of the flat complex 3-torus. -/
abbrev T3 : Type := UnitAddTorus (Fin 6)

private local instance instMeasureSpaceUnitAddCircle : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

private local instance instIsProbabilityMeasureUnitAddCircle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Real-linear isomorphism C^3 -> R^6 sending z to (re z_0, im z_0, re z_1, im z_1, re z_2, im z_2). -/
def cToRLin : (Fin 3 → ℂ) ≃ₗ[ℝ] (Fin 6 → ℝ) where
  toFun z i :=
    if i.1 % 2 = 0 then (z ⟨i.1 / 2, by omega⟩).re
    else (z ⟨i.1 / 2, by omega⟩).im
  invFun x j := ⟨x ⟨2 * j.1, by omega⟩, x ⟨2 * j.1 + 1, by omega⟩⟩
  left_inv z := by
    ext j
    apply Complex.ext
    · simp only [Nat.mul_mod_right, ↓reduceIte]
      have h : (2 * j.1) / 2 = j.1 := by omega
      simp [h]
    · simp only [show (2 * j.1 + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]
      have h : (2 * j.1 + 1) / 2 = j.1 := by omega
      simp [h]
  right_inv x := by
    ext i
    by_cases h : i.1 % 2 = 0
    · simp only [h, ↓reduceIte]
      congr 1; apply Fin.ext; dsimp; omega
    · simp only [h, ↓reduceIte]
      congr 1; apply Fin.ext; dsimp; omega
  map_add' z₁ z₂ := by
    ext i; by_cases h : i.1 % 2 = 0 <;> simp [h]
  map_smul' r z := by
    ext i; by_cases h : i.1 % 2 = 0 <;> simp [h]

/-- Continuous real-linear equivalence C^3 <-> R^6. -/
def cToR : (Fin 3 → ℂ) ≃L[ℝ] (Fin 6 → ℝ) :=
  cToRLin.toContinuousLinearEquiv

/-- Quotient map R^6 -> T3. -/
def projR (x : Fin 6 → ℝ) : T3 :=
  fun i => (x i : UnitAddCircle)

/-- Quotient map C^3 -> T3. -/
def projT3 (z : Fin 3 → ℂ) : T3 :=
  projR (cToR z)

private lemma projR_continuous : Continuous projR :=
  continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_apply i)

private lemma projT3_continuous : Continuous projT3 :=
  projR_continuous.comp cToR.continuous

private lemma projR_surjective : Function.Surjective projR := by
  intro x
  refine ⟨fun i => (AddCircle.equivIco (1 : ℝ) 0 (x i)).1, ?_⟩
  ext i
  exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (x i)

private lemma projT3_surjective : Function.Surjective projT3 :=
  projR_surjective.comp cToR.surjective

/-- Open partial homeomorphism chart on T3 centered on the product of open intervals (a_i, a_i + 1). -/
def t3Chart (a : Fin 6 → ℝ) : OpenPartialHomeomorph T3 (Fin 3 → ℂ) where
  toFun x := cToR.symm (fun i => (AddCircle.equivIco (1 : ℝ) (a i) (x i)).1)
  invFun z := projT3 z
  source := {x : T3 | ∀ i : Fin 6, x i ≠ (a i : UnitAddCircle)}
  target := {z : Fin 3 → ℂ | ∀ i : Fin 6, cToR z i ∈ Set.Ioo (a i) (a i + 1)}
  map_source' x hx := by
    intro i
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a i)).map_target (hx i)
  map_target' z hz := by
    intro i
    exact (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a i)).map_source (hz i)
  left_inv' x hx := by
    ext i
    simp only [projT3, projR, ContinuousLinearEquiv.apply_symm_apply]
    exact (AddCircle.equivIco (1 : ℝ) (a i)).symm_apply_apply (x i)
  right_inv' z hz := by
    apply cToR.injective
    ext i
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    exact (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a i)).left_inv (hz i)
  open_source := by
    have heq : {x : T3 | ∀ i : Fin 6, x i ≠ (a i : UnitAddCircle)} =
        ⋂ i : Fin 6, {x : T3 | x i ≠ (a i : UnitAddCircle)} := by
      ext x; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun i => isOpen_ne.preimage (continuous_apply i)
  open_target := by
    have heq : {z : Fin 3 → ℂ | ∀ i : Fin 6, cToR z i ∈ Set.Ioo (a i) (a i + 1)} =
        ⋂ i : Fin 6, (fun z : Fin 3 → ℂ => cToR z i) ⁻¹' Set.Ioo (a i) (a i + 1) := by
      ext z; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage ((continuous_apply i).comp cToR.continuous)
  continuousOn_toFun := by
    refine cToR.symm.continuous.comp_continuousOn ?_
    refine continuousOn_pi.mpr fun i => ?_
    have hcont := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a i)).continuousOn_invFun
    exact hcont.comp (continuous_apply i).continuousOn fun x hx => hx i
  continuousOn_invFun := projT3_continuous.continuousOn

private def t3BaseFor (x : T3) : Fin 6 → ℝ :=
  fun i => (AddCircle.equivIco (1 : ℝ) 0 (x i)).1 - (1 / 2 : ℝ)

private lemma mem_t3Chart_source_baseFor (x : T3) : x ∈ (t3Chart (t3BaseFor x)).source := by
  intro i h
  have hx : ((AddCircle.equivIco (1 : ℝ) 0 (x i)).1 : UnitAddCircle) = x i :=
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (x i)
  rw [← hx] at h
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  rcases h with ⟨k, hk⟩
  simp only [t3BaseFor, zsmul_eq_mul, mul_one] at hk
  have h2 : (2 * k : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = -1)
  omega

/-- Complex ChartedSpace structure on T3. -/
instance instChartedSpaceT3 : ChartedSpace (Fin 3 → ℂ) T3 where
  atlas := Set.range t3Chart
  chartAt x := t3Chart (t3BaseFor x)
  mem_chart_source x := mem_t3Chart_source_baseFor x
  chart_mem_atlas x := ⟨t3BaseFor x, rfl⟩

/-- Any transition map between charts on T3 is locally a constant translation z |-> z + c. -/
private lemma t3Chart_trans_eventually_add (a a' : Fin 6 → ℝ) {z : Fin 3 → ℂ}
    (hz : z ∈ ((t3Chart a).symm.trans (t3Chart a')).source) :
    ∃ c : Fin 3 → ℂ, ((t3Chart a') ∘ (t3Chart a).symm) =ᶠ[𝓝 z] (fun w => w + c) := by
  have hU_open : IsOpen ((t3Chart a).symm.trans (t3Chart a')).source :=
    ((t3Chart a).symm.trans (t3Chart a')).open_source
  have hcont : ContinuousAt (fun w : Fin 3 → ℂ => cToR (t3Chart a' (projT3 w) - w)) z := by
    have h1 : ContinuousAt (fun w : Fin 3 → ℂ => t3Chart a' (projT3 w)) z :=
      ((t3Chart a').continuousOn_toFun.continuousAt
        ((t3Chart a').open_source.mem_nhds hz.2)).comp projT3_continuous.continuousAt
    exact cToR.continuous.continuousAt.comp (h1.sub continuousAt_id)
  have hball : ∀ᶠ w in 𝓝 z,
      ‖cToR (t3Chart a' (projT3 w) - w) - cToR (t3Chart a' (projT3 z) - z)‖ < (1 / 2 : ℝ) := by
    have hmem : Metric.ball (cToR (t3Chart a' (projT3 z) - z)) (1 / 2) ∈
        𝓝 (cToR (t3Chart a' (projT3 z) - z)) := Metric.ball_mem_nhds _ (by norm_num)
    filter_upwards [hcont.preimage_mem_nhds hmem] with w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  refine ⟨t3Chart a' (projT3 z) - z, ?_⟩
  filter_upwards [hU_open.mem_nhds hz, hball] with w hw hlt
  have hproj_w : projT3 (t3Chart a' (projT3 w)) = projT3 w :=
    (t3Chart a').left_inv hw.2
  have hproj_z : projT3 (t3Chart a' (projT3 z)) = projT3 z :=
    (t3Chart a').left_inv hz.2
  have heq : cToR (t3Chart a' (projT3 w) - w) = cToR (t3Chart a' (projT3 z) - z) := by
    ext i
    have hdw : ∃ kw : ℤ, cToR (t3Chart a' (projT3 w) - w) i = kw := by
      have hi : ((cToR (t3Chart a' (projT3 w)) i : ℝ) : UnitAddCircle) =
          ((cToR w i : ℝ) : UnitAddCircle) := congr_fun hproj_w i
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hi
      rcases hi with ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      simp only [map_sub, Pi.sub_apply, zsmul_eq_mul, mul_one, Int.cast_neg] at hk ⊢
      linarith
    have hdz : ∃ kz : ℤ, cToR (t3Chart a' (projT3 z) - z) i = kz := by
      have hi : ((cToR (t3Chart a' (projT3 z)) i : ℝ) : UnitAddCircle) =
          ((cToR z i : ℝ) : UnitAddCircle) := congr_fun hproj_z i
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at hi
      rcases hi with ⟨k, hk⟩
      refine ⟨-k, ?_⟩
      simp only [map_sub, Pi.sub_apply, zsmul_eq_mul, mul_one, Int.cast_neg] at hk ⊢
      linarith
    rcases hdw with ⟨kw, hkw⟩
    rcases hdz with ⟨kz, hkz⟩
    have hdist : |(kw : ℝ) - (kz : ℝ)| < 1 / 2 := by
      have hle := norm_le_pi_norm (cToR (t3Chart a' (projT3 w) - w) - cToR (t3Chart a' (projT3 z) - z)) i
      simp only [Pi.sub_apply, Real.norm_eq_abs, hkw, hkz] at hle
      exact hle.trans_lt hlt
    have hk_eq : kw = kz := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(kw : ℝ) - (kz : ℝ)| := by
        have : (1 : ℤ) ≤ |kw - kz| := Int.one_le_abs (sub_ne_zero.mpr hne)
        exact_mod_cast this
      linarith
    rw [hkw, hkz, hk_eq]
  have hsub := cToR.injective heq
  change t3Chart a' (projT3 w) = w + (t3Chart a' (projT3 z) - z)
  rw [eq_add_of_sub_eq' hsub]

/-- Complex manifold structure on T3. -/
instance instIsManifoldT3 :
    IsManifold (modelWithCornersSelf ℂ (Fin 3 → ℂ)) (⊤ : WithTop ℕ∞) T3 := by
  refine isManifold_of_contDiffOn (modelWithCornersSelf ℂ (Fin 3 → ℂ)) (⊤ : WithTop ℕ∞) T3 ?_
  rintro _ _ ⟨a, rfl⟩ ⟨a', rfl⟩
  intro z hz
  have hz' : z ∈ ((t3Chart a).symm.trans (t3Chart a')).source := hz.1
  rcases t3Chart_trans_eventually_add a a' hz' with ⟨c, hc⟩
  have hcd : ContDiffAt ℂ (⊤ : WithTop ℕ∞) (fun w : Fin 3 → ℂ => w + c) z :=
    contDiffAt_id.add contDiffAt_const
  exact (hcd.congr_of_eventuallyEq hc).contDiffWithinAt

/-- Every chart transition on T3 has real Frechet derivative equal to the identity. -/
private lemma fderiv_t3Chart_trans (a a' : Fin 6 → ℝ) {z : Fin 3 → ℂ}
    (hz : z ∈ ((t3Chart a).symm.trans (t3Chart a')).source) :
    fderiv ℝ ((t3Chart a') ∘ (t3Chart a).symm) z = ContinuousLinearMap.id ℝ (Fin 3 → ℂ) := by
  rcases t3Chart_trans_eventually_add a a' hz with ⟨c, hc⟩
  rw [hc.fderiv_eq]
  exact ((hasFDerivAt_id z).add (hasFDerivAt_const c z)).fderiv.trans (by simp)

/-- On T3, localRep of any pointwise form in any chart e is simply f ∘ projT3. -/
private lemma localRep_T3 {k : ℕ} (f : T3 → FormAt 3 k)
    {e : OpenPartialHomeomorph T3 (Fin 3 → ℂ)} (he : e ∈ atlas (Fin 3 → ℂ) T3)
    {z : Fin 3 → ℂ} (hz : z ∈ e.target) :
    localRep f e z = f (projT3 z) := by
  rcases he with ⟨a, rfl⟩
  have hmem : z ∈ ((t3Chart a).symm.trans (t3Chart (t3BaseFor (projT3 z)))).source :=
    ⟨hz, mem_t3Chart_source_baseFor (projT3 z)⟩
  have hfd : fderiv ℝ ((chartAt (Fin 3 → ℂ) ((t3Chart a).symm z)) ∘ (t3Chart a).symm) z =
      ContinuousLinearMap.id ℝ (Fin 3 → ℂ) :=
    fderiv_t3Chart_trans a (t3BaseFor (projT3 z)) hmem
  ext v
  simp only [localRep, ContinuousAlternatingMap.compContinuousLinearMap_apply, hfd]
  rfl

/-- A pointwise form f : T3 -> FormAt 3 k is smooth iff f ∘ projT3 is C^infty on C^3. -/
private lemma smoothForm_T3_of_contDiff {k : ℕ} (f : T3 → FormAt 3 k)
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f ∘ projT3)) :
    ∀ e ∈ atlas (Fin 3 → ℂ) T3, ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (localRep f e) e.target := by
  intro e he
  refine hf.contDiffOn.congr fun z hz => ?_
  exact localRep_T3 f he hz

private lemma contDiff_comp_projT3_of_smoothForm {k : ℕ} (α : SmoothForm 3 T3 k) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (α.toFun ∘ projT3) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  set a : Fin 6 → ℝ := fun i => cToR z i - (1 / 2 : ℝ)
  have hz : z ∈ (t3Chart a).target := by
    intro i; simp only [a, Set.mem_Ioo]; constructor <;> linarith
  have hopen : (t3Chart a).target ∈ 𝓝 z := (t3Chart a).open_target.mem_nhds hz
  have hcd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (localRep α.toFun (t3Chart a)) z :=
    (α.smooth_localRep (t3Chart a) ⟨a, rfl⟩).contDiffAt hopen
  refine hcd.congr_of_eventuallyEq ?_
  filter_upwards [hopen] with w hw
  exact (localRep_T3 α.toFun ⟨a, rfl⟩ hw).symm

/-- On T3, the exterior derivative is simply extDeriv of α.toFun ∘ projT3. -/
private lemma extDerivForm_T3_apply {k : ℕ} (α : SmoothForm 3 T3 k) (z : Fin 3 → ℂ) :
    (extDerivForm α).toFun (projT3 z) = extDeriv (α.toFun ∘ projT3) z := by
  set a : Fin 6 → ℝ := fun i => cToR z i - (1 / 2 : ℝ)
  have hz : z ∈ (t3Chart a).target := by
    intro i; simp only [a, Set.mem_Ioo]; constructor <;> linarith
  have he : t3Chart a ∈ atlas (Fin 3 → ℂ) T3 := ⟨a, rfl⟩
  have hopen : (t3Chart a).target ∈ 𝓝 z := (t3Chart a).open_target.mem_nhds hz
  have heq : localRep α.toFun (t3Chart a) =ᶠ[𝓝 z] (α.toFun ∘ projT3) := by
    filter_upwards [hopen] with w hw
    exact localRep_T3 α.toFun he hw
  have hlr : localRep (extDerivForm α).toFun (t3Chart a) z = (extDerivForm α).toFun (projT3 z) :=
    localRep_T3 (extDerivForm α).toFun he hz
  have hed : localRep (extDerivForm α).toFun (t3Chart a) z = extDeriv (localRep α.toFun (t3Chart a)) z := by
    set x := (t3Chart a).symm z
    set e₀ := chartAt (Fin 3 → ℂ) x
    have hmem : z ∈ ((t3Chart a).symm.trans e₀).source := ⟨hz, mem_chart_source (Fin 3 → ℂ) x⟩
    rcases t3Chart_trans_eventually_add a (t3BaseFor x) hmem with ⟨c, hc⟩
    have hφ : ContDiffAt ℝ (⊤ : WithTop ℕ∞) (e₀ ∘ (t3Chart a).symm) z :=
      (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hc
    have hx₀ : e₀ x ∈ e₀.target := e₀.map_source (mem_chart_source (Fin 3 → ℂ) x)
    have hω : DifferentiableAt ℝ (localRep α.toFun e₀) (e₀ x) :=
      ((α.smooth_localRep e₀ (chart_mem_atlas (Fin 3 → ℂ) x)).contDiffAt
        (e₀.open_target.mem_nhds hx₀)).differentiableAt (by simp)
    have heq2 : localRep α.toFun (t3Chart a) =ᶠ[𝓝 z]
        fun w => (localRep α.toFun e₀ ((e₀ ∘ (t3Chart a).symm) w)).compContinuousLinearMap
          (fderiv ℝ (e₀ ∘ (t3Chart a).symm) w) := by
      filter_upwards [((t3Chart a).symm.trans e₀).open_source.mem_nhds hmem] with w hw
      have hfdw : fderiv ℝ (e₀ ∘ (t3Chart a).symm) w = ContinuousLinearMap.id ℝ (Fin 3 → ℂ) :=
        fderiv_t3Chart_trans a (t3BaseFor x) hw
      have hw2 : projT3 w ∈ e₀.source := hw.2
      have hlr1 : localRep α.toFun (t3Chart a) w = α.toFun (projT3 w) :=
        localRep_T3 α.toFun he hw.1
      have hlr2 : localRep α.toFun e₀ (e₀ (projT3 w)) = α.toFun (projT3 (e₀ (projT3 w))) :=
        localRep_T3 α.toFun (chart_mem_atlas (Fin 3 → ℂ) x) (e₀.map_source hw2)
      have hpx : projT3 (e₀ (projT3 w)) = projT3 w := e₀.left_inv hw2
      rw [hlr1]
      change α.toFun (projT3 w) =
        (localRep α.toFun e₀ (e₀ (projT3 w))).compContinuousLinearMap (fderiv ℝ (e₀ ∘ (t3Chart a).symm) w)
      rw [hlr2, hpx, hfdw]
      ext v
      simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      rfl
    rw [heq2.extDeriv_eq, extDeriv_pullback (f := (e₀ : T3 → _) ∘ ((t3Chart a).symm : _ → T3)) hω hφ le_top]
    rfl
  rw [← hlr, hed, heq.extDeriv_eq]

/-! ### Section 2: Flat Kahler form on T3 -/

private def omega0Alt : (Fin 3 → ℂ) [⋀^Fin 2]→ₗ[ℝ] ℂ where
  toFun v := ∑ j : Fin 3, (((v 0 j).re * (v 1 j).im - (v 0 j).im * (v 1 j).re : ℝ) : ℂ)
  map_update_add' v i x y := by
    have h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
    have h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
    have h0 : ∀ h, (⟨0, h⟩ : Fin 2) = 0 := fun _ => rfl
    have h1 : ∀ h, (⟨1, h⟩ : Fin 2) = 1 := fun _ => rfl
    fin_cases i
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      simp_rw [h0]
      rw [Function.update_self, Function.update_of_ne h10, Function.update_self,
        Function.update_of_ne h10, Function.update_self, Function.update_of_ne h10]
      simp only [Pi.add_apply, Complex.add_re, Complex.add_im]
      push_cast; ring
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      simp_rw [h1]
      rw [Function.update_self, Function.update_of_ne h01, Function.update_self,
        Function.update_of_ne h01, Function.update_self, Function.update_of_ne h01]
      simp only [Pi.add_apply, Complex.add_re, Complex.add_im]
      push_cast; ring
  map_update_smul' v i r x := by
    have h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
    have h01 : (0 : Fin 2) ≠ 1 := Fin.zero_ne_one
    have h0 : ∀ h, (⟨0, h⟩ : Fin 2) = 0 := fun _ => rfl
    have h1 : ∀ h, (⟨1, h⟩ : Fin 2) = 1 := fun _ => rfl
    fin_cases i
    · rw [Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      simp_rw [h0]
      rw [Function.update_self, Function.update_of_ne h10, Function.update_self,
        Function.update_of_ne h10]
      simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      push_cast; ring
    · rw [Complex.real_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only
      simp_rw [h1]
      rw [Function.update_self, Function.update_of_ne h01, Function.update_self,
        Function.update_of_ne h01]
      simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      push_cast; ring
  map_eq_zero_of_eq' v a b hab hne := by
    have h01 : v 0 = v 1 := by
      fin_cases a <;> fin_cases b <;> simp_all
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [h01]; simp [mul_comm]

/-- The constant standard Kahler 2-form on C^3. -/
def omega0 : FormAt 3 2 :=
  omega0Alt.mkContinuous 6 fun v => by
    show ‖∑ j : Fin 3, (((v 0 j).re * (v 1 j).im - (v 0 j).im * (v 1 j).re : ℝ) : ℂ)‖ ≤
      6 * ∏ i : Fin 2, ‖v i‖
    calc ‖∑ j : Fin 3, (((v 0 j).re * (v 1 j).im - (v 0 j).im * (v 1 j).re : ℝ) : ℂ)‖
        ≤ ∑ j : Fin 3, ‖(((v 0 j).re * (v 1 j).im - (v 0 j).im * (v 1 j).re : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, (2 * (‖v 0‖ * ‖v 1‖)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [Complex.norm_real, Real.norm_eq_abs]
          have h0re : |(v 0 j).re| ≤ ‖v 0‖ := (Complex.abs_re_le_norm (v 0 j)).trans (norm_le_pi_norm (v 0) j)
          have h0im : |(v 0 j).im| ≤ ‖v 0‖ := (Complex.abs_im_le_norm (v 0 j)).trans (norm_le_pi_norm (v 0) j)
          have h1re : |(v 1 j).re| ≤ ‖v 1‖ := (Complex.abs_re_le_norm (v 1 j)).trans (norm_le_pi_norm (v 1) j)
          have h1im : |(v 1 j).im| ≤ ‖v 1‖ := (Complex.abs_im_le_norm (v 1 j)).trans (norm_le_pi_norm (v 1) j)
          calc |(v 0 j).re * (v 1 j).im - (v 0 j).im * (v 1 j).re|
              ≤ |(v 0 j).re * (v 1 j).im| + |(v 0 j).im * (v 1 j).re| := abs_sub _ _
            _ = |(v 0 j).re| * |(v 1 j).im| + |(v 0 j).im| * |(v 1 j).re| := by rw [abs_mul, abs_mul]
            _ ≤ ‖v 0‖ * ‖v 1‖ + ‖v 0‖ * ‖v 1‖ := by gcongr
            _ = 2 * (‖v 0‖ * ‖v 1‖) := by ring
      _ = 6 * ∏ i : Fin 2, ‖v i‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Fin.prod_univ_two]
          ring

/-- Constant smooth form on T3. -/
def constSmoothForm {k : ℕ} (c : FormAt 3 k) : SmoothForm 3 T3 k where
  toFun := fun _ => c
  smooth_localRep := smoothForm_T3_of_contDiff (fun _ => c) contDiff_const

private lemma isKahler_T3 : IsKahlerManifold 3 T3 := by
  refine ⟨constSmoothForm omega0, ?_, ?_, ?_, ?_⟩
  · intro _ u v
    show (∑ j : Fin 3, (((u j).re * (v j).im - (u j).im * (v j).re : ℝ) : ℂ)).im = 0
    simp [Complex.im_sum]
  · intro _ u v
    show (∑ j : Fin 3, ((((Complex.I • u) j).re * ((Complex.I • v) j).im -
          ((Complex.I • u) j).im * ((Complex.I • v) j).re : ℝ) : ℂ)) =
      ∑ j : Fin 3, (((u j).re * (v j).im - (u j).im * (v j).re : ℝ) : ℂ)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
    push_cast; ring
  · intro x u hu
    have hne : ∃ j : Fin 3, u j ≠ 0 := Function.ne_iff.mp hu
    rcases hne with ⟨j₀, hj₀⟩
    have hre : ((constSmoothForm omega0).toFun x ![u, Complex.I • u]).re =
        ∑ j : Fin 3, ((u j).re ^ 2 + (u j).im ^ 2) := by
      show (∑ j : Fin 3, (((u j).re * ((Complex.I • u) j).im -
            (u j).im * ((Complex.I • u) j).re : ℝ) : ℂ)).re = _
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Complex.ofReal_re, Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
      ring
    rw [hre]
    refine Finset.sum_pos' (fun j _ => by positivity) ⟨j₀, Finset.mem_univ j₀, ?_⟩
    have hpos : 0 < ‖u j₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hj₀)
    have hsq : ‖u j₀‖ ^ 2 = (u j₀).re ^ 2 + (u j₀).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    linarith
  · apply SmoothForm.ext; intro x
    rcases projT3_surjective x with ⟨z, rfl⟩
    rw [extDerivForm_T3_apply]
    show extDeriv (fun _ => omega0) z = 0
    ext v
    simp [extDeriv, fderiv_const, alternatizeUncurryFin_apply]

/-! ### Section 3: T3 is not biholomorphic to CP^k for any k -/

private lemma t3_nontrivial : ∃ x y : T3, x ≠ y := by
  refine ⟨projT3 0, projT3 (fun _ => (1 / 2 : ℂ)), fun h => ?_⟩
  have h0 : ((0 : ℝ) : UnitAddCircle) = ((1 / 2 : ℝ) : UnitAddCircle) := by
    have := congr_fun h 0
    simpa [projT3, projR, cToR, cToRLin] using this
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h0
  rcases h0 with ⟨k, hk⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  have h2 : (2 * k : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * k : ℝ) = 1)
  omega

/-- Every holomorphic map CP^k -> T3 is constant. -/
private lemma mdifferentiable_CP_to_T3_const {k : ℕ} (g : CP k → T3)
    (hg : MDifferentiable (modelWithCornersSelf ℂ (Fin k → ℂ))
      (modelWithCornersSelf ℂ (Fin 3 → ℂ)) g) :
    ∀ p q : CP k, g p = g q := by
  intro p q
  set v := p.rep
  set w := q.rep
  by_cases hdep : ∃ c : ℂ, w = c • v
  · rcases hdep with ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      intro h0; apply q.rep_nonzero; change w = 0; rw [hc, h0, zero_smul]
    have hpq : p = q := by
      rw [← Projectivization.mk_rep p, ← Projectivization.mk_rep q, Projectivization.mk_eq_mk_iff ℂ]
      exact ⟨(Units.mk0 c hc0)⁻¹, by
        change (Units.mk0 c hc0)⁻¹ • w = v
        rw [hc, Units.smul_def, smul_smul]; simp [hc0]⟩
    rw [hpq]
  · have hlin0 : ∀ z : ℂ, v + z • w ≠ 0 := by
      intro z hz
      by_cases hz0 : z = 0
      · apply p.rep_nonzero; simpa [hz0] using hz
      · apply hdep
        refine ⟨-z⁻¹, ?_⟩
        have : z • w = -v := eq_neg_of_add_eq_zero_right hz
        rw [← inv_smul_smul₀ hz0 w, this, smul_neg, neg_smul]
    have hlin1 : ∀ u : ℂ, u • v + w ≠ 0 := by
      intro u hu
      apply hdep
      refine ⟨-u, ?_⟩
      simpa [neg_smul] using eq_neg_of_add_eq_zero_right hu
    let γ₀ : ℂ → CP k := fun z => Projectivization.mk ℂ (v + z • w) (hlin0 z)
    let γ₁ : ℂ → CP k := fun u => Projectivization.mk ℂ (u • v + w) (hlin1 u)
    have hcp_ratio : ∀ (i : Fin (k + 1)) (u : Fin (k + 1) → ℂ) (hu : u ≠ 0) (j : Fin k),
        (Projectivization.mk ℂ u hu).rep (i.succAbove j) / (Projectivization.mk ℂ u hu).rep i =
          u (i.succAbove j) / u i := by
      intro i u hu j
      have hmk := Projectivization.mk_rep (Projectivization.mk ℂ u hu)
      rw [Projectivization.mk_eq_mk_iff ℂ] at hmk
      rcases hmk with ⟨c, hc⟩
      have h1 : (Projectivization.mk ℂ u hu).rep (i.succAbove j) = (c : ℂ) * u (i.succAbove j) := by
        simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using (congr_fun hc (i.succAbove j)).symm
      have h2 : (Projectivization.mk ℂ u hu).rep i = (c : ℂ) * u i := by
        simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using (congr_fun hc i).symm
      rw [h1, h2, mul_div_mul_left _ _ c.ne_zero]
    have hcp_ne : ∀ (i : Fin (k + 1)) (u : Fin (k + 1) → ℂ) (hu : u ≠ 0),
        (Projectivization.mk ℂ u hu).rep i ≠ 0 ↔ u i ≠ 0 := by
      intro i u hu
      have hmk := Projectivization.mk_rep (Projectivization.mk ℂ u hu)
      rw [Projectivization.mk_eq_mk_iff ℂ] at hmk
      rcases hmk with ⟨c, hc⟩
      have h2 : (Projectivization.mk ℂ u hu).rep i = (c : ℂ) * u i := by
        simpa [Pi.smul_apply, Units.smul_def, smul_eq_mul] using (congr_fun hc i).symm
      rw [h2]
      exact ⟨fun h => right_ne_zero_of_mul h, fun h => mul_ne_zero c.ne_zero h⟩
    have hγ₀_mdiff : MDifferentiable (modelWithCornersSelf ℂ ℂ)
        (modelWithCornersSelf ℂ (Fin k → ℂ)) γ₀ := by
      intro z₀
      rcases chart_mem_atlas (Fin k → ℂ) (γ₀ z₀) with ⟨i, hi_chart⟩
      have hi_rep : (γ₀ z₀).rep i ≠ 0 := by
        have hm := mem_chart_source (Fin k → ℂ) (γ₀ z₀)
        rw [← hi_chart] at hm
        exact hm
      have hi : (v + z₀ • w) i ≠ 0 := (hcp_ne i _ _).mp hi_rep
      have hopen : {z : ℂ | (v + z • w) i ≠ 0} ∈ 𝓝 z₀ :=
        (isOpen_ne.preimage (by fun_prop : Continuous fun z : ℂ => (v + z • w) i)).mem_nhds hi
      have hcont : ContinuousAt γ₀ z₀ := by
        have hsub : Continuous (fun z : ℂ => (⟨v + z • w, hlin0 z⟩ : {x : Fin (k + 1) → ℂ // x ≠ 0})) :=
          Continuous.subtype_mk (by fun_prop) _
        exact (continuous_coinduced_rng.comp hsub).continuousAt
      rw [mdifferentiableAt_iff]
      refine ⟨hcont, ?_⟩
      simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
        Function.id_comp, Set.range_id, differentiableWithinAt_univ]
      have heq : ((chartAt (Fin k → ℂ) (γ₀ z₀)) ∘ γ₀) =ᶠ[𝓝 z₀]
          fun z => fun j : Fin k => (v + z • w) (i.succAbove j) / (v + z • w) i := by
        filter_upwards [hopen] with z _
        rw [← hi_chart]
        ext j
        exact hcp_ratio i (v + z • w) (hlin0 z) j
      refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
      refine differentiableAt_pi.mpr fun j => DifferentiableAt.div ?_ ?_ hi
      · exact (differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _))
      · exact (differentiableAt_const _).add (differentiableAt_id.mul (differentiableAt_const _))
    have hγ₁_mdiff : MDifferentiable (modelWithCornersSelf ℂ ℂ)
        (modelWithCornersSelf ℂ (Fin k → ℂ)) γ₁ := by
      intro u₀
      rcases chart_mem_atlas (Fin k → ℂ) (γ₁ u₀) with ⟨i, hi_chart⟩
      have hi_rep : (γ₁ u₀).rep i ≠ 0 := by
        have hm := mem_chart_source (Fin k → ℂ) (γ₁ u₀)
        rw [← hi_chart] at hm
        exact hm
      have hi : (u₀ • v + w) i ≠ 0 := (hcp_ne i _ _).mp hi_rep
      have hopen : {u : ℂ | (u • v + w) i ≠ 0} ∈ 𝓝 u₀ :=
        (isOpen_ne.preimage (by fun_prop : Continuous fun u : ℂ => (u • v + w) i)).mem_nhds hi
      have hcont : ContinuousAt γ₁ u₀ := by
        have hsub : Continuous (fun u : ℂ => (⟨u • v + w, hlin1 u⟩ : {x : Fin (k + 1) → ℂ // x ≠ 0})) :=
          Continuous.subtype_mk (by fun_prop) _
        exact (continuous_coinduced_rng.comp hsub).continuousAt
      rw [mdifferentiableAt_iff]
      refine ⟨hcont, ?_⟩
      simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
        Function.id_comp, Set.range_id, differentiableWithinAt_univ]
      have heq : ((chartAt (Fin k → ℂ) (γ₁ u₀)) ∘ γ₁) =ᶠ[𝓝 u₀]
          fun u => fun j : Fin k => (u • v + w) (i.succAbove j) / (u • v + w) i := by
        filter_upwards [hopen] with u _
        rw [← hi_chart]
        ext j
        exact hcp_ratio i (u • v + w) (hlin1 u) j
      refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
      refine differentiableAt_pi.mpr fun j => DifferentiableAt.div ?_ ?_ hi
      · exact (differentiableAt_id.mul (differentiableAt_const _)).add (differentiableAt_const _)
      · exact (differentiableAt_id.mul (differentiableAt_const _)).add (differentiableAt_const _)
    let F₀ : ℂ → T3 := g ∘ γ₀
    let F₁ : ℂ → T3 := g ∘ γ₁
    have hF₀ : MDifferentiable (modelWithCornersSelf ℂ ℂ)
        (modelWithCornersSelf ℂ (Fin 3 → ℂ)) F₀ := hg.comp hγ₀_mdiff
    have hF₁ : MDifferentiable (modelWithCornersSelf ℂ ℂ)
        (modelWithCornersSelf ℂ (Fin 3 → ℂ)) F₁ := hg.comp hγ₁_mdiff
    have hF₀_inv : ∀ z : ℂ, z ≠ 0 → F₀ z = F₁ z⁻¹ := by
      intro z hz
      simp only [F₀, F₁, Function.comp_apply, γ₀, γ₁]
      congr 1
      rw [Projectivization.mk_eq_mk_iff ℂ]
      refine ⟨Units.mk0 z hz, ?_⟩
      ext m
      simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp [hz]
    have hD_chart_indep : ∀ (F : ℂ → T3)
        (_ : MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ (Fin 3 → ℂ)) F)
        (z₀ : ℂ) (e : OpenPartialHomeomorph T3 (Fin 3 → ℂ)) (he : e ∈ atlas (Fin 3 → ℂ) T3)
        (hz₀ : F z₀ ∈ e.source),
        (fun z => deriv ((chartAt (Fin 3 → ℂ) (F z)) ∘ F) z) =ᶠ[𝓝 z₀] deriv (e ∘ F) ∧
        DifferentiableAt ℂ (deriv (e ∘ F)) z₀ := by
      intro F hF z₀ e he hz₀
      rcases he with ⟨a, rfl⟩
      have hU : F ⁻¹' (t3Chart a).source ∈ 𝓝 z₀ :=
        hF.continuous.continuousAt.preimage_mem_nhds ((t3Chart a).open_source.mem_nhds hz₀)
      have hhol_on : ∀ z ∈ F ⁻¹' (t3Chart a).source, DifferentiableAt ℂ ((t3Chart a) ∘ F) z := by
        intro z hz
        have hFz := hF z
        rw [mdifferentiableAt_iff] at hFz
        have h1 : DifferentiableAt ℂ ((chartAt (Fin 3 → ℂ) (F z)) ∘ F) z := by
          have h2 := hFz.2
          simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
            Function.id_comp, Set.range_id, differentiableWithinAt_univ] at h2
          exact h2
        have hmem : chartAt (Fin 3 → ℂ) (F z) (F z) ∈
            ((t3Chart (t3BaseFor (F z))).symm.trans (t3Chart a)).source := by
          refine ⟨(t3Chart (t3BaseFor (F z))).map_source (mem_t3Chart_source_baseFor (F z)), ?_⟩
          have hl : (t3Chart (t3BaseFor (F z))).symm (t3Chart (t3BaseFor (F z)) (F z)) = F z :=
            (t3Chart (t3BaseFor (F z))).left_inv (mem_t3Chart_source_baseFor (F z))
          change (t3Chart (t3BaseFor (F z))).symm (t3Chart (t3BaseFor (F z)) (F z)) ∈ (t3Chart a).source
          rw [hl]; exact hz
        rcases t3Chart_trans_eventually_add (t3BaseFor (F z)) a hmem with ⟨c, hc⟩
        have hcontF : ContinuousAt ((chartAt (Fin 3 → ℂ) (F z)) ∘ F) z := h1.continuousAt
        have heq_f : ((t3Chart a) ∘ F) =ᶠ[𝓝 z] fun ζ => (chartAt (Fin 3 → ℂ) (F z) (F ζ)) + c := by
          filter_upwards [hF.continuous.continuousAt.preimage_mem_nhds
            ((t3Chart (t3BaseFor (F z))).open_source.mem_nhds (mem_t3Chart_source_baseFor (F z))),
            hcontF.preimage_mem_nhds hc] with ζ hζ1 hζ2
          have h1' : (t3Chart (t3BaseFor (F z))).symm (t3Chart (t3BaseFor (F z)) (F ζ)) = F ζ :=
            (t3Chart (t3BaseFor (F z))).left_inv hζ1
          change t3Chart a (F ζ) = chartAt (Fin 3 → ℂ) (F z) (F ζ) + c
          have h2' : t3Chart a ((t3Chart (t3BaseFor (F z))).symm (t3Chart (t3BaseFor (F z)) (F ζ))) =
              t3Chart (t3BaseFor (F z)) (F ζ) + c := hζ2
          rw [h1'] at h2'
          exact h2'
        exact (h1.add (differentiableAt_const c)).congr_of_eventuallyEq heq_f
      have hderiv_diff : DifferentiableAt ℂ (deriv ((t3Chart a) ∘ F)) z₀ := by
        obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
        have hdon : DifferentiableOn ℂ ((t3Chart a) ∘ F) (Metric.ball z₀ r) :=
          fun z hz => (hhol_on z (hball hz)).differentiableWithinAt
        exact (hdon.deriv Metric.isOpen_ball).differentiableAt (Metric.ball_mem_nhds z₀ hr)
      refine ⟨?_, hderiv_diff⟩
      filter_upwards [hU] with z hz
      have hmem : (t3Chart a) (F z) ∈ ((t3Chart a).symm.trans (t3Chart (t3BaseFor (F z)))).source := by
        refine ⟨(t3Chart a).map_source hz, ?_⟩
        have hl : (t3Chart a).symm ((t3Chart a) (F z)) = F z := (t3Chart a).left_inv hz
        change (t3Chart a).symm ((t3Chart a) (F z)) ∈ (t3Chart (t3BaseFor (F z))).source
        rw [hl]; exact mem_t3Chart_source_baseFor (F z)
      rcases t3Chart_trans_eventually_add a (t3BaseFor (F z)) hmem with ⟨c, hc⟩
      have hcontF : ContinuousAt ((t3Chart a) ∘ F) z := (hhol_on z hz).continuousAt
      have heq_f : ((chartAt (Fin 3 → ℂ) (F z)) ∘ F) =ᶠ[𝓝 z] fun ζ => ((t3Chart a) (F ζ)) + c := by
        filter_upwards [hF.continuous.continuousAt.preimage_mem_nhds ((t3Chart a).open_source.mem_nhds hz),
          hcontF.preimage_mem_nhds hc] with ζ hζ1 hζ2
        have h1' : (t3Chart a).symm ((t3Chart a) (F ζ)) = F ζ := (t3Chart a).left_inv hζ1
        change t3Chart (t3BaseFor (F z)) (F ζ) = t3Chart a (F ζ) + c
        have h2' : t3Chart (t3BaseFor (F z)) ((t3Chart a).symm (t3Chart a (F ζ))) = t3Chart a (F ζ) + c := hζ2
        rw [h1'] at h2'
        exact h2'
      rw [heq_f.deriv_eq, deriv_add_const]; rfl
    let D₀ : ℂ → (Fin 3 → ℂ) := fun z => deriv ((chartAt (Fin 3 → ℂ) (F₀ z)) ∘ F₀) z
    let D₁ : ℂ → (Fin 3 → ℂ) := fun u => deriv ((chartAt (Fin 3 → ℂ) (F₁ u)) ∘ F₁) u
    have hD₀_diff : Differentiable ℂ D₀ := fun z₀ => by
      have ⟨heq, hdiff⟩ := hD_chart_indep F₀ hF₀ z₀ (chartAt (Fin 3 → ℂ) (F₀ z₀))
        (chart_mem_atlas (Fin 3 → ℂ) (F₀ z₀)) (mem_chart_source (Fin 3 → ℂ) (F₀ z₀))
      exact hdiff.congr_of_eventuallyEq heq
    have hD₁_diff : Differentiable ℂ D₁ := fun u₀ => by
      have ⟨heq, hdiff⟩ := hD_chart_indep F₁ hF₁ u₀ (chartAt (Fin 3 → ℂ) (F₁ u₀))
        (chart_mem_atlas (Fin 3 → ℂ) (F₁ u₀)) (mem_chart_source (Fin 3 → ℂ) (F₁ u₀))
      exact hdiff.congr_of_eventuallyEq heq
    have hD₀_rel : ∀ z : ℂ, z ≠ 0 → D₀ z = (-(z ^ 2)⁻¹) • D₁ z⁻¹ := by
      intro z hz
      set e := chartAt (Fin 3 → ℂ) (F₀ z)
      have hFz : F₀ z = F₁ z⁻¹ := hF₀_inv z hz
      have h1 : (e ∘ F₀) =ᶠ[𝓝 z] (e ∘ F₁) ∘ Inv.inv := by
        filter_upwards [isOpen_ne.mem_nhds hz] with ζ hζ
        simp [Function.comp_apply, hF₀_inv ζ hζ]
      have hdiff1 : DifferentiableAt ℂ (e ∘ F₁) z⁻¹ := by
        have htmp := hF₁ z⁻¹
        rw [mdifferentiableAt_iff] at htmp
        have hF1 : DifferentiableAt ℂ ((chartAt (Fin 3 → ℂ) (F₁ z⁻¹)) ∘ F₁) z⁻¹ := by
          have h2 := htmp.2
          simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
            Function.id_comp, Set.range_id, differentiableWithinAt_univ] at h2
          exact h2
        simpa [e, hFz] using hF1
      have hchain : HasDerivAt ((e ∘ F₁) ∘ Inv.inv) ((-(z ^ 2)⁻¹) • deriv (e ∘ F₁) z⁻¹) z := by
        have hinv := hasDerivAt_inv hz
        exact hdiff1.hasDerivAt.scomp z hinv
      have heq0 : D₀ z = deriv (e ∘ F₀) z := rfl
      have heq1 : D₁ z⁻¹ = deriv (e ∘ F₁) z⁻¹ := by simp [D₁, e, hFz]
      rw [heq0, h1.deriv_eq, hchain.deriv, heq1]
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hD₀_diff.continuous.continuousOn
    obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hD₁_diff.continuous.continuousOn
    have hD₀_bounded : Bornology.IsBounded (Set.range D₀) := by
      rw [Metric.isBounded_iff_subset_closedBall (0 : Fin 3 → ℂ)]
      refine ⟨max M₀ M₁, ?_⟩
      rintro _ ⟨z, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      by_cases hz : ‖z‖ ≤ 1
      · exact (hM₀ z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)).trans (le_max_left _ _)
      · push_neg at hz
        have hz0 : z ≠ 0 := norm_pos_iff.mp (by linarith)
        rw [hD₀_rel z hz0, norm_smul, norm_neg, norm_inv, norm_pow]
        have hinv_le : ‖z⁻¹‖ ≤ 1 := by
          rw [norm_inv]; exact inv_le_one_of_one_le₀ hz.le
        have h1 : ‖D₁ z⁻¹‖ ≤ M₁ :=
          hM₁ z⁻¹ (by simpa [Metric.mem_closedBall, dist_zero_right] using hinv_le)
        have h2 : (‖z‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        calc (‖z‖ ^ 2)⁻¹ * ‖D₁ z⁻¹‖ ≤ 1 * M₁ :=
              mul_le_mul h2 h1 (norm_nonneg _) zero_le_one
          _ = M₁ := one_mul M₁
          _ ≤ max M₀ M₁ := le_max_right _ _
    have hD₀_const : ∀ z : ℂ, D₀ z = D₀ 0 := fun z =>
      hD₀_diff.apply_eq_apply_of_bounded hD₀_bounded z 0
    have hD₀_zero : D₀ 0 = 0 := by
      by_contra hne
      have hpos : 0 < ‖D₀ 0‖ := norm_pos_iff.mpr hne
      obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (M₁ / ‖D₀ 0‖))
      have hN1 : (1 : ℝ) < (N : ℝ) := (le_max_left _ _).trans_lt hN
      have hN0 : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (N : ℝ) ≠ 0)
      have hnorm : ‖D₀ (N : ℂ)‖ ≤ M₁ / (N : ℝ) ^ 2 := by
        rw [hD₀_rel (N : ℂ) hN0, norm_smul, norm_neg, norm_inv, norm_pow, Complex.norm_natCast]
        have hinv_le : ‖((N : ℂ))⁻¹‖ ≤ 1 := by
          rw [norm_inv, Complex.norm_natCast]; exact inv_le_one_of_one_le₀ hN1.le
        have h1 := hM₁ (N : ℂ)⁻¹ (by simpa [Metric.mem_closedBall, dist_zero_right] using hinv_le)
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [hD₀_const (N : ℂ)] at hnorm
      have hN_gt : M₁ / ‖D₀ 0‖ < (N : ℝ) := (le_max_right _ _).trans_lt hN
      have hsq_gt : (N : ℝ) < (N : ℝ) ^ 2 := by nlinarith
      have hlt : M₁ / (N : ℝ) ^ 2 < ‖D₀ 0‖ := by
        rw [div_lt_iff₀ (by positivity)]
        have : M₁ < ‖D₀ 0‖ * (N : ℝ) := (div_lt_iff₀ hpos).mp hN_gt |>.trans_eq (mul_comm _ _)
        nlinarith
      linarith
    have hF₀_loc : IsLocallyConstant F₀ := by
      rw [IsLocallyConstant.iff_eventually_eq]
      intro z₀
      set e := chartAt (Fin 3 → ℂ) (F₀ z₀)
      have ⟨heqD, _⟩ := hD_chart_indep F₀ hF₀ z₀ e (chart_mem_atlas (Fin 3 → ℂ) (F₀ z₀))
        (mem_chart_source (Fin 3 → ℂ) (F₀ z₀))
      have hU : F₀ ⁻¹' e.source ∈ 𝓝 z₀ :=
        hF₀.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (mem_chart_source (Fin 3 → ℂ) (F₀ z₀)))
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU heqD)
      have hderiv0 : ∀ z ∈ Metric.ball z₀ r, deriv (e ∘ F₀) z = 0 := by
        intro z hz
        have := (hball hz).2
        change D₀ z = deriv (e ∘ F₀) z at this
        rw [← this, hD₀_const z, hD₀_zero]
      have hdiff_on : DifferentiableOn ℂ (e ∘ F₀) (Metric.ball z₀ r) := by
        intro z hz
        have hFz := hF₀ z
        rw [mdifferentiableAt_iff] at hFz
        have h1 : DifferentiableAt ℂ ((chartAt (Fin 3 → ℂ) (F₀ z)) ∘ F₀) z := by
          have h2 := hFz.2
          simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
            Function.id_comp, Set.range_id, differentiableWithinAt_univ] at h2
          exact h2
        have hmem : chartAt (Fin 3 → ℂ) (F₀ z) (F₀ z) ∈
            ((t3Chart (t3BaseFor (F₀ z))).symm.trans (t3Chart (t3BaseFor (F₀ z₀)))).source := by
          refine ⟨(t3Chart (t3BaseFor (F₀ z))).map_source (mem_t3Chart_source_baseFor (F₀ z)), ?_⟩
          have hl : (t3Chart (t3BaseFor (F₀ z))).symm (t3Chart (t3BaseFor (F₀ z)) (F₀ z)) = F₀ z :=
            (t3Chart (t3BaseFor (F₀ z))).left_inv (mem_t3Chart_source_baseFor (F₀ z))
          change (t3Chart (t3BaseFor (F₀ z))).symm (t3Chart (t3BaseFor (F₀ z)) (F₀ z)) ∈ e.source
          rw [hl]; exact (hball hz).1
        rcases t3Chart_trans_eventually_add (t3BaseFor (F₀ z)) (t3BaseFor (F₀ z₀)) hmem with ⟨c, hc⟩
        have heq_f : (e ∘ F₀) =ᶠ[𝓝 z] fun ζ => (chartAt (Fin 3 → ℂ) (F₀ z) (F₀ ζ)) + c := by
          filter_upwards [hF₀.continuous.continuousAt.preimage_mem_nhds
            ((t3Chart (t3BaseFor (F₀ z))).open_source.mem_nhds (mem_t3Chart_source_baseFor (F₀ z))),
            h1.continuousAt.preimage_mem_nhds hc] with ζ hζ1 hζ2
          have h1' : (t3Chart (t3BaseFor (F₀ z))).symm (t3Chart (t3BaseFor (F₀ z)) (F₀ ζ)) = F₀ ζ :=
            (t3Chart (t3BaseFor (F₀ z))).left_inv hζ1
          change e (F₀ ζ) = chartAt (Fin 3 → ℂ) (F₀ z) (F₀ ζ) + c
          have h2' : e ((t3Chart (t3BaseFor (F₀ z))).symm (t3Chart (t3BaseFor (F₀ z)) (F₀ ζ))) =
              t3Chart (t3BaseFor (F₀ z)) (F₀ ζ) + c := hζ2
          rw [h1'] at h2'
          exact h2'
        exact ((h1.add (differentiableAt_const c)).congr_of_eventuallyEq heq_f).differentiableWithinAt
      have hconst_ball : ∀ z ∈ Metric.ball z₀ r, e (F₀ z) = e (F₀ z₀) := fun z hz =>
        Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected hdiff_on hderiv0
          hz (Metric.mem_ball_self hr)
      filter_upwards [Metric.ball_mem_nhds z₀ hr] with z hz
      have h1 := hconst_ball z hz
      have h2 := congr_arg e.symm h1
      rw [e.left_inv (hball hz).1, e.left_inv (mem_chart_source (Fin 3 → ℂ) (F₀ z₀))] at h2
      exact h2
    have hF₀_eq : ∀ z : ℂ, F₀ z = g p := by
      intro z
      have h0 : F₀ 0 = g p := by
        simp [F₀, γ₀, v, Projectivization.mk_rep]
      rw [← h0]
      exact hF₀_loc.apply_eq_of_preconnectedSpace z 0
    have htend : Tendsto (fun n : ℕ => F₁ (((n : ℂ) + 1)⁻¹)) atTop (𝓝 (F₁ 0)) := by
      have hinv : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (𝓝 (0 : ℂ)) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hreal : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        refine hreal.congr fun n => ?_
        rw [norm_inv]
        have : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact hF₁.continuous.continuousAt.tendsto.comp hinv
    have hconst_seq : (fun n : ℕ => F₁ (((n : ℂ) + 1)⁻¹)) = fun _ => g p := by
      funext n
      have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
      rw [← hF₀_inv ((n : ℂ) + 1) hn, hF₀_eq]
    rw [hconst_seq] at htend
    have hgpq : g p = F₁ 0 := tendsto_nhds_unique tendsto_const_nhds htend
    have hF10 : F₁ 0 = g q := by simp [F₁, γ₁, w, Projectivization.mk_rep]
    rw [hgpq, hF10]

private lemma no_biholomorph_CP : ∀ k : ℕ, ¬ Nonempty (Biholomorph 3 k T3 (CP k)) := by
  intro k ⟨B⟩
  rcases t3_nontrivial with ⟨x, y, hxy⟩
  have hconst := mdifferentiable_CP_to_T3_const B.toHomeomorph.symm B.mdiff_invFun
  have heq : x = y := by
    have := hconst (B.toHomeomorph x) (B.toHomeomorph y)
    simpa using this
  exact hxy heq

/-! ### Section 4: Multilinear Hodge projection algebra, wedge1, and Koszul homotopy -/

/-- Multilinear real k-forms on C^3. -/
abbrev MultiAt (k : ℕ) : Type := MultilinearMap ℝ (fun _ : Fin k => Fin 3 → ℂ) ℂ

private def applyBoolI' {k : ℕ} (ε : Fin k → Bool) (v : Fin k → Fin 3 → ℂ) :
    Fin k → Fin 3 → ℂ :=
  fun j => if ε j then Complex.I • v j else v j

private lemma multilinear_applyBoolI'_comp {k : ℕ} (M : MultiAt k)
    (ε₁ ε₂ : Fin k → Bool) (v : Fin k → Fin 3 → ℂ) :
    M (applyBoolI' ε₁ (applyBoolI' ε₂ v)) =
      (∏ j : Fin k, if ε₁ j && ε₂ j then (-1 : ℂ) else 1) *
        M (applyBoolI' (fun j => xor (ε₁ j) (ε₂ j)) v) := by
  have hfn : applyBoolI' ε₁ (applyBoolI' ε₂ v) =
      fun j => (if ε₁ j && ε₂ j then (-1 : ℝ) else 1) •
        applyBoolI' (fun j => xor (ε₁ j) (ε₂ j)) v j := by
    ext j
    cases h1 : ε₁ j <;> cases h2 : ε₂ j <;>
      simp [applyBoolI', h1, h2, ← mul_assoc, Complex.I_mul_I]
  rw [hfn, M.map_smul_univ]
  simp only [Complex.real_smul]
  congr 1
  push_cast
  refine Finset.prod_congr rfl fun j _ => ?_
  cases ε₁ j <;> cases ε₂ j <;> simp

private lemma projPQ_apply' {p q : ℕ} (ω : FormAt 3 (p + q)) (v : Fin (p + q) → Fin 3 → ℂ) :
    projPQ 3 p q ω v =
      ((2 : ℂ) ^ (p + q))⁻¹ *
        ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
          ∑ ε : Fin (p + q) → Bool,
            (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) * ω (applyBoolI' ε v) :=
  rfl

/-- Subset projection P_S on multilinear forms. -/
private def projSet {k : ℕ} (S : Finset (Fin k)) (M : MultiAt k) (v : Fin k → Fin 3 → ℂ) : ℂ :=
  ((2 : ℂ) ^ k)⁻¹ *
    ∑ ε : Fin k → Bool,
      (∏ j : Fin k, hodgeWeight (decide (j ∈ S)) (ε j)) * M (applyBoolI' ε v)

private lemma projSet_projSet {k : ℕ} (S₁ S₂ : Finset (Fin k)) (M : MultiAt k)
    (v : Fin k → Fin 3 → ℂ) :
    ((2 : ℂ) ^ k)⁻¹ *
      ∑ ε₁ : Fin k → Bool,
        (∏ j : Fin k, hodgeWeight (decide (j ∈ S₁)) (ε₁ j)) *
          projSet S₂ M (applyBoolI' ε₁ v) =
    if S₁ = S₂ then projSet S₁ M v else 0 := by
  unfold projSet
  have h1 :
      ((2 : ℂ) ^ k)⁻¹ *
        ∑ ε₁ : Fin k → Bool,
          (∏ j : Fin k, hodgeWeight (decide (j ∈ S₁)) (ε₁ j)) *
            (((2 : ℂ) ^ k)⁻¹ *
              ∑ ε₂ : Fin k → Bool,
                (∏ j : Fin k, hodgeWeight (decide (j ∈ S₂)) (ε₂ j)) *
                  M (applyBoolI' ε₂ (applyBoolI' ε₁ v))) =
      ((2 : ℂ) ^ k)⁻¹ *
        ∑ δ : Fin k → Bool,
          (∏ j : Fin k,
            ((2 : ℂ)⁻¹ *
              ∑ b : Bool,
                hodgeWeight (decide (j ∈ S₁)) b *
                  hodgeWeight (decide (j ∈ S₂)) (xor b (δ j)) *
                  (if xor b (δ j) && b then (-1 : ℂ) else 1))) *
            M (applyBoolI' δ v) := by
    have hfactor : ∀ δ : Fin k → Bool,
        (∏ j : Fin k,
          ((2 : ℂ)⁻¹ *
            ∑ b : Bool,
              hodgeWeight (decide (j ∈ S₁)) b *
                hodgeWeight (decide (j ∈ S₂)) (xor b (δ j)) *
                (if xor b (δ j) && b then (-1 : ℂ) else 1))) =
        ((2 : ℂ) ^ k)⁻¹ *
          ∑ ε₁ : Fin k → Bool,
            (∏ j : Fin k, hodgeWeight (decide (j ∈ S₁)) (ε₁ j)) *
              (∏ j : Fin k, hodgeWeight (decide (j ∈ S₂)) (xor (ε₁ j) (δ j))) *
              (∏ j : Fin k, if xor (ε₁ j) (δ j) && ε₁ j then (-1 : ℂ) else 1) := by
      intro δ
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
      congr 1
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun ε₁ _ => ?_
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp_rw [hfactor]
    rw [Finset.mul_sum]
    have hreind : ∀ ε₁ : Fin k → Bool,
        (∑ ε₂ : Fin k → Bool,
          (∏ j : Fin k, hodgeWeight (decide (j ∈ S₂)) (ε₂ j)) *
            M (applyBoolI' ε₂ (applyBoolI' ε₁ v))) =
        ∑ δ : Fin k → Bool,
          (∏ j : Fin k, hodgeWeight (decide (j ∈ S₂)) (xor (ε₁ j) (δ j))) *
            (∏ j : Fin k, if xor (ε₁ j) (δ j) && ε₁ j then (-1 : ℂ) else 1) *
            M (applyBoolI' δ v) := by
      intro ε₁
      let e : (Fin k → Bool) ≃ (Fin k → Bool) :=
        { toFun := fun δ j => xor (ε₁ j) (δ j)
          invFun := fun ε₂ j => xor (ε₁ j) (ε₂ j)
          left_inv := fun δ => by funext j; dsimp only; cases ε₁ j <;> cases δ j <;> rfl
          right_inv := fun ε₂ => by funext j; dsimp only; cases ε₁ j <;> cases ε₂ j <;> rfl }
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun δ _ => ?_
      simp only [e, Equiv.coe_fn_mk]
      rw [multilinear_applyBoolI'_comp M (fun j => xor (ε₁ j) (δ j)) ε₁ v]
      have hxor : (fun j => xor (xor (ε₁ j) (δ j)) (ε₁ j)) = δ := by
        funext j; cases ε₁ j <;> cases δ j <;> rfl
      rw [hxor]
      ring
    simp_rw [hreind]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ => ?_
    refine Finset.sum_congr rfl fun ε₁ _ => ?_
    ring
  rw [h1]
  have hsingle : ∀ (b₁ b₂ d : Bool),
      (2 : ℂ)⁻¹ *
        ∑ b : Bool,
          hodgeWeight b₁ b * hodgeWeight b₂ (xor b d) *
            (if xor b d && b then (-1 : ℂ) else 1) =
      if b₁ = b₂ then hodgeWeight b₁ d else 0 := by
    intro b₁ b₂ d
    cases b₁ <;> cases b₂ <;> cases d <;> simp [hodgeWeight, Fintype.sum_bool] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  simp_rw [hsingle]
  by_cases hS : S₁ = S₂
  · subst hS
    simp
  · simp only [hS, ↓reduceIte]
    have hex : ∃ j : Fin k, decide (j ∈ S₁) ≠ decide (j ∈ S₂) := by
      by_contra hall
      push_neg at hall
      apply hS
      ext j
      simpa using hall j
    rcases hex with ⟨j₀, hj₀⟩
    have hzero : ∀ δ : Fin k → Bool,
        (∏ j : Fin k, if decide (j ∈ S₁) = decide (j ∈ S₂) then hodgeWeight (decide (j ∈ S₁)) (δ j) else 0) = 0 := by
      intro δ
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [hj₀]
    simp only [hzero, zero_mul, Finset.sum_const_zero, mul_zero]

private lemma projPQ_idem {p q : ℕ} (ω : FormAt 3 (p + q)) :
    projPQ 3 p q (projPQ 3 p q ω) = projPQ 3 p q ω := by
  ext v
  simp only [projPQ_apply']
  have hmove :
      ((2 : ℂ) ^ (p + q))⁻¹ *
        ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
          ∑ ε : Fin (p + q) → Bool,
            (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) *
              (((2 : ℂ) ^ (p + q))⁻¹ *
                ∑ S' ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
                  ∑ ε' : Fin (p + q) → Bool,
                    (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S')) (ε' j)) *
                      ω (applyBoolI' ε' (applyBoolI' ε v))) =
      ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
        ∑ S' ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
          (((2 : ℂ) ^ (p + q))⁻¹ *
            ∑ ε : Fin (p + q) → Bool,
              (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) *
                projSet S' ω.toMultilinearMap (applyBoolI' ε v)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [projSet]
    have hswap :
        ∑ ε : Fin (p + q) → Bool,
          (∏ j, hodgeWeight (decide (j ∈ S)) (ε j)) *
            (((2 : ℂ) ^ (p + q))⁻¹ *
              ∑ S' ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
                ∑ ε' : Fin (p + q) → Bool,
                  (∏ j, hodgeWeight (decide (j ∈ S')) (ε' j)) *
                    ω (applyBoolI' ε' (applyBoolI' ε v))) =
        ∑ S' ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
          ∑ ε : Fin (p + q) → Bool,
            (∏ j, hodgeWeight (decide (j ∈ S)) (ε j)) *
              (((2 : ℂ) ^ (p + q))⁻¹ *
                ∑ ε' : Fin (p + q) → Bool,
                  (∏ j, hodgeWeight (decide (j ∈ S')) (ε' j)) *
                    ω.toMultilinearMap (applyBoolI' ε' (applyBoolI' ε v))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S' _ => Finset.sum_congr rfl fun ε _ =>
        Finset.sum_congr rfl fun ε' _ => by rfl
    rw [hswap, Finset.mul_sum]
  change ((2 : ℂ) ^ (p + q))⁻¹ *
        ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
          ∑ ε : Fin (p + q) → Bool,
            (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S)) (ε j)) *
              (((2 : ℂ) ^ (p + q))⁻¹ *
                ∑ S' ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
                  ∑ ε' : Fin (p + q) → Bool,
                    (∏ j : Fin (p + q), hodgeWeight (decide (j ∈ S')) (ε' j)) *
                      ω (applyBoolI' ε' (applyBoolI' ε v))) = _
  rw [hmove]
  simp_rw [projSet_projSet]
  simp only [Finset.sum_ite_eq, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_powersetCard] at hS
  simp only [hS.2, ↓reduceIte, projSet]
  rfl

private lemma mem_smoothPQForm_iff {p q : ℕ} (α : SmoothForm 3 T3 (p + q)) :
    α ∈ SmoothPQForm 3 T3 p q ↔ ∀ x, projPQ 3 p q (α.toFun x) = α.toFun x := by
  constructor
  · rintro ⟨β, rfl⟩ x
    exact projPQ_idem (β.toFun x)
  · intro h
    refine ⟨α, SmoothForm.ext h⟩

/-- Wedge product of a real-linear 1-form λ with a k-form ω. -/
def wedge1 {k : ℕ} (L : (Fin 3 → ℂ) →L[ℝ] ℂ) (ω : FormAt 3 k) : FormAt 3 (k + 1) :=
  ContinuousAlternatingMap.alternatizeUncurryFin (L.smulRight ω)

private lemma wedge1_apply {k : ℕ} (L : (Fin 3 → ℂ) →L[ℝ] ℂ) (ω : FormAt 3 k)
    (v : Fin (k + 1) → Fin 3 → ℂ) :
    wedge1 L ω v = ∑ r : Fin (k + 1), ((-1 : ℤ) ^ (r : ℕ)) • (L (v r) * ω (r.removeNth v)) := by
  simp [wedge1, alternatizeUncurryFin_apply]

private lemma wedge1_add_left {k : ℕ} (L₁ L₂ : (Fin 3 → ℂ) →L[ℝ] ℂ) (ω : FormAt 3 k) :
    wedge1 (L₁ + L₂) ω = wedge1 L₁ ω + wedge1 L₂ ω := by
  ext v; simp [wedge1_apply, add_mul, Finset.sum_add_distrib]

private lemma wedge1_add_right {k : ℕ} (L : (Fin 3 → ℂ) →L[ℝ] ℂ) (ω₁ ω₂ : FormAt 3 k) :
    wedge1 L (ω₁ + ω₂) = wedge1 L ω₁ + wedge1 L ω₂ := by
  ext v; simp [wedge1_apply, mul_add, Finset.sum_add_distrib]

private lemma wedge1_smul_right {k : ℕ} (L : (Fin 3 → ℂ) →L[ℝ] ℂ) (c : ℂ) (ω : FormAt 3 k) :
    wedge1 L (c • ω) = c • wedge1 L ω := by
  ext v
  simp only [wedge1_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul, zsmul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

private lemma wedge1_zero_left {k : ℕ} (ω : FormAt 3 k) : wedge1 0 ω = 0 := by
  ext v; simp [wedge1_apply]

/-- A 1-form L is holomorphic (type (1,0)) if L(I u) = I * L(u). -/
private def IsHol1 (L : (Fin 3 → ℂ) →L[ℝ] ℂ) : Prop :=
  ∀ u, L (Complex.I • u) = Complex.I * L u

/-- A 1-form L is antiholomorphic (type (0,1)) if L(I u) = -I * L(u). -/
private def IsAntiHol1 (L : (Fin 3 → ℂ) →L[ℝ] ℂ) : Prop :=
  ∀ u, L (Complex.I • u) = -Complex.I * L u

private lemma projPQ_wedge1_of_hol {p q : ℕ} {L : (Fin 3 → ℂ) →L[ℝ] ℂ} (hL : IsHol1 L)
    (ω : FormAt 3 (p + q)) (hω : projPQ 3 p q ω = ω) :
    projPQ 3 p (q + 1) (wedge1 L ω) = 0 := by
  ext v
  simp only [projPQ_apply', wedge1_apply]
  have hzero :
      ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + (q + 1)))),
        ∑ ε : Fin (p + (q + 1)) → Bool,
          (∏ j : Fin (p + (q + 1)), hodgeWeight (decide (j ∈ S)) (ε j)) *
            ∑ r : Fin (p + (q + 1)),
              ((-1 : ℤ) ^ (r : ℕ)) • (L (applyBoolI' ε v r) * ω (r.removeNth (applyBoolI' ε v))) = 0 := by
    have hswap :
        ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + (q + 1)))),
          ∑ ε : Fin (p + (q + 1)) → Bool,
            (∏ j : Fin (p + (q + 1)), hodgeWeight (decide (j ∈ S)) (ε j)) *
              ∑ r : Fin (p + (q + 1)),
                ((-1 : ℤ) ^ (r : ℕ)) • (L (applyBoolI' ε v r) * ω (r.removeNth (applyBoolI' ε v))) =
        ∑ r : Fin (p + (q + 1)), ((-1 : ℤ) ^ (r : ℕ)) •
          ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + (q + 1)))),
            ∑ ε : Fin (p + (q + 1)) → Bool,
              (∏ j : Fin (p + (q + 1)), hodgeWeight (decide (j ∈ S)) (ε j)) *
                (L (applyBoolI' ε v r) * ω (r.removeNth (applyBoolI' ε v))) := by
      simp_rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext S
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun ε _ => ?_
      simp [zsmul_eq_mul]; ring
    rw [hswap]
    refine Finset.sum_eq_zero fun r _ => ?_
    suffices hterm :
        ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + (q + 1)))),
          ∑ ε : Fin (p + (q + 1)) → Bool,
            (∏ j : Fin (p + (q + 1)), hodgeWeight (decide (j ∈ S)) (ε j)) *
              (L (applyBoolI' ε v r) * ω (r.removeNth (applyBoolI' ε v))) = 0 by
      rw [hterm, smul_zero]
    let splitE (r : Fin (p + (q + 1))) :
        (Fin (p + (q + 1)) → Bool) ≃ Bool × (Fin (p + q) → Bool) :=
      { toFun := fun ε => (ε r, r.removeNth ε)
        invFun := fun p => Fin.insertNth (α := fun _ => Bool) r p.1 p.2
        left_inv := fun ε => by
          ext j; by_cases hj : j = r
          · subst hj; simp
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj; simp [Fin.removeNth]
        right_inv := fun ⟨b, ε'⟩ => by
          ext
          · simp
          · simp [Fin.removeNth] }
    have hsplit : ∀ S : Finset (Fin (p + (q + 1))),
        ∑ ε : Fin (p + (q + 1)) → Bool,
          (∏ j, hodgeWeight (decide (j ∈ S)) (ε j)) *
            (L (applyBoolI' ε v r) * ω (r.removeNth (applyBoolI' ε v))) =
        (if r ∈ S then (2 : ℂ) else 0) * L (v r) *
          ∑ ε' : Fin (p + q) → Bool,
            (∏ i : Fin (p + q), hodgeWeight (decide (r.succAbove i ∈ S)) (ε' i)) *
              ω (applyBoolI' ε' (r.removeNth v)) := by
      intro S
      rw [← Equiv.sum_comp (splitE r).symm, Fintype.sum_prod_type]
      have hfactor : ∀ b : Bool, ∀ ε' : Fin (p + q) → Bool,
          (∏ j, hodgeWeight (decide (j ∈ S)) ((splitE r).symm (b, ε') j)) *
            (L (applyBoolI' ((splitE r).symm (b, ε')) v r) *
              ω (r.removeNth (applyBoolI' ((splitE r).symm (b, ε')) v))) =
          (hodgeWeight (decide (r ∈ S)) b * (if b then Complex.I else 1)) * L (v r) *
            ((∏ i : Fin (p + q), hodgeWeight (decide (r.succAbove i ∈ S)) (ε' i)) *
              ω (applyBoolI' ε' (r.removeNth v))) := by
        intro b ε'
        have hprod : (∏ j : Fin (p + (q + 1)), hodgeWeight (decide (j ∈ S)) ((splitE r).symm (b, ε') j)) =
            hodgeWeight (decide (r ∈ S)) b *
              ∏ i : Fin (p + q), hodgeWeight (decide (r.succAbove i ∈ S)) (ε' i) :=
          (Fin.prod_univ_succAbove
            (fun j : Fin ((p + q) + 1) => hodgeWeight (decide (j ∈ S)) ((splitE r).symm (b, ε') j)) r).trans
            (by simp [splitE])
        have hLr : L (applyBoolI' ((splitE r).symm (b, ε')) v r) = (if b then Complex.I else 1) * L (v r) := by
          change L (if (splitE r).symm (b, ε') r then Complex.I • v r else v r) = _
          have hval : (splitE r).symm (b, ε') r = b := by simp [splitE]
          rw [hval]
          cases b
          · simp
          · simp only [↓reduceIte, hL (v r)]
        have hrem : r.removeNth (applyBoolI' ((splitE r).symm (b, ε')) v) = applyBoolI' ε' (r.removeNth v) := by
          ext i; simp [Fin.removeNth, applyBoolI', splitE]
        rw [hprod, hLr, hrem]; ring
      simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
      congr 1; congr 1
      by_cases hr : r ∈ S <;> simp [hr, Fintype.sum_bool, hodgeWeight, Complex.I_sq] <;> ring
    simp_rw [hsplit]
    refine Finset.sum_eq_zero fun S hS => ?_
    by_cases hr : r ∈ S
    · simp only [hr, ↓reduceIte]
      have hcardS : S.card = p := (Finset.mem_powersetCard.mp hS).2
      set S' : Finset (Fin (p + q)) := Finset.univ.filter fun i => r.succAbove i ∈ S
      have hcardS' : S'.card < p := by
        have him : S'.map ⟨r.succAbove, Fin.succAbove_right_injective⟩ = S.erase r := by
          ext j; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Finset.mem_erase, S']
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨Fin.succAbove_ne r i, hi⟩
          · rintro ⟨hne, hj⟩
            obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨i, hj, rfl⟩
        have hc : S'.card = (S.erase r).card := by
          rw [← Finset.card_map ⟨r.succAbove, Fin.succAbove_right_injective⟩, him]
        rw [hc, Finset.card_erase_of_mem hr, hcardS]
        have hp_pos : 0 < p := by
          rw [← hcardS]; exact Finset.card_pos.mpr ⟨r, hr⟩
        omega
      have hinner : ∑ ε' : Fin (p + q) → Bool,
          (∏ i : Fin (p + q), hodgeWeight (decide (r.succAbove i ∈ S)) (ε' i)) *
            ω (applyBoolI' ε' (r.removeNth v)) = 0 := by
        have hps : projSet S' ω.toMultilinearMap (r.removeNth v) = 0 := by
          rw [← hω]
          have hcomb : projSet S' (projPQ 3 p q ω).toMultilinearMap (r.removeNth v) =
              ∑ T ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
                (((2 : ℂ) ^ (p + q))⁻¹ *
                  ∑ ε' : Fin (p + q) → Bool,
                    (∏ i, hodgeWeight (decide (i ∈ S')) (ε' i)) *
                      projSet T ω.toMultilinearMap (applyBoolI' ε' (r.removeNth v))) := by
            unfold projSet
            have hswap2 :
                ∑ ε' : Fin (p + q) → Bool,
                  (∏ i, hodgeWeight (decide (i ∈ S')) (ε' i)) *
                    (((2 : ℂ) ^ (p + q))⁻¹ *
                      ∑ T ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
                        ∑ ε₂ : Fin (p + q) → Bool,
                          (∏ i, hodgeWeight (decide (i ∈ T)) (ε₂ i)) *
                            ω (applyBoolI' ε₂ (applyBoolI' ε' (r.removeNth v)))) =
                ∑ T ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
                  ∑ ε' : Fin (p + q) → Bool,
                    (∏ i, hodgeWeight (decide (i ∈ S')) (ε' i)) *
                      (((2 : ℂ) ^ (p + q))⁻¹ *
                        ∑ ε₂ : Fin (p + q) → Bool,
                          (∏ i, hodgeWeight (decide (i ∈ T)) (ε₂ i)) *
                            ω.toMultilinearMap (applyBoolI' ε₂ (applyBoolI' ε' (r.removeNth v)))) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun ε' _ =>
                Finset.sum_congr rfl fun ε₂ _ => rfl
            change ((2 : ℂ) ^ (p + q))⁻¹ *
              ∑ ε' : Fin (p + q) → Bool,
                (∏ i, hodgeWeight (decide (i ∈ S')) (ε' i)) *
                  projPQ 3 p q ω (applyBoolI' ε' (r.removeNth v)) = _
            simp_rw [projPQ_apply']
            rw [hswap2, Finset.mul_sum]
          rw [hcomb]
          refine Finset.sum_eq_zero fun T hT => ?_
          rw [projSet_projSet]
          have hne : S' ≠ T := fun heq => by
            have hcardT : T.card = p := (Finset.mem_powersetCard.mp hT).2
            rw [heq, hcardT] at hcardS'
            omega
          simp [hne]
        unfold projSet at hps
        have hpow : ((2 : ℂ) ^ (p + q))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ two_ne_zero)
        have hsum0 := (mul_eq_zero.mp hps).resolve_left hpow
        simpa [S'] using hsum0
      rw [hinner, mul_zero]
    · simp [hr]
  exact mul_eq_zero_of_right _ hzero

private lemma projPQ_wedge1_of_antihol {p q : ℕ} {L : (Fin 3 → ℂ) →L[ℝ] ℂ} (hL : IsAntiHol1 L)
    (ω : FormAt 3 (p + q)) :
    projPQ 3 p (q + 1) (wedge1 L ω) = wedge1 L (projPQ 3 p q ω) := by
  ext v
  simp only [projPQ_apply', wedge1_apply]
  have hswap :
      ((2 : ℂ) ^ (p + (q + 1)))⁻¹ *
        ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + (q + 1)))),
          ∑ ε : Fin (p + (q + 1)) → Bool,
            (∏ j : Fin (p + (q + 1)), hodgeWeight (decide (j ∈ S)) (ε j)) *
              ∑ r : Fin (p + (q + 1)),
                ((-1 : ℤ) ^ (r : ℕ)) • (L (applyBoolI' ε v r) * ω (r.removeNth (applyBoolI' ε v))) =
      ∑ r : Fin (p + (q + 1)), ((-1 : ℤ) ^ (r : ℕ)) •
        (((2 : ℂ) ^ (p + (q + 1)))⁻¹ *
          ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + (q + 1)))),
            ∑ ε : Fin (p + (q + 1)) → Bool,
              (∏ j : Fin (p + (q + 1)), hodgeWeight (decide (j ∈ S)) (ε j)) *
                (L (applyBoolI' ε v r) * ω (r.removeNth (applyBoolI' ε v)))) := by
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext S
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    simp only [zsmul_eq_mul]; ring
  refine hswap.trans ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  let splitE (r : Fin (p + (q + 1))) :
      (Fin (p + (q + 1)) → Bool) ≃ Bool × (Fin (p + q) → Bool) :=
    { toFun := fun ε => (ε r, r.removeNth ε)
      invFun := fun p => Fin.insertNth (α := fun _ => Bool) r p.1 p.2
      left_inv := fun ε => by
        ext j; by_cases hj : j = r
        · subst hj; simp
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj; simp [Fin.removeNth]
      right_inv := fun ⟨b, ε'⟩ => by
        ext
        · simp
        · simp [Fin.removeNth] }
  have hsplit : ∀ S : Finset (Fin (p + (q + 1))),
      ∑ ε : Fin (p + (q + 1)) → Bool,
        (∏ j, hodgeWeight (decide (j ∈ S)) (ε j)) *
          (L (applyBoolI' ε v r) * ω (r.removeNth (applyBoolI' ε v))) =
      (if r ∉ S then (2 : ℂ) else 0) * L (v r) *
        ∑ ε' : Fin (p + q) → Bool,
          (∏ i : Fin (p + q), hodgeWeight (decide (r.succAbove i ∈ S)) (ε' i)) *
            ω (applyBoolI' ε' (r.removeNth v)) := by
    intro S
    rw [← Equiv.sum_comp (splitE r).symm, Fintype.sum_prod_type]
    have hfactor : ∀ b : Bool, ∀ ε' : Fin (p + q) → Bool,
        (∏ j, hodgeWeight (decide (j ∈ S)) ((splitE r).symm (b, ε') j)) *
          (L (applyBoolI' ((splitE r).symm (b, ε')) v r) *
            ω (r.removeNth (applyBoolI' ((splitE r).symm (b, ε')) v))) =
        (hodgeWeight (decide (r ∈ S)) b * (if b then -Complex.I else 1)) * L (v r) *
          ((∏ i : Fin (p + q), hodgeWeight (decide (r.succAbove i ∈ S)) (ε' i)) *
            ω (applyBoolI' ε' (r.removeNth v))) := by
      intro b ε'
      have hprod : (∏ j : Fin (p + (q + 1)), hodgeWeight (decide (j ∈ S)) ((splitE r).symm (b, ε') j)) =
          hodgeWeight (decide (r ∈ S)) b *
            ∏ i : Fin (p + q), hodgeWeight (decide (r.succAbove i ∈ S)) (ε' i) :=
        (Fin.prod_univ_succAbove
          (fun j : Fin ((p + q) + 1) => hodgeWeight (decide (j ∈ S)) ((splitE r).symm (b, ε') j)) r).trans
          (by simp [splitE])
      have hLr : L (applyBoolI' ((splitE r).symm (b, ε')) v r) = (if b then -Complex.I else 1) * L (v r) := by
        change L (if (splitE r).symm (b, ε') r then Complex.I • v r else v r) = _
        have hval : (splitE r).symm (b, ε') r = b := by simp [splitE]
        rw [hval]
        cases b
        · simp
        · simp only [↓reduceIte, hL (v r)]
      have hrem : r.removeNth (applyBoolI' ((splitE r).symm (b, ε')) v) = applyBoolI' ε' (r.removeNth v) := by
        ext i; simp [Fin.removeNth, applyBoolI', splitE]
      rw [hprod, hLr, hrem]; ring
    simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1; congr 1
    by_cases hr : r ∈ S <;> simp [hr, Fintype.sum_bool, hodgeWeight, Complex.I_sq] <;> ring
  simp_rw [hsplit]
  have hbij :
      ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + (q + 1)))),
        (if r ∉ S then (2 : ℂ) else 0) * L (v r) *
          ∑ ε' : Fin (p + q) → Bool,
            (∏ i : Fin (p + q), hodgeWeight (decide (r.succAbove i ∈ S)) (ε' i)) *
              ω (applyBoolI' ε' (r.removeNth v)) =
      2 * L (v r) *
        ∑ T ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
          ∑ ε' : Fin (p + q) → Bool,
            (∏ i : Fin (p + q), hodgeWeight (decide (i ∈ T)) (ε' i)) *
              ω (applyBoolI' ε' (r.removeNth v)) := by
    rw [Finset.mul_sum]
    have hfilt :
        ∑ S ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + (q + 1)))),
          (if r ∉ S then (2 : ℂ) else 0) * L (v r) *
            ∑ ε' : Fin (p + q) → Bool,
              (∏ i : Fin (p + q), hodgeWeight (decide (r.succAbove i ∈ S)) (ε' i)) *
                ω (applyBoolI' ε' (r.removeNth v)) =
        ∑ S ∈ (Finset.powersetCard p (Finset.univ : Finset (Fin (p + (q + 1))))).filter (fun S => r ∉ S),
          2 * L (v r) *
            ∑ ε' : Fin (p + q) → Bool,
              (∏ i : Fin (p + q), hodgeWeight (decide (r.succAbove i ∈ S)) (ε' i)) *
                ω (applyBoolI' ε' (r.removeNth v)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun T _ => T.map ⟨r.succAbove, Fin.succAbove_right_injective⟩) ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, by simp [(Finset.mem_powersetCard.mp hT).2]⟩, ?_⟩
      simp [Fin.succAbove_ne]
    · intro T₁ _ T₂ _ h
      exact Finset.map_injective ⟨r.succAbove, Fin.succAbove_right_injective⟩ h
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      refine ⟨Finset.univ.filter (fun i => r.succAbove i ∈ S), ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        have him : (Finset.univ.filter fun i => r.succAbove i ∈ S).map
            ⟨r.succAbove, Fin.succAbove_right_injective⟩ = S := by
          ext j; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hj
            have hne : j ≠ r := fun heq => hS.2 (heq ▸ hj)
            obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨i, hj, rfl⟩
        have hc := congr_arg Finset.card him
        rw [Finset.card_map, hS.1.2] at hc
        exact hc
      · ext j; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hj
          have hne : j ≠ r := fun heq => hS.2 (heq ▸ hj)
          obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
          exact ⟨i, hj, rfl⟩
    · intro T _
      congr 1
      refine Finset.sum_congr rfl fun ε' _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
  rw [hbij]
  have hpow : ((2 : ℂ) ^ (p + (q + 1)))⁻¹ * (2 : ℂ) = ((2 : ℂ) ^ (p + q))⁻¹ := by
    rw [show p + (q + 1) = (p + q) + 1 by omega, pow_succ, mul_inv, mul_assoc,
      inv_mul_cancel₀ two_ne_zero, mul_one]
  set Ssum := ∑ T ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
    ∑ ε' : Fin (p + q) → Bool,
      (∏ i : Fin (p + q), hodgeWeight (decide (i ∈ T)) (ε' i)) * ω (applyBoolI' ε' (r.removeNth v))
  calc ((2 : ℂ) ^ (p + (q + 1)))⁻¹ * (2 * L (v r) * Ssum)
      = (((2 : ℂ) ^ (p + (q + 1)))⁻¹ * 2) * (L (v r) * Ssum) := by ring
    _ = ((2 : ℂ) ^ (p + q))⁻¹ * (L (v r) * Ssum) := by rw [hpow]
    _ = L (v r) * (((2 : ℂ) ^ (p + q))⁻¹ * Ssum) := by ring

private abbrev consV {k : ℕ} (w : Fin 3 → ℂ) (v : Fin k → Fin 3 → ℂ) : Fin (k + 1) → Fin 3 → ℂ :=
  Fin.cons (α := fun _ => Fin 3 → ℂ) w v

/-- Interior contraction with the (0,1)-vector (w + I * (I • w)) / 2. -/
private def iotaBarAlt {k : ℕ} (w : Fin 3 → ℂ) (ω : FormAt 3 (k + 1)) :
    (Fin 3 → ℂ) [⋀^Fin k]→ₗ[ℝ] ℂ where
  toFun v := (2 : ℂ)⁻¹ * (ω (consV w v) + Complex.I * ω (consV (Complex.I • w) v))
  map_update_add' v i x y := by
    have hcu : ∀ a u, consV a (Function.update v i u) = Function.update (consV a v) i.succ u := by
      intro a u; ext j
      refine Fin.cases ?_ ?_ j
      · simp [consV, Function.update_of_ne (Fin.succ_ne_zero i).symm]
      · intro m
        by_cases hm : m = i
        · subst hm; simp [consV]
        · simp [consV, Function.update_of_ne hm, Function.update_of_ne ((Fin.succ_injective _).ne hm)]
    simp only [hcu]
    rw [ω.map_update_add, ω.map_update_add]
    ring
  map_update_smul' v i r x := by
    have hcu : ∀ a u, consV a (Function.update v i u) = Function.update (consV a v) i.succ u := by
      intro a u; ext j
      refine Fin.cases ?_ ?_ j
      · simp [consV, Function.update_of_ne (Fin.succ_ne_zero i).symm]
      · intro m
        by_cases hm : m = i
        · subst hm; simp [consV]
        · simp [consV, Function.update_of_ne hm, Function.update_of_ne ((Fin.succ_injective _).ne hm)]
    simp only [hcu, Complex.real_smul]
    rw [ω.map_update_smul, ω.map_update_smul]
    simp only [Complex.real_smul]; ring
  map_eq_zero_of_eq' v a b hab hne := by
    have h1 : ω (consV w v) = 0 :=
      ω.map_eq_zero_of_eq (consV w v) (by simpa [consV] using hab : consV w v a.succ = consV w v b.succ)
        (Fin.succ_injective _ |>.ne hne)
    have h2 : ω (consV (Complex.I • w) v) = 0 :=
      ω.map_eq_zero_of_eq (consV (Complex.I • w) v)
        (by simpa [consV] using hab : consV (Complex.I • w) v a.succ = consV (Complex.I • w) v b.succ)
        (Fin.succ_injective _ |>.ne hne)
    rw [h1, h2]; ring

/-- Continuous interior contraction iotaBar w : FormAt 3 (k + 1) -> FormAt 3 k. -/
def iotaBar {k : ℕ} (w : Fin 3 → ℂ) (ω : FormAt 3 (k + 1)) : FormAt 3 k :=
  (iotaBarAlt w ω).mkContinuous (‖w‖ * ‖ω‖) fun v => by
    show ‖(2 : ℂ)⁻¹ * (ω (consV w v) + Complex.I * ω (consV (Complex.I • w) v))‖ ≤
      ‖w‖ * ‖ω‖ * ∏ i, ‖v i‖
    rw [norm_mul, norm_inv, Complex.norm_ofNat]
    have h1 : ‖ω (consV w v)‖ ≤ ‖w‖ * ‖ω‖ * ∏ i, ‖v i‖ := by
      calc ‖ω (consV w v)‖ ≤ ‖ω‖ * ∏ j : Fin (k + 1), ‖consV w v j‖ := ω.le_opNorm (consV w v)
        _ = ‖ω‖ * (‖w‖ * ∏ i : Fin k, ‖v i‖) := by
            rw [Fin.prod_univ_succ (fun j : Fin (k + 1) => ‖consV w v j‖)]; simp [consV]
        _ = ‖w‖ * ‖ω‖ * ∏ i, ‖v i‖ := by ring
    have h2 : ‖Complex.I * ω (consV (Complex.I • w) v)‖ ≤ ‖w‖ * ‖ω‖ * ∏ i, ‖v i‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
      calc ‖ω (consV (Complex.I • w) v)‖
          ≤ ‖ω‖ * ∏ j : Fin (k + 1), ‖consV (Complex.I • w) v j‖ := ω.le_opNorm (consV (Complex.I • w) v)
        _ = ‖ω‖ * (‖Complex.I • w‖ * ∏ i : Fin k, ‖v i‖) := by
            rw [Fin.prod_univ_succ (fun j : Fin (k + 1) => ‖consV (Complex.I • w) v j‖)]; simp [consV]
        _ = ‖w‖ * ‖ω‖ * ∏ i, ‖v i‖ := by rw [norm_smul, Complex.norm_I, one_mul]; ring
    calc (2 : ℝ)⁻¹ * ‖ω (consV w v) + Complex.I * ω (consV (Complex.I • w) v)‖
        ≤ (2 : ℝ)⁻¹ * (‖ω (consV w v)‖ + ‖Complex.I * ω (consV (Complex.I • w) v)‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ (2 : ℝ)⁻¹ * (‖w‖ * ‖ω‖ * ∏ i, ‖v i‖ + ‖w‖ * ‖ω‖ * ∏ i, ‖v i‖) := by gcongr
      _ = ‖w‖ * ‖ω‖ * ∏ i, ‖v i‖ := by ring

private lemma iotaBar_norm_le {k : ℕ} (w : Fin 3 → ℂ) (ω : FormAt 3 (k + 1)) :
    ‖iotaBar w ω‖ ≤ ‖w‖ * ‖ω‖ :=
  (iotaBarAlt w ω).mkContinuous_norm_le (mul_nonneg (norm_nonneg w) (norm_nonneg ω)) _

/-- Cartan homotopy formula: if L is (0,1) and L w = 1, then iotaBar w (L ∧ ω) + L ∧ (iotaBar w ω) = ω. -/
private lemma cartan_iotaBar_wedge1 {k : ℕ} {L : (Fin 3 → ℂ) →L[ℝ] ℂ} {w : Fin 3 → ℂ}
    (hL : IsAntiHol1 L) (hLw : L w = 1) (ω : FormAt 3 (k + 1)) :
    iotaBar w (wedge1 L ω) + wedge1 L (iotaBar w ω) = ω := by
  ext v
  simp only [ContinuousAlternatingMap.add_apply, wedge1_apply]
  have hcons : ∀ u : Fin 3 → ℂ,
      wedge1 L ω (consV u v) =
        L u * ω v - ∑ r : Fin (k + 1), ((-1 : ℤ) ^ (r : ℕ)) • (L (v r) * ω (consV u (r.removeNth v))) := by
    intro u
    rw [wedge1_apply, Fin.sum_univ_succ]
    simp only [consV, Fin.val_zero, pow_zero, one_zsmul, Fin.cons_zero, Fin.removeNth_zero, Fin.tail_cons,
      Fin.val_succ, pow_succ, Fin.cons_succ]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have hrem : r.succ.removeNth (consV u v) = consV u (r.removeNth v) := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [consV, Fin.removeNth]
      · intro j; simp [consV, Fin.removeNth, Fin.succ_succAbove_succ]
    rw [hrem]
    simp only [zsmul_eq_mul]; push_cast; ring
  change (2 : ℂ)⁻¹ * (wedge1 L ω (consV w v) + Complex.I * wedge1 L ω (consV (Complex.I • w) v)) +
    ∑ r : Fin (k + 1), ((-1 : ℤ) ^ (r : ℕ)) •
      (L (v r) * ((2 : ℂ)⁻¹ * (ω (consV w (r.removeNth v)) +
        Complex.I * ω (consV (Complex.I • w) (r.removeNth v))))) = ω v
  rw [hcons w, hcons (Complex.I • w), hL w, hLw]
  have hcancel :
      (2 : ℂ)⁻¹ * ((1 * ω v - ∑ r : Fin (k + 1), ((-1 : ℤ) ^ (r : ℕ)) • (L (v r) * ω (consV w (r.removeNth v)))) +
        Complex.I * (-Complex.I * 1 * ω v -
          ∑ r : Fin (k + 1), ((-1 : ℤ) ^ (r : ℕ)) • (L (v r) * ω (consV (Complex.I • w) (r.removeNth v))))) =
      ω v - ∑ r : Fin (k + 1), ((-1 : ℤ) ^ (r : ℕ)) •
        (L (v r) * ((2 : ℂ)⁻¹ * (ω (consV w (r.removeNth v)) +
          Complex.I * ω (consV (Complex.I • w) (r.removeNth v))))) := by
    have hcoeff : (2 : ℂ)⁻¹ * (1 * ω v + Complex.I * (-Complex.I * 1 * ω v)) = ω v := by
      ring_nf; simp [Complex.I_sq]; ring
    conv_rhs => rw [← hcoeff]
    have hsum :
        ∑ r : Fin (k + 1), ((-1 : ℤ) ^ (r : ℕ)) •
          (L (v r) * ((2 : ℂ)⁻¹ * (ω (consV w (r.removeNth v)) +
            Complex.I * ω (consV (Complex.I • w) (r.removeNth v))))) =
        (2 : ℂ)⁻¹ * ((∑ r : Fin (k + 1), ((-1 : ℤ) ^ (r : ℕ)) • (L (v r) * ω (consV w (r.removeNth v)))) +
          Complex.I * ∑ r : Fin (k + 1), ((-1 : ℤ) ^ (r : ℕ)) • (L (v r) * ω (consV (Complex.I • w) (r.removeNth v)))) := by
      symm
      rw [mul_add, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp [zsmul_eq_mul]; ring
    rw [hsum]
    ring
  rw [hcancel, sub_add_cancel]

/-! ### Section 4b: Dimension of PQSpace 1 1 and PQSpace 2 2 (both equal 9) -/

/-- Algebraic (p, q)-forms on C^3. -/
def PQSpace (p q : ℕ) : Submodule ℂ (FormAt 3 (p + q)) :=
  LinearMap.range (projPQ 3 p q).toLinearMap

private lemma mem_PQSpace_iff {p q : ℕ} (ω : FormAt 3 (p + q)) :
    ω ∈ PQSpace p q ↔ projPQ 3 p q ω = ω := by
  constructor
  · rintro ⟨η, rfl⟩; exact projPQ_idem η
  · intro h; exact ⟨ω, h⟩

/-- Standard coordinate 1-form dz_a : C^3 -> C (type (1,0)). -/
private def dzForm (a : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj (R := ℂ) a).restrictScalars ℝ

/-- Standard conjugate coordinate 1-form dbarz_b : C^3 -> C (type (0,1)). -/
private def dbarzForm (b : Fin 3) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
  Complex.conjCLE.toContinuousLinearMap.comp (dzForm b)

private lemma dzForm_apply (a : Fin 3) (v : Fin 3 → ℂ) : dzForm a v = v a := rfl

private lemma dbarzForm_apply (b : Fin 3) (v : Fin 3 → ℂ) : dbarzForm b v = star (v b) := rfl

private lemma isHol1_dzForm (a : Fin 3) : IsHol1 (dzForm a) := by
  intro u; simp [dzForm_apply]

private lemma isAntiHol1_dbarzForm (b : Fin 3) : IsAntiHol1 (dbarzForm b) := by
  intro u; simp [dbarzForm_apply, mul_comm]

/-- Standard basis vector E_a in C^3. -/
private def stdE (a : Fin 3) : Fin 3 → ℂ := Pi.single a 1

/-- Complexification of an R-multilinear form on C^3 evaluated on (a_j, isHol_j) basis vectors.
For isHol = true, we evaluate on partial_{z_a} = (1/2)(E_a - I (I E_a));
for isHol = false, we evaluate on partial_{bar z_a} = (1/2)(E_a + I (I E_a)). -/
private def evalComplexBasis {k : ℕ} (ω : FormAt 3 k) (f : Fin k → Fin 3 × Bool) : ℂ :=
  ((2 : ℂ) ^ k)⁻¹ *
    ∑ ε : Fin k → Bool,
      (∏ j : Fin k, hodgeWeight (f j).2 (ε j)) *
        ω (fun j => if ε j then Complex.I • stdE (f j).1 else stdE (f j).1)

/-- Reconstruction identity: any R-alternating k-form on C^3 is determined by evalComplexBasis. -/
private lemma form_eq_sum_evalComplexBasis {k : ℕ} (ω : FormAt 3 k) (v : Fin k → Fin 3 → ℂ) :
    ω v = ∑ f : Fin k → Fin 3 × Bool,
      (∏ j : Fin k, if (f j).2 then v j (f j).1 else star (v j (f j).1)) *
        evalComplexBasis ω f := by
  have hexpand : ∀ u : Fin 3 → ℂ,
      u = ∑ ab : Fin 3 × Bool,
        (if ab.2 then (u ab.1).re else (u ab.1).im) •
          (if ab.2 then stdE ab.1 else Complex.I • stdE ab.1) := by
    intro u
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Fintype.sum_prod_type,
      Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, stdE]
    rw [Finset.sum_eq_single a (fun b _ hba => by simp [Pi.single_eq_of_ne (Ne.symm hba)]) (by simp)]
    simp only [Pi.single_eq_same, smul_eq_mul, mul_one]
    exact (Complex.re_add_im (u a)).symm
  have hmulti :
      ω v = ∑ g : Fin k → Fin 3 × Bool,
        (∏ j : Fin k, ((if (g j).2 then (v j (g j).1).re else (v j (g j).1).im : ℝ) : ℂ)) *
          ω (fun j => if (g j).2 then stdE (g j).1 else Complex.I • stdE (g j).1) := by
    have hv : v = fun j => ∑ ab : Fin 3 × Bool,
        (if ab.2 then (v j ab.1).re else (v j ab.1).im) •
          (if ab.2 then stdE ab.1 else Complex.I • stdE ab.1) := by
      ext j; exact congr_fun (hexpand (v j)) _
    conv_lhs => rw [hv]
    change ω.toMultilinearMap _ = _
    rw [ω.toMultilinearMap.map_sum_finset]
    simp only [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [ω.toMultilinearMap.map_smul_univ]
    simp only [Complex.real_smul]
    congr 1
    push_cast; rfl
  rw [hmulti]
  -- Swap sum over f and ε on RHS and collapse the bool sum per coordinate
  unfold evalComplexBasis
  have hrhs :
      (∑ f : Fin k → Fin 3 × Bool,
        (∏ j : Fin k, if (f j).2 then v j (f j).1 else star (v j (f j).1)) *
          (((2 : ℂ) ^ k)⁻¹ *
            ∑ ε : Fin k → Bool,
              (∏ j : Fin k, hodgeWeight (f j).2 (ε j)) *
                ω (fun j => if ε j then Complex.I • stdE (f j).1 else stdE (f j).1))) =
      ∑ a : Fin k → Fin 3, ∑ ε : Fin k → Bool,
        (∏ j : Fin k,
          ((2 : ℂ)⁻¹ *
            ∑ h : Bool, (if h then v j (a j) else star (v j (a j))) * hodgeWeight h (ε j))) *
          ω (fun j => if ε j then Complex.I • stdE (a j) else stdE (a j)) := by
    let splitF : (Fin k → Fin 3 × Bool) ≃ (Fin k → Fin 3) × (Fin k → Bool) :=
      Equiv.arrowProdEquivProdArrow _ _ _
    rw [← Equiv.sum_comp splitF.symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hstep :
        (∑ hb : Fin k → Bool,
          (∏ j : Fin k, if hb j then v j (a j) else star (v j (a j))) *
            (((2 : ℂ) ^ k)⁻¹ *
              ∑ ε : Fin k → Bool,
                (∏ j : Fin k, hodgeWeight (hb j) (ε j)) *
                  ω (fun j => if ε j then Complex.I • stdE (a j) else stdE (a j)))) =
        ∑ ε : Fin k → Bool,
          (((2 : ℂ) ^ k)⁻¹ *
            ∑ hb : Fin k → Bool,
              ∏ j : Fin k, (if hb j then v j (a j) else star (v j (a j))) * hodgeWeight (hb j) (ε j)) *
            ω (fun j => if ε j then Complex.I • stdE (a j) else stdE (a j)) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun hb _ => ?_
      rw [Finset.prod_mul_distrib]; ring
    simp only [splitF, Equiv.arrowProdEquivProdArrow_symm_apply]
    rw [hstep]
    refine Finset.sum_congr rfl fun ε _ => ?_
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow,
      Fintype.prod_sum]
  rw [hrhs]
  have hsingle : ∀ (z : ℂ) (e : Bool),
      (2 : ℂ)⁻¹ * ∑ h : Bool, (if h then z else star z) * hodgeWeight h e =
        if !e then (z.re : ℂ) else (z.im : ℂ) := by
    intro z e
    cases e
    · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, hodgeWeight, mul_one,
        Bool.not_false]
      apply Complex.ext
      · simp [Complex.star_def]; ring
      · simp [Complex.star_def]
    · simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, hodgeWeight, Bool.not_true]
      apply Complex.ext
      · simp [Complex.star_def]; ring
      · simp [Complex.star_def]
  simp_rw [hsingle]
  let equivG : (Fin k → Fin 3 × Bool) ≃ (Fin k → Fin 3) × (Fin k → Bool) :=
    { toFun := fun g => (fun j => (g j).1, fun j => !(g j).2)
      invFun := fun p j => (p.1 j, !(p.2 j))
      left_inv := fun g => by ext j <;> simp
      right_inv := fun ⟨a, ε⟩ => by ext j <;> simp }
  rw [← Equiv.sum_comp equivG.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun ε _ => ?_
  congr 1
  · congr 1; funext j; cases h : ε j <;> simp [equivG, h]
  · congr 1; funext j; cases h : ε j <;> simp [equivG, h]

/-- For ω ∈ PQSpace p q, evalComplexBasis ω f vanishes unless #{j | (f j).2 = true} = p. -/
private lemma evalComplexBasis_eq_zero_of_card_ne {p q : ℕ} {ω : FormAt 3 (p + q)}
    (hω : projPQ 3 p q ω = ω) (f : Fin (p + q) → Fin 3 × Bool)
    (hcard : (Finset.univ.filter fun j => (f j).2 = true).card ≠ p) :
    evalComplexBasis ω f = 0 := by
  set S : Finset (Fin (p + q)) := Finset.univ.filter fun j => (f j).2 = true
  have hS_eq : ∀ j, decide (j ∈ S) = (f j).2 := by
    intro j; simp [S]
  have hval : evalComplexBasis ω f = projSet S ω.toMultilinearMap (fun j => stdE (f j).1) := by
    unfold evalComplexBasis projSet
    congr 1
    refine Finset.sum_congr rfl fun ε _ => ?_
    simp_rw [hS_eq]; rfl
  rw [hval, ← hω]
  have hcomb : projSet S (projPQ 3 p q ω).toMultilinearMap (fun j => stdE (f j).1) =
      ∑ T ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
        (((2 : ℂ) ^ (p + q))⁻¹ *
          ∑ ε : Fin (p + q) → Bool,
            (∏ j, hodgeWeight (decide (j ∈ S)) (ε j)) *
              projSet T ω.toMultilinearMap (applyBoolI' ε (fun j => stdE (f j).1))) := by
    unfold projSet
    have hswap :
        ∑ ε : Fin (p + q) → Bool,
          (∏ j, hodgeWeight (decide (j ∈ S)) (ε j)) *
            (((2 : ℂ) ^ (p + q))⁻¹ *
              ∑ T ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
                ∑ ε₂ : Fin (p + q) → Bool,
                  (∏ j, hodgeWeight (decide (j ∈ T)) (ε₂ j)) *
                    ω (applyBoolI' ε₂ (applyBoolI' ε (fun j => stdE (f j).1)))) =
        ∑ T ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + q))),
          ∑ ε : Fin (p + q) → Bool,
            (∏ j, hodgeWeight (decide (j ∈ S)) (ε j)) *
              (((2 : ℂ) ^ (p + q))⁻¹ *
                ∑ ε₂ : Fin (p + q) → Bool,
                  (∏ j, hodgeWeight (decide (j ∈ T)) (ε₂ j)) *
                    ω.toMultilinearMap (applyBoolI' ε₂ (applyBoolI' ε (fun j => stdE (f j).1)))) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun ε _ =>
        Finset.sum_congr rfl fun ε₂ _ => rfl
    change ((2 : ℂ) ^ (p + q))⁻¹ *
      ∑ ε : Fin (p + q) → Bool,
        (∏ j, hodgeWeight (decide (j ∈ S)) (ε j)) *
          projPQ 3 p q ω (applyBoolI' ε (fun j => stdE (f j).1)) = _
    simp_rw [projPQ_apply']
    rw [hswap, Finset.mul_sum]
  rw [hcomb]
  refine Finset.sum_eq_zero fun T hT => ?_
  rw [projSet_projSet]
  have hne : S ≠ T := fun h => hcard (h ▸ (Finset.mem_powersetCard.mp hT).2)
  simp [hne]

/-- evalComplexBasis is alternating under permutations of Fin k. -/
private lemma evalComplexBasis_perm {k : ℕ} (ω : FormAt 3 k) (f : Fin k → Fin 3 × Bool)
    (σ : Equiv.Perm (Fin k)) :
    evalComplexBasis ω (f ∘ σ) = (Equiv.Perm.sign σ : ℤ) • evalComplexBasis ω f := by
  unfold evalComplexBasis
  rw [zsmul_eq_mul, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  let eσ : (Fin k → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun ε j => ε (σ j)
      invFun := fun ε j => ε (σ.symm j)
      left_inv := fun ε => by funext j; simp
      right_inv := fun ε => by funext j; simp }
  conv_lhs => rw [← Equiv.sum_comp eσ]
  refine Finset.sum_congr rfl fun ε _ => ?_
  have hprod : ∏ j : Fin k, hodgeWeight ((f ∘ σ) j).2 (eσ ε j) =
      ∏ j : Fin k, hodgeWeight (f j).2 (ε j) :=
    Fintype.prod_equiv σ _ _ fun j => rfl
  have harg : (fun j : Fin k => if eσ ε j
      then Complex.I • stdE ((f ∘ σ) j).1 else stdE ((f ∘ σ) j).1) =
      (fun j : Fin k => if ε j then Complex.I • stdE (f j).1 else stdE (f j).1) ∘ σ := rfl
  rw [hprod, harg]
  have hp := ω.toAlternatingMap.map_perm (fun j => if ε j then Complex.I • stdE (f j).1 else stdE (f j).1) σ
  simp only [ContinuousAlternatingMap.coe_toAlternatingMap, Units.smul_def, zsmul_eq_mul] at hp
  rw [hp]; ring

private lemma evalComplexBasis_eq_zero_of_eq {k : ℕ} (ω : FormAt 3 k) (f : Fin k → Fin 3 × Bool)
    {a b : Fin k} (hab : f a = f b) (hne : a ≠ b) : evalComplexBasis ω f = 0 := by
  have hcomp : f ∘ Equiv.swap a b = f := by
    funext j
    by_cases h1 : j = a
    · subst h1; simp [hab]
    · by_cases h2 : j = b
      · subst h2; simp [hab]
      · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hp := evalComplexBasis_perm ω f (Equiv.swap a b)
  rw [hcomp, Equiv.Perm.sign_swap hne] at hp
  simp only [Units.val_neg, Units.val_one, neg_smul, one_zsmul] at hp
  exact CharZero.eq_neg_self_iff.mp hp

/-- Construct a (p, q)-form from a function on Fin 3 × Fin 3 for (1,1) and (2,2). -/
private def basis11 (a b : Fin 3) : FormAt 3 2 :=
  wedge1 (dzForm a) (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℂ) ℂ (0 : Fin 1) (dbarzForm b))

private lemma basis11_apply (a b : Fin 3) (v : Fin 2 → Fin 3 → ℂ) :
    basis11 a b v = v 0 a * star (v 1 b) - v 1 a * star (v 0 b) := by
  simp [basis11, wedge1_apply, Fin.sum_univ_two, dzForm_apply, dbarzForm_apply, Fin.removeNth]
  ring

private lemma basis11_mem_PQSpace (a b : Fin 3) : basis11 a b ∈ PQSpace 1 1 := by
  rw [mem_PQSpace_iff]
  ext v
  have h1 : projPQ 3 1 1 (basis11 a b) v =
      (2 : ℂ)⁻¹ * (basis11 a b v + basis11 a b (fun j => Complex.I • v j)) := by
    simp only [projPQ_apply']
    have hpow : Finset.powersetCard 1 (Finset.univ : Finset (Fin (1 + 1))) = {{0}, {1}} := by decide
    rw [hpow, Finset.sum_pair (by decide : ({0} : Finset (Fin (1 + 1))) ≠ {1})]
    have hsum2 : ∀ f : (Fin (1 + 1) → Bool) → ℂ,
        ∑ ε : Fin (1 + 1) → Bool, f ε =
          f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
      intro f
      let e : (Fin (1 + 1) → Bool) ≃ Bool × Bool :=
        { toFun := fun ε => (ε 0, ε 1)
          invFun := fun p => ![p.1, p.2]
          left_inv := fun ε => by funext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      simp [Fintype.sum_bool, e]; ring
    rw [hsum2, hsum2]
    have hprod2 : ∀ f : Fin (1 + 1) → ℂ, (∏ j : Fin (1 + 1), f j) = f 0 * f 1 := fun f =>
      Fin.prod_univ_two f
    have h10 : (1 : Fin (1 + 1)) ≠ 0 := Fin.zero_ne_one.symm
    have h01 : (0 : Fin (1 + 1)) ≠ 1 := Fin.zero_ne_one
    have heq_f : applyBoolI' (![false, false] : Fin (1 + 1) → Bool) v = v := by
      ext j; fin_cases j <;> rfl
    have heq_t : applyBoolI' (![true, true] : Fin (1 + 1) → Bool) v = fun j => Complex.I • v j := by
      ext j; fin_cases j <;> rfl
    simp only [hprod2, Finset.mem_singleton, decide_true, decide_false, h10, h01,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hodgeWeight, heq_f, heq_t]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [h1, basis11_apply, basis11_apply]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Complex.star_def, Complex.conj_I]
  ring_nf; simp [Complex.I_sq]; ring

private lemma evalComplexBasis_basis11 (a b a' b' : Fin 3) :
    evalComplexBasis (basis11 a b) ![(a', true), (b', false)] =
      if a = a' ∧ b = b' then 1 else 0 := by
  unfold evalComplexBasis
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    { toFun := fun ε => (ε 0, ε 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun ε => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, e, Equiv.coe_fn_symm_mk, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, hodgeWeight,
    basis11_apply, ↓reduceIte, Bool.false_eq_true, Pi.smul_apply, smul_eq_mul,
    map_mul, Complex.star_def, Complex.conj_I, stdE]
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    (simp only [Pi.single_apply, Fin.reduceEq, ↓reduceIte, map_one, _root_.map_zero,
      mul_one, one_mul, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add,
      neg_zero, neg_neg, true_and, false_and, and_false]; ring_nf; simp only [Complex.I_sq]; norm_num)

/-- Explicit linear equivalence PQSpace 1 1 ≃ₗ[ℂ] (Fin 3 × Fin 3 → ℂ). -/
private def pqSpace11Equiv : PQSpace 1 1 ≃ₗ[ℂ] (Fin 3 × Fin 3 → ℂ) where
  toFun ω p := evalComplexBasis ω.1 ![(p.1, true), (p.2, false)]
  map_add' ω₁ ω₂ := by
    ext p; simp [evalComplexBasis, mul_add, Finset.sum_add_distrib]
  map_smul' c ω := by
    ext p
    simp only [evalComplexBasis, Submodule.coe_smul_of_tower, ContinuousAlternatingMap.smul_apply,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => by ring
  invFun c := ⟨∑ p : Fin 3 × Fin 3, c p • basis11 p.1 p.2,
    Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (basis11_mem_PQSpace p.1 p.2)⟩
  left_inv ω := by
    apply Subtype.ext
    ext v
    simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have hω : projPQ 3 1 1 ω.1 = ω.1 := (mem_PQSpace_iff ω.1).mp ω.2
    rw [form_eq_sum_evalComplexBasis ω.1 v]
    let e : (Fin 2 → Fin 3 × Bool) ≃ (Fin 3 × Bool) × (Fin 3 × Bool) :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun f => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    simp only [e, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fintype.sum_bool]
    have hTT : ∀ a b : Fin 3, evalComplexBasis ω.1 ![(a, true), (b, true)] = 0 := fun a b =>
      evalComplexBasis_eq_zero_of_card_ne hω _ (by
        have h : (Finset.univ.filter fun j : Fin 2 => (![(a, true), (b, true)] j).2 = true) = Finset.univ := by
          ext j; fin_cases j <;> simp
        rw [h]; decide)
    have hFF : ∀ a b : Fin 3, evalComplexBasis ω.1 ![(a, false), (b, false)] = 0 := fun a b =>
      evalComplexBasis_eq_zero_of_card_ne hω _ (by
        have h : (Finset.univ.filter fun j : Fin 2 => (![(a, false), (b, false)] j).2 = true) = ∅ := by
          ext j; fin_cases j <;> simp
        rw [h]; decide)
    have hFT : ∀ a b : Fin 3,
        evalComplexBasis ω.1 ![(a, false), (b, true)] = -evalComplexBasis ω.1 ![(b, true), (a, false)] := by
      intro a b
      have hp := evalComplexBasis_perm ω.1 ![(b, true), (a, false)] (Equiv.swap (0 : Fin 2) 1)
      have hcomp : (![(b, true), (a, false)] : Fin 2 → Fin 3 × Bool) ∘ Equiv.swap 0 1 = ![(a, false), (b, true)] := by
        funext i; fin_cases i <;> rfl
      rw [hcomp, Equiv.Perm.sign_swap Fin.zero_ne_one] at hp
      simpa using hp
    have hprod2 : ∀ p q : Fin 3 × Bool,
        (∏ j : Fin (1 + 1), if (![p, q] : Fin 2 → Fin 3 × Bool) j |>.2 then
            v j ((![p, q] : Fin 2 → Fin 3 × Bool) j).1 else star (v j ((![p, q] : Fin 2 → Fin 3 × Bool) j).1)) =
        (if p.2 then v 0 p.1 else star (v 0 p.1)) * (if q.2 then v 1 q.1 else star (v 1 q.1)) := by
      intro p q
      exact Fin.prod_univ_two _
    simp only [hprod2, ↓reduceIte, Bool.false_eq_true, hTT, hFF, mul_zero, add_zero, zero_add]
    simp_rw [hFT, basis11_apply]
    symm
    rw [Finset.sum_add_distrib]
    have hswap : ∑ a : Fin 3, ∑ b : Fin 3, star (v 0 a) * v 1 b * -evalComplexBasis ω.1 ![(b, true), (a, false)] =
        ∑ a : Fin 3, ∑ b : Fin 3, -(v 1 a * star (v 0 b)) * evalComplexBasis ω.1 ![(a, true), (b, false)] := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  right_inv c := by
    funext p
    dsimp only
    have hlin : evalComplexBasis (∑ q : Fin 3 × Fin 3, c q • basis11 q.1 q.2) ![(p.1, true), (p.2, false)] =
        ∑ q : Fin 3 × Fin 3, c q * evalComplexBasis (basis11 q.1 q.2) ![(p.1, true), (p.2, false)] := by
      unfold evalComplexBasis
      simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun ε _ => by ring
    rw [hlin]
    simp_rw [evalComplexBasis_basis11]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      have : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ => hqp (Prod.ext h1 h2)
      simp [this]
    · simp

/-- The 3 ordered pairs of distinct elements of Fin 3: (1,2), (2,0), (0,1). -/
private def pair3 : Fin 3 → Fin 3 × Fin 3
  | 0 => (1, 2)
  | 1 => (2, 0)
  | 2 => (0, 1)

private def basis22 (a b : Fin 3) : FormAt 3 4 :=
  wedge1 (dzForm (pair3 a).1)
    (wedge1 (dzForm (pair3 a).2)
      (wedge1 (dbarzForm (pair3 b).1)
        (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℂ) ℂ (0 : Fin 1) (dbarzForm (pair3 b).2))))

private lemma wedge1_mem_PQSpace_antihol {p q : ℕ} {L : (Fin 3 → ℂ) →L[ℝ] ℂ} (hL : IsAntiHol1 L)
    {ω : FormAt 3 (p + q)} (hω : ω ∈ PQSpace p q) :
    wedge1 L ω ∈ PQSpace p (q + 1) := by
  rw [mem_PQSpace_iff] at hω ⊢
  rw [projPQ_wedge1_of_antihol hL, hω]

private lemma projPQ_wedge1_of_hol_q2 {p : ℕ} {L : (Fin 3 → ℂ) →L[ℝ] ℂ} (hL : IsHol1 L)
    (ω : FormAt 3 (p + 2)) :
    projPQ 3 (p + 1) 2 (wedge1 L ω) = wedge1 L (projPQ 3 p 2 ω) := by
  ext v
  simp only [projPQ_apply', wedge1_apply]
  have hswap :
      ((2 : ℂ) ^ ((p + 1) + 2))⁻¹ *
        ∑ S ∈ Finset.powersetCard (p + 1) (Finset.univ : Finset (Fin ((p + 1) + 2))),
          ∑ ε : Fin ((p + 1) + 2) → Bool,
            (∏ j : Fin ((p + 1) + 2), hodgeWeight (decide (j ∈ S)) (ε j)) *
              ∑ r : Fin ((p + 1) + 2),
                ((-1 : ℤ) ^ (r : ℕ)) • (L (applyBoolI' ε v r) * ω (r.removeNth (applyBoolI' ε v))) =
      ∑ r : Fin ((p + 1) + 2), ((-1 : ℤ) ^ (r : ℕ)) •
        (((2 : ℂ) ^ ((p + 1) + 2))⁻¹ *
          ∑ S ∈ Finset.powersetCard (p + 1) (Finset.univ : Finset (Fin ((p + 1) + 2))),
            ∑ ε : Fin ((p + 1) + 2) → Bool,
              (∏ j : Fin ((p + 1) + 2), hodgeWeight (decide (j ∈ S)) (ε j)) *
                (L (applyBoolI' ε v r) * ω (r.removeNth (applyBoolI' ε v)))) := by
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext S
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun ε _ => ?_
    simp only [zsmul_eq_mul]; ring
  refine hswap.trans ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  let splitE (r : Fin ((p + 1) + 2)) :
      (Fin ((p + 1) + 2) → Bool) ≃ Bool × (Fin (p + 2) → Bool) :=
    { toFun := fun ε => (ε r, r.removeNth ε)
      invFun := fun p => Fin.insertNth (α := fun _ => Bool) r p.1 p.2
      left_inv := fun ε => by
        ext j; by_cases hj : j = r
        · subst hj; simp
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj; simp [Fin.removeNth]
      right_inv := fun ⟨b, ε'⟩ => by
        ext
        · simp
        · simp [Fin.removeNth] }
  have hsplit : ∀ S : Finset (Fin ((p + 1) + 2)),
      ∑ ε : Fin ((p + 1) + 2) → Bool,
        (∏ j, hodgeWeight (decide (j ∈ S)) (ε j)) *
          (L (applyBoolI' ε v r) * ω (r.removeNth (applyBoolI' ε v))) =
      (if r ∈ S then (2 : ℂ) else 0) * L (v r) *
        ∑ ε' : Fin (p + 2) → Bool,
          (∏ i : Fin (p + 2), hodgeWeight (decide (r.succAbove i ∈ S)) (ε' i)) *
            ω (applyBoolI' ε' (r.removeNth v)) := by
    intro S
    rw [← Equiv.sum_comp (splitE r).symm, Fintype.sum_prod_type]
    have hfactor : ∀ b : Bool, ∀ ε' : Fin (p + 2) → Bool,
        (∏ j, hodgeWeight (decide (j ∈ S)) ((splitE r).symm (b, ε') j)) *
          (L (applyBoolI' ((splitE r).symm (b, ε')) v r) *
            ω (r.removeNth (applyBoolI' ((splitE r).symm (b, ε')) v))) =
        (hodgeWeight (decide (r ∈ S)) b * (if b then Complex.I else 1)) * L (v r) *
          ((∏ i : Fin (p + 2), hodgeWeight (decide (r.succAbove i ∈ S)) (ε' i)) *
            ω (applyBoolI' ε' (r.removeNth v))) := by
      intro b ε'
      have hprod : (∏ j : Fin ((p + 1) + 2), hodgeWeight (decide (j ∈ S)) ((splitE r).symm (b, ε') j)) =
          hodgeWeight (decide (r ∈ S)) b *
            ∏ i : Fin (p + 2), hodgeWeight (decide (r.succAbove i ∈ S)) (ε' i) :=
        (Fin.prod_univ_succAbove
          (fun j : Fin ((p + 2) + 1) => hodgeWeight (decide (j ∈ S)) ((splitE r).symm (b, ε') j)) r).trans
          (by simp [splitE])
      have hLr : L (applyBoolI' ((splitE r).symm (b, ε')) v r) = (if b then Complex.I else 1) * L (v r) := by
        change L (if (splitE r).symm (b, ε') r then Complex.I • v r else v r) = _
        have hval : (splitE r).symm (b, ε') r = b := by simp [splitE]
        rw [hval]
        cases b
        · simp
        · simp only [↓reduceIte, hL (v r)]
      have hrem : r.removeNth (applyBoolI' ((splitE r).symm (b, ε')) v) = applyBoolI' ε' (r.removeNth v) := by
        ext i; simp [Fin.removeNth, applyBoolI', splitE]
      rw [hprod, hLr, hrem]; ring
    simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
    congr 1; congr 1
    by_cases hr : r ∈ S <;> simp [hr, Fintype.sum_bool, hodgeWeight, Complex.I_sq] <;> ring
  simp_rw [hsplit]
  have hbij :
      ∑ S ∈ Finset.powersetCard (p + 1) (Finset.univ : Finset (Fin ((p + 1) + 2))),
        (if r ∈ S then (2 : ℂ) else 0) * L (v r) *
          ∑ ε' : Fin (p + 2) → Bool,
            (∏ i : Fin (p + 2), hodgeWeight (decide (r.succAbove i ∈ S)) (ε' i)) *
              ω (applyBoolI' ε' (r.removeNth v)) =
      2 * L (v r) *
        ∑ T ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + 2))),
          ∑ ε' : Fin (p + 2) → Bool,
            (∏ i : Fin (p + 2), hodgeWeight (decide (i ∈ T)) (ε' i)) *
              ω (applyBoolI' ε' (r.removeNth v)) := by
    rw [Finset.mul_sum]
    have hfilt :
        ∑ S ∈ Finset.powersetCard (p + 1) (Finset.univ : Finset (Fin ((p + 1) + 2))),
          (if r ∈ S then (2 : ℂ) else 0) * L (v r) *
            ∑ ε' : Fin (p + 2) → Bool,
              (∏ i : Fin (p + 2), hodgeWeight (decide (r.succAbove i ∈ S)) (ε' i)) *
                ω (applyBoolI' ε' (r.removeNth v)) =
        ∑ S ∈ (Finset.powersetCard (p + 1) (Finset.univ : Finset (Fin ((p + 1) + 2)))).filter (fun S => r ∈ S),
          2 * L (v r) *
            ∑ ε' : Fin (p + 2) → Bool,
              (∏ i : Fin (p + 2), hodgeWeight (decide (r.succAbove i ∈ S)) (ε' i)) *
                ω (applyBoolI' ε' (r.removeNth v)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun T _ => insert r (T.map ⟨r.succAbove, Fin.succAbove_right_injective⟩)) ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      have hrn : r ∉ T.map ⟨r.succAbove, Fin.succAbove_right_injective⟩ := by simp [Fin.succAbove_ne]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
      rw [Finset.card_insert_of_notMem hrn, Finset.card_map, (Finset.mem_powersetCard.mp hT).2]
    · intro T₁ _ T₂ _ h
      have h1 : T₁.map ⟨r.succAbove, Fin.succAbove_right_injective⟩ =
          T₂.map ⟨r.succAbove, Fin.succAbove_right_injective⟩ := by
        have hr1 : r ∉ T₁.map ⟨r.succAbove, Fin.succAbove_right_injective⟩ := by simp [Fin.succAbove_ne]
        have hr2 : r ∉ T₂.map ⟨r.succAbove, Fin.succAbove_right_injective⟩ := by simp [Fin.succAbove_ne]
        have := congr_arg (fun s => s.erase r) h
        simpa [Finset.erase_insert hr1, Finset.erase_insert hr2] using this
      exact Finset.map_injective ⟨r.succAbove, Fin.succAbove_right_injective⟩ h1
    · intro S hS
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
      refine ⟨Finset.univ.filter (fun i => r.succAbove i ∈ S), ?_, ?_⟩
      · rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        have him : (Finset.univ.filter fun i => r.succAbove i ∈ S).map
            ⟨r.succAbove, Fin.succAbove_right_injective⟩ = S.erase r := by
          ext j; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, Finset.mem_erase]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact ⟨Fin.succAbove_ne r i, hi⟩
          · rintro ⟨hne, hj⟩
            obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
            exact ⟨i, hj, rfl⟩
        have hc := congr_arg Finset.card him
        rw [Finset.card_map, Finset.card_erase_of_mem hS.2, hS.1.2] at hc
        simpa using hc
      · ext j; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
          true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro (rfl | ⟨i, hi, rfl⟩)
          · exact hS.2
          · exact hi
        · intro hj
          by_cases hjr : j = r
          · exact Or.inl hjr
          · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjr
            exact Or.inr ⟨i, hj, rfl⟩
    · intro T _
      congr 1
      refine Finset.sum_congr rfl fun ε' _ => ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Fin.succAbove_ne]
  rw [hbij]
  have hpow : ((2 : ℂ) ^ ((p + 1) + 2))⁻¹ * (2 : ℂ) = ((2 : ℂ) ^ (p + 2))⁻¹ := by
    rw [show (p + 1) + 2 = (p + 2) + 1 by omega, pow_succ, mul_inv, mul_assoc,
      inv_mul_cancel₀ two_ne_zero, mul_one]
  set Ssum := ∑ T ∈ Finset.powersetCard p (Finset.univ : Finset (Fin (p + 2))),
    ∑ ε' : Fin (p + 2) → Bool,
      (∏ i : Fin (p + 2), hodgeWeight (decide (i ∈ T)) (ε' i)) * ω (applyBoolI' ε' (r.removeNth v))
  calc ((2 : ℂ) ^ ((p + 1) + 2))⁻¹ * (2 * L (v r) * Ssum)
      = (((2 : ℂ) ^ ((p + 1) + 2))⁻¹ * 2) * (L (v r) * Ssum) := by ring
    _ = ((2 : ℂ) ^ (p + 2))⁻¹ * (L (v r) * Ssum) := by rw [hpow]
    _ = L (v r) * (((2 : ℂ) ^ (p + 2))⁻¹ * Ssum) := by ring

private lemma basis22_mem_PQSpace (a b : Fin 3) : basis22 a b ∈ PQSpace 2 2 := by
  have h01 : ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℂ) ℂ (0 : Fin 1) (dbarzForm (pair3 b).2) ∈
      PQSpace 0 1 := by
    rw [mem_PQSpace_iff]
    ext v
    simp only [projPQ_apply', Finset.powersetCard_zero, Finset.sum_singleton]
    have hsum1 : ∀ f : (Fin 1 → Bool) → ℂ, ∑ ε : Fin 1 → Bool, f ε = f (fun _ => false) + f (fun _ => true) := by
      intro f
      let e : (Fin 1 → Bool) ≃ Bool :=
        { toFun := fun ε => ε 0
          invFun := fun b _ => b
          left_inv := fun ε => funext fun i => by fin_cases i; rfl
          right_inv := fun _ => rfl }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_bool]
      simp [e, add_comm]
    rw [hsum1]
    have hprod1 : ∀ c : ℂ, (∏ _j : Fin (0 + 1), c) = c := fun c => Fin.prod_univ_one _
    simp only [Finset.notMem_empty, decide_false, hodgeWeight, hprod1, Nat.zero_add, pow_one]
    change (2 : ℂ)⁻¹ * (1 * dbarzForm (pair3 b).2 (v 0) + Complex.I * dbarzForm (pair3 b).2 (Complex.I • v 0)) =
      dbarzForm (pair3 b).2 (v 0)
    rw [isAntiHol1_dbarzForm]
    ring_nf; simp [Complex.I_sq]; ring
  have h02 : wedge1 (dbarzForm (pair3 b).1)
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℂ) ℂ (0 : Fin 1) (dbarzForm (pair3 b).2)) ∈ PQSpace 0 2 :=
    wedge1_mem_PQSpace_antihol (isAntiHol1_dbarzForm _) h01
  have h12 : wedge1 (dzForm (pair3 a).2)
      (wedge1 (dbarzForm (pair3 b).1)
        (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℂ) ℂ (0 : Fin 1) (dbarzForm (pair3 b).2))) ∈ PQSpace 1 2 := by
    rw [mem_PQSpace_iff] at h02 ⊢
    rw [projPQ_wedge1_of_hol_q2 (p := 0) (isHol1_dzForm (pair3 a).2), h02]
  rw [mem_PQSpace_iff] at h12 ⊢
  rw [basis22, projPQ_wedge1_of_hol_q2 (p := 1) (isHol1_dzForm (pair3 a).1), h12]

/-- Explicit evaluation of a 4-form on the (2,2)-basis tuple for (a, b). -/
private def tuple22 (a b : Fin 3) : Fin 4 → Fin 3 × Bool :=
  ![((pair3 a).1, true), ((pair3 a).2, true), ((pair3 b).1, false), ((pair3 b).2, false)]

private lemma evalComplexBasis_wedge1_hol {k : ℕ} (a : Fin 3) (ω : FormAt 3 k)
    (f : Fin (k + 1) → Fin 3 × Bool) :
    evalComplexBasis (wedge1 (dzForm a) ω) f =
      ∑ r : Fin (k + 1), ((-1 : ℤ) ^ (r : ℕ)) •
        ((if (f r).2 = true ∧ (f r).1 = a then (1 : ℂ) else 0) * evalComplexBasis ω (r.removeNth f)) := by
  unfold evalComplexBasis
  simp only [wedge1_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  let splitE : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
    { toFun := fun ε => (ε r, r.removeNth ε)
      invFun := fun p => Fin.insertNth (α := fun _ => Bool) r p.1 p.2
      left_inv := fun ε => by
        ext j; by_cases hj : j = r
        · subst hj; simp
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj; simp [Fin.removeNth]
      right_inv := fun ⟨b, ε'⟩ => by ext <;> simp [Fin.removeNth] }
  rw [← Equiv.sum_comp splitE.symm, Fintype.sum_prod_type]
  have hfactor : ∀ b : Bool, ∀ ε' : Fin k → Bool,
      ((2 : ℂ) ^ (k + 1))⁻¹ *
        ((∏ j : Fin (k + 1), hodgeWeight (f j).2 (splitE.symm (b, ε') j)) *
          (((-1 : ℤ) ^ (r : ℕ)) •
            (dzForm a (if splitE.symm (b, ε') r then Complex.I • stdE (f r).1 else stdE (f r).1) *
              ω (r.removeNth fun j => if splitE.symm (b, ε') j then Complex.I • stdE (f j).1 else stdE (f j).1)))) =
      ((-1 : ℤ) ^ (r : ℕ)) •
        (((2 : ℂ)⁻¹ * (hodgeWeight (f r).2 b * (if b then Complex.I else 1) * (if (f r).1 = a then (1 : ℂ) else 0))) *
          (((2 : ℂ) ^ k)⁻¹ *
            ((∏ i : Fin k, hodgeWeight (r.removeNth f i).2 (ε' i)) *
              ω (fun i => if ε' i then Complex.I • stdE (r.removeNth f i).1 else stdE (r.removeNth f i).1)))) := by
    intro b ε'
    have hprod : ∏ j : Fin (k + 1), hodgeWeight (f j).2 (splitE.symm (b, ε') j) =
        hodgeWeight (f r).2 b * ∏ i : Fin k, hodgeWeight (r.removeNth f i).2 (ε' i) := by
      rw [Fin.prod_univ_succAbove (fun j => hodgeWeight (f j).2 (splitE.symm (b, ε') j)) r]
      simp [splitE, Fin.removeNth]
    have hdz : dzForm a (if splitE.symm (b, ε') r then Complex.I • stdE (f r).1 else stdE (f r).1) =
        (if b then Complex.I else 1) * (if (f r).1 = a then (1 : ℂ) else 0) := by
      have hv : splitE.symm (b, ε') r = b := by simp [splitE]
      rw [hv]
      cases b <;> simp [dzForm_apply, stdE, Pi.single_apply, eq_comm]
    have hrem : r.removeNth (fun j => if splitE.symm (b, ε') j then Complex.I • stdE (f j).1 else stdE (f j).1) =
        fun i => if ε' i then Complex.I • stdE (r.removeNth f i).1 else stdE (r.removeNth f i).1 := by
      ext i; simp [Fin.removeNth, splitE]
    rw [hprod, hdz, hrem, pow_succ, mul_inv]
    simp [zsmul_eq_mul]; ring
  simp_rw [hfactor, ← Finset.smul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1; congr 1
  cases hf2 : (f r).2 <;> by_cases hf1 : (f r).1 = a <;>
    simp [hf2, hf1, Fintype.sum_bool, hodgeWeight, Complex.I_sq] <;> ring

private lemma evalComplexBasis_wedge1_antihol {k : ℕ} (b : Fin 3) (ω : FormAt 3 k)
    (f : Fin (k + 1) → Fin 3 × Bool) :
    evalComplexBasis (wedge1 (dbarzForm b) ω) f =
      ∑ r : Fin (k + 1), ((-1 : ℤ) ^ (r : ℕ)) •
        ((if (f r).2 = false ∧ (f r).1 = b then (1 : ℂ) else 0) * evalComplexBasis ω (r.removeNth f)) := by
  unfold evalComplexBasis
  simp only [wedge1_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  let splitE : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
    { toFun := fun ε => (ε r, r.removeNth ε)
      invFun := fun p => Fin.insertNth (α := fun _ => Bool) r p.1 p.2
      left_inv := fun ε => by
        ext j; by_cases hj : j = r
        · subst hj; simp
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj; simp [Fin.removeNth]
      right_inv := fun ⟨b, ε'⟩ => by ext <;> simp [Fin.removeNth] }
  rw [← Equiv.sum_comp splitE.symm, Fintype.sum_prod_type]
  have hfactor : ∀ b' : Bool, ∀ ε' : Fin k → Bool,
      ((2 : ℂ) ^ (k + 1))⁻¹ *
        ((∏ j : Fin (k + 1), hodgeWeight (f j).2 (splitE.symm (b', ε') j)) *
          (((-1 : ℤ) ^ (r : ℕ)) •
            (dbarzForm b (if splitE.symm (b', ε') r then Complex.I • stdE (f r).1 else stdE (f r).1) *
              ω (r.removeNth fun j => if splitE.symm (b', ε') j then Complex.I • stdE (f j).1 else stdE (f j).1)))) =
      ((-1 : ℤ) ^ (r : ℕ)) •
        (((2 : ℂ)⁻¹ * (hodgeWeight (f r).2 b' * (if b' then -Complex.I else 1) * (if (f r).1 = b then (1 : ℂ) else 0))) *
          (((2 : ℂ) ^ k)⁻¹ *
            ((∏ i : Fin k, hodgeWeight (r.removeNth f i).2 (ε' i)) *
              ω (fun i => if ε' i then Complex.I • stdE (r.removeNth f i).1 else stdE (r.removeNth f i).1)))) := by
    intro b' ε'
    have hprod : ∏ j : Fin (k + 1), hodgeWeight (f j).2 (splitE.symm (b', ε') j) =
        hodgeWeight (f r).2 b' * ∏ i : Fin k, hodgeWeight (r.removeNth f i).2 (ε' i) := by
      rw [Fin.prod_univ_succAbove (fun j => hodgeWeight (f j).2 (splitE.symm (b', ε') j)) r]
      simp [splitE, Fin.removeNth]
    have hdb : dbarzForm b (if splitE.symm (b', ε') r then Complex.I • stdE (f r).1 else stdE (f r).1) =
        (if b' then -Complex.I else 1) * (if (f r).1 = b then (1 : ℂ) else 0) := by
      have hv : splitE.symm (b', ε') r = b' := by simp [splitE]
      rw [hv]
      cases b'
      · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, dbarzForm_apply, stdE, Pi.single_apply]
        by_cases h : (f r).1 = b
        · subst h; simp
        · simp [h, Ne.symm h]
      · simp only [↓reduceIte, isAntiHol1_dbarzForm, dbarzForm_apply, stdE, Pi.single_apply]
        by_cases h : (f r).1 = b
        · subst h; simp
        · simp [h, Ne.symm h]
    have hrem : r.removeNth (fun j => if splitE.symm (b', ε') j then Complex.I • stdE (f j).1 else stdE (f j).1) =
        fun i => if ε' i then Complex.I • stdE (r.removeNth f i).1 else stdE (r.removeNth f i).1 := by
      ext i; simp [Fin.removeNth, splitE]
    rw [hprod, hdb, hrem, pow_succ, mul_inv]
    simp [zsmul_eq_mul]; ring
  simp_rw [hfactor, ← Finset.smul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
  congr 1; congr 1
  cases hf2 : (f r).2 <;> by_cases hf1 : (f r).1 = b <;>
    simp [hf2, hf1, Fintype.sum_bool, hodgeWeight, Complex.I_sq] <;> ring

private lemma evalComplexBasis_dbarz1 (b : Fin 3) (f : Fin 1 → Fin 3 × Bool) :
    evalComplexBasis
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℂ) ℂ (0 : Fin 1) (dbarzForm b)) f =
      if (f 0).2 = false ∧ (f 0).1 = b then 1 else 0 := by
  unfold evalComplexBasis
  let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [← Equiv.sum_comp e.symm, Fintype.sum_bool]
  simp only [e, Equiv.coe_fn_symm_mk, Fin.prod_univ_one, ↓reduceIte, Bool.false_eq_true, pow_one]
  change (2 : ℂ)⁻¹ * (hodgeWeight (f 0).2 true * dbarzForm b (Complex.I • stdE (f 0).1) +
    hodgeWeight (f 0).2 false * dbarzForm b (stdE (f 0).1)) = _
  rw [isAntiHol1_dbarzForm]
  have hval : dbarzForm b (stdE (f 0).1) = if (f 0).1 = b then 1 else 0 := by
    simp [dbarzForm_apply, stdE, Pi.single_apply, eq_comm]
  rw [hval]
  cases hf2 : (f 0).2 <;> by_cases hf1 : (f 0).1 = b <;>
    simp [hf2, hf1, hodgeWeight, Complex.I_sq] <;> ring

private lemma evalComplexBasis_basis22 (a b a' b' : Fin 3) :
    evalComplexBasis (basis22 a b) (tuple22 a' b') = if a = a' ∧ b = b' then 1 else 0 := by
  have hstep1 : evalComplexBasis (basis22 a b) (tuple22 a' b') =
      ((if (pair3 a').1 = (pair3 a).1 then (1 : ℂ) else 0) *
        (if (pair3 a').2 = (pair3 a).2 then (1 : ℂ) else 0) -
       (if (pair3 a').2 = (pair3 a).1 then (1 : ℂ) else 0) *
        (if (pair3 a').1 = (pair3 a).2 then (1 : ℂ) else 0)) *
      evalComplexBasis
        (wedge1 (dbarzForm (pair3 b).1)
          (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℂ) ℂ (0 : Fin 1) (dbarzForm (pair3 b).2)))
        ![((pair3 b').1, false), ((pair3 b').2, false)] := by
    unfold basis22
    rw [evalComplexBasis_wedge1_hol, Fin.sum_univ_four]
    simp only [tuple22, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Bool.false_eq_true, false_and, ↓reduceIte, zero_mul, smul_zero, add_zero, true_and,
      Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul]
    have hrem0 : (0 : Fin 4).removeNth (tuple22 a' b') =
        ![((pair3 a').2, true), ((pair3 b').1, false), ((pair3 b').2, false)] := by
      funext i; fin_cases i <;> rfl
    have hrem1 : (1 : Fin 4).removeNth (tuple22 a' b') =
        ![((pair3 a').1, true), ((pair3 b').1, false), ((pair3 b').2, false)] := by
      funext i; fin_cases i <;> rfl
    change (if (pair3 a').1 = (pair3 a).1 then (1 : ℂ) else 0) *
        evalComplexBasis _ ((0 : Fin 4).removeNth (tuple22 a' b')) +
      -((if (pair3 a').2 = (pair3 a).1 then (1 : ℂ) else 0) *
        evalComplexBasis _ ((1 : Fin 4).removeNth (tuple22 a' b'))) = _
    rw [hrem0, hrem1, evalComplexBasis_wedge1_hol, evalComplexBasis_wedge1_hol,
      Fin.sum_univ_three, Fin.sum_univ_three]
    have hrem00 : (0 : Fin 3).removeNth
        (![((pair3 a').2, true), ((pair3 b').1, false), ((pair3 b').2, false)] : Fin 3 → Fin 3 × Bool) =
        ![((pair3 b').1, false), ((pair3 b').2, false)] := by funext i; fin_cases i <;> rfl
    have hrem10 : (0 : Fin 3).removeNth
        (![((pair3 a').1, true), ((pair3 b').1, false), ((pair3 b').2, false)] : Fin 3 → Fin 3 × Bool) =
        ![((pair3 b').1, false), ((pair3 b').2, false)] := by funext i; fin_cases i <;> rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true,
      false_and, ↓reduceIte, zero_mul, smul_zero, add_zero, true_and, Fin.val_zero, pow_zero,
      one_zsmul]
    rw [hrem00, hrem10]
    ring
  have hstep2 :
      evalComplexBasis
        (wedge1 (dbarzForm (pair3 b).1)
          (ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 3 → ℂ) ℂ (0 : Fin 1) (dbarzForm (pair3 b).2)))
        ![((pair3 b').1, false), ((pair3 b').2, false)] =
      (if (pair3 b').1 = (pair3 b).1 then (1 : ℂ) else 0) *
        (if (pair3 b').2 = (pair3 b).2 then (1 : ℂ) else 0) -
      (if (pair3 b').2 = (pair3 b).1 then (1 : ℂ) else 0) *
        (if (pair3 b').1 = (pair3 b).2 then (1 : ℂ) else 0) := by
    rw [evalComplexBasis_wedge1_antihol, Fin.sum_univ_two]
    have hr0 : (0 : Fin 2).removeNth (![((pair3 b').1, false), ((pair3 b').2, false)] : Fin 2 → Fin 3 × Bool) =
        ![((pair3 b').2, false)] := by funext i; fin_cases i <;> rfl
    have hr1 : (1 : Fin 2).removeNth (![((pair3 b').1, false), ((pair3 b').2, false)] : Fin 2 → Fin 3 × Bool) =
        ![((pair3 b').1, false)] := by funext i; fin_cases i <;> rfl
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, true_and,
      Fin.val_zero, pow_zero, one_zsmul, Fin.val_one, pow_one, neg_smul]
    rw [hr0, hr1, evalComplexBasis_dbarz1, evalComplexBasis_dbarz1]
    simp only [Matrix.cons_val_zero, true_and]
    ring
  have hpair_det : ∀ x y : Fin 3,
      (if (pair3 y).1 = (pair3 x).1 then (1 : ℂ) else 0) *
        (if (pair3 y).2 = (pair3 x).2 then (1 : ℂ) else 0) -
      (if (pair3 y).2 = (pair3 x).1 then (1 : ℂ) else 0) *
        (if (pair3 y).1 = (pair3 x).2 then (1 : ℂ) else 0) =
      if x = y then 1 else 0 := by
    intro x y; fin_cases x <;> fin_cases y <;> simp [pair3]
  rw [hstep1, hstep2, hpair_det a a', hpair_det b b']
  by_cases ha : a = a' <;> by_cases hb : b = b' <;> simp [ha, hb]

/-- Every injective pair of Fin 3 elements matches some pair3 a up to order. -/
private lemma pair3_classify (x y : Fin 3) (hxy : x ≠ y) :
    ∃ (a : Fin 3) (swap : Bool),
      if swap then (x, y) = ((pair3 a).2, (pair3 a).1) else (x, y) = pair3 a := by
  fin_cases x <;> fin_cases y
  · exact absurd rfl hxy
  · exact ⟨2, false, rfl⟩
  · exact ⟨1, true, rfl⟩
  · exact ⟨2, true, rfl⟩
  · exact absurd rfl hxy
  · exact ⟨0, false, rfl⟩
  · exact ⟨1, false, rfl⟩
  · exact ⟨0, true, rfl⟩
  · exact absurd rfl hxy

private lemma evalComplexBasis_zero_of_PQ22 (η : FormAt 3 4)
    (hη_proj : projPQ 3 2 2 η = η)
    (hη_eval : ∀ a b : Fin 3, evalComplexBasis η (tuple22 a b) = 0)
    (f : Fin 4 → Fin 3 × Bool) : evalComplexBasis η f = 0 := by
  by_cases hcard : (Finset.univ.filter fun j : Fin 4 => (f j).2 = true).card = 2
  · by_cases hinj : Function.Injective f
    · have hS2 : (Finset.univ.filter fun j : Fin 4 => (f j).2 = true).card = 2 := hcard
      have hSc2 : (Finset.univ.filter fun j : Fin 4 => (f j).2 = false).card = 2 := by
        have htot : (Finset.univ.filter fun j : Fin 4 => (f j).2 = true).card +
            (Finset.univ.filter fun j : Fin 4 => (f j).2 = false).card = 4 := by
          rw [← Finset.card_union_of_disjoint]
          · have hun : (Finset.univ.filter fun j : Fin 4 => (f j).2 = true) ∪
                (Finset.univ.filter fun j : Fin 4 => (f j).2 = false) = Finset.univ := by
              ext j; cases (f j).2 <;> simp
            rw [hun]; decide
          · rw [Finset.disjoint_left]; intro j h1 h2; simp_all
        omega
      obtain ⟨i₀, i₁, hi01, hSt⟩ := Finset.card_eq_two.mp hS2
      obtain ⟨j₀, j₁, hj01, hSf⟩ := Finset.card_eq_two.mp hSc2
      have ht0 : (f i₀).2 = true :=
        (Finset.mem_filter.mp (show i₀ ∈ Finset.univ.filter (fun j : Fin 4 => (f j).2 = true) by rw [hSt]; simp)).2
      have ht1 : (f i₁).2 = true :=
        (Finset.mem_filter.mp (show i₁ ∈ Finset.univ.filter (fun j : Fin 4 => (f j).2 = true) by rw [hSt]; simp)).2
      have hf0' : (f j₀).2 = false :=
        (Finset.mem_filter.mp (show j₀ ∈ Finset.univ.filter (fun j : Fin 4 => (f j).2 = false) by rw [hSf]; simp)).2
      have hf1' : (f j₁).2 = false :=
        (Finset.mem_filter.mp (show j₁ ∈ Finset.univ.filter (fun j : Fin 4 => (f j).2 = false) by rw [hSf]; simp)).2
      have hne_a : (f i₀).1 ≠ (f i₁).1 := by
        intro heq; apply hi01; apply hinj; exact Prod.ext heq (ht0.trans ht1.symm)
      have hne_b : (f j₀).1 ≠ (f j₁).1 := by
        intro heq; apply hj01; apply hinj; exact Prod.ext heq (hf0'.trans hf1'.symm)
      obtain ⟨a, sa, hsa⟩ := pair3_classify (f i₀).1 (f i₁).1 hne_a
      obtain ⟨b, sb, hsb⟩ := pair3_classify (f j₀).1 (f j₁).1 hne_b
      let p₀ : Fin 4 := if sa then i₁ else i₀
      let p₁ : Fin 4 := if sa then i₀ else i₁
      let q₀ : Fin 4 := if sb then j₁ else j₀
      let q₁ : Fin 4 := if sb then j₀ else j₁
      have hp0 : f p₀ = ((pair3 a).1, true) := by
        cases sa
        · simp only [Bool.false_eq_true, ↓reduceIte, p₀] at hsa ⊢
          exact Prod.ext (congr_arg (fun p : Fin 3 × Fin 3 => p.1) hsa) ht0
        · simp only [↓reduceIte, p₀] at hsa ⊢
          exact Prod.ext (congr_arg (fun p : Fin 3 × Fin 3 => p.2) hsa) ht1
      have hp1 : f p₁ = ((pair3 a).2, true) := by
        cases sa
        · simp only [Bool.false_eq_true, ↓reduceIte, p₁] at hsa ⊢
          exact Prod.ext (congr_arg (fun p : Fin 3 × Fin 3 => p.2) hsa) ht1
        · simp only [↓reduceIte, p₁] at hsa ⊢
          exact Prod.ext (congr_arg (fun p : Fin 3 × Fin 3 => p.1) hsa) ht0
      have hq0 : f q₀ = ((pair3 b).1, false) := by
        cases sb
        · simp only [Bool.false_eq_true, ↓reduceIte, q₀] at hsb ⊢
          exact Prod.ext (congr_arg (fun p : Fin 3 × Fin 3 => p.1) hsb) hf0'
        · simp only [↓reduceIte, q₀] at hsb ⊢
          exact Prod.ext (congr_arg (fun p : Fin 3 × Fin 3 => p.2) hsb) hf1'
      have hq1 : f q₁ = ((pair3 b).2, false) := by
        cases sb
        · simp only [Bool.false_eq_true, ↓reduceIte, q₁] at hsb ⊢
          exact Prod.ext (congr_arg (fun p : Fin 3 × Fin 3 => p.2) hsb) hf1'
        · simp only [↓reduceIte, q₁] at hsb ⊢
          exact Prod.ext (congr_arg (fun p : Fin 3 × Fin 3 => p.1) hsb) hf0'
      let g : Fin 4 → Fin 4 := ![p₀, p₁, q₀, q₁]
      have hval : ∀ m : Fin 4, f (g m) = tuple22 a b m := fun m => by
        fin_cases m
        · exact hp0
        · exact hp1
        · exact hq0
        · exact hq1
      have hg_inj : Function.Injective g := by
        intro r s hrs
        have hfp : tuple22 a b r = tuple22 a b s := by rw [← hval r, ← hval s, hrs]
        have hpa : (pair3 a).1 ≠ (pair3 a).2 := by fin_cases a <;> decide
        have hpb : (pair3 b).1 ≠ (pair3 b).2 := by fin_cases b <;> decide
        fin_cases r <;> fin_cases s <;>
          simp [tuple22, hpa, hpb, Ne.symm hpa, Ne.symm hpb] at hfp ⊢
      let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
      have hcomp : f ∘ σ = tuple22 a b := funext hval
      have hp := evalComplexBasis_perm η f σ
      rw [hcomp, hη_eval a b, zsmul_eq_mul] at hp
      have hsgn : ((Equiv.Perm.sign σ : ℤ) : ℂ) ≠ 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
      exact (mul_eq_zero.mp hp.symm).resolve_left hsgn
    · unfold Function.Injective at hinj
      push Not at hinj
      rcases hinj with ⟨a, b, hab, hne⟩
      exact evalComplexBasis_eq_zero_of_eq η f hab hne
  · exact evalComplexBasis_eq_zero_of_card_ne hη_proj f hcard

private lemma pqSpace22_left_inv (ω : PQSpace 2 2) :
    (∑ p : Fin 3 × Fin 3, evalComplexBasis ω.1 (tuple22 p.1 p.2) • basis22 p.1 p.2) = ω.1 := by
  suffices hη : ω.1 - ∑ p : Fin 3 × Fin 3, evalComplexBasis ω.1 (tuple22 p.1 p.2) • basis22 p.1 p.2 = 0 by
    exact (sub_eq_zero.mp hη).symm
  generalize hη_def : ω.1 - ∑ p : Fin 3 × Fin 3, evalComplexBasis ω.1 (tuple22 p.1 p.2) • basis22 p.1 p.2 = η
  have hη_mem : η ∈ PQSpace 2 2 := by
    rw [← hη_def]
    exact Submodule.sub_mem _ ω.2 (Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (basis22_mem_PQSpace p.1 p.2))
  have hη_proj : projPQ 3 2 2 η = η := (mem_PQSpace_iff η).mp hη_mem
  have hη_eval : ∀ a b : Fin 3, evalComplexBasis η (tuple22 a b) = 0 := by
    intro a b
    have hsub : evalComplexBasis η (tuple22 a b) =
        evalComplexBasis ω.1 (tuple22 a b) -
          ∑ q : Fin 3 × Fin 3, evalComplexBasis ω.1 (tuple22 q.1 q.2) *
            evalComplexBasis (basis22 q.1 q.2) (tuple22 a b) := by
      rw [← hη_def]
      unfold evalComplexBasis
      simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sum_apply,
        ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [mul_sub]
      congr 1
      · rw [Finset.mul_sum]
      · rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ => by ring
    rw [hsub]
    simp_rw [evalComplexBasis_basis22]
    rw [Finset.sum_eq_single (a, b)]
    · simp
    · intro q _ hq
      have : ¬ (q.1 = a ∧ q.2 = b) := fun ⟨h1, h2⟩ => hq (Prod.ext h1 h2)
      simp [this]
    · simp
  ext u
  rw [form_eq_sum_evalComplexBasis η u]
  refine Finset.sum_eq_zero fun f _ => ?_
  rw [evalComplexBasis_zero_of_PQ22 η hη_proj hη_eval f, mul_zero]

/-- Explicit linear equivalence PQSpace 2 2 ≃ₗ[ℂ] (Fin 3 × Fin 3 → ℂ). -/
private def pqSpace22Equiv : PQSpace 2 2 ≃ₗ[ℂ] (Fin 3 × Fin 3 → ℂ) where
  toFun ω p := evalComplexBasis ω.1 (tuple22 p.1 p.2)
  map_add' ω₁ ω₂ := by
    ext p; simp [evalComplexBasis, mul_add, Finset.sum_add_distrib]
  map_smul' c ω := by
    ext p
    simp only [evalComplexBasis, Submodule.coe_smul_of_tower, ContinuousAlternatingMap.smul_apply,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε _ => by ring
  invFun c := ⟨∑ p : Fin 3 × Fin 3, c p • basis22 p.1 p.2,
    Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (basis22_mem_PQSpace p.1 p.2)⟩
  left_inv ω := Subtype.ext (pqSpace22_left_inv ω)
  right_inv c := by
    funext p
    dsimp only
    have hlin : evalComplexBasis (∑ q : Fin 3 × Fin 3, c q • basis22 q.1 q.2) (tuple22 p.1 p.2) =
        ∑ q : Fin 3 × Fin 3, c q * evalComplexBasis (basis22 q.1 q.2) (tuple22 p.1 p.2) := by
      unfold evalComplexBasis
      simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun ε _ => by ring
    rw [hlin]
    simp_rw [evalComplexBasis_basis22]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      have : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ => hqp (Prod.ext h1 h2)
      simp [this]
    · simp

/-! ### Section 5: Multivariate Fourier analysis on T3 -/

/-- The coordinate linear functional lambda_m(z) = 2 * pi * I * sum_i m_i * (cToR z i). -/
private def lambdaM (m : Fin 6 → ℤ) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
  ∑ i : Fin 6, ((2 * Real.pi * Complex.I * (m i : ℂ)) •
    (Complex.ofRealCLM.comp ((ContinuousLinearMap.proj (R := ℝ) i).comp cToR.toContinuousLinearMap)))

private lemma lambdaM_apply (m : Fin 6 → ℤ) (z : Fin 3 → ℂ) :
    lambdaM m z = ∑ i : Fin 6, 2 * Real.pi * Complex.I * (m i : ℂ) * (cToR z i : ℂ) := by
  simp [lambdaM, ContinuousLinearMap.sum_apply, mul_assoc]

private lemma lambdaM_zero : lambdaM 0 = 0 := by
  ext z; simp [lambdaM_apply]

private lemma mFourier_projT3 (m : Fin 6 → ℤ) (z : Fin 3 → ℂ) :
    UnitAddTorus.mFourier m (projT3 z) = Complex.exp (lambdaM m z) := by
  rw [lambdaM_apply, Complex.exp_sum]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, projT3, projR]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_coe_apply]
  congr 1
  simp only [Complex.ofReal_one, div_one]

private lemma norm_mFourier (m : Fin 6 → ℤ) (x : T3) :
    ‖UnitAddTorus.mFourier m x‖ = 1 := by
  change ‖∏ i : Fin 6, fourier (m i) (x i)‖ = 1
  rw [norm_prod]
  simp [fourier_apply, Circle.norm_coe]

private lemma continuous_of_continuous_comp_projR {Y : Type*} [TopologicalSpace Y]
    {f : T3 → Y} (hf : Continuous (f ∘ projR)) : Continuous f :=
  (IsOpenQuotientMap.piMap fun _ : Fin 6 => QuotientAddGroup.isOpenQuotientMap_mk).continuous_comp_iff.mp hf

private lemma hasFDerivAt_mFourier_projT3 (m : Fin 6 → ℤ) (z : Fin 3 → ℂ) :
    HasFDerivAt (fun w => UnitAddTorus.mFourier m (projT3 w))
      (UnitAddTorus.mFourier m (projT3 z) • lambdaM m) z := by
  have heq : (fun w => UnitAddTorus.mFourier m (projT3 w)) = fun w => Complex.exp (lambdaM m w) :=
    funext (mFourier_projT3 m)
  rw [heq, mFourier_projT3 m z]
  have h := ((Complex.hasDerivAt_exp (lambdaM m z)).hasFDerivAt.restrictScalars ℝ).comp z (lambdaM m).hasFDerivAt
  have hL : (ContinuousLinearMap.restrictScalars ℝ
      (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (lambdaM m z)))).comp (lambdaM m) =
      Complex.exp (lambdaM m z) • lambdaM m := by
    ext v; simp [smul_eq_mul, mul_comm]
  rwa [hL] at h

/-- Holomorphic (1,0) and antiholomorphic (0,1) parts of lambdaM m. -/
private def lambdaMHol (m : Fin 6 → ℤ) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
  ∑ j : Fin 3,
    ((Real.pi * Complex.I * ((m ⟨2 * j.1, by omega⟩ : ℂ) - Complex.I * (m ⟨2 * j.1 + 1, by omega⟩ : ℂ))) •
      dzForm j)

private def lambdaMAntiHol (m : Fin 6 → ℤ) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
  ∑ j : Fin 3,
    ((Real.pi * Complex.I * ((m ⟨2 * j.1, by omega⟩ : ℂ) + Complex.I * (m ⟨2 * j.1 + 1, by omega⟩ : ℂ))) •
      dbarzForm j)

private lemma isHol1_lambdaMHol (m : Fin 6 → ℤ) : IsHol1 (lambdaMHol m) := by
  intro u
  simp only [lambdaMHol, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    dzForm_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma isAntiHol1_lambdaMAntiHol (m : Fin 6 → ℤ) : IsAntiHol1 (lambdaMAntiHol m) := by
  intro u
  simp only [lambdaMAntiHol, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    dbarzForm_apply, Pi.smul_apply, smul_eq_mul, map_mul, Complex.star_def, Complex.conj_I,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma lambdaM_eq_hol_add_antihol (m : Fin 6 → ℤ) :
    lambdaM m = lambdaMHol m + lambdaMAntiHol m := by
  ext z
  simp only [lambdaM_apply, ContinuousLinearMap.add_apply, lambdaMHol, lambdaMAntiHol,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, dzForm_apply, dbarzForm_apply,
    smul_eq_mul, Complex.star_def]
  have hsum6 : ∀ f : Fin 6 → ℂ, ∑ i : Fin 6, f i =
      ∑ j : Fin 3, (f ⟨2 * j.1, by omega⟩ + f ⟨2 * j.1 + 1, by omega⟩) := by
    intro f; simp [Fin.sum_univ_six, Fin.sum_univ_three]; ring
  rw [hsum6, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hre : cToR z ⟨2 * j.1, by omega⟩ = (z j).re := by
    fin_cases j <;> simp [cToR, cToRLin]
  have him : cToR z ⟨2 * j.1 + 1, by omega⟩ = (z j).im := by
    fin_cases j <;> simp [cToR, cToRLin]
  rw [hre, him]
  have hre_c : ((z j).re : ℂ) = (z j + starRingEnd ℂ (z j)) / 2 := by
    rw [Complex.add_conj]; push_cast; ring
  have him_c : ((z j).im : ℂ) = (z j - starRingEnd ℂ (z j)) / (2 * Complex.I) := by
    rw [Complex.sub_conj]; field_simp [Complex.I_ne_zero]; push_cast; ring
  rw [hre_c, him_c]
  field_simp [Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]
  ring

/-- Dual vector w_m ∈ C^3 for m ≠ 0 such that lambdaMAntiHol m w_m = 1 and ‖w_m‖ ≤ 1 / pi. -/
private def dualVec (m : Fin 6 → ℤ) : Fin 3 → ℂ :=
  let c : Fin 3 → ℂ := fun j =>
    Real.pi * Complex.I * ((m ⟨2 * j.1, by omega⟩ : ℂ) + Complex.I * (m ⟨2 * j.1 + 1, by omega⟩ : ℂ))
  let S : ℝ := ∑ j : Fin 3, ‖c j‖ ^ 2
  fun j => (S : ℂ)⁻¹ * c j

private lemma dualVec_spec {m : Fin 6 → ℤ} (hm : m ≠ 0) :
    lambdaMAntiHol m (dualVec m) = 1 ∧ ‖dualVec m‖ ≤ (Real.pi)⁻¹ := by
  set c : Fin 3 → ℂ := fun j =>
    Real.pi * Complex.I * ((m ⟨2 * j.1, by omega⟩ : ℂ) + Complex.I * (m ⟨2 * j.1 + 1, by omega⟩ : ℂ))
  set S : ℝ := ∑ j : Fin 3, ‖c j‖ ^ 2
  have hnorm_c : ∀ j : Fin 3, ‖c j‖ ^ 2 =
      Real.pi ^ 2 * ((m ⟨2 * j.1, by omega⟩ : ℝ) ^ 2 + (m ⟨2 * j.1 + 1, by omega⟩ : ℝ) ^ 2) := by
    intro j
    have hre : ((m ⟨2 * j.1, by omega⟩ : ℂ) + Complex.I * (m ⟨2 * j.1 + 1, by omega⟩ : ℂ)).re =
        (m ⟨2 * j.1, by omega⟩ : ℝ) := by simp
    have him : ((m ⟨2 * j.1, by omega⟩ : ℂ) + Complex.I * (m ⟨2 * j.1 + 1, by omega⟩ : ℂ)).im =
        (m ⟨2 * j.1 + 1, by omega⟩ : ℝ) := by simp
    rw [show c j = (Real.pi : ℂ) * Complex.I *
        ((m ⟨2 * j.1, by omega⟩ : ℂ) + Complex.I * (m ⟨2 * j.1 + 1, by omega⟩ : ℂ)) from rfl]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, mul_one, mul_pow, Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have hS_ge : Real.pi ^ 2 ≤ S := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hm
    let j₀ : Fin 3 := ⟨i₀.1 / 2, by omega⟩
    have hj₀ : Real.pi ^ 2 ≤ ‖c j₀‖ ^ 2 := by
      rw [hnorm_c j₀]
      have hge1 : (1 : ℝ) ≤ (m ⟨2 * j₀.1, by omega⟩ : ℝ) ^ 2 + (m ⟨2 * j₀.1 + 1, by omega⟩ : ℝ) ^ 2 := by
        by_cases heven : i₀.1 % 2 = 0
        · have heq : (⟨2 * j₀.1, by omega⟩ : Fin 6) = i₀ := by ext; simp [j₀]; omega
          rw [heq]
          have hne : m i₀ ≠ 0 := hi₀
          have h1 : (1 : ℤ) ≤ m i₀ ^ 2 := by
            rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
          have h1r : (1 : ℝ) ≤ (m i₀ : ℝ) ^ 2 := by exact_mod_cast h1
          linarith [sq_nonneg (m ⟨2 * j₀.1 + 1, by omega⟩ : ℝ)]
        · have heq : (⟨2 * j₀.1 + 1, by omega⟩ : Fin 6) = i₀ := by ext; simp [j₀]; omega
          rw [heq]
          have hne : m i₀ ≠ 0 := hi₀
          have h1 : (1 : ℤ) ≤ m i₀ ^ 2 := by
            rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
          have h1r : (1 : ℝ) ≤ (m i₀ : ℝ) ^ 2 := by exact_mod_cast h1
          linarith [sq_nonneg (m ⟨2 * j₀.1, by omega⟩ : ℝ)]
      nlinarith [sq_nonneg Real.pi]
    exact hj₀.trans (Finset.single_le_sum (fun j _ => sq_nonneg (‖c j‖)) (Finset.mem_univ j₀))
  have hS_pos : 0 < S := lt_of_lt_of_le (sq_pos_of_pos Real.pi_pos) hS_ge
  constructor
  · change ∑ j : Fin 3, c j * starRingEnd ℂ ((S : ℂ)⁻¹ * c j) = 1
    simp only [map_mul, map_inv₀, Complex.conj_ofReal]
    have hterm : ∀ j : Fin 3, c j * ((S : ℂ)⁻¹ * starRingEnd ℂ (c j)) = (S : ℂ)⁻¹ * ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      intro j
      have hcc : c j * starRingEnd ℂ (c j) = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.sq_norm]
      calc c j * ((S : ℂ)⁻¹ * starRingEnd ℂ (c j)) = (S : ℂ)⁻¹ * (c j * starRingEnd ℂ (c j)) := by ring
        _ = (S : ℂ)⁻¹ * ((‖c j‖ ^ 2 : ℝ) : ℂ) := by rw [hcc]
    simp_rw [hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
    have hS0 : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
    exact inv_mul_cancel₀ hS0
  · rw [pi_norm_le_iff_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
    intro j
    show ‖(S : ℂ)⁻¹ * c j‖ ≤ Real.pi⁻¹
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
    have hcj : ‖c j‖ ^ 2 ≤ S :=
      Finset.single_le_sum (fun i _ => sq_nonneg (‖c i‖)) (Finset.mem_univ j)
    have hcj_le : ‖c j‖ ≤ Real.sqrt S := by
      rw [← Real.sqrt_sq (norm_nonneg (c j))]; exact Real.sqrt_le_sqrt hcj
    have hpi_le : Real.pi ≤ Real.sqrt S := by
      rw [← Real.sqrt_sq Real.pi_pos.le]; exact Real.sqrt_le_sqrt hS_ge
    have hsqrt_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
    calc S⁻¹ * ‖c j‖ ≤ S⁻¹ * Real.sqrt S := by gcongr
      _ = (Real.sqrt S)⁻¹ := by
          conv_lhs => arg 1; arg 1; rw [← Real.mul_self_sqrt hS_pos.le]
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', mul_one]
      _ ≤ Real.pi⁻¹ := inv_anti₀ Real.pi_pos hpi_le

/-- Norm bound for the r-th iterated Frechet derivative of z |-> exp(lambdaM m z) • a. -/
private lemma norm_iteratedFDeriv_mFourier_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (m : Fin 6 → ℤ) (a : E) :
    ∀ (r : ℕ) (z : Fin 3 → ℂ),
      ‖iteratedFDeriv ℝ r (fun w => UnitAddTorus.mFourier m (projT3 w) • a) z‖ ≤
        ‖lambdaM m‖ ^ r * ‖a‖ := by
  intro r
  induction r with
  | zero =>
    intro z
    rw [norm_iteratedFDeriv_zero, pow_zero, one_mul, norm_smul, norm_mFourier, one_mul]
  | succ r ih =>
    have hstep : ∀ (w : Fin 3 → ℂ),
        fderiv ℝ (fun ζ => UnitAddTorus.mFourier m (projT3 ζ) • a) w =
          (lambdaM m).smulRight (UnitAddTorus.mFourier m (projT3 w) • a) := by
      intro w
      have h1 := hasFDerivAt_mFourier_projT3 m w
      have h2 := h1.smul_const a
      rw [h2.fderiv]
      ext v
      simp [ContinuousLinearMap.smulRight_apply, smul_smul, mul_comm]
    intro z
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
    simp_rw [hstep]
    let Tlin : E →ₗ[ℝ] ((Fin 3 → ℂ) →L[ℝ] E) :=
      { toFun := fun e => (lambdaM m).smulRight e
        map_add' := fun e₁ e₂ => by ext v; simp [ContinuousLinearMap.smulRight_apply, smul_add]
        map_smul' := fun r e => by
          ext v
          change (lambdaM m v) • (r • e) = r • ((lambdaM m v) • e)
          rw [smul_comm] }
    let T : E →L[ℝ] ((Fin 3 → ℂ) →L[ℝ] E) :=
      Tlin.mkContinuous ‖lambdaM m‖ fun e => by
        refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v => ?_
        simp only [Tlin, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.smulRight_apply, norm_smul]
        calc ‖lambdaM m v‖ * ‖e‖ ≤ (‖lambdaM m‖ * ‖v‖) * ‖e‖ := by gcongr; exact (lambdaM m).le_opNorm v
          _ = ‖lambdaM m‖ * ‖e‖ * ‖v‖ := by ring
    have hT_eq : (fun w => (lambdaM m).smulRight (UnitAddTorus.mFourier m (projT3 w) • a)) =
        T ∘ (fun w => UnitAddTorus.mFourier m (projT3 w) • a) := by
      ext w v; rfl
    have hsmooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => UnitAddTorus.mFourier m (projT3 w) • a) := by
      have heq : (fun w => UnitAddTorus.mFourier m (projT3 w) • a) =
          ((ContinuousLinearMap.id ℝ ℂ).smulRight a) ∘ fun w => Complex.exp (lambdaM m w) :=
        funext fun w => by simp [mFourier_projT3]
      rw [heq]
      have hexp : ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) Complex.exp := Complex.contDiff_exp
      exact ((ContinuousLinearMap.id ℝ ℂ).smulRight a).contDiff.comp
        ((hexp.restrict_scalars ℝ).comp (lambdaM m).contDiff)
    rw [hT_eq, T.iteratedFDeriv_comp_left hsmooth.contDiffAt (by exact_mod_cast le_top)]
    calc ‖T.compContinuousMultilinearMap (iteratedFDeriv ℝ r (fun w => UnitAddTorus.mFourier m (projT3 w) • a) z)‖
        ≤ ‖T‖ * ‖iteratedFDeriv ℝ r (fun w => UnitAddTorus.mFourier m (projT3 w) • a) z‖ :=
          T.norm_compContinuousMultilinearMap_le _
      _ ≤ ‖lambdaM m‖ * (‖lambdaM m‖ ^ r * ‖a‖) := by
          have hTn : ‖T‖ ≤ ‖lambdaM m‖ := Tlin.mkContinuous_norm_le (norm_nonneg _) _
          exact mul_le_mul hTn (ih z) (norm_nonneg _) (norm_nonneg _)
      _ = ‖lambdaM m‖ ^ (r + 1) * ‖a‖ := by rw [pow_succ]; ring

/-- Bound on ‖lambdaM m‖ in terms of ∑ i, |(m i : ℝ)|. -/
private lemma norm_lambdaM_le (m : Fin 6 → ℤ) :
    ‖lambdaM m‖ ≤ (2 * Real.pi * ‖cToR.toContinuousLinearMap‖) * (1 + ∑ i : Fin 6, |(m i : ℝ)|) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  rw [lambdaM_apply]
  calc ‖∑ i : Fin 6, 2 * Real.pi * Complex.I * (m i : ℂ) * (cToR z i : ℂ)‖
      ≤ ∑ i : Fin 6, ‖2 * Real.pi * Complex.I * (m i : ℂ) * (cToR z i : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin 6, (2 * Real.pi * |(m i : ℝ)| * (‖cToR.toContinuousLinearMap‖ * ‖z‖)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast,
          Complex.norm_real, Real.norm_eq_abs]
        have hcz : |cToR z i| ≤ ‖cToR.toContinuousLinearMap‖ * ‖z‖ :=
          (norm_le_pi_norm (cToR z) i).trans (cToR.toContinuousLinearMap.le_opNorm z)
        gcongr
    _ = (2 * Real.pi * ‖cToR.toContinuousLinearMap‖) * (∑ i : Fin 6, |(m i : ℝ)|) * ‖z‖ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ (2 * Real.pi * ‖cToR.toContinuousLinearMap‖) * (1 + ∑ i : Fin 6, |(m i : ℝ)|) * ‖z‖ := by
        gcongr; linarith

/-- Rapid decay predicate on Fourier coefficients indexed by Z^6. -/
private def RapidDecay {E : Type*} [NormedAddCommGroup E] (c : (Fin 6 → ℤ) → E) : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, ∀ m : Fin 6 → ℤ, ‖c m‖ * (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r ≤ C

private lemma summable_inv_sq_Z :
    Summable (fun n : ℤ => ((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
  have hnat : Summable (fun k : ℕ => ((1 + (k : ℝ)) ^ 2)⁻¹) := by
    have hp : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr one_lt_two
    refine (hp.comp_injective (Nat.succ_injective)).congr fun k => ?_
    simp [add_comm]
  refine Summable.of_nat_of_neg ?_ ?_
  · exact hnat.congr fun k => by simp
  · exact hnat.congr fun k => by simp

private lemma summable_prod_mul_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable f) (hg : Summable g) (hf0 : ∀ a, 0 ≤ f a) (hg0 : ∀ b, 0 ≤ g b) :
    Summable (fun p : α × β => f p.1 * g p.2) := by
  rw [summable_prod_of_nonneg fun p => mul_nonneg (hf0 p.1) (hg0 p.2)]
  refine ⟨fun a => hg.mul_left (f a), ?_⟩
  have hts : (fun a => ∑' b, f a * g b) = fun a => f a * ∑' b, g b :=
    funext fun a => tsum_mul_left
  rw [hts]
  exact hf.mul_right (∑' b, g b)

/-- Summability of ∏ i, (1 + |m i|)^{-2} over Z^6. -/
private lemma summable_inv_sq_Z6 :
    Summable (fun m : Fin 6 → ℤ => ∏ i : Fin 6, ((1 + |(m i : ℝ)|) ^ 2)⁻¹) := by
  have hgen : ∀ d : ℕ, Summable (fun m : Fin d → ℤ => ∏ i : Fin d, ((1 + |(m i : ℝ)|) ^ 2)⁻¹) := by
    intro d
    induction d with
    | zero => exact summable_of_finite_support (Set.toFinite _)
    | succ d ih =>
      let e : (Fin (d + 1) → ℤ) ≃ ℤ × (Fin d → ℤ) :=
        { toFun := fun m => (m 0, fun i => m i.succ)
          invFun := fun p => Fin.cons (α := fun _ => ℤ) p.1 p.2
          left_inv := fun m => funext fun j => Fin.cases rfl (fun _ => rfl) j
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← e.symm.summable_iff]
      have hmul := summable_prod_mul_nonneg summable_inv_sq_Z ih
        (fun _ => inv_nonneg.mpr (sq_nonneg _))
        (fun _ => Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (sq_nonneg _))
      refine hmul.congr fun ⟨n, m⟩ => ?_
      symm
      exact Fin.prod_univ_succ (fun j : Fin (d + 1) => ((1 + |(e.symm (n, m) j : ℝ)|) ^ 2)⁻¹)
  exact hgen 6

private lemma rapidDecay_summable_weight {E : Type*} [NormedAddCommGroup E]
    {c : (Fin 6 → ℤ) → E} (hc : RapidDecay c) (r : ℕ) :
    Summable (fun m : Fin 6 → ℤ => (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r * ‖c m‖) := by
  obtain ⟨C, hC⟩ := hc (r + 12)
  have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg (c 0)) (by positivity)).trans (hC 0)
  refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
    (summable_inv_sq_Z6.mul_left C)
  have hprod_le : ∏ i : Fin 6, (1 + |(m i : ℝ)|) ^ 2 ≤ (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ 12 := by
    calc ∏ i : Fin 6, (1 + |(m i : ℝ)|) ^ 2
        ≤ ∏ _i : Fin 6, (1 + ∑ j : Fin 6, |(m j : ℝ)|) ^ 2 := by
          refine Finset.prod_le_prod (fun i _ => by positivity) fun i _ => ?_
          gcongr
          exact Finset.single_le_sum (fun j _ => abs_nonneg (m j : ℝ)) (Finset.mem_univ i)
      _ = (1 + ∑ j : Fin 6, |(m j : ℝ)|) ^ 12 := by
          simp [Finset.prod_const, ← pow_mul]
  have hpos : 0 < (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ 12 := by positivity
  have hinv : ((1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ 12)⁻¹ ≤
      ∏ i : Fin 6, ((1 + |(m i : ℝ)|) ^ 2)⁻¹ := by
    rw [Finset.prod_inv_distrib]
    exact inv_anti₀ (Finset.prod_pos fun i _ => by positivity) hprod_le
  have hbound : (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r * ‖c m‖ ≤
      C * ((1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ 12)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    calc (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r * ‖c m‖ * (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ 12
        = ‖c m‖ * (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ (r + 12) := by rw [pow_add]; ring
      _ ≤ C := hC m
  exact hbound.trans (mul_le_mul_of_nonneg_left hinv hC0)

/-- Rapidly decaying Fourier series defines a smooth form-valued function on T3. -/
private lemma fourierSum_contDiff {k : ℕ} {c : (Fin 6 → ℤ) → FormAt 3 k}
    (hc : RapidDecay c) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Fin 3 → ℂ => ∑' m : Fin 6 → ℤ, UnitAddTorus.mFourier m (projT3 z) • c m) := by
  set K : ℝ := 2 * Real.pi * ‖cToR.toContinuousLinearMap‖
  have hK : 0 ≤ K := by positivity
  have hterm_cd : ∀ m : Fin 6 → ℤ,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun w => UnitAddTorus.mFourier m (projT3 w) • c m) := fun m => by
    have heq : (fun w => UnitAddTorus.mFourier m (projT3 w) • c m) =
        ((ContinuousLinearMap.id ℝ ℂ).smulRight (c m)) ∘ fun w => Complex.exp (lambdaM m w) :=
      funext fun w => by simp [mFourier_projT3]
    rw [heq]
    have hexp : ContDiff ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) Complex.exp := Complex.contDiff_exp
    exact ((ContinuousLinearMap.id ℝ ℂ).smulRight (c m)).contDiff.comp
      ((hexp.restrict_scalars ℝ).comp (lambdaM m).contDiff)
  have hv_sum : ∀ r : ℕ, Summable (fun m : Fin 6 → ℤ => K ^ r * ((1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r * ‖c m‖)) :=
    fun r => (rapidDecay_summable_weight hc r).mul_left (K ^ r)
  have hbound : ∀ (r : ℕ) (m : Fin 6 → ℤ) (z : Fin 3 → ℂ),
      ‖iteratedFDeriv ℝ r (fun w => UnitAddTorus.mFourier m (projT3 w) • c m) z‖ ≤
        K ^ r * ((1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r * ‖c m‖) := fun r m z => by
    calc ‖iteratedFDeriv ℝ r (fun w => UnitAddTorus.mFourier m (projT3 w) • c m) z‖
        ≤ ‖lambdaM m‖ ^ r * ‖c m‖ := norm_iteratedFDeriv_mFourier_smul m (c m) r z
      _ ≤ (K * (1 + ∑ i : Fin 6, |(m i : ℝ)|)) ^ r * ‖c m‖ := by gcongr; exact norm_lambdaM_le m
      _ = K ^ r * ((1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r * ‖c m‖) := by rw [mul_pow]; ring
  exact contDiff_tsum hterm_cd (fun r _ => hv_sum r) (fun r m z _ => hbound r m z)

private lemma fourierSum_fderiv {k : ℕ} {c : (Fin 6 → ℤ) → FormAt 3 k}
    (hc : RapidDecay c) (z : Fin 3 → ℂ) :
    fderiv ℝ (fun w => ∑' m : Fin 6 → ℤ, UnitAddTorus.mFourier m (projT3 w) • c m) z =
      ∑' m : Fin 6 → ℤ, (lambdaM m).smulRight (UnitAddTorus.mFourier m (projT3 z) • c m) := by
  set K : ℝ := 2 * Real.pi * ‖cToR.toContinuousLinearMap‖
  have hK : 0 ≤ K := by positivity
  have hv_sum : ∀ r : ℕ, Summable (fun m : Fin 6 → ℤ => K ^ r * ((1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r * ‖c m‖)) :=
    fun r => (rapidDecay_summable_weight hc r).mul_left (K ^ r)
  have hfd_term : ∀ (m : Fin 6 → ℤ) (w : Fin 3 → ℂ),
      HasFDerivAt (fun ζ => UnitAddTorus.mFourier m (projT3 ζ) • c m)
        ((lambdaM m).smulRight (UnitAddTorus.mFourier m (projT3 w) • c m)) w := by
    intro m w
    have h := (hasFDerivAt_mFourier_projT3 m w).smul_const (c m)
    have heq : (UnitAddTorus.mFourier m (projT3 w) • lambdaM m).smulRight (c m) =
        (lambdaM m).smulRight (UnitAddTorus.mFourier m (projT3 w) • c m) := by
      ext v; simp [ContinuousLinearMap.smulRight_apply, smul_smul, mul_comm]
    rwa [heq] at h
  have hnorm_fd : ∀ (m : Fin 6 → ℤ) (w : Fin 3 → ℂ),
      ‖(lambdaM m).smulRight (UnitAddTorus.mFourier m (projT3 w) • c m)‖ ≤
        K ^ 1 * ((1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ 1 * ‖c m‖) := by
    intro m w
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, norm_smul, norm_mFourier, one_mul]
    calc ‖lambdaM m v‖ * ‖c m‖ ≤ (‖lambdaM m‖ * ‖v‖) * ‖c m‖ := by gcongr; exact (lambdaM m).le_opNorm v
      _ ≤ ((K * (1 + ∑ i : Fin 6, |(m i : ℝ)|)) * ‖v‖) * ‖c m‖ := by gcongr; exact norm_lambdaM_le m
      _ = K ^ 1 * ((1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ 1 * ‖c m‖) * ‖v‖ := by simp only [pow_one]; ring
  have hfd1 := hasFDerivAt_tsum
    (f' := fun m w => (lambdaM m).smulRight (UnitAddTorus.mFourier m (projT3 w) • c m))
    (u := fun m => K ^ 1 * ((1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ 1 * ‖c m‖))
    (x₀ := (0 : Fin 3 → ℂ))
    (hv_sum 1) hfd_term hnorm_fd
    ((hv_sum 0).of_norm_bounded fun m => by
      rw [norm_smul, norm_mFourier, one_mul, pow_zero, pow_zero, one_mul, one_mul]) z
  exact hfd1.fderiv

private lemma summable_clm_of_norm_bounded {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ι → E →L[ℝ] F} {g : ι → ℝ} (hg : Summable g) (h : ∀ i, ‖f i‖ ≤ g i) : Summable f :=
  hg.of_norm_bounded h

/-- Term-by-term exterior derivative of a rapidly decaying Fourier series on T3. -/
private lemma fourierSum_extDeriv {k : ℕ} {c : (Fin 6 → ℤ) → FormAt 3 k}
    (hc : RapidDecay c) (z : Fin 3 → ℂ) :
    extDeriv (fun w => ∑' m : Fin 6 → ℤ, UnitAddTorus.mFourier m (projT3 w) • c m) z =
      ∑' m : Fin 6 → ℤ, UnitAddTorus.mFourier m (projT3 z) • wedge1 (lambdaM m) (c m) := by
  set K : ℝ := 2 * Real.pi * ‖cToR.toContinuousLinearMap‖
  have hK : 0 ≤ K := by positivity
  have hv1 : Summable (fun m : Fin 6 → ℤ => K ^ 1 * ((1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ 1 * ‖c m‖)) :=
    (rapidDecay_summable_weight hc 1).mul_left (K ^ 1)
  have hsum_fd : Summable (fun m : Fin 6 → ℤ => (lambdaM m).smulRight (UnitAddTorus.mFourier m (projT3 z) • c m)) := by
    refine summable_clm_of_norm_bounded hv1 fun m => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, norm_smul, norm_mFourier, one_mul]
    calc ‖lambdaM m v‖ * ‖c m‖ ≤ (‖lambdaM m‖ * ‖v‖) * ‖c m‖ := by gcongr; exact (lambdaM m).le_opNorm v
      _ ≤ ((K * (1 + ∑ i : Fin 6, |(m i : ℝ)|)) * ‖v‖) * ‖c m‖ := by gcongr; exact norm_lambdaM_le m
      _ = K ^ 1 * ((1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ 1 * ‖c m‖) * ‖v‖ := by simp only [pow_one]; ring
  rw [extDeriv, fourierSum_fderiv hc z]
  let A : ((Fin 3 → ℂ) →L[ℝ] FormAt 3 k) →L[ℝ] FormAt 3 (k + 1) :=
    ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (Fin 3 → ℂ) ℂ (n := k)
  have hmap : A (∑' m : Fin 6 → ℤ, (lambdaM m).smulRight (UnitAddTorus.mFourier m (projT3 z) • c m)) =
      ∑' m : Fin 6 → ℤ, A ((lambdaM m).smulRight (UnitAddTorus.mFourier m (projT3 z) • c m)) :=
    (hsum_fd.hasSum.map A.toLinearMap A.continuous).tsum_eq.symm
  change A (∑' m : Fin 6 → ℤ, (lambdaM m).smulRight (UnitAddTorus.mFourier m (projT3 z) • c m)) = _
  rw [hmap]
  refine tsum_congr fun m => ?_
  ext v
  simp only [A, ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply,
    alternatizeUncurryFin_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousAlternatingMap.smul_apply, wedge1_apply, smul_eq_mul, zsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

private lemma fourierSum_contDiff_and_extDeriv {k : ℕ} {c : (Fin 6 → ℤ) → FormAt 3 k}
    (hc : RapidDecay c) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : Fin 3 → ℂ => ∑' m : Fin 6 → ℤ, UnitAddTorus.mFourier m (projT3 z) • c m) ∧
    ∀ z : Fin 3 → ℂ,
      extDeriv (fun w => ∑' m : Fin 6 → ℤ, UnitAddTorus.mFourier m (projT3 w) • c m) z =
        ∑' m : Fin 6 → ℤ, UnitAddTorus.mFourier m (projT3 z) • wedge1 (lambdaM m) (c m) :=
  ⟨fourierSum_contDiff hc, fourierSum_extDeriv hc⟩

/-- Partial derivative along the i-th real coordinate on T3. -/
private def partialT3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (i : Fin 6) (f : T3 → E) (x : T3) : E :=
  fderiv ℝ (f ∘ projR) (fun j => (AddCircle.equivIco (1 : ℝ) 0 (x j)).1) (Pi.single i 1)

private lemma partialT3_projR {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (i : Fin 6) (f : T3 → E) (y : Fin 6 → ℝ) :
    partialT3 i f (projR y) = fderiv ℝ (f ∘ projR) y (Pi.single i 1) := by
  set y₀ : Fin 6 → ℝ := fun j => (AddCircle.equivIco (1 : ℝ) 0 (projR y j)).1
  have hshift : ∀ w : Fin 6 → ℝ, (f ∘ projR) (w + (y₀ - y)) = (f ∘ projR) w := by
    intro w
    simp only [Function.comp_apply]
    congr 1; ext j
    have hj : (y₀ j : UnitAddCircle) = (y j : UnitAddCircle) :=
      (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (projR y j)
    have hdiff : ((y₀ j - y j : ℝ) : UnitAddCircle) = 0 := by
      rw [QuotientAddGroup.mk_sub, hj, sub_self]
    simp only [projR, Pi.add_apply, Pi.sub_apply, QuotientAddGroup.mk_add, hdiff, add_zero]
  have heq : (f ∘ projR) = fun w => (f ∘ projR) (w + (y₀ - y)) := funext fun w => (hshift w).symm
  have hfd : fderiv ℝ (f ∘ projR) y = fderiv ℝ (f ∘ projR) y₀ := by
    conv_lhs => rw [heq]
    have hcomp := fderiv_comp_add_right (𝕜 := ℝ) (f := f ∘ projR) (x := y) (y₀ - y)
    simpa [add_sub_cancel] using hcomp
  simp only [partialT3, y₀, hfd]

private lemma partialT3_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (i : Fin 6) {f : T3 → E} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f ∘ projR)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ((partialT3 i f) ∘ projR) := by
  have heq : (partialT3 i f) ∘ projR = fun y => fderiv ℝ (f ∘ projR) y (Pi.single i 1) :=
    funext (partialT3_projR i f)
  rw [heq]
  have hle : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  exact (ContinuousLinearMap.apply ℝ E (Pi.single i (1 : ℝ))).contDiff.comp (hf.fderiv_right hle)

/-- Integration by parts for a single coordinate i of mFourierCoeff on T3. -/
private lemma mFourierCoeff_partialT3 (i : Fin 6) {f : T3 → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f ∘ projR)) (m : Fin 6 → ℤ) :
    UnitAddTorus.mFourierCoeff (partialT3 i f) m =
      (2 * Real.pi * Complex.I * (m i : ℂ)) * UnitAddTorus.mFourierCoeff f m := by
  unfold UnitAddTorus.mFourierCoeff
  have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 6 => UnitAddCircle) i
  have hsplit : ∀ g : T3 → ℂ, Continuous g →
      ∫ x : T3, g x =
        ∫ p : UnitAddCircle × UnitAddTorus (Fin 5),
          g (Fin.insertNth (α := fun _ => UnitAddCircle) i p.1 p.2) := by
    intro g _
    rw [← hmp.symm.integral_comp']
    rfl
  have hcont_f : Continuous f := continuous_of_continuous_comp_projR hf.continuous
  have hcont_pf : Continuous (partialT3 i f) :=
    continuous_of_continuous_comp_projR (partialT3_contDiff i hf).continuous
  have hf_int : Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin 5) =>
      UnitAddTorus.mFourier (-m) (Fin.insertNth (α := fun _ => UnitAddCircle) i p.1 p.2) •
        f (Fin.insertNth (α := fun _ => UnitAddCircle) i p.1 p.2)) :=
    (Continuous.smul ((UnitAddTorus.mFourier (-m)).continuous.comp (by fun_prop))
      (hcont_f.comp (by fun_prop))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpf_int : Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin 5) =>
      UnitAddTorus.mFourier (-m) (Fin.insertNth (α := fun _ => UnitAddCircle) i p.1 p.2) •
        partialT3 i f (Fin.insertNth (α := fun _ => UnitAddCircle) i p.1 p.2)) :=
    (Continuous.smul ((UnitAddTorus.mFourier (-m)).continuous.comp (by fun_prop))
      (hcont_pf.comp (by fun_prop))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hvp : (volume : Measure (UnitAddCircle × UnitAddTorus (Fin 5))) = volume.prod volume := rfl
  rw [hsplit (fun x => UnitAddTorus.mFourier (-m) x • partialT3 i f x)
      ((UnitAddTorus.mFourier (-m)).continuous.smul hcont_pf),
    hsplit (fun x => UnitAddTorus.mFourier (-m) x • f x)
      ((UnitAddTorus.mFourier (-m)).continuous.smul hcont_f),
    hvp,
    MeasureTheory.integral_prod_symm _ hpf_int, MeasureTheory.integral_prod_symm _ hf_int,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (ae_of_all _ fun y => ?_)
  -- Factor out the Fin 5 Fourier product depending only on y
  have hm_split : ∀ t : UnitAddCircle,
      UnitAddTorus.mFourier (-m) (Fin.insertNth (α := fun _ => UnitAddCircle) i t y) =
        fourier (-m i) t *
          ∏ j : Fin 5, fourier (-m (i.succAbove j)) (y j) := by
    intro t
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.neg_apply]
    rw [Fin.prod_univ_succAbove _ i]
    simp
  simp_rw [hm_split, smul_eq_mul]
  have hpull1 :
      ∫ t : UnitAddCircle,
        fourier (-m i) t * (∏ j : Fin 5, fourier (-m (i.succAbove j)) (y j)) *
          partialT3 i f (Fin.insertNth (α := fun _ => UnitAddCircle) i t y) =
      (∏ j : Fin 5, fourier (-m (i.succAbove j)) (y j)) *
        ∫ t : UnitAddCircle,
          fourier (-m i) t *
            partialT3 i f (Fin.insertNth (α := fun _ => UnitAddCircle) i t y) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext t; ring
  have hpull2 :
      ∫ t : UnitAddCircle,
        fourier (-m i) t * (∏ j : Fin 5, fourier (-m (i.succAbove j)) (y j)) *
          f (Fin.insertNth (α := fun _ => UnitAddCircle) i t y) =
      (∏ j : Fin 5, fourier (-m (i.succAbove j)) (y j)) *
        ∫ t : UnitAddCircle,
          fourier (-m i) t *
            f (Fin.insertNth (α := fun _ => UnitAddCircle) i t y) := by
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext t; ring
  rw [hpull1, hpull2, mul_left_comm]
  congr 1
  -- 1D integration by parts on UnitAddCircle = AddCircle 1
  let yLift : Fin 5 → ℝ := fun j => (AddCircle.equivIco (1 : ℝ) 0 (y j)).1
  let g : ℝ → ℂ := fun s => f (projR (Fin.insertNth (α := fun _ => ℝ) i s yLift))
  let g' : ℝ → ℂ := fun s => partialT3 i f (projR (Fin.insertNth (α := fun _ => ℝ) i s yLift))
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (g' s) s := by
    intro s
    have hline : HasDerivAt (fun s : ℝ => Fin.insertNth (α := fun _ => ℝ) i s yLift) (Pi.single i 1) s := by
      rw [hasDerivAt_pi]
      intro j
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same]
        have heq : (fun s : ℝ => Fin.insertNth (α := fun _ => ℝ) j s yLift j) = id :=
          funext fun _ => Fin.insertNth_apply_same _ _ _
        rw [heq]; exact hasDerivAt_id s
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
        rw [Pi.single_eq_of_ne (Fin.succAbove_ne i l)]
        have heq : (fun s : ℝ => Fin.insertNth (α := fun _ => ℝ) i s yLift (i.succAbove l)) = fun _ => yLift l :=
          funext fun _ => Fin.insertNth_apply_succAbove _ _ _ _
        rw [heq]; exact hasDerivAt_const s (yLift l)
    have hcomp := (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hline
    change HasDerivAt g (partialT3 i f (projR (Fin.insertNth (α := fun _ => ℝ) i s yLift))) s
    rw [partialT3_projR]
    exact hcomp
  have hg_per : g 1 = g 0 := by
    simp only [g]
    congr 1; ext j
    by_cases hj : j = i
    · subst hj
      simp only [projR, Fin.insertNth_apply_same]
      simpa using AddCircle.coe_add_period (1 : ℝ) (0 : ℝ)
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
      simp [projR]
  have hint_eq : ∀ h : UnitAddCircle → ℂ,
      ∫ t : UnitAddCircle, h t = ∫ s in (0 : ℝ)..1, h (s : UnitAddCircle) := by
    intro h
    have hv : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := rfl
    rw [hv, AddCircle.integral_haarAddCircle, inv_one, one_smul]
    simpa using (AddCircle.intervalIntegral_preimage (1 : ℝ) (0 : ℝ) h).symm
  have hins_coe : ∀ s : ℝ,
      projR (Fin.insertNth (α := fun _ => ℝ) i s yLift) =
        Fin.insertNth (α := fun _ => UnitAddCircle) i (s : UnitAddCircle) y := by
    intro s; ext j
    by_cases hj : j = i
    · subst hj; simp [projR]
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [projR, Fin.insertNth_apply_succAbove, yLift]
      exact (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (y l)
  rw [hint_eq, hint_eq]
  simp_rw [← hins_coe]
  change ∫ s in (0 : ℝ)..1, fourier (-m i) (s : UnitAddCircle) * g' s =
    (2 * Real.pi * Complex.I * (m i : ℂ)) *
      ∫ s in (0 : ℝ)..1, fourier (-m i) (s : UnitAddCircle) * g s
  by_cases hmi : m i = 0
  · simp only [hmi, neg_zero, fourier_zero, ContinuousMap.one_apply, one_mul,
      Int.cast_zero, mul_zero, zero_mul]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hg_deriv s)
      (((partialT3_contDiff i hf).continuous.comp (by fun_prop)).intervalIntegrable 0 1),
      hg_per, sub_self]
  · have hibp := fourierCoeffOn_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ)) zero_lt_one hmi
      (fun s _ => hg_deriv s)
      (((partialT3_contDiff i hf).continuous.comp (by fun_prop)).intervalIntegrable 0 1)
    simp only [fourierCoeffOn_eq_integral, sub_zero, one_div, inv_one, one_smul,
      Complex.ofReal_one, Complex.ofReal_zero, one_mul, hg_per, sub_self, mul_zero, zero_sub,
      smul_eq_mul] at hibp
    have hnz : (-2 * Real.pi * Complex.I * (m i : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero) (Int.cast_ne_zero.mpr hmi)
    have hibp' : ∫ s in (0 : ℝ)..1, fourier (-m i) (s : UnitAddCircle) * g s =
        (-2 * Real.pi * Complex.I * (m i : ℂ))⁻¹ *
          -(∫ s in (0 : ℝ)..1, fourier (-m i) (s : UnitAddCircle) * g' s) := by
      simp_rw [fourier_coe_apply, sub_zero] at hibp ⊢
      exact hibp
    rw [hibp']
    field_simp [hnz]

/-- Rapid decay of Fourier coefficients for any smooth scalar function on T3. -/
private lemma rapidDecay_mFourierCoeff_scalar {f : T3 → ℂ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f ∘ projR)) :
    RapidDecay (UnitAddTorus.mFourierCoeff f) := by
  -- Iterate partial derivative r times in coordinate i
  have hiter : ∀ (i : Fin 6) (r : ℕ) (g : T3 → ℂ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (g ∘ projR) →
      ∃ C : ℝ, ∀ m : Fin 6 → ℤ, |(m i : ℝ)| ^ r * ‖UnitAddTorus.mFourierCoeff g m‖ ≤ C := by
    intro i r
    induction r with
    | zero =>
      intro g hg
      have hcont : Continuous g := continuous_of_continuous_comp_projR hg.continuous
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max M 0, fun m => ?_⟩
      rw [pow_zero, one_mul]
      calc ‖UnitAddTorus.mFourierCoeff g m‖
          ≤ ∫ t : T3, ‖UnitAddTorus.mFourier (-m) t • g t‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _t : T3, max M 0 := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _) (ae_of_all _ fun t => ?_)
            dsimp only
            rw [norm_smul, norm_mFourier, one_mul]
            exact (hM t (Set.mem_univ t)).trans (le_max_left _ _)
        _ = max M 0 := by simp
    | succ r ih =>
      intro g hg
      obtain ⟨C, hC⟩ := ih (partialT3 i g) (partialT3_contDiff i hg)
      refine ⟨C / (2 * Real.pi), fun m => ?_⟩
      have h1 := hC m
      rw [mFourierCoeff_partialT3 i hg m, norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one, Complex.norm_intCast] at h1
      rw [le_div_iff₀ (by positivity), pow_succ]
      linarith
  intro r
  choose C hC using fun i : Fin 6 => hiter i r f hf
  obtain ⟨C0, hC0⟩ := hiter 0 0 f hf
  refine ⟨7 ^ r * (max C0 0 + ∑ i : Fin 6, max (C i) 0), fun m => ?_⟩
  have hsum_le : (1 + ∑ i : Fin 6, |(m i : ℝ)|) ≤
      7 * max 1 (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 6 => |(m i : ℝ)|) := by
    set M := max 1 (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 6 => |(m i : ℝ)|)
    have h1 : (1 : ℝ) ≤ M := le_max_left _ _
    have hi : ∀ i : Fin 6, |(m i : ℝ)| ≤ M := fun i =>
      (Finset.le_sup' (f := fun i : Fin 6 => |(m i : ℝ)|) (Finset.mem_univ i)).trans (le_max_right _ _)
    calc 1 + ∑ i : Fin 6, |(m i : ℝ)|
        ≤ M + ∑ _i : Fin 6, M := add_le_add h1 (Finset.sum_le_sum fun i _ => hi i)
      _ = 7 * M := by simp; ring
  have hpow_le : (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r ≤
      7 ^ r * (max 1 (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 6 => |(m i : ℝ)|)) ^ r := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hsum_le r
  set M := max 1 (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 6 => |(m i : ℝ)|)
  have hM_bound : M ^ r * ‖UnitAddTorus.mFourierCoeff f m‖ ≤ max C0 0 + ∑ i : Fin 6, max (C i) 0 := by
    by_cases hM1 : M = 1
    · rw [hM1, one_pow, one_mul]
      have h0 : ‖UnitAddTorus.mFourierCoeff f m‖ ≤ C0 := by simpa using hC0 m
      have hsum_nn : 0 ≤ ∑ i : Fin 6, max (C i) 0 := Finset.sum_nonneg fun i _ => le_max_right _ _
      linarith [le_max_left C0 0]
    · have hsup : M = Finset.univ.sup' Finset.univ_nonempty fun i : Fin 6 => |(m i : ℝ)| := by
        rcases max_choice 1 (Finset.univ.sup' Finset.univ_nonempty fun i : Fin 6 => |(m i : ℝ)|) with h | h
        · exact absurd h hM1
        · exact h
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin 6 => |(m i : ℝ)|)
      rw [hsup, hi₀]
      have h1 := hC i₀ m
      have h2 : max (C i₀) 0 ≤ ∑ i : Fin 6, max (C i) 0 :=
        Finset.single_le_sum (fun i _ => le_max_right _ _) (Finset.mem_univ i₀)
      linarith [le_max_left (C i₀) 0, le_max_right C0 0]
  calc ‖UnitAddTorus.mFourierCoeff f m‖ * (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r
      ≤ ‖UnitAddTorus.mFourierCoeff f m‖ * (7 ^ r * M ^ r) := by gcongr
    _ = 7 ^ r * (M ^ r * ‖UnitAddTorus.mFourierCoeff f m‖) := by ring
    _ ≤ 7 ^ r * (max C0 0 + ∑ i : Fin 6, max (C i) 0) := by gcongr

/-- Evaluation of form-valued Fourier coefficient commutes with evaluation at v. -/
private lemma mFourierCoeff_eval {k : ℕ} (f : T3 → FormAt 3 k) (hf : Continuous f)
    (m : Fin 6 → ℤ) (v : Fin k → Fin 3 → ℂ) :
    (UnitAddTorus.mFourierCoeff f m) v = UnitAddTorus.mFourierCoeff (fun x => f x v) m := by
  unfold UnitAddTorus.mFourierCoeff
  set ev : FormAt 3 k →L[ℝ] ℂ := ContinuousAlternatingMap.apply ℝ (Fin 3 → ℂ) ℂ v
  have hint : Integrable (fun t : T3 => UnitAddTorus.mFourier (-m) t • f t) :=
    ((UnitAddTorus.mFourier (-m)).continuous.smul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcomm := ev.integral_comp_comm hint
  simpa [ev] using hcomm.symm

/-- Continuous linear map commutes with mFourierCoeff. -/
private lemma mFourierCoeff_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (L : E →L[ℂ] F) {f : T3 → E} (hf : Continuous f) (m : Fin 6 → ℤ) :
    L (UnitAddTorus.mFourierCoeff f m) = UnitAddTorus.mFourierCoeff (fun x => L (f x)) m := by
  unfold UnitAddTorus.mFourierCoeff
  have hint : Integrable (fun t : T3 => UnitAddTorus.mFourier (-m) t • f t) :=
    ((UnitAddTorus.mFourier (-m)).continuous.smul hf).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hcomm := (L.restrictScalars ℝ).integral_comp_comm hint
  simpa using hcomm.symm

/-- Rapid decay of Fourier coefficients for any smooth k-form on T3. -/
private lemma rapidDecay_mFourierCoeff_form {k : ℕ} (α : SmoothForm 3 T3 k) :
    RapidDecay (UnitAddTorus.mFourierCoeff α.toFun) := by
  have hcdC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (α.toFun ∘ projT3) :=
    contDiff_comp_projT3_of_smoothForm α
  have hcdR : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (α.toFun ∘ projR) := by
    have heq : α.toFun ∘ projR = (α.toFun ∘ projT3) ∘ cToR.symm := by
      ext y; simp [projT3]
    rw [heq]
    exact hcdC.comp cToR.symm.contDiff
  have hcont : Continuous α.toFun := continuous_of_continuous_comp_projR hcdR.continuous
  let realBasis : Fin 3 × Bool → (Fin 3 → ℂ) := fun ab => if ab.2 then stdE ab.1 else Complex.I • stdE ab.1
  have hnorm_le : ∀ ω : FormAt 3 k,
      ‖ω‖ ≤ ∑ g : Fin k → Fin 3 × Bool, ‖ω (fun j => realBasis (g j))‖ := by
    intro ω
    refine ContinuousAlternatingMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun v => ?_
    have hexpand : ∀ u : Fin 3 → ℂ,
        u = ∑ ab : Fin 3 × Bool,
          (if ab.2 then (u ab.1).re else (u ab.1).im) • realBasis ab := by
      intro u; ext a
      simp only [Finset.sum_apply, Pi.smul_apply, Complex.real_smul, Fintype.sum_prod_type,
        Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, realBasis, stdE]
      rw [Finset.sum_eq_single a (fun b _ hba => by simp [Pi.single_eq_of_ne (Ne.symm hba)]) (by simp)]
      simp only [Pi.single_eq_same, smul_eq_mul, mul_one]
      exact (Complex.re_add_im (u a)).symm
    have hv : v = fun j => ∑ ab : Fin 3 × Bool,
        (if ab.2 then (v j ab.1).re else (v j ab.1).im) • realBasis ab := by
      ext j; exact congr_fun (hexpand (v j)) _
    have hmul_sum : ω v = ∑ g : Fin k → Fin 3 × Bool,
        (∏ j : Fin k, (if (g j).2 then (v j (g j).1).re else (v j (g j).1).im)) •
          ω (fun j => realBasis (g j)) := by
      conv_lhs => rw [hv]
      change ω.toMultilinearMap _ = _
      rw [ω.toMultilinearMap.map_sum_finset]
      simp only [Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun g _ => ω.toMultilinearMap.map_smul_univ _ _
    rw [hmul_sum]
    calc ‖∑ g : Fin k → Fin 3 × Bool,
          (∏ j : Fin k, (if (g j).2 then (v j (g j).1).re else (v j (g j).1).im)) •
            ω (fun j => realBasis (g j))‖
        ≤ ∑ g : Fin k → Fin 3 × Bool,
          ‖(∏ j : Fin k, (if (g j).2 then (v j (g j).1).re else (v j (g j).1).im)) •
            ω (fun j => realBasis (g j))‖ := norm_sum_le _ _
      _ ≤ ∑ g : Fin k → Fin 3 × Bool, (‖ω (fun j => realBasis (g j))‖ * ∏ j : Fin k, ‖v j‖) := by
          refine Finset.sum_le_sum fun g _ => ?_
          rw [norm_smul, Real.norm_eq_abs, Finset.abs_prod, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun j _ => ?_
          cases (g j).2
          · exact (Complex.abs_im_le_norm (v j (g j).1)).trans (norm_le_pi_norm (v j) (g j).1)
          · exact (Complex.abs_re_le_norm (v j (g j).1)).trans (norm_le_pi_norm (v j) (g j).1)
      _ = (∑ g : Fin k → Fin 3 × Bool, ‖ω (fun j => realBasis (g j))‖) * ∏ j : Fin k, ‖v j‖ := by
          rw [← Finset.sum_mul]
  intro r
  have hcoord_rd : ∀ g : Fin k → Fin 3 × Bool,
      RapidDecay (UnitAddTorus.mFourierCoeff (fun x => α.toFun x (fun j => realBasis (g j)))) := by
    intro g
    refine rapidDecay_mFourierCoeff_scalar ?_
    exact (ContinuousAlternatingMap.apply ℝ (Fin 3 → ℂ) ℂ (fun j => realBasis (g j))).contDiff.comp hcdR
  choose C hC using fun g => hcoord_rd g r
  refine ⟨∑ g : Fin k → Fin 3 × Bool, C g, fun m => ?_⟩
  calc ‖UnitAddTorus.mFourierCoeff α.toFun m‖ * (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r
      ≤ (∑ g : Fin k → Fin 3 × Bool, ‖(UnitAddTorus.mFourierCoeff α.toFun m) (fun j => realBasis (g j))‖) *
          (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r := by
        gcongr; exact hnorm_le _
    _ = ∑ g : Fin k → Fin 3 × Bool,
          ‖UnitAddTorus.mFourierCoeff (fun x => α.toFun x (fun j => realBasis (g j))) m‖ *
            (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [mFourierCoeff_eval α.toFun hcont m]
    _ ≤ ∑ g : Fin k → Fin 3 × Bool, C g := Finset.sum_le_sum fun g _ => hC g m

/-- Fourier inversion for smooth k-forms on T3. -/
private lemma mFourier_inversion_form {k : ℕ} (α : SmoothForm 3 T3 k) (x : T3) :
    α.toFun x = ∑' m : Fin 6 → ℤ, UnitAddTorus.mFourier m x • UnitAddTorus.mFourierCoeff α.toFun m := by
  have hcdC : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (α.toFun ∘ projT3) :=
    contDiff_comp_projT3_of_smoothForm α
  have hcdR : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (α.toFun ∘ projR) := by
    have heq : α.toFun ∘ projR = (α.toFun ∘ projT3) ∘ cToR.symm := by ext y; simp [projT3]
    rw [heq]; exact hcdC.comp cToR.symm.contDiff
  have hcont : Continuous α.toFun := continuous_of_continuous_comp_projR hcdR.continuous
  have hrd := rapidDecay_mFourierCoeff_form α
  have hsum_form : Summable (fun m : Fin 6 → ℤ => UnitAddTorus.mFourier m x • UnitAddTorus.mFourierCoeff α.toFun m) := by
    refine Summable.of_norm ?_
    have h0 := rapidDecay_summable_weight hrd 0
    refine h0.congr fun m => ?_
    rw [pow_zero, one_mul, norm_smul, norm_mFourier, one_mul]
  ext v
  set ev : FormAt 3 k →L[ℝ] ℂ := ContinuousAlternatingMap.apply ℝ (Fin 3 → ℂ) ℂ v
  have hmap := ev.map_tsum hsum_form
  change α.toFun x v = ev (∑' m : Fin 6 → ℤ, UnitAddTorus.mFourier m x • UnitAddTorus.mFourierCoeff α.toFun m)
  rw [hmap]
  let fC : C(T3, ℂ) := ⟨fun y => α.toFun y v, (ev.continuous).comp hcont⟩
  have hsum_scalar : Summable (UnitAddTorus.mFourierCoeff fC) := by
    refine Summable.of_norm ?_
    have h0 := rapidDecay_summable_weight hrd 0
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) (h0.mul_right (∏ i, ‖v i‖))
    rw [pow_zero, one_mul]
    have hev : UnitAddTorus.mFourierCoeff fC m = (UnitAddTorus.mFourierCoeff α.toFun m) v :=
      (mFourierCoeff_eval α.toFun hcont m v).symm
    rw [hev]
    exact (UnitAddTorus.mFourierCoeff α.toFun m).le_opNorm v
  have hinv := (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_scalar x).tsum_eq
  change fC x = _
  rw [← hinv]
  refine tsum_congr fun m => ?_
  have hev : UnitAddTorus.mFourierCoeff fC m = (UnitAddTorus.mFourierCoeff α.toFun m) v :=
    (mFourierCoeff_eval α.toFun hcont m v).symm
  simp only [ev, ContinuousAlternatingMap.apply_apply, ContinuousAlternatingMap.smul_apply, hev,
    smul_eq_mul]
  ring

/-- Fourier coefficient of extDerivForm α is wedge1 (lambdaM m) (mFourierCoeff α m). -/
private lemma mFourierCoeff_extDerivForm {k : ℕ} (α : SmoothForm 3 T3 k) (m : Fin 6 → ℤ) :
    UnitAddTorus.mFourierCoeff (extDerivForm α).toFun m =
      wedge1 (lambdaM m) (UnitAddTorus.mFourierCoeff α.toFun m) := by
  have hrd := rapidDecay_mFourierCoeff_form α
  have ⟨_, hed⟩ := fourierSum_contDiff_and_extDeriv hrd
  have hα_eq : (α.toFun ∘ projT3) =
      fun z => ∑' n : Fin 6 → ℤ, UnitAddTorus.mFourier n (projT3 z) • UnitAddTorus.mFourierCoeff α.toFun n :=
    funext fun z => mFourier_inversion_form α (projT3 z)
  have hd_eq : ∀ x : T3,
      (extDerivForm α).toFun x =
        ∑' n : Fin 6 → ℤ, UnitAddTorus.mFourier n x • wedge1 (lambdaM n) (UnitAddTorus.mFourierCoeff α.toFun n) := by
    intro x
    rcases projT3_surjective x with ⟨z, rfl⟩
    rw [extDerivForm_T3_apply, hα_eq, hed z]
  -- Now integrate against mFourier (-m) using term-by-term integration (or uniqueness of Fourier series!)
  -- Even faster: use continuous linear map eval at v and orthogonality of mFourier!
  set K : ℝ := 2 * Real.pi * ‖cToR.toContinuousLinearMap‖
  have hsum_wedge : Summable (fun n : Fin 6 → ℤ => ‖wedge1 (lambdaM n) (UnitAddTorus.mFourierCoeff α.toFun n)‖) := by
    have h1 := (rapidDecay_summable_weight hrd 1).mul_left ((k + 1 : ℝ) * K)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) h1
    have hw_le : ‖wedge1 (lambdaM n) (UnitAddTorus.mFourierCoeff α.toFun n)‖ ≤
        (k + 1 : ℝ) * ‖lambdaM n‖ * ‖UnitAddTorus.mFourierCoeff α.toFun n‖ := by
      refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
      rw [wedge1_apply]
      calc ‖∑ r : Fin (k + 1), ((-1 : ℤ) ^ (r : ℕ)) • (lambdaM n (v r) * UnitAddTorus.mFourierCoeff α.toFun n (r.removeNth v))‖
          ≤ ∑ r : Fin (k + 1), ‖((-1 : ℤ) ^ (r : ℕ)) • (lambdaM n (v r) * UnitAddTorus.mFourierCoeff α.toFun n (r.removeNth v))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _r : Fin (k + 1), (‖lambdaM n‖ * ‖UnitAddTorus.mFourierCoeff α.toFun n‖ * ∏ i : Fin (k + 1), ‖v i‖) := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [zsmul_eq_mul, norm_mul, norm_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
              norm_pow, norm_neg, norm_one, one_pow, one_mul]
            calc ‖lambdaM n (v r)‖ * ‖UnitAddTorus.mFourierCoeff α.toFun n (r.removeNth v)‖
                ≤ (‖lambdaM n‖ * ‖v r‖) * (‖UnitAddTorus.mFourierCoeff α.toFun n‖ * ∏ i : Fin k, ‖r.removeNth v i‖) :=
                  mul_le_mul ((lambdaM n).le_opNorm _) ((UnitAddTorus.mFourierCoeff α.toFun n).le_opNorm _)
                    (norm_nonneg _) (by positivity)
              _ = ‖lambdaM n‖ * ‖UnitAddTorus.mFourierCoeff α.toFun n‖ * (‖v r‖ * ∏ i : Fin k, ‖r.removeNth v i‖) := by ring
              _ = ‖lambdaM n‖ * ‖UnitAddTorus.mFourierCoeff α.toFun n‖ * ∏ i : Fin (k + 1), ‖v i‖ := by
                  rw [Fin.prod_univ_succAbove (fun i => ‖v i‖) r]; rfl
        _ = (k + 1 : ℝ) * ‖lambdaM n‖ * ‖UnitAddTorus.mFourierCoeff α.toFun n‖ * ∏ i : Fin (k + 1), ‖v i‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one]; ring
    calc ‖wedge1 (lambdaM n) (UnitAddTorus.mFourierCoeff α.toFun n)‖
        ≤ (k + 1 : ℝ) * ‖lambdaM n‖ * ‖UnitAddTorus.mFourierCoeff α.toFun n‖ := hw_le
      _ ≤ (k + 1 : ℝ) * (K * (1 + ∑ i : Fin 6, |(n i : ℝ)|)) * ‖UnitAddTorus.mFourierCoeff α.toFun n‖ := by
          gcongr; exact norm_lambdaM_le n
      _ = (k + 1 : ℝ) * K * ((1 + ∑ i : Fin 6, |(n i : ℝ)|) ^ 1 * ‖UnitAddTorus.mFourierCoeff α.toFun n‖) := by
          rw [pow_one]; ring
  unfold UnitAddTorus.mFourierCoeff
  have hsmul_tsum : ∀ t : T3,
      UnitAddTorus.mFourier (-m) t •
        (∑' n : Fin 6 → ℤ, UnitAddTorus.mFourier n t • wedge1 (lambdaM n) (UnitAddTorus.mFourierCoeff α.toFun n)) =
      ∑' n : Fin 6 → ℤ, UnitAddTorus.mFourier (-m) t •
        (UnitAddTorus.mFourier n t • wedge1 (lambdaM n) (UnitAddTorus.mFourierCoeff α.toFun n)) := by
    intro t
    have hst : Summable (fun n : Fin 6 → ℤ =>
        UnitAddTorus.mFourier n t • wedge1 (lambdaM n) (UnitAddTorus.mFourierCoeff α.toFun n)) := by
      refine Summable.of_norm (hsum_wedge.congr fun n => ?_)
      rw [norm_smul, norm_mFourier, one_mul]
    exact (hst.hasSum.const_smul _).tsum_eq.symm
  simp_rw [hd_eq, hsmul_tsum]
  have hint_term : ∀ n : Fin 6 → ℤ,
      Integrable (fun t : T3 => UnitAddTorus.mFourier (-m) t •
        (UnitAddTorus.mFourier n t • wedge1 (lambdaM n) (UnitAddTorus.mFourierCoeff α.toFun n))) := fun n =>
    (((UnitAddTorus.mFourier (-m)).continuous.smul
      ((UnitAddTorus.mFourier n).continuous.smul continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum_int : Summable (fun n : Fin 6 → ℤ =>
      ∫ t : T3, ‖UnitAddTorus.mFourier (-m) t •
        (UnitAddTorus.mFourier n t • wedge1 (lambdaM n) (UnitAddTorus.mFourierCoeff α.toFun n))‖) := by
    refine hsum_wedge.congr fun n => ?_
    have hconst : ∀ t : T3,
        ‖UnitAddTorus.mFourier (-m) t •
          (UnitAddTorus.mFourier n t • wedge1 (lambdaM n) (UnitAddTorus.mFourierCoeff α.toFun n))‖ =
        ‖wedge1 (lambdaM n) (UnitAddTorus.mFourierCoeff α.toFun n)‖ := by
      intro t
      rw [norm_smul, norm_smul, norm_mFourier, norm_mFourier, one_mul, one_mul]
    simp_rw [hconst]
    simp
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hint_term hsum_int]
  have horth : ∀ n : Fin 6 → ℤ,
      ∫ t : T3, UnitAddTorus.mFourier (-m) t •
        (UnitAddTorus.mFourier n t • wedge1 (lambdaM n) (UnitAddTorus.mFourierCoeff α.toFun n)) =
      if n = m then wedge1 (lambdaM m) (UnitAddTorus.mFourierCoeff α.toFun m) else 0 := by
    intro n
    have hsm : ∀ t : T3,
        UnitAddTorus.mFourier (-m) t •
          (UnitAddTorus.mFourier n t • wedge1 (lambdaM n) (UnitAddTorus.mFourierCoeff α.toFun n)) =
        UnitAddTorus.mFourier (n - m) t • wedge1 (lambdaM n) (UnitAddTorus.mFourierCoeff α.toFun n) := by
      intro t
      rw [smul_smul, sub_eq_add_neg, UnitAddTorus.mFourier_add, mul_comm]
    simp_rw [hsm]
    rw [integral_smul_const]
    by_cases hnm : n = m
    · subst hnm
      simp [sub_self, UnitAddTorus.mFourier_zero]
    · simp only [hnm, ↓reduceIte]
      have hzero_int : ∫ t : T3, UnitAddTorus.mFourier (n - m) t = 0 := by
        have hne : n - m ≠ 0 := sub_ne_zero.mpr hnm
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
        have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 6 => UnitAddCircle) i₀
        rw [← hmp.symm.integral_comp']
        have hint_p : Integrable (fun p : UnitAddCircle × UnitAddTorus (Fin 5) =>
            UnitAddTorus.mFourier (n - m) (Fin.insertNth (α := fun _ => UnitAddCircle) i₀ p.1 p.2)) :=
          ((UnitAddTorus.mFourier (n - m)).continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        change ∫ p : UnitAddCircle × UnitAddTorus (Fin 5),
          UnitAddTorus.mFourier (n - m) (Fin.insertNth (α := fun _ => UnitAddCircle) i₀ p.1 p.2) ∂(volume.prod volume) = 0
        rw [MeasureTheory.integral_prod_symm _ hint_p]
        refine MeasureTheory.integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
        have hm_split : ∀ t : UnitAddCircle,
            UnitAddTorus.mFourier (n - m) (Fin.insertNth (α := fun _ => UnitAddCircle) i₀ t y) =
              fourier ((n - m) i₀) t *
                ∏ j : Fin 5, fourier ((n - m) (i₀.succAbove j)) (y j) := by
          intro t
          simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
          rw [Fin.prod_univ_succAbove _ i₀]; simp
        simp_rw [hm_split]
        rw [MeasureTheory.integral_mul_const]
        have h1d : ∫ t : UnitAddCircle, fourier ((n - m) i₀) t = 0 := by
          have hv : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := rfl
          rw [hv, AddCircle.integral_haarAddCircle, inv_one, one_smul]
          rw [← AddCircle.intervalIntegral_preimage (1 : ℝ) (0 : ℝ)]
          have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
              HasDerivAt (fun r : ℝ => (1 : ℂ) / (2 * Real.pi * Complex.I * ((n - m) i₀ : ℂ)) *
                fourier ((n - m) i₀) (r : UnitAddCircle))
                (fourier ((n - m) i₀) (s : UnitAddCircle)) s := by
            intro s _
            have hd := (hasDerivAt_fourier (1 : ℝ) ((n - m) i₀) s).const_mul
              ((1 : ℂ) / (2 * Real.pi * Complex.I * ((n - m) i₀ : ℂ)))
            have hnz : (2 * Real.pi * Complex.I * ((n - m) i₀ : ℂ)) ≠ 0 :=
              mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
                Complex.I_ne_zero) (Int.cast_ne_zero.mpr hi₀)
            have hval : (1 : ℂ) / (2 * Real.pi * Complex.I * ((n - m) i₀ : ℂ)) *
                (2 * Real.pi * Complex.I * ((n - m) i₀ : ℂ) / ((1 : ℝ) : ℂ) *
                  fourier ((n - m) i₀) (s : UnitAddCircle)) =
                fourier ((n - m) i₀) (s : UnitAddCircle) := by
              simp only [Complex.ofReal_one, div_one]
              field_simp [hnz]
              exact div_self (Int.cast_ne_zero.mpr hi₀)
            rwa [hval] at hd
          rw [zero_add, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
            (((fourier ((n - m) i₀)).continuous.comp (AddCircle.continuous_mk' (1 : ℝ))).intervalIntegrable 0 1)]
          have hper : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by
            simpa using AddCircle.coe_add_period (1 : ℝ) (0 : ℝ)
          rw [hper, sub_self]
        rw [h1d, zero_mul]; rfl
      rw [hzero_int, zero_smul]
  simp_rw [horth]
  rw [tsum_ite_eq]; rfl

/-! ### Section 6: Dolbeault cohomology isomorphism H^{p, q'+1}(T3) ≃ₗ[ℂ] PQSpace p (q'+1) -/

/-- Constant (p, q)-form on T3 from an algebraic (p, q)-form. -/
private def constPQForm {p q : ℕ} (c : PQSpace p q) : SmoothPQForm 3 T3 p q :=
  ⟨constSmoothForm c.1, (mem_smoothPQForm_iff (constSmoothForm c.1)).mpr fun _ =>
    (mem_PQSpace_iff c.1).mp c.2⟩

private lemma dbar_constPQForm {p q : ℕ} (c : PQSpace p q) :
    dbar 3 T3 p q (constPQForm c) = 0 := by
  apply Subtype.ext; apply SmoothForm.ext; intro x
  rcases projT3_surjective x with ⟨z, rfl⟩
  change projPQ 3 p (q + 1) ((extDerivForm (constSmoothForm c.1)).toFun (projT3 z)) = 0
  rw [extDerivForm_T3_apply]
  have h0 : extDeriv (fun _ : Fin 3 → ℂ => c.1) z = 0 := by
    ext v; simp [extDeriv, fderiv_const, alternatizeUncurryFin_apply]
  change projPQ 3 p (q + 1) (extDeriv (fun _ : Fin 3 → ℂ => c.1) z) = 0
  rw [h0, _root_.map_zero]

/-- Linear map PQSpace p (q'+1) -> ker(dbar). -/
private def constToKer (p q' : ℕ) :
    PQSpace p (q' + 1) →ₗ[ℂ] (dbar 3 T3 p (q' + 1)).ker where
  toFun c := ⟨constPQForm c, LinearMap.mem_ker.mpr (dbar_constPQForm c)⟩
  map_add' _ _ := by
    apply Subtype.ext; apply Subtype.ext; apply SmoothForm.ext; intro x; rfl
  map_smul' _ _ := by
    apply Subtype.ext; apply Subtype.ext; apply SmoothForm.ext; intro x; rfl

/-- Linear map PQSpace p (q'+1) -> DolbeaultCohomology 3 T3 p (q'+1). -/
private def constToDolbeault (p q' : ℕ) :
    PQSpace p (q' + 1) →ₗ[ℂ] DolbeaultCohomology 3 T3 p (q' + 1) :=
  (Submodule.mkQ (Submodule.comap (dbar 3 T3 p (q' + 1)).ker.subtype
    (dbar 3 T3 p q').range)).comp (constToKer p q')

/-- The constant-form map PQSpace p (q'+1) -> H^{p, q'+1}(T3) is bijective. -/
private lemma constToDolbeault_bijective (p q' : ℕ) :
    Function.Bijective (constToDolbeault p q') := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    change Submodule.Quotient.mk (p := Submodule.comap (dbar 3 T3 p (q' + 1)).ker.subtype (dbar 3 T3 p q').range)
      ⟨constPQForm c, LinearMap.mem_ker.mpr (dbar_constPQForm c)⟩ = 0 at hc
    rw [Submodule.Quotient.mk_eq_zero] at hc
    simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range] at hc
    rcases hc with ⟨β, hβ⟩
    have hform : constSmoothForm c.1 = projPQForm 3 T3 p (q' + 1) (extDerivForm β.1) := by
      have := congr_arg Subtype.val hβ
      exact this.symm
    have hcoeff : UnitAddTorus.mFourierCoeff (constSmoothForm c.1).toFun 0 =
        UnitAddTorus.mFourierCoeff (projPQForm 3 T3 p (q' + 1) (extDerivForm β.1)).toFun 0 := by
      rw [hform]
    have hconst0 : UnitAddTorus.mFourierCoeff (constSmoothForm c.1).toFun 0 = c.1 := by
      unfold UnitAddTorus.mFourierCoeff
      simp [UnitAddTorus.mFourier_zero, constSmoothForm]
    have hcont_dβ : Continuous (extDerivForm β.1).toFun := by
      have hcdC := contDiff_comp_projT3_of_smoothForm (extDerivForm β.1)
      have hcdR : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ((extDerivForm β.1).toFun ∘ projR) := by
        have heq : (extDerivForm β.1).toFun ∘ projR = ((extDerivForm β.1).toFun ∘ projT3) ∘ cToR.symm := by
          ext y; simp [projT3]
        rw [heq]; exact hcdC.comp cToR.symm.contDiff
      exact continuous_of_continuous_comp_projR hcdR.continuous
    have hrhs0 : UnitAddTorus.mFourierCoeff (projPQForm 3 T3 p (q' + 1) (extDerivForm β.1)).toFun 0 = 0 := by
      change UnitAddTorus.mFourierCoeff (fun x => projPQ 3 p (q' + 1) ((extDerivForm β.1).toFun x)) 0 = 0
      rw [← mFourierCoeff_clm (projPQ 3 p (q' + 1)) hcont_dβ 0, mFourierCoeff_extDerivForm β.1 0,
        lambdaM_zero, wedge1_zero_left, _root_.map_zero]
    apply Subtype.ext
    rw [← hconst0, hcoeff, hrhs0]; rfl
  · intro qclass
    refine Submodule.Quotient.induction_on _ qclass fun ⟨α, hα_ker⟩ => ?_
    have hα_closed : dbar 3 T3 p (q' + 1) α = 0 := hα_ker
    have hα_pq : ∀ x : T3, projPQ 3 p (q' + 1) (α.1.toFun x) = α.1.toFun x :=
      (mem_smoothPQForm_iff α.1).mp α.2
    have hcont_α : Continuous α.1.toFun := by
      have hcdC := contDiff_comp_projT3_of_smoothForm α.1
      have hcdR : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (α.1.toFun ∘ projR) := by
        have heq : α.1.toFun ∘ projR = (α.1.toFun ∘ projT3) ∘ cToR.symm := by ext y; simp [projT3]
        rw [heq]; exact hcdC.comp cToR.symm.contDiff
      exact continuous_of_continuous_comp_projR hcdR.continuous
    have hαhat_pq : ∀ m : Fin 6 → ℤ,
        projPQ 3 p (q' + 1) (UnitAddTorus.mFourierCoeff α.1.toFun m) =
          UnitAddTorus.mFourierCoeff α.1.toFun m := by
      intro m
      rw [mFourierCoeff_clm (projPQ 3 p (q' + 1)) hcont_α m]
      simp_rw [hα_pq]
    have hαhat_closed : ∀ m : Fin 6 → ℤ,
        wedge1 (lambdaMAntiHol m) (UnitAddTorus.mFourierCoeff α.1.toFun m) = 0 := by
      intro m
      have hcont_dα : Continuous (extDerivForm α.1).toFun := by
        have hcdC := contDiff_comp_projT3_of_smoothForm (extDerivForm α.1)
        have hcdR : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ((extDerivForm α.1).toFun ∘ projR) := by
          have heq : (extDerivForm α.1).toFun ∘ projR = ((extDerivForm α.1).toFun ∘ projT3) ∘ cToR.symm := by
            ext y; simp [projT3]
          rw [heq]; exact hcdC.comp cToR.symm.contDiff
        exact continuous_of_continuous_comp_projR hcdR.continuous
      have h0 : UnitAddTorus.mFourierCoeff (dbar 3 T3 p (q' + 1) α).1.toFun m = 0 := by
        rw [hα_closed]; unfold UnitAddTorus.mFourierCoeff
        have hz : ∀ t : T3, (0 : SmoothForm 3 T3 (p + (q' + 2))).toFun t = 0 := fun _ => rfl
        simp [hz]
      change UnitAddTorus.mFourierCoeff (fun x => projPQ 3 p (q' + 2) ((extDerivForm α.1).toFun x)) m = 0 at h0
      rw [← mFourierCoeff_clm (projPQ 3 p (q' + 2)) hcont_dα m, mFourierCoeff_extDerivForm α.1 m,
        lambdaM_eq_hol_add_antihol m, wedge1_add_left, map_add,
        projPQ_wedge1_of_hol (isHol1_lambdaMHol m) _ (hαhat_pq m), zero_add,
        projPQ_wedge1_of_antihol (isAntiHol1_lambdaMAntiHol m), hαhat_pq m] at h0
      exact h0
    let b : (Fin 6 → ℤ) → FormAt 3 (p + q') := fun m =>
      if m = 0 then 0 else projPQ 3 p q' (iotaBar (dualVec m) (UnitAddTorus.mFourierCoeff α.1.toFun m))
    have hb_pq : ∀ m : Fin 6 → ℤ, projPQ 3 p q' (b m) = b m := by
      intro m
      by_cases hm : m = 0
      · simp [b, hm]
      · simp only [b, hm, ↓reduceIte, projPQ_idem]
    have hb_rd : RapidDecay b := by
      have hrd_α := rapidDecay_mFourierCoeff_form α.1
      intro r
      obtain ⟨C, hC⟩ := hrd_α r
      have hC0 : 0 ≤ C := (mul_nonneg (norm_nonneg _) (by positivity)).trans (hC 0)
      refine ⟨‖projPQ 3 p q'‖ * (Real.pi⁻¹ * C), fun m => ?_⟩
      by_cases hm : m = 0
      · simp only [b, hm, ↓reduceIte, norm_zero, zero_mul]
        positivity
      · simp only [b, hm, ↓reduceIte]
        have hdw := (dualVec_spec hm).2
        calc ‖projPQ 3 p q' (iotaBar (dualVec m) (UnitAddTorus.mFourierCoeff α.1.toFun m))‖ *
              (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r
            ≤ (‖projPQ 3 p q'‖ * ‖iotaBar (dualVec m) (UnitAddTorus.mFourierCoeff α.1.toFun m)‖) *
                (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r := by
              gcongr; exact (projPQ 3 p q').le_opNorm _
          _ ≤ (‖projPQ 3 p q'‖ * (‖dualVec m‖ * ‖UnitAddTorus.mFourierCoeff α.1.toFun m‖)) *
                (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r := by
              gcongr; exact iotaBar_norm_le _ _
          _ ≤ (‖projPQ 3 p q'‖ * (Real.pi⁻¹ * ‖UnitAddTorus.mFourierCoeff α.1.toFun m‖)) *
                (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r := by gcongr
          _ = ‖projPQ 3 p q'‖ * (Real.pi⁻¹ *
                (‖UnitAddTorus.mFourierCoeff α.1.toFun m‖ * (1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ r)) := by ring
          _ ≤ ‖projPQ 3 p q'‖ * (Real.pi⁻¹ * C) := by gcongr; exact hC m
    have ⟨hβ_cd, hβ_ed⟩ := fourierSum_contDiff_and_extDeriv hb_rd
    let βForm : SmoothForm 3 T3 (p + q') :=
      { toFun := fun x => ∑' m : Fin 6 → ℤ, UnitAddTorus.mFourier m x • b m
        smooth_localRep := smoothForm_T3_of_contDiff _ hβ_cd }
    have hβ_mem : βForm ∈ SmoothPQForm 3 T3 p q' := by
      rw [mem_smoothPQForm_iff]
      intro x
      have hsum_b : Summable (fun m : Fin 6 → ℤ => UnitAddTorus.mFourier m x • b m) := by
        refine Summable.of_norm ?_
        have h0 := rapidDecay_summable_weight hb_rd 0
        refine h0.congr fun m => ?_
        rw [pow_zero, one_mul, norm_smul, norm_mFourier, one_mul]
      change projPQ 3 p q' (∑' m : Fin 6 → ℤ, UnitAddTorus.mFourier m x • b m) =
        ∑' m : Fin 6 → ℤ, UnitAddTorus.mFourier m x • b m
      rw [(projPQ 3 p q').map_tsum hsum_b]
      refine tsum_congr fun m => ?_
      rw [map_smul, hb_pq m]
    let β : SmoothPQForm 3 T3 p q' := ⟨βForm, hβ_mem⟩
    let c₀ : PQSpace p (q' + 1) :=
      ⟨UnitAddTorus.mFourierCoeff α.1.toFun 0, (mem_PQSpace_iff _).mpr (hαhat_pq 0)⟩
    refine ⟨c₀, ?_⟩
    change Submodule.Quotient.mk (p := Submodule.comap (dbar 3 T3 p (q' + 1)).ker.subtype (dbar 3 T3 p q').range)
        ⟨constPQForm c₀, LinearMap.mem_ker.mpr (dbar_constPQForm c₀)⟩ =
      Submodule.Quotient.mk (p := Submodule.comap (dbar 3 T3 p (q' + 1)).ker.subtype (dbar 3 T3 p q').range)
        ⟨α, hα_ker⟩
    rw [Submodule.Quotient.eq]
    simp only [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
    refine ⟨-β, ?_⟩
    apply Subtype.ext; apply SmoothForm.ext; intro x
    rcases projT3_surjective x with ⟨z, rfl⟩
    have hdβ : (dbar 3 T3 p q' β).1.toFun (projT3 z) = α.1.toFun (projT3 z) - c₀.1 := by
      change projPQ 3 p (q' + 1) ((extDerivForm βForm).toFun (projT3 z)) = _
      rw [extDerivForm_T3_apply]
      change projPQ 3 p (q' + 1)
        (extDeriv (fun w => ∑' m : Fin 6 → ℤ, UnitAddTorus.mFourier m (projT3 w) • b m) z) = _
      rw [hβ_ed z]
      have hsum_ed : Summable (fun m : Fin 6 → ℤ =>
          UnitAddTorus.mFourier m (projT3 z) • wedge1 (lambdaM m) (b m)) := by
        refine Summable.of_norm ?_
        set K : ℝ := 2 * Real.pi * ‖cToR.toContinuousLinearMap‖
        have h1 := (rapidDecay_summable_weight hb_rd 1).mul_left (((p + q' : ℕ) + 1 : ℝ) * K)
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) h1
        rw [norm_smul, norm_mFourier, one_mul]
        have hw_le : ‖wedge1 (lambdaM m) (b m)‖ ≤
            ((p + q' : ℕ) + 1 : ℝ) * ‖lambdaM m‖ * ‖b m‖ := by
          refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v => ?_
          rw [wedge1_apply]
          calc ‖∑ r : Fin (p + q' + 1), ((-1 : ℤ) ^ (r : ℕ)) • (lambdaM m (v r) * b m (r.removeNth v))‖
              ≤ ∑ r : Fin (p + q' + 1), ‖((-1 : ℤ) ^ (r : ℕ)) • (lambdaM m (v r) * b m (r.removeNth v))‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _r : Fin (p + q' + 1), (‖lambdaM m‖ * ‖b m‖ * ∏ i : Fin (p + q' + 1), ‖v i‖) := by
                refine Finset.sum_le_sum fun r _ => ?_
                rw [zsmul_eq_mul, norm_mul, norm_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
                  norm_pow, norm_neg, norm_one, one_pow, one_mul]
                calc ‖lambdaM m (v r)‖ * ‖b m (r.removeNth v)‖
                    ≤ (‖lambdaM m‖ * ‖v r‖) * (‖b m‖ * ∏ i : Fin (p + q'), ‖r.removeNth v i‖) :=
                      mul_le_mul ((lambdaM m).le_opNorm _) ((b m).le_opNorm _) (norm_nonneg _) (by positivity)
                  _ = ‖lambdaM m‖ * ‖b m‖ * (‖v r‖ * ∏ i : Fin (p + q'), ‖r.removeNth v i‖) := by ring
                  _ = ‖lambdaM m‖ * ‖b m‖ * ∏ i : Fin (p + q' + 1), ‖v i‖ := by
                      rw [Fin.prod_univ_succAbove (fun i => ‖v i‖) r]; rfl
            _ = ((p + q' : ℕ) + 1 : ℝ) * ‖lambdaM m‖ * ‖b m‖ * ∏ i : Fin (p + q' + 1), ‖v i‖ := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                  Nat.cast_add, Nat.cast_one]; ring
        calc ‖wedge1 (lambdaM m) (b m)‖
            ≤ ((p + q' : ℕ) + 1 : ℝ) * ‖lambdaM m‖ * ‖b m‖ := hw_le
          _ ≤ ((p + q' : ℕ) + 1 : ℝ) * (K * (1 + ∑ i : Fin 6, |(m i : ℝ)|)) * ‖b m‖ := by
              gcongr; exact norm_lambdaM_le m
          _ = ((p + q' : ℕ) + 1 : ℝ) * K * ((1 + ∑ i : Fin 6, |(m i : ℝ)|) ^ 1 * ‖b m‖) := by
              rw [pow_one]; ring
      rw [(projPQ 3 p (q' + 1)).map_tsum hsum_ed]
      have hterm : ∀ m : Fin 6 → ℤ,
          projPQ 3 p (q' + 1) (UnitAddTorus.mFourier m (projT3 z) • wedge1 (lambdaM m) (b m)) =
            if m = 0 then 0 else UnitAddTorus.mFourier m (projT3 z) • UnitAddTorus.mFourierCoeff α.1.toFun m := by
        intro m
        rw [map_smul, lambdaM_eq_hol_add_antihol m, wedge1_add_left, map_add,
          projPQ_wedge1_of_hol (isHol1_lambdaMHol m) (b m) (hb_pq m), zero_add]
        by_cases hm : m = 0
        · subst hm
          have h0 : wedge1 (lambdaMAntiHol 0) (b 0) = 0 := by ext v; simp [b, wedge1_apply]
          simp only [h0, _root_.map_zero, ↓reduceIte]
          ext v; simp
        · simp only [hm, ↓reduceIte]
          congr 1
          rw [projPQ_wedge1_of_antihol (isAntiHol1_lambdaMAntiHol m), hb_pq m]
          simp only [b, hm, ↓reduceIte]
          rw [← projPQ_wedge1_of_antihol (isAntiHol1_lambdaMAntiHol m)]
          have hcart := cartan_iotaBar_wedge1 (isAntiHol1_lambdaMAntiHol m) (dualVec_spec hm).1
            (UnitAddTorus.mFourierCoeff α.1.toFun m)
          rw [hαhat_closed m, show iotaBar (dualVec m) (0 : FormAt 3 (p + (q' + 1) + 1)) = 0 from by
            ext v; simp [iotaBar, iotaBarAlt], zero_add] at hcart
          rw [hcart, hαhat_pq m]
      simp_rw [hterm]
      have hinv := mFourier_inversion_form α.1 (projT3 z)
      have hsum_α : Summable (fun m : Fin 6 → ℤ =>
          UnitAddTorus.mFourier m (projT3 z) • UnitAddTorus.mFourierCoeff α.1.toFun m) := by
        refine Summable.of_norm ?_
        have h0 := rapidDecay_summable_weight (rapidDecay_mFourierCoeff_form α.1) 0
        refine h0.congr fun m => ?_
        rw [pow_zero, one_mul, norm_smul, norm_mFourier, one_mul]
      have hsplit0 := hsum_α.tsum_eq_add_tsum_ite 0
      rw [UnitAddTorus.mFourier_zero, ContinuousMap.one_apply, one_smul] at hsplit0
      rw [hinv, hsplit0]
      change _ = (c₀.1 + ∑' m : Fin 6 → ℤ,
        if m = 0 then (0 : FormAt 3 (p + (q' + 1)))
        else UnitAddTorus.mFourier m (projT3 z) • UnitAddTorus.mFourierCoeff α.1.toFun m) - c₀.1
      abel
    have hneg : (dbar 3 T3 p q' (-β)).1.toFun (projT3 z) = -((dbar 3 T3 p q' β).1.toFun (projT3 z)) := by
      rw [map_neg]; rfl
    change (dbar 3 T3 p q' (-β)).1.toFun (projT3 z) = c₀.1 - α.1.toFun (projT3 z)
    rw [hneg, hdβ, neg_sub]

/-- Linear equivalence PQSpace p (q'+1) ≃ₗ[ℂ] DolbeaultCohomology 3 T3 p (q'+1). -/
private def dolbeaultEquiv (p q' : ℕ) :
    PQSpace p (q' + 1) ≃ₗ[ℂ] DolbeaultCohomology 3 T3 p (q' + 1) :=
  LinearEquiv.ofBijective (constToDolbeault p q') (constToDolbeault_bijective p q')

private lemma hodge11_and_22 :
    FiniteDimensional ℂ (DolbeaultCohomology 3 T3 1 1) ∧
    FiniteDimensional ℂ (DolbeaultCohomology 3 T3 2 2) ∧
    hodgeNumber 3 T3 1 1 = hodgeNumber 3 T3 2 2 := by
  let e11 : (Fin 3 × Fin 3 → ℂ) ≃ₗ[ℂ] DolbeaultCohomology 3 T3 1 1 :=
    pqSpace11Equiv.symm.trans (dolbeaultEquiv 1 0)
  let e22 : (Fin 3 × Fin 3 → ℂ) ≃ₗ[ℂ] DolbeaultCohomology 3 T3 2 2 :=
    pqSpace22Equiv.symm.trans (dolbeaultEquiv 2 1)
  refine ⟨e11.finiteDimensional, e22.finiteDimensional, ?_⟩
  unfold hodgeNumber
  rw [← e11.finrank_eq, ← e22.finrank_eq]

end

end OMA.S_mo_96828.Proof

theorem OMA.solution : type_of% @OMA.S_mo_96828.main :=
  ⟨3, OMA.S_mo_96828.Proof.T3, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, OMA.S_mo_96828.Proof.instChartedSpaceT3,
    OMA.S_mo_96828.Proof.instIsManifoldT3,
    OMA.S_mo_96828.Proof.isKahler_T3,
    OMA.S_mo_96828.Proof.no_biholomorph_CP,
    OMA.S_mo_96828.Proof.hodge11_and_22⟩
