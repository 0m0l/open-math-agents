import OMAStatements.S_mo_395060

open Filter
open scoped Topology Uniformity ContDiff

namespace FirstMO395060

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem completeSchwartz : CompleteSpace (SchwartzMap E ℂ) := by
  have : IsCountablyGenerated (𝓤 (SchwartzMap E ℂ)) := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  apply UniformSpace.complete_of_cauchySeq_tendsto
  intro f hf
  have hd : Tendsto (fun ij : ℕ × ℕ => f ij.2 - f ij.1) atTop (𝓝 0) := by
    simpa only [uniformity_eq_comap_nhds_zero, tendsto_comap_iff, Function.comp_def,
      Prod.map_def] using hf.tendsto_uniformity
  have hC (a b : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → ∀ x : E,
        ‖x‖ ^ a * ‖iteratedFDeriv ℝ b (f i) x - iteratedFDeriv ℝ b (f j) x‖ < ε := by
    have h := ((schwartz_withSeminorms ℝ E ℂ).tendsto_nhds _ _).mp hd (a, b) ε hε
    obtain ⟨⟨i₀, j₀⟩, hij⟩ := eventually_atTop.mp h
    refine ⟨max i₀ j₀, fun i j hi hj x => ?_⟩
    have hsmall := hij (j, i) (show (i₀, j₀) ≤ (j, i) from
      ⟨(le_max_left _ _).trans hj, (le_max_right _ _).trans hi⟩)
    simp only [sub_zero, SchwartzMap.schwartzSeminormFamily_apply] at hsmall
    have hpt := (f i - f j).le_seminorm ℝ a b x
    change ‖x‖ ^ a * ‖iteratedFDeriv ℝ b ((f i : E → ℂ) - (f j : E → ℂ)) x‖ ≤ _ at hpt
    rw [iteratedFDeriv_sub_apply ((f i).contDiffAt b) ((f j).contDiffAt b)] at hpt
    exact hpt.trans_lt hsmall
  have hpt (b : ℕ) (x : E) : CauchySeq (fun i => iteratedFDeriv ℝ b (f i) x) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hC 0 b ε hε
    exact ⟨N, fun i hi j hj => by simpa only [dist_eq_norm, pow_zero, one_mul] using hN i j hi hj x⟩
  choose g hg using fun b x => cauchySeq_tendsto_of_complete (hpt b x)
  have hbound (a b : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ i, N ≤ i → ∀ x : E,
        ‖x‖ ^ a * ‖iteratedFDeriv ℝ b (f i) x - g b x‖ ≤ ε := by
    obtain ⟨N, hN⟩ := hC a b ε hε
    refine ⟨N, fun i hi x => ?_⟩
    apply le_of_tendsto (((tendsto_const_nhds.sub (hg b x)).norm).const_mul (‖x‖ ^ a))
    exact eventually_atTop.mpr ⟨N, fun j hj => (hN i j hi hj x).le⟩
  have huni (b : ℕ) : TendstoUniformly (fun i => iteratedFDeriv ℝ b (f i)) (g b) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hbound 0 b (ε / 2) (by positivity)
    refine eventually_atTop.mpr ⟨N, fun i hi x => ?_⟩
    rw [dist_comm, dist_eq_norm]
    simpa only [pow_zero, one_mul] using (hN i hi x).trans_lt (half_lt_self hε)
  let curry (b : ℕ) := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (b + 1) => E) ℂ
  have hdg (b : ℕ) (x : E) : HasFDerivAt (g b) (curry b (g (b + 1) x)) x := by
    have hu : TendstoUniformly
        (fun i x => curry b (iteratedFDeriv ℝ (b + 1) (f i) x))
        (fun x => curry b (g (b + 1) x)) atTop :=
      (curry b).isometry.uniformContinuous.comp_tendstoUniformly (huni (b + 1))
    apply hasFDerivAt_of_tendstoUniformly hu _ (hg b) x
    intro i y
    have D := ((f i).smooth ⊤).differentiable_iteratedFDeriv
      (show (b : WithTop ℕ∞) < (⊤ : ℕ∞) from by exact WithTop.coe_lt_coe.mpr (by simp))
    simpa only [fderiv_iteratedFDeriv, Function.comp_apply] using (D y).hasFDerivAt
  let ev := continuousMultilinearCurryFin0 ℝ E ℂ
  let g₀ : E → ℂ := fun x => ev (g 0 x)
  have heq (b : ℕ) : iteratedFDeriv ℝ b g₀ = g b := by
    induction b with
    | zero =>
      rw [iteratedFDeriv_zero_eq_comp]
      funext x
      exact ev.symm_apply_apply _
    | succ b ih =>
      rw [iteratedFDeriv_succ_eq_comp_left, ih]
      funext x
      exact congrArg (curry b).symm (hdg b x).fderiv |>.trans ((curry b).symm_apply_apply _)
  have hsmooth : ContDiff ℝ ∞ g₀ := by
    apply contDiff_of_differentiable_iteratedFDeriv
    intro b _
    rw [heq]
    exact fun x => (hdg b x).differentiableAt
  let F : SchwartzMap E ℂ := ⟨g₀, hsmooth, fun a b => by
    obtain ⟨N, hN⟩ := hbound a b 1 zero_lt_one
    refine ⟨(SchwartzMap.seminorm ℝ a b) (f N) + 1, fun x => ?_⟩
    rw [heq]
    have hnorm : ‖g b x‖ ≤ ‖iteratedFDeriv ℝ b (f N) x‖ +
        ‖iteratedFDeriv ℝ b (f N) x - g b x‖ := by
      exact norm_le_insert (iteratedFDeriv ℝ b (f N) x) (g b x)
    calc
      _ ≤ ‖x‖ ^ a * (‖iteratedFDeriv ℝ b (f N) x‖ +
          ‖iteratedFDeriv ℝ b (f N) x - g b x‖) := by gcongr
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add ((f N).le_seminorm ℝ a b x) (hN N le_rfl x)⟩
  refine ⟨F, ((schwartz_withSeminorms ℝ E ℂ).tendsto_nhds_atTop _ _).mpr ?_⟩
  intro ⟨a, b⟩ ε hε
  obtain ⟨N, hN⟩ := hbound a b (ε / 2) (by positivity)
  refine ⟨N, fun i hi => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  change ‖x‖ ^ a * ‖iteratedFDeriv ℝ b ((f i : E → ℂ) - (F : E → ℂ)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((f i).contDiffAt b) (F.contDiffAt b)]
  change ‖x‖ ^ a * ‖iteratedFDeriv ℝ b (f i) x - iteratedFDeriv ℝ b g₀ x‖ ≤ _
  rw [heq]
  exact hN i hi x

theorem baireSchwartz : BaireSpace (SchwartzMap E ℂ) := by
  have : IsCountablyGenerated (𝓤 (SchwartzMap E ℂ)) := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  have := completeSchwartz (E := E)
  infer_instance

end FirstMO395060

open scoped ENNReal Topology
open Filter MeasureTheory Set

namespace FirstMO395060

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restriction of a space-time test function to a fixed time. -/
noncomputable def timeSlice (t : ℝ) :
    SchwartzMap (ℝ × E) ℂ →L[ℂ] SchwartzMap E ℂ :=
  SchwartzMap.compCLM ℂ (g := fun x => (t, x))
    (by
      have h := (ContinuousLinearMap.inr ℝ ℝ E).hasTemperateGrowth
      convert (Function.HasTemperateGrowth.const (E := E) (t, (0 : E))).add h using 1
      funext x
      change (t, x) = (t, 0) + (0, x)
      simp)
    ⟨1, 1, fun x => by
      simpa using (norm_snd_le (t, x)).trans (le_add_of_nonneg_left zero_le_one)⟩

@[simp] theorem timeSlice_apply (t : ℝ) (Φ : SchwartzMap (ℝ × E) ℂ) (x : E) :
    timeSlice t Φ x = Φ (t, x) := rfl

theorem unique_slice (t : ℝ) (Φ : SchwartzMap (ℝ × E) ℂ) (ψ : SchwartzMap E ℂ)
    (h : ∀ x, ψ x = Φ (t, x)) : ψ = timeSlice t Φ := by
  ext x
  exact h x

variable {X A : Type*} [TopologicalSpace X] [SequentialSpace X]
  [MeasurableSpace A] {μ : Measure A}

/-- The fixed-test L¹ bound is a closed condition on the spatial test. -/
theorem isClosed_norm_sublevel (ev : A → X → ℂ)
    (hc : ∀ t, Continuous (ev t))
    (hm : ∀ ψ, AEStronglyMeasurable (fun t => ev t ψ) μ)
    (C : ℝ≥0∞) :
    IsClosed {ψ | (∫⁻ t, ‖ev t ψ‖ₑ ∂μ) ≤ C} := by
  apply IsSeqClosed.isClosed
  intro u ψ hu hlim
  change (∫⁻ t, ‖ev t ψ‖ₑ ∂μ) ≤ C
  have hpt (t : A) : Tendsto (fun j => ‖ev t (u j)‖ₑ) atTop (𝓝 ‖ev t ψ‖ₑ) :=
    ((hc t).continuousAt.tendsto.comp hlim).enorm
  calc
    (∫⁻ t, ‖ev t ψ‖ₑ ∂μ) = ∫⁻ t, liminf (fun j => ‖ev t (u j)‖ₑ) atTop ∂μ := by
      apply lintegral_congr
      intro t
      exact (hpt t).liminf_eq.symm
    _ ≤ liminf (fun j => ∫⁻ t, ‖ev t (u j)‖ₑ ∂μ) atTop :=
      lintegral_liminf_le' (fun j => (hm (u j)).aemeasurable.enorm)
    _ ≤ C := by
      rw [liminf_eq_iSup_iInf_of_nat]
      exact iSup_le (fun j => (iInf₂_le j le_rfl).trans (hu j))

variable [AddCommGroup X] [Module ℂ X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]

noncomputable def evalL1 (ev : A → X →L[ℂ] ℂ)
    (hi : ∀ ψ, Integrable (fun t => ev t ψ) μ) : X →ₗ[ℂ] (A →₁[μ] ℂ) where
  toFun ψ := (hi ψ).toL1 _
  map_add' a b := by
    convert Integrable.toL1_add _ _ (hi a) (hi b) using 2
    exact funext fun t => (ev t).map_add a b
  map_smul' c a := by
    change (hi (c • a)).toL1 _ = c • (hi a).toL1 _
    convert Integrable.toL1_smul _ (hi a) c using 2
    exact funext fun t => (ev t).map_smul c a

theorem continuous_evalL1 [BaireSpace X] (ev : A → X →L[ℂ] ℂ)
    (hi : ∀ ψ, Integrable (fun t => ev t ψ) μ) :
    Continuous (evalL1 ev hi) := by
  let p := (normSeminorm ℂ (A →₁[μ] ℂ)).comp (evalL1 ev hi)
  let sets : ℕ → Set X := fun n => {ψ | (∫⁻ t, ‖ev t ψ‖ₑ ∂μ) ≤ n}
  have hclosed (n : ℕ) : IsClosed (sets n) :=
    isClosed_norm_sublevel (fun t => ev t) (fun t => (ev t).continuous)
      (fun ψ => (hi ψ).aestronglyMeasurable) n
  have hcover : ⋃ n, sets n = univ := by
    refine eq_univ_of_forall fun ψ => mem_iUnion.mpr ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hi ψ).hasFiniteIntegral.ne
    exact ⟨n, hn.le⟩
  obtain ⟨n, x, hx⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have hbound {y : X} (hy : y ∈ sets n) : ‖evalL1 ev hi y‖ ≤ (n : ℝ) := by
    change (∫⁻ t, ‖ev t y‖ₑ ∂μ) ≤ ↑n at hy
    change ‖(hi y).toL1 _‖ ≤ _
    rw [Integrable.norm_toL1_eq_lintegral_enorm]
    simpa using ENNReal.toReal_mono (by simp : (n : ℝ≥0∞) ≠ ⊤) hy
  have hn : p.closedBall 0 (2 * (n : ℝ)) ∈ 𝓝 0 := by
    have hnear : ∀ᶠ y : X in 𝓝 0, x + y ∈ interior (sets n) :=
      (continuous_const.add continuous_id).tendsto' 0 x (add_zero x)
        (isOpen_interior.mem_nhds hx)
    filter_upwards [hnear] with y hy
    change p (y - 0) ≤ _
    rw [sub_zero]
    change ‖evalL1 ev hi y‖ ≤ _
    have heq : evalL1 ev hi y = evalL1 ev hi (x + y) - evalL1 ev hi x := by
      rw [map_add]
      abel
    rw [heq]
    calc
      ‖evalL1 ev hi (x + y) - evalL1 ev hi x‖
        ≤ ‖evalL1 ev hi (x + y)‖ + ‖evalL1 ev hi x‖ := norm_sub_le _ _
      _ ≤ 2 * (n : ℝ) := by linarith [hbound (interior_subset hy), hbound (interior_subset hx)]
  apply continuous_of_continuousAt_zero (evalL1 ev hi)
  change Tendsto (evalL1 ev hi) (𝓝 0) (𝓝 (evalL1 ev hi 0))
  rw [map_zero, tendsto_zero_iff_norm_tendsto_zero]
  exact (Seminorm.continuous' hn).tendsto' 0 0 (map_zero p)

end FirstMO395060

open Function

namespace FirstMO395060

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem timeSlice_iteratedFDeriv (t : ℝ) (Φ : SchwartzMap (ℝ × E) ℂ) (b : ℕ) (x : E) :
    iteratedFDeriv ℝ b (timeSlice t Φ) x =
      (iteratedFDeriv ℝ b Φ (t, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  let Φt := fun z : ℝ × E => Φ ((t, 0) + z)
  have ha : ContDiff ℝ b (fun z : ℝ × E => (t, 0) + z) := by fun_prop
  have hΦt : ContDiff ℝ b Φt := (Φ.smooth b).comp ha
  have h : (timeSlice t Φ : E → ℂ) = Φt ∘ ContinuousLinearMap.inr ℝ ℝ E := by
    ext y
    change Φ (t, y) = Φ ((t, 0) + (0, y))
    simp
  rw [h, (ContinuousLinearMap.inr ℝ ℝ E).iteratedFDeriv_comp_right hΦt x le_rfl]
  unfold Φt
  rw [iteratedFDeriv_comp_add_left]
  change (iteratedFDeriv ℝ b Φ ((t, 0) + (0, x))).compContinuousLinearMap _ = _
  simp

theorem timeSlice_seminorm_bound (t : ℝ) (Φ : SchwartzMap (ℝ × E) ℂ) (a b : ℕ) :
    SchwartzMap.seminorm ℂ a b (timeSlice t Φ) ≤ SchwartzMap.seminorm ℂ a b Φ := by
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  have hn : ‖ContinuousLinearMap.inr ℝ ℝ E‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
    simp
  rw [timeSlice_iteratedFDeriv]
  have hnorm := (iteratedFDeriv ℝ b Φ (t, x)).norm_compContinuousLinearMap_le
    (fun _ => ContinuousLinearMap.inr ℝ ℝ E)
  calc
    _ ≤ ‖x‖ ^ a * ‖iteratedFDeriv ℝ b Φ (t, x)‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply hnorm.trans
      calc
        _ ≤ ‖iteratedFDeriv ℝ b Φ (t, x)‖ * ∏ _ : Fin b, (1 : ℝ) := by
          gcongr
        _ = _ := by simp
    _ ≤ ‖(t, x)‖ ^ a * ‖iteratedFDeriv ℝ b Φ (t, x)‖ := by
      gcongr
      exact norm_snd_le (t, x)
    _ ≤ _ := Φ.le_seminorm ℂ a b (t, x)

end FirstMO395060

open Filter Set
open scoped Topology

namespace FirstMO395060

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem timeSlice_sub_bound (Φ : SchwartzMap (ℝ × E) ℂ) (a b : ℕ) (s t : ℝ) :
    SchwartzMap.seminorm ℂ a b (timeSlice s Φ - timeSlice t Φ) ≤
      SchwartzMap.seminorm ℂ a (b + 1) Φ * ‖s - t‖ := by
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := ℂ) (fun _ : Fin b => ContinuousLinearMap.inr ℝ ℝ E)
  have hP : ‖P‖ ≤ 1 := by
    have hn : ‖ContinuousLinearMap.inr ℝ ℝ E‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
      simp
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le ℂ _).trans ?_
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hn)
  let B (u : ℝ) := ‖x‖ ^ a • iteratedFDeriv ℝ b Φ (u, x)
  let D (u : ℝ) := ‖x‖ ^ a • fderiv ℝ (iteratedFDeriv ℝ b Φ) (u, x) (1, 0)
  have hd (u : ℝ) : HasDerivAt B (D u) u := by
    have hpair : HasDerivAt (fun z : ℝ => (z, x)) (1, 0) u :=
      (hasDerivAt_id u).prodMk (hasDerivAt_const u x)
    have hdiff := (Φ.smooth (b + 1)).differentiable_iteratedFDeriv
      (m := b) (by exact_mod_cast Nat.lt_succ_self b)
    exact (((hdiff (u, x)).hasFDerivAt.comp_hasDerivAt u hpair).const_smul (‖x‖ ^ a))
  have hb (u : ℝ) : ‖D u‖ ≤ SchwartzMap.seminorm ℂ a (b + 1) Φ := by
    dsimp only [D]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hd1 := (fderiv ℝ (iteratedFDeriv ℝ b Φ) (u, x)).le_opNorm ((1 : ℝ), (0 : E))
    simp only [Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one, mul_one,
      norm_fderiv_iteratedFDeriv] at hd1
    calc
      _ ≤ ‖x‖ ^ a * ‖iteratedFDeriv ℝ (b + 1) Φ (u, x)‖ :=
        mul_le_mul_of_nonneg_left hd1 (by positivity)
      _ ≤ ‖(u, x)‖ ^ a * ‖iteratedFDeriv ℝ (b + 1) Φ (u, x)‖ := by
        gcongr
        exact norm_snd_le (u, x)
      _ ≤ _ := Φ.le_seminorm ℂ a (b + 1) (u, x)
  have hdiff := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hd u).hasDerivWithinAt) (fun u _ => hb u)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ t) (mem_univ s)
  change ‖x‖ ^ a * ‖iteratedFDeriv ℝ b
      ((timeSlice s Φ : E → ℂ) - (timeSlice t Φ : E → ℂ)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((timeSlice s Φ).contDiffAt b) ((timeSlice t Φ).contDiffAt b),
    timeSlice_iteratedFDeriv, timeSlice_iteratedFDeriv]
  change ‖x‖ ^ a * ‖P (iteratedFDeriv ℝ b Φ (s, x)) - P (iteratedFDeriv ℝ b Φ (t, x))‖ ≤ _
  rw [← P.map_sub, ← Real.norm_of_nonneg (r := ‖x‖ ^ a) (by positivity), ← norm_smul,
    ← P.map_smul, smul_sub]
  change ‖P (B s - B t)‖ ≤ _
  exact ((P.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hP (norm_nonneg _))).trans hdiff

theorem continuous_timeSlice (Φ : SchwartzMap (ℝ × E) ℂ) :
    Continuous (fun s => timeSlice s Φ) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).mpr
  intro ⟨a, b⟩ ε hε
  have ht : Tendsto (fun s : ℝ => (SchwartzMap.seminorm ℂ a (b + 1) Φ) * ‖s - t‖)
      (𝓝 t) (𝓝 0) := by
    exact (continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto' t 0 (by simp)
  filter_upwards [ht.eventually_lt_const hε] with s hs
  exact (timeSlice_sub_bound Φ a b s t).trans_lt hs

end FirstMO395060

open Filter MeasureTheory Set
open scoped Topology

namespace FirstMO395060

variable {A X : Type*} [MeasurableSpace A] [TopologicalSpace X] [Nonempty X]
  {μ : Measure A}

/-- Weak measurability suffices to evaluate at a strongly measurable test. -/
theorem aestronglyMeasurable_weakEval
    (ev : A → X → ℂ) (hcont : ∀ t, Continuous (ev t))
    (hweak : ∀ x, AEStronglyMeasurable (fun t => ev t x) μ)
    {v : A → X} (hv : StronglyMeasurable v) :
    AEStronglyMeasurable (fun t => ev t (v t)) μ := by
  classical
  induction v, hv using StronglyMeasurable.induction' with
  | const c => exact hweak c
  | @pcw v w s hv hw hs hv' hw' =>
    convert AEStronglyMeasurable.piecewise hs
      (hv'.mono_measure Measure.restrict_le_self) (hw'.mono_measure Measure.restrict_le_self) using 1
    funext t
    by_cases ht : t ∈ s <;> simp [ht]
  | lim hseq hv hmeas htend =>
    exact aestronglyMeasurable_of_tendsto_ae atTop hmeas
      (Eventually.of_forall fun t => (hcont t).continuousAt.tendsto.comp (htend t))

end FirstMO395060

open MeasureTheory Set

namespace FirstMO395060

variable {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace A] {μ : Measure A}

/-- A continuous family of evaluations, each test integrable, induces a continuous integral. -/
noncomputable def integratedEval (ev : A → SchwartzMap E ℂ →L[ℂ] ℂ)
    (hi : ∀ Φ, Integrable (fun t => ev t Φ) μ) : SchwartzMap E ℂ →L[ℂ] ℂ := by
  have := baireSchwartz (E := E)
  let L : SchwartzMap E ℂ →L[ℂ] (A →₁[μ] ℂ) :=
    ⟨evalL1 ev hi, continuous_evalL1 ev hi⟩
  exact (L1.integralCLM' ℂ).comp L

theorem integratedEval_apply (ev : A → SchwartzMap E ℂ →L[ℂ] ℂ)
    (hi : ∀ Φ, Integrable (fun t => ev t Φ) μ) (Φ : SchwartzMap E ℂ) :
    integratedEval ev hi Φ = ∫ t, ev t Φ ∂μ := by
  change L1.integralCLM' ℂ ((hi Φ).toL1 (fun t => ev t Φ)) = _
  rw [MeasureTheory.integral_eq _ (hi Φ), L1.integral_eq' ℂ]

theorem diagonal_integral_iff (T : ℝ) (f : ℝ → SchwartzMap E ℂ →L[ℂ] ℂ) :
    (∃ Λ : SchwartzMap (ℝ × E) ℂ →L[ℂ] ℂ,
      ∀ Φ : SchwartzMap (ℝ × E) ℂ, ∃ slice : ℝ → SchwartzMap E ℂ,
        (∀ t x, slice t x = Φ (t, x)) ∧
        IntegrableOn (fun t => f t (slice t)) (Icc 0 T) ∧
        Λ Φ = ∫ t in Icc 0 T, f t (slice t)) ↔
    ∀ Φ : SchwartzMap (ℝ × E) ℂ,
      IntegrableOn (fun t => f t (timeSlice t Φ)) (Icc 0 T) := by
  constructor
  · rintro ⟨Λ, hΛ⟩ Φ
    obtain ⟨slice, hs, hI, _⟩ := hΛ Φ
    have he : slice = fun t => timeSlice t Φ := funext fun t => unique_slice t Φ (slice t) (hs t)
    rwa [he] at hI
  · intro hI
    let ev (t : ℝ) := (f t).comp (timeSlice t)
    exact ⟨integratedEval ev hI, fun Φ =>
      ⟨fun t => timeSlice t Φ, fun t x => timeSlice_apply t Φ x, hI Φ, integratedEval_apply ev hI Φ⟩⟩

end FirstMO395060

open Filter MeasureTheory Set
open scoped ENNReal

namespace FirstMO395060

variable {X : Type*} [TopologicalSpace X] [SequentialSpace X] [BaireSpace X]
  [AddCommGroup X] [Module ℂ X] [IsTopologicalAddGroup X] [ContinuousSMul ℂ X]

theorem integrable_eval_product (T : ℝ) (f : ℝ → X →L[ℂ] ℂ)
    (hi : ∀ v, IntegrableOn (fun t => f t v) (Icc 0 T))
    (w : ℝ → X) (hw : Continuous w) (hm : StronglyMeasurable w) :
    Integrable (fun ts : ℝ × ℝ => f ts.1 (w ts.2))
      ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc 0 T))) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have hprod : AEStronglyMeasurable (fun ts : ℝ × ℝ => f ts.1 (w ts.2)) (μ.prod μ) :=
    aestronglyMeasurable_weakEval (fun ts : ℝ × ℝ => f ts.1) (fun ts => (f ts.1).continuous)
      (fun v => (hi v).aestronglyMeasurable.comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)))
      (hm.comp_measurable measurable_snd)
  have hcont : Continuous (fun s => ‖evalL1 f hi (w s)‖) :=
    ((continuous_evalL1 f hi).comp hw).norm
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hcont.continuousOn
    (f := fun s => ‖evalL1 f hi (w s)‖) (K := Icc 0 T)
  refine ⟨hprod, ?_⟩
  change (∫⁻ ts : ℝ × ℝ, ‖f ts.1 (w ts.2)‖ₑ ∂μ.prod μ) < ⊤
  rw [lintegral_prod_symm _ hprod.aemeasurable.enorm]
  have hbound : ∀ᵐ s ∂μ, (∫⁻ t, ‖f t (w s)‖ₑ ∂μ) ≤ ENNReal.ofReal C := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc : MeasurableSet (Icc 0 T))]
      with s hs
    rw [← (hi (w s)).enorm_toL1, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem _ hs))
  exact (lintegral_mono_ae hbound).trans_lt (by
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ univ))

theorem integrable_eval_path_of_bound (T : ℝ) (f : ℝ → X →L[ℂ] ℂ)
    (hi : ∀ v, IntegrableOn (fun t => f t v) (Icc 0 T))
    (v w : ℝ → X) (hv : StronglyMeasurable v) (hw : Continuous w) (hm : StronglyMeasurable w)
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      ‖f t (v t)‖ ≤ ‖f t (v 0)‖ + ∫ s in Icc 0 T, ‖f t (w s)‖) :
    IntegrableOn (fun t => f t (v t)) (Icc 0 T) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have hp := integrable_eval_product T f hi w hw hm
  have hdom : Integrable (fun t => ‖f t (v 0)‖ + ∫ s, ‖f t (w s)‖ ∂μ) μ :=
    (hi (v 0)).norm.add hp.integral_norm_prod_left
  exact hdom.mono'
    (aestronglyMeasurable_weakEval (fun t => f t) (fun t => (f t).continuous)
      (fun u => (hi u).aestronglyMeasurable) hv) hb

end FirstMO395060

open Filter Set
open scoped Topology Uniformity

namespace FirstMO395060

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exists_schwartz_punctured_limit (q : ℝ → SchwartzMap E ℂ)
    (hc : ∀ a b : ℕ, ∃ C : ℝ, ∀ u v : ℝ, u ≠ 0 → v ≠ 0 →
      SchwartzMap.seminorm ℂ a b (q u - q v) ≤ C * (‖u‖ + ‖v‖)) :
    ∃ L, Tendsto q (𝓝[≠] 0) (𝓝 L) := by
  have := completeSchwartz (E := E)
  apply cauchy_map_iff_exists_tendsto.mp
  apply cauchy_map_iff'.mpr
  rw [uniformity_eq_comap_nhds_zero, tendsto_comap_iff]
  apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).mpr
  intro ⟨a, b⟩ ε hε
  obtain ⟨C, hC⟩ := hc a b
  let l : Filter ℝ := 𝓝[≠] 0
  have hu : ∀ᶠ u in l, u ≠ 0 := by
    filter_upwards [(self_mem_nhdsWithin : ({0} : Set ℝ)ᶜ ∈ l)] with u hu
    simpa only [mem_compl_iff, mem_singleton_iff] using hu
  have hn : Tendsto (fun p : ℝ × ℝ => C * (‖p.2‖ + ‖p.1‖)) (l ×ˢ l) (𝓝 0) := by
    have hf : Tendsto Prod.fst (l ×ˢ l) (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
    have hs : Tendsto Prod.snd (l ×ˢ l) (𝓝 0) := tendsto_snd.mono_right nhdsWithin_le_nhds
    simpa only [norm_zero, add_zero, mul_zero] using (hs.norm.add hf.norm).const_mul C
  filter_upwards [tendsto_snd.eventually hu, tendsto_fst.eventually hu, hn.eventually_lt_const hε]
    with p h2 h1 hp
  simpa only [Function.comp_apply, sub_zero, SchwartzMap.schwartzSeminormFamily_apply] using
    (hC p.2 p.1 h2 h1).trans_lt hp

end FirstMO395060

open Set

namespace FirstMO395060

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem differenceQuotient_sub_deriv_bound (B D : ℝ → F)
    (hd : ∀ u, HasDerivAt B (D u) u) {C : ℝ}
    (hD : ∀ u v, ‖D u - D v‖ ≤ C * ‖u - v‖)
    (t h : ℝ) (hh : h ≠ 0) :
    ‖h⁻¹ • (B (t + h) - B t) - D t‖ ≤ C * ‖h‖ := by
  let R := fun u => B u - (u - t) • D t
  have hR (u : ℝ) : HasDerivAt R (D u - D t) u := by
    change HasDerivAt (B - fun y => (id y - t) • D t) (D u - D t) u
    simpa only [one_smul] using (hd u).sub (((hasDerivAt_id u).sub_const t).smul_const (D t))
  have hb (u : ℝ) (hu : u ∈ uIcc t (t + h)) : ‖D u - D t‖ ≤ C * ‖h‖ := by
    have hC : 0 ≤ C := by
      simpa only [sub_zero, norm_one, mul_one] using (norm_nonneg _).trans (hD 1 0)
    apply (hD u t).trans
    apply mul_le_mul_of_nonneg_left _ hC
    simpa only [Real.norm_eq_abs, add_sub_cancel_left] using abs_sub_left_of_mem_uIcc hu
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hR u).hasDerivWithinAt) hb
    (convex_uIcc t (t + h)) left_mem_uIcc right_mem_uIcc
  have h2 : ‖B (t + h) - B t - h • D t‖ ≤ (C * ‖h‖) * ‖h‖ := by
    dsimp [R] at h1
    rw [add_sub_cancel_left, sub_self, zero_smul, sub_zero] at h1
    simpa only [sub_right_comm, Real.norm_eq_abs] using h1
  have heq : h⁻¹ • (B (t + h) - B t) - D t =
      h⁻¹ • (B (t + h) - B t - h • D t) := by
    rw [smul_sub h⁻¹ (B (t + h) - B t) (h • D t), ← mul_smul, inv_mul_cancel₀ hh, one_smul]
  rw [heq, norm_smul, norm_inv]
  calc
    _ ≤ ‖h‖⁻¹ * ((C * ‖h‖) * ‖h‖) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = C * ‖h‖ := by rw [← mul_assoc, mul_comm ‖h‖⁻¹ (C * ‖h‖), mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hh), mul_one]

end FirstMO395060

open Set

namespace FirstMO395060

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def weightedJet (Φ : SchwartzMap (ℝ × E) ℂ) (a b : ℕ) (x : E) (u : ℝ) :=
  ‖x‖ ^ a • iteratedFDeriv ℝ b Φ (u, x)

noncomputable def weightedJetD (Φ : SchwartzMap (ℝ × E) ℂ) (a b : ℕ) (x : E) (u : ℝ) :=
  ‖x‖ ^ a • fderiv ℝ (iteratedFDeriv ℝ b Φ) (u, x) (1, 0)

theorem hasDerivAt_weightedJet (Φ : SchwartzMap (ℝ × E) ℂ) (a b : ℕ) (x : E) (u : ℝ) :
    HasDerivAt (weightedJet Φ a b x) (weightedJetD Φ a b x u) u := by
  have hpair : HasDerivAt (fun z : ℝ => (z, x)) (1, 0) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u x)
  have hdiff := (Φ.smooth (b + 1)).differentiable_iteratedFDeriv
    (m := b) (by exact_mod_cast Nat.lt_succ_self b)
  exact (((hdiff (u, x)).hasFDerivAt.comp_hasDerivAt u hpair).const_smul (‖x‖ ^ a))

theorem norm_weightedJetD_le (Φ : SchwartzMap (ℝ × E) ℂ) (a b : ℕ) (x : E) (u : ℝ) :
    ‖weightedJetD Φ a b x u‖ ≤ SchwartzMap.seminorm ℂ a (b + 1) Φ := by
  dsimp only [weightedJetD]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hd1 := (fderiv ℝ (iteratedFDeriv ℝ b Φ) (u, x)).le_opNorm ((1 : ℝ), (0 : E))
  simp only [Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one, mul_one,
    norm_fderiv_iteratedFDeriv] at hd1
  calc
    _ ≤ ‖x‖ ^ a * ‖iteratedFDeriv ℝ (b + 1) Φ (u, x)‖ :=
      mul_le_mul_of_nonneg_left hd1 (by positivity)
    _ ≤ ‖(u, x)‖ ^ a * ‖iteratedFDeriv ℝ (b + 1) Φ (u, x)‖ := by
      gcongr
      exact norm_snd_le (u, x)
    _ ≤ _ := Φ.le_seminorm ℂ a (b + 1) (u, x)

theorem norm_weightedJet_sub_le (Φ : SchwartzMap (ℝ × E) ℂ) (a b : ℕ) (x : E) (s t : ℝ) :
    ‖weightedJet Φ a b x s - weightedJet Φ a b x t‖ ≤
      SchwartzMap.seminorm ℂ a (b + 1) Φ * ‖s - t‖ :=
  Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (hasDerivAt_weightedJet Φ a b x u).hasDerivWithinAt)
    (fun u _ => norm_weightedJetD_le Φ a b x u)
    (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ t) (mem_univ s)

theorem norm_weightedJetD_sub_le (Φ : SchwartzMap (ℝ × E) ℂ) (a b : ℕ) (x : E) (s t : ℝ) :
    ‖weightedJetD Φ a b x s - weightedJetD Φ a b x t‖ ≤
      SchwartzMap.seminorm ℂ a (b + 2) Φ * ‖s - t‖ := by
  let curry := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (b + 1) => ℝ × E) ℂ
  let unitTime : ℝ × E := (1, 0)
  have he (u : ℝ) :
      weightedJetD Φ a b x u = (curry (weightedJet Φ a (b + 1) x u)) unitTime := by
    simp [weightedJetD, weightedJet, fderiv_iteratedFDeriv, curry, unitTime]
  rw [he, he, ← sub_apply]
  change ‖(curry.toLinearEquiv (weightedJet Φ a (b + 1) x s) -
    curry.toLinearEquiv (weightedJet Φ a (b + 1) x t)) unitTime‖ ≤ _
  have hsub :
      curry (weightedJet Φ a (b + 1) x s - weightedJet Φ a (b + 1) x t) =
        curry.toLinearEquiv (weightedJet Φ a (b + 1) x s) -
          curry.toLinearEquiv (weightedJet Φ a (b + 1) x t) :=
    curry.toLinearEquiv.map_sub _ _
  rw [← hsub]
  calc
    _ ≤ ‖curry (weightedJet Φ a (b + 1) x s - weightedJet Φ a (b + 1) x t)‖ * ‖unitTime‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ _ := by
      rw [curry.norm_map]
      simpa [unitTime] using norm_weightedJet_sub_le Φ a (b + 1) x s t

end FirstMO395060

open Filter
open scoped Topology

namespace FirstMO395060

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def timeQuotient (Φ : SchwartzMap (ℝ × E) ℂ) (t h : ℝ) : SchwartzMap E ℂ :=
  h⁻¹ • (timeSlice (t + h) Φ - timeSlice t Φ)

noncomputable def timePartial (Φ : SchwartzMap (ℝ × E) ℂ) : SchwartzMap (ℝ × E) ℂ :=
  SchwartzMap.evalCLM ℝ (ℝ × E) ℂ (1, 0) (SchwartzMap.fderivCLM ℝ (ℝ × E) ℂ Φ)

theorem timeQuotient_sub_bound (Φ : SchwartzMap (ℝ × E) ℂ) (t : ℝ)
    (a b : ℕ) (u v : ℝ) (hu : u ≠ 0) (hv : v ≠ 0) :
    SchwartzMap.seminorm ℂ a b (timeQuotient Φ t u - timeQuotient Φ t v) ≤
      SchwartzMap.seminorm ℂ a (b + 2) Φ * (‖u‖ + ‖v‖) := by
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  let P := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := ℂ) (fun _ : Fin b => ContinuousLinearMap.inr ℝ ℝ E)
  have hP : ‖P‖ ≤ 1 := by
    have hn : ‖ContinuousLinearMap.inr ℝ ℝ E‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => ?_)
      simp
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMapL_le ℂ _).trans ?_
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hn)
  let B := weightedJet Φ a b x
  let D := weightedJetD Φ a b x
  let Q (h : ℝ) := h⁻¹ • (B (t + h) - B t)
  have hJ (h : ℝ) :
      ‖x‖ ^ a • iteratedFDeriv ℝ b (timeQuotient Φ t h) x = P (Q h) := by
    let Sh := timeSlice (t + h) Φ
    let S := timeSlice t Φ
    change ‖x‖ ^ a • iteratedFDeriv ℝ b (h⁻¹ • ((Sh : E → ℂ) - (S : E → ℂ))) x = _
    have H : ContDiffAt ℝ b ((Sh : E → ℂ) - (S : E → ℂ)) x :=
      (Sh.contDiffAt b).sub (S.contDiffAt b)
    rw [iteratedFDeriv_const_smul_apply (a := h⁻¹) H,
      iteratedFDeriv_sub_apply (Sh.contDiffAt b) (S.contDiffAt b)]
    change _ • (_ • (_ - _)) = _
    unfold Sh S
    rw [timeSlice_iteratedFDeriv, timeSlice_iteratedFDeriv]
    change ‖x‖ ^ a • (h⁻¹ •
      (P (iteratedFDeriv ℝ b Φ (t + h, x)) - P (iteratedFDeriv ℝ b Φ (t, x)))) = _
    simp only [Q, B, weightedJet, ← P.map_sub, ← P.map_smul, ← smul_sub]
    rw [smul_comm (‖x‖ ^ a) h⁻¹]
  have hq (h : ℝ) (hh : h ≠ 0) : ‖Q h - D t‖ ≤ SchwartzMap.seminorm ℂ a (b + 2) Φ * ‖h‖ :=
    differenceQuotient_sub_deriv_bound B D (hasDerivAt_weightedJet Φ a b x)
      (norm_weightedJetD_sub_le Φ a b x) t h hh
  change ‖x‖ ^ a * ‖iteratedFDeriv ℝ b
      ((timeQuotient Φ t u : E → ℂ) - (timeQuotient Φ t v : E → ℂ)) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply ((timeQuotient Φ t u).contDiffAt b) ((timeQuotient Φ t v).contDiffAt b),
    ← Real.norm_of_nonneg (r := ‖x‖ ^ a) (by positivity), ← norm_smul,
    smul_sub, hJ, hJ, ← P.map_sub]
  calc
    _ ≤ ‖Q u - Q v‖ := (P.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hP (norm_nonneg _))
    _ ≤ ‖Q u - D t‖ + ‖Q v - D t‖ := by
      have he : Q u - D t - (Q v - D t) = Q u - Q v := by abel
      simpa only [he] using norm_sub_le (Q u - D t) (Q v - D t)
    _ ≤ _ := by rw [mul_add]; exact add_le_add (hq u hu) (hq v hv)

set_option maxHeartbeats 800000 in
theorem timeQuotient_tendsto (Φ : SchwartzMap (ℝ × E) ℂ) (t : ℝ) :
    Tendsto (timeQuotient Φ t) (𝓝[≠] 0) (𝓝 (timeSlice t (timePartial Φ))) := by
  obtain ⟨L, hL⟩ := exists_schwartz_punctured_limit (timeQuotient Φ t) (fun a b =>
    ⟨SchwartzMap.seminorm ℂ a (b + 2) Φ, timeQuotient_sub_bound Φ t a b⟩)
  suffices L = timeSlice t (timePartial Φ) by rwa [← this]
  ext x
  have hcx : Continuous fun ψ : SchwartzMap E ℂ => ψ x :=
    (BoundedContinuousFunction.lipschitz_eval_const x).continuous.comp
      (SchwartzMap.toBoundedContinuousFunctionCLM ℂ E ℂ).continuous
  have h1 : Tendsto (fun h => timeQuotient Φ t h x) (𝓝[≠] 0) (𝓝 (L x)) :=
    (hcx.continuousAt (x := L)).tendsto.comp hL
  have hpair : HasDerivAt (fun u : ℝ => (u, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h2 : HasDerivAt (fun u => Φ (u, x)) (fderiv ℝ Φ (t, x) (1, 0)) t :=
    (Φ.hasFDerivAt (t, x)).comp_hasDerivAt t hpair
  have h2' : Tendsto (fun h => timeQuotient Φ t h x) (𝓝[≠] 0)
      (𝓝 (timeSlice t (timePartial Φ) x)) := by
    change Tendsto (fun h => h⁻¹ • (Φ (t + h, x) - Φ (t, x))) (𝓝[≠] 0)
      (𝓝 (fderiv ℝ Φ (t, x) (1, 0)))
    exact (hasDerivAt_iff_tendsto_slope_zero
      (𝕜 := ℝ) (f := fun u : ℝ => Φ (u, x))
      (f' := fderiv ℝ Φ (t, x) (1, 0)) (x := t)).mp h2
  exact tendsto_nhds_unique h1 h2'

theorem hasDerivAt_eval_timeSlice (Φ : SchwartzMap (ℝ × E) ℂ)
    (L : SchwartzMap E ℂ →L[ℂ] ℂ) (t : ℝ) :
    HasDerivAt (fun u => L (timeSlice u Φ)) (L (timeSlice t (timePartial Φ))) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h := (L.continuous.continuousAt (x := timeSlice t (timePartial Φ))).tendsto.comp
    (timeQuotient_tendsto Φ t)
  apply h.congr
  intro u
  change L (u⁻¹ • (timeSlice (t + u) Φ - timeSlice t Φ)) = _
  have he := (L.restrictScalars ℝ).map_smul u⁻¹ (timeSlice (t + u) Φ - timeSlice t Φ)
  change L (u⁻¹ • (timeSlice (t + u) Φ - timeSlice t Φ)) =
    u⁻¹ • L (timeSlice (t + u) Φ - timeSlice t Φ) at he
  rw [he, map_sub]

end FirstMO395060

open Filter MeasureTheory Set
open scoped Topology Uniformity

namespace FirstMO395060

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integrable_diagonal (T : ℝ) (f : ℝ → SchwartzMap E ℂ →L[ℂ] ℂ)
    (hi : ∀ v, IntegrableOn (fun t => f t v) (Icc 0 T))
    (Φ : SchwartzMap (ℝ × E) ℂ) :
    IntegrableOn (fun t => f t (timeSlice t Φ)) (Icc 0 T) := by
  have : IsCountablyGenerated (𝓤 (SchwartzMap E ℂ)) := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  have := baireSchwartz (E := E)
  let v := fun t => timeSlice t Φ
  let w := fun t => timeSlice t (timePartial Φ)
  have hvc : Continuous v := continuous_timeSlice Φ
  have hwc : Continuous w := continuous_timeSlice (timePartial Φ)
  have hvs : StronglyMeasurable v := hvc.stronglyMeasurable
  have hws : StronglyMeasurable w := hwc.stronglyMeasurable
  refine integrable_eval_path_of_bound T f hi v w hvs hwc hws ?_
  have hprod := integrable_eval_product T f hi w hwc hws
  filter_upwards [hprod.prod_right_ae, ae_restrict_mem (μ := volume)
    (measurableSet_Icc : MeasurableSet (Icc 0 T))] with t ht hI
  have hderiv (s : ℝ) : HasDerivAt (fun s => f t (v s)) (f t (w s)) s :=
    hasDerivAt_eval_timeSlice Φ (f t) s
  have hFTC : (∫ s in (0 : ℝ)..t, f t (w s)) = f t (v t) - f t (v 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hderiv s) (((f t).continuous.comp hwc).intervalIntegrable _ _)
  have hnorm : ‖∫ s in (0 : ℝ)..t, f t (w s)‖ ≤ ∫ s in Icc 0 T, ‖f t (w s)‖ := by
    rw [intervalIntegral.integral_of_le hI.1]
    apply (norm_integral_le_integral_norm _).trans
    exact setIntegral_mono_set ht.norm (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ h => ⟨h.1.le, h.2.trans hI.2⟩)
  rw [← sub_add_cancel (f t (v t)) (f t (v 0)), ← hFTC]
  exact (norm_add_le _ _).trans (by linarith)

end FirstMO395060

theorem OMA.solution : type_of% @OMA.S_mo_395060.main := by
  intro n T _ f hi
  apply (FirstMO395060.diagonal_integral_iff T f).mpr
  exact FirstMO395060.integrable_diagonal T f hi
