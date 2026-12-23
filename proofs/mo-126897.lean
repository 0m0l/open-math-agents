import OMAStatements.S_mo_126897
import Mathlib

/-! The union of the coordinate axes in real ℓ² is a complete metric hedgehog.
Stretching its nth axis by n+1 preserves connected subsets in both directions.
The stretched metric detects a different convergence behavior at the common origin. -/

namespace OMA.HedgehogProof

open Set Filter Topology
private abbrev E := lp (fun _ : ℕ => ℝ) 2
private def axes : Set E :=
  {x | ∀ i j : ℕ, i ≠ j → x i = 0 ∨ x j = 0}
private abbrev H := ↥axes

private lemma closed_axes : IsClosed axes := by
  have he (i : ℕ) : Continuous (fun x : E => x i) := (lp.lipschitzWith_one_eval 2 i).continuous
  change IsClosed {x : E | ∀ i j, ∀ _ : i ≠ j, x i = 0 ∨ x j = 0}
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
    (isClosed_eq (he i) continuous_const).union (isClosed_eq (he j) continuous_const)

private noncomputable def arm (i : ℕ) (t : ℝ) : H :=
  ⟨lp.single 2 i t, by
    intro j k hjk
    by_cases h : j = i
    · right; exact lp.single_apply_ne _ _ _ (by grind)
    · left; exact lp.single_apply_ne _ _ _ h⟩
private noncomputable def origin : H := ⟨0, fun _ _ _ => Or.inl rfl⟩
private def coord (i : ℕ) (x : H) : ℝ := x.val i
private lemma cont_coord (i : ℕ) : Continuous (coord i) :=
  (lp.lipschitzWith_one_eval 2 i).continuous.comp continuous_subtype_val
private lemma iso_arm (i : ℕ) : Isometry (arm i) := by
  intro s t
  exact lp.isometry_single (E := fun _ : ℕ => ℝ) (p := 2) i s t
@[simp] private lemma coord_arm (i : ℕ) (t : ℝ) : coord i (arm i t) = t :=
  lp.single_apply_self .. 
@[simp] private lemma arm_zero (i : ℕ) : arm i 0 = origin := Subtype.ext (lp.single_zero ..)
@[simp] private lemma coord_origin (i : ℕ) : coord i origin = 0 := rfl
private lemma recover {i : ℕ} {x : H} (hx : coord i x ≠ 0) : arm i (coord i x) = x := by
  apply Subtype.ext
  apply lp.ext
  funext j
  by_cases hj : j = i
  · subst j; exact lp.single_apply_self ..
  · rw [show (arm i (coord i x)).val j = 0 from lp.single_apply_ne _ _ _ hj]
    exact ((x.property i j (Ne.symm hj)).resolve_left hx).symm
private lemma exists_arm (x : H) : ∃ i t, x = arm i t := by
  by_cases he : ∃ i, coord i x ≠ 0
  · obtain ⟨i, hi⟩ := he; exact ⟨i, _, (recover hi).symm⟩
  · push Not at he
    refine ⟨0, 0, ?_⟩
    rw [arm_zero]
    apply Subtype.ext
    apply lp.ext
    funext j
    exact he j

private lemma spoke {S : Set H} (hs : IsPreconnected S) (h0 : origin ∈ S)
    {i : ℕ} {t : ℝ} (ht : arm i t ∈ S) : arm i '' uIcc 0 t ⊆ S := by
  rintro _ ⟨s, hs', rfl⟩
  by_cases hz : s = 0
  · simpa [hz] using h0
  have him := hs.image (coord i) (cont_coord i).continuousOn
  have h0' : (0 : ℝ) ∈ coord i '' S := ⟨_, h0, rfl⟩
  have ht' : t ∈ coord i '' S := ⟨_, ht, coord_arm ..⟩
  obtain ⟨x,hx,eq⟩ := him.ordConnected.uIcc_subset h0' ht' hs'
  rw [← eq, recover (eq.trans_ne hz)]
  exact hx

/-- Continuity along each individual axis suffices to preserve connected sets. -/
private lemma preserves {Y : Type*} [TopologicalSpace Y] (f : H → Y)
    (hf : ∀ i, Continuous (fun t => f (arm i t))) {S : Set H} (hs : IsConnected S) :
    IsConnected (f '' S) := by
  by_cases h0 : origin ∈ S
  · refine ⟨hs.nonempty.image f, isPreconnected_of_forall (f origin) ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,t,rfl⟩ := exists_arm x
    refine ⟨(fun r => f (arm i r)) '' uIcc 0 t, ?_, ?_, ?_,
      isPreconnected_uIcc.image _ (hf i).continuousOn⟩
    · rintro _ ⟨r,hr,rfl⟩
      exact ⟨_, spoke hs.isPreconnected h0 hx ⟨r,hr,rfl⟩, rfl⟩
    · exact ⟨0, left_mem_uIcc, by simp⟩
    · exact ⟨t, right_mem_uIcc, rfl⟩
  · apply hs.image
    intro x hx
    obtain ⟨i,t,rfl⟩ := exists_arm x
    have hn : coord i (arm i t) ≠ 0 := by
      rw [coord_arm]
      rintro rfl; exact h0 (by simpa using hx)
    have ev : ∀ᶠ y in 𝓝 (arm i t), coord i y ≠ 0 :=
      (isOpen_ne_fun (cont_coord i) continuous_const).mem_nhds hn
    apply ContinuousAt.continuousWithinAt
    exact ((hf i).comp (cont_coord i)).continuousAt.congr_of_eventuallyEq
      (ev.mono fun y hy => congrArg f (recover hy).symm)

private lemma origin_ball {r : ℝ} (hr : 0 < r) : IsConnected (Metric.ball origin r) := by
  refine ⟨⟨origin, Metric.mem_ball_self hr⟩, isPreconnected_of_forall origin ?_⟩
  intro x hx
  obtain ⟨i,t,rfl⟩ := exists_arm x
  have hd (s : ℝ) : dist (arm i s) origin = dist s 0 := by
    rw [← arm_zero i]; exact (iso_arm i).dist_eq _ _
  exact ⟨arm i '' Metric.ball 0 r, fun _ ⟨s,hs,he⟩ => he ▸ (hd s).le.trans_lt hs,
    ⟨0, Metric.mem_ball_self hr, arm_zero i⟩,
    ⟨t, (hd t).ge.trans_lt hx, rfl⟩, Metric.isPreconnected_ball.image _ (iso_arm i).continuous.continuousOn⟩

private lemma connected_axes : ConnectedSpace H := by
  apply connectedSpace_iff_univ.mpr
  refine ⟨⟨origin, trivial⟩, isPreconnected_of_forall origin ?_⟩
  intro x _
  obtain ⟨i,t,rfl⟩ := exists_arm x
  exact ⟨range (arm i), subset_univ _, ⟨0, arm_zero i⟩, ⟨t,rfl⟩,
    (isConnected_range (iso_arm i).continuous).isPreconnected⟩

private lemma locally_axes : LocallyConnectedSpace H := by
  apply locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr
  intro x U hU
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hU
  by_cases h : x = origin
  · subst x; exact ⟨_,hrU, Metric.isOpen_ball, Metric.mem_ball_self hr, origin_ball hr⟩
  obtain ⟨i,t,rfl⟩ := exists_arm x
  have ht : t ≠ 0 := by rintro rfl; exact h (arm_zero i)
  let δ := min r (dist t 0)
  have hδ : 0 < δ := lt_min hr (dist_pos.mpr ht)
  let V := arm i '' Metric.ball t δ
  have he : V = coord i ⁻¹' Metric.ball t δ := by
    ext y
    constructor
    · rintro ⟨s,hs,rfl⟩; simpa using hs
    · intro hy
      have hn : coord i y ≠ 0 := by
        intro heq
        have hh : dist (coord i y) t < δ := hy
        rw [heq,dist_comm] at hh
        exact (not_lt_of_ge (min_le_right r (dist t 0))) hh
      exact ⟨coord i y,hy,recover hn⟩
  refine ⟨V, ?_, he ▸ Metric.isOpen_ball.preimage (cont_coord i), ⟨t,Metric.mem_ball_self hδ,rfl⟩,
    (Metric.isConnected_ball hδ).image _ (iso_arm i).continuous.continuousOn⟩
  rintro _ ⟨s,hs,rfl⟩
  apply hrU
  change dist (arm i s) (arm i t) < r
  rw [(iso_arm i).dist_eq]; exact lt_of_lt_of_le hs (min_le_left ..)

private lemma scaled_exists (w : ℕ → ℝ) (x : H) :
    ∃ y : H, ∀ j, coord j y = w j * coord j x := by
  obtain ⟨i,t,rfl⟩ := exists_arm x
  refine ⟨arm i (w i * t), fun j => ?_⟩
  by_cases h : j = i
  · subst j; simp
  · have h0 (s : ℝ) : coord j (arm i s) = 0 := lp.single_apply_ne _ _ _ h
    simp [h0]

private noncomputable def scale (w : ℕ → ℝ) (x : H) : H := (scaled_exists w x).choose

private lemma scale_arm (w : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    scale w (arm i t) = arm i (w i * t) := by
  apply Subtype.ext
  apply lp.ext
  funext j
  change coord j (scale w (arm i t)) = coord j (arm i (w i * t))
  rw [scale, (scaled_exists w (arm i t)).choose_spec j]
  by_cases h : j = i
  · subst j; simp
  · have h0 (s : ℝ) : coord j (arm i s) = 0 := lp.single_apply_ne _ _ _ h
    simp [h0]

private noncomputable def stretch : H ≃ H where
  toFun := scale (fun i => (i:ℝ)+1)
  invFun := scale (fun i => ((i:ℝ)+1)⁻¹)
  left_inv x := by
    obtain ⟨i,t,rfl⟩ := exists_arm x
    rw [scale_arm,scale_arm]; congr 1; field_simp
  right_inv x := by
    obtain ⟨i,t,rfl⟩ := exists_arm x
    rw [scale_arm,scale_arm]; congr 1; field_simp

private lemma scale_preserves (w : ℕ → ℝ) (s : Set H) (hs : IsConnected s) :
    IsConnected (scale w '' s) := by
  apply preserves _ _ hs
  intro i
  simp only [scale_arm]
  exact (iso_arm i).continuous.comp (continuous_const.mul continuous_id)

private lemma discontinuous : ¬ Continuous stretch := by
  intro h
  let x (n : ℕ) := arm n (1/((n:ℝ)+1))
  have dist0 (i : ℕ) (t : ℝ) : dist (arm i t) origin = |t| := by
    rw [← arm_zero i,(iso_arm i).dist_eq,Real.dist_eq,sub_zero]
  have hx : Tendsto x atTop (𝓝 origin) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hp (n : ℕ) : |1/((n:ℝ)+1)| = 1/((n:ℝ)+1) := abs_of_nonneg (by positivity)
    simpa only [x,dist0,hp] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hz : stretch origin = origin := by
    change scale _ origin = origin
    rw [← arm_zero 0,scale_arm,mul_zero]
  have h1 : Tendsto (fun n => dist (stretch (x n)) origin) atTop (𝓝 0) := by
    rw [← tendsto_iff_dist_tendsto_zero, ← hz]
    exact h.continuousAt.tendsto.comp hx
  have ht (n : ℕ) : dist (stretch (x n)) origin = 1 := by
    change dist (scale _ (arm n _)) origin = 1
    rw [scale_arm,dist0]
    have hn : (n:ℝ)+1 ≠ 0 := by positivity
    simp [one_div,hn]
  simp_rw [ht] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- A type synonym keeps the two metric instances separate while transporting them. -/
private def Scaled := H
private noncomputable instance : MetricSpace Scaled :=
  MetricSpace.induced (stretch : Scaled → H) stretch.injective inferInstance

private noncomputable def rescaling : Scaled ≃ᵢ H :=
  ⟨(stretch : Scaled ≃ H), fun _ _ => rfl⟩

end OMA.HedgehogProof

open OMA.HedgehogProof Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_126897.main) := by
  intro claim
  let _ : IsClosed axes := closed_axes
  let _ : LocallyConnectedSpace H := locally_axes
  let d := (inferInstance : MetricSpace H)
  let d' := (inferInstance : MetricSpace Scaled)
  have same (s : Set H) : IsConnected s ↔ @IsConnected Scaled (inferInstance : TopologicalSpace Scaled) s := by
    apply Iff.trans _ rescaling.toHomeomorph.isConnected_image
    change IsConnected s ↔ IsConnected (stretch '' s)
    constructor
    · exact scale_preserves _ s
    · intro hs
      have hback : IsConnected (stretch.symm '' (stretch '' s)) := scale_preserves _ _ hs
      rwa [stretch.symm_image_image] at hback
  have htop := claim H d d' inferInstance connected_axes locally_axes
    (rescaling.completeSpace_iff.mpr inferInstance)
    (rescaling.toHomeomorph.connectedSpace_iff.mpr connected_axes)
    rescaling.toHomeomorph.locallyConnectedSpace same
  have hcont : @Continuous H H d'.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace stretch := rescaling.continuous
  exact discontinuous (Eq.mp (congrArg (fun t : TopologicalSpace H =>
    @Continuous H H t d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace stretch) htop.symm) hcont)
