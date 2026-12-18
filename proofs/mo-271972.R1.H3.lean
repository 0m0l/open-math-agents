import OMAReductions.R_mo_271972_R1

namespace EquipartitionContinuity

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev Frame := Fin 3 → E

/-- On a finite measure space, eventual pointwise agreement almost everywhere is
sufficient for convergence of the measures of moving measurable sets. -/
private theorem tendsto_measureReal {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    (S : ι → Set α) (T : Set α) (hS : ∀ n, MeasurableSet (S n)) (hT : MeasurableSet T)
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in l, x ∈ S n ↔ x ∈ T) :
    Tendsto (fun n => (μ (S n)).toReal) l (𝓝 (μ T).toReal) := by
  have hlim : Tendsto (fun n => ∫ x, (S n).indicator (1 : α → ℝ) x ∂μ) l
      (𝓝 (∫ x, T.indicator (1 : α → ℝ) x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun n => (stronglyMeasurable_const.indicator (hS n)).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun x => by
        by_cases hx : x ∈ S n <;> simp [hx]
    · exact integrable_const 1
    · filter_upwards [h] with x hx
      apply tendsto_nhds_of_eventually_eq
      filter_upwards [hx] with n hn
      by_cases ht : x ∈ T <;> simp [ht, hn]
  simpa only [integral_indicator_one (hS _), integral_indicator_one hT, measureReal_def] using hlim

private theorem sign_stable {ι : Type*} {l : Filter ι} {f : ι → ℝ} {a : ℝ}
    (h : Tendsto f l (𝓝 a)) (ha : a ≠ 0) : ∀ᶠ n in l, 0 < f n ↔ 0 < a := by
  rcases lt_or_gt_of_ne ha with hm | hp
  · filter_upwards [(tendsto_order.1 h).2 0 hm] with n hn
    exact iff_of_false (not_lt_of_ge hn.le) (not_lt_of_ge hm.le)
  · filter_upwards [(tendsto_order.1 h).1 0 hp] with n hn
    exact iff_of_true hn hp

private theorem set_stable {ι : Type*} {l : Filter ι} {f : ι → E} {x : E} {K : Set E}
    (hk : IsClosed K) (h : Tendsto f l (𝓝 x)) (hx : x ∉ frontier K) :
    ∀ᶠ n in l, f n ∈ K ↔ x ∈ K := by
  by_cases hxK : x ∈ K
  · have hin : x ∈ interior K := by
      by_contra hn
      exact hx ⟨hk.closure_eq.symm ▸ hxK, hn⟩
    filter_upwards [h.eventually (isOpen_interior.mem_nhds hin)] with n hn
    exact iff_of_true (interior_subset hn) hxK
  · filter_upwards [h.eventually (hk.isOpen_compl.mem_nhds hxK)] with n hn
    exact iff_of_false hn hxK

private noncomputable def direction (v : E) : E := ‖v‖⁻¹ • v

private theorem direction_norm {v : E} (hv : v ≠ 0) : ‖direction v‖ = 1 := by
  simp [direction, norm_smul, hv]

private theorem direction_inner {v : E} (hv : v ≠ 0) (x : E) :
    inner ℝ (direction v) x = 0 ↔ inner ℝ v x = 0 := by
  simp [direction, inner_smul_left, hv]

private theorem direction_cont {v : E} (hv : v ≠ 0) : ContinuousAt direction v := by
  exact ((continuous_norm.continuousAt).inv₀ (norm_ne_zero_iff.mpr hv)).smul continuousAt_id

private noncomputable def reflect (u : E) : E ≃ₗᵢ[ℝ] E :=
  (Submodule.span ℝ {u})ᗮ.reflection

/-- Two reflections transport the first unit normal to the second, and approach the identity
as the second normal approaches the first. -/
private noncomputable def transport (u v : E) : E ≃ₗᵢ[ℝ] E :=
  (reflect u).trans (reflect (-u - v))

private theorem transport_normal {u v : E} (h : ‖u‖ = ‖v‖) : transport u v u = v := by
  change reflect (-u - v) (reflect u u) = v
  rw [show reflect u u = -u from Submodule.reflection_orthogonalComplement_singleton_eq_neg u]
  exact Submodule.reflection_sub (by simpa using h)

private theorem transport_self (u x : E) : transport u u x = x := by
  have he : -u - u = (-2 : ℝ) • u := by module
  have hspan : Submodule.span ℝ {-u - u} = Submodule.span ℝ {u} := by
    rw [he, Submodule.span_singleton_smul_eq (by norm_num : IsUnit (-2 : ℝ))]
  have hr : reflect (-u - u) = reflect u :=
    congrArg (fun W : Submodule ℝ E => Wᗮ.reflection) hspan
  unfold transport
  rw [hr, reflect, Submodule.reflection_trans_reflection]
  rfl

private theorem transport_cont {u : E} (hu : u ≠ 0) (x : E) :
    ContinuousAt (fun v => transport u v x) u := by
  let y := reflect u x
  change ContinuousAt (fun v => ((Submodule.span ℝ {-u - v})ᗮ).reflection y) u
  simp only [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  have hn : -u - u ≠ 0 := by
    rw [show -u - u = (-2 : ℝ) • u by module]
    exact smul_ne_zero (by norm_num) hu
  have hA : Continuous (fun v : E => -u - v) := by fun_prop
  have hl : ContinuousAt (fun v : E => inner ℝ (-u - v) y) u := by fun_prop
  have hr : ContinuousAt (fun v : E => ‖-u - v‖ ^ 2) u := by fun_prop
  exact (((continuousAt_const.smul ((hl.div hr (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))).smul
    hA.continuousAt)).sub continuousAt_const)).neg

private theorem zero_mem_interior {K : Set E} (hK : Convex ℝ K)
    (hi : (interior K).Nonempty) (hs : ∀ x ∈ K, -x ∈ K) : (0 : E) ∈ interior K := by
  rcases hi with ⟨x, hx⟩
  have hneg : -x ∈ interior K := by
    have hinv : (fun y : E => -y) ⁻¹' K = K := by
      ext y
      change -y ∈ K ↔ y ∈ K
      exact ⟨fun hy => by simpa using hs (-y) hy, fun hy => hs y hy⟩
    have hpre : -x ∈ (fun y : E => -y) ⁻¹' interior K := by
      change - -x ∈ interior K
      simpa using hx
    have hsub := preimage_interior_subset_interior_preimage (t := K)
      (continuous_neg : Continuous (fun y : E => -y))
    simpa only [hinv] using hsub hpre
  have h := hK.interior (a := (1/2 : ℝ)) (b := 1/2) hx hneg (by norm_num) (by norm_num) (by norm_num)
  simpa using h

/-- An interior point of a central section of a convex body is an ambient interior point.
Extend the ray from zero slightly inside the section and take a strict convex combination. -/
private theorem section_interior {K : Set E} (hK : Convex ℝ K) (h0 : (0 : E) ∈ interior K)
    (W : Submodule ℝ E) (x : W) (hx : x ∈ interior (Subtype.val ⁻¹' K : Set W)) :
    (x : E) ∈ interior K := by
  have hcont : Continuous (fun t : ℝ => t • x) := by fun_prop
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 1, t • x ∈ (Subtype.val ⁻¹' K : Set W) := by
    have ht₀ := hcont.tendsto (1 : ℝ)
    have ht : Tendsto (fun t : ℝ => t • x) (𝓝[>] 1) (𝓝 x) :=
      (by simpa only [one_smul] using ht₀.mono_left nhdsWithin_le_nhds)
    exact (ht.eventually (isOpen_interior.mem_nhds hx)).mono fun _ hz => interior_subset hz
  obtain ⟨t, htK, ht⟩ := (hnear.and (self_mem_nhdsWithin : Set.Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
  have hp : (0 : ℝ) < t := zero_lt_one.trans ht
  have h := hK.combo_interior_self_mem_interior h0 (show t • (x : E) ∈ K from htK)
    (a := 1 - t⁻¹) (b := t⁻¹) (by simpa using inv_lt_one_of_one_lt₀ ht)
    (inv_nonneg.mpr hp.le) (by ring)
  simpa [smul_smul, inv_mul_cancel₀ hp.ne'] using h

private theorem section_frontier_null {K : Set E} (hK : Convex ℝ K) (hc : IsClosed K)
    (h0 : (0 : E) ∈ interior K) (v : E) (hv : v ≠ 0) :
    μH[2] (frontier K ∩ {x | inner ℝ v x = 0}) = 0 := by
  let W : Submodule ℝ E := (Submodule.span ℝ {v})ᗮ
  have hd : Module.finrank ℝ W = 2 := by
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {v})
    rw [finrank_span_singleton hv, finrank_euclideanSpace_fin] at h
    exact Nat.add_left_cancel (show 1 + Module.finrank ℝ W = 1 + 2 from h)
  have hset : frontier K ∩ {x | inner ℝ v x = 0} = Subtype.val '' (Subtype.val ⁻¹' frontier K : Set W) := by
    rw [OMA.R_mo_271972_R1.plane_eq]
    ext x
    constructor
    · rintro ⟨hx, hxW⟩
      exact ⟨⟨_, hxW⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.2⟩
  rw [hset, isometry_subtype_coe.hausdorffMeasure_image (Or.inl (by norm_num))]
  have hnull : (μH[2] : Measure W) (frontier (Subtype.val ⁻¹' K : Set W)) = 0 := by
    have : Measure.IsAddHaarMeasure (μH[2] : Measure W) := by
      simpa only [hd, Nat.cast_ofNat] using
        (inferInstance : Measure.IsAddHaarMeasure (μH[Module.finrank ℝ W] : Measure W))
    exact (hK.linear_preimage W.subtype).addHaar_frontier _
  apply measure_mono_null _ hnull
  intro x hx
  have hc' : IsClosed (Subtype.val ⁻¹' K : Set W) := hc.preimage continuous_subtype_val
  exact ⟨hc'.closure_eq.symm ▸ (hc.closure_eq ▸ hx.1 : (x : E) ∈ K),
    fun hy => hx.2 (section_interior hK h0 W x hy)⟩

private def positiveSides (n : Frame) (J : Finset (Fin 3)) : Set E :=
  {x | ∀ j ∈ J, 0 < inner ℝ (n j) x}

private def plane (v : E) : Set E := {x | inner ℝ v x = 0}

private theorem measurable_positive (n : Frame) (J : Finset (Fin 3)) :
    MeasurableSet (positiveSides n J) := by
  have h : positiveSides n J = ⋂ j ∈ J, {x | 0 < inner ℝ (n j) x} := by
    ext x; simp [positiveSides]
  rw [h]
  exact J.measurableSet_biInter fun j _hj => measurableSet_lt measurable_const (by fun_prop)

private theorem closed_plane (v : E) : IsClosed (plane v) :=
  isClosed_eq (by fun_prop) continuous_const

private theorem nonzero_of_null {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (h : μ {x | f x = 0} = 0) : ∀ᵐ x ∂μ, f x ≠ 0 := by
  rw [ae_iff]
  simpa only [not_not] using h

private theorem eventually_positiveSides {l : Filter Frame} {m : Frame}
    (h : Tendsto id l (𝓝 m)) (J : Finset (Fin 3)) {x : E} (g : Frame → E)
    (hg : Tendsto g l (𝓝 x)) (hx : ∀ j ∈ J, inner ℝ (m j) x ≠ 0) :
    ∀ᶠ n in l, g n ∈ positiveSides n J ↔ x ∈ positiveSides m J := by
  have ht := (eventually_all_finset J).2 fun j hj =>
    sign_stable (((continuous_apply j).tendsto m |>.comp h).inner hg) (hx j hj)
  filter_upwards [ht] with n hn
  exact ⟨fun hp j hj => (hn j hj).mp (hp j hj), fun hp j hj => (hn j hj).mpr (hp j hj)⟩

private theorem volume_cont (K : Set E) (hc : IsCompact K) (J : Finset (Fin 3)) :
    ContinuousOn (fun n : Frame => (volume (K ∩ positiveSides n J)).toReal)
      {n | LinearIndependent ℝ n} := by
  intro m hm
  let l := 𝓝[{n : Frame | LinearIndependent ℝ n}] m
  have hlim : Tendsto id l (𝓝 m) := nhdsWithin_le_nhds
  let μ : Measure E := volume.restrict K
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hc.measure_lt_top (μ := volume)⟩
  have hne (j : Fin 3) : ∀ᵐ x ∂μ, inner ℝ (m j) x ≠ 0 := by
    apply nonzero_of_null
    change (volume.restrict K) (plane (m j)) = 0
    rw [Measure.restrict_apply (closed_plane (m j)).measurableSet, inter_comm]
    exact OMA.R_mo_271972_R1.plane_null (m j) (hm.ne_zero j) K
  have hstable : ∀ᵐ x ∂μ, ∀ᶠ n in l, x ∈ positiveSides n J ↔ x ∈ positiveSides m J := by
    filter_upwards [(eventually_all_finset J).2 fun j _ => hne j] with x hx
    exact eventually_positiveSides hlim J (fun _ => x) tendsto_const_nhds hx
  have h := tendsto_measureReal μ (l := l) (fun n => positiveSides n J) (positiveSides m J)
    (fun n => measurable_positive n J) (measurable_positive m J) hstable
  have he (n : Frame) : μ (positiveSides n J) = volume (K ∩ positiveSides n J) := by
    change (volume.restrict K) (positiveSides n J) = _
    rw [Measure.restrict_apply (measurable_positive _ _), inter_comm]
  unfold ContinuousWithinAt
  simpa only [he] using h

private theorem independent_pair {n : Frame} (hn : LinearIndependent ℝ n) {i j : Fin 3}
    (hij : i ≠ j) : LinearIndependent ℝ ![n i, n j] := by
  have hinj : Function.Injective ![i, j] := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [eq_comm]
  convert hn.comp ![i, j] hinj using 1
  funext t
  fin_cases t <;> rfl

/-- The area of any sign sector cut out on a moving central plane is continuous. -/
private theorem section_cont (K : Set E) (hK : Convex ℝ K) (hc : IsCompact K)
    (h0 : (0 : E) ∈ interior K) (i : Fin 3) (J : Finset (Fin 3)) (hi : i ∉ J) :
    ContinuousOn (fun n : Frame => (μH[2] (K ∩ plane (n i) ∩ positiveSides n J)).toReal)
      {n | LinearIndependent ℝ n} := by
  intro m hm
  let l := 𝓝[{n : Frame | LinearIndependent ℝ n}] m
  have hlim : Tendsto id l (𝓝 m) := nhdsWithin_le_nhds
  have hm0 : m i ≠ 0 := hm.ne_zero i
  let A (n : Frame) := transport (direction (m i)) (direction (n i))
  have hA (x : E) : Tendsto (fun n => A n x) l (𝓝 x) := by
    have hu : direction (m i) ≠ 0 := by
      intro he
      simpa [he] using direction_norm hm0
    have hv := (direction_cont hm0).tendsto.comp (((continuous_apply i).tendsto m).comp hlim)
    have ht := (transport_cont hu x).tendsto.comp hv
    change Tendsto (fun n => A n x) l (𝓝 (A m x)) at ht
    rwa [show A m x = x from transport_self _ _] at ht
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : E)
  let C := Metric.closedBall (0 : E) R
  let D := C ∩ plane (m i)
  let μ : Measure E := (μH[2] : Measure E).restrict D
  have : IsFiniteMeasure μ := ⟨by
    change ((μH[2] : Measure E).restrict D) univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (lt_top_iff_ne_top).2 (OMA.R_mo_271972_R1.section_fin C (isCompact_closedBall _ _) _ hm0)⟩
  let S (n : Frame) := A n ⁻¹' (K ∩ positiveSides n J)
  have hs (n : Frame) : MeasurableSet (S n) :=
    (hc.isClosed.measurableSet.inter (measurable_positive n J)).preimage (A n).continuous.measurable
  have hboundary : ∀ᵐ x ∂μ, x ∉ frontier K := by
    rw [ae_iff]
    simpa only [Set.ofPred_mem_eq, not_not] using show μ (frontier K) = 0 by
      change ((μH[2] : Measure E).restrict D) (frontier K) = 0
      rw [Measure.restrict_apply isClosed_frontier.measurableSet]
      apply measure_mono_null _ (section_frontier_null hK hc.isClosed h0 (m i) hm0)
      exact fun _ hx => ⟨hx.1, hx.2.2⟩
  have hsign (j : Fin 3) (hj : j ∈ J) : ∀ᵐ x ∂μ, inner ℝ (m j) x ≠ 0 := by
    apply nonzero_of_null
    change ((μH[2] : Measure E).restrict D) (plane (m j)) = 0
    rw [Measure.restrict_apply (closed_plane _).measurableSet, inter_comm]
    have hij : i ≠ j := by
      intro he
      exact hi (by simpa only [he] using hj)
    exact OMA.R_mo_271972_R1.line_null _ _ (independent_pair hm hij) C
  have hstable : ∀ᵐ x ∂μ, ∀ᶠ n in l, x ∈ S n ↔ x ∈ S m := by
    filter_upwards [hboundary, (eventually_all_finset J).2 hsign] with x hx hj
    have hkeep := set_stable hc.isClosed (hA x) hx
    have hside := eventually_positiveSides hlim J (fun n => A n x) (hA x) hj
    filter_upwards [hkeep, hside] with n hkn hsn
    change (A n x ∈ K ∧ A n x ∈ positiveSides n J) ↔
      (A m x ∈ K ∧ A m x ∈ positiveSides m J)
    rw [hkn, hsn, show A m x = x from transport_self _ _]
  have heq (n : Frame) (hn : n i ≠ 0) :
      μ (S n) = μH[2] (K ∩ plane (n i) ∩ positiveSides n J) := by
    have hnormal : A n (direction (m i)) = direction (n i) :=
      transport_normal ((direction_norm hm0).trans (direction_norm hn).symm)
    have hp (x : E) : A n x ∈ plane (n i) ↔ x ∈ plane (m i) := by
      change inner ℝ (n i) (A n x) = 0 ↔ inner ℝ (m i) x = 0
      rw [← direction_inner hn, ← direction_inner hm0, ← hnormal, (A n).inner_map_map]
    have hset : S n ∩ D = A n ⁻¹' (K ∩ plane (n i) ∩ positiveSides n J) := by
      ext x
      change ((A n x ∈ K ∧ A n x ∈ positiveSides n J) ∧ (x ∈ C ∧ x ∈ plane (m i))) ↔
        ((A n x ∈ K ∧ A n x ∈ plane (n i)) ∧ A n x ∈ positiveSides n J)
      rw [hp x]
      refine ⟨fun h => ⟨⟨h.1.1, h.2.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, ?_, h.1.2⟩⟩
      have hb : A n x ∈ C := hR h.1.1
      simpa only [C, Metric.mem_closedBall, dist_zero_right, (A n).norm_map] using hb
    change ((μH[2] : Measure E).restrict D) (S n) = _
    rw [Measure.restrict_apply (hs n), hset]
    exact (A n).toIsometryEquiv.hausdorffMeasure_preimage 2 _
  have hmar := tendsto_measureReal μ (l := l) S (S m) hs (hs m) hstable
  rw [heq m hm0] at hmar
  refine hmar.congr' ?_
  filter_upwards [(self_mem_nhdsWithin : ∀ᶠ n in l, LinearIndependent ℝ n)] with n hn
  exact congrArg ENNReal.toReal (heq n (hn.ne_zero i))

private theorem solution : OMA.R_mo_271972_R1.H3 := by
  intro K hK hc hi hs
  have h0 := zero_mem_interior hK hi hs
  refine ⟨?_, fun i j k => ⟨?_, ?_⟩⟩
  · have he (n : Frame) : positiveSides n Finset.univ =
        {x | 0 < inner ℝ (n 0) x ∧ 0 < inner ℝ (n 1) x ∧ 0 < inner ℝ (n 2) x} := by
      ext x
      simp [positiveSides, Fin.forall_fin_succ]
    simpa only [he] using volume_cont K hc Finset.univ
  · simpa only [plane, positiveSides, Finset.notMem_empty, false_implies, implies_true, Set.ofPred_true,
      inter_univ] using section_cont K hK hc h0 i ∅ (by simp)
  · by_cases hij : i = j
    · subst j
      have he (n : Frame) : K ∩ {x | inner ℝ (n i) x = 0 ∧
          0 < inner ℝ (n i) x ∧ 0 < inner ℝ (n k) x} = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun h => lt_irrefl _ (h.2.1 ▸ h.2.2.1)
      simp only [he, measure_empty, ENNReal.toReal_zero]
      exact continuousOn_const
    · by_cases hik : i = k
      · subst k
        have he (n : Frame) : K ∩ {x | inner ℝ (n i) x = 0 ∧
            0 < inner ℝ (n j) x ∧ 0 < inner ℝ (n i) x} = ∅ := by
          ext x
          simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          exact fun h => lt_irrefl _ (h.2.1 ▸ h.2.2.2)
        simp only [he, measure_empty, ENNReal.toReal_zero]
        exact continuousOn_const
      · have he (n : Frame) : K ∩ plane (n i) ∩ positiveSides n {j, k} =
            K ∩ {x | inner ℝ (n i) x = 0 ∧ 0 < inner ℝ (n j) x ∧ 0 < inner ℝ (n k) x} := by
          ext x
          simp [plane, positiveSides, and_assoc]
        simpa only [he] using section_cont K hK hc h0 i {j, k} (by simp [hij, hik])

end EquipartitionContinuity

theorem OMA.solution : OMA.R_mo_271972_R1.H3 := EquipartitionContinuity.solution
