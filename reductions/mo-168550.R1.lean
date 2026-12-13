import OMAStatements.S_mo_168550

open Set
open scoped Topology Matrix.Norms.Elementwise
open Function Filter MeasureTheory

/-!
The hyperbolically attracting case of Parkhe's planar Kopell question.
Source: https://mathoverflow.net/questions/168550
Credit: @UlteriorAI. The trapping, wandering area and relative Jacobian
lemmas build on the exact-target handoff by fleet worker 4.
-/

namespace OMA.R_mo_168550_R1

open OMA.S_mo_168550

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem outwardRay (p : Plane) (hp : p ≠ 0) (a : ℝ) :
    IsPreconnected ((fun t : ℝ => t • p) '' Ici a) ∧
      ¬ Bornology.IsBounded ((fun t : ℝ => t • p) '' Ici a) := by
  constructor
  · exact (convex_Ici a).isPreconnected.image _ (by fun_prop)
  · intro h
    obtain ⟨M, hM⟩ := h.exists_norm_le
    let t : ℝ := max (max a 0) (M / ‖p‖ + 1)
    have ha : a ≤ t := le_trans (le_max_left _ _) (le_max_left _ _)
    have ht : 0 ≤ t := le_trans (le_max_right _ _) (le_max_left _ _)
    have hpos : 0 < ‖p‖ := norm_pos_iff.2 hp
    have hh := hM (t • p) (mem_image_of_mem _ ha)
    rw [norm_smul, Real.norm_of_nonneg ht] at hh
    have hle : M / ‖p‖ + 1 ≤ t := le_max_right _ _
    have hh' := mul_le_mul_of_nonneg_right hle hpos.le
    rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at hh'
    linarith

private theorem outside_of_norm_max {S : Set Plane} {p : Plane} (hp : p ≠ 0)
    (hmax : ∀ w ∈ S, ‖w‖ ≤ ‖p‖) {a : ℝ} (ha : 1 < a) : a • p ∉ inside S := by
  have hsubset : (fun t : ℝ => t • p) '' Ici a ⊆ Sᶜ := by
    rintro _ ⟨t, ht, rfl⟩ htS
    have hpos : 0 < ‖p‖ := norm_pos_iff.2 hp
    have ht1 : 1 < t := ha.trans_le ht
    have hlt := mul_lt_mul_of_pos_right ht1 hpos
    rw [one_mul] at hlt
    have h := hmax _ htS
    rw [norm_smul, Real.norm_of_nonneg (by linarith)] at h
    exact hlt.not_ge h
  have hconn := outwardRay p hp a
  intro hx
  exact hconn.2 <| hx.2.subset <|
    hconn.1.subset_connectedComponentIn (mem_image_of_mem _ (mem_Ici.2 le_rfl)) hsubset

private theorem trapping_of_image_subset_component {S : Set Plane} (hS : IsCompact S)
    (hconn : IsConnected S) (e : Plane ≃ₜ Plane) (he : e 0 = 0)
    (hzero : 0 ∈ inside S)
    (himage : e '' S ⊆ inside S) :
    e '' closure (connectedComponentIn Sᶜ 0) ⊆ connectedComponentIn Sᶜ 0 := by
  let D := connectedComponentIn Sᶜ (0 : Plane)
  have hDb : Bornology.IsBounded D := hzero.2
  have h0D : 0 ∈ D := mem_connectedComponentIn hzero.1
  have hDS : D ⊆ Sᶜ := connectedComponentIn_subset _ _
  obtain ⟨p, hpS, hpmax⟩ := hS.exists_isMaxOn hconn.1 continuous_norm.continuousOn
  have hp : p ≠ 0 := fun h => hzero.1 (h ▸ hpS)
  let R := (fun t : ℝ => t • p) '' Ici 1
  have hpR : p ∈ R := ⟨1, mem_Ici.2 le_rfl, one_smul ℝ p⟩
  have hR := outwardRay p hp 1
  have hbarrier : S ∪ R ⊆ (e '' S)ᶜ := by
    rintro y (hy | ⟨t, ht, rfl⟩) hy'
    · exact (himage hy').1 hy
    rcases eq_or_lt_of_le (mem_Ici.1 ht) with rfl | ht'
    · have hy' : p ∈ e '' S := by simpa only [one_smul] using hy'
      exact (himage hy').1 hpS
    · exact outside_of_norm_max hp (fun w hw => hpmax hw) ht' (himage hy')
  have hbarrierConn : IsPreconnected (S ∪ R) :=
    hconn.2.union (x := p) hpS hpR hR.1
  have houtside : ∀ y ∈ S, ¬ Bornology.IsBounded (connectedComponentIn (e '' S)ᶜ y) := by
    intro y hy hb
    exact hR.2 (hb.subset ((subset_union_right (s := S)).trans
      (hbarrierConn.subset_connectedComponentIn (Or.inl hy) hbarrier)))
  have hmap : e '' D = connectedComponentIn (e '' S)ᶜ 0 := by
    simpa [image_compl_eq e.bijective, he] using e.image_connectedComponentIn (s := Sᶜ) hzero.1
  have hmapb : Bornology.IsBounded (e '' D) :=
    ((hDb.isCompact_closure.image e.continuous).isBounded).subset
      (image_mono subset_closure)
  have hmaps : e '' D ⊆ Sᶜ := by
    intro y hy hyS
    rw [hmap] at hy hmapb
    exact houtside y hyS (connectedComponentIn_eq hy ▸ hmapb)
  have hcl : closure (e '' D) ⊆ e '' D ∪ (e '' S) := by
    intro y hy
    by_cases hyS : y ∈ e '' S
    · exact Or.inr hyS
    · left
      rw [hmap]
      have h0 : 0 ∈ (e '' S)ᶜ := by
        rw [← image_compl_eq e.bijective, ← he]
        exact mem_image_of_mem e hzero.1
      rw [connectedComponentIn_eq_image h0]
      refine ⟨⟨y, hyS⟩, ?_, rfl⟩
      rw [← isClosed_connectedComponent.closure_eq,
        Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
      rwa [← connectedComponentIn_eq_image h0, ← hmap]
  rw [e.image_closure]
  have hconnCl : IsPreconnected (closure (e '' D)) :=
    (isPreconnected_connectedComponentIn.image e e.continuous.continuousOn).closure
  apply hconnCl.subset_connectedComponentIn
  · exact subset_closure ⟨0, h0D, he⟩
  · exact hcl.trans (union_subset hmaps (fun _ hy => (himage hy).1))

private theorem inward_curve_has_wandering_open_set {S : Set Plane} (hS : IsCompact S)
    (hconn : IsConnected S) (e : Plane ≃ₜ Plane) (he : e 0 = 0)
    (hzero : 0 ∈ inside S) (himage : e '' S ⊆ inside S) :
    ∃ B : Set Plane, IsOpen B ∧ B.Nonempty ∧
      (∀ n : ℕ, ((e : Plane → Plane)^[n]) '' B ⊆ closure (connectedComponentIn Sᶜ 0)) ∧
      Pairwise (Disjoint on fun n : ℕ => ((e : Plane → Plane)^[n]) '' B) := by
  let D := connectedComponentIn Sᶜ (0 : Plane)
  let K := closure D
  let B := D \ (e '' K)
  have htrap : e '' K ⊆ D := trapping_of_image_subset_component hS hconn e he hzero himage
  have hD : IsOpen D := hS.isClosed.isOpen_compl.connectedComponentIn
  have hK : IsCompact K := hzero.2.isCompact_closure
  have hclosed : IsClosed (e '' K) := (hK.image e.continuous).isClosed
  have hB : IsOpen B := hD.sdiff hclosed
  have hBne : B.Nonempty := by
    by_contra! h
    have hsub : D ⊆ e '' K := by
      intro x hx
      by_contra hxe
      have hxB : x ∈ B := ⟨hx, hxe⟩
      simp [h] at hxB
    have heq := hsub.antisymm htrap
    have hclopen : IsClopen D := ⟨heq ▸ hclosed, hD⟩
    have huniv := hclopen.eq_univ ⟨0, mem_connectedComponentIn hzero.1⟩
    obtain ⟨p, hp⟩ := hconn.1
    have hnot := connectedComponentIn_subset Sᶜ (0 : Plane) (show p ∈ D by simp [huniv])
    exact hnot hp
  let A (n : ℕ) := ((e : Plane → Plane)^[n]) '' K
  have hnext (n : ℕ) : A (n + 1) = ((e : Plane → Plane)^[n]) '' (e '' K) :=
    (image_image ((e : Plane → Plane)^[n]) e K).symm
  have hAstep : ∀ n, A (n + 1) ⊆ A n := by
    intro n
    rw [hnext]
    exact image_mono (htrap.trans subset_closure)
  have hA : Antitone A := antitone_nat_of_succ_le hAstep
  have hi (n : ℕ) : ((e : Plane → Plane)^[n]) '' B ⊆ A n \ A (n + 1) := by
    rintro y ⟨x, hx, rfl⟩
    refine ⟨mem_image_of_mem _ (subset_closure hx.1), ?_⟩
    rw [hnext]
    rintro ⟨z, hz, hz'⟩
    exact hx.2 ((e.injective.iterate n hz') ▸ hz)
  have hA0 : A 0 = closure (connectedComponentIn Sᶜ 0) := by simp [A, K, D]
  refine ⟨B, hB, hBne, fun n => (hi n).trans (sdiff_subset.trans (hA0 ▸ hA (Nat.zero_le n))), ?_⟩
  have hd {m n : ℕ} (hmn : m < n) :
      Disjoint (((e : Plane → Plane)^[m]) '' B) (((e : Plane → Plane)^[n]) '' B) := by
    refine disjoint_left.2 fun x hxm hxn => (hi m hxm).2 ?_
    exact hA (Nat.succ_le_of_lt hmn) (hi n hxn).1
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact hd h
  · exact (hd h).symm

/-- Strictly moving a Jordan curve inward produces an open set whose forward images
have areas tending to zero. Any uniform positive lower area bound on that orbit
therefore rules out strict inward motion. -/
private theorem inward_jordan_curve_forces_area_decay {S : Set Plane} (hS : IsSimpleClosedCurve S)
    (e : Plane ≃ₜ Plane) (he : e 0 = 0) (hzero : 0 ∈ inside S)
    (himage : e '' S ⊆ inside S) :
    ∃ B : Set Plane, IsOpen B ∧ B.Nonempty ∧
      B ⊆ closure (connectedComponentIn Sᶜ 0) ∧
      Tendsto (fun n : ℕ => volume (((e : Plane → Plane)^[n]) '' B)) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, _, rfl⟩ := hS
  obtain ⟨B, hB, hBne, hsub, hdisj⟩ :=
    inward_curve_has_wandering_open_set (isCompact_range hγ) (isConnected_range hγ)
      e he hzero himage
  have hO (n : ℕ) : IsOpen (((e : Plane → Plane)^[n]) '' B) := by
    induction n with
    | zero => simpa
    | succ n ih =>
      have heq : ((e : Plane → Plane)^[n+1]) '' B =
          e '' (((e : Plane → Plane)^[n]) '' B) := by
        rw [Function.iterate_succ']
        exact (image_image e ((e : Plane → Plane)^[n]) B).symm
      rw [heq]
      exact e.isOpenMap _ ih
  have hK : IsCompact (closure (connectedComponentIn (range γ)ᶜ (0 : Plane))) :=
    hzero.2.isCompact_closure
  refine ⟨B, hB, hBne, ?_, ENNReal.tendsto_atTop_zero_of_tsum_ne_top ?_⟩
  · simpa using hsub 0
  · rw [← measure_iUnion hdisj (fun n => (hO n).measurableSet)]
    exact ((measure_mono (iUnion_subset hsub)).trans_lt hK.measure_lt_top).ne

private theorem no_inward_jordan_curve_of_jacobian_lower_bound {S : Set Plane}
    (hS : IsSimpleClosedCurve S) (e : Plane ≃ₜ Plane) (he : e 0 = 0)
    (hzero : 0 ∈ inside S) (hdiff : Differentiable ℝ (e : Plane → Plane))
    {ε : ℝ} (hε : 0 < ε)
    (hbound : ∀ (n : ℕ) (x : Plane), x ∈ closure (connectedComponentIn Sᶜ 0) →
      ε ≤ |(fderiv ℝ ((e : Plane → Plane)^[n]) x).det|) :
    ¬ e '' S ⊆ inside S := by
  intro himage
  obtain ⟨B, hB, hBne, hsub, hlim⟩ :=
    inward_jordan_curve_forces_area_decay hS e he hzero himage
  have hmeas (n : ℕ) : ENNReal.ofReal ε * volume B ≤
      volume (((e : Plane → Plane)^[n]) '' B) := by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hB.measurableSet
      (fun x _ => ((hdiff.iterate n x).hasFDerivAt).hasFDerivWithinAt)
      (e.injective.iterate n).injOn, ← setLIntegral_const]
    exact setLIntegral_mono' hB.measurableSet
      (fun x hx => ENNReal.ofReal_le_ofReal (hbound n x (hsub hx)))
  have hpos : 0 < ENNReal.ofReal ε * volume B :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 hε).ne' (hB.measure_pos volume hBne).ne'
  exact hpos.not_ge (ge_of_tendsto' hlim hmeas)

private noncomputable def absJac (e : Plane → Plane) (x : Plane) : ℝ := |(fderiv ℝ e x).det|

private theorem absJac_comp {u v : Plane → Plane} {x : Plane}
    (hu : DifferentiableAt ℝ u (v x)) (hv : DifferentiableAt ℝ v x) :
    absJac (u ∘ v) x = absJac u (v x) * absJac v x := by
  unfold absJac
  rw [fderiv_comp x hu hv]
  change |LinearMap.det ((fderiv ℝ u (v x)).toLinearMap.comp
    (fderiv ℝ v x).toLinearMap)| = _
  rw [LinearMap.det_comp, abs_mul]

/-- A lower bound on the relative Jacobians of the contracting iterates
gives a lower bound on every iterate of the commuting map. -/
private theorem no_inward_jordan_curve_of_bounded_distortion {S : Set Plane}
    (hS : IsSimpleClosedCurve S) (f g : Plane ≃ₜ Plane) (hg0 : g 0 = 0)
    (hcomm : Function.Commute (f : Plane → Plane) g) (hzero : 0 ∈ inside S)
    (hf : Differentiable ℝ (f : Plane → Plane)) (hg : ContDiff ℝ 1 (g : Plane → Plane))
    (hunit : absJac g 0 = 1)
    (hcontract : ∀ x ∈ closure (connectedComponentIn Sᶜ (0 : Plane)),
      Tendsto (fun n : ℕ => ((f : Plane → Plane)^[n]) x) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ (n : ℕ) (x : Plane), 0 < absJac ((f : Plane → Plane)^[n]) x)
    (hdist : ∀ (n m : ℕ) (x : Plane), x ∈ closure (connectedComponentIn Sᶜ 0) →
      ε * absJac ((f : Plane → Plane)^[n]) (((g : Plane → Plane)^[m]) x) ≤
        absJac ((f : Plane → Plane)^[n]) x) :
    ¬ g '' S ⊆ inside S := by
  refine no_inward_jordan_curve_of_jacobian_lower_bound hS
    g hg0 hzero (hg.differentiable one_ne_zero) hε ?_
  intro m x hx
  let G := (g : Plane → Plane)^[m]
  have hG' (k : ℕ) : ContDiff ℝ 1 ((g : Plane → Plane)^[k]) := by
    induction k with
    | zero => exact contDiff_id
    | succ k ih => exact ih.comp hg
  have hG : ContDiff ℝ 1 G := hG' m
  have hGunit (k : ℕ) : absJac ((g : Plane → Plane)^[k]) 0 = 1 := by
    induction k with
    | zero =>
      rw [Function.iterate_zero, absJac, fderiv_id]
      change |LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane)| = 1
      rw [LinearMap.det_id, abs_one]
    | succ k ih =>
      rw [Function.iterate_succ, absJac_comp ((hg.differentiable one_ne_zero).iterate k _)
        (hg.differentiable one_ne_zero _), hg0, hunit, ih, mul_one]
  have hcont : Continuous (absJac G) :=
    (ContinuousLinearMap.continuous_det.comp (hG.continuous_fderiv one_ne_zero)).abs
  have hlim : Tendsto (fun n : ℕ => ε * absJac G (((f : Plane → Plane)^[n]) x))
      atTop (𝓝 ε) := by
    have hlim' := (hcont.continuousAt (x := 0)).tendsto.comp (hcontract x hx)
    simpa [hGunit m, G, Function.comp_def] using
      (tendsto_const_nhds (x := ε)).mul hlim'
  change ε ≤ absJac G x
  apply le_of_tendsto' hlim
  intro n
  let F := (f : Plane → Plane)^[n]
  have hF := hf.iterate n
  have hDG := hG.differentiable one_ne_zero
  have hEQ : absJac G (F x) * absJac F x = absJac F (G x) * absJac G x := by
    rw [← absJac_comp (hDG _) (hF _), ← absJac_comp (hF _) (hDG _)]
    exact congrArg (fun H : Plane → Plane => absJac H x) (hcomm.iterate_iterate n m).comp_eq.symm
  have hle := mul_le_mul_of_nonneg_left (hdist n m x hx)
    (abs_nonneg (fderiv ℝ G (F x)).det)
  change absJac G (F x) * (ε * absJac F (G x)) ≤ absJac G (F x) * absJac F x at hle
  rw [hEQ] at hle
  refine le_of_mul_le_mul_left ?_ (hpos n (G x))
  calc
    absJac F (G x) * (ε * absJac G (F x)) =
        absJac G (F x) * (ε * absJac F (G x)) := by ring
    _ ≤ absJac F (G x) * absJac G x := hle

private theorem mapped_mem_inside (e : Plane ≃ₜ Plane) {S : Set Plane} {x : Plane}
    (hx : x ∈ inside S) : e x ∈ inside (e '' S) := by
  refine ⟨fun ⟨y, hy, hey⟩ => hx.1 (e.injective hey ▸ hy), ?_⟩
  rw [← image_compl_eq e.bijective, ← e.image_connectedComponentIn hx.1]
  exact ((hx.2.isCompact_closure.image e.continuous).isBounded).subset
    (image_mono subset_closure)

private theorem inside_subset_closedBall {S : Set Plane} {r : ℝ}
    (hr : 0 ≤ r) (hS : S ⊆ Metric.closedBall 0 r) : inside S ⊆ Metric.closedBall 0 r := by
  intro x hx
  by_contra h
  have hx' : r < ‖x‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using h)
  have h0 : x ≠ 0 := norm_pos_iff.1 (hr.trans_lt hx')
  have hray := outwardRay x h0 1
  apply hray.2
  apply hx.2.subset
  refine hray.1.subset_connectedComponentIn ⟨1, mem_Ici.2 le_rfl, one_smul ℝ x⟩ ?_
  rintro _ ⟨t, ht, rfl⟩ htS
  have hb := hS htS
  simp only [Metric.mem_closedBall, dist_zero_right, norm_smul] at hb
  have ht' : 1 ≤ t := ht
  rw [Real.norm_of_nonneg (by linarith)] at hb
  linarith [mul_le_mul_of_nonneg_right ht' (norm_nonneg x)]

private theorem ray_hits_of_mem_inside {S : Set Plane} (h0 : (0 : Plane) ∈ inside S)
    {v : Plane} (hv : v ≠ 0) : ∃ t > (0 : ℝ), t • v ∈ S := by
  by_contra! h
  apply (outwardRay v hv 0).2
  refine h0.2.subset ((outwardRay v hv 0).1.subset_connectedComponentIn
    ⟨0, mem_Ici.2 le_rfl, zero_smul ℝ v⟩ ?_)
  rintro _ ⟨t, ht, rfl⟩ htS
  rcases eq_or_lt_of_le (show 0 ≤ t from ht) with heq | hpos
  · exact h0.1 (by simpa [← heq] using htS)
  · exact h t hpos htS

private theorem derivative_eq_id_of_small_surrounding_fixed_sets (g : Plane → Plane)
    (h0 : g 0 = 0) (hd : DifferentiableAt ℝ g 0)
    (hsmall : ∀ r > (0 : ℝ), ∃ S : Set Plane,
      0 ∈ inside S ∧ S ⊆ Metric.ball 0 r ∧ ∀ x ∈ S, g x = x) :
    fderiv ℝ g 0 = ContinuousLinearMap.id ℝ Plane := by
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ g 0 v = v
  by_cases hv : v = 0
  · simp [hv]
  by_contra hne
  let ε := ‖v - fderiv ℝ g 0 v‖ / (2 * ‖v‖)
  have hp : 0 < ‖v - fderiv ℝ g 0 v‖ := norm_pos_iff.2 (sub_ne_zero.2 (fun h => hne h.symm))
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hε : 0 < ε := div_pos hp (by positivity)
  have hO := Asymptotics.isLittleO_iff.1
    (hasFDerivAt_iff_isLittleO_nhds_zero.1 hd.hasFDerivAt) hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hO
  obtain ⟨S, hS0, hSr, hgS⟩ := hsmall r hr
  obtain ⟨t, ht, htS⟩ := ray_hits_of_mem_inside hS0 hv
  have hb := hball (t • v) (hSr htS)
  simp only [zero_add, h0, sub_zero, hgS _ htS, map_smul, ← smul_sub,
    norm_smul, Real.norm_of_nonneg ht.le] at hb
  have hh : ‖v - fderiv ℝ g 0 v‖ ≤ ε * ‖v‖ := by
    apply le_of_mul_le_mul_left _ ht
    calc
      t * ‖v - fderiv ℝ g 0 v‖ ≤ ε * (t * ‖v‖) := hb
      _ = t * (ε * ‖v‖) := by ring
  dsimp [ε] at hh
  rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hnv.ne'] at hh
  linarith

private theorem forward_images_small (f : Plane ≃ₜ Plane) {U S : Set Plane}
    (hU : closure (f '' U) ⊆ U) (hinter : ⋂ n : ℕ, (⇑f)^[n] '' U = {0})
    (hSU : S ⊆ U) (hS : IsCompact S)
    (hnest : f '' S ⊆ inside S) :
    ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (⇑f)^[n] '' S ⊆ Metric.ball 0 ε := by
  obtain ⟨R', hR'⟩ := hS.isBounded.exists_norm_le
  let R := max 0 R'
  have hR0 : 0 ≤ R := le_max_left _ _
  have hR (x : Plane) (hx : x ∈ S) : ‖x‖ ≤ R := (hR' x hx).trans (le_max_right _ _)
  let B := Metric.closedBall (0 : Plane) R
  have hSB : S ⊆ B := fun x hx => by simpa [B, Metric.mem_closedBall, dist_zero_right] using hR x hx
  -- The powers are taken in the homeomorphism group.
  let E (n : ℕ) : Plane ≃ₜ Plane := f ^ n
  have hE (n : ℕ) : ⇑(E n) = (⇑f)^[n] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      funext x
      change (f ^ (n + 1) : Plane ≃ₜ Plane) x = _
      rw [pow_succ, Homeomorph.mul_apply, Function.iterate_succ_apply]
      exact congrFun ih (f x)
  have hstep (n : ℕ) (T : Set Plane) : (⇑f)^[n + 1] '' T = (⇑f)^[n] '' (f '' T) :=
    (image_image ((⇑f)^[n]) f T).symm
  have hB (n : ℕ) : (⇑f)^[n] '' S ⊆ B := by
    induction n with
    | zero => simpa using hSB
    | succ n ih =>
      rw [hstep]
      apply subset_trans (image_mono hnest)
      rw [← hE]
      refine subset_trans (b := inside (E n '' S)) ?_
        (inside_subset_closedBall hR0 (by simpa only [hE] using ih))
      rintro _ ⟨x, hx, rfl⟩
      exact mapped_mem_inside (E n) hx
  intro ε hε
  let A (n : ℕ) := (closure ((⇑f)^[n] '' U) ∩ B) \ Metric.ball 0 ε
  have hc (n : ℕ) : IsClosed (A n) :=
    (isClosed_closure.inter Metric.isClosed_closedBall).sdiff Metric.isOpen_ball
  have hAc : IsCompact (A 0) :=
    (isCompact_closedBall _ _).of_isClosed_subset (hc 0) (fun _ hx => hx.1.2)
  have hnestU (n : ℕ) : closure ((⇑f)^[n+1] '' U) ⊆ (⇑f)^[n] '' U := by
    rw [hstep, ← hE, ← (E n).image_closure, hE]
    exact image_mono hU
  have hAstep (n : ℕ) : A (n+1) ⊆ A n :=
    fun _ hx => ⟨⟨subset_closure (hnestU n hx.1.1), hx.1.2⟩, hx.2⟩
  have hAempty : ∃ n, A n = ∅ := by
    by_contra! h
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      A hAstep h hAc hc
    have hxU : x ∈ ⋂ n : ℕ, (⇑f)^[n] '' U :=
      mem_iInter.2 (fun n => hnestU n ((mem_iInter.1 hx (n+1)).1.1))
    rw [hinter, mem_singleton_iff] at hxU
    exact (mem_iInter.1 hx 0).2 (by simp [hxU, hε])
  obtain ⟨N, hN⟩ := hAempty
  filter_upwards [eventually_ge_atTop N] with n hn x hx
  by_contra hx'
  have hxA : x ∈ A n := ⟨⟨subset_closure (image_mono hSU hx), hB n hx⟩, hx'⟩
  have hxN := antitone_nat_of_succ_le hAstep hn hxA
  simp [hN] at hxN

private theorem coe_homeomorph_pow (f : Plane ≃ₜ Plane) (n : ℕ) :
    ⇑(f ^ n) = (⇑f)^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [pow_succ, Homeomorph.mul_apply, Function.iterate_succ_apply]
    exact congrFun ih (f x)

private theorem absJac_pos_of_inverse (f : Plane ≃ₜ Plane)
    (hf : Differentiable ℝ (f : Plane → Plane))
    (hfi : Differentiable ℝ (f.symm : Plane → Plane)) (x : Plane) :
    0 < absJac f x := by
  have heq := absJac_comp (hfi (f x)) (hf x)
  rw [f.symm_comp_self] at heq
  have hid : absJac (id : Plane → Plane) x = 1 := by
    unfold absJac
    rw [fderiv_id]
    change |LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane)| = 1
    rw [LinearMap.det_id, abs_one]
  rw [hid] at heq
  apply abs_pos.2
  intro h
  change (fderiv ℝ (f : Plane → Plane) x).det = 0 at h
  simp [absJac, h] at heq

private theorem absJac_iterate_pos (f : Plane ≃ₜ Plane)
    (hf : Differentiable ℝ (f : Plane → Plane))
    (hfi : Differentiable ℝ (f.symm : Plane → Plane)) (n : ℕ) (x : Plane) :
    0 < absJac ((⇑f)^[n]) x := by
  induction n generalizing x with
  | zero =>
    change 0 < absJac (Homeomorph.refl Plane) x
    exact absJac_pos_of_inverse (Homeomorph.refl Plane) differentiable_id differentiable_id x
  | succ n ih =>
    rw [Function.iterate_succ, absJac_comp ((hf.iterate n) _) (hf x)]
    exact mul_pos (ih _) (absJac_pos_of_inverse f hf hfi x)

private theorem differentiable_det_plane :
    Differentiable ℝ (fun f : Plane →L[ℝ] Plane => f.det) := by
  classical
  let b := Module.finBasis ℝ Plane
  let L : (Plane →L[ℝ] Plane) →ₗ[ℝ] Matrix _ _ ℝ :=
    (LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)
  have hL : Differentiable ℝ L := L.toContinuousLinearMap.differentiable
  have hEntry (i j) : Differentiable ℝ (fun f : Plane →L[ℝ] Plane => L f i j) := by
    let ev : Matrix _ _ ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun a => a i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ev.toContinuousLinearMap.differentiable.comp hL
  have hdet (f : Plane →L[ℝ] Plane) : f.det = Matrix.det (L f) :=
    (LinearMap.det_toMatrix b _).symm
  simp_rw [hdet, Matrix.det_apply']
  refine Differentiable.fun_sum fun σ _ => ?_
  apply Differentiable.fun_mul (differentiable_const _)
  have hprod (I : Finset (Fin (Module.finrank ℝ Plane))) :
      Differentiable ℝ (fun f : Plane →L[ℝ] Plane => ∏ i ∈ I, L f (σ i) i) := by
    induction I using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using (differentiable_const (1 : ℝ))
    | insert i I hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hEntry (σ i) i).fun_mul ih
  exact hprod Finset.univ

private theorem local_logJac_linear_bound (f : Plane ≃ₜ Plane)
    (hf : ContDiff ℝ 2 (f : Plane → Plane))
    (hfi : Differentiable ℝ (f.symm : Plane → Plane)) :
    ∃ C ≥ (0 : ℝ), ∃ r > (0 : ℝ), ∀ x ∈ Metric.ball (0 : Plane) r,
      |Real.log (absJac f x) - Real.log (absJac f 0)| ≤ C * ‖x‖ := by
  have hfd : Differentiable ℝ (f : Plane → Plane) := hf.differentiable (by decide)
  have hdd : Differentiable ℝ (fun x => (fderiv ℝ (f : Plane → Plane) x).det) :=
    differentiable_det_plane.comp ((hf.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero)
  have hlog : DifferentiableAt ℝ (fun x => Real.log (absJac f x)) 0 := by
    simp only [absJac, Real.log_abs]
    exact (Real.differentiableAt_log ((abs_pos.1 (absJac_pos_of_inverse f hfd hfi 0)))).comp
      0 (hdd 0)
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.1 hlog.isBigO_sub
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hC
  refine ⟨max C 0, le_max_right _ _, r, hr, fun x hx => ?_⟩
  have h := hball x hx
  simp only [Real.norm_eq_abs, sub_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x))

private theorem distortion_of_summable_bound (f : Plane ≃ₜ Plane)
    (hf : Differentiable ℝ (f : Plane → Plane))
    (hfi : Differentiable ℝ (f.symm : Plane → Plane)) {K : Set Plane}
    {a : ℕ → ℝ} (ha : Summable a) (ha0 : ∀ n, 0 ≤ a n)
    (hbound : ∀ n x, x ∈ K →
      |Real.log (absJac f (((⇑f)^[n]) x)) - Real.log (absJac f 0)| ≤ a n) :
    ∃ ε > (0 : ℝ), ∀ n x y, x ∈ K → y ∈ K →
      ε * absJac ((⇑f)^[n]) y ≤ absJac ((⇑f)^[n]) x := by
  have hp := absJac_pos_of_inverse f hf hfi
  have hpn := absJac_iterate_pos f hf hfi
  let l (n : ℕ) (x : Plane) := Real.log (absJac ((⇑f)^[n]) x)
  have hstep (n : ℕ) (x : Plane) :
      l (n + 1) x = Real.log (absJac f (((⇑f)^[n]) x)) + l n x := by
    change Real.log (absJac ((⇑f)^[n + 1]) x) = _
    rw [Function.iterate_succ', absJac_comp (hf _) ((hf.iterate n) _),
      Real.log_mul (hp _).ne' (hpn _ _).ne']
  have hsplit (x y : Plane) (hx : x ∈ K) (hy : y ∈ K) (n : ℕ) :
      l n y - l n x ≤ ∑ i ∈ Finset.range n, 2 * a i := by
    induction n with
    | zero =>
      have hid (z : Plane) : absJac id z = 1 := by
        unfold absJac
        rw [fderiv_id]
        change |LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane)| = 1
        rw [LinearMap.det_id, abs_one]
      simp [l, hid]
    | succ n ih =>
      rw [hstep n y, hstep n x, Finset.sum_range_succ]
      have hb₁ := (abs_le.1 (hbound n x hx)).1
      have hb₂ := (abs_le.1 (hbound n y hy)).2
      linarith
  refine ⟨Real.exp (-2 * ∑' i, a i), Real.exp_pos _, fun n x y hx hy => ?_⟩
  have hsum := ha.sum_le_tsum (Finset.range n) (fun i _ => ha0 i)
  have hb := hsplit x y hx hy n
  rw [← Finset.mul_sum] at hb
  have hexp := Real.exp_monotone (show -2 * (∑' i, a i) + l n y ≤ l n x by linarith)
  simpa only [Real.exp_add, l, Real.exp_log (hpn _ _)] using hexp

private theorem local_radial_contraction (f : Plane → Plane) (hf0 : f 0 = 0)
    (hf : DifferentiableAt ℝ f 0) (hnorm : ‖fderiv ℝ f 0‖ < 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∃ r > (0 : ℝ), ∀ x ∈ Metric.ball (0 : Plane) r,
      ‖f x‖ ≤ q * ‖x‖ := by
  let ε := (1 - ‖fderiv ℝ f 0‖) / 2
  let q := ‖fderiv ℝ f 0‖ + ε
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hq : 0 ≤ q := add_nonneg (norm_nonneg _) hε.le
  have hq1 : q < 1 := by dsimp [q, ε]; linarith
  have h := Asymptotics.isLittleO_iff.1
    (hasFDerivAt_iff_isLittleO_nhds_zero.1 hf.hasFDerivAt) hε
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h
  refine ⟨q, hq, hq1, r, hr, fun x hx => ?_⟩
  have hx' := hball x hx
  simp only [zero_add, hf0, sub_zero] at hx'
  calc
    ‖f x‖ = ‖(f x - fderiv ℝ f 0 x) + fderiv ℝ f 0 x‖ := by rw [sub_add_cancel]
    _ ≤ ‖f x - fderiv ℝ f 0 x‖ + ‖fderiv ℝ f 0 x‖ := norm_add_le _ _
    _ ≤ ε * ‖x‖ + ‖fderiv ℝ f 0‖ * ‖x‖ :=
      add_le_add hx' ((fderiv ℝ f 0).le_opNorm x)
    _ = q * ‖x‖ := by dsimp [q]; ring

private theorem norm_iterate_bound (f : Plane → Plane) {q r R : ℝ}
    (hq : 0 ≤ q) (hq1 : q < 1) (hR : 0 ≤ R) (hRr : R < r)
    (hf : ∀ x ∈ Metric.ball (0 : Plane) r, ‖f x‖ ≤ q * ‖x‖)
    {x : Plane} (hx : ‖x‖ ≤ R) (n : ℕ) :
    ‖f^[n] x‖ ≤ R * q ^ n := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ, ← mul_assoc, mul_comm (R * q ^ n) q]
    apply le_trans (hf _ ?_) (mul_le_mul_of_nonneg_left ih hq)
    simp only [Metric.mem_ball, dist_zero_right]
    exact (ih.trans (mul_le_of_le_one_right hR (pow_le_one₀ hq hq1.le))).trans_lt hRr

private theorem absJac_eq_one_of_fderiv_id (g : Plane → Plane)
    (h : fderiv ℝ g 0 = ContinuousLinearMap.id ℝ Plane) : absJac g 0 = 1 := by
  rw [absJac, h]
  change |LinearMap.det (LinearMap.id : Plane →ₗ[ℝ] Plane)| = 1
  rw [LinearMap.det_id, abs_one]

private theorem no_inward_curve_in_contracting_ball
    (f g : Plane ≃ₜ Plane) (hf : ContDiff ℝ 2 (f : Plane → Plane))
    (hfi : Differentiable ℝ (f.symm : Plane → Plane)) (hf0 : f 0 = 0)
    (hg : ContDiff ℝ 1 (g : Plane → Plane)) (hg0 : g 0 = 0)
    (hcomm : Function.Commute (f : Plane → Plane) g) (hunit : absJac g 0 = 1)
    (hqnorm : ‖fderiv ℝ (f : Plane → Plane) 0‖ < 1) :
    ∃ R > (0 : ℝ), ∀ S : Set Plane, IsSimpleClosedCurve S → 0 ∈ inside S →
      S ⊆ Metric.closedBall 0 R → ¬ g '' S ⊆ inside S := by
  have hfd : Differentiable ℝ (f : Plane → Plane) := hf.differentiable (by decide)
  obtain ⟨q, hq, hq1, r, hr, hradial⟩ := local_radial_contraction f hf0 (hfd 0) hqnorm
  obtain ⟨C, hC, s, hs, hlog⟩ := local_logJac_linear_bound f hf hfi
  let R := min r s / 2
  have hR : 0 < R := half_pos (lt_min hr hs)
  have hRr : R < r := (half_lt_self (lt_min hr hs)).trans_le (min_le_left _ _)
  have hRs : R < s := (half_lt_self (lt_min hr hs)).trans_le (min_le_right _ _)
  refine ⟨R, hR, fun S hS hS0 hSR hin => ?_⟩
  let K := closure (connectedComponentIn Sᶜ (0 : Plane))
  have hKB : K ⊆ Metric.closedBall (0 : Plane) R := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    apply inside_subset_closedBall hR.le hSR
    exact ⟨connectedComponentIn_subset _ _ hx, (connectedComponentIn_eq hx) ▸ hS0.2⟩
  have htrap : g '' K ⊆ K := by
    have ⟨γ, hc, _, hγ⟩ := hS
    have hcompact : IsCompact S := hγ ▸ isCompact_range hc
    have hconnected : IsConnected S := hγ ▸ isConnected_range hc
    exact (trapping_of_image_subset_component hcompact hconnected g hg0 hS0 hin).trans subset_closure
  have hgK (m : ℕ) {x : Plane} (hx : x ∈ K) : ((⇑g)^[m]) x ∈ K := by
    induction m with
    | zero => exact hx
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact htrap (mem_image_of_mem _ ih)
  have hnorm (n : ℕ) (x : Plane) (hx : x ∈ K) : ‖((⇑f)^[n]) x‖ ≤ R * q ^ n :=
    norm_iterate_bound f hq hq1 hR.le hRr hradial (by simpa [Metric.mem_closedBall, dist_zero_right] using hKB hx) n
  have hlimit (x : Plane) (hx : x ∈ K) :
      Tendsto (fun n : ℕ => ((⇑f)^[n]) x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => hnorm n x hx)
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).const_mul R
  have hsum : Summable (fun n : ℕ => (C * R) * q ^ n) :=
    (summable_geometric_of_lt_one hq hq1).mul_left (C * R)
  obtain ⟨ε, hε, hdist⟩ := distortion_of_summable_bound f hfd hfi (K := K) hsum
    (fun n => mul_nonneg (mul_nonneg hC hR.le) (pow_nonneg hq n))
    (fun n x hx => by
      have hnx := hnorm n x hx
      have hball : ((⇑f)^[n]) x ∈ Metric.ball 0 s := by
        simp only [Metric.mem_ball, dist_zero_right]
        exact (hnx.trans (mul_le_of_le_one_right hR.le (pow_le_one₀ hq hq1.le))).trans_lt hRs
      exact (hlog _ hball).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hnx hC))
  exact no_inward_jordan_curve_of_bounded_distortion hS f g hg0 hcomm hS0 hfd hg hunit
    hlimit hε (absJac_iterate_pos f hfd hfi) (fun n m x hx => hdist n x _ hx (hgK m hx)) hin

private theorem map_jordan (e : Plane ≃ₜ Plane) {S : Set Plane}
    (hS : IsSimpleClosedCurve S) : IsSimpleClosedCurve (e '' S) := by
  obtain ⟨γ, hγ, hi, rfl⟩ := hS
  exact ⟨e ∘ γ, e.continuous.comp hγ, e.injective.comp hi, Set.range_comp _ _⟩

private theorem no_inward_of_hyperbolic_iterate
    (f g : Plane ≃ₜ Plane) (hf : ContDiff ℝ 2 (f : Plane → Plane))
    (hfi : ContDiff ℝ 2 (f.symm : Plane → Plane))
    (hg : ContDiff ℝ 1 (g : Plane → Plane))
    (hcomm : Function.Commute (f : Plane → Plane) g) (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hunit : absJac g 0 = 1) {S c : Set Plane}
    (hc : IsSimpleClosedCurve c) (hc0 : 0 ∈ inside c) (hcS : c ⊆ S ∪ inside S)
    (hsmall : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (⇑f)^[n] '' S ⊆ Metric.ball 0 ε)
    {k : ℕ} (hk : ‖fderiv ℝ ((⇑f)^[k]) 0‖ < 1) :
    ¬ g '' c ⊆ inside c := by
  intro hin
  let e : Plane ≃ₜ Plane := f ^ k
  have he : ⇑e = (⇑f)^[k] := coe_homeomorph_pow f k
  have heinv : ⇑e.symm = (⇑f.symm)^[k] := by
    change ⇑((f ^ k)⁻¹) = _
    rw [← inv_pow]
    exact coe_homeomorph_pow f⁻¹ k
  have hpow {u : Plane → Plane} (hu : ContDiff ℝ 2 u) (n : ℕ) :
      ContDiff ℝ 2 (u^[n]) := by
    induction n with
    | zero => exact contDiff_id
    | succ n ih => exact ih.comp hu
  have heC : ContDiff ℝ 2 (e : Plane → Plane) := he ▸ hpow hf k
  have heiC : ContDiff ℝ 2 (e.symm : Plane → Plane) := heinv ▸ hpow hfi k
  have he0 : e 0 = 0 := by rw [show e 0 = (⇑f)^[k] 0 from congrFun he 0, Function.iterate_fixed hf0]
  have hEC : Function.Commute (e : Plane → Plane) g := he ▸ hcomm.iterate_left k
  obtain ⟨R, hR, hlocal⟩ := no_inward_curve_in_contracting_ball e g heC
    (heiC.differentiable (by decide)) he0 hg hg0 hEC hunit (he ▸ hk)
  obtain ⟨n, hn⟩ := (hsmall R hR).exists
  let F : Plane ≃ₜ Plane := f ^ n
  have hF : ⇑F = (⇑f)^[n] := coe_homeomorph_pow f n
  have hfS : F '' S ⊆ Metric.closedBall 0 R := by
    rw [hF]
    exact hn.trans Metric.ball_subset_closedBall
  have hcB : F '' c ⊆ Metric.closedBall 0 R := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hcS hx with hxS | hxS
    · exact hfS (mem_image_of_mem _ hxS)
    · exact inside_subset_closedBall hR.le hfS (mapped_mem_inside F hxS)
  have hF0 : F 0 = 0 := by
    rw [show F 0 = (⇑f)^[n] 0 from congrFun hF 0, Function.iterate_fixed hf0]
  have hFc0 : 0 ∈ inside (F '' c) := hF0 ▸ mapped_mem_inside F hc0
  apply hlocal (F '' c) (map_jordan F hc) hFc0 hcB
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [show g (F x) = F (g x) from hF ▸ (hcomm.symm.iterate_right n).eq x]
  exact mapped_mem_inside F (hin (mem_image_of_mem g hx))

private theorem absJac_le_one_of_topological_contraction
    (f : Plane ≃ₜ Plane) (hf : ContDiff ℝ 1 (f : Plane → Plane)) (hf0 : f 0 = 0)
    {S : Set Plane} (hS : IsSimpleClosedCurve S) (hS0 : 0 ∈ inside S)
    (hnest : f '' S ⊆ inside S)
    (hsmall : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (⇑f)^[n] '' S ⊆ Metric.ball 0 ε) :
    absJac f 0 ≤ 1 := by
  by_contra! h
  let a := (absJac f 0 + 1) / 2
  have ha : 1 < a := by dsimp [a]; linarith
  have hax : a < absJac f 0 := by dsimp [a]; linarith
  have hJ : Continuous (absJac (f : Plane → Plane)) :=
    (ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv one_ne_zero)).abs
  have hneigh : ∀ᶠ x in 𝓝 (0 : Plane), a < absJac f x :=
    hJ.continuousAt (Ioi_mem_nhds hax)
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.1 hneigh
  obtain ⟨n, hn⟩ := (hsmall (r / 2) (half_pos hr)).exists
  let F : Plane ≃ₜ Plane := f ^ n
  have hF : ⇑F = (⇑f)^[n] := coe_homeomorph_pow f n
  let T := F '' S
  have hT : IsSimpleClosedCurve T := map_jordan F hS
  have hT0 : 0 ∈ inside T := by
    have h' := mapped_mem_inside F hS0
    rw [hF, Function.iterate_fixed hf0] at h'
    simpa only [T, hF] using h'
  have hTN : f '' T ⊆ inside T := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have heq : f (F x) = F (f x) :=
      hF ▸ ((Function.Commute.refl (⇑f)).iterate_right n).eq x
    rw [heq]
    exact mapped_mem_inside F (hnest (mem_image_of_mem f hx))
  have hTB : T ⊆ Metric.closedBall (0 : Plane) (r / 2) := by
    change F '' S ⊆ _
    rw [hF]
    exact hn.trans Metric.ball_subset_closedBall
  let D := connectedComponentIn Tᶜ (0 : Plane)
  have hD0 : 0 ∈ D := mem_connectedComponentIn hT0.1
  have hDb : Bornology.IsBounded D := hT0.2
  obtain ⟨γ, hc, _, hγ⟩ := hT
  have hcompact : IsCompact T := hγ ▸ isCompact_range hc
  have hconnected : IsConnected T := hγ ▸ isConnected_range hc
  have hD : IsOpen D := hcompact.isClosed.isOpen_compl.connectedComponentIn
  have htrap : f '' D ⊆ D := (image_mono subset_closure).trans
    (trapping_of_image_subset_component hcompact hconnected f hf0 hT0 hTN)
  have hDinside : D ⊆ inside T := fun x hx =>
    ⟨connectedComponentIn_subset _ _ hx, (connectedComponentIn_eq hx) ▸ hT0.2⟩
  have hm : ENNReal.ofReal a * volume D ≤ volume (f '' D) := by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hD.measurableSet
      (fun x _ => ((hf.differentiable one_ne_zero x).hasFDerivAt).hasFDerivWithinAt)
      f.injective.injOn, ← setLIntegral_const]
    apply setLIntegral_mono' hD.measurableSet
    intro x hx
    have hmem := inside_subset_closedBall (half_pos hr).le hTB (hDinside hx)
    have hxr : x ∈ Metric.ball 0 r :=
      Metric.closedBall_subset_ball (half_lt_self hr) hmem
    exact ENNReal.ofReal_le_ofReal (hB x hxr).le
  have hvolpos := hD.measure_pos volume ⟨0, hD0⟩
  have hvolfin : volume D ≠ ⊤ :=
    ((measure_mono (subset_closure : D ⊆ closure D)).trans_lt hDb.isCompact_closure.measure_lt_top).ne
  have hlt : 1 * volume D < ENNReal.ofReal a * volume D :=
    ENNReal.mul_lt_mul_left hvolpos.ne' hvolfin (ENNReal.one_lt_ofReal.2 ha)
  rw [one_mul] at hlt
  exact hlt.not_ge (hm.trans (measure_mono htrap))

/-- Area contraction without a strictly contracting linear iterate.
The obstruction is the possible persistence of a neutral direction. -/
def H1 : Prop :=
  ∀ f g : Plane ≃ₜ Plane,
    ContDiff ℝ 2 f → ContDiff ℝ 2 f.symm → ContDiff ℝ 2 g → ContDiff ℝ 2 g.symm →
    Function.Commute (⇑f) (⇑g) → f 0 = 0 → g 0 = 0 →
    fderiv ℝ (⇑g) 0 = ContinuousLinearMap.id ℝ Plane →
    |(fderiv ℝ (⇑f) 0).det| < 1 →
    (∀ k : ℕ, 1 ≤ ‖fderiv ℝ ((⇑f)^[k]) 0‖) →
    ∀ S : Set Plane, IsSimpleClosedCurve S → 0 ∈ inside S →
      (∀ x ∈ S, g x = x) → f '' S ⊆ inside S →
      (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (⇑f)^[n] '' S ⊆ Metric.ball 0 ε) →
    ∀ c : Set Plane, IsSimpleClosedCurve c → 0 ∈ inside c →
      c ⊆ (S ∪ inside S) \ inside (f '' S) → ¬ g '' c ⊆ inside c

/-- The remaining case in which the linear part of the attracting map
preserves area at the origin. -/
def H2 : Prop :=
  ∀ f g : Plane ≃ₜ Plane,
    ContDiff ℝ 2 f → ContDiff ℝ 2 f.symm → ContDiff ℝ 2 g → ContDiff ℝ 2 g.symm →
    Function.Commute (⇑f) (⇑g) → f 0 = 0 → g 0 = 0 →
    fderiv ℝ (⇑g) 0 = ContinuousLinearMap.id ℝ Plane →
    |(fderiv ℝ (⇑f) 0).det| = 1 →
    ∀ S : Set Plane, IsSimpleClosedCurve S → 0 ∈ inside S →
      (∀ x ∈ S, g x = x) → f '' S ⊆ inside S →
      (∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, (⇑f)^[n] '' S ⊆ Metric.ball 0 ε) →
    ∀ c : Set Plane, IsSimpleClosedCurve c → 0 ∈ inside c →
      c ⊆ (S ∪ inside S) \ inside (f '' S) → ¬ g '' c ⊆ inside c

theorem main : H1 → H2 → type_of% @OMA.S_mo_168550.main := by
  intro h1 h2 f g hf hfi hg hgi hcomm hf0 hg0 U _ _ hU hInter S hS hSU hS0 hfixed hnest
    c hc hc0 hcS
  have hScompact : IsCompact S := by
    obtain ⟨γ, hγ, _, rfl⟩ := hS
    exact isCompact_range hγ
  have hsmall := forward_images_small f hU hInter hSU hScompact hnest
  have hg1 : ContDiff ℝ 1 (g : Plane → Plane) := hg.of_le (by decide)
  have hf1 : ContDiff ℝ 1 (f : Plane → Plane) := hf.of_le (by decide)
  have hgid : fderiv ℝ (g : Plane → Plane) 0 = ContinuousLinearMap.id ℝ Plane := by
    apply derivative_eq_id_of_small_surrounding_fixed_sets g hg0 (hg1.differentiable one_ne_zero 0)
    intro r hr
    obtain ⟨n, hn⟩ := (hsmall r hr).exists
    refine ⟨(⇑f)^[n] '' S, ?_, hn, ?_⟩
    · have h := mapped_mem_inside (f ^ n) hS0
      rwa [coe_homeomorph_pow, Function.iterate_fixed hf0] at h
    · rintro _ ⟨x, hx, rfl⟩
      rw [((show Function.Commute (⇑f) (⇑g) from hcomm).symm.iterate_right n).eq, hfixed x hx]
  by_cases hex : ∃ k : ℕ, ‖fderiv ℝ ((⇑f)^[k]) 0‖ < 1
  · obtain ⟨k, hk⟩ := hex
    exact no_inward_of_hyperbolic_iterate f g hf hfi hg1 hcomm hf0 hg0
      (absJac_eq_one_of_fderiv_id g hgid) hc hc0
      (hcS.trans sdiff_subset) hsmall hk
  · push Not at hex
    have hvol := absJac_le_one_of_topological_contraction f hf1 hf0 hS hS0 hnest hsmall
    change |(fderiv ℝ (⇑f) 0).det| ≤ 1 at hvol
    rcases lt_or_eq_of_le hvol with hlt | heq
    · exact h1 f g hf hfi hg hgi hcomm hf0 hg0 hgid hlt hex S hS hS0 hfixed hnest hsmall c hc hc0 hcS
    · exact h2 f g hf hfi hg hgi hcomm hf0 hg0 hgid heq S hS hS0 hfixed hnest hsmall c hc hc0 hcS

end OMA.R_mo_168550_R1
