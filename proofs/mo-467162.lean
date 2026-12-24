-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_467162
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Zorn
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Regular

open Set Topology Filter MeasureTheory

namespace Mo467162

/-! ### Part 1: Local connectedness from finite 1D Hausdorff measure of the frontier -/

private lemma boundary_bumping {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [ConnectedSpace X] {A : Set X} (hA : IsClosed A) (hAne : A ≠ univ) {a : X} (ha : a ∈ A) :
    (connectedComponentIn A a ∩ frontier A).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA.isCompact
  let a' : ↥A := ⟨a, ha⟩
  let F : Set ↥A := Subtype.val ⁻¹' frontier A
  have hF_closed : IsClosed F := isClosed_frontier.preimage continuous_subtype_val
  have hdisj : F ∩ ⋂ s : { s : Set ↥A // IsClopen s ∧ a' ∈ s }, s.1 = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen a']
    ext ⟨z, hz⟩
    simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and, F]
    intro hzF hzC
    have hzIn : z ∈ connectedComponentIn A a := by
      rw [connectedComponentIn_eq_image ha]
      exact ⟨⟨z, hz⟩, hzC, rfl⟩
    exact Set.eq_empty_iff_forall_notMem.mp h z ⟨hzIn, hzF⟩
  obtain ⟨t, ht⟩ := hF_closed.isCompact.elim_finite_subfamily_closed
    (fun s : { s : Set ↥A // IsClopen s ∧ a' ∈ s } => s.1) (fun s => s.2.1.isClosed) hdisj
  let U' : Set ↥A := ⋂ s ∈ t, s.1
  have hU'_clopen : IsClopen U' := isClopen_biInter_finset fun s _ => s.2.1
  have ha'_U' : a' ∈ U' := mem_iInter₂.mpr fun s _ => s.2.2
  let U : Set X := Subtype.val '' U'
  have hU_sub_int : U ⊆ interior A := by
    rintro z ⟨⟨w, hw⟩, hwU', rfl⟩
    have hw_notF : (⟨w, hw⟩ : ↥A) ∉ F := by
      intro hwF
      exact Set.eq_empty_iff_forall_notMem.mp ht ⟨w, hw⟩ ⟨hwF, hwU'⟩
    have hw_notfr : w ∉ frontier A := hw_notF
    rw [hA.frontier_eq] at hw_notfr
    by_contra hw_nint
    exact hw_notfr ⟨hw, hw_nint⟩
  have hU_closed : IsClosed U := hA.isClosedEmbedding_subtypeVal.isClosedMap U' hU'_clopen.isClosed
  have hU_open : IsOpen U := by
    obtain ⟨V, hV_open, hVU'⟩ := isOpen_induced_iff.mp hU'_clopen.isOpen
    have hU_eq : U = V ∩ interior A := by
      ext z
      constructor
      · rintro hz
        refine ⟨?_, hU_sub_int hz⟩
        rcases hz with ⟨⟨w, hw⟩, hwU', rfl⟩
        rw [← hVU'] at hwU'
        exact hwU'
      · rintro ⟨hzV, hzInt⟩
        have hzA : z ∈ A := interior_subset hzInt
        refine ⟨⟨z, hzA⟩, ?_, rfl⟩
        rw [← hVU']
        exact hzV
    rw [hU_eq]
    exact hV_open.inter isOpen_interior
  have hU_univ : U = univ := IsClopen.eq_univ ⟨hU_closed, hU_open⟩ ⟨a, ⟨a', ha'_U', rfl⟩⟩
  have hA_univ : A = univ :=
    eq_univ_of_univ_subset (hU_univ ▸ (hU_sub_int.trans interior_subset))
  exact hAne hA_univ

private noncomputable def circleParam (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (θ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  p + WithLp.toLp 2 ![t * Real.cos θ, t * Real.sin θ]

private lemma continuous_circleParam (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Continuous (circleParam p t) := by
  unfold circleParam
  refine continuous_const.add ?_
  have hpi : Continuous (fun θ : ℝ => (![t * Real.cos θ, t * Real.sin θ] : Fin 2 → ℝ)) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_const.mul Real.continuous_cos
    · exact continuous_const.mul Real.continuous_sin
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 => ℝ)).comp hpi

private lemma dist_circleParam (p : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    dist (circleParam p t θ) p = t := by
  unfold circleParam
  rw [dist_eq_norm, add_sub_cancel_left]
  have hsq : ‖WithLp.toLp 2 ![t * Real.cos θ, t * Real.sin θ]‖ ^ 2 = t ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs,
      sq_abs]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hn : 0 ≤ ‖WithLp.toLp 2 ![t * Real.cos θ, t * Real.sin θ]‖ := norm_nonneg _
  nlinarith

private lemma circleParam_add_int_two_pi (p : EuclideanSpace ℝ (Fin 2)) (t θ : ℝ) (k : ℤ) :
    circleParam p t (θ + k * (2 * Real.pi)) = circleParam p t θ := by
  unfold circleParam
  congr 1
  ext i
  fin_cases i
  · simp [Real.cos_add_int_mul_two_pi]
  · simp [Real.sin_add_int_mul_two_pi]

private lemma exists_circleParam_eq (p : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : dist z p = t) :
    ∃ θ : ℝ, circleParam p t θ = z := by
  let v : EuclideanSpace ℝ (Fin 2) := z - p
  have hv_norm : ‖v‖ = t := by simpa [v, dist_eq_norm] using hz
  let c : ℂ := ⟨v 0, v 1⟩
  have hc_norm : ‖c‖ = t := by
    have hv_sq : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_two]
    have hc_sq : ‖c‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hcn : 0 ≤ ‖c‖ := norm_nonneg c
    nlinarith
  refine ⟨c.arg, ?_⟩
  unfold circleParam
  have h1 : t * Real.cos c.arg = v 0 := by
    rw [← hc_norm]
    exact Complex.norm_mul_cos_arg c
  have h2 : t * Real.sin c.arg = v 1 := by
    rw [← hc_norm]
    exact Complex.norm_mul_sin_arg c
  ext i
  fin_cases i
  · simp [v, h1]
  · simp [v, h2]

private lemma exists_circleParam_ge (p : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : dist z p = t) (θ₀ : ℝ) :
    ∃ θ₁ : ℝ, θ₀ ≤ θ₁ ∧ circleParam p t θ₁ = z := by
  obtain ⟨θ, hθ⟩ := exists_circleParam_eq p ht hz
  let k : ℤ := ⌈(θ₀ - θ) / (2 * Real.pi)⌉
  refine ⟨θ + k * (2 * Real.pi), ?_, ?_⟩
  · have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hk : (θ₀ - θ) / (2 * Real.pi) ≤ k := Int.le_ceil _
    have hk' : θ₀ - θ ≤ k * (2 * Real.pi) := (div_le_iff₀ hpi).mp hk
    linarith
  · rw [circleParam_add_int_two_pi, hθ]

private lemma isConnected_sphere_plane (p : EuclideanSpace ℝ (Fin 2)) {t : ℝ} (ht : 0 ≤ t) :
    IsConnected (Metric.sphere p t) := by
  have himg : circleParam p t '' univ = Metric.sphere p t := by
    ext z
    simp only [mem_image, mem_univ, true_and, Metric.mem_sphere]
    constructor
    · rintro ⟨θ, rfl⟩
      exact dist_circleParam p ht θ
    · intro hz
      exact exists_circleParam_eq p ht hz
  rw [← himg]
  exact isConnected_univ.image (circleParam p t) (continuous_circleParam p t).continuousOn

private lemma exists_frontier_on_sphere {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsClosed K)
    (p : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    {x₁ x₂ : EuclideanSpace ℝ (Fin 2)}
    (hx₁ : x₁ ∈ K ∩ Metric.closedBall p r) (hx₂ : x₂ ∈ K ∩ Metric.closedBall p r)
    (hdisj : Disjoint (connectedComponentIn (K ∩ Metric.closedBall p r) x₁)
      (connectedComponentIn (K ∩ Metric.closedBall p r) x₂))
    (hx₁_lt : dist x₁ p < r / 2) (hx₂_lt : dist x₂ p < r / 2)
    (hy₁ : ∃ y₁ ∈ connectedComponentIn (K ∩ Metric.closedBall p r) x₁, dist y₁ p = r)
    (hy₂ : ∃ y₂ ∈ connectedComponentIn (K ∩ Metric.closedBall p r) x₂, dist y₂ p = r)
    {t : ℝ} (ht : t ∈ Ioo (r / 2) r) :
    ∃ q ∈ connectedComponentIn (K ∩ Metric.closedBall p r) x₁ ∩ frontier K, dist q p = t := by
  set A := K ∩ Metric.closedBall p r
  set C₁ := connectedComponentIn A x₁
  set C₂ := connectedComponentIn A x₂
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hC₁_conn : IsPreconnected C₁ := isPreconnected_connectedComponentIn
  have hC₂_conn : IsPreconnected C₂ := isPreconnected_connectedComponentIn
  have hdist_cont : Continuous (fun z : EuclideanSpace ℝ (Fin 2) => dist z p) :=
    continuous_id.dist continuous_const
  obtain ⟨y₁, hy₁C, hy₁r⟩ := hy₁
  obtain ⟨y₂, hy₂C, hy₂r⟩ := hy₂
  have hz₁_ex : t ∈ (fun z => dist z p) '' C₁ := by
    apply hC₁_conn.intermediate_value (mem_connectedComponentIn hx₁) hy₁C hdist_cont.continuousOn
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨z₁, hz₁C, hz₁t⟩ := hz₁_ex
  have hz₂_ex : t ∈ (fun z => dist z p) '' C₂ := by
    apply hC₂_conn.intermediate_value (mem_connectedComponentIn hx₂) hy₂C hdist_cont.continuousOn
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨z₂, hz₂C, hz₂t⟩ := hz₂_ex
  have hnot_sub : ¬ Metric.sphere p t ⊆ K := by
    intro hsub
    have hsubA : Metric.sphere p t ⊆ A := by
      intro z hz
      exact ⟨hsub hz, by rw [Metric.mem_closedBall, Metric.mem_sphere.mp hz]; linarith [ht.2]⟩
    have hsphere_conn := isConnected_sphere_plane p ht0
    have hsubC₁ : Metric.sphere p t ⊆ C₁ := by
      have hz₁_eq : C₁ = connectedComponentIn A z₁ := connectedComponentIn_eq hz₁C
      rw [hz₁_eq]
      exact hsphere_conn.isPreconnected.subset_connectedComponentIn hz₁t hsubA
    have hz₂_in_C₁ : z₂ ∈ C₁ := hsubC₁ hz₂t
    exact Set.disjoint_left.mp hdisj hz₂_in_C₁ hz₂C
  obtain ⟨w, hw_sph, hw_notK⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨θ₀, hθ₀⟩ := exists_circleParam_eq p ht0 hz₁t
  obtain ⟨θ₁, hθ₀₁, hθ₁⟩ := exists_circleParam_ge p ht0 (Metric.mem_sphere.mp hw_sph) θ₀
  let S : Set ℝ := { s ∈ Icc θ₀ θ₁ | ∀ u ∈ Icc θ₀ s, circleParam p t u ∈ K }
  have hθ₀_S : θ₀ ∈ S := by
    refine ⟨⟨le_rfl, hθ₀₁⟩, fun u hu => ?_⟩
    have hu_eq : u = θ₀ := le_antisymm hu.2 hu.1
    rw [hu_eq, hθ₀]
    exact (connectedComponentIn_subset A x₁ hz₁C).1
  have hS_bdd : BddAbove S := ⟨θ₁, fun s hs => hs.1.2⟩
  let sStar : ℝ := sSup S
  have hθ₀_le : θ₀ ≤ sStar := le_csSup hS_bdd hθ₀_S
  have hsStar_le : sStar ≤ θ₁ := csSup_le ⟨θ₀, hθ₀_S⟩ fun s hs => hs.1.2
  have hIco_K : ∀ u ∈ Ico θ₀ sStar, circleParam p t u ∈ K := by
    intro u hu
    obtain ⟨s, hsS, hus⟩ := (lt_csSup_iff hS_bdd ⟨θ₀, hθ₀_S⟩).mp hu.2
    exact hsS.2 u ⟨hu.1, le_of_lt hus⟩
  have hsStar_K : circleParam p t sStar ∈ K := by
    by_cases hEq : θ₀ = sStar
    · rw [← hEq, hθ₀]
      exact (connectedComponentIn_subset A x₁ hz₁C).1
    · have hlt : θ₀ < sStar := lt_of_le_of_ne hθ₀_le hEq
      have hs_cl : sStar ∈ closure (Ico θ₀ sStar) := by
        rw [closure_Ico hlt.ne]
        exact right_mem_Icc.mpr hθ₀_le
      have himg_cl : circleParam p t sStar ∈ closure (circleParam p t '' Ico θ₀ sStar) :=
        image_closure_subset_closure_image (continuous_circleParam p t) (mem_image_of_mem _ hs_cl)
      have hsub_K : closure (circleParam p t '' Ico θ₀ sStar) ⊆ K :=
        hK.closure_subset_iff.mpr (by rintro _ ⟨u, hu, rfl⟩; exact hIco_K u hu)
      exact hsub_K himg_cl
  have hIcc_A : circleParam p t '' Icc θ₀ sStar ⊆ A := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · exact hsStar_K
      · exact hIco_K u ⟨hu.1, hlt⟩
    · rw [Metric.mem_closedBall, dist_circleParam p ht0 u]
      linarith [ht.2]
  have hIcc_C₁ : circleParam p t '' Icc θ₀ sStar ⊆ C₁ := by
    have hconn : IsPreconnected (circleParam p t '' Icc θ₀ sStar) :=
      isPreconnected_Icc.image (circleParam p t) (continuous_circleParam p t).continuousOn
    have hz₁_eq : C₁ = connectedComponentIn A z₁ := connectedComponentIn_eq hz₁C
    rw [hz₁_eq]
    exact hconn.subset_connectedComponentIn ⟨θ₀, ⟨le_rfl, hθ₀_le⟩, hθ₀⟩ hIcc_A
  refine ⟨circleParam p t sStar, ⟨hIcc_C₁ ⟨sStar, ⟨hθ₀_le, le_rfl⟩, rfl⟩, ?_⟩,
    dist_circleParam p ht0 sStar⟩
  rw [hK.frontier_eq]
  refine ⟨hsStar_K, ?_⟩
  intro hint
  have hsStar_lt : sStar < θ₁ := by
    rcases eq_or_lt_of_le hsStar_le with hEq | hlt
    · exfalso
      rw [hEq, hθ₁] at hsStar_K
      exact hw_notK hsStar_K
    · exact hlt
  have hnhds : (circleParam p t) ⁻¹' interior K ∈ 𝓝 sStar :=
    (continuous_circleParam p t).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp hnhds
  let s' : ℝ := min θ₁ (sStar + δ / 2)
  have hsStar_lt_s' : sStar < s' := lt_min hsStar_lt (by linarith)
  have hs'_S : s' ∈ S := by
    refine ⟨⟨le_trans hθ₀_le (le_of_lt hsStar_lt_s'), min_le_left _ _⟩, fun u hu => ?_⟩
    by_cases hu_le : u ≤ sStar
    · rcases eq_or_lt_of_le hu_le with rfl | hlt
      · exact hsStar_K
      · exact hIco_K u ⟨hu.1, hlt⟩
    · push Not at hu_le
      have hu_ball : u ∈ Metric.ball sStar δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        have : s' ≤ sStar + δ / 2 := min_le_right _ _
        linarith [hu.2]
      exact interior_subset (hδ hu_ball)
  have hs'_le : s' ≤ sStar := le_csSup hS_bdd hs'_S
  linarith

private lemma locallyConnectedSpace_of_hausdorffMeasure_frontier_lt_top
    {K : Set (EuclideanSpace ℝ (Fin 2))} (hK_comp : IsCompact K) (hK_conn : IsConnected K)
    (hK_meas : Measure.hausdorffMeasure 1 (frontier K) < ⊤) :
    LocallyConnectedSpace ↥K := by
  have hK_closed : IsClosed K := hK_comp.isClosed
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp
  have : ConnectedSpace ↥K := isConnected_iff_connectedSpace.mp hK_conn
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro p U hU
  obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp hU
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε_pos
  set A : Set (EuclideanSpace ℝ (Fin 2)) := K ∩ Metric.closedBall p.1 r
  set C₀ : Set (EuclideanSpace ℝ (Fin 2)) := connectedComponentIn A p.1
  have hA_closed : IsClosed A := hK_closed.inter Metric.isClosed_closedBall
  have hpA : p.1 ∈ A := ⟨p.2, Metric.mem_closedBall_self hr.le⟩
  have hC₀_sub_U : Subtype.val ⁻¹' C₀ ⊆ U := by
    intro z hz
    apply hε
    rw [Metric.mem_ball, Subtype.dist_eq]
    have hzA : z.1 ∈ A := connectedComponentIn_subset A p.1 hz
    have hle : dist z.1 p.1 ≤ r := Metric.mem_closedBall.mp hzA.2
    linarith [show r = ε / 2 from rfl]
  have hC₀_preconn : IsPreconnected (Subtype.val ⁻¹' C₀ : Set ↥K) := by
    have himg : Subtype.val '' (Subtype.val ⁻¹' C₀ : Set ↥K) = C₀ := by
      rw [Set.image_preimage_eq_iff, Subtype.range_coe_subtype]
      exact (connectedComponentIn_subset A p.1).trans inter_subset_left
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image (s := Subtype.val ⁻¹' C₀)).mp
      (himg.symm ▸ isPreconnected_connectedComponentIn)
  suffices hnhds : Subtype.val ⁻¹' C₀ ∈ 𝓝 p from ⟨Subtype.val ⁻¹' C₀, hnhds, hC₀_preconn, hC₀_sub_U⟩
  by_contra hnot_nhds
  have hA_ne_K : A ≠ K := by
    intro hEq
    have hC₀_K : C₀ = K := by
      rw [show C₀ = connectedComponentIn A p.1 from rfl, hEq]
      exact Subset.antisymm (connectedComponentIn_subset K p.1)
        (hK_conn.isPreconnected.subset_connectedComponentIn hpA.1 subset_rfl)
    have hpre : (Subtype.val ⁻¹' C₀ : Set ↥K) = univ := by
      ext z
      simp [hC₀_K]
    rw [hpre] at hnot_nhds
    exact hnot_nhds Filter.univ_mem
  have hA_sub_ne : (Subtype.val ⁻¹' A : Set ↥K) ≠ univ := by
    intro hEq
    apply hA_ne_K
    refine Subset.antisymm inter_subset_left fun z hz => ?_
    have : (⟨z, hz⟩ : ↥K) ∈ Subtype.val ⁻¹' A := hEq.symm ▸ mem_univ _
    exact this
  have hex_outside : ∀ δ > 0, ∃ x ∈ K ∩ Metric.ball p.1 δ, x ∉ C₀ := by
    intro δ hδ
    by_contra hall
    push Not at hall
    apply hnot_nhds
    rw [Metric.mem_nhds_iff]
    refine ⟨δ, hδ, fun z hz => ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq] at hz
    exact hall z.1 ⟨z.2, hz⟩
  have hcomp_closed : ∀ z ∈ A, IsClosed (connectedComponentIn A z) := by
    intro z hz
    rw [connectedComponentIn_eq_image hz]
    exact hA_closed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  -- Build pairwise disjoint sequence of points in K ∩ ball p (r/2) outside C₀
  have hstep : ∀ (xs : List (EuclideanSpace ℝ (Fin 2))),
      (∀ x ∈ xs, x ∈ K ∩ Metric.ball p.1 (r / 2) ∧ x ∉ C₀) →
      ∃ x ∈ K ∩ Metric.ball p.1 (r / 2), x ∉ C₀ ∧ ∀ y ∈ xs, x ∉ connectedComponentIn A y := by
    intro xs hxs
    let B : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ y ∈ xs, connectedComponentIn A y
    have hB_closed : IsClosed B := by
      refine xs.finite_toSet.isClosed_biUnion fun y hy => ?_
      have hy_prop := hxs y hy
      refine hcomp_closed y ⟨hy_prop.1.1, ?_⟩
      rw [Metric.mem_closedBall]
      linarith [Metric.mem_ball.mp hy_prop.1.2]
    have hp_notB : p.1 ∉ B := by
      simp only [B, mem_iUnion, exists_prop, not_exists, not_and]
      intro y hy hp_in
      have hy_prop := hxs y hy
      have hy_in_C₀ : y ∈ C₀ := by
        have hyA : y ∈ A := ⟨hy_prop.1.1, by
          rw [Metric.mem_closedBall]; linarith [Metric.mem_ball.mp hy_prop.1.2]⟩
        rw [show C₀ = connectedComponentIn A p.1 from rfl, ← connectedComponentIn_eq hp_in]
        exact mem_connectedComponentIn hyA
      exact hy_prop.2 hy_in_C₀
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.mp hB_closed.isOpen_compl p.1 hp_notB
    obtain ⟨x, hx, hx_notC₀⟩ := hex_outside (min (r / 2) δ) (lt_min (half_pos hr) hδ_pos)
    refine ⟨x, ⟨hx.1, Metric.ball_subset_ball (min_le_left _ _) hx.2⟩, hx_notC₀, ?_⟩
    intro y hy hx_in
    have hx_notB : x ∉ B := hδ (Metric.ball_subset_ball (min_le_right _ _) hx.2)
    exact hx_notB (mem_biUnion hy hx_in)
  have hbuildList : ∀ n : ℕ, ∃ xs : List (EuclideanSpace ℝ (Fin 2)),
      xs.length = n ∧
      (∀ x ∈ xs, x ∈ K ∩ Metric.ball p.1 (r / 2) ∧ x ∉ C₀) ∧
      xs.Pairwise (fun x y => y ∉ connectedComponentIn A x) := by
    intro n
    induction n with
    | zero => exact ⟨[], rfl, by simp, List.Pairwise.nil⟩
    | succ n ih =>
      obtain ⟨prev, hlen, hmem, hpw⟩ := ih
      obtain ⟨x, hx, hx_notC₀, hx_disj⟩ := hstep prev hmem
      refine ⟨prev ++ [x], by simp [hlen], ?_, ?_⟩
      · intro z hz
        rw [List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact hmem z hz
        · exact ⟨hx, hx_notC₀⟩
      · rw [List.pairwise_append]
        refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
        intro y hy z hz
        rw [List.mem_singleton] at hz
        subst hz
        exact hx_disj y hy
  -- For any N, build N + 1 pairwise disjoint components to get N * (r / 2) ≤ μH[1](frontier K)
  have hbound : ∀ N : ℕ, (N : ENNReal) * ENNReal.ofReal (r / 2) ≤
      Measure.hausdorffMeasure 1 (frontier K) := by
    intro N
    obtain ⟨L, hL_len, hL_mem, hL_pw⟩ := hbuildList (N + 1)
    let x : Fin (N + 1) → EuclideanSpace ℝ (Fin 2) := fun i => L[i.1]'(by rw [hL_len]; exact i.2)
    have hx_mem : ∀ i, x i ∈ K ∩ Metric.ball p.1 (r / 2) ∧ x i ∉ C₀ := fun i =>
      hL_mem (x i) (List.getElem_mem _)
    have hx_A : ∀ i, x i ∈ A := fun i =>
      ⟨(hx_mem i).1.1, by rw [Metric.mem_closedBall]; linarith [Metric.mem_ball.mp (hx_mem i).1.2]⟩
    let C : Fin (N + 1) → Set (EuclideanSpace ℝ (Fin 2)) := fun i => connectedComponentIn A (x i)
    have hC_disj : Pairwise fun i j => Disjoint (C i) (C j) := by
      intro i j hij
      wlog hlt : i < j generalizing i j
      · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
      have hnot : x j ∉ C i := by
        exact List.pairwise_iff_getElem.mp hL_pw i.1 j.1
          (by rw [hL_len]; exact i.2) (by rw [hL_len]; exact j.2) hlt
      exact Set.disjoint_left.mpr fun z hz1 hz2 => by
        have hEq : C i = C j := (connectedComponentIn_eq hz1).trans (connectedComponentIn_eq hz2).symm
        exact hnot (hEq ▸ mem_connectedComponentIn (hx_A j))
    have hC_sphere : ∀ i, ∃ y ∈ C i, dist y p.1 = r := by
      intro i
      have hA'_closed : IsClosed (Subtype.val ⁻¹' A : Set ↥K) :=
        hA_closed.preimage continuous_subtype_val
      have hxi' : (⟨x i, (hx_mem i).1.1⟩ : ↥K) ∈ Subtype.val ⁻¹' A := hx_A i
      obtain ⟨y, hyC, hyFr⟩ := boundary_bumping hA'_closed hA_sub_ne hxi'
      have hyC_in : y.1 ∈ C i := by
        have hsub : Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' A) (⟨x i, (hx_mem i).1.1⟩ : ↥K) ⊆ C i := by
          have hconn : IsPreconnected (Subtype.val '' connectedComponentIn (Subtype.val ⁻¹' A) (⟨x i, (hx_mem i).1.1⟩ : ↥K)) :=
            isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
          refine hconn.subset_connectedComponentIn ⟨⟨x i, (hx_mem i).1.1⟩, mem_connectedComponentIn hxi', rfl⟩ ?_
          rintro _ ⟨z, hz, rfl⟩
          exact connectedComponentIn_subset (Subtype.val ⁻¹' A) _ hz
        exact hsub ⟨y, hyC, rfl⟩
      refine ⟨y.1, hyC_in, ?_⟩
      have hyA : y.1 ∈ A := connectedComponentIn_subset A (x i) hyC_in
      have hy_le : dist y.1 p.1 ≤ r := Metric.mem_closedBall.mp hyA.2
      by_contra hne
      have hy_lt : dist y.1 p.1 < r := lt_of_le_of_ne hy_le hne
      rw [hA'_closed.frontier_eq] at hyFr
      apply hyFr.2
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
      refine ⟨r - dist y.1 p.1, sub_pos.mpr hy_lt, fun z hz => ?_⟩
      rw [Metric.mem_ball, Subtype.dist_eq] at hz
      refine ⟨z.2, ?_⟩
      rw [Metric.mem_closedBall]
      have htri := dist_triangle z.1 y.1 p.1
      linarith
    have hC_meas_ge : ∀ i : Fin N, ENNReal.ofReal (r / 2) ≤
        Measure.hausdorffMeasure 1 (C i.castSucc ∩ frontier K) := by
      intro i
      let i₁ : Fin (N + 1) := i.castSucc
      let i₂ : Fin (N + 1) := Fin.last N
      have hne12 : i₁ ≠ i₂ := ne_of_lt i.castSucc_lt_last
      have hIoo_sub : Ioo (r / 2) r ⊆ (fun q => dist q p.1) '' (C i₁ ∩ frontier K) := by
        intro t ht
        obtain ⟨q, hq, hqt⟩ := exists_frontier_on_sphere hK_closed p.1 hr (hx_A i₁) (hx_A i₂)
          (hC_disj hne12) (Metric.mem_ball.mp (hx_mem i₁).1.2)
          (Metric.mem_ball.mp (hx_mem i₂).1.2) (hC_sphere i₁) (hC_sphere i₂) ht
        exact ⟨q, hq, hqt⟩
      have hlip : LipschitzWith 1 (fun q : EuclideanSpace ℝ (Fin 2) => dist q p.1) :=
        LipschitzWith.dist_left p.1
      calc ENNReal.ofReal (r / 2)
          = ENNReal.ofReal (r - r / 2) := by congr 1; ring
        _ = volume (Ioo (r / 2) r) := Real.volume_Ioo.symm
        _ = Measure.hausdorffMeasure 1 (Ioo (r / 2) r) := by rw [MeasureTheory.hausdorffMeasure_real]
        _ ≤ Measure.hausdorffMeasure 1 ((fun q => dist q p.1) '' (C i₁ ∩ frontier K)) :=
            measure_mono hIoo_sub
        _ ≤ ((1 : NNReal) : ENNReal) ^ (1 : ℝ) * Measure.hausdorffMeasure 1 (C i₁ ∩ frontier K) :=
            hlip.hausdorffMeasure_image_le zero_le_one _
        _ = Measure.hausdorffMeasure 1 (C i₁ ∩ frontier K) := by simp
    have hsum_le : ∑ i : Fin N, Measure.hausdorffMeasure 1 (C i.castSucc ∩ frontier K) ≤
        Measure.hausdorffMeasure 1 (frontier K) := by
      rw [← measure_biUnion_finset]
      · exact measure_mono (iUnion₂_subset fun i _ => inter_subset_right)
      · intro i _ j _ hij
        exact (hC_disj (Fin.castSucc_injective N |>.ne hij)).mono inter_subset_left inter_subset_left
      · intro i _
        exact ((hcomp_closed (x i.castSucc) (hx_A i.castSucc)).inter isClosed_frontier).measurableSet
    calc (N : ENNReal) * ENNReal.ofReal (r / 2)
        = ∑ _i : Fin N, ENNReal.ofReal (r / 2) := by simp
      _ ≤ ∑ i : Fin N, Measure.hausdorffMeasure 1 (C i.castSucc ∩ frontier K) :=
          Finset.sum_le_sum fun i _ => hC_meas_ge i
      _ ≤ Measure.hausdorffMeasure 1 (frontier K) := hsum_le
  have hpos : (0 : ENNReal) < ENNReal.ofReal (r / 2) := ENNReal.ofReal_pos.mpr (half_pos hr)
  have hfin : Measure.hausdorffMeasure 1 (frontier K) ≠ ⊤ := hK_meas.ne
  obtain ⟨N, hN⟩ := exists_nat_gt ((Measure.hausdorffMeasure 1 (frontier K)).toReal / (r / 2))
  have hN_le := hbound N
  have h1 : ((N : ENNReal) * ENNReal.ofReal (r / 2)).toReal ≤
      (Measure.hausdorffMeasure 1 (frontier K)).toReal :=
    ENNReal.toReal_mono hfin hN_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (half_pos hr).le] at h1
  have h2 : (Measure.hausdorffMeasure 1 (frontier K)).toReal < (N : ℝ) * (r / 2) :=
    (div_lt_iff₀ (half_pos hr)).mp hN
  linarith

/-! ### Part 2: Peano continuum is path-connected -/

private structure Link (X : Type*) where
  a : ℝ
  b : ℝ
  p : X
  q : X
  U : Set X

private def LinkAdj {X : Type*} (ℓ₁ ℓ₂ : Link X) : Prop :=
  ℓ₁.b = ℓ₂.a ∧ ℓ₁.q = ℓ₂.p

private def LinkValid {X : Type*} [MetricSpace X] (n : ℕ) (ℓ : Link X) : Prop :=
  ℓ.a < ℓ.b ∧
  ℓ.b - ℓ.a ≤ (1 / 2 : ℝ) ^ n ∧
  IsOpen ℓ.U ∧
  IsConnected ℓ.U ∧
  (∀ u ∈ ℓ.U, ∀ v ∈ ℓ.U, dist u v < (1 / 2 : ℝ) ^ n) ∧
  ℓ.p ∈ ℓ.U ∧
  ℓ.q ∈ ℓ.U

private def ChainValid {X : Type*} [MetricSpace X] (x y : X) (n : ℕ) (L : List (Link X)) : Prop :=
  ∃ hne : L ≠ [],
    (L.head hne).a = 0 ∧
    (L.head hne).p = x ∧
    (L.getLast hne).b = 1 ∧
    (L.getLast hne).q = y ∧
    (∀ ℓ ∈ L, LinkValid n ℓ) ∧
    L.IsChain LinkAdj

private lemma exists_raw_chain {X : Type*} [MetricSpace X] [LocallyConnectedSpace X]
    {U : Set X} (hU_open : IsOpen U) (hU_conn : IsConnected U) {a b : X} (ha : a ∈ U) (hb : b ∈ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (k : ℕ), 2 ≤ k ∧ ∃ (pts : Fin (k + 1) → X) (sets : Fin k → Set X),
      pts 0 = a ∧ pts (Fin.last k) = b ∧
      ∀ i : Fin k, IsOpen (sets i) ∧ IsConnected (sets i) ∧ sets i ⊆ U ∧
        (∀ u ∈ sets i, ∀ v ∈ sets i, dist u v < ε) ∧
        pts i.castSucc ∈ sets i ∧ pts i.succ ∈ sets i := by
  have hsmall : ∀ z ∈ U, ∃ W : Set X, IsOpen W ∧ IsConnected W ∧ z ∈ W ∧ W ⊆ U ∧
      ∀ u ∈ W, ∀ v ∈ W, dist u v < ε := by
    intro z hz
    have hnhds : U ∩ Metric.ball z (ε / 2) ∈ 𝓝 z :=
      Filter.inter_mem (hU_open.mem_nhds hz) (Metric.ball_mem_nhds z (half_pos hε))
    obtain ⟨W, hW_sub, hW_open, hzW, hW_conn⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance z _ hnhds
    refine ⟨W, hW_open, hW_conn, hzW, hW_sub.trans inter_subset_left, fun u hu v hv => ?_⟩
    have hu' : dist u z < ε / 2 := Metric.mem_ball.mp (hW_sub hu).2
    have hv' : dist v z < ε / 2 := Metric.mem_ball.mp (hW_sub hv).2
    have htri := dist_triangle_right u v z
    linarith
  let Reach : Set X := { z ∈ U | ∃ (k : ℕ), 1 ≤ k ∧ ∃ (pts : Fin (k + 1) → X) (sets : Fin k → Set X),
    pts 0 = a ∧ pts (Fin.last k) = z ∧
    ∀ i : Fin k, IsOpen (sets i) ∧ IsConnected (sets i) ∧ sets i ⊆ U ∧
      (∀ u ∈ sets i, ∀ v ∈ sets i, dist u v < ε) ∧
      pts i.castSucc ∈ sets i ∧ pts i.succ ∈ sets i }
  have hExtend : ∀ z ∈ Reach, ∀ (W : Set X), IsOpen W → IsConnected W → W ⊆ U →
      (∀ u ∈ W, ∀ v ∈ W, dist u v < ε) → z ∈ W → ∀ w ∈ W, w ∈ Reach := by
    rintro z ⟨_, k, hk, pts, sets, hp0, hplast, hprops⟩ W hW_open hW_conn hWU hW_diam hzW w hwW
    refine ⟨hWU hwW, k + 1, by omega,
      Fin.snoc pts w, Fin.snoc sets W, ?_, ?_, ?_⟩
    · simp [Fin.snoc, hp0]
    · simp [Fin.snoc]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · refine ⟨by simpa using hW_open, by simpa using hW_conn, by simpa using hWU,
          by simpa using hW_diam, ?_, ?_⟩
        · simpa [Fin.snoc, hplast] using hzW
        · simpa [Fin.snoc] using hwW
      · intro j
        have hj := hprops j
        have h2 : (j.castSucc : Fin (k + 1)).succ = j.succ.castSucc := rfl
        simp only [Fin.snoc_castSucc, h2]
        exact hj
  have ha_reach : a ∈ Reach := by
    obtain ⟨W, hW_open, hW_conn, haW, hWU, hW_diam⟩ := hsmall a ha
    refine ⟨ha, 1, le_rfl, fun _ => a, fun _ => W, rfl, rfl, fun _ =>
      ⟨hW_open, hW_conn, hWU, hW_diam, haW, haW⟩⟩
  have hReach_open : IsOpen Reach := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨W, hW_open, hW_conn, hzW, hWU, hW_diam⟩ := hsmall z hz.1
    exact ⟨W, fun w hw => hExtend z hz W hW_open hW_conn hWU hW_diam hzW w hw, hW_open, hzW⟩
  have hCompl_open : IsOpen (U \ Reach) := by
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨W, hW_open, hW_conn, hzW, hWU, hW_diam⟩ := hsmall z hz.1
    refine ⟨W, fun w hw => ⟨hWU hw, fun hwR => hz.2 ?_⟩, hW_open, hzW⟩
    exact hExtend w hwR W hW_open hW_conn hWU hW_diam hw z hzW
  have hsub_reach : U ⊆ Reach := by
    intro z hz
    by_contra hz_not
    have hcov : U ⊆ Reach ∪ (U \ Reach) := fun u hu => by
      by_cases h : u ∈ Reach
      · exact Or.inl h
      · exact Or.inr ⟨hu, h⟩
    have hne := hU_conn.isPreconnected Reach (U \ Reach) hReach_open hCompl_open hcov
      ⟨a, ha, ha_reach⟩ ⟨z, hz, hz, hz_not⟩
    rcases hne with ⟨w, _, hwR, _, hw_notR⟩
    exact hw_notR hwR
  obtain ⟨_, k, hk, pts, sets, hp0, hplast, hprops⟩ := hsub_reach hb
  by_cases hk2 : 2 ≤ k
  · exact ⟨k, hk2, pts, sets, hp0, hplast, hprops⟩
  · have hk1 : k = 1 := by omega
    subst hk1
    have h0 := hprops 0
    have ha_mem : a ∈ sets 0 := by
      have h := h0.2.2.2.2.1
      change pts 0 ∈ sets 0 at h
      rwa [hp0] at h
    have hb_mem : b ∈ sets 0 := by
      have h := h0.2.2.2.2.2
      change pts (Fin.last 1) ∈ sets 0 at h
      rwa [hplast] at h
    refine ⟨2, le_rfl, ![a, b, b], ![sets 0, sets 0], rfl, rfl, fun i => ?_⟩
    fin_cases i
    · exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, ha_mem, hb_mem⟩
    · exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, hb_mem, hb_mem⟩

private lemma refine_link {X : Type*} [MetricSpace X] [LocallyConnectedSpace X]
    {U : Set X} (hU_open : IsOpen U) (hU_conn : IsConnected U)
    {p q : X} (hp : p ∈ U) (hq : q ∈ U)
    {t₀ t₁ : ℝ} (ht : t₀ < t₁) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List (Link X), ∃ hne : L ≠ [],
      (L.head hne).a = t₀ ∧
      (L.head hne).p = p ∧
      (L.getLast hne).b = t₁ ∧
      (L.getLast hne).q = q ∧
      (∀ ℓ ∈ L, ℓ.a < ℓ.b ∧ t₀ ≤ ℓ.a ∧ ℓ.b ≤ t₁ ∧ ℓ.b - ℓ.a ≤ (t₁ - t₀) / 2 ∧
        IsOpen ℓ.U ∧ IsConnected ℓ.U ∧ ℓ.U ⊆ U ∧
        (∀ u ∈ ℓ.U, ∀ v ∈ ℓ.U, dist u v < ε) ∧ ℓ.p ∈ ℓ.U ∧ ℓ.q ∈ ℓ.U) ∧
      L.IsChain LinkAdj := by
  obtain ⟨k, hk, pts, sets, hp0, hplast, hprops⟩ := exists_raw_chain hU_open hU_conn hp hq hε
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let mkL : Fin k → Link X := fun i =>
    { a := t₀ + (i.1 : ℝ) / k * (t₁ - t₀)
      b := t₀ + ((i.1 + 1 : ℕ) : ℝ) / k * (t₁ - t₀)
      p := pts i.castSucc
      q := pts i.succ
      U := sets i }
  let L : List (Link X) := List.ofFn mkL
  have hlen : L.length = k := List.length_ofFn
  have hne : L ≠ [] := by
    intro h
    rw [h] at hlen
    simp at hlen
    omega
  refine ⟨L, hne, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h0 : L.head hne = L[0]'(by omega) := List.head_eq_getElem hne
    rw [h0, List.getElem_ofFn]
    simp [mkL]
  · have h0 : L.head hne = L[0]'(by omega) := List.head_eq_getElem hne
    rw [h0, List.getElem_ofFn]
    simpa [mkL] using hp0
  · have hlast : L.getLast hne = L[L.length - 1]'(by omega) := List.getLast_eq_getElem hne
    rw [hlast, List.getElem_ofFn]
    have hidx : L.length - 1 + 1 = k := by omega
    simp only [mkL, hidx]
    rw [div_self hk_pos.ne', one_mul]
    ring
  · have hlast : L.getLast hne = L[L.length - 1]'(by omega) := List.getLast_eq_getElem hne
    rw [hlast, List.getElem_ofFn]
    have hfin : (⟨L.length - 1, by omega⟩ : Fin k).succ = Fin.last k := by
      ext
      simp [Fin.last]
      omega
    simpa [mkL, hfin] using hplast
  · intro ℓ hℓ
    rw [List.mem_ofFn] at hℓ
    rcases hℓ with ⟨i, rfl⟩
    have hi := hprops i
    have hstep_eq : (mkL i).b - (mkL i).a = (t₁ - t₀) / k := by
      simp only [mkL, Nat.cast_add, Nat.cast_one]
      field_simp [hk_pos.ne']
      ring
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hdiff_pos : 0 < t₁ - t₀ := sub_pos.mpr ht
    have ha_ge : t₀ ≤ (mkL i).a := by
      simp only [mkL]
      have : 0 ≤ (i.1 : ℝ) / k * (t₁ - t₀) := by positivity
      linarith
    have hb_le : (mkL i).b ≤ t₁ := by
      simp only [mkL]
      have h1 : ((i.1 + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (show i.1 + 1 ≤ k by omega)
      have h2 : ((i.1 + 1 : ℕ) : ℝ) / k ≤ 1 := (div_le_one hk_pos).mpr h1
      have h3 : ((i.1 + 1 : ℕ) : ℝ) / k * (t₁ - t₀) ≤ 1 * (t₁ - t₀) :=
        mul_le_mul_of_nonneg_right h2 hdiff_pos.le
      linarith
    have hstep_le : (mkL i).b - (mkL i).a ≤ (t₁ - t₀) / 2 := by
      rw [hstep_eq]
      exact div_le_div_of_nonneg_left hdiff_pos.le (by positivity) hk2
    refine ⟨by rw [← sub_pos, hstep_eq]; positivity, ha_ge, hb_le, hstep_le,
      hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2⟩
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [L, List.getElem_ofFn]
    refine ⟨rfl, ?_⟩
    simp only [mkL]
    congr 1

private lemma flatMap_chain {X : Type*} (L : List (Link X)) (hne : L ≠ [])
    (hch : L.IsChain LinkAdj) (f : Link X → List (Link X))
    (hf : ∀ ℓ ∈ L, ∃ hne' : f ℓ ≠ [],
      ((f ℓ).head hne').a = ℓ.a ∧ ((f ℓ).head hne').p = ℓ.p ∧
      ((f ℓ).getLast hne').b = ℓ.b ∧ ((f ℓ).getLast hne').q = ℓ.q ∧
      (f ℓ).IsChain LinkAdj) :
    ∃ hne' : L.flatMap f ≠ [],
      ((L.flatMap f).head hne').a = (L.head hne).a ∧
      ((L.flatMap f).head hne').p = (L.head hne).p ∧
      ((L.flatMap f).getLast hne').b = (L.getLast hne).b ∧
      ((L.flatMap f).getLast hne').q = (L.getLast hne).q ∧
      (L.flatMap f).IsChain LinkAdj := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons a rest ih =>
    obtain ⟨ha_ne, ha_ha, ha_hp, ha_lb, ha_lq, ha_ch⟩ := hf a (by simp)
    cases rest with
    | nil =>
      refine ⟨by simpa using ha_ne, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using ha_ha
      · simpa using ha_hp
      · simpa using ha_lb
      · simpa using ha_lq
      · simpa using ha_ch
    | cons b tail =>
      have hrest_ne : b :: tail ≠ [] := List.cons_ne_nil _ _
      have hch_split := List.isChain_cons_cons.mp hch
      have hab : LinkAdj a b := hch_split.1
      have hrest_ch : (b :: tail).IsChain LinkAdj := hch_split.2
      obtain ⟨hrest_fne, hr_ha, hr_hp, hr_lb, hr_lq, hr_ch⟩ :=
        ih hrest_ne hrest_ch (fun ℓ hℓ => hf ℓ (List.mem_cons_of_mem a hℓ))
      have hflat_eq : (a :: b :: tail).flatMap f = f a ++ (b :: tail).flatMap f := rfl
      have hne' : (a :: b :: tail).flatMap f ≠ [] := by
        rw [hflat_eq]
        exact List.append_ne_nil_of_left_ne_nil ha_ne _
      refine ⟨hne', ?_, ?_, ?_, ?_, ?_⟩
      · simp only [hflat_eq, List.head_append_of_ne_nil ha_ne, List.head_cons, ha_ha]
      · simp only [hflat_eq, List.head_append_of_ne_nil ha_ne, List.head_cons, ha_hp]
      · simp only [hflat_eq, List.getLast_append_of_ne_nil _ hrest_fne,
          List.getLast_cons hrest_ne, hr_lb]
      · simp only [hflat_eq, List.getLast_append_of_ne_nil _ hrest_fne,
          List.getLast_cons hrest_ne, hr_lq]
      · rw [hflat_eq, List.isChain_append]
        refine ⟨ha_ch, hr_ch, ?_⟩
        intro x hx y hy
        rw [List.getLast?_eq_some_getLast ha_ne, Option.mem_some_iff] at hx
        rw [List.head?_eq_some_head hrest_fne, Option.mem_some_iff] at hy
        subst hx; subst hy
        exact ⟨ha_lb.trans (hab.1.trans hr_ha.symm), ha_lq.trans (hab.2.trans hr_hp.symm)⟩

private lemma chain_covers {X : Type*} (L : List (Link X)) (hne : L ≠ [])
    (hch : L.IsChain LinkAdj) (hlt : ∀ ℓ ∈ L, ℓ.a < ℓ.b)
    {s : ℝ} (hs1 : (L.head hne).a ≤ s) (hs2 : s ≤ (L.getLast hne).b) :
    ∃ ℓ ∈ L, ℓ.a ≤ s ∧ s ≤ ℓ.b := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨a, by simp, ?_, ?_⟩
      · simpa using hs1
      · simpa using hs2
    | cons b tail =>
      by_cases h : s ≤ a.b
      · exact ⟨a, by simp, by simpa using hs1, h⟩
      · push Not at h
        have hch_split := List.isChain_cons_cons.mp hch
        have hrest_ne : b :: tail ≠ [] := List.cons_ne_nil _ _
        obtain ⟨ℓ, hℓ, hℓ1, hℓ2⟩ := ih hrest_ne hch_split.2
          (fun x hx => hlt x (List.mem_cons_of_mem a hx))
          (by simpa [hch_split.1.1] using h.le)
          (by simpa [List.getLast_cons hrest_ne] using hs2)
        exact ⟨ℓ, List.mem_cons_of_mem a hℓ, hℓ1, hℓ2⟩

private lemma chain_min_width {X : Type*} (L : List (Link X)) (hlt : ∀ ℓ ∈ L, ℓ.a < ℓ.b) :
    ∃ δ > 0, ∀ ℓ ∈ L, δ ≤ ℓ.b - ℓ.a := by
  induction L with
  | nil => exact ⟨1, zero_lt_one, by simp⟩
  | cons a rest ih =>
    obtain ⟨δ, hδ, hrest⟩ := ih fun x hx => hlt x (List.mem_cons_of_mem a hx)
    refine ⟨min (a.b - a.a) δ, lt_min (sub_pos.mpr (hlt a (by simp))) hδ, fun ℓ hℓ => ?_⟩
    rw [List.mem_cons] at hℓ
    rcases hℓ with rfl | hℓ
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (hrest ℓ hℓ)

private lemma chain_getElem_b_le_a {X : Type*} (L : List (Link X))
    (hch : L.IsChain LinkAdj) (hlt : ∀ ℓ ∈ L, ℓ.a < ℓ.b)
    {i j : ℕ} (hij : i < j) (hj : j < L.length) :
    L[i].b ≤ L[j].a := by
  have hstep : ∀ k (hk : k + 1 < L.length), L[k].b = L[k + 1].a := fun k hk =>
    ((List.isChain_iff_getElem.mp hch) k hk).1
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  induction d with
  | zero => exact (hstep i hj).le
  | succ d ih =>
    have h1 : L[i].b ≤ L[i + d + 1].a := ih (by omega) (by omega) hstep
    have h2 : L[i + d + 1].a < L[i + d + 1].b := hlt _ (List.getElem_mem _)
    have h3 : L[i + d + 1].b = L[i + (d + 1) + 1].a := hstep (i + d + 1) hj
    linarith

private lemma chain_dist_of_close {X : Type*} [MetricSpace X] {x y : X} {n : ℕ}
    {L : List (Link X)} (hL : ChainValid x y n L)
    {δ : ℝ} (hδ : ∀ ℓ ∈ L, δ ≤ ℓ.b - ℓ.a)
    {ℓ₁ ℓ₂ : Link X} (hℓ₁ : ℓ₁ ∈ L) (hℓ₂ : ℓ₂ ∈ L)
    {s₁ s₂ : ℝ} (hs₁ : ℓ₁.a ≤ s₁ ∧ s₁ ≤ ℓ₁.b) (hs₂ : ℓ₂.a ≤ s₂ ∧ s₂ ≤ ℓ₂.b)
    (hclose : |s₁ - s₂| < δ)
    {u v : X} (hu : u ∈ ℓ₁.U) (hv : v ∈ ℓ₂.U) :
    dist u v < 2 * (1 / 2 : ℝ) ^ n := by
  rcases hL with ⟨_, _, _, _, _, hvalid, hch⟩
  have hlt : ∀ ℓ ∈ L, ℓ.a < ℓ.b := fun ℓ hℓ => (hvalid ℓ hℓ).1
  have hmain : ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j →
      ∀ {s₁ s₂ : ℝ}, L[i].a ≤ s₁ ∧ s₁ ≤ L[i].b → L[j].a ≤ s₂ ∧ s₂ ≤ L[j].b →
      |s₁ - s₂| < δ → ∀ {u v : X}, u ∈ L[i].U → v ∈ L[j].U →
      dist u v < 2 * (1 / 2 : ℝ) ^ n := by
    intro i j hi hj hij s₁ s₂ hs₁ hs₂ hclose u v hu hv
    by_cases heq : i = j
    · subst heq
      have hdiam := (hvalid L[i] (List.getElem_mem _)).2.2.2.2.1 u hu v hv
      have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      linarith
    · by_cases hadj : j = i + 1
      · subst hadj
        have hlink := (List.isChain_iff_getElem.mp hch) i hj
        have hv_i := hvalid L[i] (List.getElem_mem _)
        have hv_j := hvalid L[i + 1] (List.getElem_mem _)
        have h1 : dist u L[i].q < (1 / 2 : ℝ) ^ n := hv_i.2.2.2.2.1 u hu L[i].q hv_i.2.2.2.2.2.2
        have h2 : dist L[i + 1].p v < (1 / 2 : ℝ) ^ n := hv_j.2.2.2.2.1 L[i + 1].p hv_j.2.2.2.2.2.1 v hv
        rw [← hlink.2] at h2
        have htri := dist_triangle u L[i].q v
        linarith
      · exfalso
        have hgap : i + 1 < j := by omega
        have hmid_mem : L[i + 1]'(by omega) ∈ L := List.getElem_mem _
        have h1 : L[i].b = (L[i + 1]'(by omega)).a := ((List.isChain_iff_getElem.mp hch) i (by omega)).1
        have h2 : (L[i + 1]'(by omega)).b ≤ L[j].a := chain_getElem_b_le_a L hch hlt hgap hj
        have h3 : δ ≤ (L[i + 1]'(by omega)).b - (L[i + 1]'(by omega)).a := hδ _ hmid_mem
        have h4 : s₂ - s₁ ≥ δ := by linarith [hs₁.2, hs₂.1]
        have h5 : s₂ - s₁ ≤ |s₁ - s₂| := by
          rw [abs_sub_comm]
          exact le_abs_self _
        linarith
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hℓ₁
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hℓ₂
  rcases le_total i j with hij | hji
  · exact hmain hi hj hij hs₁ hs₂ hclose hu hv
  · rw [dist_comm]
    exact hmain hj hi hji hs₂ hs₁ (by rwa [abs_sub_comm]) hv hu

private lemma peano_joined {X : Type*} [MetricSpace X] [CompactSpace X] [ConnectedSpace X]
    [LocallyConnectedSpace X] (x y : X) : Joined x y := by
  have hbase : ∃ L : List (Link X), ChainValid x y 0 L := by
    obtain ⟨L, hne, hha, hhp, hlb, hlq, hlinks, hch⟩ :=
      refine_link isOpen_univ isConnected_univ (mem_univ x) (mem_univ y) zero_lt_one zero_lt_one
    refine ⟨L, hne, hha, hhp, hlb, hlq, fun ℓ hℓ => ?_, hch⟩
    have hl := hlinks ℓ hℓ
    exact ⟨hl.1, by linarith [hl.2.2.2.1], hl.2.2.2.2.1, hl.2.2.2.2.2.1,
      by simpa using hl.2.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2.2⟩
  have hstep : ∀ n (L : List (Link X)), ChainValid x y n L →
      ∃ L' : List (Link X), ChainValid x y (n + 1) L' ∧
        ∀ ℓ' ∈ L', ∃ ℓ ∈ L, ℓ.a ≤ ℓ'.a ∧ ℓ'.b ≤ ℓ.b ∧ ℓ'.U ⊆ ℓ.U := by
    intro n L hL
    classical
    rcases hL with ⟨hne, hha, hhp, hlb, hlq, hvalid, hch⟩
    have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    let f : Link X → List (Link X) := fun ℓ =>
      if h : ℓ ∈ L then
        let hv := hvalid ℓ h
        Classical.choose (refine_link hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2 hv.1 hpow_pos)
      else []
    have hf_spec : ∀ ℓ (h : ℓ ∈ L),
        ∃ hne' : f ℓ ≠ [],
          ((f ℓ).head hne').a = ℓ.a ∧ ((f ℓ).head hne').p = ℓ.p ∧
          ((f ℓ).getLast hne').b = ℓ.b ∧ ((f ℓ).getLast hne').q = ℓ.q ∧
          (∀ ℓ' ∈ f ℓ, LinkValid (n + 1) ℓ' ∧ ℓ.a ≤ ℓ'.a ∧ ℓ'.b ≤ ℓ.b ∧ ℓ'.U ⊆ ℓ.U) ∧
          (f ℓ).IsChain LinkAdj := by
      intro ℓ h
      have hv := hvalid ℓ h
      have hspec := Classical.choose_spec
        (refine_link hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2 hv.1 hpow_pos)
      have hfeq : f ℓ = Classical.choose
        (refine_link hv.2.2.1 hv.2.2.2.1 hv.2.2.2.2.2.1 hv.2.2.2.2.2.2 hv.1 hpow_pos) := dif_pos h
      rw [hfeq]
      rcases hspec with ⟨hne', ha, hp, lb, lq, hlinks, hch'⟩
      refine ⟨hne', ha, hp, lb, lq, fun ℓ' hℓ' => ?_, hch'⟩
      have hl := hlinks ℓ' hℓ'
      have hlen_le : ℓ'.b - ℓ'.a ≤ (1 / 2 : ℝ) ^ (n + 1) := by
        have h1 : ℓ'.b - ℓ'.a ≤ (ℓ.b - ℓ.a) / 2 := hl.2.2.2.1
        have h2 : ℓ.b - ℓ.a ≤ (1 / 2 : ℝ) ^ n := hv.2.1
        rw [pow_succ]
        linarith
      exact ⟨⟨hl.1, hlen_le, hl.2.2.2.2.1, hl.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.1,
        hl.2.2.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2.2.2⟩, hl.2.1, hl.2.2.1, hl.2.2.2.2.2.2.1⟩
    obtain ⟨hne', ha', hp', lb', lq', hch'⟩ :=
      flatMap_chain L hne hch f fun ℓ hℓ => by
        obtain ⟨hne', ha, hp, lb, lq, _, hch'⟩ := hf_spec ℓ hℓ
        exact ⟨hne', ha, hp, lb, lq, hch'⟩
    refine ⟨L.flatMap f, ⟨hne', ha'.trans hha, hp'.trans hhp, lb'.trans hlb, lq'.trans hlq, ?_, hch'⟩, ?_⟩
    · intro ℓ' hℓ'
      rw [List.mem_flatMap] at hℓ'
      rcases hℓ' with ⟨ℓ, hℓ, hℓ'f⟩
      obtain ⟨_, _, _, _, _, hlinks, _⟩ := hf_spec ℓ hℓ
      exact (hlinks ℓ' hℓ'f).1
    · intro ℓ' hℓ'
      rw [List.mem_flatMap] at hℓ'
      rcases hℓ' with ⟨ℓ, hℓ, hℓ'f⟩
      obtain ⟨_, _, _, _, _, hlinks, _⟩ := hf_spec ℓ hℓ
      exact ⟨ℓ, hℓ, (hlinks ℓ' hℓ'f).2⟩
  -- Build the sequence of chains recursively
  let chains : (n : ℕ) → { L : List (Link X) // ChainValid x y n L } :=
    Nat.rec ⟨Classical.choose hbase, Classical.choose_spec hbase⟩
      fun n prev =>
        ⟨Classical.choose (hstep n prev.1 prev.2),
          (Classical.choose_spec (hstep n prev.1 prev.2)).1⟩
  have hnest_succ : ∀ n, ∀ ℓ' ∈ (chains (n + 1)).1,
      ∃ ℓ ∈ (chains n).1, ℓ.a ≤ ℓ'.a ∧ ℓ'.b ≤ ℓ.b ∧ ℓ'.U ⊆ ℓ.U := fun n =>
    (Classical.choose_spec (hstep n (chains n).1 (chains n).2)).2
  have hnest : ∀ {n m : ℕ}, n ≤ m → ∀ ℓ' ∈ (chains m).1,
      ∃ ℓ ∈ (chains n).1, ℓ.a ≤ ℓ'.a ∧ ℓ'.b ≤ ℓ.b ∧ ℓ'.U ⊆ ℓ.U := by
    intro n m hnm
    induction hnm with
    | refl => exact fun ℓ' hℓ' => ⟨ℓ', hℓ', le_rfl, le_rfl, Subset.rfl⟩
    | @step m hnm ih =>
      intro ℓ' hℓ'
      obtain ⟨ℓ₁, hℓ₁, h1a, h1b, h1U⟩ := hnest_succ m ℓ' hℓ'
      obtain ⟨ℓ, hℓ, h2a, h2b, h2U⟩ := ih ℓ₁ hℓ₁
      exact ⟨ℓ, hℓ, le_trans h2a h1a, le_trans h1b h2b, h1U.trans h2U⟩
  -- Pick a link containing s at stage n
  have hpick_ex : ∀ (n : ℕ) (s : unitInterval), ∃ ℓ ∈ (chains n).1, ℓ.a ≤ s.1 ∧ s.1 ≤ ℓ.b := by
    intro n s
    rcases (chains n).2 with ⟨hne, hha, _, hlb, _, hvalid, hch⟩
    exact chain_covers (chains n).1 hne hch (fun ℓ hℓ => (hvalid ℓ hℓ).1)
      (by rw [hha]; exact s.2.1) (by rw [hlb]; exact s.2.2)
  let pick (n : ℕ) (s : unitInterval) : Link X := Classical.choose (hpick_ex n s)
  have hpick_mem : ∀ n s, pick n s ∈ (chains n).1 := fun n s => (Classical.choose_spec (hpick_ex n s)).1
  have hpick_int : ∀ n s, (pick n s).a ≤ s.1 ∧ s.1 ≤ (pick n s).b :=
    fun n s => (Classical.choose_spec (hpick_ex n s)).2
  let γn (n : ℕ) (s : unitInterval) : X := (pick n s).p
  have hδ_ex : ∀ n : ℕ, ∃ δ > 0, ∀ ℓ ∈ (chains n).1, δ ≤ ℓ.b - ℓ.a := by
    intro n
    rcases (chains n).2 with ⟨_, _, _, _, _, hvalid, _⟩
    exact chain_min_width (chains n).1 fun ℓ hℓ => (hvalid ℓ hℓ).1
  have hdist_nm : ∀ {n m : ℕ}, n ≤ m → ∀ s : unitInterval,
      dist (γn n s) (γn m s) < 2 * (1 / 2 : ℝ) ^ n := by
    intro n m hnm s
    obtain ⟨ℓ', hℓ'_mem, hℓ'a, hℓ'b, hℓ'U⟩ := hnest hnm (pick m s) (hpick_mem m s)
    obtain ⟨δ, hδ_pos, hδ⟩ := hδ_ex n
    have hvn := (chains n).2
    have hvm := (chains m).2
    have hu : γn n s ∈ (pick n s).U := by
      rcases hvn with ⟨_, _, _, _, _, hvalid, _⟩
      exact (hvalid (pick n s) (hpick_mem n s)).2.2.2.2.2.1
    have hv : γn m s ∈ ℓ'.U := by
      rcases hvm with ⟨_, _, _, _, _, hvalid, _⟩
      exact hℓ'U (hvalid (pick m s) (hpick_mem m s)).2.2.2.2.2.1
    exact chain_dist_of_close hvn hδ (hpick_mem n s) hℓ'_mem (hpick_int n s)
      ⟨le_trans hℓ'a (hpick_int m s).1, le_trans (hpick_int m s).2 hℓ'b⟩
      (by simpa using hδ_pos) hu hv
  have hcauchy : ∀ s : unitInterval, CauchySeq (fun n => γn n s) := by
    intro s
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 4 by linarith) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun m hm k hk => ?_⟩
    have h1 := hdist_nm hm s
    have h2 := hdist_nm hk s
    have htri := dist_triangle_left (γn m s) (γn k s) (γn N s)
    linarith
  have hlim_ex : ∀ s : unitInterval, ∃ z : X, Tendsto (fun n => γn n s) atTop (𝓝 z) :=
    fun s => cauchySeq_tendsto_of_complete (hcauchy s)
  let γ : unitInterval → X := fun s => Classical.choose (hlim_ex s)
  have hγ_tendsto : ∀ s : unitInterval, Tendsto (fun n => γn n s) atTop (𝓝 (γ s)) :=
    fun s => Classical.choose_spec (hlim_ex s)
  have hγ_dist : ∀ (n : ℕ) (s : unitInterval), dist (γn n s) (γ s) ≤ 2 * (1 / 2 : ℝ) ^ n := by
    intro n s
    have htend : Tendsto (fun m => dist (γn n s) (γn m s)) atTop (𝓝 (dist (γn n s) (γ s))) :=
      continuous_const.dist continuous_id |>.tendsto (γ s) |>.comp (hγ_tendsto s)
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop n] with m hm
    exact (hdist_nm hm s).le
  have hγ_zero : γ 0 = x := by
    have htend_x : Tendsto (fun n => γn n 0) atTop (𝓝 x) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 2 by linarith) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := hδ_ex n
      rcases (chains n).2 with ⟨hne, hha, hhp, _, _, hvalid, hch⟩
      have hhead_mem : (chains n).1.head hne ∈ (chains n).1 := List.head_mem hne
      have hhead_v := hvalid _ hhead_mem
      have hpick_v := hvalid _ (hpick_mem n 0)
      have hhead_p : x ∈ ((chains n).1.head hne).U := by
        have h := hhead_v.2.2.2.2.2.1
        rwa [hhp] at h
      have hd : dist (γn n 0) x < 2 * (1 / 2 : ℝ) ^ n := by
        refine chain_dist_of_close (chains n).2 hδ (hpick_mem n 0) hhead_mem
          (s₁ := (0 : ℝ)) (s₂ := (0 : ℝ)) (hpick_int n 0)
          ⟨by simp [hha], by rw [← hha]; exact hhead_v.1.le⟩
          (by simpa using hδ_pos) hpick_v.2.2.2.2.2.1 hhead_p
      have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      linarith
    exact tendsto_nhds_unique (hγ_tendsto 0) htend_x
  have hγ_one : γ 1 = y := by
    have htend_y : Tendsto (fun n => γn n 1) atTop (𝓝 y) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 2 by linarith) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := hδ_ex n
      rcases (chains n).2 with ⟨hne, _, _, hlb, hlq, hvalid, hch⟩
      have hlast_mem : (chains n).1.getLast hne ∈ (chains n).1 := List.getLast_mem hne
      have hlast_v := hvalid _ hlast_mem
      have hpick_v := hvalid _ (hpick_mem n 1)
      have hlast_q : y ∈ ((chains n).1.getLast hne).U := by
        have h := hlast_v.2.2.2.2.2.2
        rwa [hlq] at h
      have hd : dist (γn n 1) y < 2 * (1 / 2 : ℝ) ^ n := by
        refine chain_dist_of_close (chains n).2 hδ (hpick_mem n 1) hlast_mem
          (s₁ := (1 : ℝ)) (s₂ := (1 : ℝ)) (hpick_int n 1)
          ⟨by rw [← hlb]; exact hlast_v.1.le, by simp [hlb]⟩
          (by simpa using hδ_pos) hpick_v.2.2.2.2.2.1 hlast_q
      have hpow_le : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      linarith
    exact tendsto_nhds_unique (hγ_tendsto 1) htend_y
  have hγ_cont : Continuous γ := by
    rw [Metric.continuous_iff]
    intro s ε hε
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < ε / 6 by linarith) (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨δ, hδ_pos, hδ⟩ := hδ_ex n
    refine ⟨δ, hδ_pos, fun s' hs' => ?_⟩
    have hclose : |s'.1 - s.1| < δ := by
      simpa [Subtype.dist_eq, Real.dist_eq] using hs'
    rcases (chains n).2 with ⟨_, _, _, _, _, hvalid, _⟩
    have hu : γn n s' ∈ (pick n s').U := (hvalid _ (hpick_mem n s')).2.2.2.2.2.1
    have hv : γn n s ∈ (pick n s).U := (hvalid _ (hpick_mem n s)).2.2.2.2.2.1
    have hmid : dist (γn n s') (γn n s) < 2 * (1 / 2 : ℝ) ^ n :=
      chain_dist_of_close (chains n).2 hδ (hpick_mem n s') (hpick_mem n s)
        (hpick_int n s') (hpick_int n s) hclose hu hv
    have h1 := hγ_dist n s'
    have h2 := hγ_dist n s
    have htri1 := dist_triangle (γ s') (γn n s') (γ s)
    have htri2 := dist_triangle (γn n s') (γn n s) (γ s)
    rw [dist_comm (γ s') (γn n s')] at htri1
    linarith
  exact ⟨⟨⟨γ, hγ_cont⟩, hγ_zero, hγ_one⟩⟩

/-! ### Part 3: Every path between distinct points in a T2 space yields an arc -/

private def ValidSet {X : Type*} (F : ℝ → X) (C : Set ℝ) : Prop :=
  IsClosed C ∧ C ⊆ Icc (0 : ℝ) 1 ∧ (0 : ℝ) ∈ C ∧ (1 : ℝ) ∈ C ∧
  ∀ a ∈ C, ∀ b ∈ C, a < b → Ioo a b ∩ C = ∅ → F a = F b

private lemma validSet_Icc {X : Type*} (F : ℝ → X) : ValidSet F (Icc (0 : ℝ) 1) := by
  refine ⟨isClosed_Icc, Subset.rfl, left_mem_Icc.mpr zero_le_one, right_mem_Icc.mpr zero_le_one, ?_⟩
  intro a ha b hb hab hemp
  exfalso
  have hmid : (a + b) / 2 ∈ Ioo a b ∩ Icc (0 : ℝ) 1 :=
    ⟨⟨by linarith, by linarith⟩, ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩⟩
  exact Set.eq_empty_iff_forall_notMem.mp hemp _ hmid

private lemma finset_chain_min {α : Type*} {c : Set (Set α)} (hc : IsChain (· ⊆ ·) c)
    (t : Finset (Set α)) (ht_ne : t.Nonempty) (ht_sub : ∀ s ∈ t, s ∈ c) :
    ∃ m ∈ t, ∀ s ∈ t, m ⊆ s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty ht_ne).elim
  | @insert a s ha ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨m, hm_mem, hm_le⟩ := ih hs fun x hx => ht_sub x (Finset.mem_insert_of_mem hx)
      have ha_c : a ∈ c := ht_sub a (Finset.mem_insert_self a s)
      have hm_c : m ∈ c := ht_sub m (Finset.mem_insert_of_mem hm_mem)
      rcases hc.total ha_c hm_c with ham | hma
      · refine ⟨a, Finset.mem_insert_self a s, fun x hx => ?_⟩
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact Subset.rfl
        · exact ham.trans (hm_le x hx)
      · refine ⟨m, Finset.mem_insert_of_mem hm_mem, fun x hx => ?_⟩
        rw [Finset.mem_insert] at hx
        rcases hx with rfl | hx
        · exact hma
        · exact hm_le x hx
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      exact ⟨a, Finset.mem_singleton_self a, fun x hx => by
        simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hx
        subst hx; exact Subset.rfl⟩

private lemma exists_minimal_validSet {X : Type*} [TopologicalSpace X] [T2Space X]
    {F : ℝ → X} (hF : Continuous F) :
    ∃ M : Set ℝ, ValidSet F M ∧ ∀ C : Set ℝ, ValidSet F C → C ⊆ M → C = M := by
  have hzorn := zorn_superset_nonempty { C : Set ℝ | ValidSet F C } ?_ (Icc (0 : ℝ) 1) (validSet_Icc F)
  · obtain ⟨M, _, hM_min⟩ := hzorn
    exact ⟨M, hM_min.prop, fun C hC hCM => hM_min.eq_of_subset hC hCM⟩
  · intro c hc_sub hc_chain hc_ne
    refine ⟨⋂₀ c, ?_, fun s hs => sInter_subset_of_mem hs⟩
    obtain ⟨C₁, hC₁⟩ := hc_ne
    refine ⟨isClosed_sInter fun C hC => (hc_sub hC).1,
      (sInter_subset_of_mem hC₁).trans (hc_sub hC₁).2.1,
      fun C hC => (hc_sub hC).2.2.1,
      fun C hC => (hc_sub hC).2.2.2.1, ?_⟩
    intro a ha b hb hab hemp
    have happrox : ∀ n : ℕ, ∃ an bn : ℝ,
        a ≤ an ∧ an ≤ a + (b - a) / (n + 3 : ℝ) ∧
        b - (b - a) / (n + 3 : ℝ) ≤ bn ∧ bn ≤ b ∧ F an = F bn := by
      intro n
      set ε : ℝ := (b - a) / (n + 3 : ℝ)
      have hε_pos : 0 < ε := by positivity
      have hlt_mid : a + ε < b - ε := by
        have h3 : (3 : ℝ) ≤ (n : ℝ) + 3 := by linarith
        have hba : 0 < b - a := sub_pos.mpr hab
        have h2ε : 2 * ε < b - a := by
          simp only [ε]
          rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 3)]
          nlinarith
        linarith
      have hinter_empty : Icc (a + ε) (b - ε) ∩ ⋂ C : c, C.1 = ∅ := by
        ext t
        simp only [mem_inter_iff, mem_iInter, Subtype.forall, mem_empty_iff_false, iff_false, not_and]
        intro ht hall
        have ht_oo : t ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact Set.eq_empty_iff_forall_notMem.mp hemp t ⟨ht_oo, hall⟩
      obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subfamily_closed
        (fun C : c => C.1) (fun C => (hc_sub C.2).1) hinter_empty
      classical
      let t' : Finset (Set ℝ) := t.image Subtype.val
      have ht'_ne : t'.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        have ht_emp : t = ∅ := Finset.image_eq_empty.mp hempty
        rw [ht_emp] at ht
        simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ, inter_univ] at ht
        have : a + ε ∈ Icc (a + ε) (b - ε) := ⟨le_rfl, hlt_mid.le⟩
        exact Set.eq_empty_iff_forall_notMem.mp ht _ this
      have ht'_sub : ∀ s ∈ t', s ∈ c := by
        intro s hs
        rw [Finset.mem_image] at hs
        rcases hs with ⟨C, _, rfl⟩
        exact C.2
      obtain ⟨Cn, hCn_t', hCn_min⟩ := finset_chain_min hc_chain t' ht'_ne ht'_sub
      have hCn_c : Cn ∈ c := ht'_sub Cn hCn_t'
      have hCn_valid : ValidSet F Cn := hc_sub hCn_c
      have hCn_disj : Icc (a + ε) (b - ε) ∩ Cn = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hz hzCn
        apply Set.eq_empty_iff_forall_notMem.mp ht z
        refine ⟨hz, mem_iInter₂.mpr fun C hCt => ?_⟩
        exact hCn_min C.1 (Finset.mem_image_of_mem Subtype.val hCt) hzCn
      let S₁ : Set ℝ := Cn ∩ Icc a (a + ε)
      let S₂ : Set ℝ := Cn ∩ Icc (b - ε) b
      have hS₁_ne : S₁.Nonempty := ⟨a, ha Cn hCn_c, le_rfl, by linarith⟩
      have hS₂_ne : S₂.Nonempty := ⟨b, hb Cn hCn_c, by linarith, le_rfl⟩
      have hS₁_cl : IsClosed S₁ := hCn_valid.1.inter isClosed_Icc
      have hS₂_cl : IsClosed S₂ := hCn_valid.1.inter isClosed_Icc
      have hS₁_bdd : BddAbove S₁ := ⟨a + ε, fun z hz => hz.2.2⟩
      have hS₂_bdd : BddBelow S₂ := ⟨b - ε, fun z hz => hz.2.1⟩
      let an : ℝ := sSup S₁
      let bn : ℝ := sInf S₂
      have han_mem : an ∈ S₁ := hS₁_cl.csSup_mem hS₁_ne hS₁_bdd
      have hbn_mem : bn ∈ S₂ := hS₂_cl.csInf_mem hS₂_ne hS₂_bdd
      have han_lt_bn : an < bn := by linarith [han_mem.2.2, hbn_mem.2.1]
      have hgap_empty : Ioo an bn ∩ Cn = ∅ := by
        ext z
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hz hzCn
        by_cases h1 : z ≤ a + ε
        · have hzS₁ : z ∈ S₁ := ⟨hzCn, le_trans han_mem.2.1 hz.1.le, h1⟩
          have : z ≤ an := le_csSup hS₁_bdd hzS₁
          linarith [hz.1]
        · by_cases h2 : b - ε ≤ z
          · have hzS₂ : z ∈ S₂ := ⟨hzCn, h2, le_trans hz.2.le hbn_mem.2.2⟩
            have : bn ≤ z := csInf_le hS₂_bdd hzS₂
            linarith [hz.2]
          · push Not at h1 h2
            exact Set.eq_empty_iff_forall_notMem.mp hCn_disj z ⟨⟨h1.le, h2.le⟩, hzCn⟩
      exact ⟨an, bn, han_mem.2.1, han_mem.2.2, hbn_mem.2.1, hbn_mem.2.2,
        hCn_valid.2.2.2.2 an han_mem.1 bn hbn_mem.1 han_lt_bn hgap_empty⟩
    let an : ℕ → ℝ := fun n => Classical.choose (happrox n)
    let bn : ℕ → ℝ := fun n => Classical.choose (Classical.choose_spec (happrox n))
    have hspec : ∀ n, a ≤ an n ∧ an n ≤ a + (b - a) / (n + 3 : ℝ) ∧
        b - (b - a) / (n + 3 : ℝ) ≤ bn n ∧ bn n ≤ b ∧ F (an n) = F (bn n) :=
      fun n => Classical.choose_spec (Classical.choose_spec (happrox n))
    have hdiv_zero : Tendsto (fun n : ℕ => (b - a) / ((n : ℝ) + 3)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 3)) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    have han_tend : Tendsto an atTop (𝓝 a) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
        (fun n => (hspec n).1) (fun n => (hspec n).2.1)
      simpa using tendsto_const_nhds.add hdiv_zero
    have hbn_tend : Tendsto bn atTop (𝓝 b) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun n => (hspec n).2.2.1) (fun n => (hspec n).2.2.2.1)
      simpa using tendsto_const_nhds.sub hdiv_zero
    have hFa : Tendsto (fun n => F (an n)) atTop (𝓝 (F a)) := (hF.tendsto a).comp han_tend
    have hFb : Tendsto (fun n => F (bn n)) atTop (𝓝 (F b)) := (hF.tendsto b).comp hbn_tend
    have hFeq : (fun n => F (an n)) = (fun n => F (bn n)) := funext fun n => (hspec n).2.2.2.2
    rw [hFeq] at hFa
    exact tendsto_nhds_unique hFa hFb

private lemma minimal_validSet_eq_iff {X : Type*} {F : ℝ → X} {M : Set ℝ}
    (hM : ValidSet F M) (hmin : ∀ C : Set ℝ, ValidSet F C → C ⊆ M → C = M)
    {u v : ℝ} (hu : u ∈ M) (hv : v ∈ M) (huv : u < v) :
    F u = F v ↔ Ioo u v ∩ M = ∅ := by
  constructor
  · intro hFuv
    let M' : Set ℝ := M \ Ioo u v
    have hM'_valid : ValidSet F M' := by
      refine ⟨hM.1.inter isOpen_Ioo.isClosed_compl, sdiff_subset.trans hM.2.1,
        ⟨hM.2.2.1, fun h0 => by linarith [(hM.2.1 hu).1, h0.1]⟩,
        ⟨hM.2.2.2.1, fun h1 => by linarith [(hM.2.1 hv).2, h1.2]⟩, ?_⟩
      intro a ha b hb hab hemp
      have huM' : u ∈ M' := ⟨hu, fun h => lt_irrefl u h.1⟩
      have hvM' : v ∈ M' := ⟨hv, fun h => lt_irrefl v h.2⟩
      have hu_not : u ∉ Ioo a b := fun h => Set.eq_empty_iff_forall_notMem.mp hemp u ⟨h, huM'⟩
      have hv_not : v ∉ Ioo a b := fun h => Set.eq_empty_iff_forall_notMem.mp hemp v ⟨h, hvM'⟩
      by_cases hbu : b ≤ u
      · apply hM.2.2.2.2 a ha.1 b hb.1 hab
        ext z
        simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hz hzM
        exact Set.eq_empty_iff_forall_notMem.mp hemp z
          ⟨hz, hzM, fun hzu => by linarith [hz.2, hzu.1]⟩
      · by_cases hva : v ≤ a
        · apply hM.2.2.2.2 a ha.1 b hb.1 hab
          ext z
          simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
          intro hz hzM
          exact Set.eq_empty_iff_forall_notMem.mp hemp z
            ⟨hz, hzM, fun hzv => by linarith [hz.1, hzv.2]⟩
        · push Not at hbu hva
          have hua : u ≤ a := by
            by_contra h
            push Not at h
            exact hu_not ⟨h, hbu⟩
          have hbv : b ≤ v := by
            by_contra h
            push Not at h
            exact hv_not ⟨hva, h⟩
          have hau : a = u := by
            rcases eq_or_lt_of_le hua with hEq | hlt
            · exact hEq.symm
            · exact (ha.2 ⟨hlt, lt_of_lt_of_le hab hbv⟩).elim
          have hbv_eq : b = v := by
            rcases eq_or_lt_of_le hbv with hEq | hlt
            · exact hEq
            · exact (hb.2 ⟨lt_of_le_of_lt hua hab, hlt⟩).elim
          rw [hau, hbv_eq, hFuv]
    have hEq : M' = M := hmin M' hM'_valid sdiff_subset
    ext z
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hz hzM
    have hzM' : z ∈ M' := hEq.symm ▸ hzM
    exact hzM'.2 hz
  · exact hM.2.2.2.2 u hu v hv huv

private lemma path_to_arc {X : Type*} [TopologicalSpace X] [T2Space X]
    {x y : X} (hxy : x ≠ y) (f : Path x y) :
    ∃ p : Path x y, Function.Injective p := by
  let F : ℝ → X := fun t => f (Set.projIcc (0 : ℝ) 1 zero_le_one t)
  have hF_cont : Continuous F := f.continuous.comp continuous_projIcc
  have hF0 : F 0 = x := by
    change f (Set.projIcc (0 : ℝ) 1 zero_le_one 0) = x
    have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : unitInterval) := by
      ext; simp [Set.projIcc_left]
    rw [h0, f.source]
  have hF1 : F 1 = y := by
    change f (Set.projIcc (0 : ℝ) 1 zero_le_one 1) = y
    have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = (1 : unitInterval) := by
      ext; simp [Set.projIcc_right]
    rw [h1, f.target]
  obtain ⟨M, hM, hM_min⟩ := exists_minimal_validSet hF_cont
  let Q := { p : X // p ∈ F '' M }
  let fiber : Q → Set ℝ := fun p => { t ∈ M | F t = p.1 }
  have hfiber_ne : ∀ p : Q, (fiber p).Nonempty := fun p => by
    rcases p.2 with ⟨t, htM, hFt⟩
    exact ⟨t, htM, hFt⟩
  have hfiber_cl : ∀ p : Q, IsClosed (fiber p) := fun p =>
    hM.1.inter (isClosed_singleton.preimage hF_cont)
  have hfiber_bddBelow : ∀ p : Q, BddBelow (fiber p) := fun _ => ⟨0, fun _ ht => (hM.2.1 ht.1).1⟩
  have hfiber_bddAbove : ∀ p : Q, BddAbove (fiber p) := fun _ => ⟨1, fun _ ht => (hM.2.1 ht.1).2⟩
  let lo : Q → ℝ := fun p => sInf (fiber p)
  let hi : Q → ℝ := fun p => sSup (fiber p)
  have hlo_mem : ∀ p : Q, lo p ∈ fiber p := fun p =>
    (hfiber_cl p).csInf_mem (hfiber_ne p) (hfiber_bddBelow p)
  have hhi_mem : ∀ p : Q, hi p ∈ fiber p := fun p =>
    (hfiber_cl p).csSup_mem (hfiber_ne p) (hfiber_bddAbove p)
  have hlo_le : ∀ {p : Q} {t : ℝ}, t ∈ fiber p → lo p ≤ t := fun ht =>
    csInf_le (hfiber_bddBelow _) ht
  have hle_hi : ∀ {p : Q} {t : ℝ}, t ∈ fiber p → t ≤ hi p := fun ht =>
    le_csSup (hfiber_bddAbove _) ht
  have hlo_le_hi : ∀ p : Q, lo p ≤ hi p := fun p => hlo_le (hhi_mem p)
  have hgap_fiber : ∀ p : Q, Ioo (lo p) (hi p) ∩ M = ∅ := fun p => by
    rcases eq_or_lt_of_le (hlo_le_hi p) with hEq | hlt
    · rw [hEq, Ioo_self, empty_inter]
    · exact (minimal_validSet_eq_iff hM hM_min (hlo_mem p).1 (hhi_mem p).1 hlt).mp
        ((hlo_mem p).2.trans (hhi_mem p).2.symm)
  have hlo_inj : Function.Injective lo := fun p q h => by
    apply Subtype.ext
    have hp := (hlo_mem p).2
    have hq := (hlo_mem q).2
    rw [← hp, h, hq]
  have hhi_lt_lo : ∀ {p q : Q}, lo p < lo q → hi p < lo q := by
    intro p q hlt
    have hne : p ≠ q := fun h => by subst h; exact lt_irrefl _ hlt
    have hq_not_fiber : lo q ∉ fiber p := fun h => hne (Subtype.ext (h.2.symm.trans (hlo_mem q).2))
    have hq_ne_hi : lo q ≠ hi p := fun h => hq_not_fiber (h ▸ hhi_mem p)
    by_contra hge
    push Not at hge
    have hq_lt_hi : lo q < hi p := lt_of_le_of_ne hge hq_ne_hi
    exact Set.eq_empty_iff_forall_notMem.mp (hgap_fiber p) (lo q) ⟨⟨hlt, hq_lt_hi⟩, (hlo_mem q).1⟩
  let : LinearOrder Q := LinearOrder.lift' lo hlo_inj
  have hle_iff : ∀ p q : Q, p ≤ q ↔ lo p ≤ lo q := fun _ _ => Iff.rfl
  have hlt_iff : ∀ p q : Q, p < q ↔ lo p < lo q := fun _ _ => Iff.rfl
  have hlt_iff_hi_lt_lo : ∀ p q : Q, p < q ↔ hi p < lo q := fun p q =>
    ⟨fun h => hhi_lt_lo h, fun h => (hlt_iff p q).mpr (lt_of_le_of_lt (hlo_le_hi p) h)⟩
  have hmk_mono : ∀ {t s : ℝ} (ht : t ∈ M) (hs : s ∈ M), t ≤ s →
      (⟨F t, t, ht, rfl⟩ : Q) ≤ ⟨F s, s, hs, rfl⟩ := by
    intro t s ht hs hts
    by_contra hgt
    push Not at hgt
    have h1 : hi ⟨F s, s, hs, rfl⟩ < lo ⟨F t, t, ht, rfl⟩ := (hlt_iff_hi_lt_lo _ _).mp hgt
    have h2 : s ≤ hi ⟨F s, s, hs, rfl⟩ := hle_hi ⟨hs, rfl⟩
    have h3 : lo ⟨F t, t, ht, rfl⟩ ≤ t := hlo_le ⟨ht, rfl⟩
    linarith
  let x₀ : Q := ⟨x, 0, hM.2.2.1, hF0⟩
  let y₀ : Q := ⟨y, 1, hM.2.2.2.1, hF1⟩
  have hx₀_le : ∀ p : Q, x₀ ≤ p := fun p => by
    rw [hle_iff]
    have h0 : lo x₀ ≤ 0 := hlo_le ⟨hM.2.2.1, hF0⟩
    have hp0 : 0 ≤ lo p := (hM.2.1 (hlo_mem p).1).1
    linarith
  have hle_y₀ : ∀ p : Q, p ≤ y₀ := fun p => by
    by_contra hgt
    push Not at hgt
    have h1 : hi y₀ < lo p := (hlt_iff_hi_lt_lo _ _).mp hgt
    have h2 : 1 ≤ hi y₀ := hle_hi ⟨hM.2.2.2.1, hF1⟩
    have h3 : lo p ≤ 1 := (hM.2.1 (hlo_mem p).1).2
    linarith
  have hx₀_lt_y₀ : x₀ < y₀ := lt_of_le_of_ne (hx₀_le y₀) fun h => hxy (congrArg Subtype.val h)
  -- Order completeness (sSup for nonempty subsets of Q)
  have hqSup : ∀ S : Set Q, S.Nonempty → ∃ q : Q, IsLUB S q := by
    intro S hS
    let A : Set ℝ := lo '' S
    have hA_ne : A.Nonempty := hS.image lo
    have hA_bdd : BddAbove A := ⟨1, by rintro _ ⟨p, _, rfl⟩; exact (hM.2.1 (hlo_mem p).1).2⟩
    have hA_sub : A ⊆ M := by rintro _ ⟨p, _, rfl⟩; exact (hlo_mem p).1
    let tStar : ℝ := sSup A
    have htStar_M : tStar ∈ M := hM.1.closure_subset_iff.mpr hA_sub (csSup_mem_closure hA_ne hA_bdd)
    let qStar : Q := ⟨F tStar, tStar, htStar_M, rfl⟩
    refine ⟨qStar, ?_, ?_⟩
    · intro p hp
      by_contra hgt
      push Not at hgt
      have h1 : hi qStar < lo p := (hlt_iff_hi_lt_lo _ _).mp hgt
      have h2 : lo p ≤ tStar := le_csSup hA_bdd ⟨p, hp, rfl⟩
      have h3 : tStar ≤ hi qStar := hle_hi ⟨htStar_M, rfl⟩
      linarith
    · intro u hu
      have ht_le : tStar ≤ lo u := csSup_le hA_ne (by rintro _ ⟨p, hp, rfl⟩; exact hu hp)
      have hq_le : qStar ≤ ⟨F (lo u), lo u, (hlo_mem u).1, rfl⟩ := hmk_mono htStar_M (hlo_mem u).1 ht_le
      have hu_eq : (⟨F (lo u), lo u, (hlo_mem u).1, rfl⟩ : Q) = u := Subtype.ext (hlo_mem u).2
      rwa [hu_eq] at hq_le
  -- Countable order-dense subset D ⊆ (x₀, y₀)
  classical
  let pickRat : ℚ × ℚ → Q := fun r =>
    if h : (Ioo (r.1 : ℝ) (r.2 : ℝ) ∩ M).Nonempty then
      ⟨F h.some, h.some, h.some_mem.2, rfl⟩
    else x₀
  let D : Set Q := { q : Q | x₀ < q ∧ q < y₀ ∧ q ∈ range pickRat }
  have hD_between : ∀ p q : Q, p < q → ∃ d ∈ D, p < d ∧ d < q := by
    intro p q hpq
    have hhi_lt : hi p < lo q := (hlt_iff_hi_lt_lo p q).mp hpq
    have hne_gap : (Ioo (hi p) (lo q) ∩ M).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro hemp
      have hFeq : F (hi p) = F (lo q) := hM.2.2.2.2 (hi p) (hhi_mem p).1 (lo q) (hlo_mem q).1 hhi_lt hemp
      have hpeq : p = q := Subtype.ext ((hhi_mem p).2.symm.trans (hFeq.trans (hlo_mem q).2))
      exact hpq.ne hpeq
    obtain ⟨w, ⟨hw1, hw2⟩, hwM⟩ := hne_gap
    obtain ⟨r₁, hr₁1, hr₁2⟩ := exists_rat_btwn hw1
    obtain ⟨r₂, hr₂1, hr₂2⟩ := exists_rat_btwn hw2
    have hr_ne : (Ioo (r₁ : ℝ) (r₂ : ℝ) ∩ M).Nonempty := ⟨w, ⟨hr₁2, hr₂1⟩, hwM⟩
    let w' : ℝ := hr_ne.some
    have hw'_int : w' ∈ Ioo (r₁ : ℝ) (r₂ : ℝ) := hr_ne.some_mem.1
    have hw'_M : w' ∈ M := hr_ne.some_mem.2
    let d : Q := ⟨F w', w', hw'_M, rfl⟩
    have hd_eq : pickRat (r₁, r₂) = d := dif_pos hr_ne
    have hpd : p < d := by
      have hne_pd : p ≠ d := fun h => by
        have hw'_f : w' ∈ fiber p := ⟨hw'_M, congrArg Subtype.val h.symm⟩
        linarith [hle_hi hw'_f, hw'_int.1]
      refine lt_of_le_of_ne ?_ hne_pd
      have h1 : hi p < w' := lt_trans hr₁1 hw'_int.1
      have h2 := hmk_mono (hhi_mem p).1 hw'_M h1.le
      have hp_eq : (⟨F (hi p), hi p, (hhi_mem p).1, rfl⟩ : Q) = p := Subtype.ext (hhi_mem p).2
      rwa [hp_eq] at h2
    have hdq : d < q := by
      have hne_dq : d ≠ q := fun h => by
        have hw'_f : w' ∈ fiber q := ⟨hw'_M, congrArg Subtype.val h⟩
        linarith [hlo_le hw'_f, hw'_int.2]
      refine lt_of_le_of_ne ?_ hne_dq
      have h1 : w' < lo q := lt_trans hw'_int.2 hr₂2
      have h2 := hmk_mono hw'_M (hlo_mem q).1 h1.le
      have hq_eq : (⟨F (lo q), lo q, (hlo_mem q).1, rfl⟩ : Q) = q := Subtype.ext (hlo_mem q).2
      rwa [hq_eq] at h2
    exact ⟨d, ⟨lt_of_le_of_lt (hx₀_le p) hpd, lt_of_lt_of_le hdq (hle_y₀ q), ⟨(r₁, r₂), hd_eq⟩⟩, hpd, hdq⟩
  have hD_count : Countable ↥D := by
    have hsub : D ⊆ range pickRat := fun _ h => h.2.2
    exact ((countable_range pickRat).mono hsub).to_subtype
  have hD_dense : DenselyOrdered ↥D := ⟨by
    rintro ⟨a, _⟩ ⟨b, _⟩ hab
    obtain ⟨d, hd, h1, h2⟩ := hD_between a b hab
    exact ⟨⟨d, hd⟩, h1, h2⟩⟩
  have hD_noMin : NoMinOrder ↥D := ⟨by
    rintro ⟨a, ha⟩
    obtain ⟨d, hd, _, h2⟩ := hD_between x₀ a ha.1
    exact ⟨⟨d, hd⟩, h2⟩⟩
  have hD_noMax : NoMaxOrder ↥D := ⟨by
    rintro ⟨a, ha⟩
    obtain ⟨d, hd, h1, _⟩ := hD_between a y₀ ha.2.1
    exact ⟨⟨d, hd⟩, h1⟩⟩
  have hD_ne : Nonempty ↥D := by
    obtain ⟨d, hd, _, _⟩ := hD_between x₀ y₀ hx₀_lt_y₀
    exact ⟨⟨d, hd⟩⟩
  let Qrat := Ioo (0 : ℚ) 1
  have hQrat_dense : DenselyOrdered ↥Qrat := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hab =>
    ⟨⟨(a + b) / 2, by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩,
      by change a < (a + b) / 2; linarith [show a < b from hab],
      by change (a + b) / 2 < b; linarith [show a < b from hab]⟩⟩
  have hQrat_noMin : NoMinOrder ↥Qrat := ⟨fun ⟨a, ha⟩ =>
    ⟨⟨a / 2, by linarith [ha.1], by linarith [ha.2]⟩, by change a / 2 < a; linarith [ha.1]⟩⟩
  have hQrat_noMax : NoMaxOrder ↥Qrat := ⟨fun ⟨a, ha⟩ =>
    ⟨⟨(a + 1) / 2, by linarith [ha.1], by linarith [ha.2]⟩, by change a < (a + 1) / 2; linarith [ha.2]⟩⟩
  have hQrat_ne : Nonempty ↥Qrat := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  -- Cantor's back-and-forth isomorphism between ℚ ∩ (0, 1) and D
  obtain ⟨e⟩ := Order.iso_of_countable_dense (α := ↥Qrat) (β := ↥D)
  -- Extend e to an order isomorphism unitInterval ≃o Q
  let cutSet (s : unitInterval) : Set Q :=
    {x₀} ∪ { q : Q | ∃ r : ↥Qrat, (r.1 : ℝ) ≤ s.1 ∧ (e r).1 = q }
  have hcut_ne : ∀ s : unitInterval, (cutSet s).Nonempty := fun _ => ⟨x₀, Or.inl rfl⟩
  let g : unitInterval → Q := fun s => Classical.choose (hqSup (cutSet s) (hcut_ne s))
  have hg_lub : ∀ s : unitInterval, IsLUB (cutSet s) (g s) :=
    fun s => Classical.choose_spec (hqSup (cutSet s) (hcut_ne s))
  have hg0 : g 0 = x₀ := by
    refine le_antisymm ((hg_lub 0).2 ?_) ((hg_lub 0).1 (Or.inl rfl))
    rintro q (rfl | ⟨r, hr, rfl⟩)
    · exact le_rfl
    · exfalso
      have hr0 : (0 : ℝ) < (r.1 : ℝ) := by exact_mod_cast r.2.1
      have : (r.1 : ℝ) ≤ 0 := hr
      linarith
  have hg1 : g 1 = y₀ := by
    refine le_antisymm (hle_y₀ _) ?_
    by_contra hlt
    push Not at hlt
    obtain ⟨d, hd, h1, _⟩ := hD_between (g 1) y₀ hlt
    let r : ↥Qrat := e.symm ⟨d, hd⟩
    have hr_le : (r.1 : ℝ) ≤ (1 : unitInterval).1 := by
      have : (r.1 : ℝ) < 1 := by exact_mod_cast r.2.2
      exact this.le
    have hd_cut : d ∈ cutSet 1 := Or.inr ⟨r, hr_le, by simp [r]⟩
    have hd_le : d ≤ g 1 := (hg_lub 1).1 hd_cut
    exact not_lt_of_ge hd_le h1
  have hg_strict : StrictMono g := by
    intro s₁ s₂ hs
    obtain ⟨q₁, hq₁1, hq₁2⟩ := exists_rat_btwn (show s₁.1 < s₂.1 from hs)
    obtain ⟨q₂, hq₂1, hq₂2⟩ := exists_rat_btwn hq₁2
    have hq₁_mem : q₁ ∈ Qrat := ⟨by exact_mod_cast (lt_of_le_of_lt s₁.2.1 hq₁1),
      by exact_mod_cast (lt_of_lt_of_le hq₁2 s₂.2.2)⟩
    have hq₂_mem : q₂ ∈ Qrat := ⟨by exact_mod_cast (lt_of_le_of_lt s₁.2.1 (lt_trans hq₁1 hq₂1)),
      by exact_mod_cast (lt_of_lt_of_le hq₂2 s₂.2.2)⟩
    let r₁ : ↥Qrat := ⟨q₁, hq₁_mem⟩
    let r₂ : ↥Qrat := ⟨q₂, hq₂_mem⟩
    have hr12 : r₁ < r₂ := by exact_mod_cast hq₂1
    have he12 : (e r₁).1 < (e r₂).1 := e.strictMono hr12
    have hg1_le : g s₁ ≤ (e r₁).1 := by
      refine (hg_lub s₁).2 ?_
      rintro q (rfl | ⟨r, hr, rfl⟩)
      · exact (e r₁).2.1.le
      · have hrr₁ : r < r₁ := by
          have : (r.1 : ℝ) < (r₁.1 : ℝ) := lt_of_le_of_lt hr hq₁1
          exact_mod_cast this
        exact (e.strictMono hrr₁).le
    have he2_le : (e r₂).1 ≤ g s₂ := (hg_lub s₂).1 (Or.inr ⟨r₂, hq₂2.le, rfl⟩)
    exact lt_of_le_of_lt hg1_le (lt_of_lt_of_le he12 he2_le)
  have hg_surj : Function.Surjective g := by
    intro p
    let T : Set ℝ := {0} ∪ { t : ℝ | ∃ r : ↥Qrat, (e r).1 ≤ p ∧ (r.1 : ℝ) = t }
    have hT_ne : T.Nonempty := ⟨0, Or.inl rfl⟩
    have hT_bdd : BddAbove T := ⟨1, by
      rintro t (rfl | ⟨r, _, rfl⟩)
      · exact zero_le_one
      · exact (by exact_mod_cast r.2.2 : (r.1 : ℝ) < 1).le⟩
    let sStar : ℝ := sSup T
    have hs0 : 0 ≤ sStar := le_csSup hT_bdd (Or.inl rfl)
    have hs1 : sStar ≤ 1 := csSup_le hT_ne fun t ht => by
      rcases ht with rfl | ⟨r, _, rfl⟩
      · exact zero_le_one
      · exact (by exact_mod_cast r.2.2 : (r.1 : ℝ) < 1).le
    let s : unitInterval := ⟨sStar, hs0, hs1⟩
    refine ⟨s, le_antisymm ?_ ?_⟩
    · refine (hg_lub s).2 ?_
      rintro q (rfl | ⟨r, hr, rfl⟩)
      · exact hx₀_le p
      · by_contra hgt
        push Not at hgt
        obtain ⟨d, hd, h1, h2⟩ := hD_between p (e r).1 hgt
        let r' : ↥Qrat := e.symm ⟨d, hd⟩
        have hr'_lt : r' < r := by
          rw [← e.lt_iff_lt]
          have h2' : (⟨d, hd⟩ : ↥D) < e r := h2
          simpa [r'] using h2'
        have hT_le_r' : ∀ t ∈ T, t ≤ (r'.1 : ℝ) := by
          rintro t (rfl | ⟨r'', hr'', rfl⟩)
          · exact (by exact_mod_cast r'.2.1 : (0 : ℝ) < (r'.1 : ℝ)).le
          · have hlt_e : (e r'').1 < (e r').1 := lt_of_le_of_lt hr'' (by simpa [r'] using h1)
            have hlt_r : r'' < r' := e.lt_iff_lt.mp hlt_e
            exact (by exact_mod_cast hlt_r : (r''.1 : ℝ) < (r'.1 : ℝ)).le
        have hs_le : sStar ≤ (r'.1 : ℝ) := csSup_le hT_ne hT_le_r'
        have hr'_lt_r : (r'.1 : ℝ) < (r.1 : ℝ) := by exact_mod_cast hr'_lt
        linarith [show (r.1 : ℝ) ≤ sStar from hr]
    · by_contra hlt
      push Not at hlt
      obtain ⟨d, hd, h1, h2⟩ := hD_between (g s) p hlt
      let r : ↥Qrat := e.symm ⟨d, hd⟩
      have hr_T : (r.1 : ℝ) ∈ T := Or.inr ⟨r, by simpa [r] using h2.le, rfl⟩
      have hr_le : (r.1 : ℝ) ≤ s.1 := le_csSup hT_bdd hr_T
      have hd_cut : d ∈ cutSet s := Or.inr ⟨r, hr_le, by simp [r]⟩
      have hd_le : d ≤ g s := (hg_lub s).1 hd_cut
      exact not_lt_of_ge hd_le h1
  let gIso : unitInterval ≃o Q := hg_strict.orderIsoOfSurjective g hg_surj
  -- Show gIso.symm ∘ F|_M : M → unitInterval is continuous and closed, hence gIso is continuous into X
  let φ : ↥M → unitInterval := fun t => gIso.symm ⟨F t.1, t.1, t.2, rfl⟩
  have hφ_surj : Function.Surjective φ := fun s => by
    obtain ⟨t, htM, hFt⟩ := (gIso s).2
    refine ⟨⟨t, htM⟩, ?_⟩
    simp only [φ]
    have hEq : (⟨F t, t, htM, rfl⟩ : Q) = gIso s := Subtype.ext hFt
    rw [hEq, gIso.symm_apply_apply]
  have hφ_cont : Continuous φ := by
    rw [OrderTopology.continuous_iff]
    intro c
    let q : Q := gIso c
    constructor
    · have hpre : φ ⁻¹' Ioi c = Subtype.val ⁻¹' Ioi (hi q) := by
        ext ⟨t, ht⟩
        simp only [mem_preimage, mem_Ioi, φ, gIso.lt_symm_apply]
        constructor
        · intro hlt
          have h1 : hi q < lo ⟨F t, t, ht, rfl⟩ := (hlt_iff_hi_lt_lo q _).mp hlt
          exact lt_of_lt_of_le h1 (hlo_le ⟨ht, rfl⟩)
        · intro hlt
          have hne : q ≠ ⟨F t, t, ht, rfl⟩ := fun h => by
            have htf : t ∈ fiber q := ⟨ht, congrArg Subtype.val h.symm⟩
            linarith [hle_hi htf]
          refine lt_of_le_of_ne ?_ hne
          have h1 := hmk_mono (hhi_mem q).1 ht hlt.le
          have hq_eq : (⟨F (hi q), hi q, (hhi_mem q).1, rfl⟩ : Q) = q := Subtype.ext (hhi_mem q).2
          rwa [hq_eq] at h1
      rw [hpre]
      exact isOpen_Ioi.preimage continuous_subtype_val
    · have hpre : φ ⁻¹' Iio c = Subtype.val ⁻¹' Iio (lo q) := by
        ext ⟨t, ht⟩
        simp only [mem_preimage, mem_Iio, φ, gIso.symm_apply_lt]
        constructor
        · intro hlt
          have h1 : hi ⟨F t, t, ht, rfl⟩ < lo q := (hlt_iff_hi_lt_lo _ q).mp hlt
          exact lt_of_le_of_lt (hle_hi ⟨ht, rfl⟩) h1
        · intro hlt
          have hne : (⟨F t, t, ht, rfl⟩ : Q) ≠ q := fun h => by
            have htf : t ∈ fiber q := ⟨ht, congrArg Subtype.val h⟩
            linarith [hlo_le htf]
          refine lt_of_le_of_ne ?_ hne
          have h1 := hmk_mono ht (hlo_mem q).1 hlt.le
          have hq_eq : (⟨F (lo q), lo q, (hlo_mem q).1, rfl⟩ : Q) = q := Subtype.ext (hlo_mem q).2
          rwa [hq_eq] at h1
      rw [hpre]
      exact isOpen_Iio.preimage continuous_subtype_val
  have hM_comp : CompactSpace ↥M :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.of_isClosed_subset hM.1 hM.2.1)
  have hφ_closed : IsClosedMap φ := hφ_cont.isClosedMap
  have hp_cont : Continuous (fun s : unitInterval => (gIso s).1) := by
    rw [continuous_iff_isClosed]
    intro E hE
    have hpre_eq : (fun s : unitInterval => (gIso s).1) ⁻¹' E =
        φ '' ((fun t : ↥M => F t.1) ⁻¹' E) := by
      ext s
      constructor
      · intro hs
        obtain ⟨t, rfl⟩ := hφ_surj s
        refine ⟨t, ?_, rfl⟩
        simpa [φ] using hs
      · rintro ⟨t, ht, rfl⟩
        simpa [φ] using ht
    rw [hpre_eq]
    exact hφ_closed _ (hE.preimage (hF_cont.comp continuous_subtype_val))
  refine ⟨⟨⟨fun s => (gIso s).1, hp_cont⟩, ?_, ?_⟩, Subtype.val_injective.comp gIso.injective⟩
  · change (g 0).1 = x
    rw [hg0]
  · change (g 1).1 = y
    rw [hg1]

end Mo467162

theorem OMA.solution : type_of% @OMA.S_mo_467162.main := by
  intro K hK_comp hK_conn hK_meas x hx y hy hxy
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK_comp
  have : ConnectedSpace ↥K := isConnected_iff_connectedSpace.mp hK_conn
  have : LocallyConnectedSpace ↥K :=
    Mo467162.locallyConnectedSpace_of_hausdorffMeasure_frontier_lt_top hK_comp hK_conn hK_meas
  obtain ⟨γ⟩ := Mo467162.peano_joined (⟨x, hx⟩ : ↥K) ⟨y, hy⟩
  have hxy' : (⟨x, hx⟩ : ↥K) ≠ ⟨y, hy⟩ := fun h => hxy (congrArg Subtype.val h)
  obtain ⟨pK, hpK_inj⟩ := Mo467162.path_to_arc hxy' γ
  refine ⟨pK.map continuous_subtype_val, Subtype.val_injective.comp hpK_inj, ?_⟩
  rintro z ⟨t, rfl⟩
  exact (pK t).2
