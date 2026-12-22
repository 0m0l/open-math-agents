import OMAStatements.S_mo_42094

open Set Function
open scoped NNReal ComplexOrder

namespace OMA.S_mo_42094

noncomputable section

variable {p : ℕ} [Fact p.Prime]

private theorem assemble_surjective : Function.Surjective (assemble p) := by
  classical
  intro f
  have hf : IsLocallyConstant (f : ℚ_[p] → ℂ) ∧ HasCompactSupport (f : ℚ_[p] → ℂ) :=
    f.property
  let K := tsupport (f : ℚ_[p] → ℂ)
  let : CompactSpace K := isCompact_iff_compactSpace.mp hf.2
  let g : K → ℂ := fun x => f.val x
  have hfinite : (Set.range g).Finite :=
    (hf.1.comp_continuous continuous_subtype_val).range_finite
  let values := hfinite.toFinset.erase 0
  let fiber (z : ℂ) : CompactOpen p := by
    by_cases hz : z = 0
    · exact ⟨∅, isCompact_empty, isOpen_empty⟩
    · refine ⟨{ x | f.val x = z }, hf.2.of_isClosed_subset (hf.1.isClosed_fiber z) ?_,
        hf.1.isOpen_fiber z⟩
      intro x hx
      exact subset_closure (show f.val x ≠ 0 by simpa only [mem_ofPred_eq.mp hx] using hz)
  have hfiber (z : ℂ) (hz : z ≠ 0) : (fiber z).val = {x | f.val x = z} := by
    simp [fiber, hz]
  refine ⟨∑ z ∈ values, Finsupp.single (fiber z) z, ?_⟩
  apply Subtype.ext
  funext x
  simp only [map_sum, assemble, Finsupp.linearCombination_single, Submodule.coe_sum,
    Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply]
  have hterm (z : ℂ) (hz : z ∈ values) :
      z • (atom (fiber z)).val x = if f.val x = z then z else 0 := by
    have hnz := (Finset.mem_erase.mp hz).1
    by_cases h : f.val x = z
    · have hx : x ∈ (fiber z).val := by rw [hfiber z hnz]; exact h
      simp [h, atom, Set.indicator_of_mem, hx, smul_eq_mul]
    · have hx : x ∉ (fiber z).val := by rw [hfiber z hnz]; exact h
      simp [h, atom, Set.indicator_of_notMem, hx]
  rw [Finset.sum_congr rfl hterm]
  by_cases hx : f.val x = 0
  · rw [Finset.sum_eq_zero]
    · exact hx.symm
    · intro z hz
      simp [hx, Ne.symm (Finset.mem_erase.mp hz).1]
  · have hK : x ∈ K := subset_closure hx
    have hmem : f.val x ∈ values :=
      Finset.mem_erase.mpr ⟨hx, hfinite.mem_toFinset.mpr ⟨⟨x, hK⟩, rfl⟩⟩
    rw [Finset.sum_eq_single_of_mem (f.val x) hmem]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]

private theorem cost_nonneg (w : CompactOpen p → ℝ≥0) (c : CompactOpen p →₀ ℂ) :
    0 ≤ cost w c :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (NNReal.zero_le_coe) (norm_nonneg _)

private theorem cost_add_le (w : CompactOpen p → ℝ≥0) (a b : CompactOpen p →₀ ℂ) :
    cost w (a + b) ≤ cost w a + cost w b := by
  classical
  simp only [cost, Finsupp.sum]
  rw [Finset.sum_subset (Finsupp.support_add) (fun u _ hu => by
        simp [Finsupp.notMem_support_iff.mp hu])]
  rw [Finset.sum_subset (Finset.subset_union_left : a.support ⊆ a.support ∪ b.support)
    (fun u _ hu => by simp [Finsupp.notMem_support_iff.mp hu]),
    Finset.sum_subset (Finset.subset_union_right : b.support ⊆ a.support ∪ b.support)
    (fun u _ hu => by simp [Finsupp.notMem_support_iff.mp hu]), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ => by
    simp only [Finsupp.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (NNReal.zero_le_coe)

private theorem cost_smul (w : CompactOpen p → ℝ≥0) (z : ℂ) (c : CompactOpen p →₀ ℂ) :
    cost w (z • c) = ‖z‖ * cost w c := by
  classical
  simp only [cost, Finsupp.sum]
  rw [Finset.sum_subset (Finsupp.support_smul) (fun u _ hu => by
    simp [Finsupp.notMem_support_iff.mp hu]), Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by
    simp only [Finsupp.smul_apply, smul_eq_mul, norm_mul]
    ring

private theorem cost_set_bdd (w : CompactOpen p → ℝ≥0) (f : testFunctions ℚ_[p]) :
    BddBelow (cost w '' {c | assemble p c = f}) :=
  ⟨0, by rintro _ ⟨c, _, rfl⟩; exact cost_nonneg w c⟩

private theorem cost_set_nonempty (w : CompactOpen p → ℝ≥0) (f : testFunctions ℚ_[p]) :
    (cost w '' {c | assemble p c = f}).Nonempty := by
  obtain ⟨c, hc⟩ := assemble_surjective f
  exact ⟨cost w c, c, hc, rfl⟩

private theorem weighted_le (w : CompactOpen p → ℝ≥0)
    (f : testFunctions ℚ_[p]) {c : CompactOpen p →₀ ℂ} (hc : assemble p c = f) :
    weighted w f ≤ cost w c :=
  csInf_le (cost_set_bdd w f) ⟨c, hc, rfl⟩

private theorem exists_presentation_lt (w : CompactOpen p → ℝ≥0)
    (f : testFunctions ℚ_[p]) {r : ℝ} (hr : weighted w f < r) :
    ∃ c, assemble p c = f ∧ cost w c < r := by
  obtain ⟨_, ⟨c, hc, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (cost_set_nonempty w f) hr
  exact ⟨c, hc, hlt⟩

private theorem weighted_zero (w : CompactOpen p → ℝ≥0) :
    weighted w (0 : testFunctions ℚ_[p]) = 0 := by
  apply le_antisymm
  · simpa [cost] using weighted_le w 0 (map_zero (assemble p))
  · apply le_csInf (cost_set_nonempty w 0)
    rintro _ ⟨c, _, rfl⟩
    exact cost_nonneg w c

private def weightedSeminorm (w : CompactOpen p → ℝ≥0) : Seminorm ℂ (testFunctions ℚ_[p]) :=
  Seminorm.ofSMulLE (weighted w) (weighted_zero w)
    (by
      intro f g
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨a, ha, hal⟩ := exists_presentation_lt w f (show
        weighted w f < weighted w f + ε / 2 by linarith)
      obtain ⟨b, hb, hbl⟩ := exists_presentation_lt w g (show
        weighted w g < weighted w g + ε / 2 by linarith)
      have h := weighted_le w (f + g) (c := a + b) (by rw [map_add, ha, hb])
      linarith [cost_add_le w a b])
    (by
      intro z f
      by_cases hz : z = 0
      · simp [hz, weighted_zero]
      · have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
        apply le_of_forall_pos_le_add
        intro ε hε
        obtain ⟨c, hc, hcl⟩ := exists_presentation_lt w f
          (lt_add_of_pos_right _ (div_pos hε hn))
        have h := weighted_le w (z • f) (c := z • c) (by rw [map_smul, hc])
        rw [cost_smul] at h
        apply h.trans
        calc
          ‖z‖ * cost w c ≤ ‖z‖ * (weighted w f + ε / ‖z‖) :=
            mul_le_mul_of_nonneg_left hcl.le hn.le
          _ = ‖z‖ * weighted w f + ε := by
            rw [mul_add, mul_div_cancel₀ _ hn.ne'])

private theorem weighted_cofinal (s : Seminorm ℂ (testFunctions ℚ_[p])) :
    ∃ w, s ≤ weightedSeminorm w := by
  let w : CompactOpen p → ℝ≥0 := fun U => ⟨s (atom U), apply_nonneg s _⟩
  refine ⟨w, fun f => ?_⟩
  change s f ≤ weighted w f
  apply le_csInf (cost_set_nonempty w f)
  rintro _ ⟨c, (hc : assemble p c = f), rfl⟩
  rw [← hc, assemble, Finsupp.linearCombination_apply]
  unfold cost Finsupp.sum
  exact (Finset.le_sum_of_subadditive s (map_zero s).le (map_add_le_add s) _ _).trans_eq
    (Finset.sum_congr rfl fun u _ => by
      rw [map_smul_eq_mul, mul_comm]
      rfl)

private theorem seminormTopology_antitone {s t : Seminorm ℂ (testFunctions ℚ_[p])}
    (h : s ≤ t) : seminormTopology t ≤ seminormTopology s := by
  apply continuous_id_iff_le.mp
  let tMetric := t.toAddGroupSeminorm.toSeminormedAddCommGroup.toPseudoMetricSpace
  let sMetric := s.toAddGroupSeminorm.toSeminormedAddCommGroup.toPseudoMetricSpace
  exact @LipschitzWith.continuous _ _ tMetric.toPseudoEMetricSpace sMetric.toPseudoEMetricSpace
    1 id (@LipschitzWith.mk_one _ _ tMetric sMetric id fun x y => h _)

private theorem weighted_topology :
    (⨅ w, seminormTopology (weightedSeminorm (p := p) w)) =
      ⨅ s : Seminorm ℂ (testFunctions ℚ_[p]), seminormTopology s := by
  apply le_antisymm
  · apply le_iInf
    intro s
    obtain ⟨w, hw⟩ := weighted_cofinal s
    exact (iInf_le _ w).trans (seminormTopology_antitone hw)
  · apply le_iInf
    intro w
    exact iInf_le _ (weightedSeminorm w)

/-- Values at finitely many ball centers determine every function in a stage. -/
private theorem stage_finite (a : Stage p) : FiniteDimensional ℂ (stage a) := by
  obtain ⟨centers, _, hfinite, hcover⟩ := a.compact_support.finite_cover_balls a.radius_pos
  letI : Finite centers := hfinite.to_subtype
  let evaluate : stage a →ₗ[ℂ] (centers → ℂ) :=
    { toFun f x := f.val.val x
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine FiniteDimensional.of_injective (V₂ := centers → ℂ) evaluate ?_
  intro f g h
  apply Subtype.ext
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ a.support
  · obtain ⟨y, hy⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hyc, hxy⟩ := mem_iUnion.mp hy
    have heq : f.val.val y = g.val.val y := congrFun h ⟨y, hyc⟩
    exact (f.property.2 x y hxy).trans (heq.trans (g.property.2 x y hxy).symm)
  · exact (f.property.1 x hx).trans (g.property.1 x hx).symm

private theorem stages_directed : Directed (· ≤ ·) (stage (p := p)) := by
  intro a b
  let c : Stage p := ⟨a.support ∪ b.support, a.compact_support.union b.compact_support,
    min a.radius b.radius, lt_min a.radius_pos b.radius_pos⟩
  refine ⟨c, ?_, ?_⟩
  · intro f hf
    exact ⟨fun x hx => hf.1 x (fun h => hx (Or.inl h)),
      fun x y hxy => hf.2 x y (hxy.trans_le (min_le_left _ _))⟩
  · intro f hf
    exact ⟨fun x hx => hf.1 x (fun h => hx (Or.inr h)),
      fun x y hxy => hf.2 x y (hxy.trans_le (min_le_right _ _))⟩

private theorem finite_radii {X : Type*} (r : X → ℝ) (hr : ∀ x, 0 < r x)
    (s : Finset X) : ∃ ε > 0, ∀ x ∈ s, ε ≤ r x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨ε, hε, hs⟩ := ih
    refine ⟨min (r x) ε, lt_min (hr x) hε, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hs y hy)

/-- Compactness of the support turns local constancy into a uniform radius. -/
private theorem stage_exhausts (f : testFunctions ℚ_[p]) : ∃ a : Stage p, f ∈ stage a := by
  classical
  let K := tsupport f.val
  have hK : IsCompact K := f.property.2
  have hzero (x : ℚ_[p]) (hx : x ∉ K) : f.val x = 0 := by
    by_contra hn
    exact hx (subset_closure hn)
  have hlocal (x : ℚ_[p]) :
      ∃ r > 0, Metric.ball x r ⊆ {y | f.val y = f.val x} :=
    Metric.mem_nhds_iff.mp (f.property.1.eventually_eq x)
  choose r hr hconst using hlocal
  obtain ⟨centers, hcover⟩ := hK.elim_finite_subcover (fun x => Metric.ball x (r x / 2))
    (fun _ => Metric.isOpen_ball) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (hr x))⟩)
  obtain ⟨ε, hε, hle⟩ := finite_radii (fun x => r x / 2) (fun x => half_pos (hr x)) centers
  refine ⟨⟨K, hK, ε, hε⟩, hzero, ?_⟩
  have hnear (x y : ℚ_[p]) (hx : x ∈ K) (hxy : dist x y < ε) : f.val x = f.val y := by
    obtain ⟨z, hz⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hzc, hxz⟩ := mem_iUnion.mp hz
    have hxz' : dist x z < r z / 2 := hxz
    have hyz : dist y z < r z := by
      have ht := dist_triangle y x z
      rw [dist_comm y x] at ht
      linarith [hle z hzc]
    exact (hconst z (show dist x z < r z by linarith [hr z])).trans
      (hconst z hyz).symm
  intro x y hxy
  by_cases hx : x ∈ K
  · exact hnear x y hx hxy
  · by_cases hy : y ∈ K
    · exact (hnear y x hy (by rwa [dist_comm])).symm
    · rw [hzero x hx, hzero y hy]

private theorem stage_inclusion_continuous (a : Stage p)
    {t : TopologicalSpace (testFunctions ℚ_[p])}
    (hadd : @IsTopologicalAddGroup (testFunctions ℚ_[p]) t _)
    (hsmul : @ContinuousSMul ℂ (testFunctions ℚ_[p]) _ _ t) :
    @Continuous _ _ (stageTopology a) t (stage a).subtype := by
  letI : FiniteDimensional ℂ (stage a) := stage_finite a
  haveI : @IsTopologicalAddGroup (stage a) (stageTopology a) _ := inferInstance
  haveI : @ContinuousSMul ℂ (stage a) _ _ (stageTopology a) := inferInstance
  haveI : @T2Space (stage a) (stageTopology a) := inferInstance
  letI : TopologicalSpace (testFunctions ℚ_[p]) := t
  letI : TopologicalSpace (stage a) := stageTopology a
  exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℂ)
    (E := stage a) (F' := testFunctions ℚ_[p]) (stage a).subtype

private theorem all_seminorms_admissible :
    admissible (⨅ s : Seminorm ℂ (testFunctions ℚ_[p]), seminormTopology s) := by
  let family : SeminormFamily ℂ (testFunctions ℚ_[p]) (Seminorm ℂ (testFunctions ℚ_[p])) := id
  let t := family.moduleFilterBasis.topology
  letI : TopologicalSpace (testFunctions ℚ_[p]) := t
  have hp : WithSeminorms family := ⟨rfl⟩
  haveI hadd := hp.topologicalAddGroup
  have heq : t = ⨅ s : Seminorm ℂ (testFunctions ℚ_[p]), seminormTopology s :=
    (family.withSeminorms_iff_topologicalSpace_eq_iInf).mp hp
  rw [← heq]
  refine ⟨hadd, hp.continuousSMul, ?_, ?_⟩
  · have hre := hp.toLocallyConvexSpace
    apply (locallyConvexSpace_iff ℂ _).2
    intro x
    exact (hre.convex_basis x).congr
      (fun _ => and_congr_right fun _ => convex_RCLike_iff_convex_real.symm) (fun _ _ => rfl)
  · exact fun a => stage_inclusion_continuous a hadd hp.continuousSMul

private theorem all_seminorms_eq_usual :
    (⨅ s : Seminorm ℂ (testFunctions ℚ_[p]), seminormTopology s) = usualTopology p := by
  apply le_antisymm
  · apply le_sInf
    intro t ht
    letI : TopologicalSpace (testFunctions ℚ_[p]) := t
    haveI := ht.1
    haveI := ht.2.1
    haveI := ht.2.2.1
    haveI : ContinuousSMul ℝ (testFunctions ℚ_[p]) := IsScalarTower.continuousSMul ℂ
    have hp := PolynormableSpace.withSeminorms ℂ (testFunctions ℚ_[p])
    have ht' : t = ⨅ s : {s : Seminorm ℂ (testFunctions ℚ_[p]) // Continuous s},
        seminormTopology s.val :=
      (SeminormFamily.withSeminorms_iff_topologicalSpace_eq_iInf
        (fun s : {s : Seminorm ℂ (testFunctions ℚ_[p]) // Continuous s} => s.val)).mp hp
    rw [ht']
    exact le_iInf fun s => iInf_le _ s.val
  · exact sInf_le all_seminorms_admissible

end

end OMA.S_mo_42094

open OMA.S_mo_42094 in
theorem OMA.solution : type_of% @OMA.S_mo_42094.main := by
  intro p hp
  have htop := all_seminorms_eq_usual (p := p)
  refine ⟨stage_finite, stages_directed, stage_exhausts, ?_, assemble_surjective,
    weightedSeminorm, fun _ _ => rfl, weighted_cofinal, weighted_topology.trans htop⟩
  rw [← htop]
  exact all_seminorms_admissible
