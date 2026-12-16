import OMAStatements.S_mo_350344

namespace OMA.Mo350344Counterexample

open OMA.S_mo_350344

private noncomputable def stage (n : ℕ) : MixTopObj where
  X := Fin n → ℝ
  u := inferInstance
  topAdd := inferInstance
  contSmul := inferInstance
  locConv := inferInstance
  norm_le_tau := le_rfl
  ball_complete := Metric.isClosed_closedBall.isComplete
  ball_bounded := NormedSpace.isVonNBounded_closedBall ℝ _ _

private def truncate {m n : ℕ} (h : m ≤ n) : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun x i := x (Fin.castLE h i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def system : CountableProjectiveSystem where
  obj := stage
  map h := {
    toLinearMap := truncate h
    short := fun x => (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr
      fun i => norm_le_pi_norm x (Fin.castLE h i)
    cont_on_ball := (continuous_pi fun i => continuous_apply (Fin.castLE h i)).continuousOn }
  map_id _ _ := rfl
  map_comp _ _ _ := rfl

private def pad {n : ℕ} (a : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then a ⟨i, h⟩ else 0

private lemma norm_pad_le {n : ℕ} (a : Fin n → ℝ) (i : ℕ) : ‖pad a i‖ ≤ ‖a‖ := by
  unfold pad
  split
  · exact norm_le_pi_norm a _
  · exact (norm_zero : ‖(0 : ℝ)‖ = 0).le.trans (norm_nonneg a)

private lemma mittagLeffler (m n k : ℕ) (hmn : m ≤ n) (hmk : m ≤ k) (_hnk : n ≤ k) :
    ((system.map hmn).toLinearMap '' Metric.closedBall (0 : (system.obj n).X) 1) ⊆
      @closure _ (system.obj m).u.toTopologicalSpace
        ((system.map hmk).toLinearMap '' Metric.closedBall (0 : (system.obj k).X) 1) := by
  rintro _ ⟨a, ha, rfl⟩
  change (Fin n → ℝ) at a
  change a ∈ Metric.closedBall (0 : Fin n → ℝ) 1 at ha
  apply subset_closure
  refine ⟨fun i : Fin k => pad a i.val, ?_, ?_⟩
  · change (fun i : Fin k => pad a i.val) ∈ Metric.closedBall (0 : Fin k → ℝ) 1
    rw [Metric.mem_closedBall, dist_zero_right]
    have ha' : ‖a‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using ha
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (norm_pad_le a i.val).trans ha'
  · funext i
    change pad a i.val = a (Fin.castLE hmn i)
    exact dif_pos (i.isLt.trans_le hmn)

private abbrev Limit := ProjLim system

private def ofSeq (g : ℕ → ℝ) (M : ℝ) (hM : ∀ i, ‖g i‖ ≤ M) : Limit :=
  ⟨fun _ i => g i.val, fun _ => rfl, ⟨M, by
    rintro _ ⟨n, rfl⟩
    exact (pi_norm_le_iff_of_nonneg ((norm_nonneg (g 0)).trans (hM 0))).mpr
      fun i => hM i.val⟩⟩

private def diag (x : Limit) (n : ℕ) : ℝ :=
  x.val (n + 1) ⟨n, Nat.lt_succ_self n⟩

private lemma norm_diag_le (x : Limit) (n : ℕ) : ‖diag x n‖ ≤ ‖x‖ :=
  (norm_le_pi_norm (x.val (n + 1)) _).trans (le_ciSup x.property.2 (n + 1))

private noncomputable def weight (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

private lemma weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private lemma summable_diag (x : Limit) : Summable fun n : ℕ => weight n * diag x n := by
  refine (summable_geometric_two.mul_right ‖x‖).of_norm_bounded fun n => ?_
  rw [norm_mul, Real.norm_of_nonneg (weight_pos n).le]
  exact mul_le_mul_of_nonneg_left (norm_diag_le x n) (weight_pos n).le

private noncomputable def functional : Limit →ₗ[ℝ] ℝ where
  toFun x := ∑' n : ℕ, weight n * diag x n
  map_add' x y := by
    change (∑' n, weight n * (diag x n + diag y n)) =
      (∑' n, weight n * diag x n) + ∑' n, weight n * diag y n
    simpa only [mul_add] using (summable_diag x).tsum_add (summable_diag y)
  map_smul' c x := by
    change (∑' n, weight n * (c * diag x n)) = c * ∑' n, weight n * diag x n
    simp_rw [mul_left_comm (weight _) c, tsum_mul_left]

private lemma functional_on_ball (r : ℝ) :
    @ContinuousOn Limit ℝ (projLimTau system) _ functional (Metric.closedBall 0 r) := by
  let _ : TopologicalSpace Limit := projLimTau system
  change ContinuousOn (fun x => ∑' n, weight n * diag x n) (Metric.closedBall 0 r)
  apply continuousOn_tsum (u := fun n => weight n * r)
  · intro n
    apply Continuous.continuousOn
    have hp : @Continuous Limit (Fin (n + 1) → ℝ) (projLimTau system) _
        (projLimMap system (n + 1)) :=
      continuous_iff_le_induced.mpr (iInf_le _ (n + 1))
    exact continuous_const.mul ((continuous_apply _).comp hp)
  · exact summable_geometric_two.mul_right r
  · intro n x hx
    rw [norm_mul, Real.norm_of_nonneg (weight_pos n).le]
    exact mul_le_mul_of_nonneg_left
      ((norm_diag_le x n).trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx))
      (weight_pos n).le

private def coordinates : Limit →ₗ[ℝ] (∀ n : ℕ, Fin n → ℝ) where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def graph : Limit →ₗ[ℝ] (∀ n : ℕ, Fin n → ℝ) × ℝ :=
  coordinates.prod functional

private noncomputable abbrev graphTopology : TopologicalSpace Limit :=
  TopologicalSpace.induced graph inferInstance

private lemma graph_eq :
    graphTopology = projLimTau system ⊓ TopologicalSpace.induced functional inferInstance := by
  have ht : TopologicalSpace.induced coordinates inferInstance = projLimTau system := by
    rw [induced_to_pi]
    rfl
  unfold graphTopology
  rw [instTopologicalSpaceProd, induced_inf,
    induced_compose, induced_compose, ← ht]
  rfl

private lemma functional_mixed : @Continuous Limit ℝ (projLimMixedTopology system) _ functional := by
  have hball (r : ℝ) :
      @instTopologicalSpaceSubtype Limit (· ∈ Metric.closedBall 0 r) graphTopology =
        @instTopologicalSpaceSubtype Limit (· ∈ Metric.closedBall 0 r) (projLimTau system) := by
    let _ : TopologicalSpace Limit := projLimTau system
    change TopologicalSpace.induced Subtype.val graphTopology =
      TopologicalSpace.induced Subtype.val (projLimTau system)
    rw [graph_eq, induced_inf, induced_compose,
      inf_eq_left, ← continuous_iff_le_induced]
    exact continuousOn_iff_continuous_domRestrict.mp (functional_on_ball r)
  have hle : projLimMixedTopology system ≤ graphTopology :=
    sInf_le ⟨topologicalAddGroup_induced graph, ContinuousSMul.induced graph,
      LocallyConvexSpace.induced graph, fun r _ => hball r⟩
  apply continuous_iff_le_induced.mpr
  exact hle.trans (graph_eq.le.trans inf_le_right)

private def spike (n : ℕ) : Limit :=
  ofSeq (fun i => if i = n then 1 else 0) 1 (by
    intro i
    split <;> simp)

private lemma functional_spike (n : ℕ) : functional (spike n) = weight n := by
  change (∑' i : ℕ, weight i * (if i = n then 1 else 0)) = weight n
  rw [tsum_eq_single n]
  · simp
  · intro i hi
    simp [hi]

private lemma dense_projection (n : ℕ) :
    @Dense _ (system.obj n).u.toTopologicalSpace
      (projLimMap system n '' {x : Limit | functional x = 0}) := by
  have hfull : projLimMap system n '' {x : Limit | functional x = 0} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    let x := ofSeq (pad a) ‖a‖ (norm_pad_le a)
    let c := -functional x / weight n
    refine ⟨x + c • spike n, ?_, ?_⟩
    · change functional (x + c • spike n) = 0
      rw [map_add, map_smul, functional_spike, smul_eq_mul,
        div_mul_cancel₀ _ (weight_pos n).ne']
      exact add_neg_cancel _
    · funext i
      change pad a i.val + c * (if i.val = n then 1 else 0) = a i
      simp [pad, i.isLt, i.isLt.ne]
  rw [hfull]
  exact dense_univ

end OMA.Mo350344Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350344.main) := by
  open OMA.Mo350344Counterexample in
  intro h
  have hd := h system {x : Limit | functional x = 0} mittagLeffler dense_projection
  let _ : TopologicalSpace Limit := OMA.S_mo_350344.projLimMixedTopology system
  have hc : IsClosed {x : Limit | functional x = 0} :=
    isClosed_singleton.preimage functional_mixed
  have hmem := hd (spike 0)
  rw [hc.closure_eq] at hmem
  exact (weight_pos 0).ne' ((functional_spike 0).symm.trans hmem)
