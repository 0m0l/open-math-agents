import OMAStatements.S_mo_381141

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace OMA.S_mo_381141

universe u v w

private theorem compatibleExpectation : CompatibleExpectation.{u, v, w} := by
  classical
  intro V _ _ _ _ _ _ I B _ _ _ j hj ν _ hν
  let diagonal : V → ∀ i, B i := fun x i ↦ j i x
  let b : ∀ i, B i := fun i ↦ ∫ x, j i x ∂ν
  have hclosed : IsClosed (range diagonal) := hj.isClosedEmbedding.isClosed_range
  -- A neighborhood in the product tests only finitely many coordinates.
  have hb : b ∈ closure (range diagonal) := by
    apply mem_closure_iff_nhds.2
    intro U hU
    rw [nhds_pi, Filter.mem_pi'] at hU
    obtain ⟨s, t, ht, htU⟩ := hU
    let J : Type v := ↥s
    let L : V →ₗ[ℝ] (∀ i : J, B i.1) := LinearMap.pi (fun i : J ↦ j i.1)
    have hL : ∀ i : J, Integrable (fun x ↦ L x i) ν := fun i ↦ hν i.1
    let C := L.range.topologicalClosure
    have hC : (∫ x, L x ∂ν) ∈ C :=
      C.convex.integral_mem L.range.isClosed_topologicalClosure
        (Eventually.of_forall fun x ↦ subset_closure ⟨x, rfl⟩)
        (Integrable.of_eval hL)
    have hmean : (∫ x, L x ∂ν) = fun i : J ↦ b i.1 := by
      funext i
      exact eval_integral hL i
    let Uₛ : Set (∀ i : J, B i.1) := Set.univ.pi (fun i ↦ t i.1)
    have hUₛ : Uₛ ∈ 𝓝 (∫ x, L x ∂ν) := by
      rw [hmean]
      exact (set_pi_mem_nhds_iff (Set.finite_univ : (Set.univ : Set J).Finite) _).2
        (fun i _ ↦ ht i.1)
    obtain ⟨y, hy, x, hxy⟩ :=
      mem_closure_iff_nhds.1
        (show (∫ x, L x ∂ν) ∈ closure (range L) from hC) Uₛ hUₛ
    refine ⟨diagonal x, htU ?_, ⟨x, rfl⟩⟩
    intro i hi
    change L x ⟨i, hi⟩ ∈ t i
    rw [hxy]
    exact hy ⟨i, hi⟩ (Set.mem_univ _)
  rw [hclosed.closure_eq] at hb
  obtain ⟨x, hx⟩ := hb
  refine ⟨x, congrFun hx, ?_⟩
  intro y hy
  apply hj.injective
  funext i
  exact (hy i).trans (congrFun hx i).symm

private noncomputable def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩

private theorem half_ne_zero : half ≠ 0 := by
  intro h
  have := congrArg (fun x : unitInterval ↦ (x : ℝ)) h
  norm_num [half] at this

private theorem half_ne_one : half ≠ 1 := by
  intro h
  have := congrArg (fun x : unitInterval ↦ (x : ℝ)) h
  norm_num [half] at this

private noncomputable def mass (n : ℕ) : ℝ := (1 - (half : ℝ)) ^ n * half

private theorem mass_pos (n : ℕ) : 0 < mass n :=
  ProbabilityTheory.geometricMeasure_pos half_ne_zero half_ne_one n

private theorem mass_le_one (n : ℕ) : mass n ≤ 1 := by
  have h : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  simp only [mass, half]
  norm_num
  nlinarith

private theorem norm_mul_mass_le (x : SequenceSpace) (n : ℕ) :
    ‖mass n * x n‖ ≤ ‖x n‖ := by
  rw [norm_mul, Real.norm_of_nonneg (mass_pos n).le]
  exact mul_le_of_le_one_left (norm_nonneg _) (mass_le_one n)

private noncomputable def scalingLinear : SequenceSpace →ₗ[ℝ] SequenceSpace where
  toFun x := ⟨fun n ↦ mass n * x n, (lp.memℓp x).mono' (norm_mul_mass_le x)⟩
  map_add' x y := by
    apply lp.ext
    funext i
    change mass i * (x i + y i) = mass i * x i + mass i * y i
    exact mul_add _ _ _
  map_smul' c x := by
    apply lp.ext
    funext i
    change mass i * (c * x i) = c * (mass i * x i)
    ring

private noncomputable def scaling : SequenceSpace →L[ℝ] SequenceSpace :=
  scalingLinear.mkContinuous 1 fun x ↦ by
    rw [one_mul]
    exact lp.norm_mono one_ne_zero (norm_mul_mass_le x)

private theorem scaling_apply (x : SequenceSpace) (n : ℕ) :
    scaling x n = mass n * x n := rfl

private theorem scaling_injective : Function.Injective scaling := by
  intro x y h
  apply lp.ext
  funext i
  exact mul_left_cancel₀ (mass_pos i).ne' (congrArg (fun z : SequenceSpace ↦ z i) h)

private theorem scaling_single (i : ℕ) (a : ℝ) :
    scaling (lp.single 1 i a) = lp.single 1 i (mass i * a) := by
  apply lp.ext
  funext k
  by_cases h : k = i
  · subst k
    simp [scaling_apply]
  · simp only [scaling_apply, lp.single_apply_ne _ _ _ h, mul_zero]

private theorem scaling_dense : DenseRange scaling := by
  intro y
  have hsingle (i : ℕ) (a : ℝ) : lp.single (E := fun _ : ℕ ↦ ℝ) 1 i a ∈
      scaling.toLinearMap.range := by
    refine ⟨lp.single 1 i (a / mass i), ?_⟩
    change scaling (lp.single 1 i (a / mass i)) = lp.single 1 i a
    rw [scaling_single, mul_div_cancel₀ _ (mass_pos i).ne']
  have hsum (s : Finset ℕ) : (∑ i ∈ s, lp.single 1 i (y i)) ∈
      scaling.toLinearMap.range :=
    Submodule.sum_mem _ fun i _ ↦ hsingle i (y i)
  exact isClosed_closure.mem_of_tendsto (lp.hasSum_single (by simp) y)
    (Eventually.of_forall fun s ↦ subset_closure (hsum s))

private noncomputable def atom (n : ℕ) : SequenceSpace :=
  lp.single 1 n (mass n)⁻¹

private theorem scaled_atom (n : ℕ) : scaling (atom n) = lp.single 1 n 1 := by
  rw [atom, scaling_single, mul_inv_cancel₀ (mass_pos n).ne']

private theorem singleNormObstruction : SingleNormObstruction := by
  let μ := ProbabilityTheory.geometricMeasure half
  let ν := μ.map atom
  have ha : Measurable atom := measurable_of_countable _
  have hscaled : Integrable (fun n ↦ scaling (atom n)) μ := by
    apply (ProbabilityTheory.integrable_geometricMeasure_iff half_ne_zero).2
    simpa [scaled_atom, lp.norm_single (show (0 : ℝ≥0∞) < 1 by norm_num)] using
      (ProbabilityTheory.hasSum_one_geometricMeasure half_ne_zero).summable
  have hid : AEStronglyMeasurable (id : SequenceSpace → SequenceSpace) ν :=
    (AEStronglyMeasurable.of_discrete (f := atom)).aestronglyMeasurable_id_map
  have hν : Integrable scaling ν :=
    (integrable_map_measure (scaling.continuous.comp_aestronglyMeasurable hid)
      ha.aemeasurable).2 hscaled
  have hlift : ¬ ∃ b : SequenceSpace, scaling b = ∫ x, scaling x ∂ν := by
    rintro ⟨b, hb⟩
    have hcoord (i : ℕ) : b i = 1 := by
      let e := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 i
      have hcoordinate : (∫ n, e (scaling (atom n)) ∂μ) = mass i := by
        rw [ProbabilityTheory.integral_geometricMeasure half_ne_zero]
        change (∑' n : ℕ, mass n * scaling (atom n) i) = mass i
        simp_rw [scaled_atom]
        rw [tsum_eq_single i]
        · simp
        · intro n hn
          rw [lp.single_apply_ne _ _ _ (Ne.symm hn), mul_zero]
      have h := congrArg e hb
      change mass i * b i = e (∫ x, scaling x ∂ν) at h
      rw [integral_map ha.aemeasurable hν.aestronglyMeasurable,
        ← e.integral_comp_comm hscaled, hcoordinate] at h
      exact mul_left_cancel₀ (mass_pos i).ne' (h.trans (mul_one _).symm)
    have hbS : Summable (fun i : ℕ ↦ (1 : ℝ)) := by
      have hfun : (fun i : ℕ ↦ (1 : ℝ)) = (b : ℕ → ℝ) :=
        funext (fun i ↦ (hcoord i).symm)
      rw [hfun]
      exact (lp.memℓp b).summable_of_one
    have hzero := hbS.tendsto_atTop_zero
    have : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hzero
    norm_num at this
  refine ⟨scaling, ν, scaling_injective, scaling_dense,
    Measure.isProbabilityMeasure_map ha.aemeasurable, hν, ?_, hlift, ?_⟩
  · intro h
    exact hlift ⟨∫ x, x ∂ν, (scaling.integral_comp_comm h).symm⟩
  · rintro ⟨b, hb⟩
    apply hlift
    refine ⟨b, lp.ext ?_⟩
    funext i
    let e := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 i
    exact (hb (e.comp scaling) (e.integrable_comp hν)).trans (e.integral_comp_comm hν)

end OMA.S_mo_381141

theorem OMA.solution : type_of% @OMA.S_mo_381141.main := by
  exact ⟨OMA.S_mo_381141.compatibleExpectation, OMA.S_mo_381141.singleNormObstruction⟩
