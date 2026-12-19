import OMAStatements.S_mo_293228

open OMA.S_mo_293228
open MeasureTheory ProbabilityTheory Set Polynomial Filter
open scoped NNReal Topology

namespace OMA.P_mo_293228

noncomputable def A (x : ℝ) : Mat := !![2, 4 * (x : ℂ); 4 * (x : ℂ), -1]

lemma hA (x : ℝ) : (F x).toLinearMap = coord (A x) := by
  change coord base + x • coord slopeMatrix = coord (A x)
  rw [← IsScalarTower.algebraMap_smul ℂ x (coord slopeMatrix), ← map_smul, ← map_add]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A, base, slopeMatrix, mul_comm]

lemma hp (x : ℝ) : poly (F x) = (A x).charpoly := by
  rw [poly, hA]
  exact Matrix.charpoly_toLin _ _

lemma hpProd (x y : ℝ) : poly (F x * F y) = (A x * A y).charpoly := by
  rw [poly, ContinuousLinearMap.toLinearMap_mul, hA, hA, ← map_mul]
  exact Matrix.charpoly_toLin _ _

lemma factor (M : Mat) (p q : ℂ) (h : M.trace = p + q) (h' : M.det = p * q) :
    M.charpoly = (X - C p) * (X - C q) := by
  rw [Matrix.charpoly_fin_two, h, h', map_add, map_mul]
  ring

lemma spin (x : ℝ) : SpinOne (F x) := by
  constructor
  · rw [hA]
    apply (Matrix.isSymmetric_toLin_iff (EuclideanSpace.basisFun (Fin 2) ℂ)).mpr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply]
  let d := Real.sqrt (9 + 64 * x^2)
  have hd : d^2 = 9 + 64 * x^2 := Real.sq_sqrt (by positivity)
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hd1 : 1 < d := by nlinarith [sq_nonneg x]
  refine ⟨(1+d)/2, (1-d)/2, by linarith, by linarith, ?_⟩
  rw [hp]
  apply factor
  · simp [A, Matrix.trace, Fin.sum_univ_two]
    ring
  · have hdc : (d : ℂ)^2 = 9 + 64 * (x : ℂ)^2 := by exact_mod_cast hd
    simp [A, Matrix.det_fin_two]
    linear_combination hdc/4

lemma scale_pos : 0 < ‖matrixOperator slopeMatrix‖ := by
  apply norm_pos_iff.mpr
  intro h
  have h' : coord slopeMatrix = 0 := congrArg ContinuousLinearMap.toLinearMap h
  have h'' : slopeMatrix = 0 := coord.injective (by simpa using h')
  have := congrFun (congrFun h'' 0) 1
  norm_num [slopeMatrix] at this

lemma distance (x y : ℝ) : dist (F x) (F y) = ‖matrixOperator slopeMatrix‖ * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have h : F x - F y = (x-y) • matrixOperator slopeMatrix := by
    unfold F
    calc
      _ = x • matrixOperator slopeMatrix - y • matrixOperator slopeMatrix := by abel
      _ = _ := (sub_smul x y (matrixOperator slopeMatrix)).symm
  rw [h, norm_smul, mul_comm]

lemma coinPos (b : Bool) : 0 < fairCoin {b} := by
  cases b <;> norm_num [fairCoin, bernoulliMeasure_apply, unitInterval.symm, unitInterval.toNNReal] <;>
    apply ENNReal.coe_pos.mpr <;> change (0 : ℝ) < 1/2 <;> norm_num

lemma pathPos (b : ℕ → Bool) (U : Set (ℕ → Bool)) (hU : U ∈ 𝓝 b) : 0 < coinPath U := by
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨s,t,ht,hsub⟩ := hU
  have hsubset : Set.pi (↑s) (fun i => {b i}) ⊆ U :=
    (Set.pi_mono (fun i _ => Set.singleton_subset_iff.mpr (mem_of_mem_nhds (ht i)))).trans hsub
  refine lt_of_lt_of_le ?_ (measure_mono hsubset)
  rw [coinPath, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => (coinPos (b i)).ne'))

lemma oneCantor : (1 : ℝ) ∈ cantorSet := by
  apply Set.mem_iInter.mpr
  intro n
  induction n with
  | zero => simp
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

lemma timelike : poly (F 0 * F (1/4)) = (X - C 2) * (X - C 3) := by
  rw [hpProd]
  apply factor <;> norm_num [A, Matrix.trace, Matrix.det_mul, Matrix.det_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]

lemma spacelike : ∃ z : ℂ, z.im ≠ 0 ∧ poly (F 0 * F 1) = (X - C z) * (X - C (star z)) := by
  let d := Real.sqrt 119
  have hd : d ^ 2 = 119 := Real.sq_sqrt (by norm_num)
  have hdpos : 0 < d := Real.sqrt_pos_of_pos (by norm_num)
  let z : ℂ := ⟨5/2, d/2⟩
  refine ⟨z, by change d/2 ≠ 0; positivity, ?_⟩
  rw [hpProd]
  apply factor
  · apply Complex.ext <;> norm_num [A, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, z, Complex.add_re, Complex.add_im]
  · apply Complex.ext <;> norm_num [A, Matrix.det_mul, Matrix.det_fin_two, z, Complex.mul_re, Complex.mul_im] <;> nlinarith

end OMA.P_mo_293228

open OMA.P_mo_293228

theorem OMA.solution : type_of% @OMA.S_mo_293228.main := by
  classical
  let c := ‖matrixOperator slopeMatrix‖₊
  have hl : LipschitzWith c F := LipschitzWith.of_dist_le_mul (fun x y => le_of_eq (distance x y))
  have ha : AntilipschitzWith c⁻¹ F := AntilipschitzWith.of_le_mul_dist (fun x y => by
    rw [distance, ← mul_assoc]
    change dist x y ≤ (c : ℝ)⁻¹ * (c : ℝ) * dist x y
    have hc : (c : ℝ) ≠ 0 := ne_of_gt scale_pos
    rw [inv_mul_cancel₀ hc, one_mul])
  have hd : Continuous decode := continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous
  let g : (ℕ → Bool) → {T : Operator // Admissible T} := fun b =>
    ⟨F (decode b), by
      obtain ⟨h,p,q,hp,hq,he⟩ := spin (decode b)
      exact ⟨h,p,q,hp.le,hq.le,he⟩⟩
  have hg : Measurable g := (hl.continuous.comp hd).measurable.subtype_mk
  letI : IsProbabilityMeasure coinPath := by unfold coinPath; infer_instance
  let ρ := Measure.map g coinPath
  have hρ : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hg.aemeasurable
  have hm : Measure.map Subtype.val ρ = Measure.map (F ∘ decode) coinPath :=
    Measure.map_map measurable_subtype_coe hg
  have hcont : Continuous (F ∘ decode) := hl.continuous.comp hd
  have hclosed : IsClosed (F '' cantorSet) := (isCompact_cantorSet.image hl.continuous).isClosed
  have hs : (Measure.map (F ∘ decode) coinPath).support = F '' cantorSet := by
    apply Subset.antisymm
    · apply Measure.support_subset_of_isClosed hclosed
      rw [mem_ae_iff, Measure.map_apply hcont.measurable hclosed.measurableSet.compl]
      have he : (F ∘ decode) ⁻¹' (F '' cantorSet)ᶜ = ∅ := by
        ext b
        simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
        exact ⟨decode b, (cantorSetHomeomorphNatToBool.symm b).property, rfl⟩
      rw [he, measure_empty]
    · rintro _ ⟨x,hx,rfl⟩
      rw [Measure.mem_support_iff_forall]
      intro U hU
      obtain ⟨V,hVU,hVo,hFV⟩ := mem_nhds_iff.mp hU
      refine lt_of_lt_of_le ?_ (measure_mono hVU)
      rw [Measure.map_apply hcont.measurable hVo.measurableSet]
      let b := cantorSetHomeomorphNatToBool ⟨x,hx⟩
      have hb : (F ∘ decode) b = F x := by simp [b, decode, Function.comp_def]
      apply pathPos b
      apply (hVo.preimage hcont).mem_nhds
      simpa only [mem_preimage, hb] using hFV
  refine ⟨spin, ⟨_,scale_pos,distance⟩, ⟨ρ,hρ,hm,?_,?_⟩, ?_, ?_⟩
  · rw [hm, hs]
  · rw [hm, hs]
    exact le_antisymm (hl.dimH_image_le _) (ha.le_dimH_image _)
  · exact ⟨0,zero_mem_cantorSet,1/4,quarter_mem_cantorSet,by norm_num,timelike⟩
  · exact ⟨0,zero_mem_cantorSet,1,oneCantor,by norm_num,spacelike⟩
