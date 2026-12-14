import OMAStatements.S_mo_87817

open MeasureTheory
open scoped BigOperators Matrix NNReal InnerProductSpace

namespace OMA.S_mo_87817

lemma solutionExpansion {m : ℕ} (A B : Mat m) :
    pfaffian (A + B) = ∑ i : Term m,
      partialProduct i.1 i.2 A *
        (permCoeff i.1 * partialProduct i.1 (Finset.univ \ i.2) B) := by
  classical
  rw [pfaffian, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [partialProduct, Matrix.add_apply, Fintype.prod_add, Finset.mul_sum, Finset.compl_eq_univ_sdiff]
  apply Finset.sum_congr rfl
  intro t ht
  ring

lemma solutionContinuous {m : ℕ} (v : Fin m → Bool) (i : Term m) :
    Continuous (fun Q : SO m => partialProduct i.1 i.2 (orbit v Q).val) := by
  have h : Continuous (fun Q : SO m => (Q : Mat m)) := continuous_subtype_val
  have hm : Continuous (fun Q : SO m => (orbit v Q).val) := by
    change Continuous (fun Q : SO m => star (Q : Mat m) * (signBlocks v).val * star (star (Q : Mat m)))
    exact (h.star.mul continuous_const).mul h.star.star
  unfold partialProduct
  exact continuous_finsetProd _ fun j _ => (continuous_apply _).comp ((continuous_apply _).comp hm)

lemma solutionCompact {m : ℕ} : CompactSpace (SO m) := by
  classical
  apply isCompact_iff_compactSpace.mp
  change IsCompact {A : Mat m | A ∈ Matrix.specialOrthogonalGroup (Index m) ℝ}
  have hc : IsCompact (Set.pi Set.univ (fun _ : Index m =>
      Set.pi Set.univ (fun _ : Index m => Set.Icc (-1 : ℝ) 1))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  apply hc.of_isClosed_subset
  · simp only [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
    exact (isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const).inter
      (isClosed_eq continuous_id.matrix_det continuous_const)
  · intro A hA
    simp only [Set.mem_pi, Set.mem_univ, forall_const]
    intro i j
    let B : Mat m := A
    have hB : B ∈ Matrix.specialOrthogonalGroup (Index m) ℝ := hA
    have h := (Matrix.mem_orthogonalGroup_iff' (Index m) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hB).1
    have hh : (Bᵀ * B : Mat m) j j = (1 : Mat m) j j := congrArg (fun C : Mat m => C j j) h
    rw [Matrix.mul_apply] at hh
    have hsum : (∑ k : Index m, B k j * B k j) = 1 := by simpa using hh
    have hs : B i j * B i j ≤ ∑ k : Index m, B k j * B k j :=
      Finset.single_le_sum (fun k _ => mul_self_nonneg (B k j)) (Finset.mem_univ i)
    rw [hsum] at hs
    change B i j ∈ Set.Icc (-1 : ℝ) 1
    exact ⟨by nlinarith, by nlinarith⟩

lemma solutionRange {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (d : ι → ℝ)
    (h : ∀ x : ι → ℝ, (∀ c : ι → ℝ, ∑ i, M.mulVec c i * x i = 0) → ∑ i, d i * x i = 0) :
    ∃ c, M.mulVec c = d := by
  let e := (EuclideanSpace.equiv ι ℝ).toLinearEquiv
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    e.symm.toLinearMap.comp ((Matrix.mulVecLin M).comp e.toLinearMap)
  have hin (x y : EuclideanSpace ℝ ι) : inner ℝ x y = ∑ i, e x i * e y i := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hL (x : EuclideanSpace ℝ ι) : e (L x) = M.mulVec (e x) := by
    simp [L]
  have hd : e.symm d ∈ L.rangeᗮᗮ := by
    rw [Submodule.mem_orthogonal']
    intro x hx
    rw [hin, e.apply_symm_apply]
    apply h
    intro c
    have hx' := (Submodule.mem_orthogonal L.range x).mp hx (L (e.symm c)) (LinearMap.mem_range_self _ _)
    rwa [hin, hL, e.apply_symm_apply] at hx'
  rw [Submodule.orthogonal_orthogonal] at hd
  obtain ⟨c, hc⟩ := hd
  exact ⟨e c, by rw [← hL, hc, e.apply_symm_apply]⟩

section
variable {α ι ν : Type*} [Fintype ι] [Fintype ν]
variable [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [CompactSpace α]
variable (μ : Measure α) (a : ν → ι → α → ℝ)

noncomputable def solutionMoment (w : ν → α → ℝ) (i : ι) : ℝ :=
  ∑ v, ∫ q, w v q * a v i q ∂μ

noncomputable def solutionCombo (b : ι → ℝ) (v : ν) (q : α) : ℝ :=
  ∑ i, a v i q * b i

lemma solutionComboContinuous (ha : ∀ v i, Continuous (a v i)) (b : ι → ℝ) (v : ν) :
    Continuous (solutionCombo a b v) := by
  exact continuous_finsetSum _ fun i _ => (ha v i).mul continuous_const

lemma solutionMulIntegrable {f g : α → ℝ} (hf : Integrable f μ) (hg : Continuous g) :
    Integrable (fun q => f q * g q) μ := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  exact hf.mul_bdd hg.aestronglyMeasurable (Filter.Eventually.of_forall fun q => hC q (Set.mem_univ q))

lemma solutionContinuousIntegrable [IsFiniteMeasure μ] {f : α → ℝ} (hf : Continuous f) :
    Integrable f μ := by
  simpa only [one_mul] using solutionMulIntegrable μ (integrable_const (1 : ℝ)) hf

lemma solutionPair (ha : ∀ v i, Continuous (a v i)) {w : α → ℝ} (hw : Integrable w μ)
    (b : ι → ℝ) (v : ν) :
    (∫ q, w q * solutionCombo a b v q ∂μ) =
      ∑ i, (∫ q, w q * a v i q ∂μ) * b i := by
  simp only [solutionCombo, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (solutionMulIntegrable μ hw (ha v i)).mul_const (b i))]
  simp only [integral_mul_const]

lemma solutionSwap (ha : ∀ v i, Continuous (a v i)) (w : ν → α → ℝ)
    (hw : ∀ v, Integrable (w v) μ) (b : ι → ℝ) :
    (∫ q, ∑ v, w v q * solutionCombo a b v q ∂μ) =
      ∑ i, solutionMoment μ a w i * b i := by
  rw [integral_finsetSum _ (fun v _ => solutionMulIntegrable μ (hw v)
    (solutionComboContinuous a ha b v))]
  simp_rw [solutionPair μ a ha (hw _) b, solutionMoment, Finset.sum_mul]
  exact Finset.sum_comm

lemma solutionGram [IsFiniteMeasure μ] (ha : ∀ v i, Continuous (a v i))
    (b : ι → ℝ) (M : Matrix ι ι ℝ)
    (hM : ∀ i j, M i j = ∑ v, ∫ q, a v i q * a v j q ∂μ) :
    M.mulVec b = solutionMoment μ a (solutionCombo a b) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, hM, Finset.sum_mul, solutionMoment]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  rw [← solutionPair μ a ha (solutionContinuousIntegrable μ (ha v i)) b v]
  congr 1
  funext q
  exact mul_comm _ _

lemma solutionMomentRange [IsFiniteMeasure μ] (ha : ∀ v i, Continuous (a v i))
    (M : Matrix ι ι ℝ) (hM : ∀ i j, M i j = ∑ v, ∫ q, a v i q * a v j q ∂μ)
    (w : ν → α → ℝ) (hw : ∀ v, Integrable (w v) μ) :
    ∃ c, M.mulVec c = solutionMoment μ a w := by
  apply solutionRange
  intro x hx
  have hcx (v : ν) := solutionComboContinuous a ha x v
  have hz := hx x
  rw [solutionGram μ a ha x M hM, ← solutionSwap μ a ha _
    (fun v => solutionContinuousIntegrable μ (hcx v)) x,
    integral_finsetSum (f := fun v q => solutionCombo a x v q * solutionCombo a x v q)
      _ (fun v _ => solutionContinuousIntegrable μ ((hcx v).mul (hcx v)))] at hz
  have hae (v : ν) : ∀ᵐ q ∂μ, solutionCombo a x v q = 0 := by
    have hn (u : ν) : 0 ≤ ∫ q, solutionCombo a x u q * solutionCombo a x u q ∂μ :=
      integral_nonneg fun q => mul_self_nonneg _
    have hle : (∫ q, solutionCombo a x v q * solutionCombo a x v q ∂μ) ≤ 0 := by
      rw [← hz]
      exact Finset.single_le_sum (fun u _ => hn u) (Finset.mem_univ v)
    have he := (integral_eq_zero_iff_of_nonneg (fun q => mul_self_nonneg _)
      (solutionContinuousIntegrable μ ((hcx v).mul (hcx v)))).mp (le_antisymm hle (hn v))
    filter_upwards [he] with q hq
    exact (mul_eq_zero.mp hq).elim id id
  rw [← solutionSwap μ a ha w hw x,
    integral_finsetSum _ (fun v _ => solutionMulIntegrable μ (hw v) (hcx v))]
  apply Finset.sum_eq_zero
  intro v hv
  apply integral_eq_zero_of_ae
  filter_upwards [hae v] with q hq
  simp [hq]

end
end OMA.S_mo_87817

open OMA.S_mo_87817

theorem OMA.solution : type_of% @OMA.S_mo_87817.main := by
  intro m μ hH hP I hI g
  classical
  letI : MeasurableSpace (SO m) := borel (SO m)
  haveI : BorelSpace (SO m) := ⟨rfl⟩
  haveI : CompactSpace (SO m) := solutionCompact
  haveI : IsProbabilityMeasure μ := hP
  let a (v : Fin m → Bool) (i : Term m) (q : SO m) := partialProduct i.1 i.2 (orbit v q).val
  let b (R : SO m) (i : Term m) :=
    permCoeff i.1 * partialProduct i.1 (Finset.univ \ i.2) (conjugate (star (R : Mat m)) I).val
  have ha (v : Fin m → Bool) (i : Term m) : Continuous (a v i) := solutionContinuous v i
  have hM (i j : Term m) : gram μ i j = ∑ v, ∫ q, a v i q * a v j q ∂μ := rfl
  have hexp (v : Fin m → Bool) (R Q : SO m) :
      pfaffian ((orbit v Q).val + (conjugate (star (R : Mat m)) I).val) =
        solutionCombo a (b R) v Q := solutionExpansion _ _
  have hrec (c : Term m → ℝ) (hc : Fits μ I g c) :
      Solves μ I g (fun A => ∑ i : Term m, c i * partialProduct i.1 i.2 A.val) := by
    have hfun (v : Fin m → Bool) (q : SO m) :
        (∑ i : Term m, c i * partialProduct i.1 i.2 (orbit v q).val) = solutionCombo a c v q := by
      simp only [solutionCombo, a, mul_comm]
    have hi (v : Fin m → Bool) : Integrable (solutionCombo a c v) μ :=
      solutionContinuousIntegrable μ (solutionComboContinuous a ha c v)
    constructor
    · intro v
      simpa only [hfun] using hi v
    · intro R
      simp only [hfun, hexp]
      rw [solutionSwap μ a ha _ hi, ← solutionGram μ a ha c (gram μ) hM]
      exact hc R
  refine ⟨⟨?_, fun ⟨c, hc⟩ => ⟨_, hrec c hc⟩⟩, hrec⟩
  rintro ⟨w, hw, he⟩
  obtain ⟨c, hc⟩ := solutionMomentRange μ a ha (gram μ) hM (fun v q => w (orbit v q)) hw
  refine ⟨c, fun R => ?_⟩
  rw [he R]
  simp only [hexp]
  rw [solutionSwap μ a ha _ hw (b R)]
  change _ = ∑ i : Term m, (gram μ).mulVec c i * b R i
  rw [hc]
