import OMAStatements.S_mo_349719

open MeasureTheory Matrix Real InnerProductSpace
open scoped BigOperators Pointwise

noncomputable section

/-! ## Section 1: Frobenius norm squared, vector norm squared, and basic algebra -/

private def frobSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2

private def vecSq {n : ℕ} (v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (v i) ^ 2

private def offDiagSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if i ≠ j then (M i j) ^ 2 else 0

private lemma vecSq_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ vecSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma vecSq_eq_zero_iff {n : ℕ} {v : Fin n → ℝ} : vecSq v = 0 ↔ v = 0 := by
  rw [vecSq, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))]
  constructor
  · intro h; ext i; exact sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
  · intro h i _; simp [h]

private lemma frobSq_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma frobSq_zero {n : ℕ} : frobSq (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  simp [frobSq]

private lemma frobSq_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    frobSq Mᵀ = frobSq M := by
  simp only [frobSq, transpose_apply]
  exact Finset.sum_comm

private lemma frobSq_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (-M) = frobSq M := by
  simp [frobSq]

private lemma frobSq_smul {n : ℕ} (c : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (c • M) = c ^ 2 * frobSq M := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

private lemma frobSq_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (A + B) ≤ 2 * frobSq A + 2 * frobSq B := by
  simp only [frobSq, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (A i j - B i j)]

private lemma frobSq_sub_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (A - B) ≤ 2 * frobSq A + 2 * frobSq B := by
  simpa [sub_eq_add_neg, frobSq_neg] using frobSq_add_le A (-B)

private lemma frobSq_add₃_le {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (A + B + C) ≤ 3 * frobSq A + 3 * frobSq B + 3 * frobSq C := by
  simp only [frobSq, Matrix.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (A i j - B i j), sq_nonneg (B i j - C i j), sq_nonneg (A i j - C i j)]

private lemma frobSq_eq_trace_mul_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    frobSq M = Matrix.trace (M * Mᵀ) := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma frobSq_eq_trace_transpose_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    frobSq M = Matrix.trace (Mᵀ * M) := by
  rw [← frobSq_transpose, frobSq_eq_trace_mul_transpose, Matrix.transpose_transpose]

private lemma frobSq_mul_orthogonal_left {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (U * M) = frobSq M := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU
  rw [frobSq_eq_trace_transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᵀ U M, hUtU, Matrix.one_mul, ← frobSq_eq_trace_transpose_mul]

private lemma frobSq_mul_orthogonal_right {n : ℕ} {V : Matrix (Fin n) (Fin n) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (M * V) = frobSq M := by
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hV
  rw [frobSq_eq_trace_mul_transpose, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc V Vᵀ Mᵀ, hVVt, Matrix.one_mul, ← frobSq_eq_trace_mul_transpose]

private lemma vecSq_mulVec_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    vecSq (M *ᵥ v) ≤ frobSq M * vecSq v := by
  simp only [vecSq, frobSq, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun j => M i j) v
  simpa only [← Finset.sum_mul] using hcs

private lemma frobSq_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (A * B) ≤ frobSq A * frobSq B := by
  have hcol : ∀ j : Fin n,
      (∑ i : Fin n, ((A * B) i j) ^ 2) ≤ frobSq A * (∑ k : Fin n, (B k j) ^ 2) := by
    intro j
    have h := vecSq_mulVec_le A (fun k => B k j)
    simpa [vecSq, Matrix.mulVec, dotProduct, Matrix.mul_apply] using h
  calc
    frobSq (A * B) = ∑ j : Fin n, ∑ i : Fin n, ((A * B) i j) ^ 2 := Finset.sum_comm
    _ ≤ ∑ j : Fin n, frobSq A * (∑ k : Fin n, (B k j) ^ 2) :=
      Finset.sum_le_sum fun j _ => hcol j
    _ = frobSq A * ∑ j : Fin n, ∑ k : Fin n, (B k j) ^ 2 := by rw [← Finset.mul_sum]
    _ = frobSq A * frobSq B := by rw [Finset.sum_comm]; rfl

private lemma continuous_frobSq {n : ℕ} : Continuous (frobSq (n := n)) := by
  unfold frobSq
  fun_prop

private lemma frobSq_eq_diag_add_offDiagSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    frobSq M = (∑ i : Fin n, (M i i) ^ 2) + offDiagSq M := by
  simp only [frobSq, offDiagSq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsplit : ∀ j : Fin n,
      (M i j) ^ 2 = (if i = j then (M i j) ^ 2 else 0) + (if i ≠ j then (M i j) ^ 2 else 0) := by
    intro j; by_cases h : i = j <;> simp [h]
  have hdiag : (∑ j : Fin n, if i = j then (M i j) ^ 2 else 0) = (M i i) ^ 2 := by
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg hj.symm) (fun hi => absurd (Finset.mem_univ i) hi)]
    exact if_pos rfl
  rw [← hdiag, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => hsplit j

/-! ## Section 2: Compactness and two-sided invariance of Haar measure on O(n) -/

private lemma compactSpace_orthogonalGroup (n : ℕ) :
    CompactSpace (Matrix.orthogonalGroup (Fin n) ℝ) := by
  have himg : IsCompact (SetLike.coe (Matrix.orthogonalGroup (Fin n) ℝ) :
      Set (Matrix (Fin n) (Fin n) ℝ)) := by
    let box : Set (Matrix (Fin n) (Fin n) ℝ) :=
      Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
    have hbox : IsCompact box :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hclosed : IsClosed (SetLike.coe (Matrix.orthogonalGroup (Fin n) ℝ) :
        Set (Matrix (Fin n) (Fin n) ℝ)) :=
      isClosed_unitary
    refine hbox.of_isClosed_subset hclosed ?_
    intro U hU i _ j _
    have hbd : ‖U i j‖ ≤ 1 := entry_norm_bound_of_unitary hU i j
    rw [Real.norm_eq_abs, abs_le] at hbd
    exact hbd
  exact isCompact_iff_compactSpace.mp himg

private lemma isMulRightInvariant_of_compact_prob {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    Measure.IsMulRightInvariant μ := by
  constructor
  intro g
  let μ' : Measure G := μ.map (· * g)
  have hleft : Measure.IsMulLeftInvariant μ' := by
    constructor
    intro h
    have hcomm : ((h * ·) ∘ (· * g)) = ((· * g) ∘ (h * ·)) := by
      ext x; simp [mul_assoc]
    dsimp only [μ']
    rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable,
      hcomm, ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable,
      Measure.IsMulLeftInvariant.map_mul_left_eq_self]
  have hprob : IsProbabilityMeasure μ' := by
    constructor
    dsimp only [μ']
    rw [Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ, Set.preimage_univ]
    exact measure_univ
  have heq : μ' = Measure.haarScalarFactor μ' μ • μ :=
    Measure.isMulInvariant_eq_smul_of_compactSpace μ' μ
  have huniv := congr_arg (fun m : Measure G => m Set.univ) heq
  simp only [Measure.coe_smul, Pi.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul,
    mul_one] at huniv
  have hc : Measure.haarScalarFactor μ' μ = 1 := ENNReal.coe_eq_one.mp huniv.symm
  change μ' = μ
  rw [heq, hc, one_smul]

/-! ## Section 3: Cayley map and Frobenius balls -/

private def orthBall {n : ℕ} (r : ℝ) : Set (Matrix.orthogonalGroup (Fin n) ℝ) :=
  {W | frobSq ((W : Matrix (Fin n) (Fin n) ℝ) - 1) ≤ r ^ 2}

private lemma measurableSet_orthBall {n : ℕ} (r : ℝ) :
    MeasurableSet (orthBall (n := n) r) := by
  have hclosed : IsClosed (orthBall (n := n) r) := by
    refine isClosed_le ?_ continuous_const
    exact continuous_frobSq.comp (continuous_subtype_val.sub continuous_const)
  exact hclosed.measurableSet

private lemma orthBall_pos {n : ℕ} (μ : Measure (Matrix.orthogonalGroup (Fin n) ℝ))
    [Measure.IsHaarMeasure μ] {r : ℝ} (hr : 0 < r) :
    0 < μ (orthBall (n := n) r) := by
  let U : Set (Matrix.orthogonalGroup (Fin n) ℝ) :=
    {W | frobSq ((W : Matrix (Fin n) (Fin n) ℝ) - 1) < r ^ 2}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_frobSq.comp (continuous_subtype_val.sub continuous_const)) continuous_const
  have h1 : (1 : Matrix.orthogonalGroup (Fin n) ℝ) ∈ U := by
    simp [U, frobSq_zero, sq_pos_of_pos hr]
  have hsub : U ⊆ orthBall (n := n) r := fun _ hw =>
    le_of_lt (show frobSq _ < _ from hw)
  exact (hU_open.measure_pos μ ⟨1, h1⟩).trans_le (measure_mono hsub)

private lemma skew_dotProduct_mulVec_self {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : Xᵀ = -X) (v : Fin n → ℝ) : v ⬝ᵥ (X *ᵥ v) = 0 := by
  have h1 : v ⬝ᵥ (X *ᵥ v) = ∑ i, ∑ j, X i j * v i * v j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, X i j * v i * v j = - ∑ i, ∑ j, X i j * v i * v j := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    have hji : X j i = - X i j := by
      have := congr_fun (congr_fun hX i) j
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
    rw [hji]; ring
  linarith

private lemma vecSq_one_add_skew_ge {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : Xᵀ = -X) (v : Fin n → ℝ) :
    vecSq v ≤ vecSq ((1 + X) *ᵥ v) := by
  have hvec : ∀ w : Fin n → ℝ, vecSq w = w ⬝ᵥ w := fun w => by
    simp [vecSq, dotProduct, sq]
  rw [hvec, hvec]
  have hmul : (1 + X) *ᵥ v = v + X *ᵥ v := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
  rw [hmul, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_comm (X *ᵥ v) v, skew_dotProduct_mulVec_self hX v]
  have hnn : 0 ≤ (X *ᵥ v) ⬝ᵥ (X *ᵥ v) := by
    rw [← hvec]; exact vecSq_nonneg _
  linarith

private lemma isUnit_det_of_mulVec_inj {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ v : Fin n → ℝ, M *ᵥ v = 0 → v = 0) : IsUnit M.det := by
  have hinj : Function.Injective (Matrix.toLin' M) := by
    intro x y hxy
    have hsub : M *ᵥ (x - y) = 0 := by
      rw [Matrix.mulVec_sub]
      change Matrix.toLin' M x - Matrix.toLin' M y = 0
      rw [hxy, sub_self]
    exact sub_eq_zero.mp (h (x - y) hsub)
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofBijective (Matrix.toLin' M) ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let B : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix' (e.symm : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))
  have hBM : B * M = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro v
    exact e.symm_apply_apply v
  exact Matrix.isUnit_det_of_left_inverse hBM

private lemma isUnit_det_one_add_skew {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ = -X) :
    IsUnit (1 + X).det := by
  refine isUnit_det_of_mulVec_inj fun v hv => ?_
  have hle := vecSq_one_add_skew_ge hX v
  rw [hv] at hle
  have hz : vecSq v ≤ 0 := by simpa [vecSq] using hle
  exact vecSq_eq_zero_iff.mp (le_antisymm hz (vecSq_nonneg v))

private lemma frobSq_inv_one_add_skew_mul_le {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : Xᵀ = -X) (M : Matrix (Fin n) (Fin n) ℝ) :
    frobSq ((1 + X)⁻¹ * M) ≤ frobSq M := by
  have hunit := isUnit_det_one_add_skew hX
  have hcol : ∀ j : Fin n,
      (∑ i : Fin n, (((1 + X)⁻¹ * M) i j) ^ 2) ≤ ∑ i : Fin n, (M i j) ^ 2 := by
    intro j
    let w : Fin n → ℝ := fun k => ((1 + X)⁻¹ * M) k j
    have hmul : (1 + X) *ᵥ w = fun k => M k j := by
      ext k
      have := congr_fun (congr_fun (Matrix.mul_nonsing_inv_cancel_left (1 + X) M hunit) k) j
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, w] using this
    have hle := vecSq_one_add_skew_ge hX w
    rw [hmul] at hle
    exact hle
  calc
    frobSq ((1 + X)⁻¹ * M) = ∑ j : Fin n, ∑ i : Fin n, (((1 + X)⁻¹ * M) i j) ^ 2 := Finset.sum_comm
    _ ≤ ∑ j : Fin n, ∑ i : Fin n, (M i j) ^ 2 := Finset.sum_le_sum fun j _ => hcol j
    _ = frobSq M := Finset.sum_comm

private lemma frobSq_mul_inv_one_add_skew_le {n : ℕ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hY : Yᵀ = -Y) (M : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (M * (1 + Y)⁻¹) ≤ frobSq M := by
  have hY' : (-Y)ᵀ = -(-Y) := by rw [Matrix.transpose_neg, hY]
  have htr : (1 + Y)⁻¹ᵀ = (1 + (-Y))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one, hY]
  rw [← frobSq_transpose, Matrix.transpose_mul, htr]
  exact (frobSq_inv_one_add_skew_mul_le hY' Mᵀ).trans_eq (frobSq_transpose M)

private def cayleyMat {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - X) * (1 + X)⁻¹

private lemma cayleyMat_eq {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ = -X) :
    cayleyMat X = (2 : ℝ) • (1 + X)⁻¹ - 1 := by
  have hunit := isUnit_det_one_add_skew hX
  rw [cayleyMat]
  have h1 : 1 - X = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - (1 + X) := by
    ext i j; simp; ring
  rw [h1, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_nonsing_inv (1 + X) hunit]

private lemma cayleyMat_mem_orthogonal {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ = -X) :
    cayleyMat X ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have hunitp := isUnit_det_one_add_skew hX
  have hX' : (-X)ᵀ = -(-X) := by rw [Matrix.transpose_neg, hX]
  have hunitm := isUnit_det_one_add_skew hX'
  have hsub : 1 + (-X) = 1 - X := (sub_eq_add_neg 1 X).symm
  rw [hsub] at hunitm
  have hcomm : (1 - X) * (1 + X) = (1 + X) * (1 - X) := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
      Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    noncomm_ring
  have hinv_tr : (1 + X)⁻¹ᵀ = (1 - X)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one, hX,
      ← sub_eq_add_neg]
  have htr : (cayleyMat X)ᵀ = (1 - X)⁻¹ * (1 + X) := by
    rw [cayleyMat, Matrix.transpose_mul, hinv_tr, Matrix.transpose_sub, Matrix.transpose_one, hX,
      sub_neg_eq_add]
  have hcomm_inv : (1 + X)⁻¹ * (1 - X)⁻¹ = (1 - X)⁻¹ * (1 + X)⁻¹ := by
    calc
      (1 + X)⁻¹ * (1 - X)⁻¹ = ((1 - X) * (1 + X))⁻¹ := (Matrix.mul_inv_rev (1 - X) (1 + X)).symm
      _ = ((1 + X) * (1 - X))⁻¹ := by rw [hcomm]
      _ = (1 - X)⁻¹ * (1 + X)⁻¹ := Matrix.mul_inv_rev (1 + X) (1 - X)
  calc
    cayleyMat X * (cayleyMat X)ᵀ = cayleyMat X * ((1 - X)⁻¹ * (1 + X)) := by rw [htr]
    _ = (1 - X) * (1 + X)⁻¹ * ((1 - X)⁻¹ * (1 + X)) := by rw [cayleyMat]
    _ = (1 - X) * ((1 + X)⁻¹ * (1 - X)⁻¹) * (1 + X) := by simp only [Matrix.mul_assoc]
    _ = (1 - X) * ((1 - X)⁻¹ * (1 + X)⁻¹) * (1 + X) := by rw [hcomm_inv]
    _ = ((1 - X) * (1 - X)⁻¹) * ((1 + X)⁻¹ * (1 + X)) := by simp only [Matrix.mul_assoc]
    _ = 1 * 1 := by
      rw [Matrix.mul_nonsing_inv (1 - X) hunitm, Matrix.nonsing_inv_mul (1 + X) hunitp]
    _ = 1 := Matrix.one_mul 1

private def cayley {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ = -X) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨cayleyMat X, cayleyMat_mem_orthogonal hX⟩

private lemma cayleyMat_sub {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : Xᵀ = -X) (hY : Yᵀ = -Y) :
    cayleyMat X - cayleyMat Y = (2 : ℝ) • ((1 + X)⁻¹ * (Y - X) * (1 + Y)⁻¹) := by
  have huX := isUnit_det_one_add_skew hX
  have huY := isUnit_det_one_add_skew hY
  rw [cayleyMat_eq hX, cayleyMat_eq hY]
  have hdiff : (2 : ℝ) • (1 + X)⁻¹ - 1 - ((2 : ℝ) • (1 + Y)⁻¹ - 1) =
      (2 : ℝ) • ((1 + X)⁻¹ - (1 + Y)⁻¹) := by
    ext i j; simp; ring
  rw [hdiff]
  congr 1
  calc
    (1 + X)⁻¹ - (1 + Y)⁻¹
      = (1 + X)⁻¹ * ((1 + Y) * (1 + Y)⁻¹) - ((1 + X)⁻¹ * (1 + X)) * (1 + Y)⁻¹ := by
        rw [Matrix.mul_nonsing_inv (1 + Y) huY, Matrix.nonsing_inv_mul (1 + X) huX,
          Matrix.mul_one, Matrix.one_mul]
    _ = (1 + X)⁻¹ * (1 + Y) * (1 + Y)⁻¹ - (1 + X)⁻¹ * (1 + X) * (1 + Y)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = (1 + X)⁻¹ * ((1 + Y) - (1 + X)) * (1 + Y)⁻¹ := by
        rw [Matrix.mul_sub, Matrix.sub_mul]
    _ = (1 + X)⁻¹ * (Y - X) * (1 + Y)⁻¹ := by
        have hYX : (1 + Y) - (1 + X) = Y - X := by ext i j; simp
        rw [hYX]

private lemma frobSq_cayleyMat_sub_le {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : Xᵀ = -X) (hY : Yᵀ = -Y) :
    frobSq (cayleyMat X - cayleyMat Y) ≤ 4 * frobSq (X - Y) := by
  rw [cayleyMat_sub hX hY, frobSq_smul]
  norm_num only
  have h1 := frobSq_inv_one_add_skew_mul_le hX ((Y - X) * (1 + Y)⁻¹)
  have h2 := frobSq_mul_inv_one_add_skew_le hY (Y - X)
  rw [Matrix.mul_assoc]
  have h3 : frobSq (Y - X) = frobSq (X - Y) := by
    rw [← frobSq_neg (X - Y), neg_sub]
  linarith

private lemma frobSq_sub_le_cayleyMat {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hX : Xᵀ = -X) (hY : Yᵀ = -Y) (hXb : frobSq X ≤ 1 / 4) (hYb : frobSq Y ≤ 1 / 4) :
    frobSq (X - Y) ≤ 4 * frobSq (cayleyMat X - cayleyMat Y) := by
  have huX := isUnit_det_one_add_skew hX
  have huY := isUnit_det_one_add_skew hY
  have hYX : (2 : ℝ) • (Y - X) = (1 + X) * (cayleyMat X - cayleyMat Y) * (1 + Y) := by
    rw [cayleyMat_sub hX hY, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    symm
    calc
      (1 + X) * ((1 + X)⁻¹ * (Y - X) * (1 + Y)⁻¹) * (1 + Y)
        = ((1 + X) * (1 + X)⁻¹) * (Y - X) * ((1 + Y)⁻¹ * (1 + Y)) := by
          simp only [Matrix.mul_assoc]
      _ = 1 * (Y - X) * 1 := by
          rw [Matrix.mul_nonsing_inv (1 + X) huX, Matrix.nonsing_inv_mul (1 + Y) huY]
      _ = Y - X := by rw [Matrix.one_mul, Matrix.mul_one]
  have hleft : ∀ M : Matrix (Fin n) (Fin n) ℝ, frobSq ((1 + X) * M) ≤ 4 * frobSq M := by
    intro M
    rw [Matrix.add_mul, Matrix.one_mul]
    have h1 := frobSq_add_le M (X * M)
    have h2 := frobSq_mul_le X M
    nlinarith [frobSq_nonneg M]
  have hright : ∀ M : Matrix (Fin n) (Fin n) ℝ, frobSq (M * (1 + Y)) ≤ 4 * frobSq M := by
    intro M
    rw [Matrix.mul_add, Matrix.mul_one]
    have h1 := frobSq_add_le M (M * Y)
    have h2 := frobSq_mul_le M Y
    nlinarith [frobSq_nonneg M]
  have h4 : 4 * frobSq (X - Y) = frobSq ((2 : ℝ) • (Y - X)) := by
    rw [frobSq_smul, ← frobSq_neg (X - Y), neg_sub]; ring
  have hle : frobSq ((2 : ℝ) • (Y - X)) ≤ 16 * frobSq (cayleyMat X - cayleyMat Y) := by
    rw [hYX]
    have ha := hright ((1 + X) * (cayleyMat X - cayleyMat Y))
    have hb := hleft (cayleyMat X - cayleyMat Y)
    linarith
  linarith

private lemma vecSq_one_add_orth_ge {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : frobSq (W - 1) ≤ (1 / 4 : ℝ) ^ 2) (v : Fin n → ℝ) :
    vecSq v ≤ vecSq ((1 + W) *ᵥ v) := by
  have hdecomp : (1 + W) *ᵥ v = (2 : ℝ) • v + (W - 1) *ᵥ v := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply, Matrix.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sub_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hsq : ∀ a b : ℝ, a ^ 2 / 2 - b ^ 2 ≤ (a + b) ^ 2 := fun a b => by
    nlinarith [sq_nonneg (a + 2 * b)]
  have h1 : 2 * vecSq v - vecSq ((W - 1) *ᵥ v) ≤ vecSq ((1 + W) *ᵥ v) := by
    rw [hdecomp]
    simp only [vecSq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : 2 * (∑ i : Fin n, (v i) ^ 2) - ∑ i : Fin n, (((W - 1) *ᵥ v) i) ^ 2 =
        ∑ i : Fin n, ((2 * v i) ^ 2 / 2 - (((W - 1) *ᵥ v) i) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h2]
    exact Finset.sum_le_sum fun i _ => hsq (2 * v i) (((W - 1) *ᵥ v) i)
  have h2 : vecSq ((W - 1) *ᵥ v) ≤ (1 / 16 : ℝ) * vecSq v := by
    have hle := vecSq_mulVec_le (W - 1) v
    have hc : frobSq (W - 1) ≤ 1 / 16 := by linarith
    nlinarith [vecSq_nonneg v]
  linarith [vecSq_nonneg v]

private lemma isUnit_det_one_add_orth {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : frobSq (W - 1) ≤ (1 / 4 : ℝ) ^ 2) : IsUnit (1 + W).det := by
  refine isUnit_det_of_mulVec_inj fun v hv => ?_
  have hle := vecSq_one_add_orth_ge hW v
  rw [hv] at hle
  have hz : vecSq v ≤ 0 := by simpa [vecSq] using hle
  exact vecSq_eq_zero_iff.mp (le_antisymm hz (vecSq_nonneg v))

private lemma frobSq_mul_inv_one_add_orth_le {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : frobSq (W - 1) ≤ (1 / 4 : ℝ) ^ 2) (M : Matrix (Fin n) (Fin n) ℝ) :
    frobSq (M * (1 + W)⁻¹) ≤ frobSq M := by
  have hWt : frobSq (Wᵀ - 1) ≤ (1 / 4 : ℝ) ^ 2 := by
    have : Wᵀ - 1 = (W - 1)ᵀ := by rw [Matrix.transpose_sub, Matrix.transpose_one]
    rw [this, frobSq_transpose]
    exact hW
  have hunit := isUnit_det_one_add_orth hWt
  have htr : (1 + W)⁻¹ᵀ = (1 + Wᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one]
  rw [← frobSq_transpose, Matrix.transpose_mul, htr]
  have hcol : ∀ j : Fin n,
      (∑ i : Fin n, (((1 + Wᵀ)⁻¹ * Mᵀ) i j) ^ 2) ≤ ∑ i : Fin n, (Mᵀ i j) ^ 2 := by
    intro j
    let w : Fin n → ℝ := fun k => ((1 + Wᵀ)⁻¹ * Mᵀ) k j
    have hmul : (1 + Wᵀ) *ᵥ w = fun k => Mᵀ k j := by
      ext k
      have := congr_fun (congr_fun (Matrix.mul_nonsing_inv_cancel_left (1 + Wᵀ) Mᵀ hunit) k) j
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, w] using this
    have hle := vecSq_one_add_orth_ge hWt w
    rw [hmul] at hle
    exact hle
  calc
    frobSq ((1 + Wᵀ)⁻¹ * Mᵀ) = ∑ j : Fin n, ∑ i : Fin n, (((1 + Wᵀ)⁻¹ * Mᵀ) i j) ^ 2 :=
      Finset.sum_comm
    _ ≤ ∑ j : Fin n, ∑ i : Fin n, (Mᵀ i j) ^ 2 := Finset.sum_le_sum fun j _ => hcol j
    _ = frobSq Mᵀ := Finset.sum_comm
    _ = frobSq M := frobSq_transpose M

private lemma inv_cayley_exists {n : ℕ} (W : Matrix.orthogonalGroup (Fin n) ℝ)
    (hW : frobSq ((W : Matrix (Fin n) (Fin n) ℝ) - 1) ≤ (1 / 4 : ℝ) ^ 2) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ, Xᵀ = -X ∧ cayleyMat X = W ∧
      frobSq X ≤ frobSq ((W : Matrix (Fin n) (Fin n) ℝ) - 1) := by
  let Wm : Matrix (Fin n) (Fin n) ℝ := W
  have hWt : frobSq (Wmᵀ - 1) ≤ (1 / 4 : ℝ) ^ 2 := by
    have : Wmᵀ - 1 = (Wm - 1)ᵀ := by rw [Matrix.transpose_sub, Matrix.transpose_one]
    rw [this, frobSq_transpose]; exact hW
  have hu := isUnit_det_one_add_orth hW
  have hut : IsUnit (1 + Wmᵀ).det := isUnit_det_one_add_orth hWt
  let X : Matrix (Fin n) (Fin n) ℝ := (1 - Wm) * (1 + Wm)⁻¹
  have hOrth : Wmᵀ * Wm = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp W.prop
  have hskew : Xᵀ = -X := by
    have htr : Xᵀ = (1 + Wmᵀ)⁻¹ * (1 - Wmᵀ) := by
      rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
        Matrix.transpose_sub, Matrix.transpose_one]
    have hzero : (1 + Wmᵀ) * (1 - Wm) + (1 - Wmᵀ) * (1 + Wm) = 0 := by
      calc (1 + Wmᵀ) * (1 - Wm) + (1 - Wmᵀ) * (1 + Wm)
          = (1 - Wm + Wmᵀ - Wmᵀ * Wm) + (1 + Wm - Wmᵀ - Wmᵀ * Wm) := by noncomm_ring
        _ = 2 • (1 - Wmᵀ * Wm) := by noncomm_ring
        _ = 0 := by rw [hOrth, sub_self, smul_zero]
    have hsum : (1 - Wm) * (1 + Wm)⁻¹ + (1 + Wmᵀ)⁻¹ * (1 - Wmᵀ) = 0 := by
      have ha : (1 + Wmᵀ)⁻¹ * ((1 + Wmᵀ) * (1 - Wm) + (1 - Wmᵀ) * (1 + Wm)) * (1 + Wm)⁻¹ =
          (1 - Wm) * (1 + Wm)⁻¹ + (1 + Wmᵀ)⁻¹ * (1 - Wmᵀ) := by
        rw [Matrix.mul_add, Matrix.add_mul]
        congr 1
        · rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul (1 + Wmᵀ) hut, Matrix.one_mul]
        · rw [Matrix.mul_assoc ((1 + Wmᵀ)⁻¹) ((1 - Wmᵀ) * (1 + Wm)) ((1 + Wm)⁻¹),
            Matrix.mul_assoc (1 - Wmᵀ) (1 + Wm) (1 + Wm)⁻¹,
            Matrix.mul_nonsing_inv (1 + Wm) hu, Matrix.mul_one]
      rw [← ha, hzero, Matrix.mul_zero, Matrix.zero_mul]
    rw [htr]
    exact eq_neg_of_add_eq_zero_right hsum
  have hcay : cayleyMat X = Wm := by
    have h1X : 1 + X = (2 : ℝ) • (1 + Wm)⁻¹ := by
      have hsum1 : (1 + Wm) * (1 + Wm)⁻¹ + (1 - Wm) * (1 + Wm)⁻¹ = (2 : ℝ) • (1 + Wm)⁻¹ := by
        rw [← Matrix.add_mul]
        have : (1 + Wm) + (1 - Wm) = (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
          ext i j; simp; ring
        rw [this, Matrix.smul_mul, Matrix.one_mul]
      calc
        1 + X = (1 + Wm) * (1 + Wm)⁻¹ + (1 - Wm) * (1 + Wm)⁻¹ := by
          rw [Matrix.mul_nonsing_inv (1 + Wm) hu]
        _ = (2 : ℝ) • (1 + Wm)⁻¹ := hsum1
    have hinv : (1 + X)⁻¹ = (1 / 2 : ℝ) • (1 + Wm) := by
      have hprod : (1 + X) * ((1 / 2 : ℝ) • (1 + Wm)) = 1 := by
        rw [h1X, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        norm_num
        exact Matrix.nonsing_inv_mul (1 + Wm) hu
      have huX := isUnit_det_one_add_skew hskew
      rw [← mul_eq_one_comm] at hprod
      have := congr_arg (· * (1 + X)⁻¹) hprod
      simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv (1 + X) huX, Matrix.mul_one,
        Matrix.one_mul] at this
      exact this.symm
    rw [cayleyMat_eq hskew, hinv, smul_smul]
    norm_num
  have hnorm : frobSq X ≤ frobSq (Wm - 1) := by
    have hXneg : X = -((Wm - 1) * (1 + Wm)⁻¹) := by
      rw [← Matrix.neg_mul, neg_sub]
    rw [hXneg, frobSq_neg]
    exact frobSq_mul_inv_one_add_orth_le hW (Wm - 1)
  exact ⟨X, hskew, hcay, hnorm⟩

/-! ## Section 4: Skew parametrization, Packing, Doubling, and Pu lower bound -/

private abbrev SkewIdx (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private def skewOf {n : ℕ} (v : SkewIdx n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    if h : i < j then v ⟨(i, j), h⟩
    else if h' : j < i then - v ⟨(j, i), h'⟩
    else 0

private lemma skewOf_transpose {n : ℕ} (v : SkewIdx n → ℝ) :
    (skewOf v)ᵀ = - skewOf v := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, skewOf]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt.mpr hij.le]
  · simp
  · simp [hji, not_lt.mpr hji.le]

private lemma skewOf_sub {n : ℕ} (v w : SkewIdx n → ℝ) :
    skewOf v - skewOf w = skewOf (v - w) := by
  ext i j
  simp only [Matrix.sub_apply, Pi.sub_apply, skewOf]
  split_ifs <;> ring

private lemma skewOf_of_skew {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} (hX : Xᵀ = -X) :
    skewOf (fun p : SkewIdx n => X p.1.1 p.1.2) = X := by
  ext i j
  simp only [skewOf]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij]
  · have hii : X i i = 0 := by
      have := congr_fun (congr_fun hX i) i
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
      linarith
    simp [hii]
  · have hij : ¬ i < j := not_lt.mpr hji.le
    have hsym : X i j = - X j i := by
      have := congr_fun (congr_fun hX j) i
      simpa [Matrix.transpose_apply, Matrix.neg_apply] using this
    simp [hij, hji, hsym]

private lemma frobSq_skewOf {n : ℕ} (v : SkewIdx n → ℝ) :
    frobSq (skewOf v) = 2 * ∑ p : SkewIdx n, (v p) ^ 2 := by
  have hsq : ∀ i j : Fin n, (skewOf v i j) ^ 2 =
      (if h : i < j then (v ⟨(i, j), h⟩) ^ 2 else 0) +
      (if h : j < i then (v ⟨(j, i), h⟩) ^ 2 else 0) := by
    intro i j
    simp only [skewOf]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt.mpr hij.le]
    · simp
    · simp [hji, not_lt.mpr hji.le]
  simp_rw [frobSq, hsq, Finset.sum_add_distrib]
  have hpart : ∀ (f : SkewIdx n → ℝ),
      (∑ i : Fin n, ∑ j : Fin n, if h : i < j then f ⟨(i, j), h⟩ else 0) =
      ∑ p : SkewIdx n, f p := by
    intro f
    rw [← Fintype.sum_prod_type']
    let s : Finset (Fin n × Fin n) := Finset.univ.filter (fun q : Fin n × Fin n => q.1 < q.2)
    have hfilt : (∑ x : Fin n × Fin n, if h : x.1 < x.2 then f ⟨x, h⟩ else 0) =
        ∑ x ∈ s, if h : x.1 < x.2 then f ⟨x, h⟩ else 0 := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun q : Fin n × Fin n => q.1 < q.2) Finset.univ)]
      intro x _ hnx
      have hnot : ¬ x.1 < x.2 := fun hlt => hnx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact dif_neg hnot
    rw [hfilt]
    refine Finset.sum_bij (fun q hq => ⟨q, (Finset.mem_filter.mp hq).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun q₁ _ q₂ _ h => congr_arg Subtype.val h)
      (fun p _ => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩)
      (fun q hq => by rw [dif_pos (Finset.mem_filter.mp hq).2])
  have h1 := hpart (fun p => (v p) ^ 2)
  have h2 : (∑ i : Fin n, ∑ j : Fin n, if h : j < i then (v ⟨(j, i), h⟩) ^ 2 else 0) =
      ∑ p : SkewIdx n, (v p) ^ 2 := by
    rw [Finset.sum_comm]
    exact hpart (fun p => (v p) ^ 2)
  rw [h1, h2, two_mul]

private lemma frobSq_skewOf_sub {n : ℕ} (v w : SkewIdx n → ℝ) :
    frobSq (skewOf v - skewOf w) = 2 * ∑ p : SkewIdx n, (v p - w p) ^ 2 := by
  rw [skewOf_sub, frobSq_skewOf]; rfl

private lemma packing_bound_O5 (μ : Measure (Matrix.orthogonalGroup (Fin 5) ℝ))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 240) :
    (μ (orthBall (n := 5) r)).toReal ≤ (240 * r) ^ 10 := by
  let M : ℕ := Nat.floor (1 / (120 * r))
  have h120 : 2 ≤ 1 / (120 * r) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hM_ge : 1 / (240 * r) ≤ (M : ℝ) := by
    have hlt := Nat.lt_floor_add_one (1 / (120 * r))
    have hhalf : 1 / (240 * r) = (1 / (120 * r)) / 2 := by ring
    linarith
  have hM_le : (M : ℝ) ≤ 1 / (120 * r) := Nat.floor_le (by positivity)
  have hM_pos_nat : 0 < M := Nat.floor_pos.mpr (by linarith)
  let I := SkewIdx 5 → Fin M
  let pts : I → Matrix.orthogonalGroup (Fin 5) ℝ := fun a =>
    cayley (skewOf_transpose (fun p => (a p : ℝ) * (6 * r)))
  have hpts_bound : ∀ a : I,
      frobSq (skewOf (fun p => (a p : ℝ) * (6 * r))) ≤ 1 / 4 := by
    intro a
    rw [frobSq_skewOf]
    have hcard : Fintype.card (SkewIdx 5) = 10 := by decide
    have hle : ∑ p : SkewIdx 5, ((a p : ℝ) * (6 * r)) ^ 2 ≤
        ∑ _p : SkewIdx 5, ((1 / 20 : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun p _ => ?_
      have ha_lt : (a p : ℝ) < M := by exact_mod_cast (a p).isLt
      have ha_nonneg : 0 ≤ (a p : ℝ) * (6 * r) := by positivity
      have ha_le : (a p : ℝ) * (6 * r) ≤ 1 / 20 := by
        have h1 : (a p : ℝ) * (6 * r) ≤ (M : ℝ) * (6 * r) :=
          mul_le_mul_of_nonneg_right ha_lt.le (by positivity)
        have h2 : (M : ℝ) * (6 * r) ≤ (1 / (120 * r)) * (6 * r) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
        have h3 : (1 / (120 * r)) * (6 * r) = 1 / 20 := by
          field_simp [hr0.ne']; norm_num
        linarith
      exact sq_le_sq' (by linarith) ha_le
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul] at hle
    linarith
  have hdisj : Pairwise fun a b : I =>
      Disjoint ((pts a * ·) '' orthBall (n := 5) r) ((pts b * ·) '' orthBall (n := 5) r) := by
    intro a b hab
    rw [Set.disjoint_iff]
    rintro U ⟨⟨Za, hZa, hUa⟩, ⟨Zb, hZb, hUb⟩⟩
    have hne : ∃ p : SkewIdx 5, a p ≠ b p := by
      by_contra h
      push Not at h
      exact hab (funext h)
    obtain ⟨p₀, hp₀⟩ := hne
    have hsep_skew : 72 * r ^ 2 ≤
        frobSq (skewOf (fun p => (a p : ℝ) * (6 * r)) -
                skewOf (fun p => (b p : ℝ) * (6 * r))) := by
      rw [frobSq_skewOf_sub]
      have hterm : (6 * r) ^ 2 ≤ ((a p₀ : ℝ) * (6 * r) - (b p₀ : ℝ) * (6 * r)) ^ 2 := by
        have hdiff : 1 ≤ |(a p₀ : ℝ) - (b p₀ : ℝ)| := by
          have hne_nat : (a p₀ : ℕ) ≠ (b p₀ : ℕ) := Fin.val_ne_of_ne hp₀
          rcases lt_or_gt_of_ne hne_nat with hlt | hgt
          · have : (a p₀ : ℝ) + 1 ≤ (b p₀ : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have : (b p₀ : ℝ) + 1 ≤ (a p₀ : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        calc
          (6 * r) ^ 2 = (1 * (6 * r)) ^ 2 := by ring
          _ ≤ (|(a p₀ : ℝ) - (b p₀ : ℝ)| * (6 * r)) ^ 2 := by gcongr
          _ = ((a p₀ : ℝ) * (6 * r) - (b p₀ : ℝ) * (6 * r)) ^ 2 := by
            rw [mul_pow, sq_abs]; ring
      have hsum := Finset.single_le_sum (f := fun p : SkewIdx 5 =>
          ((a p : ℝ) * (6 * r) - (b p : ℝ) * (6 * r)) ^ 2)
        (fun p _ => sq_nonneg _) (Finset.mem_univ p₀)
      linarith
    have hsep_cay : 18 * r ^ 2 ≤ frobSq ((pts a : Matrix (Fin 5) (Fin 5) ℝ) -
        (pts b : Matrix (Fin 5) (Fin 5) ℝ)) := by
      have hlb := frobSq_sub_le_cayleyMat
        (skewOf_transpose (fun p => (a p : ℝ) * (6 * r)))
        (skewOf_transpose (fun p => (b p : ℝ) * (6 * r)))
        (hpts_bound a) (hpts_bound b)
      change _ ≤ 4 * frobSq ((pts a : Matrix (Fin 5) (Fin 5) ℝ) -
        (pts b : Matrix (Fin 5) (Fin 5) ℝ)) at hlb
      linarith
    have hZa' : frobSq ((U : Matrix (Fin 5) (Fin 5) ℝ) - (pts a : Matrix (Fin 5) (Fin 5) ℝ)) ≤
        r ^ 2 := by
      rw [← hUa]
      have h1 : ((pts a * Za : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) -
          (pts a : Matrix (Fin 5) (Fin 5) ℝ) =
          (pts a : Matrix (Fin 5) (Fin 5) ℝ) * ((Za : Matrix (Fin 5) (Fin 5) ℝ) - 1) := by
        rw [Matrix.mul_sub, Matrix.mul_one]; rfl
      rw [h1, frobSq_mul_orthogonal_left (pts a).prop]
      exact hZa
    have hZb' : frobSq ((U : Matrix (Fin 5) (Fin 5) ℝ) - (pts b : Matrix (Fin 5) (Fin 5) ℝ)) ≤
        r ^ 2 := by
      rw [← hUb]
      have h1 : ((pts b * Zb : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) -
          (pts b : Matrix (Fin 5) (Fin 5) ℝ) =
          (pts b : Matrix (Fin 5) (Fin 5) ℝ) * ((Zb : Matrix (Fin 5) (Fin 5) ℝ) - 1) := by
        rw [Matrix.mul_sub, Matrix.mul_one]; rfl
      rw [h1, frobSq_mul_orthogonal_left (pts b).prop]
      exact hZb
    have hclose : frobSq ((pts a : Matrix (Fin 5) (Fin 5) ℝ) -
        (pts b : Matrix (Fin 5) (Fin 5) ℝ)) ≤ 4 * r ^ 2 := by
      have heq : (pts a : Matrix (Fin 5) (Fin 5) ℝ) - (pts b : Matrix (Fin 5) (Fin 5) ℝ) =
          ((U : Matrix (Fin 5) (Fin 5) ℝ) - (pts b : Matrix (Fin 5) (Fin 5) ℝ)) -
          ((U : Matrix (Fin 5) (Fin 5) ℝ) - (pts a : Matrix (Fin 5) (Fin 5) ℝ)) := by
        abel
      rw [heq]
      have hsub := frobSq_sub_le ((U : Matrix (Fin 5) (Fin 5) ℝ) - (pts b : Matrix (Fin 5) (Fin 5) ℝ))
        ((U : Matrix (Fin 5) (Fin 5) ℝ) - (pts a : Matrix (Fin 5) (Fin 5) ℝ))
      linarith
    linarith [sq_pos_of_pos hr0]
  have hmeas : ∀ a : I, MeasurableSet ((pts a * ·) '' orthBall (n := 5) r) := by
    intro a
    have himg : (pts a * ·) '' orthBall (n := 5) r =
        ((pts a)⁻¹ * ·) ⁻¹' orthBall (n := 5) r := by
      ext U
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨Z, hZ, rfl⟩; simpa using hZ
      · intro hU; exact ⟨(pts a)⁻¹ * U, hU, by simp⟩
    rw [himg]
    exact (measurableSet_orthBall r).preimage (continuous_const_mul (pts a)⁻¹).measurable
  have hmeas_eq : ∀ a : I, μ ((pts a * ·) '' orthBall (n := 5) r) = μ (orthBall (n := 5) r) := by
    intro a
    have himg : (pts a * ·) '' orthBall (n := 5) r =
        ((pts a)⁻¹ * ·) ⁻¹' orthBall (n := 5) r := by
      ext U
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨Z, hZ, rfl⟩; simpa using hZ
      · intro hU; exact ⟨(pts a)⁻¹ * U, hU, by simp⟩
    rw [himg, measure_preimage_mul μ (pts a)⁻¹ (orthBall (n := 5) r)]
  have hsum_le : ∑ a : I, μ ((pts a * ·) '' orthBall (n := 5) r) ≤ 1 := by
    rw [← measure_biUnion_finset (fun a _ b _ hab => hdisj hab) (fun a _ => hmeas a)]
    exact (measure_mono (Set.subset_univ _)).trans (le_of_eq measure_univ)
  simp_rw [hmeas_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_le
  have hcard_I : Fintype.card I = M ^ 10 := by
    have hcard : Fintype.card (SkewIdx 5) = 10 := by decide
    simp [I, hcard]
  rw [hcard_I] at hsum_le
  have htoReal : ((M ^ 10 : ℕ) : ℝ) * (μ (orthBall (n := 5) r)).toReal ≤ 1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top hsum_le
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h
  have hpow_ge : (1 / (240 * r)) ^ 10 ≤ ((M ^ 10 : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_left₀ (by positivity) hM_ge 10
  have hmul : (1 / (240 * r)) ^ 10 * (μ (orthBall (n := 5) r)).toReal ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hpow_ge (ENNReal.toReal_nonneg (a := μ (orthBall (n := 5) r)))
    exact this.trans htoReal
  have hr240_pos : 0 < (240 * r) ^ 10 := by positivity
  calc
    (μ (orthBall (n := 5) r)).toReal
      = (240 * r) ^ 10 * ((1 / (240 * r)) ^ 10 * (μ (orthBall (n := 5) r)).toReal) := by
        rw [one_div, inv_pow]; field_simp [hr240_pos.ne']
    _ ≤ (240 * r) ^ 10 * 1 := mul_le_mul_of_nonneg_left hmul hr240_pos.le
    _ = (240 * r) ^ 10 := mul_one _

private lemma interval_cover (R r : ℝ) (hR : 0 < R) (hr : 0 < r) :
    ∃ (m : ℕ) (c : Fin m → ℝ), (m : ℝ) ≤ 10 * R / r + 1 ∧
      ∀ x ∈ Set.Icc (-R) R, ∃ k : Fin m, |x - c k| ≤ r / 10 := by
  let m : ℕ := Nat.ceil (10 * R / r)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm_ge : 10 * R / r ≤ (m : ℝ) := Nat.le_ceil _
  have hm_lt : (m : ℝ) < 10 * R / r + 1 := Nat.ceil_lt_add_one (by positivity)
  let c : Fin m → ℝ := fun k => -R + (2 * (k : ℝ) + 1) * (r / 10)
  refine ⟨m, c, hm_lt.le, fun x hx => ?_⟩
  rcases hx with ⟨hx_lo, hx_hi⟩
  have hstep : 0 < r / 5 := by positivity
  let k0 : ℕ := Nat.floor ((x + R) / (r / 5))
  let k : Fin m := ⟨min k0 (m - 1), by omega⟩
  refine ⟨k, ?_⟩
  by_cases htop : k0 < m
  · have hk_val : (k : ℕ) = k0 := min_eq_left (Nat.le_sub_one_of_lt htop)
    have hlo : (k0 : ℝ) ≤ (x + R) / (r / 5) := Nat.floor_le (div_nonneg (by linarith) hstep.le)
    have hhi : (x + R) / (r / 5) < (k0 : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo' : (k0 : ℝ) * (r / 5) ≤ x + R := (le_div_iff₀ hstep).mp hlo
    have hhi' : x + R < ((k0 : ℝ) + 1) * (r / 5) := (div_lt_iff₀ hstep).mp hhi
    rw [abs_le]
    have hck : c k = -R + (2 * (k0 : ℝ) + 1) * (r / 10) := by dsimp [c]; rw [hk_val]
    rw [hck]
    constructor <;> linarith
  · have hm_le_k0 : (m : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast not_lt.mp htop
    have hk0_le : (k0 : ℝ) ≤ (x + R) / (r / 5) := Nat.floor_le (div_nonneg (by linarith) hstep.le)
    have hm_le_div : (m : ℝ) ≤ (x + R) / (r / 5) := hm_le_k0.trans hk0_le
    have h1 : (m : ℝ) * (r / 5) ≤ x + R := (le_div_iff₀ hstep).mp hm_le_div
    have h2 : x + R ≤ 2 * R := by linarith
    have h3 : 2 * R ≤ (m : ℝ) * (r / 5) := by
      have := (div_le_iff₀ hr).mp hm_ge
      linarith
    have hx_eq : x = R := by linarith
    have hmr : (m : ℝ) * (r / 5) = 2 * R := by linarith
    have hk_val : (k : ℕ) = m - 1 := min_eq_right (by omega)
    have hck : c k = -R + (2 * ((m : ℝ) - 1) + 1) * (r / 10) := by
      dsimp [c]; rw [hk_val, Nat.cast_sub (Nat.succ_le_of_lt hm_pos)]; simp
    rw [hx_eq, hck, abs_le]
    constructor <;> linarith

private lemma skew_cover_ball {n : ℕ} (hn : Fintype.card (SkewIdx n) ≤ 10)
    (R r : ℝ) (hR0 : 0 < R) (hR4 : R ≤ 1 / 4) (hr0 : 0 < r) :
    ∃ (N : ℕ) (W : Fin N → Matrix.orthogonalGroup (Fin n) ℝ),
      (N : ℝ) ≤ (10 * R / r + 1) ^ (Fintype.card (SkewIdx n)) ∧
      orthBall (n := n) R ⊆ ⋃ i : Fin N, (W i * ·) '' orthBall (n := n) r := by
  obtain ⟨m, c, hm_le, hcov⟩ := interval_cover R r hR0 hr0
  let Idx := SkewIdx n → Fin m
  let e : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let pts : Idx → Matrix.orthogonalGroup (Fin n) ℝ := fun a =>
    cayley (skewOf_transpose (fun p => c (a p)))
  refine ⟨Fintype.card Idx, fun i => pts (e.symm i), ?_, ?_⟩
  · rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    exact pow_le_pow_left₀ (by positivity) hm_le _
  · intro Z hZ
    have hR4' : frobSq ((Z : Matrix (Fin n) (Fin n) ℝ) - 1) ≤ (1 / 4 : ℝ) ^ 2 := by
      have hsq : R ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ hR0.le hR4 2
      exact hZ.trans hsq
    obtain ⟨X, hX_skew, hX_cay, hX_bd⟩ := inv_cayley_exists Z hR4'
    let v : SkewIdx n → ℝ := fun p => X p.1.1 p.1.2
    have hv_mem : ∀ p : SkewIdx n, v p ∈ Set.Icc (-R) R := by
      intro p
      have h1 : (v p) ^ 2 ≤ frobSq X := by
        have hrow : (X p.1.1 p.1.2) ^ 2 ≤ ∑ j : Fin n, (X p.1.1 j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg (X p.1.1 j)) (Finset.mem_univ p.1.2)
        have hall : (∑ j : Fin n, (X p.1.1 j) ^ 2) ≤ ∑ i : Fin n, ∑ j : Fin n, (X i j) ^ 2 :=
          Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (X i j))
            (Finset.mem_univ p.1.1)
        exact hrow.trans hall
      have h2 : (v p) ^ 2 ≤ R ^ 2 := h1.trans (hX_bd.trans hZ)
      have h3 : |v p| ≤ R := abs_le.mpr (abs_le_of_sq_le_sq' h2 hR0.le)
      exact abs_le.mp h3
    choose a ha using fun p => hcov (v p) (hv_mem p)
    refine Set.mem_iUnion.mpr ⟨e a, ?_⟩
    simp only [Equiv.symm_apply_apply]
    refine ⟨(pts a)⁻¹ * Z, ?_, by simp⟩
    change frobSq (((((pts a)⁻¹ * Z : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) - 1)) ≤ r ^ 2
    have hmul : ((pts a)⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ).1 * (pts a).1 = 1 :=
      congr_arg Subtype.val (inv_mul_cancel (pts a))
    have hleft : ((((pts a)⁻¹ * Z : Matrix.orthogonalGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) - 1) =
        ((pts a)⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ).1 *
        ((Z : Matrix (Fin n) (Fin n) ℝ) - (pts a : Matrix (Fin n) (Fin n) ℝ)) := by
      change ((pts a)⁻¹ : Matrix.orthogonalGroup (Fin n) ℝ).1 * (Z : Matrix (Fin n) (Fin n) ℝ) - 1 = _
      rw [Matrix.mul_sub, hmul]
    rw [hleft, frobSq_mul_orthogonal_left (pts a)⁻¹.prop]
    have hX_eq : skewOf v = X := skewOf_of_skew hX_skew
    have hZ_eq : (Z : Matrix (Fin n) (Fin n) ℝ) = cayleyMat (skewOf v) := by
      rw [hX_eq, hX_cay]
    rw [hZ_eq]
    have hcay_le := frobSq_cayleyMat_sub_le (skewOf_transpose v) (skewOf_transpose (fun p => c (a p)))
    rw [frobSq_skewOf_sub] at hcay_le
    have hsum_le : ∑ p : SkewIdx n, (v p - c (a p)) ^ 2 ≤ (Fintype.card (SkewIdx n) : ℝ) * (r / 10) ^ 2 := by
      calc
        ∑ p : SkewIdx n, (v p - c (a p)) ^ 2 ≤ ∑ _p : SkewIdx n, (r / 10) ^ 2 := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [← sq_abs (v p - c (a p))]
          exact pow_le_pow_left₀ (abs_nonneg _) (ha p) 2
        _ = (Fintype.card (SkewIdx n) : ℝ) * (r / 10) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
    have hcard_real : (Fintype.card (SkewIdx n) : ℝ) ≤ 10 := by exact_mod_cast hn
    have hfinal : 4 * (2 * ∑ p : SkewIdx n, (v p - c (a p)) ^ 2) ≤ r ^ 2 := by
      have hr_sq : 0 ≤ (r / 10) ^ 2 := sq_nonneg _
      nlinarith
    exact hcay_le.trans hfinal

private lemma doubling_O5 (μ : Measure (Matrix.orthogonalGroup (Fin 5) ℝ))
    [Measure.IsHaarMeasure μ]
    {C r : ℝ} (hC : 0 < C) (hr : 0 < r) (hCr : C * r ≤ 1 / 4) :
    (μ (orthBall (n := 5) (C * r))).toReal ≤ (10 * C + 1) ^ 10 * (μ (orthBall (n := 5) r)).toReal := by
  have hcard : Fintype.card (SkewIdx 5) = 10 := by decide
  obtain ⟨N, W, hN_le, hcov⟩ := skew_cover_ball (n := 5) (by omega) (C * r) r (by positivity) hCr hr
  rw [hcard] at hN_le
  have hmeas_le : μ (orthBall (n := 5) (C * r)) ≤ ∑ i : Fin N, μ ((W i * ·) '' orthBall (n := 5) r) :=
    (measure_mono hcov).trans (measure_iUnion_fintype_le μ _)
  have hinv : ∀ i : Fin N, μ ((W i * ·) '' orthBall (n := 5) r) = μ (orthBall (n := 5) r) := by
    intro i
    have himg : (W i * ·) '' orthBall (n := 5) r = ((W i)⁻¹ * ·) ⁻¹' orthBall (n := 5) r := by
      ext Z
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨X, hX, rfl⟩; simpa using hX
      · intro hZ; exact ⟨(W i)⁻¹ * Z, hZ, by simp⟩
    rw [himg, measure_preimage_mul μ (W i)⁻¹ (orthBall (n := 5) r)]
  simp_rw [hinv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hmeas_le
  have htoReal : (μ (orthBall (n := 5) (C * r))).toReal ≤ (N : ℝ) * (μ (orthBall (n := 5) r)).toReal := by
    have hfin : (N : ENNReal) * μ (orthBall (n := 5) r) ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) ?_
      have hc : IsCompact (Set.univ : Set (Matrix.orthogonalGroup (Fin 5) ℝ)) :=
        (compactSpace_orthogonalGroup 5).isCompact_univ
      exact ((measure_mono (Set.subset_univ _)).trans_lt hc.measure_lt_top).ne
    have h := ENNReal.toReal_mono hfin hmeas_le
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast] using h
  have hN_le' : (N : ℝ) ≤ (10 * C + 1) ^ 10 := by
    have hCeq : 10 * (C * r) / r + 1 = 10 * C + 1 := by field_simp [hr.ne']
    rwa [hCeq] at hN_le
  exact htoReal.trans (mul_le_mul_of_nonneg_right hN_le' ENNReal.toReal_nonneg)

private lemma pu_lower_bound (μ : Measure (Matrix.orthogonalGroup (Fin 5) ℝ))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    (r : ℝ) :
    (μ (orthBall (n := 5) r)).toReal ≤
      ((μ.prod μ) {p | OMA.S_mo_349719.f (fun _ : Fin 5 => 1 / Real.sqrt 5) p.1 p.2 ≤ r ^ 2}).toReal := by
  let σu : Fin 5 → ℝ := fun _ => 1 / Real.sqrt 5
  have hA : ∀ U V : Matrix.orthogonalGroup (Fin 5) ℝ,
      OMA.S_mo_349719.f σu U V = (1 / 5 : ℝ) * offDiagSq ((U * V⁻¹ : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) := by
    intro U V
    simp only [OMA.S_mo_349719.f, OMA.S_mo_349719.A, offDiagSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
      have hmat : ((U : Matrix (Fin 5) (Fin 5) ℝ) * Matrix.diagonal σu *
          (V : Matrix (Fin 5) (Fin 5) ℝ)ᵀ) i j =
          (1 / Real.sqrt 5) * (((U * V⁻¹ : Matrix.orthogonalGroup (Fin 5) ℝ) :
            Matrix (Fin 5) (Fin 5) ℝ) i j) := by
        simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
          Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val, star_eq_conjTranspose,
          conjTranspose_apply, star_trivial, σu]
        have hdiag : ∀ x : Fin 5, (∑ k : Fin 5, (U : Matrix (Fin 5) (Fin 5) ℝ) i k *
            (if k = x then 1 / Real.sqrt 5 else 0)) =
            (U : Matrix (Fin 5) (Fin 5) ℝ) i x * (1 / Real.sqrt 5) := by
          intro x
          simp only [mul_ite, mul_zero]
          rw [Finset.sum_eq_single x (fun k _ hk => if_neg hk) (fun hx => absurd (Finset.mem_univ x) hx),
            if_pos rfl]
        simp_rw [hdiag, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hmat, mul_pow, one_div, inv_pow, Real.sq_sqrt (by norm_num), one_div]
  let S : Set (Matrix.orthogonalGroup (Fin 5) ℝ) := {W | (1 / 5 : ℝ) * offDiagSq (W : Matrix (Fin 5) (Fin 5) ℝ) ≤ r ^ 2}
  have hsub : orthBall (n := 5) r ⊆ S := by
    intro W hW
    change (1 / 5 : ℝ) * offDiagSq (W : Matrix (Fin 5) (Fin 5) ℝ) ≤ r ^ 2
    have h1 : offDiagSq (W : Matrix (Fin 5) (Fin 5) ℝ) ≤ frobSq ((W : Matrix (Fin 5) (Fin 5) ℝ) - 1) := by
      simp only [offDiagSq, frobSq]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases hij : i = j
      · subst hij; simp [sq_nonneg]
      · simp [hij, Matrix.sub_apply]
    have hnn : 0 ≤ offDiagSq (W : Matrix (Fin 5) (Fin 5) ℝ) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hW' : frobSq ((W : Matrix (Fin 5) (Fin 5) ℝ) - 1) ≤ r ^ 2 := hW
    linarith
  have hset : {p : Matrix.orthogonalGroup (Fin 5) ℝ × Matrix.orthogonalGroup (Fin 5) ℝ |
      OMA.S_mo_349719.f σu p.1 p.2 ≤ r ^ 2} =
      (fun z : Matrix.orthogonalGroup (Fin 5) ℝ × Matrix.orthogonalGroup (Fin 5) ℝ =>
        (z.1 / z.2, z.2)) ⁻¹' (S ×ˢ Set.univ) := by
    ext ⟨U, V⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, S,
      div_eq_mul_inv, hA U V]
  have hsc5 : SecondCountableTopology (Matrix (Fin 5) (Fin 5) ℝ) :=
    inferInstanceAs <| SecondCountableTopology (Fin 5 → Fin 5 → ℝ)
  have hscG : SecondCountableTopology (Matrix.orthogonalGroup (Fin 5) ℝ) :=
    TopologicalSpace.secondCountableTopology_induced (Matrix.orthogonalGroup (Fin 5) ℝ)
      (Matrix (Fin 5) (Fin 5) ℝ) Subtype.val
  have hmm : MeasurableMul₂ (Matrix.orthogonalGroup (Fin 5) ℝ) := ⟨continuous_mul.measurable⟩
  have hmp := MeasureTheory.measurePreserving_div_prod μ μ
  have hS_meas : MeasurableSet S := by
    have hcont_off : Continuous (fun W : Matrix.orthogonalGroup (Fin 5) ℝ =>
        offDiagSq (W : Matrix (Fin 5) (Fin 5) ℝ)) := by
      unfold offDiagSq
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      by_cases hij : i = j
      · simp [hij, continuous_const]
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
        exact (Continuous.matrix_elem continuous_subtype_val i j).pow 2
    have hcont : Continuous (fun W : Matrix.orthogonalGroup (Fin 5) ℝ =>
        (1 / 5 : ℝ) * offDiagSq (W : Matrix (Fin 5) (Fin 5) ℝ)) :=
      continuous_const.mul hcont_off
    exact (isClosed_le hcont continuous_const).measurableSet
  have hprod_eq : (μ.prod μ) {p | OMA.S_mo_349719.f σu p.1 p.2 ≤ r ^ 2} = μ S := by
    rw [hset, hmp.measure_preimage (hS_meas.prod MeasurableSet.univ).nullMeasurableSet,
      Measure.prod_prod, measure_univ, mul_one]
  rw [hprod_eq]
  exact ENNReal.toReal_mono ((measure_mono (Set.subset_univ S)).trans_lt (by simp)).ne (measure_mono hsub)

/-! ## Section 5: Gram-Schmidt on O(4), O(4) covering, and Rank-4 covering -/

private lemma gramSchmidt_step_bound (f : Fin 4 → EuclideanSpace ℝ (Fin 4))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 1000) (s : ℝ)
    (hf_norm_le : ∀ i : Fin 4, ‖f i‖ ≤ 1)
    (hf_norm_ge : ∀ i : Fin 4, 1 - 24 * r ^ 2 ≤ ‖f i‖)
    (hf_inner : ∀ i j : Fin 4, i ≠ j → |⟪f i, f j⟫_ℝ| ≤ 24 * r ^ 2)
    (i : Fin 4)
    (hprev : ∀ j ∈ Finset.Iio i, gramSchmidt ℝ f j ≠ 0 ∧ ‖gramSchmidtNormed ℝ f j‖ = 1)
    (hsum : ∑ j ∈ Finset.Iio i, (‖gramSchmidtNormed ℝ f j - f j‖ + 24 * r ^ 2) ≤ s)
    (hs : s ≤ 1 / 4) :
    gramSchmidt ℝ f i ≠ 0 ∧ ‖gramSchmidtNormed ℝ f i‖ = 1 ∧
      ‖gramSchmidtNormed ℝ f i - f i‖ ≤ 24 * r ^ 2 + 2 * s := by
  let g := gramSchmidt ℝ f
  let q := gramSchmidtNormed ℝ f
  have hg_def : g i = f i - ∑ j ∈ Finset.Iio i, (⟪q j, f i⟫_ℝ) • q j := by
    change gramSchmidt ℝ f i = _
    rw [gramSchmidt_def]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hg_ne : g j ≠ 0 := (hprev j hj).1
    rw [Submodule.starProjection_singleton]
    change (⟪g j, f i⟫_ℝ / ‖g j‖ ^ 2) • g j = (⟪q j, f i⟫_ℝ) • q j
    have hq_def : q j = (‖g j‖)⁻¹ • g j := rfl
    rw [hq_def, inner_smul_left, smul_smul, RCLike.conj_to_real]
    have hnz : ‖g j‖ ≠ 0 := norm_ne_zero_iff.mpr hg_ne
    congr 1; field_simp [hnz]
  have hinner_q : ∀ j ∈ Finset.Iio i, |⟪q j, f i⟫_ℝ| ≤ ‖q j - f j‖ + 24 * r ^ 2 := by
    intro j hj
    have hlt : j < i := Finset.mem_Iio.mp hj
    have hdecomp : ⟪q j, f i⟫_ℝ = ⟪q j - f j, f i⟫_ℝ + ⟪f j, f i⟫_ℝ := by
      rw [inner_sub_left]; ring
    have h1 : |⟪q j - f j, f i⟫_ℝ| ≤ ‖q j - f j‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hf_norm_le i))
    have h2 : |⟪f j, f i⟫_ℝ| ≤ 24 * r ^ 2 := hf_inner j i hlt.ne
    calc
      |⟪q j, f i⟫_ℝ| ≤ |⟪q j - f j, f i⟫_ℝ| + |⟪f j, f i⟫_ℝ| := by
        rw [hdecomp]; exact abs_add_le _ _
      _ ≤ ‖q j - f j‖ + 24 * r ^ 2 := add_le_add h1 h2
  have hg_diff : ‖g i - f i‖ ≤ s := by
    have hsub : g i - f i = - ∑ j ∈ Finset.Iio i, (⟪q j, f i⟫_ℝ) • q j := by
      rw [hg_def]; abel
    rw [hsub, norm_neg]
    calc
      ‖∑ j ∈ Finset.Iio i, (⟪q j, f i⟫_ℝ) • q j‖
        ≤ ∑ j ∈ Finset.Iio i, ‖(⟪q j, f i⟫_ℝ) • q j‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.Iio i, (‖q j - f j‖ + 24 * r ^ 2) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [norm_smul, Real.norm_eq_abs, (hprev j hj).2, mul_one]
          exact hinner_q j hj
      _ ≤ s := hsum
  have hg_ge : 1 / 2 ≤ ‖g i‖ := by
    have h1 : ‖f i‖ - ‖g i‖ ≤ ‖g i - f i‖ := by
      calc ‖f i‖ - ‖g i‖ ≤ ‖f i - g i‖ := norm_sub_norm_le _ _
        _ = ‖g i - f i‖ := norm_sub_rev _ _
    have h2 : ‖f i‖ ≥ 1 - 24 * r ^ 2 := hf_norm_ge i
    nlinarith
  have hg_ne : g i ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hq_norm : ‖q i‖ = 1 := by
    rw [show q i = (‖g i‖)⁻¹ • g i from rfl, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg_ne)]
  have hq_diff : ‖q i - f i‖ ≤ 24 * r ^ 2 + 2 * s := by
    have hpos : 0 < ‖g i‖ := by linarith
    have hqg : ‖q i - g i‖ = |1 - ‖g i‖| := by
      calc
        ‖q i - g i‖ = ‖(‖g i‖⁻¹ - 1) • g i‖ := by
          rw [show q i = (‖g i‖)⁻¹ • g i from rfl, sub_smul, one_smul]
        _ = |‖g i‖⁻¹ - 1| * ‖g i‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = |‖g i‖⁻¹ - 1| * |‖g i‖| := by rw [abs_of_pos hpos]
        _ = |(‖g i‖⁻¹ - 1) * ‖g i‖| := (abs_mul _ _).symm
        _ = |1 - ‖g i‖| := by congr 1; field_simp [hpos.ne']
    have hnorm_abs : |1 - ‖g i‖| ≤ 24 * r ^ 2 + ‖g i - f i‖ := by
      have h1 : ‖f i‖ - ‖g i‖ ≤ ‖g i - f i‖ := by
        calc ‖f i‖ - ‖g i‖ ≤ ‖f i - g i‖ := norm_sub_norm_le _ _
          _ = ‖g i - f i‖ := norm_sub_rev _ _
      have h2 : ‖g i‖ - ‖f i‖ ≤ ‖g i - f i‖ := norm_sub_norm_le _ _
      rw [abs_le]
      constructor <;> linarith [hf_norm_ge i, hf_norm_le i]
    calc
      ‖q i - f i‖ ≤ ‖q i - g i‖ + ‖g i - f i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 24 * r ^ 2 + 2 * ‖g i - f i‖ := by linarith
      _ ≤ 24 * r ^ 2 + 2 * s := by linarith
  exact ⟨hg_ne, hq_norm, hq_diff⟩

private lemma gramSchmidt_approx_O4 {W₀ : Matrix (Fin 4) (Fin 4) ℝ} {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1 / 1000)
    (hdiag : ∀ i : Fin 4, 1 - 24 * r ^ 2 ≤ ∑ k : Fin 4, (W₀ i k) ^ 2)
    (hrow_le : ∀ i : Fin 4, ∑ k : Fin 4, (W₀ i k) ^ 2 ≤ 1)
    (hoff : ∀ i j : Fin 4, i ≠ j → |∑ k : Fin 4, W₀ i k * W₀ j k| ≤ 24 * r ^ 2) :
    ∃ Q : Matrix.orthogonalGroup (Fin 4) ℝ, frobSq ((Q : Matrix (Fin 4) (Fin 4) ℝ) - W₀) ≤ 44100 * r ^ 2 := by
  let f : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i => WithLp.toLp 2 (W₀ i)
  let q : Fin 4 → EuclideanSpace ℝ (Fin 4) := gramSchmidtNormed ℝ f
  have hf_norm_sq : ∀ i : Fin 4, ‖f i‖ ^ 2 = ∑ k : Fin 4, (W₀ i k) ^ 2 := by
    intro i
    rw [PiLp.norm_sq_eq_of_L2]
    simp [f, Real.norm_eq_abs, sq_abs]
  have hf_inner : ∀ i j : Fin 4, ⟪f i, f j⟫_ℝ = ∑ k : Fin 4, W₀ i k * W₀ j k := by
    intro i j
    simp [PiLp.inner_apply, f, mul_comm]
  have hf_norm_le : ∀ i : Fin 4, ‖f i‖ ≤ 1 := by
    intro i
    rw [← sq_le_one_iff₀ (norm_nonneg (f i)), hf_norm_sq]
    exact hrow_le i
  have hf_norm_ge : ∀ i : Fin 4, 1 - 24 * r ^ 2 ≤ ‖f i‖ := by
    intro i
    have h1 : 24 * r ^ 2 ≤ 1 := by nlinarith
    have hsq : (1 - 24 * r ^ 2) ^ 2 ≤ ‖f i‖ ^ 2 := by
      rw [hf_norm_sq]
      nlinarith [hdiag i, sq_nonneg (24 * r ^ 2)]
    have hnonneg : 0 ≤ 1 - 24 * r ^ 2 := by nlinarith
    exact (sq_le_sq₀ hnonneg (norm_nonneg (f i))).mp hsq
  have hf_in_bd : ∀ i j : Fin 4, i ≠ j → |⟪f i, f j⟫_ℝ| ≤ 24 * r ^ 2 := by
    intro i j hij; rw [hf_inner]; exact hoff i j hij
  have h0 : gramSchmidt ℝ f 0 ≠ 0 ∧ ‖q 0‖ = 1 ∧ ‖q 0 - f 0‖ ≤ r := by
    have hI : Finset.Iio (0 : Fin 4) = ∅ := by decide
    have hstep := gramSchmidt_step_bound f hr0 hr1 0 hf_norm_le hf_norm_ge hf_in_bd 0
      (by simp [hI]) (by simp [hI]) (by norm_num)
    exact ⟨hstep.1, hstep.2.1, by nlinarith [hstep.2.2]⟩
  have h1 : gramSchmidt ℝ f 1 ≠ 0 ∧ ‖q 1‖ = 1 ∧ ‖q 1 - f 1‖ ≤ 5 * r := by
    have hI : Finset.Iio (1 : Fin 4) = {0} := by decide
    have hstep := gramSchmidt_step_bound f hr0 hr1 (2 * r) hf_norm_le hf_norm_ge hf_in_bd 1
      (by intro j hj; rw [hI, Finset.mem_singleton] at hj; subst hj; exact ⟨h0.1, h0.2.1⟩)
      (by rw [hI, Finset.sum_singleton]; nlinarith [h0.2.2])
      (by nlinarith)
    exact ⟨hstep.1, hstep.2.1, by nlinarith [hstep.2.2]⟩
  have h2 : gramSchmidt ℝ f 2 ≠ 0 ∧ ‖q 2‖ = 1 ∧ ‖q 2 - f 2‖ ≤ 15 * r := by
    have hI : Finset.Iio (2 : Fin 4) = {0, 1} := by decide
    have hstep := gramSchmidt_step_bound f hr0 hr1 (7 * r) hf_norm_le hf_norm_ge hf_in_bd 2
      (by intro j hj; rw [hI, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl
          · exact ⟨h0.1, h0.2.1⟩
          · exact ⟨h1.1, h1.2.1⟩)
      (by rw [hI, Finset.sum_pair (by decide)]; nlinarith [h0.2.2, h1.2.2])
      (by nlinarith)
    exact ⟨hstep.1, hstep.2.1, by nlinarith [hstep.2.2]⟩
  have h3 : gramSchmidt ℝ f 3 ≠ 0 ∧ ‖q 3‖ = 1 ∧ ‖q 3 - f 3‖ ≤ 45 * r := by
    have hI : Finset.Iio (3 : Fin 4) = {0, 1, 2} := by decide
    have hstep := gramSchmidt_step_bound f hr0 hr1 (22 * r) hf_norm_le hf_norm_ge hf_in_bd 3
      (by intro j hj; simp only [hI, Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl
          · exact ⟨h0.1, h0.2.1⟩
          · exact ⟨h1.1, h1.2.1⟩
          · exact ⟨h2.1, h2.2.1⟩)
      (by rw [hI, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
          nlinarith [h0.2.2, h1.2.2, h2.2.2])
      (by nlinarith)
    exact ⟨hstep.1, hstep.2.1, by nlinarith [hstep.2.2]⟩
  have hq_ne : ∀ i : Fin 4, q i ≠ 0 := by
    intro i
    have hnorm : ‖q i‖ = 1 := by fin_cases i <;> [exact h0.2.1; exact h1.2.1; exact h2.2.1; exact h3.2.1]
    exact norm_ne_zero_iff.mp (by linarith)
  have horth : Orthonormal ℝ q := by
    have ho := gramSchmidtNormed_orthonormal' (𝕜 := ℝ) f
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have := ho.1 ⟨i, hq_ne i⟩; simpa using this
    · have hne_sub : (⟨i, hq_ne i⟩ : {k | q k ≠ 0}) ≠ ⟨j, hq_ne j⟩ :=
        fun h => hij (congr_arg Subtype.val h)
      simpa using ho.2 hne_sub
  let Qm : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => q i j
  have hQm : Qm ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Qm, Matrix.of_apply]
    have hin : ∑ k : Fin 4, q i k * q j k = ⟪q i, q j⟫_ℝ := by
      simp [PiLp.inner_apply, mul_comm]
    rw [hin]
    by_cases hij : i = j
    · subst hij; simp [horth.1 i]
    · simp [hij, horth.2 hij]
  refine ⟨⟨Qm, hQm⟩, ?_⟩
  have hdiff_sum : frobSq (Qm - W₀) = ∑ i : Fin 4, ‖q i - f i‖ ^ 2 := by
    simp only [frobSq, Matrix.sub_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Qm, f, Real.norm_eq_abs, sq_abs]
  rw [hdiff_sum]
  have hq_all : ∀ i : Fin 4, ‖q i - f i‖ ≤ 45 * r := by
    intro i
    fin_cases i <;> dsimp <;> linarith [h0.2.2, h1.2.2, h2.2.2, h3.2.2]
  calc
    ∑ i : Fin 4, ‖q i - f i‖ ^ 2 ≤ ∑ _i : Fin 4, (45 * r) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hq_all i) 2
    _ = 4 * (45 * r) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 44100 * r ^ 2 := by nlinarith

private lemma O4_cover_net :
    ∃ L : ℕ, ∀ r : ℝ, 0 < r → r ≤ 1 / 2 →
      ∃ (M : ℕ) (nets : Fin M → Matrix.orthogonalGroup (Fin 4) ℝ),
        (M : ℝ) ≤ (L : ℝ) * (3 / r) ^ 6 ∧
        ∀ Q : Matrix.orthogonalGroup (Fin 4) ℝ, ∃ i : Fin M,
          frobSq ((Q : Matrix (Fin 4) (Fin 4) ℝ) - (nets i : Matrix (Fin 4) (Fin 4) ℝ)) ≤ r ^ 2 := by
  have : CompactSpace (Matrix.orthogonalGroup (Fin 4) ℝ) := compactSpace_orthogonalGroup 4
  let U : Matrix.orthogonalGroup (Fin 4) ℝ → Set (Matrix.orthogonalGroup (Fin 4) ℝ) := fun Q₀ =>
    {Q | frobSq (((Q₀⁻¹ * Q : Matrix.orthogonalGroup (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) - 1) <
      (1 / 4 : ℝ) ^ 2}
  have hU_open : ∀ Q₀, IsOpen (U Q₀) := fun Q₀ =>
    isOpen_lt
      (continuous_frobSq.comp ((continuous_subtype_val.comp (continuous_const_mul Q₀⁻¹)).sub continuous_const))
      continuous_const
  have hU_cov : (Set.univ : Set (Matrix.orthogonalGroup (Fin 4) ℝ)) ⊆ ⋃ Q₀, U Q₀ := by
    intro Q _
    refine Set.mem_iUnion.mpr ⟨Q, ?_⟩
    simp [U, frobSq_zero]
  obtain ⟨S₄, hS₄⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  refine ⟨S₄.card, fun r hr0 hr2 => ?_⟩
  have hcard4 : Fintype.card (SkewIdx 4) = 6 := by decide
  obtain ⟨N, W, hN_le, hcov⟩ :=
    skew_cover_ball (n := 4) (by omega) (1 / 4) r (by norm_num) le_rfl hr0
  rw [hcard4] at hN_le
  let eS : S₄ ≃ Fin S₄.card := S₄.equivFin
  let Idx := Fin S₄.card × Fin N
  let eI : Idx ≃ Fin (S₄.card * N) := finProdFinEquiv
  let nets : Fin (S₄.card * N) → Matrix.orthogonalGroup (Fin 4) ℝ := fun m =>
    let p := eI.symm m
    (eS.symm p.1).1 * W p.2
  refine ⟨S₄.card * N, nets, ?_, ?_⟩
  · have hN_le' : (N : ℝ) ≤ (3 / r) ^ 6 := by
      have h1 : 10 * (1 / 4 : ℝ) / r + 1 ≤ 3 / r := by
        have : 1 ≤ 1 / (2 * r) := by rw [le_div_iff₀ (by positivity)]; linarith
        have heq : 10 * (1 / 4 : ℝ) / r + 1 = 5 / (2 * r) + 1 := by ring
        rw [heq]
        have heq2 : 3 / r = 5 / (2 * r) + 1 / (2 * r) := by ring
        linarith
      exact hN_le.trans (pow_le_pow_left₀ (by positivity) h1 6)
    push_cast
    exact mul_le_mul_of_nonneg_left hN_le' (Nat.cast_nonneg _)
  · intro Q
    have hmem : Q ∈ ⋃ Q₀ ∈ S₄, U Q₀ := hS₄ (Set.mem_univ Q)
    rcases Set.mem_iUnion₂.mp hmem with ⟨Q₀, hQ₀, hQ⟩
    have hball : Q₀⁻¹ * Q ∈ orthBall (n := 4) (1 / 4) :=
      le_of_lt (show frobSq _ < _ from hQ)
    have hcov_mem := hcov hball
    rcases Set.mem_iUnion.mp hcov_mem with ⟨k, Z, hZ, hZk⟩
    let i := eI (eS ⟨Q₀, hQ₀⟩, k)
    refine ⟨i, ?_⟩
    have hnet_eq : nets i = Q₀ * W k := by
      simp [nets, i, eI, Equiv.symm_apply_apply]
    rw [hnet_eq]
    have hZk' : W k * Z = Q₀⁻¹ * Q := hZk
    have hQZ : Q = Q₀ * W k * Z := by
      calc Q = Q₀ * (Q₀⁻¹ * Q) := by simp
        _ = Q₀ * (W k * Z) := by rw [hZk']
        _ = Q₀ * W k * Z := by rw [mul_assoc]
    have hdiff : (Q : Matrix (Fin 4) (Fin 4) ℝ) - ((Q₀ * W k : Matrix.orthogonalGroup (Fin 4) ℝ) :
        Matrix (Fin 4) (Fin 4) ℝ) =
        ((Q₀ * W k : Matrix.orthogonalGroup (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) *
        ((Z : Matrix (Fin 4) (Fin 4) ℝ) - 1) := by
      conv_lhs => rw [hQZ]
      rw [Matrix.mul_sub, Matrix.mul_one]
      rfl
    rw [hdiff, frobSq_mul_orthogonal_left (Q₀ * W k).prop]
    exact hZ

private def signBool (b : Bool) : ℝ := if b then 1 else -1

private lemma signBool_sq (b : Bool) : signBool b ^ 2 = 1 := by
  cases b <;> simp [signBool]

private def block4Mat (Q : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 =>
    if hi : i.val < 4 then
      if hj : j.val < 4 then Q ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else if _hj : j.val < 4 then 0 else 1

private def block4 (Q : Matrix.orthogonalGroup (Fin 4) ℝ) : Matrix.orthogonalGroup (Fin 5) ℝ :=
  ⟨block4Mat Q, by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, block4Mat, Matrix.of_apply]
    have hQ : (Q : Matrix (Fin 4) (Fin 4) ℝ) * (Q : Matrix (Fin 4) (Fin 4) ℝ)ᵀ = 1 :=
      (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp Q.prop
    rw [Fin.sum_univ_castSucc]
    have hk_lt : ∀ k : Fin 4, (k.castSucc : Fin 5).val < 4 := fun k => k.isLt
    have h4_lt : ¬ (Fin.last 4 : Fin 5).val < 4 := by decide
    by_cases hi : i.val < 4 <;> by_cases hj : j.val < 4
    · simp only [hi, hj, ↓reduceDIte, hk_lt, h4_lt, mul_zero, add_zero]
      have hQij := congr_fun (congr_fun hQ ⟨i.val, hi⟩) ⟨j.val, hj⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hQij
      have heq_sum : (∑ k : Fin 4, (Q : Matrix (Fin 4) (Fin 4) ℝ) ⟨i.val, hi⟩ ⟨k.castSucc.val, k.isLt⟩ *
          (Q : Matrix (Fin 4) (Fin 4) ℝ) ⟨j.val, hj⟩ ⟨k.castSucc.val, k.isLt⟩) =
          ∑ k : Fin 4, (Q : Matrix (Fin 4) (Fin 4) ℝ) ⟨i.val, hi⟩ k *
          (Q : Matrix (Fin 4) (Fin 4) ℝ) ⟨j.val, hj⟩ k := by
        refine Finset.sum_congr rfl fun k _ => by simp
      rw [heq_sum, hQij]
      by_cases hij : i = j
      · subst hij; simp
      · have hne : (⟨i.val, hi⟩ : Fin 4) ≠ ⟨j.val, hj⟩ := fun h =>
          hij (Fin.ext (congr_arg (Fin.val : Fin 4 → ℕ) h))
        simp [hij, hne]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp [hi, hj, hij]
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp [hi, hj, hij]
    · have hi4 : i = 4 := Fin.ext (by omega)
      have hj4 : j = 4 := Fin.ext (by omega)
      subst hi4; subst hj4
      simp⟩

private lemma frobSq_block4_sub (Q₁ Q₂ : Matrix.orthogonalGroup (Fin 4) ℝ) :
    frobSq ((block4 Q₁ : Matrix (Fin 5) (Fin 5) ℝ) - (block4 Q₂ : Matrix (Fin 5) (Fin 5) ℝ)) =
      frobSq ((Q₁ : Matrix (Fin 4) (Fin 4) ℝ) - (Q₂ : Matrix (Fin 4) (Fin 4) ℝ)) := by
  simp only [frobSq, Matrix.sub_apply, block4, block4Mat, Matrix.of_apply]
  rw [Fin.sum_univ_castSucc]
  have hrow4 : ∑ j : Fin 5,
      ((if hi : (Fin.last 4 : Fin 5).val < 4 then
          if hj : j.val < 4 then (Q₁ : Matrix (Fin 4) (Fin 4) ℝ) ⟨(Fin.last 4).val, hi⟩ ⟨j.val, hj⟩ else 0
        else if hj : j.val < 4 then 0 else 1) -
       (if hi : (Fin.last 4 : Fin 5).val < 4 then
          if hj : j.val < 4 then (Q₂ : Matrix (Fin 4) (Fin 4) ℝ) ⟨(Fin.last 4).val, hi⟩ ⟨j.val, hj⟩ else 0
        else if hj : j.val < 4 then 0 else 1)) ^ 2 = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp
  rw [hrow4, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp

private def signedPerm (i₀ : Fin 5) (b : Bool) : Matrix.orthogonalGroup (Fin 5) ℝ :=
  ⟨Matrix.of fun i j : Fin 5 =>
    (if i = 4 then signBool b else 1) * (if Equiv.swap i₀ 4 i = j then 1 else 0), by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply]
    have hterm : ∀ j : Fin 5,
        ((if i = 4 then signBool b else 1) * (if Equiv.swap i₀ 4 i = j then 1 else 0)) *
        ((if k = 4 then signBool b else 1) * (if Equiv.swap i₀ 4 k = j then 1 else 0)) =
        (if Equiv.swap i₀ 4 i = j then
          (if i = 4 then signBool b else 1) * (if k = 4 then signBool b else 1) *
          (if Equiv.swap i₀ 4 k = j then 1 else 0)
        else 0) := by
      intro j; split_ifs <;> ring
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases hik : i = k
    · subst hik; simp only [ite_true, mul_one]; split_ifs with hi
      · rw [← sq, signBool_sq]
      · norm_num
    · have hsw : Equiv.swap i₀ 4 k ≠ Equiv.swap i₀ 4 i :=
        (Equiv.swap i₀ 4).injective.ne (Ne.symm hik)
      simp [hik, hsw]⟩

private def signDiag (s : Fin 5 → Bool) : Matrix.orthogonalGroup (Fin 5) ℝ :=
  ⟨Matrix.diagonal (fun i => signBool (s i)), by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp [← sq, signBool_sq]
    · simp [h]⟩

private lemma rank4_approx_block4 {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 1000)
    (U V : Matrix.orthogonalGroup (Fin 5) ℝ)
    (hUV : OMA.S_mo_349719.f ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0] U V ≤ r ^ 2) :
    ∃ (i₀ : Fin 5) (bu : Bool) (s : Fin 5 → Bool) (Q : Matrix.orthogonalGroup (Fin 4) ℝ),
      frobSq ((V : Matrix (Fin 5) (Fin 5) ℝ) -
        (signDiag s : Matrix (Fin 5) (Fin 5) ℝ) * (U : Matrix (Fin 5) (Fin 5) ℝ)) ≤ 432 * r ^ 2 ∧
      frobSq (((signedPerm i₀ bu * U : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) -
        (block4 Q : Matrix (Fin 5) (Fin 5) ℝ)) ≤ 44200 * r ^ 2 := by
    let σ : Fin 5 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0]
    change OMA.S_mo_349719.f σ U V ≤ r ^ 2 at hUV
    let Um : Matrix (Fin 5) (Fin 5) ℝ := U
    let Vm : Matrix (Fin 5) (Fin 5) ℝ := V
    let M : Matrix (Fin 5) (Fin 5) ℝ := (2 : ℝ) • OMA.S_mo_349719.A σ U V
    let u₄ : Fin 5 → ℝ := fun i => Um i 4
    let v₄ : Fin 5 → ℝ := fun j => Vm j 4
    have hU_orth : Um * Umᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 5) ℝ).mp U.prop
    have hU_orth' : Umᵀ * Um = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 5) ℝ).mp U.prop
    have hV_orth : Vm * Vmᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 5) ℝ).mp V.prop
    have hV_orth' : Vmᵀ * Vm = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 5) ℝ).mp V.prop
    have hM_eq : ∀ i j : Fin 5, M i j = (Um * Vmᵀ) i j - u₄ i * v₄ j := by
      intro i j
      simp only [M, OMA.S_mo_349719.A, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.transpose_apply, u₄, v₄, σ]
      have hdiag : ∀ x : Fin 5, (∑ k : Fin 5, (U : Matrix (Fin 5) (Fin 5) ℝ) i k *
          (if k = x then (![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0] : Fin 5 → ℝ) k else 0)) =
          (U : Matrix (Fin 5) (Fin 5) ℝ) i x * (![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0] : Fin 5 → ℝ) x := by
        intro x
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_eq_single x (fun k _ hk => if_neg hk) (fun hx => absurd (Finset.mem_univ x) hx),
          if_pos rfl]
      simp_rw [hdiag, Fin.sum_univ_five]
      dsimp only [Um, Vm]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hu₄_norm : ∑ i : Fin 5, (u₄ i) ^ 2 = 1 := by
      have h := congr_fun (congr_fun hU_orth' 4) 4
      simpa [Matrix.mul_apply, Matrix.transpose_apply, u₄, sq] using h
    have hv₄_norm : ∑ j : Fin 5, (v₄ j) ^ 2 = 1 := by
      have h := congr_fun (congr_fun hV_orth' 4) 4
      simpa [Matrix.mul_apply, Matrix.transpose_apply, v₄, sq] using h
    have hM_mul_v₄ : ∀ i : Fin 5, ∑ j : Fin 5, M i j * v₄ j = 0 := by
      intro i
      simp_rw [hM_eq, sub_mul, Finset.sum_sub_distrib]
      have h1 : ∑ j : Fin 5, (Um * Vmᵀ) i j * v₄ j = u₄ i := by
        calc
          ∑ j : Fin 5, (Um * Vmᵀ) i j * Vm j 4
            = ∑ k : Fin 5, Um i k * ∑ j : Fin 5, Vmᵀ k j * Vm j 4 := by
              simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
                simp [Matrix.transpose_apply]; ring
          _ = ∑ k : Fin 5, Um i k * (Vmᵀ * Vm) k 4 := rfl
          _ = ∑ k : Fin 5, Um i k * (1 : Matrix (Fin 5) (Fin 5) ℝ) k 4 := by rw [hV_orth']
          _ = Um i 4 := by simp [Matrix.one_apply]
      have h2 : ∑ j : Fin 5, u₄ i * v₄ j * v₄ j = u₄ i := by
        have : ∑ j : Fin 5, u₄ i * v₄ j * v₄ j = u₄ i * ∑ j : Fin 5, (v₄ j) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [this, hv₄_norm, mul_one]
      linarith
    have hM_row_sq : ∀ i : Fin 5, ∑ j : Fin 5, (M i j) ^ 2 = 1 - (u₄ i) ^ 2 := by
      intro i
      have hrow_UV : ∑ j : Fin 5, ((Um * Vmᵀ) i j) ^ 2 = 1 := by
        have h := congr_fun (congr_fun (show (Um * Vmᵀ) * (Um * Vmᵀ)ᵀ = 1 by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
            ← Matrix.mul_assoc Vmᵀ Vm Umᵀ, hV_orth', Matrix.one_mul, hU_orth]) i) i
        calc
          ∑ j : Fin 5, ((Um * Vmᵀ) i j) ^ 2
            = ∑ j : Fin 5, (Um * Vmᵀ) i j * (Um * Vmᵀ)ᵀ j i := by
              refine Finset.sum_congr rfl fun j _ => by simp [Matrix.transpose_apply, sq]
          _ = ((Um * Vmᵀ) * (Um * Vmᵀ)ᵀ) i i := rfl
          _ = 1 := by simpa [Matrix.one_apply] using h
      have hdot : ∑ j : Fin 5, (Um * Vmᵀ) i j * v₄ j = u₄ i := by
        calc
          ∑ j : Fin 5, (Um * Vmᵀ) i j * v₄ j
            = ∑ k : Fin 5, Um i k * (Vmᵀ * Vm) k 4 := by
              simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, v₄]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by
                simp [Matrix.transpose_apply]; ring
          _ = Um i 4 := by rw [hV_orth']; simp [Matrix.one_apply]
      have hsum : ∑ j : Fin 5, (M i j) ^ 2 =
          (∑ j : Fin 5, ((Um * Vmᵀ) i j) ^ 2) - 2 * u₄ i * (∑ j : Fin 5, (Um * Vmᵀ) i j * v₄ j) +
          (u₄ i) ^ 2 * (∑ j : Fin 5, (v₄ j) ^ 2) := by
        simp_rw [hM_eq, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun j _ => by ring
        · refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrow_UV, hdot, hv₄_norm] at hsum
      linarith
    have hM_col_sq : ∀ j : Fin 5, ∑ i : Fin 5, (M i j) ^ 2 = 1 - (v₄ j) ^ 2 := by
      intro j
      have hcol_UV : ∑ i : Fin 5, ((Um * Vmᵀ) i j) ^ 2 = 1 := by
        have h := congr_fun (congr_fun (show (Um * Vmᵀ)ᵀ * (Um * Vmᵀ) = 1 by
          rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
            ← Matrix.mul_assoc Umᵀ Um Vmᵀ, hU_orth', Matrix.one_mul, hV_orth]) j) j
        calc
          ∑ i : Fin 5, ((Um * Vmᵀ) i j) ^ 2
            = ∑ i : Fin 5, (Um * Vmᵀ)ᵀ j i * (Um * Vmᵀ) i j := by
              refine Finset.sum_congr rfl fun i _ => by simp [Matrix.transpose_apply, sq]
          _ = ((Um * Vmᵀ)ᵀ * (Um * Vmᵀ)) j j := rfl
          _ = 1 := by simpa [Matrix.one_apply] using h
      have hdot : ∑ i : Fin 5, (Um * Vmᵀ) i j * u₄ i = v₄ j := by
        calc
          ∑ i : Fin 5, (Um * Vmᵀ) i j * u₄ i
            = ∑ k : Fin 5, (Umᵀ * Um) 4 k * Vmᵀ k j := by
              simp only [Matrix.mul_apply, Finset.sum_mul, u₄]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
                simp [Matrix.transpose_apply]; ring
          _ = Vm j 4 := by rw [hU_orth']; simp [Matrix.one_apply, Matrix.transpose_apply]
      have hsum : ∑ i : Fin 5, (M i j) ^ 2 =
          (∑ i : Fin 5, ((Um * Vmᵀ) i j) ^ 2) - 2 * v₄ j * (∑ i : Fin 5, (Um * Vmᵀ) i j * u₄ i) +
          (v₄ j) ^ 2 * (∑ i : Fin 5, (u₄ i) ^ 2) := by
        simp_rw [hM_eq, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; congr 1
        · refine Finset.sum_congr rfl fun i _ => by ring
        · refine Finset.sum_congr rfl fun i _ => by ring
      rw [hcol_UV, hdot, hu₄_norm] at hsum
      linarith
    have hoff_M : offDiagSq M ≤ 4 * r ^ 2 := by
      have heq : offDiagSq M = 4 * OMA.S_mo_349719.f σ U V := by
        simp only [offDiagSq, OMA.S_mo_349719.f, M, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      linarith
    have hfrob_M : frobSq M = 4 := by
      simp only [frobSq, hM_row_sq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul, mul_one, hu₄_norm]
      norm_num
    have hdiag_M_sum : 4 - 4 * r ^ 2 ≤ ∑ i : Fin 5, (M i i) ^ 2 := by
      have := frobSq_eq_diag_add_offDiagSq M
      linarith
    have hi₀_ex : ∃ i₀ : Fin 5, 1 / 5 ≤ (v₄ i₀) ^ 2 := by
      by_contra h
      push Not at h
      have hlt : ∑ j : Fin 5, (v₄ j) ^ 2 < ∑ _j : Fin 5, (1 / 5 : ℝ) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => h j
      rw [hv₄_norm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hlt
      norm_num at hlt
    obtain ⟨i₀, hi₀⟩ := hi₀_ex
    have hMi₀ : (M i₀ i₀) ^ 2 ≤ 20 * r ^ 2 := by
      have hrow_zero : M i₀ i₀ * v₄ i₀ = - ∑ j ∈ Finset.univ.erase i₀, M i₀ j * v₄ j := by
        have h := hM_mul_v₄ i₀
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)] at h
        linarith
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.erase i₀)
        (fun j => M i₀ j) (fun j => v₄ j)
      have hsq : (M i₀ i₀) ^ 2 * (v₄ i₀) ^ 2 ≤
          (∑ j ∈ Finset.univ.erase i₀, (M i₀ j) ^ 2) * (∑ j ∈ Finset.univ.erase i₀, (v₄ j) ^ 2) := by
        calc
          (M i₀ i₀) ^ 2 * (v₄ i₀) ^ 2 = (M i₀ i₀ * v₄ i₀) ^ 2 := by ring
          _ = (∑ j ∈ Finset.univ.erase i₀, M i₀ j * v₄ j) ^ 2 := by rw [hrow_zero, neg_sq]
          _ ≤ _ := hcs
      have h1 : ∑ j ∈ Finset.univ.erase i₀, (M i₀ j) ^ 2 ≤ 4 * r ^ 2 := by
        have hle1 : ∑ j ∈ Finset.univ.erase i₀, (M i₀ j) ^ 2 =
            ∑ j : Fin 5, if i₀ ≠ j then (M i₀ j) ^ 2 else 0 := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext j; simp [ne_comm]) fun j _ => rfl
        have hle2 := Finset.single_le_sum (f := fun i : Fin 5 =>
            ∑ j : Fin 5, if i ≠ j then (M i j) ^ 2 else 0)
          (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> positivity)
          (Finset.mem_univ i₀)
        change _ ≤ offDiagSq M at hle2
        linarith
      have h2 : ∑ j ∈ Finset.univ.erase i₀, (v₄ j) ^ 2 ≤ 1 := by
        calc ∑ j ∈ Finset.univ.erase i₀, (v₄ j) ^ 2 ≤ ∑ j : Fin 5, (v₄ j) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => sq_nonneg _
          _ = 1 := hv₄_norm
      have h3 : (M i₀ i₀) ^ 2 * (v₄ i₀) ^ 2 ≤ 4 * r ^ 2 := by
        calc (M i₀ i₀) ^ 2 * (v₄ i₀) ^ 2
            ≤ (∑ j ∈ Finset.univ.erase i₀, (M i₀ j) ^ 2) * (∑ j ∈ Finset.univ.erase i₀, (v₄ j) ^ 2) := hsq
          _ ≤ (4 * r ^ 2) * 1 := mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          _ = 4 * r ^ 2 := mul_one _
      nlinarith [sq_nonneg (M i₀ i₀)]
    have hM_diag_le_u : ∀ i : Fin 5, (M i i) ^ 2 ≤ 1 - (u₄ i) ^ 2 := by
      intro i
      rw [← hM_row_sq i]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (M i j)) (Finset.mem_univ i)
    have hM_diag_le_v : ∀ j : Fin 5, (M j j) ^ 2 ≤ 1 - (v₄ j) ^ 2 := by
      intro j
      rw [← hM_col_sq j]
      exact Finset.single_le_sum (fun i _ => sq_nonneg (M i j)) (Finset.mem_univ j)
    have hu₄_off : ∑ i ∈ Finset.univ.erase i₀, (u₄ i) ^ 2 ≤ 24 * r ^ 2 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun i => (M i i) ^ 2) (Finset.mem_univ i₀)
      have hsum_erase : ∑ i ∈ Finset.univ.erase i₀, (M i i) ^ 2 ≤
          4 - ∑ i ∈ Finset.univ.erase i₀, (u₄ i) ^ 2 := by
        calc
          ∑ i ∈ Finset.univ.erase i₀, (M i i) ^ 2
            ≤ ∑ i ∈ Finset.univ.erase i₀, (1 - (u₄ i) ^ 2) :=
              Finset.sum_le_sum fun i _ => hM_diag_le_u i
          _ = (Finset.univ.erase i₀).card - ∑ i ∈ Finset.univ.erase i₀, (u₄ i) ^ 2 := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = 4 - ∑ i ∈ Finset.univ.erase i₀, (u₄ i) ^ 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; norm_num
      linarith
    have hv₄_off : ∑ j ∈ Finset.univ.erase i₀, (v₄ j) ^ 2 ≤ 24 * r ^ 2 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j => (M j j) ^ 2) (Finset.mem_univ i₀)
      have hsum_erase : ∑ j ∈ Finset.univ.erase i₀, (M j j) ^ 2 ≤
          4 - ∑ j ∈ Finset.univ.erase i₀, (v₄ j) ^ 2 := by
        calc
          ∑ j ∈ Finset.univ.erase i₀, (M j j) ^ 2
            ≤ ∑ j ∈ Finset.univ.erase i₀, (1 - (v₄ j) ^ 2) :=
              Finset.sum_le_sum fun j _ => hM_diag_le_v j
          _ = (Finset.univ.erase i₀).card - ∑ j ∈ Finset.univ.erase i₀, (v₄ j) ^ 2 := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          _ = 4 - ∑ j ∈ Finset.univ.erase i₀, (v₄ j) ^ 2 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin]; norm_num
      linarith
    let bu : Bool := decide (0 ≤ u₄ i₀)
    let bv : Bool := decide (0 ≤ v₄ i₀)
    let eu : Fin 5 → ℝ := fun i => if i = i₀ then signBool bu else 0
    let ev : Fin 5 → ℝ := fun j => if j = i₀ then signBool bv else 0
    have heu_dist : ∑ i : Fin 5, (u₄ i - eu i) ^ 2 ≤ 48 * r ^ 2 := by
      have h1 : (u₄ i₀) ^ 2 = 1 - ∑ i ∈ Finset.univ.erase i₀, (u₄ i) ^ 2 := by
        rw [← hu₄_norm, ← Finset.add_sum_erase Finset.univ (fun i => (u₄ i) ^ 2) (Finset.mem_univ i₀)]
        ring
      have h2 : |u₄ i₀| ≤ 1 := by
        rw [← sq_le_one_iff₀ (abs_nonneg _), sq_abs]
        nlinarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ.erase i₀) => sq_nonneg (u₄ i))]
      have h3 : signBool bu * u₄ i₀ = |u₄ i₀| := by
        by_cases h : 0 ≤ u₄ i₀
        · simp [bu, signBool, h, abs_of_nonneg h]
        · simp [bu, signBool, h, abs_of_neg (lt_of_not_ge h)]
      have ha : ∑ i : Fin 5, u₄ i * eu i = signBool bu * u₄ i₀ := by
        have : ∀ i : Fin 5, u₄ i * eu i = if i = i₀ then signBool bu * u₄ i₀ else 0 := by
          intro i; by_cases h : i = i₀ <;> simp [eu, h, mul_comm]
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hb : ∑ i : Fin 5, (eu i) ^ 2 = 1 := by
        have : ∀ i : Fin 5, (eu i) ^ 2 = if i = i₀ then 1 else 0 := by
          intro i; by_cases h : i = i₀ <;> simp [eu, h, signBool_sq]
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hsum : ∑ i : Fin 5, (u₄ i - eu i) ^ 2 = 2 - 2 * |u₄ i₀| := by
        calc
          ∑ i : Fin 5, (u₄ i - eu i) ^ 2
            = (∑ i : Fin 5, (u₄ i) ^ 2) - 2 * (∑ i : Fin 5, u₄ i * eu i) + ∑ i : Fin 5, (eu i) ^ 2 := by
              simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1; congr 1
              refine Finset.sum_congr rfl fun i _ => by ring
          _ = 1 - 2 * (signBool bu * u₄ i₀) + 1 := by rw [hu₄_norm, ha, hb]
          _ = 2 - 2 * |u₄ i₀| := by rw [h3]; ring
      have h4 : 1 - |u₄ i₀| ≤ 1 - (u₄ i₀) ^ 2 := by
        nlinarith [abs_nonneg (u₄ i₀), sq_abs (u₄ i₀)]
      linarith
    have hev_dist : ∑ j : Fin 5, (v₄ j - ev j) ^ 2 ≤ 48 * r ^ 2 := by
      have h1 : (v₄ i₀) ^ 2 = 1 - ∑ j ∈ Finset.univ.erase i₀, (v₄ j) ^ 2 := by
        rw [← hv₄_norm, ← Finset.add_sum_erase Finset.univ (fun j => (v₄ j) ^ 2) (Finset.mem_univ i₀)]
        ring
      have h2 : |v₄ i₀| ≤ 1 := by
        rw [← sq_le_one_iff₀ (abs_nonneg _), sq_abs]
        nlinarith [Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ.erase i₀) => sq_nonneg (v₄ j))]
      have h3 : signBool bv * v₄ i₀ = |v₄ i₀| := by
        by_cases h : 0 ≤ v₄ i₀
        · simp [bv, signBool, h, abs_of_nonneg h]
        · simp [bv, signBool, h, abs_of_neg (lt_of_not_ge h)]
      have ha : ∑ j : Fin 5, v₄ j * ev j = signBool bv * v₄ i₀ := by
        have : ∀ j : Fin 5, v₄ j * ev j = if j = i₀ then signBool bv * v₄ i₀ else 0 := by
          intro j; by_cases h : j = i₀ <;> simp [ev, h, mul_comm]
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hb : ∑ j : Fin 5, (ev j) ^ 2 = 1 := by
        have : ∀ j : Fin 5, (ev j) ^ 2 = if j = i₀ then 1 else 0 := by
          intro j; by_cases h : j = i₀ <;> simp [ev, h, signBool_sq]
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hsum : ∑ j : Fin 5, (v₄ j - ev j) ^ 2 = 2 - 2 * |v₄ i₀| := by
        calc
          ∑ j : Fin 5, (v₄ j - ev j) ^ 2
            = (∑ j : Fin 5, (v₄ j) ^ 2) - 2 * (∑ j : Fin 5, v₄ j * ev j) + ∑ j : Fin 5, (ev j) ^ 2 := by
              simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1; congr 1
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = 1 - 2 * (signBool bv * v₄ i₀) + 1 := by rw [hv₄_norm, ha, hb]
          _ = 2 - 2 * |v₄ i₀| := by rw [h3]; ring
      have h4 : 1 - |v₄ i₀| ≤ 1 - (v₄ i₀) ^ 2 := by
        nlinarith [abs_nonneg (v₄ i₀), sq_abs (v₄ i₀)]
      linarith
    let s : Fin 5 → Bool := fun i => if i = i₀ then (bu == bv) else decide (0 ≤ M i i)
    have hs_val : signBool (s i₀) = signBool bu * signBool bv := by
      simp only [s, ↓reduceIte]
      cases bu <;> cases bv <;> simp [signBool]
    have hs_other : ∀ i : Fin 5, i ≠ i₀ → signBool (s i) * M i i = |M i i| := by
      intro i hi
      simp only [s, hi, ↓reduceIte]
      by_cases h : 0 ≤ M i i
      · simp [signBool, h, abs_of_nonneg h]
      · simp [signBool, h, abs_of_neg (lt_of_not_ge h)]
    let s₀ : Fin 5 → ℝ := fun i => if i = i₀ then 0 else signBool (s i)
    have hM_s₀ : frobSq (M - Matrix.diagonal s₀) ≤ 48 * r ^ 2 := by
      have hdiag_diff : ∑ i : Fin 5, (M i i - s₀ i) ^ 2 ≤ 44 * r ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hi₀_term : (M i₀ i₀ - s₀ i₀) ^ 2 ≤ 20 * r ^ 2 := by
          simp only [s₀, ↓reduceIte, sub_zero]; exact hMi₀
        have hother_sum : ∑ i ∈ Finset.univ.erase i₀, (M i i - s₀ i) ^ 2 ≤ 24 * r ^ 2 := by
          have hterm : ∀ i ∈ Finset.univ.erase i₀, (M i i - s₀ i) ^ 2 ≤ 1 - (M i i) ^ 2 := by
            intro i hi
            have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
            have h1 : (M i i) ^ 2 ≤ 1 := by
              have := hM_diag_le_u i
              linarith [sq_nonneg (u₄ i)]
            have h2 : |M i i| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq' (by simpa using h1) zero_le_one)
            have hs₀_sq : (s₀ i) ^ 2 = 1 := by simp [s₀, hne, signBool_sq]
            have hs₀_mul : s₀ i * M i i = |M i i| := by
              simp only [s₀, hne, ↓reduceIte]; exact hs_other i hne
            have hsq : (M i i - s₀ i) ^ 2 = (1 - |M i i|) ^ 2 := by
              calc
                (M i i - s₀ i) ^ 2 = (s₀ i) ^ 2 - 2 * (s₀ i * M i i) + (M i i) ^ 2 := by ring
                _ = 1 - 2 * |M i i| + |M i i| ^ 2 := by rw [hs₀_sq, hs₀_mul, sq_abs]
                _ = (1 - |M i i|) ^ 2 := by ring
            rw [hsq]
            nlinarith [abs_nonneg (M i i), sq_abs (M i i)]
          calc
            ∑ i ∈ Finset.univ.erase i₀, (M i i - s₀ i) ^ 2
              ≤ ∑ i ∈ Finset.univ.erase i₀, (1 - (M i i) ^ 2) := Finset.sum_le_sum hterm
            _ = 4 - ∑ i ∈ Finset.univ.erase i₀, (M i i) ^ 2 := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
                  Finset.card_fin, nsmul_eq_mul]; norm_num
            _ ≤ 24 * r ^ 2 := by
                have := Finset.add_sum_erase Finset.univ (fun i => (M i i) ^ 2) (Finset.mem_univ i₀)
                linarith
        linarith
      have hsplit : frobSq (M - Matrix.diagonal s₀) =
          (∑ i : Fin 5, (M i i - s₀ i) ^ 2) + offDiagSq M := by
        rw [frobSq_eq_diag_add_offDiagSq]
        have hd : (∑ i : Fin 5, ((M - Matrix.diagonal s₀) i i) ^ 2) =
            ∑ i : Fin 5, (M i i - s₀ i) ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [Matrix.sub_apply]
        have ho : offDiagSq (M - Matrix.diagonal s₀) = offDiagSq M := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : i = j <;> simp [hij, Matrix.sub_apply]
        rw [hd, ho]
      linarith
    let S : Matrix.orthogonalGroup (Fin 5) ℝ := signDiag s
    have hUV_S : frobSq (Um * Vmᵀ - (S : Matrix (Fin 5) (Fin 5) ℝ)) ≤ 432 * r ^ 2 := by
      let A1 := M - Matrix.diagonal s₀
      let A2 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j => (u₄ i - eu i) * v₄ j
      let A3 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun i j => eu i * (v₄ j - ev j)
      have hdecomp : Um * Vmᵀ - (S : Matrix (Fin 5) (Fin 5) ℝ) = A1 + A2 + A3 := by
        ext i j
        simp only [A1, A2, A3, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply,
          Matrix.of_apply, S, signDiag, hM_eq i j]
        by_cases hij : i = j
        · subst hij
          by_cases hii₀ : i = i₀
          · subst hii₀
            simp only [s₀, ↓reduceIte, sub_zero, eu, ev, hs_val]
            ring
          · simp only [s₀, hii₀, ↓reduceIte, eu, ev]
            ring
        · simp only [s₀, hij, ↓reduceIte, eu, ev]
          by_cases hi : i = i₀ <;> by_cases hj : j = i₀
          · exact absurd (hi.trans hj.symm) hij
          · simp [hi, hj]; ring
          · simp [hi, hj]
          · simp [hi, hj]
      have hA2 : frobSq A2 ≤ 48 * r ^ 2 := by
        simp only [frobSq, A2, Matrix.of_apply, mul_pow, ← Finset.mul_sum, hv₄_norm, mul_one]
        exact heu_dist
      have hA3 : frobSq A3 ≤ 48 * r ^ 2 := by
        simp only [frobSq, A3, Matrix.of_apply, mul_pow, ← Finset.mul_sum]
        have hsum_eu : ∑ i : Fin 5, (eu i) ^ 2 = 1 := by
          have : ∀ i : Fin 5, (eu i) ^ 2 = if i = i₀ then 1 else 0 := by
            intro i; by_cases h : i = i₀ <;> simp [eu, h, signBool_sq]
          simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        rw [← Finset.sum_mul, hsum_eu, one_mul]
        exact hev_dist
      rw [hdecomp]
      exact (frobSq_add₃_le A1 A2 A3).trans (by linarith)
    have hV_SU : frobSq (Vm - (S : Matrix (Fin 5) (Fin 5) ℝ) * Um) ≤ 432 * r ^ 2 := by
      have hSS : (S : Matrix (Fin 5) (Fin 5) ℝ) * (S : Matrix (Fin 5) (Fin 5) ℝ) = 1 := by
        ext i j
        simp only [S, signDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
        by_cases h : i = j
        · subst h; simp [← sq, signBool_sq]
        · simp [h]
      have heq : Vm - (S : Matrix (Fin 5) (Fin 5) ℝ) * Um =
          -((S : Matrix (Fin 5) (Fin 5) ℝ) * (Um * Vmᵀ - (S : Matrix (Fin 5) (Fin 5) ℝ)) * Vm) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc (S : Matrix (Fin 5) (Fin 5) ℝ) (Um * Vmᵀ) Vm,
          Matrix.mul_assoc Um Vmᵀ Vm, hV_orth', Matrix.mul_one,
          hSS, Matrix.one_mul, neg_sub]
      rw [heq, frobSq_neg, frobSq_mul_orthogonal_right V.prop, frobSq_mul_orthogonal_left S.prop]
      exact hUV_S
    let P := signedPerm i₀ bu
    let W : Matrix.orthogonalGroup (Fin 5) ℝ := P * U
    let Wm : Matrix (Fin 5) (Fin 5) ℝ := W
    have hW4_col : ∀ i : Fin 5, Wm i 4 = (if i = 4 then signBool bu else 1) * u₄ (Equiv.swap i₀ 4 i) := by
      intro i
      dsimp only [Wm, W, P, signedPerm, Um, u₄]
      rw [Matrix.UnitaryGroup.mul_val, Matrix.mul_apply]
      simp only [Matrix.of_apply]
      have hterm : ∀ j : Fin 5,
          ((if i = 4 then signBool bu else 1) * (if Equiv.swap i₀ 4 i = j then 1 else 0)) * (U : Matrix (Fin 5) (Fin 5) ℝ) j 4 =
          if Equiv.swap i₀ 4 i = j then (if i = 4 then signBool bu else 1) * (U : Matrix (Fin 5) (Fin 5) ℝ) j 4 else 0 := by
        intro j; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hW4_col_sum : ∑ i : Fin 4, (Wm i.castSucc 4) ^ 2 ≤ 24 * r ^ 2 := by
      have hsub : ∑ i : Fin 4, (Wm i.castSucc 4) ^ 2 = ∑ j ∈ Finset.univ.erase i₀, (u₄ j) ^ 2 := by
        have hinj : ∀ a : Fin 4, Equiv.swap i₀ 4 a.castSucc ∈ Finset.univ.erase i₀ := by
          intro a
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro heq
          have : a.castSucc = 4 := by
            have := congr_arg (Equiv.swap i₀ 4) heq
            simpa using this
          exact Fin.castSucc_lt_last a |>.ne this
        have hterm : ∀ a : Fin 4, (Wm a.castSucc 4) ^ 2 = (u₄ (Equiv.swap i₀ 4 a.castSucc)) ^ 2 := by
          intro a
          rw [hW4_col]
          have hne4 : a.castSucc ≠ 4 := (Fin.castSucc_lt_last a).ne
          simp [hne4]
        simp_rw [hterm]
        refine Finset.sum_bij (fun a _ => Equiv.swap i₀ 4 a.castSucc) (fun a _ => hinj a) ?_ ?_ (fun _ _ => rfl)
        · intro a b _ _ hab
          exact Fin.castSucc_injective 4 ((Equiv.swap i₀ 4).injective hab)
        · intro j hj
          have hj_ne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
          have hsw_ne : Equiv.swap i₀ 4 j ≠ 4 := by
            intro h
            have := congr_arg (Equiv.swap i₀ 4) h
            simp only [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
            exact hj_ne this
          have hlt : (Equiv.swap i₀ 4 j).val < 4 := by
            have := (Equiv.swap i₀ 4 j).isLt
            have hval : (Equiv.swap i₀ 4 j).val ≠ 4 := fun hv => hsw_ne (Fin.ext hv)
            omega
          refine ⟨⟨(Equiv.swap i₀ 4 j).val, hlt⟩, Finset.mem_univ _, ?_⟩
          simp [Fin.castSucc_mk]
      rw [hsub]
      exact hu₄_off
    have hW_44_sq : 1 - 24 * r ^ 2 ≤ (Wm 4 4) ^ 2 := by
      have h4 : Wm 4 4 = signBool bu * u₄ i₀ := by rw [hW4_col]; simp
      rw [h4, mul_pow, signBool_sq, one_mul]
      rw [← hu₄_norm, ← Finset.add_sum_erase Finset.univ (fun i => (u₄ i) ^ 2) (Finset.mem_univ i₀)]
      linarith
    have hW_44_ge : 1 - 24 * r ^ 2 ≤ Wm 4 4 := by
      have h4 : Wm 4 4 = |u₄ i₀| := by
        rw [hW4_col]; simp only [↓reduceIte, Equiv.swap_apply_right]
        by_cases h : 0 ≤ u₄ i₀
        · simp [bu, signBool, h, abs_of_nonneg h]
        · simp [bu, signBool, h, abs_of_neg (lt_of_not_ge h)]
      have hbd : |u₄ i₀| ≤ 1 := by
        rw [← sq_le_one_iff₀ (abs_nonneg _), sq_abs, ← hu₄_norm]
        exact Finset.single_le_sum (fun i _ => sq_nonneg (u₄ i)) (Finset.mem_univ i₀)
      have hsq1 : 1 - 24 * r ^ 2 ≤ |u₄ i₀| ^ 2 := by
        rw [sq_abs, ← hu₄_norm, ← Finset.add_sum_erase Finset.univ (fun i => (u₄ i) ^ 2) (Finset.mem_univ i₀)]
        linarith only [hu₄_off]
      have hdiff : 0 ≤ |u₄ i₀| * (1 - |u₄ i₀|) := mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hbd)
      have hle1 : 1 - |u₄ i₀| ≤ 1 - |u₄ i₀| ^ 2 := by linarith only [hdiff]
      have hle2 : 1 - 24 * r ^ 2 ≤ |u₄ i₀| := by linarith only [hsq1, hle1]
      rwa [h4]
    have hW_orth : Wm * Wmᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 5) ℝ).mp W.prop
    have hW4_row_sum : ∑ j : Fin 4, (Wm 4 j.castSucc) ^ 2 ≤ 24 * r ^ 2 := by
      have hrow := congr_fun (congr_fun hW_orth 4) 4
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true] at hrow
      rw [Fin.sum_univ_castSucc] at hrow
      change (∑ j : Fin 4, Wm 4 j.castSucc * Wm 4 j.castSucc) + Wm 4 4 * Wm 4 4 = 1 at hrow
      simp_rw [← sq] at hrow
      linarith only [hrow, hW_44_sq]
    let W₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b : Fin 4 => Wm a.castSucc b.castSucc
    have hW₀_row_le : ∀ a : Fin 4, ∑ b : Fin 4, (W₀ a b) ^ 2 ≤ 1 := by
      intro a
      have hrow := congr_fun (congr_fun hW_orth a.castSucc) a.castSucc
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true] at hrow
      rw [Fin.sum_univ_castSucc] at hrow
      change (∑ b : Fin 4, Wm a.castSucc b.castSucc * Wm a.castSucc b.castSucc) +
        Wm a.castSucc 4 * Wm a.castSucc 4 = 1 at hrow
      simp_rw [← sq] at hrow
      have hle : ∑ b : Fin 4, (W₀ a b) ^ 2 = ∑ b : Fin 4, (Wm a.castSucc b.castSucc) ^ 2 := by
        simp [W₀]
      linarith only [hrow, hle, sq_nonneg (Wm a.castSucc 4)]
    have hW₀_diag : ∀ a : Fin 4, 1 - 24 * r ^ 2 ≤ ∑ b : Fin 4, (W₀ a b) ^ 2 := by
      intro a
      have hrow := congr_fun (congr_fun hW_orth a.castSucc) a.castSucc
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true] at hrow
      rw [Fin.sum_univ_castSucc] at hrow
      change (∑ b : Fin 4, Wm a.castSucc b.castSucc * Wm a.castSucc b.castSucc) +
        Wm a.castSucc 4 * Wm a.castSucc 4 = 1 at hrow
      simp_rw [← sq] at hrow
      have hle : ∑ b : Fin 4, (W₀ a b) ^ 2 = ∑ b : Fin 4, (Wm a.castSucc b.castSucc) ^ 2 := by
        simp [W₀]
      have hcol_le := Finset.single_le_sum (fun x _ => sq_nonneg (Wm x.castSucc 4)) (Finset.mem_univ a)
      linarith only [hrow, hle, hcol_le, hW4_col_sum]
    have hW₀_off : ∀ a b : Fin 4, a ≠ b → |∑ c : Fin 4, W₀ a c * W₀ b c| ≤ 24 * r ^ 2 := by
      intro a b hab
      have hne5 : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_injective 4 h)
      have hrow := congr_fun (congr_fun hW_orth a.castSucc) b.castSucc
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hne5, ↓reduceIte] at hrow
      rw [Fin.sum_univ_castSucc] at hrow
      change (∑ c : Fin 4, Wm a.castSucc c.castSucc * Wm b.castSucc c.castSucc) +
        Wm a.castSucc 4 * Wm b.castSucc 4 = 0 at hrow
      have hsum : ∑ c : Fin 4, W₀ a c * W₀ b c = -(Wm a.castSucc 4 * Wm b.castSucc 4) := by
        simp only [W₀, Matrix.of_apply]
        linarith only [hrow]
      rw [hsum, abs_neg, abs_mul]
      have ha_le : (Wm a.castSucc 4) ^ 2 ≤ 24 * r ^ 2 :=
        (Finset.single_le_sum (fun x _ => sq_nonneg (Wm x.castSucc 4)) (Finset.mem_univ a)).trans hW4_col_sum
      have hb_le : (Wm b.castSucc 4) ^ 2 ≤ 24 * r ^ 2 :=
        (Finset.single_le_sum (fun x _ => sq_nonneg (Wm x.castSucc 4)) (Finset.mem_univ b)).trans hW4_col_sum
      have hprod_sq : (|Wm a.castSucc 4| * |Wm b.castSucc 4|) ^ 2 ≤ (24 * r ^ 2) ^ 2 := by
        rw [mul_pow, sq_abs, sq_abs, sq (24 * r ^ 2)]
        exact mul_le_mul ha_le hb_le (sq_nonneg _) (by positivity)
      exact (abs_le_of_sq_le_sq' hprod_sq (by positivity)).2
    obtain ⟨Q, hQ_dist⟩ := gramSchmidt_approx_O4 hr0 hr1 hW₀_diag hW₀_row_le hW₀_off
    have hW_block : frobSq (Wm - (block4 Q : Matrix (Fin 5) (Fin 5) ℝ)) ≤ 44200 * r ^ 2 := by
      have hsplit : frobSq (Wm - (block4 Q : Matrix (Fin 5) (Fin 5) ℝ)) =
          frobSq (W₀ - (Q : Matrix (Fin 4) (Fin 4) ℝ)) +
          (∑ i : Fin 4, (Wm i.castSucc 4) ^ 2) +
          (∑ j : Fin 4, (Wm 4 j.castSucc) ^ 2) +
          (Wm 4 4 - 1) ^ 2 := by
        simp only [frobSq, Matrix.sub_apply, block4, block4Mat, Matrix.of_apply, W₀]
        rw [Fin.sum_univ_castSucc]
        have hlast : ∑ j : Fin 5,
            (Wm (Fin.last 4) j - if hi : (Fin.last 4 : Fin 5).val < 4 then
              if hj : j.val < 4 then (Q : Matrix (Fin 4) (Fin 4) ℝ) ⟨(Fin.last 4).val, hi⟩ ⟨j.val, hj⟩ else 0
            else if hj : j.val < 4 then 0 else 1) ^ 2 =
            (∑ j : Fin 4, (Wm 4 j.castSucc) ^ 2) + (Wm 4 4 - 1) ^ 2 := by
          rw [Fin.sum_univ_castSucc]
          simp
        have htop : (∑ i : Fin 4, ∑ j : Fin 5,
            (Wm i.castSucc j - if hi : i.castSucc.val < 4 then
              if hj : j.val < 4 then (Q : Matrix (Fin 4) (Fin 4) ℝ) ⟨i.castSucc.val, hi⟩ ⟨j.val, hj⟩ else 0
            else if hj : j.val < 4 then 0 else 1) ^ 2) =
            (∑ i : Fin 4, ∑ j : Fin 4, (Wm i.castSucc j.castSucc - (Q : Matrix (Fin 4) (Fin 4) ℝ) i j) ^ 2) +
            ∑ i : Fin 4, (Wm i.castSucc 4) ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Fin.sum_univ_castSucc]
          simp
        rw [hlast, htop]
        ring
      have hW_44_le : Wm 4 4 ≤ 1 := by
        have hsq : (Wm 4 4) ^ 2 ≤ 1 := by
          have hrow := congr_fun (congr_fun hW_orth 4) 4
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, ite_true] at hrow
          rw [Fin.sum_univ_castSucc] at hrow
          change (∑ j : Fin 4, Wm 4 j.castSucc * Wm 4 j.castSucc) + Wm 4 4 * Wm 4 4 = 1 at hrow
          simp_rw [← sq] at hrow
          nlinarith only [hrow, Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => sq_nonneg (Wm 4 j.castSucc))]
        exact (abs_le_of_sq_le_sq' (by linarith only [hsq] : (Wm 4 4) ^ 2 ≤ 1 ^ 2) zero_le_one).2
      have h44_diff : (Wm 4 4 - 1) ^ 2 ≤ 24 * r ^ 2 := by
        have h1 : 0 ≤ 1 - Wm 4 4 := by linarith only [hW_44_le]
        have h2 : 1 - Wm 4 4 ≤ 24 * r ^ 2 := by linarith only [hW_44_ge]
        have h3 : (Wm 4 4 - 1) ^ 2 = (1 - Wm 4 4) ^ 2 := by ring
        have hr_sq : (24 * r ^ 2) ^ 2 ≤ 24 * r ^ 2 := by
          have : 0 ≤ r ^ 2 := sq_nonneg r
          have : 24 * r ^ 2 ≤ 1 := by nlinarith only [hr0, hr1]
          nlinarith only [‹0 ≤ r ^ 2›, ‹24 * r ^ 2 ≤ 1›]
        have hsq_le : (1 - Wm 4 4) ^ 2 ≤ (24 * r ^ 2) ^ 2 := by nlinarith only [h1, h2]
        linarith only [h3, hsq_le, hr_sq]
      have hQ' : frobSq (W₀ - (Q : Matrix (Fin 4) (Fin 4) ℝ)) ≤ 44100 * r ^ 2 := by
        rw [← frobSq_neg, neg_sub]
        exact hQ_dist
      linarith only [hsplit, hQ', hW4_col_sum, hW4_row_sum, h44_diff, sq_nonneg r]
    exact ⟨i₀, bu, s, Q, hV_SU, hW_block⟩

private lemma rank4_cover_O5 (μ : Measure (Matrix.orthogonalGroup (Fin 5) ℝ))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    ∃ L : ℕ, ∀ r : ℝ, 0 < r → r ≤ 1 / 1000 →
      ((μ.prod μ) {p | OMA.S_mo_349719.f ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0] p.1 p.2 ≤ r ^ 2}).toReal ≤
        320 * (L : ℝ) * (3 / r) ^ 6 * (μ (orthBall (n := 5) (423 * r))).toReal ^ 2 := by
  obtain ⟨L, hO4⟩ := O4_cover_net
  refine ⟨L, fun r hr0 hr1 => ?_⟩
  obtain ⟨M₄, nets, hM₄_le, hO4_cov⟩ := hO4 r hr0 (by linarith)
  let σ : Fin 5 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0]
  let Par := Fin 5 × Bool × (Fin 5 → Bool) × Fin M₄
  let centerU : Par → Matrix.orthogonalGroup (Fin 5) ℝ := fun ⟨i₀, bu, _s, k⟩ =>
    (signedPerm i₀ bu)⁻¹ * block4 (nets k)
  let centerV : Par → Matrix.orthogonalGroup (Fin 5) ℝ := fun ⟨i₀, bu, s, k⟩ =>
    signDiag s * (signedPerm i₀ bu)⁻¹ * block4 (nets k)
  have hcov_set : {p : Matrix.orthogonalGroup (Fin 5) ℝ × Matrix.orthogonalGroup (Fin 5) ℝ |
      OMA.S_mo_349719.f σ p.1 p.2 ≤ r ^ 2} ⊆
      ⋃ q : Par, ((centerU q * ·) '' orthBall (n := 5) (423 * r)) ×ˢ
                 ((centerV q * ·) '' orthBall (n := 5) (423 * r)) := by
    rintro ⟨U, V⟩ hUV
    obtain ⟨i₀, bu, s, Q, hV_SU, hW_block⟩ := rank4_approx_block4 hr0 hr1 U V hUV
    let Um : Matrix (Fin 5) (Fin 5) ℝ := U
    let Vm : Matrix (Fin 5) (Fin 5) ℝ := V
    let S : Matrix.orthogonalGroup (Fin 5) ℝ := signDiag s
    let P := signedPerm i₀ bu
    let W : Matrix.orthogonalGroup (Fin 5) ℝ := P * U
    let Wm : Matrix (Fin 5) (Fin 5) ℝ := W
    obtain ⟨k, hk⟩ := hO4_cov Q
    let q : Par := (i₀, bu, s, k)
    refine Set.mem_iUnion.mpr ⟨q, ?_, ?_⟩
    · refine ⟨(centerU q)⁻¹ * U, ?_, by simp⟩
      have hmul : ((centerU q)⁻¹ : Matrix.orthogonalGroup (Fin 5) ℝ).1 * (centerU q).1 = 1 :=
        congr_arg Subtype.val (inv_mul_cancel (centerU q))
      have hleft : ((((centerU q)⁻¹ * U : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) - 1) =
          ((centerU q)⁻¹ : Matrix.orthogonalGroup (Fin 5) ℝ).1 *
          (Um - (centerU q : Matrix (Fin 5) (Fin 5) ℝ)) := by
        change ((centerU q)⁻¹ : Matrix.orthogonalGroup (Fin 5) ℝ).1 * Um - 1 = _
        rw [Matrix.mul_sub, hmul]
      change frobSq ((((centerU q)⁻¹ * U : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) - 1) ≤ (423 * r) ^ 2
      rw [hleft, frobSq_mul_orthogonal_left (centerU q)⁻¹.prop]
      have hU_Q : frobSq (Um - ((P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) :
          Matrix (Fin 5) (Fin 5) ℝ)) ≤ 44200 * r ^ 2 := by
        have heq : Um - ((P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) :
            Matrix (Fin 5) (Fin 5) ℝ) =
            ((P⁻¹ : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) *
            (Wm - (block4 Q : Matrix (Fin 5) (Fin 5) ℝ)) := by
          rw [Matrix.mul_sub]
          have hPU : ((P⁻¹ : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) * Wm = Um :=
            congr_arg Subtype.val (show P⁻¹ * W = U by simp [W])
          rw [hPU]; rfl
        rw [heq, frobSq_mul_orthogonal_left P⁻¹.prop]
        exact hW_block
      have hQ_Qstar : frobSq (((P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) :
          Matrix (Fin 5) (Fin 5) ℝ) - (centerU q : Matrix (Fin 5) (Fin 5) ℝ)) ≤ r ^ 2 := by
        have heq : ((P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) :
            Matrix (Fin 5) (Fin 5) ℝ) - (centerU q : Matrix (Fin 5) (Fin 5) ℝ) =
            ((P⁻¹ : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) *
            ((block4 Q : Matrix (Fin 5) (Fin 5) ℝ) - (block4 (nets k) : Matrix (Fin 5) (Fin 5) ℝ)) := by
          rw [Matrix.mul_sub]; rfl
        rw [heq, frobSq_mul_orthogonal_left P⁻¹.prop, frobSq_block4_sub]
        exact hk
      have heq_sub : Um - (centerU q : Matrix (Fin 5) (Fin 5) ℝ) =
          (Um - ((P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)) -
          ((centerU q : Matrix (Fin 5) (Fin 5) ℝ) - ((P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) :
            Matrix (Fin 5) (Fin 5) ℝ)) := by abel
      rw [heq_sub]
      have hsub := frobSq_sub_le (Um - ((P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) :
          Matrix (Fin 5) (Fin 5) ℝ))
        ((centerU q : Matrix (Fin 5) (Fin 5) ℝ) - ((P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) :
          Matrix (Fin 5) (Fin 5) ℝ))
      have h2 := hQ_Qstar
      rw [← frobSq_neg, neg_sub] at h2
      have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
      linarith only [hsub, hU_Q, h2, hr2]
    · refine ⟨(centerV q)⁻¹ * V, ?_, by simp⟩
      have hmul : ((centerV q)⁻¹ : Matrix.orthogonalGroup (Fin 5) ℝ).1 * (centerV q).1 = 1 :=
        congr_arg Subtype.val (inv_mul_cancel (centerV q))
      have hleft : ((((centerV q)⁻¹ * V : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) - 1) =
          ((centerV q)⁻¹ : Matrix.orthogonalGroup (Fin 5) ℝ).1 *
          (Vm - (centerV q : Matrix (Fin 5) (Fin 5) ℝ)) := by
        change ((centerV q)⁻¹ : Matrix.orthogonalGroup (Fin 5) ℝ).1 * Vm - 1 = _
        rw [Matrix.mul_sub, hmul]
      change frobSq ((((centerV q)⁻¹ * V : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) - 1) ≤ (423 * r) ^ 2
      rw [hleft, frobSq_mul_orthogonal_left (centerV q)⁻¹.prop]
      have hU_Q : frobSq (Um - ((P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) :
          Matrix (Fin 5) (Fin 5) ℝ)) ≤ 44200 * r ^ 2 := by
        have heq : Um - ((P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) :
            Matrix (Fin 5) (Fin 5) ℝ) =
            ((P⁻¹ : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) *
            (Wm - (block4 Q : Matrix (Fin 5) (Fin 5) ℝ)) := by
          rw [Matrix.mul_sub]
          have hPU : ((P⁻¹ : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) * Wm = Um :=
            congr_arg Subtype.val (show P⁻¹ * W = U by simp [W])
          rw [hPU]; rfl
        rw [heq, frobSq_mul_orthogonal_left P⁻¹.prop]
        exact hW_block
      have hV_Q : frobSq (Vm - ((S * P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) :
          Matrix (Fin 5) (Fin 5) ℝ)) ≤ 89264 * r ^ 2 := by
        have heq : Vm - ((S * P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) :
            Matrix (Fin 5) (Fin 5) ℝ) =
            (Vm - (S : Matrix (Fin 5) (Fin 5) ℝ) * Um) +
            (S : Matrix (Fin 5) (Fin 5) ℝ) * (Um - ((P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) :
              Matrix (Fin 5) (Fin 5) ℝ)) := by
          rw [Matrix.mul_sub]
          simp only [Matrix.UnitaryGroup.mul_val, Matrix.mul_assoc]
          abel
        rw [heq]
        have hadd := frobSq_add_le (Vm - (S : Matrix (Fin 5) (Fin 5) ℝ) * Um)
          ((S : Matrix (Fin 5) (Fin 5) ℝ) * (Um - ((P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) :
            Matrix (Fin 5) (Fin 5) ℝ)))
        rw [frobSq_mul_orthogonal_left S.prop] at hadd
        linarith only [hadd, hV_SU, hU_Q]
      have hQ_Qstar : frobSq (((S * P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) :
          Matrix (Fin 5) (Fin 5) ℝ) - (centerV q : Matrix (Fin 5) (Fin 5) ℝ)) ≤ r ^ 2 := by
        have heq : ((S * P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) :
            Matrix (Fin 5) (Fin 5) ℝ) - (centerV q : Matrix (Fin 5) (Fin 5) ℝ) =
            ((S * P⁻¹ : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) *
            ((block4 Q : Matrix (Fin 5) (Fin 5) ℝ) - (block4 (nets k) : Matrix (Fin 5) (Fin 5) ℝ)) := by
          rw [Matrix.mul_sub]; rfl
        rw [heq, frobSq_mul_orthogonal_left (S * P⁻¹).prop, frobSq_block4_sub]
        exact hk
      have heq_sub : Vm - (centerV q : Matrix (Fin 5) (Fin 5) ℝ) =
          (Vm - ((S * P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ)) +
          (((S * P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) -
            (centerV q : Matrix (Fin 5) (Fin 5) ℝ)) := by abel
      rw [heq_sub]
      have hadd := frobSq_add_le
        (Vm - ((S * P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ))
        (((S * P⁻¹ * block4 Q : Matrix.orthogonalGroup (Fin 5) ℝ) : Matrix (Fin 5) (Fin 5) ℝ) -
          (centerV q : Matrix (Fin 5) (Fin 5) ℝ))
      have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
      linarith only [hadd, hV_Q, hQ_Qstar, hr2]
  have hmeas_le : (μ.prod μ) {p | OMA.S_mo_349719.f σ p.1 p.2 ≤ r ^ 2} ≤
      ∑ q : Par, (μ.prod μ) (((centerU q * ·) '' orthBall (n := 5) (423 * r)) ×ˢ
                              ((centerV q * ·) '' orthBall (n := 5) (423 * r))) :=
    (measure_mono hcov_set).trans (measure_iUnion_fintype_le (μ.prod μ) _)
  have hterm : ∀ q : Par,
      (μ.prod μ) (((centerU q * ·) '' orthBall (n := 5) (423 * r)) ×ˢ
                  ((centerV q * ·) '' orthBall (n := 5) (423 * r))) =
      μ (orthBall (n := 5) (423 * r)) * μ (orthBall (n := 5) (423 * r)) := by
    intro q
    rw [Measure.prod_prod]
    have hinv : ∀ g : Matrix.orthogonalGroup (Fin 5) ℝ,
        μ ((g * ·) '' orthBall (n := 5) (423 * r)) = μ (orthBall (n := 5) (423 * r)) := by
      intro g
      have himg : (g * ·) '' orthBall (n := 5) (423 * r) =
          (g⁻¹ * ·) ⁻¹' orthBall (n := 5) (423 * r) := by
        ext Z
        simp only [Set.mem_image, Set.mem_preimage]
        constructor
        · rintro ⟨X, hX, rfl⟩; simpa using hX
        · intro hZ; exact ⟨g⁻¹ * Z, hZ, by simp⟩
      rw [himg, measure_preimage_mul μ g⁻¹ (orthBall (n := 5) (423 * r))]
    rw [hinv, hinv]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hmeas_le
  have hcard_Par : Fintype.card Par = 320 * M₄ := by
    dsimp only [Par]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin]
    ring
  rw [hcard_Par] at hmeas_le
  have htoReal : ((μ.prod μ) {p | OMA.S_mo_349719.f σ p.1 p.2 ≤ r ^ 2}).toReal ≤
      ((320 * M₄ : ℕ) : ℝ) * (μ (orthBall (n := 5) (423 * r))).toReal ^ 2 := by
    have hfin : ((320 * M₄ : ℕ) : ENNReal) *
        (μ (orthBall (n := 5) (423 * r)) * μ (orthBall (n := 5) (423 * r))) ≠ ⊤ := by
      refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top ?_ ?_) <;>
        exact ((measure_mono (Set.subset_univ _)).trans_lt (by simp)).ne
    have h := ENNReal.toReal_mono hfin hmeas_le
    simpa [ENNReal.toReal_mul, ENNReal.toReal_natCast, sq] using h
  refine htoReal.trans ?_
  push_cast
  have hM₄_nonneg : 0 ≤ (L : ℝ) * (3 / r) ^ 6 := by positivity
  have h320 : (320 : ℝ) * (M₄ : ℝ) ≤ 320 * (L : ℝ) * (3 / r) ^ 6 := by
    rw [mul_assoc]
    gcongr
  exact mul_le_mul_of_nonneg_right h320 (sq_nonneg _)

/-! ## Section 6: Telescoping and final contradiction -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349719.main) := by
  intro hmain
  have : CompactSpace (Matrix.orthogonalGroup (Fin 5) ℝ) := compactSpace_orthogonalGroup 5
  let K₀ : TopologicalSpace.PositiveCompacts (Matrix.orthogonalGroup (Fin 5) ℝ) :=
    ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : Measure (Matrix.orthogonalGroup (Fin 5) ℝ) := Measure.haarMeasure K₀
  have : Measure.IsHaarMeasure μ := Measure.isHaarMeasure_haarMeasure K₀
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  have : Measure.IsMulRightInvariant μ := isMulRightInvariant_of_compact_prob μ
  let σ : Fin 5 → ℝ := ![1 / 2, 1 / 2, 1 / 2, 1 / 2, 0]
  let σu : Fin 5 → ℝ := fun _ => 1 / Real.sqrt 5
  have hσ_anti : Antitone σ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp [σ]; norm_num)
  have hσ_nonneg : ∀ i, 0 ≤ σ i := by
    intro i; fin_cases i <;> (dsimp [σ]; norm_num)
  have hσ_sum : ∑ i : Fin 5, (σ i) ^ 2 = 1 := by
    rw [Fin.sum_univ_five]; dsimp [σ]; norm_num
  let Pu : ℝ → ℝ := fun s => ((μ.prod μ) {p | OMA.S_mo_349719.f σu p.1 p.2 ≤ s}).toReal
  let P4 : ℝ → ℝ := fun s => ((μ.prod μ) {p | OMA.S_mo_349719.f σ p.1 p.2 ≤ s}).toReal
  have hpos_meas : ∀ (τ : Fin 5 → ℝ) (s : ℝ), 0 < s →
      0 < ((μ.prod μ) {p | OMA.S_mo_349719.f τ p.1 p.2 ≤ s}).toReal := by
    intro τ s hs
    have hcont : Continuous (fun p : Matrix.orthogonalGroup (Fin 5) ℝ × Matrix.orthogonalGroup (Fin 5) ℝ =>
        OMA.S_mo_349719.f τ p.1 p.2) := by
      unfold OMA.S_mo_349719.f OMA.S_mo_349719.A
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      by_cases hij : i = j
      · simp [hij, continuous_const]
      · simp only [hij, ne_eq, not_false_eq_true, ↓reduceIte]
        have hA_cont : Continuous (fun p : Matrix.orthogonalGroup (Fin 5) ℝ × Matrix.orthogonalGroup (Fin 5) ℝ =>
            ((p.1 : Matrix (Fin 5) (Fin 5) ℝ) * Matrix.diagonal τ * (p.2 : Matrix (Fin 5) (Fin 5) ℝ)ᵀ) i j) := by
          fun_prop
        exact hA_cont.pow 2
    have hf11 : OMA.S_mo_349719.f τ 1 1 = 0 := by
      have hA11 : ∀ i j : Fin 5, OMA.S_mo_349719.A τ 1 1 i j = if i = j then τ i else 0 := by
        intro i j
        rw [OMA.S_mo_349719.A, Matrix.UnitaryGroup.one_val, Matrix.one_mul,
          Matrix.transpose_one, Matrix.mul_one, Matrix.diagonal_apply]
      rw [OMA.S_mo_349719.f]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : i = j
      · simp [hij]
      · simp [hij, hA11 i j]
    have hnhds : {p : Matrix.orthogonalGroup (Fin 5) ℝ × Matrix.orthogonalGroup (Fin 5) ℝ |
        OMA.S_mo_349719.f τ p.1 p.2 < s} ∈ nhds ((1, 1) :
        Matrix.orthogonalGroup (Fin 5) ℝ × Matrix.orthogonalGroup (Fin 5) ℝ) :=
      (isOpen_lt hcont continuous_const).mem_nhds (by
        show OMA.S_mo_349719.f τ 1 1 < s
        rw [hf11]
        exact hs)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hnhds
    rcases hnhds with ⟨U₁, hU₁, U₂, hU₂, hUsub⟩
    obtain ⟨V₁, hV₁_sub, hV₁_open, hV₁_mem⟩ := mem_nhds_iff.mp hU₁
    obtain ⟨V₂, hV₂_sub, hV₂_open, hV₂_mem⟩ := mem_nhds_iff.mp hU₂
    have hVsub : V₁ ×ˢ V₂ ⊆ {p | OMA.S_mo_349719.f τ p.1 p.2 ≤ s} := fun p hp =>
      le_of_lt (show OMA.S_mo_349719.f τ p.1 p.2 < s from
        hUsub (Set.prod_mono hV₁_sub hV₂_sub hp))
    have hV₁_pos : 0 < μ V₁ := hV₁_open.measure_pos μ ⟨1, hV₁_mem⟩
    have hV₂_pos : 0 < μ V₂ := hV₂_open.measure_pos μ ⟨1, hV₂_mem⟩
    have hprod_pos : 0 < (μ.prod μ) {p | OMA.S_mo_349719.f τ p.1 p.2 ≤ s} := by
      calc 0 < μ V₁ * μ V₂ := ENNReal.mul_pos hV₁_pos.ne' hV₂_pos.ne'
        _ = (μ.prod μ) (V₁ ×ˢ V₂) := (Measure.prod_prod V₁ V₂).symm
        _ ≤ (μ.prod μ) {p | OMA.S_mo_349719.f τ p.1 p.2 ≤ s} := measure_mono hVsub
    have hprod_lt : (μ.prod μ) {p | OMA.S_mo_349719.f τ p.1 p.2 ≤ s} < ⊤ :=
      (measure_mono (Set.subset_univ _)).trans_lt (by simp)
    exact ENNReal.toReal_pos hprod_pos.ne' hprod_lt.ne
  let t : ℕ → ℝ := fun k => (1 / 4 : ℝ) * (1 / 2) ^ k
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k => by positivity
  have ht_lt : ∀ k : ℕ, t k < 1 / 2 := by
    intro k
    have hp : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp [t]; linarith
  have hstep : ∀ k : ℕ, P4 (2 * t k) * Pu (t k) ≤ Pu (2 * t k) * P4 (t k) := by
    intro k
    have hg := hmain 5 (by norm_num) μ (t k) (ht_pos k) (ht_lt k) σ hσ_anti hσ_nonneg hσ_sum
    change P4 (2 * t k) / P4 (t k) ≤ Pu (2 * t k) / Pu (t k) at hg
    have hP4_pos : 0 < P4 (t k) := hpos_meas σ (t k) (ht_pos k)
    have hPu_pos : 0 < Pu (t k) := hpos_meas σu (t k) (ht_pos k)
    exact (div_le_div_iff₀ hP4_pos hPu_pos).mp hg
  have htele : ∀ K : ℕ, P4 (1 / 2) * Pu (t K) ≤ Pu (1 / 2) * P4 (t K) := by
    intro K
    induction K with
    | zero =>
      have h0 := hstep 0
      have ht0 : 2 * t 0 = 1 / 2 := by norm_num [t]
      rwa [ht0] at h0
    | succ K ih =>
      have hk := hstep (K + 1)
      have h2t : 2 * t (K + 1) = t K := by dsimp [t]; ring
      rw [h2t] at hk
      have hPu_K : 0 < Pu (t K) := hpos_meas σu (t K) (ht_pos K)
      have hPu_K1 : 0 < Pu (t (K + 1)) := hpos_meas σu (t (K + 1)) (ht_pos (K + 1))
      have hPu_half : 0 < Pu (1 / 2) := hpos_meas σu (1 / 2) (by norm_num)
      have h1 : P4 (1 / 2) * Pu (t K) * Pu (t (K + 1)) ≤ Pu (1 / 2) * (P4 (t K) * Pu (t (K + 1))) := by
        nlinarith [mul_le_mul_of_nonneg_right ih hPu_K1.le]
      have h2 : Pu (1 / 2) * (P4 (t K) * Pu (t (K + 1))) ≤ Pu (1 / 2) * (Pu (t K) * P4 (t (K + 1))) :=
        mul_le_mul_of_nonneg_left hk hPu_half.le
      have h3 : (P4 (1 / 2) * Pu (t (K + 1))) * Pu (t K) ≤ (Pu (1 / 2) * P4 (t (K + 1))) * Pu (t K) := by
        linarith
      exact le_of_mul_le_mul_right h3 hPu_K
  let c₀ : ℝ := P4 (1 / 2) / Pu (1 / 2)
  have hc₀_pos : 0 < c₀ :=
    div_pos (hpos_meas σ (1 / 2) (by norm_num)) (hpos_meas σu (1 / 2) (by norm_num))
  obtain ⟨L, hcov⟩ := rank4_cover_O5 μ
  let K_dbl : ℝ := (10 * 423 + 1) ^ 10
  let C_final : ℝ := 320 * (L : ℝ) * 3 ^ 6 * K_dbl ^ 2 * 240 ^ 10
  have hC_nonneg : 0 ≤ C_final := by positivity
  have htend : ∃ K : ℕ, (1 / 2 : ℝ) ^ K < 1 / 2000 ∧ C_final * ((1 / 2 : ℝ) ^ (K + 1)) ^ 4 < c₀ := by
    have hpow : ∃ K : ℕ, (1 / 2 : ℝ) ^ K < min (1 / 2000) (c₀ / (C_final + 1)) := by
      have hlt : 0 < min (1 / 2000 : ℝ) (c₀ / (C_final + 1)) :=
        lt_min (by norm_num) (div_pos hc₀_pos (by linarith))
      exact exists_pow_lt_of_lt_one hlt (by norm_num)
    obtain ⟨K, hK⟩ := hpow
    refine ⟨K, lt_of_lt_of_le hK (min_le_left _ _), ?_⟩
    have hK2 : (1 / 2 : ℝ) ^ K < c₀ / (C_final + 1) := lt_of_lt_of_le hK (min_le_right _ _)
    have hK4 : ((1 / 2 : ℝ) ^ (K + 1)) ^ 4 ≤ (1 / 2 : ℝ) ^ K := by
      have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 1) := by positivity
      have h1 : (1 / 2 : ℝ) ^ (K + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hsq : ((1 / 2 : ℝ) ^ (K + 1)) ^ 2 ≤ (1 / 2 : ℝ) ^ (K + 1) := by nlinarith only [h0, h1]
      have h2 : ((1 / 2 : ℝ) ^ (K + 1)) ^ 4 ≤ (1 / 2 : ℝ) ^ (K + 1) := by
        calc ((1 / 2 : ℝ) ^ (K + 1)) ^ 4
            = (((1 / 2 : ℝ) ^ (K + 1)) ^ 2) ^ 2 := by ring
          _ ≤ ((1 / 2 : ℝ) ^ (K + 1)) ^ 2 := by nlinarith only [h0, h1, hsq]
          _ ≤ (1 / 2 : ℝ) ^ (K + 1) := hsq
      have h3 : (1 / 2 : ℝ) ^ (K + 1) ≤ (1 / 2 : ℝ) ^ K := by
        rw [pow_succ]; nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]
      linarith only [h2, h3]
    have h4 : C_final * ((1 / 2 : ℝ) ^ (K + 1)) ^ 4 ≤ C_final * (1 / 2 : ℝ) ^ K :=
      mul_le_mul_of_nonneg_left hK4 hC_nonneg
    have h5 : C_final * (1 / 2 : ℝ) ^ K < (C_final + 1) * (c₀ / (C_final + 1)) := by
      have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ K := by positivity
      have hlt1 : C_final * (1 / 2 : ℝ) ^ K ≤ (C_final + 1) * (1 / 2 : ℝ) ^ K := by
        nlinarith only [hpow0]
      have hlt2 : (C_final + 1) * (1 / 2 : ℝ) ^ K < (C_final + 1) * (c₀ / (C_final + 1)) :=
        mul_lt_mul_of_pos_left hK2 (by linarith only [hC_nonneg])
      linarith only [hlt1, hlt2]
    have h6 : (C_final + 1) * (c₀ / (C_final + 1)) = c₀ := by
      field_simp [show C_final + 1 ≠ 0 by linarith only [hC_nonneg]]
    linarith only [h4, h5, h6]
  obtain ⟨K, hK_small, hK_contra⟩ := htend
  let r : ℝ := (1 / 2 : ℝ) ^ (K + 1)
  have hr_pos : 0 < r := by positivity
  have hr_4000 : r ≤ 1 / 4000 := by
    dsimp [r]; rw [pow_succ]; linarith only [hK_small]
  have hr_1000 : r ≤ 1 / 1000 := by linarith only [hr_4000]
  have hr_240 : r ≤ 1 / 240 := by linarith only [hr_4000]
  have hr_423 : 423 * r ≤ 1 / 4 := by linarith only [hr_4000]
  have hr_sq_eq : r ^ 2 = t (2 * K) := by
    dsimp [r, t]
    have hpow1 : (1 / 2 : ℝ) ^ (K + 1) = (1 / 2 : ℝ) ^ K * (1 / 2 : ℝ) := pow_succ (1 / 2 : ℝ) K
    calc ((1 / 2 : ℝ) ^ (K + 1)) ^ 2
        = ((1 / 2 : ℝ) ^ K * (1 / 2 : ℝ)) ^ 2 := by rw [hpow1]
      _ = (1 / 4 : ℝ) * ((1 / 2 : ℝ) ^ K) ^ 2 := by ring
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (K * 2) := by rw [← pow_mul]
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * K) := by rw [mul_comm K 2]
  have h1 : c₀ * Pu (r ^ 2) ≤ P4 (r ^ 2) := by
    rw [hr_sq_eq]
    have hteleK := htele (2 * K)
    have hPu_half : 0 < Pu (1 / 2) := hpos_meas σu (1 / 2) (by norm_num)
    dsimp [c₀]
    rw [div_mul_eq_mul_div, div_le_iff₀ hPu_half]
    linarith
  have h2 : (μ (orthBall (n := 5) r)).toReal ≤ Pu (r ^ 2) := pu_lower_bound μ r
  have h3 : P4 (r ^ 2) ≤ 320 * (L : ℝ) * (3 / r) ^ 6 * (μ (orthBall (n := 5) (423 * r))).toReal ^ 2 :=
    hcov r hr_pos hr_1000
  have h4 : (μ (orthBall (n := 5) (423 * r))).toReal ≤ K_dbl * (μ (orthBall (n := 5) r)).toReal :=
    doubling_O5 μ (by norm_num) hr_pos hr_423
  have h5 : c₀ * (μ (orthBall (n := 5) r)).toReal ≤
      320 * (L : ℝ) * (3 / r) ^ 6 * K_dbl ^ 2 * (μ (orthBall (n := 5) r)).toReal ^ 2 := by
    have h12 : c₀ * (μ (orthBall (n := 5) r)).toReal ≤ P4 (r ^ 2) :=
      (mul_le_mul_of_nonneg_left h2 hc₀_pos.le).trans h1
    have h34 : P4 (r ^ 2) ≤
        320 * (L : ℝ) * (3 / r) ^ 6 * K_dbl ^ 2 * (μ (orthBall (n := 5) r)).toReal ^ 2 := by
      calc P4 (r ^ 2) ≤ 320 * (L : ℝ) * (3 / r) ^ 6 * (μ (orthBall (n := 5) (423 * r))).toReal ^ 2 := h3
        _ ≤ 320 * (L : ℝ) * (3 / r) ^ 6 * (K_dbl * (μ (orthBall (n := 5) r)).toReal) ^ 2 := by
            gcongr
        _ = 320 * (L : ℝ) * (3 / r) ^ 6 * K_dbl ^ 2 * (μ (orthBall (n := 5) r)).toReal ^ 2 := by
            ring
    exact h12.trans h34
  have hB_pos : 0 < (μ (orthBall (n := 5) r)).toReal := by
    have hpos := orthBall_pos μ hr_pos
    have hlt : μ (orthBall (n := 5) r) < ⊤ :=
      (measure_mono (Set.subset_univ _)).trans_lt (by simp)
    exact ENNReal.toReal_pos hpos.ne' hlt.ne
  have h6 : c₀ ≤ 320 * (L : ℝ) * (3 / r) ^ 6 * K_dbl ^ 2 * (μ (orthBall (n := 5) r)).toReal := by
    have h5' : c₀ * (μ (orthBall (n := 5) r)).toReal ≤
        (320 * (L : ℝ) * (3 / r) ^ 6 * K_dbl ^ 2 * (μ (orthBall (n := 5) r)).toReal) *
        (μ (orthBall (n := 5) r)).toReal := by
      linarith
    exact le_of_mul_le_mul_right h5' hB_pos
  have h7 : (μ (orthBall (n := 5) r)).toReal ≤ (240 * r) ^ 10 :=
    packing_bound_O5 μ hr_pos hr_240
  have h8 : c₀ ≤ C_final * r ^ 4 := by
    have hmul : 320 * (L : ℝ) * (3 / r) ^ 6 * K_dbl ^ 2 * (μ (orthBall (n := 5) r)).toReal ≤
        320 * (L : ℝ) * (3 / r) ^ 6 * K_dbl ^ 2 * (240 * r) ^ 10 := by
      gcongr
    have heq : 320 * (L : ℝ) * (3 / r) ^ 6 * K_dbl ^ 2 * (240 * r) ^ 10 = C_final * r ^ 4 := by
      dsimp [C_final]
      rw [div_pow, mul_pow]
      field_simp [hr_pos.ne']
    linarith only [h6, hmul, heq]
  change C_final * r ^ 4 < c₀ at hK_contra
  linarith only [h8, hK_contra]

end
