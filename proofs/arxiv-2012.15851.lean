import OMAStatements.S_arxiv_2012_15851
open OMA.S_arxiv_2012_15851
open MeasureTheory Filter
open scoped Topology

open Matrix
open scoped BigOperators

abbrev OG (ι : Type) [Fintype ι] [DecidableEq ι] := Matrix.orthogonalGroup ι ℝ

noncomputable instance ogMeas (ι : Type) [Fintype ι] [DecidableEq ι] :
    MeasurableSpace (OG ι) := borel _

instance ogBorel (ι : Type) [Fintype ι] [DecidableEq ι] :
    BorelSpace (OG ι) := ⟨rfl⟩

instance ogCompact (ι : Type) [Fintype ι] [DecidableEq ι] : CompactSpace (OG ι) := by
  apply isCompact_iff_compactSpace.mp
  let s : Set (Matrix ι ι ℝ) := {A | ∀ i j, A i j ∈ Set.Icc (-1 : ℝ) 1}
  have hs : IsCompact s := isCompact_pi_infinite fun _ =>
    isCompact_pi_infinite fun _ => isCompact_Icc
  apply hs.of_isClosed_subset
  · change IsClosed {A : Matrix ι ι ℝ | A ∈ Matrix.orthogonalGroup ι ℝ}
    simp only [Matrix.mem_orthogonalGroup_iff]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
  · intro A hA i j
    have hh := congrArg (fun M : Matrix ι ι ℝ => M i i)
      ((Matrix.mem_orthogonalGroup_iff ι ℝ).mp hA)
    have hsum : ∑ l, A i l ^ 2 = 1 := by
      simpa [Matrix.mul_apply, pow_two] using hh
    have hj : A i j ^ 2 ≤ ∑ l, A i l ^ 2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg (A i l)) (Finset.mem_univ j)
    change -1 ≤ A i j ∧ A i j ≤ 1
    constructor <;> nlinarith

noncomputable def ogHaar (ι : Type) [Fintype ι] [DecidableEq ι] :
    Measure (OG ι) :=
  Measure.haarMeasure ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

instance ogProbability (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsProbabilityMeasure (ogHaar ι) := by
  constructor
  exact Measure.haarMeasure_self

instance ogLeft (ι : Type) [Fintype ι] [DecidableEq ι] :
    (ogHaar ι).IsMulLeftInvariant := by
  unfold ogHaar
  infer_instance

lemma ogInt {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : OG ι → E} (h : Continuous f) :
    Integrable f (ogHaar ι) :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma ogDetCont {ι : Type} [Fintype ι] [DecidableEq ι] :
    Continuous (fun A : OG ι => (1 - A.val).det) :=
  (continuous_const.sub continuous_subtype_val).matrix_det

noncomputable def ogMoment (ι : Type) [Fintype ι] [DecidableEq ι] : ℝ :=
  ∫ A, (1 - A.val).det ^ 4 ∂ogHaar ι


lemma oneBlock {a : Matrix (Fin 1) (Fin 1) ℝ} :
    a = a 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.smul_apply]

lemma entry_le_one {ι : Type} [Fintype ι] [DecidableEq ι] (A : OG ι) (i j : ι) :
    A.val i j ≤ 1 := by
  have hh := congrArg (fun M : Matrix ι ι ℝ => M i i)
    ((Matrix.mem_orthogonalGroup_iff ι ℝ).mp A.property)
  have hsum : ∑ l, A.val i l ^ 2 = 1 := by simpa [Matrix.mul_apply, pow_two] using hh
  have hj : A.val i j ^ 2 ≤ ∑ l, A.val i l ^ 2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (A.val i l)) (Finset.mem_univ j)
  nlinarith

lemma ogBlock {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : OG ι) : fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 B.val ∈ OG (Fin 1 ⊕ ι) := by
  rw [Matrix.mem_orthogonalGroup_iff, fromBlocks_transpose, fromBlocks_multiply]
  simp [(Matrix.mem_orthogonalGroup_iff ι ℝ).mp B.property, fromBlocks_one]

noncomputable def ogLift {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : OG ι) : OG (Fin 1 ⊕ ι) := ⟨_, ogBlock B⟩

lemma ogLiftCont {ι : Type} [Fintype ι] [DecidableEq ι] :
    Continuous (ogLift : OG ι → OG (Fin 1 ⊕ ι)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  cases i <;> cases j
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const
  · change Continuous (fun B : OG ι => B.val _ _)
    exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)

lemma blockFactor {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ℝ) (b : Matrix (Fin 1) ι ℝ) (c : Matrix ι (Fin 1) ℝ)
    (d : Matrix ι ι ℝ) (ha : a ≠ 1) :
    (1 - fromBlocks (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) b c d).det =
      (1-a) * (1 - (d + (1-a)⁻¹ • (c*b))).det := by
  let t : ℝ := 1-a
  have ht : t ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
  have hc : (t⁻¹ • c) * (t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = c := by
    rw [Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_inv_cancel₀ ht, one_smul]
  have h :
      fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (t⁻¹ • c) 1 *
        (1 - fromBlocks (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) b c d) =
      fromBlocks (t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (-b) 0
        (1 - (d + t⁻¹ • (c*b))) := by
    rw [← fromBlocks_one (l := Fin 1) (m := ι) (α := ℝ), sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add, fromBlocks_multiply]
    simp only [one_mul, zero_mul, mul_zero, add_zero, zero_add]
    rw [show (1 : Matrix (Fin 1) (Fin 1) ℝ) + -(a • 1) = t • 1 by
      ext i j
      simp [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, t, sub_mul, sub_eq_add_neg]
      ring]
    rw [hc]
    simp [Matrix.zero_mul, Matrix.one_mul, Matrix.mul_neg, Matrix.smul_mul,
      sub_eq_add_neg, add_assoc, add_comm, add_left_comm]
  have hh := congrArg Matrix.det h
  simpa [Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_fin_one, Matrix.smul_apply, t] using hh

lemma blockReduced {ι : Type} [Fintype ι] [DecidableEq ι]
    (a : ℝ) (b : Matrix (Fin 1) ι ℝ) (c : Matrix ι (Fin 1) ℝ)
    (d : Matrix ι ι ℝ) (ha : a ≠ 1)
    (h : fromBlocks (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) b c d ∈ OG (Fin 1 ⊕ ι)) :
    d + (1-a)⁻¹ • (c*b) ∈ OG ι := by
  rw [Matrix.mem_orthogonalGroup_iff] at h ⊢
  rw [fromBlocks_transpose, fromBlocks_multiply] at h
  have h₁ := congrArg Matrix.toBlocks₁₁ h
  have h₂ := congrArg Matrix.toBlocks₁₂ h
  have h₃ := congrArg Matrix.toBlocks₂₁ h
  have h₄ := congrArg Matrix.toBlocks₂₂ h
  rw [← fromBlocks_one (l := Fin 1) (m := ι) (α := ℝ)] at h₁ h₂ h₃ h₄
  simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂,
    toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, transpose_smul, transpose_one] at h₁ h₂ h₃ h₄
  have hbb : b * bᵀ = (1-a*a) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [smul_mul_assoc, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← eq_sub_iff_add_eq'] at h₁
    rw [h₁, sub_smul, one_smul]
  have hbd : b * dᵀ = -(a • cᵀ) := by
    simpa only [Matrix.smul_mul, Matrix.one_mul] using
      eq_neg_of_add_eq_zero_right h₂
  have hdb : d * bᵀ = -(a • c) := by
    simpa [Matrix.mul_smul, Matrix.mul_one] using eq_neg_of_add_eq_zero_right h₃
  have hdd : d * dᵀ = 1 - c * cᵀ := eq_sub_of_add_eq' h₄
  rw [transpose_add, transpose_smul, transpose_mul, add_mul, mul_add, mul_add,
    Matrix.mul_smul, smul_mul_assoc, Matrix.mul_smul, hdd]
  simp only [smul_mul_assoc, smul_smul]
  have e₁ : d * (bᵀ * cᵀ) = -(a • (c * cᵀ)) := by
    rw [← Matrix.mul_assoc, hdb, Matrix.neg_mul, Matrix.smul_mul]
  have e₂ : c * b * dᵀ = -(a • (c * cᵀ)) := by
    rw [Matrix.mul_assoc, hbd, Matrix.mul_neg, Matrix.mul_smul]
  have e₃ : c * b * (bᵀ * cᵀ) = (1-a*a) • (c * cᵀ) := by
    rw [← Matrix.mul_assoc (c*b), Matrix.mul_assoc c b bᵀ,
      hbb, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [e₁, e₂, e₃]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  field_simp [sub_ne_zero.mpr (Ne.symm ha)]
  <;> ring

noncomputable def ogReindex {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : OG ι) : OG κ :=
  ⟨reindex e e A.val, by
    rw [Matrix.mem_orthogonalGroup_iff, reindex_apply, transpose_submatrix,
      ← submatrix_mul _ _ _ _ _ e.symm.bijective,
      (Matrix.mem_orthogonalGroup_iff ι ℝ).mp A.property, submatrix_one_equiv]⟩

lemma ogReindexCont {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) : Continuous (ogReindex e) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  change Continuous (fun A : OG ι => A.val (e.symm i) (e.symm j))
  exact (continuous_apply _).comp ((continuous_apply _).comp continuous_subtype_val)

lemma blockZero {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Matrix (Fin 1) ι ℝ) (c : Matrix ι (Fin 1) ℝ) (d : Matrix ι ι ℝ)
    (h : fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) b c d ∈ OG (Fin 1 ⊕ ι)) :
    (1 - fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℝ) b c d).det = 0 := by
  have hh := congrArg (fun M : Matrix (Fin 1 ⊕ ι) (Fin 1 ⊕ ι) ℝ =>
    M (Sum.inl 0) (Sum.inl 0)) ((Matrix.mem_orthogonalGroup_iff _ ℝ).mp h)
  have hs : ∑ j, b 0 j ^ 2 = 0 := by
    simp [Matrix.mul_apply, Fintype.sum_sum_type, pow_two] at hh
    simpa [pow_two] using hh
  have hb : b = 0 := by
    ext i j
    fin_cases i
    have hj : b 0 j ^ 2 ≤ ∑ l, b 0 l ^ 2 :=
      Finset.single_le_sum (fun l _ => sq_nonneg (b 0 l)) (Finset.mem_univ j)
    simp
    nlinarith
  rw [hb, ← fromBlocks_one (l := Fin 1) (m := ι) (α := ℝ), sub_eq_add_neg,
    fromBlocks_neg, fromBlocks_add]
  simp [Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one]

lemma ogRecurrence {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : κ ≃ Fin 1 ⊕ ι) :
    ogMoment κ = (∫ A : OG κ, (1 - A.val (e.symm (Sum.inl 0)) (e.symm (Sum.inl 0))) ^ 4
      ∂ogHaar κ) * ogMoment ι := by
  let L : OG ι → OG κ := fun B => ogReindex e.symm (ogLift B)
  let f : OG κ → ℝ := fun A => (1-A.val).det ^ 4
  have hL : Continuous L := (ogReindexCont e.symm).comp ogLiftCont
  have hf : Continuous f := ogDetCont.pow 4
  letI : OpensMeasurableSpace (OG ι × OG κ) := by
    letI : SecondCountableTopology (Matrix ι ι ℝ) := by
      change SecondCountableTopology (ι → ι → ℝ)
      infer_instance
    letI : SecondCountableTopology (Matrix κ κ ℝ) := by
      change SecondCountableTopology (κ → κ → ℝ)
      infer_instance
    letI : SecondCountableTopology (OG ι) :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    letI : SecondCountableTopology (OG κ) :=
      Topology.IsEmbedding.subtypeVal.secondCountableTopology
    infer_instance
  have hprod : Integrable (Function.uncurry (fun B A => f (L B * A)))
      ((ogHaar ι).prod (ogHaar κ)) :=
    (hf.comp ((hL.comp continuous_fst).mul continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp (A : OG κ) : (∫ B, f (L B * A) ∂ogHaar ι) =
      (1 - A.val (e.symm (Sum.inl 0)) (e.symm (Sum.inl 0))) ^ 4 * ogMoment ι := by
    let X := ogReindex e A
    let a := X.val.toBlocks₁₁ 0 0
    let b := X.val.toBlocks₁₂
    let c := X.val.toBlocks₂₁
    let d := X.val.toBlocks₂₂
    have hX : X.val = fromBlocks (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) b c d := by
      conv_rhs => rw [← oneBlock (a := X.val.toBlocks₁₁)]
      exact (fromBlocks_toBlocks (M := X.val)).symm
    have hA : fromBlocks (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) b c d ∈ OG (Fin 1 ⊕ ι) :=
      hX ▸ X.property
    have hM (B : OG ι) : (ogReindex e (L B * A)).val =
        fromBlocks (a • (1 : Matrix (Fin 1) (Fin 1) ℝ)) b (B.val*c) (B.val*d) := by
      have hh : reindex e e ((L B).val * A.val) =
          reindex e e (L B).val * reindex e e A.val :=
        (reindexRingEquiv ℝ e).map_mul _ _
      change reindex e e ((L B).val * A.val) = _
      rw [hh]
      have hB : reindex e e (L B).val = (ogLift B).val := by
        ext i j
        simp [L, ogReindex, reindex_apply, submatrix_apply]
      rw [hB, show reindex e e A.val = X.val from rfl, hX]
      change fromBlocks 1 0 0 B.val * fromBlocks _ _ _ _ = _
      simp [fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul]
    have hdet (B : OG ι) : (1-(L B * A).val).det =
        (1 - (ogReindex e (L B * A)).val).det := by
      rw [← det_reindex_self e (1-(L B * A).val)]
      simp [ogReindex, reindex_apply, submatrix_sub, submatrix_one_equiv]
    change (∫ B, f (L B * A) ∂ogHaar ι) = (1-a)^4 * ogMoment ι
    by_cases ha : a = 1
    · have hzero (B : OG ι) : f (L B * A) = 0 := by
        unfold f
        rw [hdet B, hM B, ha, one_smul, blockZero]
        · norm_num
        · rw [← one_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ), ← ha, ← hM B]
          exact (ogReindex e (L B * A)).property
      simp [hzero, ha]
    · let D : OG ι := ⟨_, blockReduced a b c d ha hA⟩
      have hval (B : OG ι) : f (L B * A) =
          (1-a)^4 * (1-(D*B).val).det ^ 4 := by
        unfold f
        rw [hdet B, hM B, blockFactor _ _ _ _ ha, mul_pow]
        congr 1
        change (1 - (B.val*d + (1-a)⁻¹ • (B.val*c*b))).det ^ 4 =
          (1 - D.val*B.val).det ^ 4
        rw [← Matrix.det_one_sub_mul_comm B.val D.val]
        congr 3
        change B.val*d + (1-a)⁻¹ • (B.val*c*b) =
          B.val * (d + (1-a)⁻¹ • (c*b))
        rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_assoc]
      simp_rw [hval]
      rw [integral_const_mul]
      change _ * (∫ B, (fun Y : OG ι => (1-Y.val).det ^ 4) (D*B) ∂ogHaar ι) = _
      exact congrArg (fun x : ℝ => (1-a)^4 * x)
        (integral_mul_left_eq_self (μ := ogHaar ι) (fun Y : OG ι => (1-Y.val).det ^ 4) D)
  calc
    ogMoment κ = ∫ B, ∫ A, f (L B * A) ∂ogHaar κ ∂ogHaar ι := by
      simp_rw [integral_mul_left_eq_self f]
      simp [ogMoment, f]
    _ = ∫ A, ∫ B, f (L B * A) ∂ogHaar ι ∂ogHaar κ := integral_integral_swap hprod
    _ = _ := by simp_rw [hp]; rw [integral_mul_const]

lemma ogEntrySecond {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    (∫ A : OG ι, A.val i j ^ 2 ∂ogHaar ι) = (Fintype.card ι : ℝ)⁻¹ := by
  have hc (r : ι) : Continuous (fun A : OG ι => A.val r j) :=
    (continuous_apply j).comp ((continuous_apply r).comp continuous_subtype_val)
  have he (r : ι) : (∫ A : OG ι, A.val r j ^ 2 ∂ogHaar ι) =
      ∫ A : OG ι, A.val i j ^ 2 ∂ogHaar ι := by
    let σ := Equiv.swap i r
    let P : OG ι := ⟨σ.permMatrix ℝ, by
      rw [Matrix.mem_orthogonalGroup_iff, transpose_permMatrix, ← permMatrix_mul,
        inv_mul_cancel, permMatrix_one]⟩
    have hP (A : OG ι) : (P*A).val i j = A.val r j := by
      have hh := congrFun (Matrix.permMatrix_mulVec (R := ℝ) σ
        (v := fun l => A.val l j)) i
      simpa [P, σ, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hh
    simpa only [hP] using
      (integral_mul_left_eq_self (μ := ogHaar ι) (fun A : OG ι => A.val i j ^ 2) P)
  have hs (A : OG ι) : ∑ r, A.val r j ^ 2 = 1 := by
    have hh := congrArg (fun M : Matrix ι ι ℝ => M j j)
      ((Matrix.mem_orthogonalGroup_iff' ι ℝ).mp A.property)
    simpa [Matrix.mul_apply, pow_two] using hh
  have hsum : (Fintype.card ι : ℝ) * (∫ A : OG ι, A.val i j ^ 2 ∂ogHaar ι) = 1 := by
    calc
      _ = ∑ r : ι, ∫ A : OG ι, A.val r j ^ 2 ∂ogHaar ι := by simp [he]
      _ = ∫ A : OG ι, ∑ r, A.val r j ^ 2 ∂ogHaar ι :=
        (integral_finset_sum _ (fun r _ => ogInt ((hc r).pow 2))).symm
      _ = 1 := by simp [hs]
  haveI : Nonempty ι := ⟨i⟩
  have hd : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply (mul_left_cancel₀ hd)
  simpa [mul_inv_cancel₀ hd] using hsum

lemma ogEntryFourth {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    1 + 6 / (Fintype.card ι : ℝ) ≤
      ∫ A : OG ι, (1 - A.val i j)^4 ∂ogHaar ι := by
  let N : OG ι := ⟨-1, by simp [Matrix.mem_orthogonalGroup_iff]⟩
  have hN (A : OG ι) : (N*A).val i j = -A.val i j := by simp [N, Matrix.neg_mul]
  have hc : Continuous (fun A : OG ι => A.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have hh := integral_mul_left_eq_self (μ := ogHaar ι) (fun A : OG ι => (1-A.val i j)^4) N
  simp only [hN, sub_neg_eq_add] at hh
  have hmono := integral_mono (ogInt ((continuous_const.add
      ((hc.pow 2).const_mul 6)))) (ogInt
      (((continuous_const.sub hc).pow 4).add ((continuous_const.add hc).pow 4) |>.div_const 2))
      (fun A => show 1+6*A.val i j^2 ≤ ((1-A.val i j)^4+(1+A.val i j)^4)/2 by
        nlinarith [sq_nonneg (A.val i j ^ 2)])
  change (∫ A : OG ι, 1 + 6 * A.val i j ^ 2 ∂ogHaar ι) ≤
    (∫ A : OG ι, ((1-A.val i j)^4+(1+A.val i j)^4)/2 ∂ogHaar ι) at hmono
  have hleft : (∫ A : OG ι, 1 + 6 * A.val i j ^ 2 ∂ogHaar ι) =
      1 + 6 / (Fintype.card ι : ℝ) := by
    calc
      _ = (∫ _ : OG ι, (1 : ℝ) ∂ogHaar ι) +
          ∫ A : OG ι, 6 * A.val i j ^ 2 ∂ogHaar ι :=
        integral_add (f := fun _ : OG ι => (1 : ℝ)) (g := fun A => 6 * A.val i j ^ 2)
          (integrable_const _) (ogInt ((hc.pow 2).const_mul 6))
      _ = _ := by rw [integral_const_mul, ogEntrySecond]; simp [div_eq_mul_inv]
  have hright : (∫ A : OG ι, ((1-A.val i j)^4+(1+A.val i j)^4)/2 ∂ogHaar ι) =
      ∫ A : OG ι, (1-A.val i j)^4 ∂ogHaar ι := by
    rw [integral_div]
    have hsum := integral_add (μ := ogHaar ι) (f := fun A : OG ι => (1-A.val i j)^4)
      (g := fun A => (1+A.val i j)^4)
      (ogInt ((continuous_const.sub hc).pow 4)) (ogInt ((continuous_const.add hc).pow 4))
    rw [hsum, hh]
    ring
  exact hleft ▸ hright ▸ hmono

open Polynomial

lemma expModeIntegral (m : ℤ) :
    (∫ x : ℝ in 0..(2*Real.pi), Complex.exp ((m : ℂ)*Complex.I*(x : ℂ))) =
      if m = 0 then ((2*Real.pi : ℝ) : ℂ) else (0 : ℂ) := by
  by_cases hm : m = 0
  · subst m
    simp
  · have hc : (m : ℂ)*Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc, if_neg hm]
    have he : (m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
    rw [he, Complex.exp_int_mul_two_pi_mul_I]
    simp

lemma polyCircle (p : ℂ[X]) :
    ‖p.eval 1‖ ≤ (p.natDegree + 1 : ℝ) *
      circleAverage (fun x => ‖p.eval (Complex.exp ((x : ℂ)*Complex.I))‖) := by
  let S := Finset.range (p.natDegree + 1)
  let Z : ℝ → ℂ := fun x => Complex.exp ((x : ℂ)*Complex.I)
  let v : ℝ → ℝ := fun x => ‖p.eval (Z x)‖
  have hv : Continuous v := by
    exact (p.continuous.comp (Complex.continuous_exp.comp
      (Complex.continuous_ofReal.mul continuous_const))).norm
  have hpi : 0 < 2*Real.pi := by positivity
  have hcoeff (j : ℕ) (hj : j ∈ S) : ‖p.coeff j‖ ≤ circleAverage v := by
    let W : ℝ → ℂ := fun x => Complex.exp (-(j : ℂ)*Complex.I*(x : ℂ))
    have hm (i : ℕ) (x : ℝ) :
        p.coeff i * Z x ^ i * W x =
          p.coeff i * Complex.exp (((i : ℤ) - (j : ℤ) : ℤ) * Complex.I * (x : ℂ)) := by
      unfold Z W
      rw [← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
      push_cast
      congr 2
      ring
    have hex (x : ℝ) : p.eval (Z x) * W x =
        ∑ i ∈ S, p.coeff i *
          Complex.exp (((i : ℤ) - (j : ℤ) : ℤ) * Complex.I * (x : ℂ)) := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => hm i x
    have hi : (∫ x : ℝ in 0..(2*Real.pi), p.eval (Z x)*W x) =
        p.coeff j * (2*Real.pi : ℝ) := by
      simp_rw [hex]
      rw [intervalIntegral.integral_finset_sum]
      · simp_rw [intervalIntegral.integral_const_mul, expModeIntegral, sub_eq_zero,
          Int.ofNat_inj]
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij
          simp [hij]
        · exact fun h => (h hj).elim
      · intro i _
        exact (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
    have hw (x : ℝ) : ‖W x‖ = 1 := by
      have hh : -(j : ℂ)*Complex.I*(x : ℂ) = (((-(j : ℝ))*x : ℝ) : ℂ)*Complex.I := by
        push_cast
        ring
      unfold W
      rw [hh]
      exact Complex.norm_exp_ofReal_mul_I _
    have hnorm := intervalIntegral.norm_integral_le_integral_norm
      (μ := volume) (f := fun x : ℝ => p.eval (Z x)*W x) hpi.le
    rw [hi, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi] at hnorm
    simp only [norm_mul, hw, mul_one] at hnorm
    exact (le_div_iff₀ hpi).mpr hnorm
  calc
    ‖p.eval 1‖ = ‖∑ j ∈ S, p.coeff j‖ := by rw [Polynomial.eval_eq_sum_range]; simp [S]
    _ ≤ ∑ j ∈ S, ‖p.coeff j‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ S, circleAverage v := Finset.sum_le_sum hcoeff
    _ = _ := by simp [S, v, Z]

noncomputable def ogPoly {n : ℕ} (A : OG (Fin n)) : ℂ[X] :=
  (1 - (X : ℂ[X]) • A.val.map (fun x => C (x : ℂ))).det

lemma ogPoly_eval {n : ℕ} (A : OG (Fin n)) (z : ℂ) :
    (ogPoly A).eval z = (1 - z • A.val.map ((↑) : ℝ → ℂ)).det := by
  let e := Polynomial.evalRingHom z
  change e (ogPoly A) = _
  rw [ogPoly, e.map_det]
  congr 1
  ext i j
  simp [e, RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    apply_ite]
  ring

lemma ogPoly_degree {n : ℕ} (A : OG (Fin n)) : (ogPoly A).natDegree ≤ n := by
  unfold ogPoly
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  have hh (i : Fin n) : ((1 - (X : ℂ[X]) •
        A.val.map (fun x => C (x : ℂ))) (σ i) i).natDegree ≤ 1 := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp [Matrix.one_apply, apply_ite]
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  have hp := Polynomial.natDegree_prod_le Finset.univ
    (fun i => (1 - (X : ℂ[X]) • A.val.map (fun x => C (x : ℂ))) (σ i) i)
  have hs : (∑ i : Fin n, ((1 - (X : ℂ[X]) • A.val.map
       (fun x => C (x : ℂ))) (σ i) i).natDegree) ≤ n := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hh i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simpa [h] using hp.trans hs

lemma ogAverageLower {n : ℕ} (A : OG (Fin n)) :
    |(1-A.val).det| ≤ (n+1 : ℝ) * circleAverage (charModulus A) := by
  have h := polyCircle (ogPoly A)
  simp_rw [ogPoly_eval] at h
  change _ ≤ _ * circleAverage (charModulus A) at h
  have he : (1 - (1 : ℂ) • A.val.map ((↑) : ℝ → ℂ)).det = ((1-A.val).det : ℂ) := by
    rw [one_smul]
    change _ = Complex.ofRealHom ((1-A.val).det)
    rw [Complex.ofRealHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j <;> simp [RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.one_apply, hij]
  rw [he, Complex.norm_real, Real.norm_eq_abs] at h
  have hnon : 0 ≤ circleAverage (charModulus A) := by
    apply div_nonneg
    · exact intervalIntegral.integral_nonneg (by positivity) (fun _ _ => norm_nonneg _)
    · positivity
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (ogPoly_degree A)) hnon)

lemma ogMoment_nonneg (ι : Type) [Fintype ι] [DecidableEq ι] :
    0 ≤ ogMoment ι := integral_nonneg fun _ => by positivity

noncomputable def ogProd (x : ℝ) : ℝ :=
  (x+1)*(x+2)*(x+3)*(x+4)*(x+5)*(x+6)/720

lemma ogMoment_bound (n : ℕ) : ogProd (n : ℝ) ≤ ogMoment (Fin n) := by
  induction n with
  | zero =>
    have h (A : OG (Fin 0)) : (1-A.val).det ^ 4 = 1 := by simp
    norm_num [ogProd, ogMoment, h]
  | succ n ih =>
    let e : Fin (n+1) ≃ Fin 1 ⊕ Fin n :=
      (finCongr (Nat.add_comm n 1)).trans finSumFinEquiv.symm
    rw [ogRecurrence e]
    have hm := ogEntryFourth (e.symm (Sum.inl 0)) (e.symm (Sum.inl 0))
    simp only [Fintype.card_fin, Nat.cast_succ] at hm
    have hn : (0 : ℝ) < (n : ℝ)+1 := by positivity
    have he : ogProd ((n : ℝ)+1) = (1 + 6 / ((n : ℝ)+1)) * ogProd (n : ℝ) := by
      unfold ogProd
      field_simp
      <;> ring
    rw [Nat.cast_succ, he]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans
      (mul_le_mul_of_nonneg_right hm (ogMoment_nonneg (Fin n)))

lemma ogCharCont (n : ℕ) :
    Continuous (Function.uncurry (@charModulus n)) := by
  have hm : Continuous (fun p : OG (Fin n) × ℝ => p.1.val.map ((↑) : ℝ → ℂ)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact Complex.continuous_ofReal.comp
      ((continuous_apply j).comp ((continuous_apply i).comp
        ((continuous_subtype_val : Continuous (fun A : OG (Fin n) => A.val)).comp continuous_fst)))
  have hz : Continuous (fun p : OG (Fin n) × ℝ =>
      Complex.exp ((p.2 : ℂ)*Complex.I)) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hc : Continuous (fun p : OG (Fin n) × ℝ =>
      Complex.exp ((p.2 : ℂ)*Complex.I) • p.1.val.map ((↑) : ℝ → ℂ)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact hz.mul ((continuous_apply j).comp ((continuous_apply i).comp hm))
  exact (continuous_const.sub hc).matrix_det.norm

noncomputable def ogCircleMoment (n : ℕ) : ℝ :=
  ∫ A : OG (Fin n), circleAverage (charModulus A) ^ (4 : ℕ) ∂ogHaar (Fin n)

lemma ogCircleBound (n : ℕ) : ((n : ℝ)+1)^2/720 ≤ ogCircleMoment n := by
  have hC : Continuous (fun A : OG (Fin n) => circleAverage (charModulus A)) := by
    unfold circleAverage
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (ogCharCont n) continuous_const).div_const _
  have hn : (0 : ℝ) < (n : ℝ)+1 := by positivity
  have h (A : OG (Fin n)) :
      (1-A.val).det ^ 4 ≤ ((n : ℝ)+1)^4 * circleAverage (charModulus A)^4 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (ogAverageLower A) 4
    rw [mul_pow] at hh
    rwa [show |(1-A.val).det|^4 = (1-A.val).det^4 by
      rw [show 4 = 2*2 by decide, pow_mul, pow_mul, sq_abs]] at hh
  have hi := integral_mono (ogInt (ogDetCont.pow 4)) (ogInt ((hC.pow 4).const_mul (((n : ℝ)+1)^4))) h
  change ogMoment (Fin n) ≤ (∫ A : OG (Fin n),
    ((n : ℝ)+1)^4 * circleAverage (charModulus A)^4 ∂ogHaar (Fin n)) at hi
  rw [integral_const_mul] at hi
  change ogMoment (Fin n) ≤ ((n : ℝ)+1)^4 * ogCircleMoment n at hi
  have hprod : ((n : ℝ)+1)^6/720 ≤ ogProd (n : ℝ) := by
    unfold ogProd
    gcongr
    calc
      ((n : ℝ)+1)^6 = ((n : ℝ)+1)*((n : ℝ)+1)*((n : ℝ)+1)*((n : ℝ)+1)*((n : ℝ)+1)*((n : ℝ)+1) := by ring
      _ ≤ _ := by gcongr <;> linarith
  have hh := hprod.trans ((ogMoment_bound n).trans hi)
  apply (le_of_mul_le_mul_left _ (pow_pos hn 4))
  calc
    ((n : ℝ)+1)^4 * (((n : ℝ)+1)^2/720) = ((n : ℝ)+1)^6/720 := by ring
    _ ≤ _ := hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2012_15851.main) := by
  intro h
  have hs : Real.sqrt (4 : ℝ) = 2 := by
    convert Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num) using 1 <;> norm_num
  have ht := h (fun n => ogHaar (Fin n)) (fun n => ogProbability (Fin n))
    (fun n => ogLeft (Fin n)) 4 (by norm_num)
  rw [hs] at ht
  norm_num [Real.rpow_natCast] at ht
  change Tendsto (fun n : ℕ => ogCircleMoment n / ((n : ℝ)*Real.log n))
    atTop (𝓝 (constant 4)) at ht
  have hl : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    (Asymptotics.isLittleO_iff_tendsto (fun x hx => by simpa using congrArg Real.log hx)).mp
      Real.isLittleO_log_id_atTop
  have hzero := ht.mul (hl.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  simp only [mul_zero] at hzero
  have he : ∀ᶠ n : ℕ in atTop, (1 : ℝ)/720 ≤
      (ogCircleMoment n / ((n : ℝ)*Real.log n)) * (Real.log n / n) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
    have hlog := Real.log_pos hn'
    have hnp : (0 : ℝ) < (n : ℝ) := by linarith
    have heq : ogCircleMoment n / ((n : ℝ)*Real.log n) * (Real.log n / n) =
        ogCircleMoment n / (n : ℝ)^2 := by
      field_simp
    rw [heq, le_div_iff₀ (by positivity)]
    calc
      _ ≤ ((n : ℝ)+1)^2/720 := by nlinarith
      _ ≤ _ := ogCircleBound n
  have hh := le_of_tendsto_of_tendsto tendsto_const_nhds hzero he
  norm_num at hh
