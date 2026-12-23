import OMAStatements.S_mo_66904

-- Problem: Infimum over all vector-valued L^2 spaces
-- Upstream: formal-conjectures statements/mo-66904.lean:0 (declaration OMA.S_mo_66904.main)
-- Credit: @queelius (Alexander Richard Towell)

namespace OMA_mo_66904

open OMA.S_mo_66904 MeasureTheory
open scoped BigOperators RealInnerProductSpace Pointwise

universe u v

/-! ### Helper lemmas for quadratic forms, Parseval frames, and L^2 isometries -/

private def quadForm {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (w : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j

private def outerProd {d : ℕ} (w : Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => w i * w j

private def eyeFun (d : ℕ) : Fin d → Fin d → ℝ :=
  fun i j => if i = j then 1 else 0

private lemma linearMap_expand {d : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) (w : Fin d → ℝ) :
    T w = ∑ i : Fin d, w i • T (Pi.single i 1) := by
  have hw : w = ∑ i : Fin d, w i • Pi.single (M := fun _ => ℝ) i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  simp [map_sum, map_smul]

private lemma isParsevalFrame_std (d : ℕ) :
    IsParsevalFrame (fun k : Fin d => Pi.single (M := fun _ => ℝ) k (1 : ℝ)) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    rw [Finset.sum_eq_single i]
    · simp [Pi.single_apply]
    · intro k _ hki
      simp [Pi.single_apply, Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · rw [if_neg hij]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hki : k = i
    · subst hki; simp [Pi.single_apply, hij]
    · simp [Pi.single_apply, Ne.symm hki]

private lemma primalSet_nonempty {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    {s : ℝ | ∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
      IsParsevalFrame v ∧ s = ∑ k : Fin N, ‖T (v k)‖ ^ 2}.Nonempty :=
  ⟨∑ k : Fin d, ‖T (Pi.single k 1)‖ ^ 2, d, fun k => Pi.single k 1, isParsevalFrame_std d, rfl⟩

private lemma primalSet_bddBelow {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    BddBelow {s : ℝ | ∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
      IsParsevalFrame v ∧ s = ∑ k : Fin N, ‖T (v k)‖ ^ 2} := by
  refine ⟨0, ?_⟩
  rintro s ⟨N, v, _, rfl⟩
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

private lemma infL2Sq_nonneg {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) : 0 ≤ infL2Sq T := by
  apply Real.sInf_nonneg
  rintro s ⟨N, v, _, rfl⟩
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

private lemma infL2Sq_le_of_parseval {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) (v : Fin N → Fin d → ℝ) (hv : IsParsevalFrame v) :
    infL2Sq T ≤ ∑ k : Fin N, ‖T (v k)‖ ^ 2 :=
  csInf_le (primalSet_bddBelow T) ⟨N, v, hv, rfl⟩

private lemma trace_le_sum_parseval {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : ∀ w : Fin d → ℝ, quadForm M w ≤ ‖T w‖ ^ 2)
    (v : Fin N → Fin d → ℝ) (hv : IsParsevalFrame v) :
    M.trace ≤ ∑ k : Fin N, ‖T (v k)‖ ^ 2 := by
  have h1 : ∑ k : Fin N, quadForm M (v k) ≤ ∑ k : Fin N, ‖T (v k)‖ ^ 2 :=
    Finset.sum_le_sum fun k _ => hM (v k)
  have h2 : ∑ k : Fin N, quadForm M (v k) = M.trace := by
    unfold quadForm
    calc
      ∑ k : Fin N, ∑ i : Fin d, ∑ j : Fin d, M i j * v k i * v k j
          = ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin N, M i j * (v k i * v k j) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i : Fin d, ∑ j : Fin d, M i j * (∑ k : Fin N, v k i * v k j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
      _ = ∑ i : Fin d, ∑ j : Fin d, M i j * (if i = j then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hv i j]
      _ = ∑ i : Fin d, M i i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [Finset.sum_ite_eq]
      _ = M.trace := rfl
  linarith

private lemma dualSet_nonempty {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    {t : ℝ | ∃ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm ∧
      (∀ w : Fin d → ℝ, ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j ≤ ‖T w‖ ^ 2) ∧
      t = M.trace}.Nonempty := by
  refine ⟨0, 0, Matrix.isSymm_zero, ?_, by simp⟩
  intro w
  simp [sq_nonneg]

private lemma dualSet_bddAbove {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    BddAbove {t : ℝ | ∃ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm ∧
      (∀ w : Fin d → ℝ, ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j ≤ ‖T w‖ ^ 2) ∧
      t = M.trace} := by
  refine ⟨∑ k : Fin d, ‖T (Pi.single k 1)‖ ^ 2, ?_⟩
  rintro t ⟨M, _, hM, rfl⟩
  exact trace_le_sum_parseval T M hM (fun k => Pi.single k 1) (isParsevalFrame_std d)

private lemma le_dualSupSq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) (M : Matrix (Fin d) (Fin d) ℝ) (hsym : M.IsSymm)
    (hM : ∀ w : Fin d → ℝ, ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j ≤ ‖T w‖ ^ 2) :
    M.trace ≤ dualSupSq T :=
  le_csSup (dualSet_bddAbove T) ⟨M, hsym, hM, rfl⟩

private lemma dualSupSq_le_infL2Sq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) : dualSupSq T ≤ infL2Sq T := by
  apply csSup_le (dualSet_nonempty T)
  rintro t ⟨M, _, hM, rfl⟩
  apply le_csInf (primalSet_nonempty T)
  rintro s ⟨N, v, hv, rfl⟩
  exact trace_le_sum_parseval T M hM v hv

private lemma integrable_norm_sq_of_isL2Isometry {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (F : Ω → Fin d → ℝ) (hF : IsL2Isometry μ F)
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    Integrable (fun ω => ‖T (F ω)‖ ^ 2) μ := by
  have hmeas : AEStronglyMeasurable (fun ω => ‖T (F ω)‖ ^ 2) μ := by
    have hT : AEStronglyMeasurable (fun ω => T (F ω)) μ := by
      have hEq : (fun ω => T (F ω)) = fun ω => ∑ i : Fin d, F ω i • T (Pi.single i 1) := by
        ext ω; exact linearMap_expand T (F ω)
      rw [hEq]
      exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hF.1 i).aestronglyMeasurable.smul_const (T (Pi.single i 1))
    exact hT.norm.pow 2
  have hdom : Integrable (fun ω => (d : ℝ) * ∑ i : Fin d, (F ω i * F ω i) * ‖T (Pi.single i 1)‖ ^ 2) μ := by
    apply Integrable.const_mul
    apply integrable_finset_sum
    intro i _
    exact (MemLp.integrable_mul (hF.1 i) (hF.1 i)).mul_const _
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖T (F ω)‖ ≤ ∑ i : Fin d, |F ω i| * ‖T (Pi.single i 1)‖ := by
    rw [linearMap_expand T (F ω)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
  have h2 : ‖T (F ω)‖ ^ 2 ≤ (∑ i : Fin d, |F ω i| * ‖T (Pi.single i 1)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h3 : (∑ i : Fin d, |F ω i| * ‖T (Pi.single i 1)‖) ^ 2 ≤
      (Finset.univ : Finset (Fin d)).card * ∑ i : Fin d, (|F ω i| * ‖T (Pi.single i 1)‖) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  refine h2.trans (h3.trans ?_)
  simp only [Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (Nat.cast_nonneg d)
  rw [mul_pow, sq_abs, sq]

private lemma dualSupSq_le_integral_of_isL2Isometry {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure Ω) (F : Ω → Fin d → ℝ) (hF : IsL2Isometry μ F)
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    dualSupSq T ≤ ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ := by
  have hintT := integrable_norm_sq_of_isL2Isometry μ F hF T
  apply csSup_le (dualSet_nonempty T)
  rintro t ⟨M, _, hM, rfl⟩
  have hintQ : Integrable (fun ω => ∑ i : Fin d, ∑ j : Fin d, M i j * F ω i * F ω j) μ := by
    apply integrable_finset_sum
    intro i _
    apply integrable_finset_sum
    intro j _
    have hmul := MemLp.integrable_mul (hF.1 i) (hF.1 j)
    simpa [mul_assoc] using hmul.const_mul (M i j)
  have hle : ∫ ω, (∑ i : Fin d, ∑ j : Fin d, M i j * F ω i * F ω j) ∂μ ≤
      ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ :=
    integral_mono hintQ hintT (fun ω => hM (F ω))
  have hint_eq : ∫ ω, (∑ i : Fin d, ∑ j : Fin d, M i j * F ω i * F ω j) ∂μ = M.trace := by
    rw [integral_finset_sum]
    · calc
        ∑ i : Fin d, ∫ ω, (∑ j : Fin d, M i j * F ω i * F ω j) ∂μ
            = ∑ i : Fin d, ∑ j : Fin d, ∫ ω, M i j * (F ω i * F ω j) ∂μ := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [integral_finset_sum]
                · refine Finset.sum_congr rfl fun j _ => ?_
                  simp only [mul_assoc]
                · intro j _
                  simpa [mul_assoc] using (MemLp.integrable_mul (hF.1 i) (hF.1 j)).const_mul (M i j)
        _ = ∑ i : Fin d, ∑ j : Fin d, M i j * ∫ ω, F ω i * F ω j ∂μ := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                exact integral_const_mul _ _
        _ = ∑ i : Fin d, ∑ j : Fin d, M i j * (if i = j then (1 : ℝ) else 0) := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [hF.2 i j]
        _ = ∑ i : Fin d, M i i := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [Finset.sum_ite_eq]
        _ = M.trace := rfl
    · intro i _
      apply integrable_finset_sum
      intro j _
      simpa [mul_assoc] using (MemLp.integrable_mul (hF.1 i) (hF.1 j)).const_mul (M i j)
  linarith

private lemma integrable_count_fin {N : ℕ} (f : Fin N → ℝ) : Integrable f Measure.count :=
  integrable_count_iff.mpr (hasSum_fintype (fun k => ‖f k‖)).summable

private lemma isL2Isometry_count_of_parseval {d N : ℕ} (v : Fin N → Fin d → ℝ)
    (hv : IsParsevalFrame v) :
    IsL2Isometry Measure.count v := by
  constructor
  · intro i
    refine (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (measurable_of_finite _))).2
      (integrable_count_fin _)
  · intro i j
    rw [integral_count]
    exact hv i j

/-! ### Strong duality and finite Parseval frame attainment via compact convex hull -/

private def unitSphereL2 (d : ℕ) : Set (Fin d → ℝ) :=
  {u | ∑ i : Fin d, u i ^ 2 = 1}

private lemma isCompact_unitSphereL2 (d : ℕ) : IsCompact (unitSphereL2 d) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have hc : Continuous (fun u : Fin d → ℝ => ∑ i : Fin d, u i ^ 2) :=
      continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2
    exact isClosed_eq hc continuous_const
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Fin d → ℝ)]
    refine ⟨1, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs]
    have hle : u i ^ 2 ≤ ∑ j : Fin d, u j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (u j)) (Finset.mem_univ i)
    rw [hu] at hle
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (u i)]

private lemma isCompact_convexHull_of_isCompact {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [FiniteDimensional ℝ V]
    {K : Set V} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  by_cases hne : K.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    set m := Module.finrank ℝ V + 1
    let S : Set ((Fin m → ℝ) × (Fin m → V)) :=
      stdSimplex ℝ (Fin m) ×ˢ Set.pi Set.univ (fun _ : Fin m => K)
    have hS : IsCompact S := (isCompact_stdSimplex ℝ (Fin m)).prod (isCompact_univ_pi fun _ => hK)
    let g : (Fin m → ℝ) × (Fin m → V) → V := fun p => ∑ i : Fin m, p.1 i • p.2 i
    have hg : Continuous g :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
    have hEq : convexHull ℝ K = g '' S := by
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨ι, hfin, z, w, hzK, haff, hw0, hw1, hwx⟩ := eq_pos_convex_span_of_mem_convexHull hx
        have hcard : Fintype.card ι ≤ m := by
          by_cases hι : Nonempty ι
          · classical
            obtain ⟨i0⟩ := hι
            have hlin : LinearIndependent ℝ (fun i : {i : ι // i ≠ i0} => z i.1 -ᵥ z i0) :=
              (affineIndependent_iff_linearIndependent_vsub ℝ z i0).mp haff
            have hle := hlin.fintype_card_le_finrank
            have hcard_sub : Fintype.card {i : ι // i ≠ i0} + 1 = Fintype.card ι := by
              rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
              exact Nat.sub_add_cancel (Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨i0⟩))
            omega
          · have : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hι)
            omega
        let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
        let w' : Fin m → ℝ := fun i =>
          if hi : i.val < Fintype.card ι then w (e ⟨i.val, hi⟩) else 0
        let z' : Fin m → V := fun i =>
          if hi : i.val < Fintype.card ι then z (e ⟨i.val, hi⟩) else x0
        refine ⟨(w', z'), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro i
          simp only [w']
          split_ifs with hi
          · exact le_of_lt (hw0 (e ⟨i.val, hi⟩))
          · exact le_refl 0
        · have hsum_w : ∑ i : Fin m, w' i = ∑ j : Fin (Fintype.card ι), w (e j) := by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i : Fin m => i.val < Fintype.card ι))]
            · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro i₁ _ i₂ _ h; ext; simpa using congrArg Fin.val h
              · intro j _
                refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard⟩, ?_, by ext; rfl⟩
                simp [j.isLt]
              · intro i hi
                have hlt : i.val < Fintype.card ι := (Finset.mem_filter.mp hi).2
                simp [w', hlt]
            · intro i _ hi
              have hnot : ¬ i.val < Fintype.card ι := by simpa using hi
              simp [w', hnot]
          rw [hsum_w, Fintype.sum_equiv e _ w (fun _ => rfl), hw1]
        · intro i _
          simp only [z']
          split_ifs with hi
          · exact hzK (Set.mem_range_self _)
          · exact hx0
        · simp only [g]
          have hsum_g : ∑ i : Fin m, w' i • z' i = ∑ j : Fin (Fintype.card ι), w (e j) • z (e j) := by
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun i : Fin m => i.val < Fintype.card ι))]
            · refine Finset.sum_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro i₁ _ i₂ _ h; ext; simpa using congrArg Fin.val h
              · intro j _
                refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard⟩, ?_, by ext; rfl⟩
                simp [j.isLt]
              · intro i hi
                have hlt : i.val < Fintype.card ι := (Finset.mem_filter.mp hi).2
                simp [w', z', hlt]
            · intro i _ hi
              have hnot : ¬ i.val < Fintype.card ι := by simpa using hi
              simp [w', hnot]
          rw [hsum_g, Fintype.sum_equiv e _ (fun y : ι => w y • z y) (fun _ => rfl), hwx]
      · rintro _ ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
        exact (convex_convexHull ℝ K).sum_mem (fun i _ => hw0 i) hw1
          (fun i _ => subset_convexHull ℝ K (hz i (Set.mem_univ i)))
    rw [hEq]
    exact hS.image hg
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, convexHull_empty]
    exact isCompact_empty

private lemma mem_scale_convexHull_iff_parseval {d : ℕ} (hd : 0 < d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) (s : ℝ) :
    let Φ : (Fin d → ℝ) → (Fin d → Fin d → ℝ) × ℝ := fun u => (outerProd u, ‖T u‖ ^ 2)
    let C : Set ((Fin d → Fin d → ℝ) × ℝ) := (d : ℝ) • convexHull ℝ (Φ '' unitSphereL2 d)
    (eyeFun d, s) ∈ C ↔
      ∃ (N : ℕ) (v : Fin N → Fin d → ℝ), IsParsevalFrame v ∧ s = ∑ k : Fin N, ‖T (v k)‖ ^ 2 := by
  intro Φ C
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  constructor
  · rintro ⟨p, hp, hdp⟩
    rw [convexHull_eq] at hp
    rcases hp with ⟨ι, t, w, z, hw0, hw1, hz, hcomb⟩
    rw [Finset.centerMass, hw1, inv_one, one_smul] at hcomb
    choose u hu hu_eq using fun i (hi : i ∈ t) => hz i hi
    let N := t.card
    let e : Fin N ≃ t := t.equivFin.symm
    let v : Fin N → Fin d → ℝ := fun k =>
      Real.sqrt ((d : ℝ) * w (e k).1) • u (e k).1 (e k).2
    refine ⟨N, v, ?_, ?_⟩
    · intro i j
      have hM : (d : ℝ) • (∑ x ∈ t, w x • (z x).1) = eyeFun d := by
        have := congrArg Prod.fst hdp
        simpa [← hcomb, Prod.fst_sum] using this
      have hij : ((d : ℝ) • (∑ x ∈ t, w x • (z x).1)) i j = eyeFun d i j :=
        congrFun (congrFun hM i) j
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, eyeFun] at hij
      rw [← hij, Finset.mul_sum]
      calc
        ∑ k : Fin N, v k i * v k j
            = ∑ k : Fin N, (d : ℝ) * (w (e k).1 * (u (e k).1 (e k).2 i * u (e k).1 (e k).2 j)) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                have hnonneg : 0 ≤ (d : ℝ) * w (e k).1 := mul_nonneg hd_pos.le (hw0 _ (e k).2)
                simp only [v, Pi.smul_apply, smul_eq_mul]
                calc
                  Real.sqrt ((d : ℝ) * w (e k).1) * u (e k).1 (e k).2 i *
                      (Real.sqrt ((d : ℝ) * w (e k).1) * u (e k).1 (e k).2 j)
                      = (Real.sqrt ((d : ℝ) * w (e k).1) * Real.sqrt ((d : ℝ) * w (e k).1)) *
                          (u (e k).1 (e k).2 i * u (e k).1 (e k).2 j) := by ring
                  _ = (d : ℝ) * w (e k).1 * (u (e k).1 (e k).2 i * u (e k).1 (e k).2 j) := by
                          rw [Real.mul_self_sqrt hnonneg]
                  _ = (d : ℝ) * (w (e k).1 * (u (e k).1 (e k).2 i * u (e k).1 (e k).2 j)) := by ring
        _ = ∑ x : t, (d : ℝ) * (w x.1 * (z x.1).1 i j) := by
                refine Fintype.sum_equiv e _ _ fun k => ?_
                have hzx := hu_eq (e k).1 (e k).2
                have : (z (e k).1).1 i j = u (e k).1 (e k).2 i * u (e k).1 (e k).2 j := by
                  rw [← hzx]; rfl
                rw [this]
        _ = ∑ x ∈ t, (d : ℝ) * (w x * (z x).1 i j) :=
                Finset.sum_coe_sort t (fun x => (d : ℝ) * (w x * (z x).1 i j))
    · have hs : (d : ℝ) * (∑ x ∈ t, w x * (z x).2) = s := by
        have := congrArg Prod.snd hdp
        simpa [← hcomb, Prod.snd_sum, smul_eq_mul] using this
      rw [← hs, Finset.mul_sum]
      symm
      calc
        ∑ k : Fin N, ‖T (v k)‖ ^ 2
            = ∑ k : Fin N, (d : ℝ) * (w (e k).1 * ‖T (u (e k).1 (e k).2)‖ ^ 2) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                have hnonneg : 0 ≤ (d : ℝ) * w (e k).1 := mul_nonneg hd_pos.le (hw0 _ (e k).2)
                simp only [v, map_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
                  Real.sq_sqrt hnonneg]
                ring
        _ = ∑ x : t, (d : ℝ) * (w x.1 * (z x.1).2) := by
                refine Fintype.sum_equiv e _ _ fun k => ?_
                have hzx := hu_eq (e k).1 (e k).2
                have : (z (e k).1).2 = ‖T (u (e k).1 (e k).2)‖ ^ 2 := by
                  rw [← hzx]
                rw [this]
        _ = ∑ x ∈ t, (d : ℝ) * (w x * (z x).2) :=
                Finset.sum_coe_sort t (fun x => (d : ℝ) * (w x * (z x).2))
  · rintro ⟨N, v, hv, rfl⟩
    let r2 : Fin N → ℝ := fun k => ∑ i : Fin d, v k i ^ 2
    let t : Finset (Fin N) := Finset.univ.filter (fun k => 0 < r2 k)
    have hr2_nonneg : ∀ k, 0 ≤ r2 k := fun k => Finset.sum_nonneg fun i _ => sq_nonneg _
    have hr2_sum : ∑ k : Fin N, r2 k = d := by
      calc
        ∑ k : Fin N, ∑ i : Fin d, v k i ^ 2
            = ∑ i : Fin d, ∑ k : Fin N, v k i * v k i := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => sq _
        _ = ∑ i : Fin d, (1 : ℝ) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simpa using hv i i
        _ = d := by simp
    have hzero : ∀ k, k ∉ t → v k = 0 := by
      intro k hk
      simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hk
      have h0 : ∑ i : Fin d, v k i ^ 2 = 0 := le_antisymm hk (hr2_nonneg k)
      ext i
      have hi : v k i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (v k j)).mp h0 i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    let w : Fin N → ℝ := fun k => r2 k / (d : ℝ)
    let u : Fin N → Fin d → ℝ := fun k => (Real.sqrt (r2 k))⁻¹ • v k
    refine ⟨∑ k ∈ t, w k • Φ (u k), ?_, ?_⟩
    · rw [convexHull_eq]
      have hw1 : ∑ k ∈ t, w k = 1 := by
        rw [← Finset.sum_div]
        have hsum_t : ∑ k ∈ t, r2 k = ∑ k : Fin N, r2 k := by
          refine Finset.sum_subset (Finset.subset_univ t) fun k _ hk => ?_
          have hvk := hzero k hk
          simp [r2, hvk]
        rw [hsum_t, hr2_sum, div_self hd_pos.ne']
      refine ⟨Fin N, t, w, fun k => Φ (u k), ?_, hw1, ?_, by rw [Finset.centerMass, hw1, inv_one, one_smul]⟩
      · intro k _; exact div_nonneg (hr2_nonneg k) hd_pos.le
      · intro k hk
        refine ⟨u k, ?_, rfl⟩
        have hpos : 0 < r2 k := (Finset.mem_filter.mp hk).2
        show ∑ i : Fin d, ((Real.sqrt (r2 k))⁻¹ * v k i) ^ 2 = 1
        calc
          ∑ i : Fin d, ((Real.sqrt (r2 k))⁻¹ * v k i) ^ 2
              = (r2 k)⁻¹ * ∑ i : Fin d, v k i ^ 2 := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [mul_pow, inv_pow, Real.sq_sqrt hpos.le]
          _ = (r2 k)⁻¹ * r2 k := rfl
          _ = 1 := inv_mul_cancel₀ hpos.ne'
    · refine Prod.ext ?_ ?_
      · ext i j
        simp only [Prod.smul_fst, Prod.fst_sum, Pi.smul_apply, Finset.sum_apply,
          smul_eq_mul, eyeFun, Φ, outerProd]
        rw [Finset.mul_sum]
        calc
          ∑ k ∈ t, (d : ℝ) * (w k * (u k i * u k j))
              = ∑ k ∈ t, v k i * v k j := by
                  refine Finset.sum_congr rfl fun k hk => ?_
                  have hpos : 0 < r2 k := (Finset.mem_filter.mp hk).2
                  simp only [w, u, Pi.smul_apply, smul_eq_mul]
                  field_simp [hd_pos.ne', hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
                  rw [Real.sq_sqrt hpos.le]
          _ = ∑ k : Fin N, v k i * v k j := by
                  refine Finset.sum_subset (Finset.subset_univ t) fun k _ hk => ?_
                  simp [hzero k hk]
          _ = if i = j then 1 else 0 := hv i j
      · simp only [Prod.smul_snd, Prod.snd_sum, smul_eq_mul, Φ]
        rw [Finset.mul_sum]
        calc
          ∑ k ∈ t, (d : ℝ) * (w k * ‖T (u k)‖ ^ 2)
              = ∑ k ∈ t, ‖T (v k)‖ ^ 2 := by
                  refine Finset.sum_congr rfl fun k hk => ?_
                  have hpos : 0 < r2 k := (Finset.mem_filter.mp hk).2
                  simp only [w, u, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
                    mul_pow, inv_pow, Real.sq_sqrt hpos.le]
                  field_simp [hd_pos.ne', hpos.ne']
          _ = ∑ k : Fin N, ‖T (v k)‖ ^ 2 := by
                  refine Finset.sum_subset (Finset.subset_univ t) fun k _ hk => ?_
                  simp [hzero k hk]

private lemma linear_functional_decomp {d : ℕ}
    (f : ((Fin d → Fin d → ℝ) × ℝ) →L[ℝ] ℝ) :
    ∃ (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ),
      ∀ (A : Fin d → Fin d → ℝ) (s : ℝ),
        f (A, s) = (∑ i : Fin d, ∑ j : Fin d, M i j * A i j) + c * s := by
  let Eij : Fin d → Fin d → (Fin d → Fin d → ℝ) :=
    fun i j i' j' => if i' = i ∧ j' = j then 1 else 0
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => f (Eij i j, 0)
  let c : ℝ := f (0, 1)
  refine ⟨M, c, fun A s => ?_⟩
  have hA : A = ∑ i : Fin d, ∑ j : Fin d, A i j • Eij i j := by
    ext i' j'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Eij]
    rw [Finset.sum_eq_single i']
    · rw [Finset.sum_eq_single j']
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hj; exact absurd (Finset.mem_univ j') hj
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      simp [Ne.symm hi]
    · intro hi; exact absurd (Finset.mem_univ i') hi
  have hpair : (A, s) = (∑ i : Fin d, ∑ j : Fin d, A i j • (Eij i j, (0 : ℝ))) + s • ((0 : Fin d → Fin d → ℝ), (1 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · ext i' j'
      simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero]
      exact congrFun (congrFun hA i') j'
    · simp [Prod.snd_sum]
  rw [hpair, map_add, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  · rw [map_smul, smul_eq_mul, mul_comm]

private lemma strong_duality_and_attainment {d : ℕ} {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    infL2Sq T = dualSupSq T ∧
    ∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
      IsParsevalFrame v ∧
      IsL2Isometry Measure.count v ∧
      ∑ k : Fin N, ‖T (v k)‖ ^ 2 = infL2Sq T ∧
      ∫ k, ‖T (v k)‖ ^ 2 ∂Measure.count = infL2Sq T := by
  by_cases hd : d = 0
  · subst hd
    have hinf : infL2Sq T = 0 := by
      apply le_antisymm
      · simpa using infL2Sq_le_of_parseval T (fun k : Fin 0 => Fin.elim0 k) (fun i => Fin.elim0 i)
      · exact infL2Sq_nonneg T
    have hdual : dualSupSq T = 0 := by
      apply le_antisymm
      · exact (dualSupSq_le_infL2Sq T).trans hinf.le
      · simpa using le_dualSupSq T 0 Matrix.isSymm_zero (fun w => by simp)
    refine ⟨hinf.trans hdual.symm, 0, fun k => Fin.elim0 k, fun i => Fin.elim0 i, ?_, ?_, ?_⟩
    · exact isL2Isometry_count_of_parseval _ (fun i => Fin.elim0 i)
    · simp [hinf]
    · simp [hinf]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    let Φ : (Fin d → ℝ) → (Fin d → Fin d → ℝ) × ℝ := fun u => (outerProd u, ‖T u‖ ^ 2)
    have hΦ_cont : Continuous Φ := by
      refine Continuous.prodMk ?_ ?_
      · refine continuous_pi fun i => continuous_pi fun j => ?_
        exact (continuous_apply i).mul (continuous_apply j)
      · exact ((LinearMap.continuous_of_finiteDimensional T).norm).pow 2
    have hK_compact : IsCompact (Φ '' unitSphereL2 d) :=
      (isCompact_unitSphereL2 d).image hΦ_cont
    have hHull_compact : IsCompact (convexHull ℝ (Φ '' unitSphereL2 d)) :=
      isCompact_convexHull_of_isCompact hK_compact
    let C : Set ((Fin d → Fin d → ℝ) × ℝ) := (d : ℝ) • convexHull ℝ (Φ '' unitSphereL2 d)
    have hC_compact : IsCompact C := hHull_compact.smul (d : ℝ)
    have hC_closed : IsClosed C := hC_compact.isClosed
    have hC_convex : Convex ℝ C := (convex_convexHull ℝ _).smul (d : ℝ)
    have hslice_eq : {s : ℝ | (eyeFun d, s) ∈ C} =
        {s : ℝ | ∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
          IsParsevalFrame v ∧ s = ∑ k : Fin N, ‖T (v k)‖ ^ 2} := by
      ext s
      exact mem_scale_convexHull_iff_parseval hd_pos T s
    have hslice_closed : IsClosed {s : ℝ | (eyeFun d, s) ∈ C} :=
      hC_closed.preimage (continuous_const.prodMk continuous_id)
    have hinf_mem : (eyeFun d, infL2Sq T) ∈ C := by
      have hne : {s : ℝ | (eyeFun d, s) ∈ C}.Nonempty := by
        rw [hslice_eq]; exact primalSet_nonempty T
      have hbdd : BddBelow {s : ℝ | (eyeFun d, s) ∈ C} := by
        rw [hslice_eq]; exact primalSet_bddBelow T
      have hmem : sInf {s : ℝ | (eyeFun d, s) ∈ C} ∈ {s : ℝ | (eyeFun d, s) ∈ C} :=
        hslice_closed.csInf_mem hne hbdd
      change (eyeFun d, sInf {s : ℝ | (eyeFun d, s) ∈ C}) ∈ C at hmem
      rwa [hslice_eq] at hmem
    have hstrong : infL2Sq T = dualSupSq T := by
      apply le_antisymm _ (dualSupSq_le_infL2Sq T)
      by_contra hlt
      push Not at hlt
      let ε : ℝ := (infL2Sq T - dualSupSq T) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hnotmem : (eyeFun d, infL2Sq T - ε) ∉ C := by
        intro hmem
        have hmem' : infL2Sq T - ε ∈ {s : ℝ | ∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
            IsParsevalFrame v ∧ s = ∑ k : Fin N, ‖T (v k)‖ ^ 2} := by
          rw [← hslice_eq]; exact hmem
        have hle : infL2Sq T ≤ infL2Sq T - ε := csInf_le (primalSet_bddBelow T) hmem'
        linarith
      obtain ⟨f, u, hfu1, hfu2⟩ :=
        geometric_hahn_banach_point_closed hC_convex hC_closed hnotmem
      obtain ⟨M, c, hf_eq⟩ := linear_functional_decomp f
      have hf_lt : f (eyeFun d, infL2Sq T - ε) < f (eyeFun d, infL2Sq T) := hfu1.trans (hfu2 _ hinf_mem)
      rw [hf_eq, hf_eq] at hf_lt
      have hc_pos : 0 < c := by nlinarith
      let M₁ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => -(M i j + M j i) / (2 * c)
      have hM₁_sym : M₁.IsSymm := by
        ext i j; simp [M₁, add_comm]
      have hM₁_tr : M₁.trace = -(∑ i : Fin d, M i i) / c := by
        change ∑ i : Fin d, -(M i i + M i i) / (2 * c) = -(∑ i : Fin d, M i i) / c
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by field_simp [hc_pos.ne']; ring
      have hM₁_quad : ∀ w : Fin d → ℝ,
          quadForm M₁ w = -(∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j) / c := by
        intro w
        unfold quadForm
        have hswap : ∑ i : Fin d, ∑ j : Fin d, M j i * w i * w j =
            ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        calc
          ∑ i : Fin d, ∑ j : Fin d, -(M i j + M j i) / (2 * c) * w i * w j
              = -((∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j) +
                  (∑ i : Fin d, ∑ j : Fin d, M j i * w i * w j)) / (2 * c) := by
                    rw [← Finset.sum_add_distrib]
                    simp only [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
                    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                    field_simp [hc_pos.ne']
          _ = -(∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j) / c := by
                    rw [hswap]; field_simp [hc_pos.ne']; ring
      let δ : ℝ := (M₁.trace - (infL2Sq T - ε)) / (d : ℝ)
      let M₂ : Matrix (Fin d) (Fin d) ℝ := M₁ - δ • (1 : Matrix (Fin d) (Fin d) ℝ)
      have hM₂_sym : M₂.IsSymm := hM₁_sym.sub (Matrix.isSymm_one.smul δ)
      have hM₂_tr : M₂.trace = infL2Sq T - ε := by
        simp only [M₂, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
          Fintype.card_fin, smul_eq_mul, δ]
        field_simp [hd_rpos.ne']
        ring
      have hM₂_unit : ∀ w ∈ unitSphereL2 d, quadForm M₂ w ≤ ‖T w‖ ^ 2 := by
        intro w hw
        have hmemC : (d : ℝ) • Φ w ∈ C :=
          Set.smul_mem_smul_set (subset_convexHull ℝ _ ⟨w, hw, rfl⟩)
        have hlt_w : f (eyeFun d, infL2Sq T - ε) < f ((d : ℝ) • Φ w) := hfu1.trans (hfu2 _ hmemC)
        rw [hf_eq, show (d : ℝ) • Φ w = ((d : ℝ) • outerProd w, (d : ℝ) * ‖T w‖ ^ 2) by rfl,
          hf_eq] at hlt_w
        have h1_sum : ∑ i : Fin d, ∑ j : Fin d, M i j * eyeFun d i j =
            ∑ i : Fin d, M i i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [eyeFun, Finset.sum_ite_eq]
        have h2_sum : ∑ i : Fin d, ∑ j : Fin d, M i j * ((d : ℝ) • outerProd w) i j =
            (d : ℝ) * ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.smul_apply, outerProd, smul_eq_mul]
          ring
        rw [h1_sum, h2_sum] at hlt_w
        have hdiv : (∑ i : Fin d, M i i) / c + (infL2Sq T - ε) <
            (d : ℝ) * ((∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j) / c) + (d : ℝ) * ‖T w‖ ^ 2 := by
          have hmul : ((∑ i : Fin d, M i i) / c + (infL2Sq T - ε)) * c <
              ((d : ℝ) * ((∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j) / c) + (d : ℝ) * ‖T w‖ ^ 2) * c := by
            have hL : ((∑ i : Fin d, M i i) / c + (infL2Sq T - ε)) * c =
                (∑ i : Fin d, M i i) + c * (infL2Sq T - ε) := by
              field_simp [hc_pos.ne']
            have hR : ((d : ℝ) * ((∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j) / c) +
                (d : ℝ) * ‖T w‖ ^ 2) * c =
                (d : ℝ) * (∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j) + c * ((d : ℝ) * ‖T w‖ ^ 2) := by
              field_simp [hc_pos.ne']
            linarith
          exact (mul_lt_mul_iff_left₀ hc_pos).mp hmul
        have hq2 : quadForm M₂ w = quadForm M₁ w - δ := by
          unfold quadForm
          have hsub : ∑ i : Fin d, ∑ j : Fin d,
              (M₁ - δ • (1 : Matrix (Fin d) (Fin d) ℝ)) i j * w i * w j =
              (∑ i : Fin d, ∑ j : Fin d, M₁ i j * w i * w j) -
              δ * (∑ i : Fin d, w i ^ 2) := by
            simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sub_mul,
              Finset.sum_sub_distrib]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Matrix.one_apply, Finset.sum_ite_eq, sq, mul_assoc]
          rw [hsub, hw, mul_one]
        rw [hq2, hM₁_quad w]
        have htr_eq : (∑ i : Fin d, M i i) / c = -M₁.trace := by rw [hM₁_tr]; ring
        rw [htr_eq] at hdiv
        have hgoal : (d : ℝ) * (-(∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j) / c - δ) <
            (d : ℝ) * ‖T w‖ ^ 2 := by
          have hδd : (d : ℝ) * δ = M₁.trace - (infL2Sq T - ε) := by
            simp only [δ]; field_simp [hd_rpos.ne']
          have hneg : -(∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j) / c =
              -((∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j) / c) := neg_div _ _
          rw [hneg]
          nlinarith
        exact le_of_lt ((mul_lt_mul_iff_right₀ hd_rpos).mp hgoal)
      have hM₂_all : ∀ w : Fin d → ℝ,
          ∑ i : Fin d, ∑ j : Fin d, M₂ i j * w i * w j ≤ ‖T w‖ ^ 2 := by
        intro w
        by_cases hw : ∑ i : Fin d, w i ^ 2 = 0
        · have hw0 : w = 0 := by
            ext i
            exact sq_eq_zero_iff.mp
              ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (w j)).mp hw i (Finset.mem_univ i))
          subst hw0
          simp
        · have hpos : 0 < ∑ i : Fin d, w i ^ 2 :=
            lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) (Ne.symm hw)
          set r := Real.sqrt (∑ i : Fin d, w i ^ 2)
          have hr : 0 < r := Real.sqrt_pos.mpr hpos
          let u_vec : Fin d → ℝ := r⁻¹ • w
          have hu_mem : u_vec ∈ unitSphereL2 d := by
            show ∑ i : Fin d, (r⁻¹ * w i) ^ 2 = 1
            calc
              ∑ i : Fin d, (r⁻¹ * w i) ^ 2
                  = (r ^ 2)⁻¹ * ∑ i : Fin d, w i ^ 2 := by
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun i _ => by rw [mul_pow, inv_pow]
              _ = (∑ i : Fin d, w i ^ 2)⁻¹ * ∑ i : Fin d, w i ^ 2 := by
                      rw [Real.sq_sqrt hpos.le]
              _ = 1 := inv_mul_cancel₀ hpos.ne'
          have hle := hM₂_unit u_vec hu_mem
          have hscale_q : quadForm M₂ u_vec = (r ^ 2)⁻¹ * quadForm M₂ w := by
            unfold quadForm
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [u_vec, Pi.smul_apply, smul_eq_mul]
            ring
          have hscale_n : ‖T u_vec‖ ^ 2 = (r ^ 2)⁻¹ * ‖T w‖ ^ 2 := by
            simp only [u_vec, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
              mul_pow, inv_pow]
          rw [hscale_q, hscale_n] at hle
          exact (mul_le_mul_iff_right₀ (inv_pos.mpr (pow_pos hr 2))).mp hle
      have hle_dual : M₂.trace ≤ dualSupSq T := le_dualSupSq T M₂ hM₂_sym hM₂_all
      rw [hM₂_tr] at hle_dual
      dsimp [ε] at hle_dual
      linarith
    obtain ⟨N, v, hv, hsum⟩ := (mem_scale_convexHull_iff_parseval hd_pos T (infL2Sq T)).mp hinf_mem
    refine ⟨hstrong, N, v, hv, isL2Isometry_count_of_parseval v hv, hsum.symm, ?_⟩
    rw [integral_count, hsum.symm]

/-! ### Part 2: Basic properties of alpha -/

private lemma alpha_smul {d : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) (c : ℝ) :
    alpha (c • T) = |c| * alpha T := by
  have hinf : infL2Sq (c • T) = c ^ 2 * infL2Sq T := by
    have hset : {s : ℝ | ∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
        IsParsevalFrame v ∧ s = ∑ k : Fin N, ‖(c • T) (v k)‖ ^ 2} =
        (fun s => c ^ 2 * s) '' {s : ℝ | ∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
          IsParsevalFrame v ∧ s = ∑ k : Fin N, ‖T (v k)‖ ^ 2} := by
      ext s
      constructor
      · rintro ⟨N, v, hv, rfl⟩
        refine ⟨∑ k : Fin N, ‖T (v k)‖ ^ 2, ⟨N, v, hv, rfl⟩, ?_⟩
        dsimp only
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [LinearMap.smul_apply, norm_smul, mul_pow, sq_abs]
      · rintro ⟨s0, ⟨N, v, hv, rfl⟩, rfl⟩
        refine ⟨N, v, hv, ?_⟩
        dsimp only
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [LinearMap.smul_apply, norm_smul, mul_pow, sq_abs]
    unfold infL2Sq
    rw [hset]
    by_cases hc : c = 0
    · subst hc
      have hne := primalSet_nonempty T
      have h0 : ((fun _ : ℝ => (0 : ℝ)) '' {s : ℝ | ∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
          IsParsevalFrame v ∧ s = ∑ k : Fin N, ‖T (v k)‖ ^ 2}) = {0} := by
        ext x
        constructor
        · rintro ⟨_, _, rfl⟩; rfl
        · rintro rfl; rcases hne with ⟨s0, hs0⟩; exact ⟨s0, hs0, rfl⟩
      simpa using congrArg sInf h0
    · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
      apply le_antisymm
      · have hle : sInf ((fun s => c ^ 2 * s) '' {s : ℝ | ∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
            IsParsevalFrame v ∧ s = ∑ k : Fin N, ‖T (v k)‖ ^ 2}) / c ^ 2 ≤
            sInf {s : ℝ | ∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
              IsParsevalFrame v ∧ s = ∑ k : Fin N, ‖T (v k)‖ ^ 2} := by
          apply le_csInf (primalSet_nonempty T)
          intro s0 hs0
          rw [div_le_iff₀ hc2, mul_comm]
          exact csInf_le (⟨0, by rintro _ ⟨s1, ⟨N, v, _, rfl⟩, rfl⟩; exact mul_nonneg hc2.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)⟩)
            ⟨s0, hs0, rfl⟩
        exact ((div_le_iff₀ hc2).mp hle).trans_eq (mul_comm _ _)
      · apply le_csInf ((primalSet_nonempty T).image _)
        rintro _ ⟨s0, hs0, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le (primalSet_bddBelow T) hs0) hc2.le
  unfold alpha
  rw [hinf, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private lemma norm_le_alpha_mul_l2 {d : ℕ} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) (w : Fin d → ℝ) :
    ‖T w‖ ≤ alpha T * Real.sqrt (∑ i : Fin d, w i ^ 2) := by
  by_cases hTw : T w = 0
  · rw [hTw, norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  · obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector ℝ (T w) (norm_ne_zero_iff.mpr hTw)
    change φ (T w) = ‖T w‖ at hφ_val
    let g : Fin d → ℝ := fun i => φ (T (Pi.single i 1))
    let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of (outerProd g)
    have hM_sym : M.IsSymm := by
      ext i j; simp [M, outerProd, mul_comm]
    have hM_feas : ∀ x : Fin d → ℝ,
        ∑ i : Fin d, ∑ j : Fin d, M i j * x i * x j ≤ ‖T x‖ ^ 2 := by
      intro x
      have hφx : φ (T x) = ∑ i : Fin d, g i * x i := by
        rw [linearMap_expand T x, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mul_comm]
      have hquad : ∑ i : Fin d, ∑ j : Fin d, M i j * x i * x j = (∑ i : Fin d, g i * x i) ^ 2 := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [M, outerProd, Matrix.of_apply]
        ring
      rw [hquad, ← hφx]
      have hle : |φ (T x)| ≤ ‖T x‖ := by
        calc
          |φ (T x)| = ‖φ (T x)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖φ‖ * ‖T x‖ := φ.le_opNorm (T x)
          _ = 1 * ‖T x‖ := by rw [hφ_norm]
          _ = ‖T x‖ := one_mul _
      have := pow_le_pow_left₀ (abs_nonneg _) hle 2
      rwa [sq_abs] at this
    have htr : M.trace ≤ infL2Sq T :=
      (le_dualSupSq T M hM_sym hM_feas).trans (dualSupSq_le_infL2Sq T)
    have htr_eq : M.trace = ∑ i : Fin d, g i ^ 2 := by
      change ∑ i : Fin d, g i * g i = ∑ i : Fin d, g i ^ 2
      exact Finset.sum_congr rfl fun i _ => (sq _).symm
    have hφw : φ (T w) = ∑ i : Fin d, g i * w i := by
      rw [linearMap_expand T w, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hcs : (∑ i : Fin d, g i * w i) ^ 2 ≤ (∑ i : Fin d, g i ^ 2) * (∑ i : Fin d, w i ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g w
    have hsq : ‖T w‖ ^ 2 ≤ infL2Sq T * (∑ i : Fin d, w i ^ 2) := by
      rw [← hφ_val, hφw]
      exact hcs.trans (mul_le_mul_of_nonneg_right (htr_eq ▸ htr) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (infL2Sq_nonneg T)] at hsqrt
    exact hsqrt

/-! ### Part 3: Hilbert space constancy -/

private lemma hilbert_constancy {d : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    infL2Sq T = ∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2 ∧
    (∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω)
      (F : Ω → Fin d → ℝ), IsL2Isometry μ F →
        ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ = ∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2) := by
  have hexpand : ∀ w : Fin d → ℝ,
      ‖T w‖ ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (w i * w j) * ⟪T (Pi.single i 1), T (Pi.single j 1)⟫ := by
    intro w
    rw [← real_inner_self_eq_norm_sq, linearMap_expand T w, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right]
    simp [mul_assoc]
  have hint_eq : ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω)
      (F : Ω → Fin d → ℝ), IsL2Isometry μ F →
        ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ = ∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2 := by
    intro Ω _ μ F hF
    have hfun : (fun ω => ‖T (F ω)‖ ^ 2) = fun ω =>
        ∑ i : Fin d, ∑ j : Fin d, (F ω i * F ω j) * ⟪T (Pi.single i 1), T (Pi.single j 1)⟫ := by
      ext ω; exact hexpand (F ω)
    rw [hfun]
    rw [integral_finset_sum]
    · calc
        ∑ i : Fin d, ∫ ω, (∑ j : Fin d, (F ω i * F ω j) * ⟪T (Pi.single i 1), T (Pi.single j 1)⟫) ∂μ
            = ∑ i : Fin d, ∑ j : Fin d, (∫ ω, F ω i * F ω j ∂μ) * ⟪T (Pi.single i 1), T (Pi.single j 1)⟫ := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [integral_finset_sum]
                · refine Finset.sum_congr rfl fun j _ => integral_mul_const _ _
                · intro j _
                  exact (MemLp.integrable_mul (hF.1 i) (hF.1 j)).mul_const _
        _ = ∑ i : Fin d, ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * ⟪T (Pi.single i 1), T (Pi.single j 1)⟫ := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                rw [hF.2 i j]
        _ = ∑ i : Fin d, ⟪T (Pi.single i 1), T (Pi.single i 1)⟫ := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp [Finset.sum_ite_eq]
        _ = ∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2 := by
                refine Finset.sum_congr rfl fun i _ => real_inner_self_eq_norm_sq _
    · intro i _
      apply integrable_finset_sum
      intro j _
      exact (MemLp.integrable_mul (hF.1 i) (hF.1 j)).mul_const _
  refine ⟨?_, hint_eq⟩
  apply le_antisymm
  · exact infL2Sq_le_of_parseval T (fun k => Pi.single k 1) (isParsevalFrame_std d)
  · apply le_csInf (primalSet_nonempty T)
    rintro s ⟨N, v, hv, rfl⟩
    have hsum_eq : ∑ k : Fin N, ‖T (v k)‖ ^ 2 = ∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2 := by
      calc
        ∑ k : Fin N, ‖T (v k)‖ ^ 2
            = ∑ k : Fin N, ∑ i : Fin d, ∑ j : Fin d,
                (v k i * v k j) * ⟪T (Pi.single i 1), T (Pi.single j 1)⟫ :=
                  Finset.sum_congr rfl fun k _ => hexpand (v k)
        _ = ∑ i : Fin d, ∑ j : Fin d,
              (∑ k : Fin N, v k i * v k j) * ⟪T (Pi.single i 1), T (Pi.single j 1)⟫ := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ i : Fin d, ∑ j : Fin d,
              (if i = j then (1 : ℝ) else 0) * ⟪T (Pi.single i 1), T (Pi.single j 1)⟫ := by
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hv i j]
        _ = ∑ i : Fin d, ⟪T (Pi.single i 1), T (Pi.single i 1)⟫ := by
                refine Finset.sum_congr rfl fun i _ => by simp [Finset.sum_ite_eq]
        _ = ∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2 :=
                Finset.sum_congr rfl fun i _ => real_inner_self_eq_norm_sq _
    exact hsum_eq.ge

/-! ### Part 4: Exact attainment on l^infty_2 -/

private lemma norm_fin2 (w : Fin 2 → ℝ) : ‖w‖ = max |w 0| |w 1| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]
    intro i
    fin_cases i
    · exact (Real.norm_eq_abs _).le.trans (le_max_left _ _)
    · exact (Real.norm_eq_abs _).le.trans (le_max_right _ _)
  · exact max_le ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm w 0))
      ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm w 1))

private lemma norm_fin3 (w : Fin 3 → ℝ) : ‖w‖ = max |w 0| (max |w 1| |w 2|) := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]
    intro i
    fin_cases i
    · exact (Real.norm_eq_abs _).le.trans (le_max_left _ _)
    · exact (Real.norm_eq_abs _).le.trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (Real.norm_eq_abs _).le.trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact max_le ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm w 0))
      (max_le ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm w 1))
        ((Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm w 2)))

private lemma alpha_id_fin2 :
    alpha (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 1 := by
  have hlow : 1 ≤ alpha (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) := by
    have h := norm_le_alpha_mul_l2 (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ![1, 0]
    simp only [LinearMap.id_apply, norm_fin2, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons] at h
    norm_num at h
    exact h
  have hup : infL2Sq (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ≤ 1 := by
    let v : Fin 2 → Fin 2 → ℝ :=
      ![![1 / Real.sqrt 2, 1 / Real.sqrt 2], ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]]
    have hv : IsParsevalFrame v := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [v, Fin.sum_univ_two] <;> ring_nf <;> norm_num
    have hle := infL2Sq_le_of_parseval (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) v hv
    have hval : ∑ k : Fin 2, ‖v k‖ ^ 2 = 1 := by
      have hs : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
      simp only [Fin.sum_univ_two, norm_fin2, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, abs_neg, abs_of_nonneg hs, max_self]
      ring_nf
      norm_num
    simpa [LinearMap.id_apply, hval] using hle
  have hup' : alpha (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ≤ 1 := by
    unfold alpha
    calc Real.sqrt (infL2Sq LinearMap.id) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hup
      _ = 1 := Real.sqrt_one
  linarith

/-! ### Part 5: Mercedes-Benz 3-frame separation on l^infty_3 -/

private lemma mercedesBenz_results :
    (∀ w : Fin 2 → ℝ, ‖mercedesBenzMap w‖ ≤ Real.sqrt (w 0 ^ 2 + w 1 ^ 2)) ∧
    ‖mercedesBenzMap ![1, 0]‖ = 1 ∧
    infL2Sq mercedesBenzMap = 3 / 2 ∧
    1 < alpha mercedesBenzMap := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hbound : ∀ w : Fin 2 → ℝ, ‖mercedesBenzMap w‖ ≤ Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by
    intro w
    rw [norm_fin3]
    have h1 : |w 0| ≤ Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    have h2 : |-(1 / 2) * w 0 + Real.sqrt 3 / 2 * w 1| ≤ Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      have : (Real.sqrt 3 / 2 * w 0 + (1 / 2) * w 1) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [hsq3]
    have h3 : |-(1 / 2) * w 0 - Real.sqrt 3 / 2 * w 1| ≤ Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      have : (Real.sqrt 3 / 2 * w 0 - (1 / 2) * w 1) ^ 2 ≥ 0 := sq_nonneg _
      nlinarith [hsq3]
    simpa [mercedesBenzMap] using max_le h1 (max_le h2 h3)
  have he1 : ‖mercedesBenzMap ![1, 0]‖ = 1 := by
    simp only [norm_fin3, mercedesBenzMap, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    norm_num
  have hinf : infL2Sq mercedesBenzMap = 3 / 2 := by
    apply le_antisymm
    · let v : Fin 3 → Fin 2 → ℝ :=
        ![![0, Real.sqrt (2 / 3)],
          ![1 / Real.sqrt 2, -(1 / Real.sqrt 6)],
          ![-(1 / Real.sqrt 2), -(1 / Real.sqrt 6)]]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
      have hsq23 : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
      have h36 : Real.sqrt 3 / Real.sqrt 6 = 1 / Real.sqrt 2 := by
        have h6 : Real.sqrt 6 = Real.sqrt 3 * Real.sqrt 2 := by
          rw [← Real.sqrt_mul (by norm_num)]; norm_num
        rw [h6]
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne',
          (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
      have h323 : Real.sqrt 3 / 2 * Real.sqrt (2 / 3) = 1 / Real.sqrt 2 := by
        have hpos : 0 ≤ 1 / Real.sqrt 2 := by positivity
        have hpos' : 0 ≤ Real.sqrt 3 / 2 * Real.sqrt (2 / 3) := by positivity
        nlinarith [sq_nonneg (Real.sqrt 3 / 2 * Real.sqrt (2 / 3) - 1 / Real.sqrt 2),
          hsq3, hsq23, hsq2,
          show (Real.sqrt 3 / 2 * Real.sqrt (2 / 3)) ^ 2 = (1 / Real.sqrt 2) ^ 2 by
            rw [mul_pow, div_pow, div_pow, one_pow, hsq3, hsq23, hsq2]; norm_num]
      have hv : IsParsevalFrame v := by
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [Fin.sum_univ_three, v] <;> ring_nf <;> norm_num
      have hle := infL2Sq_le_of_parseval mercedesBenzMap v hv
      have hval : ∑ k : Fin 3, ‖mercedesBenzMap (v k)‖ ^ 2 = 3 / 2 := by
        have hs2 : 0 ≤ 1 / Real.sqrt 2 := by positivity
        have hc0 : ‖mercedesBenzMap (v 0)‖ = 1 / Real.sqrt 2 := by
          simp only [norm_fin3, mercedesBenzMap, LinearMap.coe_mk, AddHom.coe_mk, v,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, mul_zero, zero_add, zero_sub, abs_zero, abs_neg]
          rw [h323, abs_of_nonneg hs2, max_self, max_eq_right hs2]
        have hc1 : ‖mercedesBenzMap (v 1)‖ = 1 / Real.sqrt 2 := by
          simp only [norm_fin3, mercedesBenzMap, LinearMap.coe_mk, AddHom.coe_mk, v,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons]
          have ha : -(1 / 2) * (1 / Real.sqrt 2) + Real.sqrt 3 / 2 * -(1 / Real.sqrt 6) = -(1 / Real.sqrt 2) := by
            have : Real.sqrt 3 / 2 * (1 / Real.sqrt 6) = (1 / 2) * (Real.sqrt 3 / Real.sqrt 6) := by ring
            linarith [h36]
          have hb : -(1 / 2) * (1 / Real.sqrt 2) - Real.sqrt 3 / 2 * -(1 / Real.sqrt 6) = 0 := by
            have : Real.sqrt 3 / 2 * (1 / Real.sqrt 6) = (1 / 2) * (Real.sqrt 3 / Real.sqrt 6) := by ring
            linarith [h36]
          rw [ha, hb, abs_neg, abs_zero, abs_of_nonneg hs2, max_eq_left hs2, max_self]
        have hc2 : ‖mercedesBenzMap (v 2)‖ = 1 / Real.sqrt 2 := by
          simp only [norm_fin3, mercedesBenzMap, LinearMap.coe_mk, AddHom.coe_mk, v,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons]
          have ha : -(1 / 2) * -(1 / Real.sqrt 2) + Real.sqrt 3 / 2 * -(1 / Real.sqrt 6) = 0 := by
            have : Real.sqrt 3 / 2 * (1 / Real.sqrt 6) = (1 / 2) * (Real.sqrt 3 / Real.sqrt 6) := by ring
            linarith [h36]
          have hb : -(1 / 2) * -(1 / Real.sqrt 2) - Real.sqrt 3 / 2 * -(1 / Real.sqrt 6) = 1 / Real.sqrt 2 := by
            have : Real.sqrt 3 / 2 * (1 / Real.sqrt 6) = (1 / 2) * (Real.sqrt 3 / Real.sqrt 6) := by ring
            linarith [h36]
          rw [ha, hb, abs_neg, abs_zero, abs_of_nonneg hs2, max_eq_right hs2, max_self]
        rw [Fin.sum_univ_three, hc0, hc1, hc2, div_pow, one_pow, hsq2]
        norm_num
      linarith
    · let M : Matrix (Fin 2) (Fin 2) ℝ := (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
      have hM_sym : M.IsSymm := Matrix.isSymm_one.smul (3 / 4)
      have hM_tr : M.trace = 3 / 2 := by
        simp [M, Matrix.trace_smul, Matrix.trace_one]; norm_num
      have hM_feas : ∀ w : Fin 2 → ℝ,
          ∑ i : Fin 2, ∑ j : Fin 2, M i j * w i * w j ≤ ‖mercedesBenzMap w‖ ^ 2 := by
        intro w
        have hq : ∑ i : Fin 2, ∑ j : Fin 2, M i j * w i * w j = (3 / 4) * (w 0 ^ 2 + w 1 ^ 2) := by
          simp [M, Fin.sum_univ_two, Matrix.one_apply]; ring
        rw [hq]
        have h0 : w 0 ^ 2 ≤ ‖mercedesBenzMap w‖ ^ 2 := by
          have := norm_le_pi_norm (mercedesBenzMap w) 0
          rw [Real.norm_eq_abs] at this
          have := pow_le_pow_left₀ (abs_nonneg _) this 2
          simpa [mercedesBenzMap, sq_abs] using this
        have h1 : (-(1 / 2) * w 0 + Real.sqrt 3 / 2 * w 1) ^ 2 ≤ ‖mercedesBenzMap w‖ ^ 2 := by
          have := norm_le_pi_norm (mercedesBenzMap w) 1
          rw [Real.norm_eq_abs] at this
          have := pow_le_pow_left₀ (abs_nonneg _) this 2
          simpa [mercedesBenzMap, sq_abs] using this
        have h2 : (-(1 / 2) * w 0 - Real.sqrt 3 / 2 * w 1) ^ 2 ≤ ‖mercedesBenzMap w‖ ^ 2 := by
          have := norm_le_pi_norm (mercedesBenzMap w) 2
          rw [Real.norm_eq_abs] at this
          have := pow_le_pow_left₀ (abs_nonneg _) this 2
          simpa [mercedesBenzMap, sq_abs] using this
        by_cases hcase : w 0 ^ 2 ≥ 3 * w 1 ^ 2
        · linarith
        · push Not at hcase
          have hprod : w 0 ^ 2 ≤ Real.sqrt 3 * |w 0 * w 1| := by
            have hsq_le : (w 0 ^ 2) ^ 2 ≤ (Real.sqrt 3 * |w 0 * w 1|) ^ 2 := by
              rw [mul_pow, hsq3, sq_abs, mul_pow]
              nlinarith [sq_nonneg (w 0)]
            have hrhs : 0 ≤ Real.sqrt 3 * |w 0 * w 1| :=
              mul_nonneg (Real.sqrt_nonneg 3) (abs_nonneg _)
            nlinarith [sq_nonneg (w 0), hrhs, hsq_le]
          rcases le_total 0 (w 0 * w 1) with hpos | hneg
          · rw [abs_of_nonneg hpos] at hprod
            nlinarith [hsq3]
          · rw [abs_of_nonpos hneg] at hprod
            nlinarith [hsq3]
      calc
        (3 / 2 : ℝ) = M.trace := hM_tr.symm
        _ ≤ dualSupSq mercedesBenzMap := le_dualSupSq mercedesBenzMap M hM_sym hM_feas
        _ ≤ infL2Sq mercedesBenzMap := dualSupSq_le_infL2Sq mercedesBenzMap
  refine ⟨hbound, he1, hinf, ?_⟩
  unfold alpha
  rw [hinf]
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### Part 6: l^1_4 counterexample to the triangle inequality -/

private lemma norm_withLp1_fin4 (x : WithLp 1 (Fin 4 → ℝ)) :
    ‖x‖ = |x 0| + |x 1| + |x 2| + |x 3| := by
  rw [PiLp.norm_eq_of_L1]
  simp only [Fin.sum_univ_four, Real.norm_eq_abs]

private lemma counterexample_results :
    alpha counterexampleT1 ≤ Real.sqrt 2 ∧
    alpha counterexampleT2 ≤ Real.sqrt 2 ∧
    Real.sqrt 2 * (1 + Real.sqrt 2) ≤ alpha (counterexampleT1 + counterexampleT2) ∧
    alpha counterexampleT1 + alpha counterexampleT2 <
      alpha (counterexampleT1 + counterexampleT2) := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hT1 : alpha counterexampleT1 ≤ Real.sqrt 2 := by
    unfold alpha
    apply Real.sqrt_le_sqrt
    have hle := infL2Sq_le_of_parseval counterexampleT1 (fun k : Fin 2 => Pi.single k 1)
      (isParsevalFrame_std 2)
    have hval : ∑ k : Fin 2, ‖counterexampleT1 (Pi.single k 1)‖ ^ 2 = 2 := by
      simp [Fin.sum_univ_two, norm_withLp1_fin4, counterexampleT1, Pi.single_apply]
      norm_num
    linarith
  have hT2 : alpha counterexampleT2 ≤ Real.sqrt 2 := by
    unfold alpha
    apply Real.sqrt_le_sqrt
    let v : Fin 2 → Fin 2 → ℝ :=
      ![![1 / Real.sqrt 2, 1 / Real.sqrt 2], ![1 / Real.sqrt 2, -(1 / Real.sqrt 2)]]
    have hv : IsParsevalFrame v := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [v, Fin.sum_univ_two] <;> ring_nf <;> norm_num
    have hle := infL2Sq_le_of_parseval counterexampleT2 v hv
    have hval : ∑ k : Fin 2, ‖counterexampleT2 (v k)‖ ^ 2 = 2 := by
      simp only [Fin.sum_univ_two, norm_withLp1_fin4, counterexampleT2, LinearMap.coe_mk,
        AddHom.coe_mk, WithLp.ofLp_toLp, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      have h1 : (1 / Real.sqrt 2 + 1 / Real.sqrt 2) / Real.sqrt 2 = 1 := by
        field_simp [hs2_pos.ne']; linarith [hsq2]
      have h2 : (1 / Real.sqrt 2 - 1 / Real.sqrt 2) / Real.sqrt 2 = 0 := by ring
      have h3 : (1 / Real.sqrt 2 + -(1 / Real.sqrt 2)) / Real.sqrt 2 = 0 := by ring
      have h4 : (1 / Real.sqrt 2 - -(1 / Real.sqrt 2)) / Real.sqrt 2 = 1 := by
        field_simp [hs2_pos.ne']; linarith [hsq2]
      rw [h1, h2, h3, h4]
      norm_num
    linarith
  have hsum : Real.sqrt 2 * (1 + Real.sqrt 2) ≤ alpha (counterexampleT1 + counterexampleT2) := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := (3 + 2 * Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hM_sym : M.IsSymm := Matrix.isSymm_one.smul _
    have hM_tr : M.trace = (Real.sqrt 2 * (1 + Real.sqrt 2)) ^ 2 := by
      simp only [M, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      norm_num
      nlinarith [hsq2]
    have hM_feas : ∀ w : Fin 2 → ℝ,
        ∑ i : Fin 2, ∑ j : Fin 2, M i j * w i * w j ≤
          ‖(counterexampleT1 + counterexampleT2) w‖ ^ 2 := by
      intro w
      have hq : ∑ i : Fin 2, ∑ j : Fin 2, M i j * w i * w j =
          (3 + 2 * Real.sqrt 2) * (w 0 ^ 2 + w 1 ^ 2) := by
        simp [M, Fin.sum_univ_two, Matrix.one_apply]; ring
      rw [hq]
      have hn : ‖(counterexampleT1 + counterexampleT2) w‖ =
          |w 0| + |w 1| + (|w 0 + w 1| + |w 0 - w 1|) / Real.sqrt 2 := by
        rw [norm_withLp1_fin4]
        simp only [LinearMap.add_apply, counterexampleT1, counterexampleT2, LinearMap.coe_mk,
          AddHom.coe_mk, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, add_zero, zero_add, abs_div,
          abs_of_pos hs2_pos]
        ring
      rw [hn]
      have hpm : |w 0 + w 1| + |w 0 - w 1| = 2 * max |w 0| |w 1| := by
        rcases le_total (w 0) 0 with h0 | h0 <;>
        rcases le_total (w 1) 0 with h1 | h1 <;>
        rcases le_total (w 0 + w 1) 0 with h2 | h2 <;>
        rcases le_total (w 0 - w 1) 0 with h3 | h3 <;>
        simp [abs_of_nonpos, abs_of_nonneg, h0, h1, h2, h3, max_def] <;>
        split_ifs <;> linarith
      rw [hpm]
      have hdiv2 : 2 * max |w 0| |w 1| / Real.sqrt 2 = Real.sqrt 2 * max |w 0| |w 1| := by
        field_simp [hs2_pos.ne']
        rw [hsq2]
        ring
      rw [hdiv2]
      set a := max |w 0| |w 1|
      set b := min |w 0| |w 1|
      have hab : b ≤ a := min_le_max
      have hb0 : 0 ≤ b := le_min (abs_nonneg _) (abs_nonneg _)
      have hadd : |w 0| + |w 1| = a + b := (max_add_min |w 0| |w 1|).symm
      have hsq_eq : w 0 ^ 2 + w 1 ^ 2 = a ^ 2 + b ^ 2 := by
        rcases le_total |w 0| |w 1| with hle | hle
        · simp [a, b, max_eq_right hle, min_eq_left hle, sq_abs]; ring
        · simp [a, b, max_eq_left hle, min_eq_right hle, sq_abs]
      rw [hadd, hsq_eq]
      nlinarith [hsq2, mul_le_mul_of_nonneg_left hab hb0]
    have hinf_ge : (Real.sqrt 2 * (1 + Real.sqrt 2)) ^ 2 ≤
        infL2Sq (counterexampleT1 + counterexampleT2) := by
      calc
        (Real.sqrt 2 * (1 + Real.sqrt 2)) ^ 2 = M.trace := hM_tr.symm
        _ ≤ dualSupSq (counterexampleT1 + counterexampleT2) :=
              le_dualSupSq (counterexampleT1 + counterexampleT2) M hM_sym hM_feas
        _ ≤ infL2Sq (counterexampleT1 + counterexampleT2) :=
              dualSupSq_le_infL2Sq (counterexampleT1 + counterexampleT2)
    have hpos : 0 ≤ Real.sqrt 2 * (1 + Real.sqrt 2) := by positivity
    unfold alpha
    calc
      Real.sqrt 2 * (1 + Real.sqrt 2) = Real.sqrt ((Real.sqrt 2 * (1 + Real.sqrt 2)) ^ 2) :=
        (Real.sqrt_sq hpos).symm
      _ ≤ Real.sqrt (infL2Sq (counterexampleT1 + counterexampleT2)) := Real.sqrt_le_sqrt hinf_ge
  refine ⟨hT1, hT2, hsum, ?_⟩
  have hlt : Real.sqrt 2 < 2 := by
    nlinarith [hsq2, hs2_pos]
  nlinarith [hsq2]

end OMA_mo_66904

theorem OMA.solution : type_of% @OMA.S_mo_66904.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d E _ _ T
    obtain ⟨hstrong, hN⟩ := OMA_mo_66904.strong_duality_and_attainment T
    refine ⟨hstrong, ?_, hN⟩
    intro Ω _ μ F hF
    rw [hstrong]
    exact OMA_mo_66904.dualSupSq_le_integral_of_isL2Isometry μ F hF T
  · intro d E _ _ T
    refine ⟨Real.sqrt_nonneg _, OMA_mo_66904.alpha_smul T, OMA_mo_66904.norm_le_alpha_mul_l2 T, ?_, ?_⟩
    · exact Real.sqrt_le_sqrt
        (OMA_mo_66904.infL2Sq_le_of_parseval T (fun k => Pi.single k 1)
          (OMA_mo_66904.isParsevalFrame_std d))
    · constructor
      · intro h0
        apply LinearMap.ext
        intro w
        have hle := OMA_mo_66904.norm_le_alpha_mul_l2 T w
        rw [h0, zero_mul] at hle
        simpa using norm_le_zero_iff.mp hle
      · intro hT
        subst hT
        have hle : OMA.S_mo_66904.infL2Sq (0 : (Fin d → ℝ) →ₗ[ℝ] E) ≤ 0 := by
          simpa using OMA_mo_66904.infL2Sq_le_of_parseval (0 : (Fin d → ℝ) →ₗ[ℝ] E)
            (fun k => Pi.single k 1) (OMA_mo_66904.isParsevalFrame_std d)
        have h0 : OMA.S_mo_66904.infL2Sq (0 : (Fin d → ℝ) →ₗ[ℝ] E) = 0 :=
          le_antisymm hle (OMA_mo_66904.infL2Sq_nonneg _)
        simp [OMA.S_mo_66904.alpha, h0]
  · intro d E _ _ T
    exact OMA_mo_66904.hilbert_constancy T
  · exact OMA_mo_66904.alpha_id_fin2
  · exact OMA_mo_66904.mercedesBenz_results
  · exact OMA_mo_66904.counterexample_results
