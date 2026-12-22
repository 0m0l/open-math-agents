import OMAStatements.S_mo_74007

open OMA.S_mo_74007 Filter InnerProductSpace
open scoped BigOperators InnerProductSpace Topology

namespace OMA.MatrixGenerators

private theorem product_bessel {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : I → E} (hb : Orthonormal ℝ b)
    (s : Finset (I × I)) (x y : E) :
    (∑ p ∈ s, (⟪b p.1, x⟫_ℝ * ⟪b p.2, y⟫_ℝ)^2) ≤ (‖x‖ * ‖y‖)^2 := by
  classical
  let a := s.image Prod.fst
  let d := s.image Prod.snd
  calc
    _ ≤ ∑ p ∈ a ×ˢ d, (⟪b p.1, x⟫_ℝ * ⟪b p.2, y⟫_ℝ)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,
          Finset.mem_image_of_mem _ hp⟩) (fun _ _ _ => sq_nonneg _)
    _ = (∑ i ∈ a, ⟪b i, x⟫_ℝ^2) * (∑ j ∈ d, ⟪b j, y⟫_ℝ^2) := by
      simp only [Finset.sum_product, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul
        (by simpa [Real.norm_eq_abs, sq_abs] using hb.sum_inner_products_le (s := a) x)
        (by simpa [Real.norm_eq_abs, sq_abs] using hb.sum_inner_products_le (s := d) y)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

private theorem norm_matrix_sum {E I : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b : I → E} (hb : Orthonormal ℝ b)
    (s : Finset (I × I)) (c : I × I → ℝ) :
    ‖∑ p ∈ s, c p • rankOne ℝ (b p.2) (b p.1)‖ ≤
      Real.sqrt (∑ p ∈ s, (c p)^2) := by
  let T : E →L[ℝ] E := ∑ p ∈ s, c p • rankOne ℝ (b p.2) (b p.1)
  let C := Real.sqrt (∑ p ∈ s, (c p)^2)
  change ‖T‖ ≤ C
  have hc : 0 ≤ C := Real.sqrt_nonneg _
  have bound (x y : E) : ⟪T x, y⟫_ℝ ≤ C * (‖x‖ * ‖y‖) := by
    calc
      _ = ∑ p ∈ s, c p * (⟪b p.1, x⟫_ℝ * ⟪b p.2, y⟫_ℝ) := by
        simp [T, sum_inner, real_inner_smul_left]
      _ ≤ C * Real.sqrt (∑ p ∈ s, (⟪b p.1, x⟫_ℝ * ⟪b p.2, y⟫_ℝ)^2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hc
        simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg x) (norm_nonneg y))]
          using Real.sqrt_le_sqrt (product_bessel hb s x y)
  refine T.opNorm_le_bound hc fun x => ?_
  by_cases hx : T x = 0
  · simp [hx, mul_nonneg hc (norm_nonneg x)]
  · have h := bound x (T x)
    rw [real_inner_self_eq_norm_sq, sq, ← mul_assoc] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hx)

private abbrev H (Γ : Type*) := HilbertL2 Γ

private theorem rank_mem {Γ : Type*} (x y : H Γ) :
    rankOne ℝ y x ∈ injectiveTensor Γ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x, y), rfl⟩)

private noncomputable def matrixUnit {Γ I : Type*} (b : I → H Γ)
    (p : I × I) : injectiveTensor Γ :=
  ⟨rankOne ℝ (b p.2) (b p.1), rank_mem _ _⟩

private theorem weak_null_of_bound {F I : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : I → F) (hm : ∀ (s : Finset I) (c : I → ℝ),
      ‖∑ p ∈ s, c p • m p‖ ≤ Real.sqrt (∑ p ∈ s, (c p)^2)) :
    Tendsto (fun p => toWeakSpace ℝ F (m p)) cofinite (𝓝 0) := by
  have hinj : Function.Injective ⇑(topDualPairing ℝ F).flip := by
    intro x y h
    apply sub_eq_zero.mp
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro f
    rw [map_sub, sub_eq_zero]
    exact LinearMap.congr_fun h f
  apply (WeakBilin.tendsto_iff_forall_eval_tendsto _ hinj).2
  intro f
  change Tendsto (fun p => f (m p)) cofinite (𝓝 (f 0))
  rw [map_zero]
  let c : I → ℝ := fun p => f (m p)
  change Tendsto c cofinite (𝓝 0)
  have summ : Summable (fun p => (c p)^2) := by
    refine summable_of_sum_le (c := ‖f‖^2) (fun p => sq_nonneg _) fun s => ?_
    let v : F := ∑ p ∈ s, c p • m p
    have hv : ‖v‖ ≤ Real.sqrt (∑ p ∈ s, (c p)^2) := hm s c
    let A := ∑ p ∈ s, (c p)^2
    have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hf : f v = A := by simp [v, A, c, sq]
    have h : A ≤ ‖f‖ * Real.sqrt A := by
      calc
        A = ‖f v‖ := by rw [hf, Real.norm_eq_abs, abs_of_nonneg hA]
        _ ≤ ‖f‖ * ‖v‖ := f.le_opNorm _
        _ ≤ _ := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    change A ≤ ‖f‖^2
    by_cases hz : Real.sqrt A = 0
    · nlinarith [Real.sq_sqrt hA]
    · have hp : 0 < Real.sqrt A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
      have hs : Real.sqrt A ≤ ‖f‖ := by
        apply le_of_mul_le_mul_right _ hp
        rwa [← sq, Real.sq_sqrt hA]
      calc
        A = (Real.sqrt A)^2 := (Real.sq_sqrt hA).symm
        _ ≤ _ := by gcongr
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using summ.tendsto_cofinite_zero.sqrt

private theorem basis_mem {E F I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (b : HilbertBasis I ℝ E)
    (D : Submodule ℝ F) (hD : IsClosed (D : Set F)) (g : E →L[ℝ] F)
    (h : ∀ i, g (b i) ∈ D) (x : E) : g x ∈ D := by
  have hspan : Submodule.span ℝ (Set.range b) ≤ D.comap g.toLinearMap :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
  have hcl := closure_minimal
    (show (↑(Submodule.span ℝ (Set.range b)) : Set E) ⊆ g ⁻¹' (D : Set F) from hspan)
    (hD.preimage g.continuous)
  rw [(Submodule.dense_iff_topologicalClosure_eq_top.mpr b.dense_span).closure_eq] at hcl
  exact hcl (Set.mem_univ x)

private theorem dense_units {Γ I : Type*} (b : HilbertBasis I ℝ (H Γ)) :
    Dense (↑(Submodule.span ℝ (insert 0 (Set.range (matrixUnit b)))) :
      Set (injectiveTensor Γ)) := by
  let S := (Submodule.span ℝ (insert 0 (Set.range (matrixUnit b)))).topologicalClosure
  let D := S.map (injectiveTensor Γ).subtype
  have ht : IsClosed (↑(injectiveTensor Γ) : Set (H Γ →L[ℝ] H Γ)) :=
    Submodule.isClosed_topologicalClosure _
  have hS : IsClosed (S : Set (injectiveTensor Γ)) := Submodule.isClosed_topologicalClosure _
  have hD : IsClosed (D : Set (H Γ →L[ℝ] H Γ)) :=
    ht.isClosedMap_subtype_val _ hS
  have he (i j : I) : rankOne ℝ (b j) (b i) ∈ D :=
    ⟨matrixUnit b (i, j), Submodule.le_topologicalClosure _
      (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)), rfl⟩
  have hall (x y : H Γ) : rankOne ℝ y x ∈ D := by
    apply basis_mem b D hD ((rankOne ℝ).flip x) _ y
    intro j
    exact basis_mem b D hD (rankOne ℝ (b j)) (fun i => he i j) x
  have hle : injectiveTensor Γ ≤ D :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.mpr (by rintro _ ⟨⟨x, y⟩, rfl⟩; exact hall x y)) hD
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  exact top_unique fun v _ => by
    obtain ⟨w, hw, heq⟩ := hle v.property
    exact (Subtype.ext heq : w = v) ▸ hw

private theorem wcg_tensor (Γ : Type*) : WeaklyCompactlyGenerated (injectiveTensor Γ) := by
  obtain ⟨I, b, _⟩ := exists_hilbertBasis (𝕜 := ℝ) (E := H Γ)
  refine ⟨insert 0 (Set.range (matrixUnit b)), ?_, dense_units b⟩
  rw [Set.image_insert_eq, map_zero, ← Set.range_comp']
  apply (weak_null_of_bound (matrixUnit b) ?_).isCompact_insert_range_of_cofinite
  intro s c
  change ‖(injectiveTensor Γ).subtypeL (∑ p ∈ s, c p • matrixUnit b p)‖ ≤ _
  simpa [matrixUnit] using norm_matrix_sum b.orthonormal s c

end OMA.MatrixGenerators

theorem OMA.solution : type_of% @OMA.S_mo_74007.main := by
  intro Γ _
  exact OMA.MatrixGenerators.wcg_tensor Γ
