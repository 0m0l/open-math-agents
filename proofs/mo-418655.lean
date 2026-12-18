import OMAStatements.S_mo_418655

open OMA.S_mo_418655
open Set Module Matrix
open scoped BigOperators Matrix

namespace OMA.P_mo_418655

lemma lin_repr {k : ℕ} (f : (Fin k → ℝ) →ₗ[ℝ] ℝ) (x : Fin k → ℝ) :
    f x = (fun i => f (Pi.single i 1)) ⬝ᵥ x := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro i hi
  rw [← show x i • Pi.single i (1 : ℝ) = Pi.single i (x i) by
    ext j
    by_cases h : j = i <;> simp [Pi.single_apply, h]]
  simp [mul_comm]

lemma spans_rat {k : ℕ} (D : Set (Fin k → ℝ)) (hD : Convex ℝ D)
    (hz : 0 ∈ D) (hs : Submodule.span ℝ D = ⊤) :
    Submodule.span ℝ (D ∩ Set.range (fun q : Fin k → ℚ => fun i => (q i : ℝ))) = ⊤ := by
  have ha : affineSpan ℝ D = ⊤ := by
    have he := affineSpan_insert_zero (k := ℝ) D
    rw [insert_eq_of_mem hz, hs] at he
    exact SetLike.coe_injective (by simpa using he)
  obtain ⟨p, hp⟩ := hD.interior_nonempty_iff_affineSpan_eq_top.mpr ha
  have hd : DenseRange (fun q : Fin k → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  let S := Submodule.span ℝ (D ∩ Set.range (fun q : Fin k → ℚ => fun i => (q i : ℝ)))
  have hc : IsClosed (S : Set (Fin k → ℝ)) := Submodule.closed_of_finiteDimensional S
  have hsub : interior D ⊆ (S : Set (Fin k → ℝ)) := by
    intro a ha
    by_contra hn
    obtain ⟨y, hy, hy'⟩ := (show Dense (Set.range (fun q : Fin k → ℚ => fun i => (q i : ℝ))) from hd).exists_mem_open
      (isOpen_interior.inter hc.isOpen_compl) ⟨a, ha, hn⟩
    exact hy'.2 (Submodule.subset_span ⟨interior_subset hy'.1, hy⟩)
  exact S.eq_top_of_nonempty_interior' ⟨p, interior_maximal hsub isOpen_interior hp⟩

end OMA.P_mo_418655

open OMA.P_mo_418655

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_418655.main := by
  intro k C hc hv hs hpoint
  classical
  by_cases hn : C.Nonempty
  · have hz : 0 ∈ C := by
      obtain ⟨z, hz⟩ := hn
      simpa using hs 0 (by norm_num) z hz
    let K : ProperCone ℝ (Fin k → ℝ) :=
      { carrier := C
        zero_mem' := hz
        add_mem' := fun {x y} hx hy => by
          simpa [smul_add, smul_smul] using hs 2 (by norm_num)
            ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)
            (hv hx hy (by norm_num) (by norm_num) (by norm_num))
        smul_mem' := fun r x hx => hs r.1 r.2 x hx
        isClosed' := hc }
    let D : Set (Fin k → ℝ) := {y | ∀ x ∈ C, 0 ≤ y ⬝ᵥ x}
    have hD0 : 0 ∈ D := by simp [D]
    have hDc : Convex ℝ D := by
      intro x hx y hy a b ha hb hab
      change ∀ z ∈ C, 0 ≤ (a • x + b • y) ⬝ᵥ z
      intro z hz
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
      exact add_nonneg (mul_nonneg ha (hx z hz)) (mul_nonneg hb (hy z hz))
    have hsep : ∀ x : Fin k → ℝ, (∀ y ∈ D, 0 ≤ y ⬝ᵥ x) → x ∈ C := by
      intro x hx
      by_contra hn
      obtain ⟨f, hf, hf'⟩ := K.hyperplane_separation_point (show x ∉ K from hn)
      let y : Fin k → ℝ := fun i => f (Pi.single i 1)
      have hy : y ∈ D := by
        intro z hz
        change 0 ≤ (fun i => f.toLinearMap (Pi.single i 1)) ⬝ᵥ z
        rw [← lin_repr f.toLinearMap z]
        exact hf z hz
      have hh := hx y hy
      change 0 ≤ (fun i => f.toLinearMap (Pi.single i 1)) ⬝ᵥ x at hh
      rw [← lin_repr f.toLinearMap x] at hh
      exact (not_lt_of_ge hh) hf'
    have hspan : Submodule.span ℝ D = ⊤ := by
      by_contra hh
      obtain ⟨f, hf, hker⟩ := (Submodule.span ℝ D).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hh)
      let z : Fin k → ℝ := fun i => f (Pi.single i 1)
      have hzD : ∀ y ∈ D, y ⬝ᵥ z = 0 := by
        intro y hy
        rw [dotProduct_comm, ← lin_repr f y]
        exact hker (Submodule.subset_span hy)
      have hzC : z ∈ C := hsep z fun y hy => (hzD y hy).ge
      have hnzC : -z ∈ C := hsep (-z) fun y hy => by simp [dotProduct_neg, hzD y hy]
      have hz' := hpoint z hzC hnzC
      apply hf
      apply LinearMap.ext
      intro x
      rw [lin_repr, show (fun i => f (Pi.single i 1)) = 0 from hz']
      simp
    let T := D ∩ Set.range (fun q : Fin k → ℚ => fun i => (q i : ℝ))
    have hT : ⊤ ≤ Submodule.span ℝ T := by rw [spans_rat D hDc hD0 hspan]
    let e := Basis.ofSpan hT
    let B := e.reindex (e.indexEquiv (Pi.basisFun ℝ (Fin k)))
    have hB : ∀ i, B i ∈ T := by
      intro i
      apply Basis.ofSpan_subset hT
      dsimp [B]
      rw [Basis.reindex_apply]
      exact ⟨_, rfl⟩
    choose q hq using fun i => (hB i).2
    let A : Matrix (Fin k) (Fin k) ℚ := fun i j => q i j
    let R : Matrix (Fin k) (Fin k) ℝ := A.map (Rat.castHom ℝ)
    have hR : R.row = B := by
      funext i
      exact hq i
    have hu : IsUnit R := Matrix.linearIndependent_rows_iff_isUnit.mp (hR.symm ▸ B.linearIndependent)
    have hdet : IsUnit A.det := by
      apply isUnit_iff_ne_zero.mpr
      intro h
      have h' : R.det = 0 := by
        change (A.map (Rat.castHom ℝ)).det = 0
        change ((Rat.castHom ℝ).mapMatrix A).det = 0
        rw [← RingHom.map_det, h, map_zero]
      exact ((Matrix.isUnit_iff_isUnit_det R).mp hu).ne_zero h'
    let N : Matrix (Fin k) (Fin k) ℝ := (A⁻¹).map (Rat.castHom ℝ)
    have hRN : R * N = 1 := by
      change A.map (Rat.castHom ℝ) * (A⁻¹).map (Rat.castHom ℝ) = 1
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A hdet]
      simp
    have hNR : N * R = 1 := by
      change (A⁻¹).map (Rat.castHom ℝ) * A.map (Rat.castHom ℝ) = 1
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul A hdet]
      simp
    refine ⟨N.col, Matrix.linearIndependent_cols_iff_isUnit.mpr
      (isUnit_iff_exists_inv.mpr ⟨R, hNR⟩), ?_, ?_⟩
    · intro i j
      exact ⟨A⁻¹ j i, rfl⟩
    · intro x hx
      refine ⟨R *ᵥ x, fun i => ?_, ?_⟩
      · change 0 ≤ R.row i ⬝ᵥ x
        rw [hR]
        exact (hB i).1 x hx
      · calc
          x = N *ᵥ (R *ᵥ x) := by rw [Matrix.mulVec_mulVec, hNR, Matrix.one_mulVec]
          _ = ∑ i, (R *ᵥ x) i • N.col i := by
            ext j
            simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]
  · refine ⟨Pi.basisFun ℝ (Fin k), (Pi.basisFun ℝ (Fin k)).linearIndependent, ?_, ?_⟩
    · intro i j
      by_cases h : i = j
      · subst j
        exact ⟨1, by simp⟩
      · exact ⟨0, by simp [Pi.basisFun_apply, Pi.single_apply, Ne.symm h]⟩
    · intro x hx
      exact (hn ⟨x, hx⟩).elim
