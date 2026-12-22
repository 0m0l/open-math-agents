import OMAStatements.S_mo_103990
import Mathlib

open OMA.S_mo_103990 Module InnerProductSpace

theorem trsum103990 {k : ℕ} (T : Space k →ₗ[ℝ] Space k) (U : Space k ≃ₗᵢ[ℝ] Space k)
    (b : OrthonormalBasis (Fin k) ℝ (Space k)) :
    ∑ i, inner ℝ (U (b i)) (T (b i)) =
      LinearMap.trace ℝ _ (LinearMap.adjoint U.toLinearIsometry.toLinearMap ∘ₗ T) := by
  rw [LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
  rfl

theorem norm103990 {k : ℕ} (T : Space k →ₗ[ℝ] Space k) (j : Fin k) :
    ‖T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis finrank_euclideanSpace_fin j)‖ =
      T.singularValues j := by
  set hs := T.isSymmetric_adjoint_comp_self
  set x := hs.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k))
  rw [T.singularValues_fin finrank_euclideanSpace_fin j]
  have h1 : ‖T (x j)‖ ^ 2 = hs.eigenvalues finrank_euclideanSpace_fin j := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← LinearMap.comp_apply, hs.apply_eigenvectorBasis, inner_smul_right,
      real_inner_self_eq_norm_sq, x.orthonormal.1 j]
    simp
  rw [← h1, Real.sqrt_sq (norm_nonneg _)]

theorem le103990 {k : ℕ} (T : Space k →ₗ[ℝ] Space k) (U : Space k ≃ₗᵢ[ℝ] Space k) :
    ∑ i, inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i)) (T (EuclideanSpace.basisFun (Fin k) ℝ i))
      ≤ ∑ i : Fin k, T.singularValues i.val := by
  set x := T.isSymmetric_adjoint_comp_self.eigenvectorBasis
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k))
  rw [trsum103990 T U, ← trsum103990 T U x]
  refine Finset.sum_le_sum (fun j _ => ?_)
  rw [← norm103990 T j]
  calc inner ℝ (U (x j)) (T (x j)) ≤ ‖U (x j)‖ * ‖T (x j)‖ := real_inner_le_norm _ _
    _ = ‖T (x j)‖ := by rw [U.norm_map, x.orthonormal.1 j, one_mul]

theorem attain103990 {k : ℕ} (T : Space k →ₗ[ℝ] Space k) :
    ∃ U : Space k ≃ₗᵢ[ℝ] Space k,
      ∑ i, inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i))
        (T (EuclideanSpace.basisFun (Fin k) ℝ i)) = ∑ i : Fin k, T.singularValues i.val := by
  classical
  set hs := T.isSymmetric_adjoint_comp_self
  set x := hs.eigenvectorBasis (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k))
  let v : Fin k → Space k := fun j => ‖T (x j)‖⁻¹ • T (x j)
  let s : Set (Fin k) := {j | T (x j) ≠ 0}
  have hTT : ∀ i j, inner ℝ (T (x i)) (T (x j)) =
      if i = j then ‖T (x j)‖ ^ 2 else 0 := by
    intro i j
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.comp_apply, hs.apply_eigenvectorBasis,
      inner_smul_right]
    rw [orthonormal_iff_ite.mp x.orthonormal i j]
    split_ifs with h
    · subst h
      have hn := norm103990 T i
      rw [T.singularValues_fin finrank_euclideanSpace_fin i] at hn
      rw [hn, Real.sq_sqrt (T.isPositive_adjoint_comp_self.nonneg_eigenvalues _ i)]
      simp
    · simp
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, v, inner_smul_left, inner_smul_right, hTT, Subtype.mk.injEq]
    split_ifs with h
    · subst h
      have : ‖T (x i)‖ ≠ 0 := norm_ne_zero_iff.mpr hi
      simp only [conj_trivial, one_div]
      field_simp <;> exact mul_inv_cancel₀ this
    · simp
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace_fin])
  let U : Space k ≃ₗᵢ[ℝ] Space k := x.repr.trans b.repr.symm
  have hU : ∀ j, U (x j) = b j := by
    intro j
    simp [U]
  refine ⟨U, ?_⟩
  rw [trsum103990 T U, ← trsum103990 T U x]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← norm103990 T j, hU]
  by_cases hj : T (x j) = 0
  · rw [hj, inner_zero_right, norm_zero]
  · rw [hb j hj]
    simp only [v, inner_smul_left, real_inner_self_eq_norm_sq]
    have : ‖T (x j)‖ ≠ 0 := norm_ne_zero_iff.mpr hj
    simp
    field_simp
    try rfl

theorem OMA.solution : type_of% @OMA.S_mo_103990.main := by
  intro k n a w hw
  classical
  let S : Choice k n → ℝ := fun c => ∑ i : Fin k, (selectedMap a w c).singularValues i.val
  have hsel : ∀ c i, selectedMap a w c (EuclideanSpace.basisFun (Fin k) ℝ i) = vector a w c i := by
    intro c i
    rw [selectedMap, ← OrthonormalBasis.coe_toBasis, Module.Basis.constr_basis]
  have hF : ∀ (U : Space k ≃ₗᵢ[ℝ] Space k) c,
      ∑ i, inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i)) (vector a w c i) ≤ S c := by
    intro U c
    have := le103990 (selectedMap a w c) U
    simpa only [hsel] using this
  have hterm : ∀ (U : Space k ≃ₗᵢ[ℝ] Space k) c i,
      inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i)) (vector a w c i) ≤
        w i * Finset.univ.sup' Finset.univ_nonempty
          (fun j => |inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i)) (a j)|) := by
    intro U c i
    have h1 : |inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i)) (a (c i).1)| ≤
        Finset.univ.sup' Finset.univ_nonempty
          (fun j => |inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i)) (a j)|) :=
      Finset.le_sup' (fun j => |inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i)) (a j)|)
        (Finset.mem_univ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (hw i)
    refine le_trans ?_ h2
    simp only [vector, inner_smul_right]
    split_ifs
    · exact mul_le_mul_of_nonneg_left (le_abs_self _) (hw i)
    · rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (hw i)
  have hge : ∀ (U : Space k ≃ₗᵢ[ℝ] Space k) c,
      ∑ i, inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i)) (vector a w c i) ≤ score a w U :=
    fun U c => Finset.sum_le_sum (fun i _ => hterm U c i)
  have hle : ∀ (U : Space k ≃ₗᵢ[ℝ] Space k), ∃ c : Choice k n,
      score a w U = ∑ i, inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i)) (vector a w c i) := by
    intro U
    have hj : ∀ i, ∃ j ∈ (Finset.univ : Finset (Fin (n+1))),
        Finset.univ.sup' Finset.univ_nonempty
          (fun j => |inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i)) (a j)|) =
        |inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i)) (a j)| := fun i =>
      Finset.exists_mem_eq_sup' _ _
    choose J _ hJ using hj
    refine ⟨fun i => (J i, decide (0 ≤ inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i)) (a (J i)))), ?_⟩
    unfold score
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hJ i]
    set X := inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i)) (a (J i)) with hX
    show w i * |X| = inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i))
      ((if decide (0 ≤ X) = true then w i else -w i) • a (J i))
    rw [inner_smul_right, ← hX]
    by_cases h0 : 0 ≤ X
    · rw [abs_of_nonneg h0, if_pos (decide_eq_true h0)]
    · rw [abs_of_neg (lt_of_not_ge h0), if_neg (by simpa using h0)]
      ring
  constructor
  · obtain ⟨c0, -, hc0⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty S
    obtain ⟨U, hU⟩ := attain103990 (selectedMap a w c0)
    refine ⟨U, le_antisymm ?_ ?_⟩
    · obtain ⟨c, hc⟩ := hle U
      rw [hc]
      exact (hF U c).trans (Finset.le_sup' S (Finset.mem_univ c))
    · show Finset.univ.sup' Finset.univ_nonempty S ≤ score a w U
      rw [hc0]
      have : S c0 = ∑ i, inner ℝ (U (EuclideanSpace.basisFun (Fin k) ℝ i)) (vector a w c0 i) := by
        show ∑ i : Fin k, (selectedMap a w c0).singularValues i.val = _
        rw [← hU]
        simp only [hsel]
      rw [this]
      exact hge U c0
  · rintro _ ⟨U, rfl⟩
    obtain ⟨c, hc⟩ := hle U
    rw [hc]
    exact (hF U c).trans (Finset.le_sup' S (Finset.mem_univ c))
