import OMAStatements.S_mo_116249

open OMA.S_mo_116249 Function

-- Same construction as before (q x i = p (update v i x)); golfed: inline right inverse, one simpa for the
-- slot replacement, the det identity read off eq_smul_basis_det directly, Cramer via one linear functional.
theorem OMA.solution : type_of% @OMA.S_mo_116249.main := by
  intro R M _ _ _ d p v hv
  constructor
  · intro h
    let q : M →ₗ[R] (Fin d → R) := LinearMap.pi fun i => p.toMultilinearMap.toLinearMap v i
    let s := Fintype.linearCombination R v
    have hq (x : M) (i : Fin d) : q x i = p (update v i x) := rfl
    have qb (i : Fin d) : q (v i) = Pi.single i 1 := by
      ext j
      by_cases hj : j = i <;> simp [hj, hq, hv, p.map_update_self v]
    refine ⟨q, fun y => ⟨s y, by ext; simp [s, Fintype.linearCombination_apply, qb, Pi.single_apply]⟩, fun w => ?_⟩
    have replace (u : Fin d → M) (j : Fin d) (x : M) :
        p (update u j x) = p (update u j (s (q x))) := by
      simpa [s, Fintype.linearCombination_apply, p.map_update_sum, p.map_update_smul, hq, hv] using h u v j x
    have swap (t : Finset (Fin d)) : p (t.piecewise (fun i => s (q (w i))) w) = p w := by
      induction t using Finset.induction_on with
      | empty => simp
      | insert j t hj ih =>
        rw [Finset.piecewise_insert, ← replace, update_eq_self_iff.2 (by simp [hj]), ih]
    rw [← swap Finset.univ, Finset.piecewise_univ]
    exact congr($((p.compLinearMap s).eq_smul_basis_det (Pi.basisFun R (Fin d))) (q ∘ w)).trans (by simp [s, hv]; rfl)
  · rintro ⟨q, -, hq⟩ u w j x
    let V := Matrix.of (q ∘ w)
    have hc : ∑ i, V.transpose.cramer (q x) i • V i = V.det • q x := by
      ext k
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using
        congrFun (Matrix.mulVec_cramer V.transpose (q x)) k
    have he := congrArg (Matrix.detRowAlternating.toMultilinearMap.toLinearMap (Matrix.of (q ∘ u)) j) hc
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.cramer_transpose_apply] at he
    simp only [hq, comp_update]
    exact he.symm
