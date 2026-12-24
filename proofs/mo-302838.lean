import OMAStatements.S_mo_302838
import Mathlib

namespace OMA_Helpers

/- Block-triangular charpoly factorisation; generalised to any field from the helper
`charpoly_eq_mul_of_invariant` in the merged file proofs/mo-302001.lean. -/
lemma charpoly_eq_mul_of_invariant {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (A : V →ₗ[F] V) (U : Submodule F V)
    (hU : ∀ x ∈ U, A x ∈ U) :
    A.charpoly = (U.mapQ U A (fun x hx => hU x hx)).charpoly * (A.restrict hU).charpoly := by
  obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
  have hWU : IsCompl W U := hUW.symm
  let e : (W × U) ≃ₗ[F] V := Submodule.prodEquivOfIsCompl W U hWU
  let q : W ≃ₗ[F] V ⧸ U := (U.quotientEquivOfIsCompl W hUW).symm
  let bW := Module.finBasis F W
  let bU := Module.finBasis F U
  let b := bW.prod bU
  have hchar : A.charpoly = (LinearMap.toMatrix b b (e.symm.conj A)).charpoly := by
    rw [LinearMap.charpoly_toMatrix, LinearEquiv.charpoly_conj]
  rw [hchar]
  let B := e.symm.conj A
  have h12 : ∀ (i : Fin (Module.finrank F W)) (j : Fin (Module.finrank F U)),
      LinearMap.toMatrix b b B (Sum.inl i) (Sum.inr j) = 0 := by
    intro i j
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.prod_apply, Sum.elim_inr,
      Function.comp_apply, LinearMap.inr_apply, B, LinearEquiv.conj_apply]
    have hej : e (0, bU j) = ((bU j : U) : V) := by
      simp [e, Submodule.coe_prodEquivOfIsCompl']
    have hmem : A ((bU j : U) : V) ∈ U := hU _ (bU j).2
    have hfst : (e.symm (A ((bU j : U) : V))).1 = 0 :=
      (Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero W U hWU).mpr hmem
    simp [hej, hfst]
  have h11 : ∀ (i j : Fin (Module.finrank F W)),
      LinearMap.toMatrix b b B (Sum.inl i) (Sum.inl j) =
        LinearMap.toMatrix (bW.map q) (bW.map q) (U.mapQ U A (fun x hx => hU x hx)) i j := by
    intro i j
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.prod_apply, Sum.elim_inl,
      Function.comp_apply, LinearMap.inl_apply, Module.Basis.map_apply, Module.Basis.map_repr,
      B, LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    have hej : e (bW j, 0) = ((bW j : W) : V) := by
      simp [e, Submodule.coe_prodEquivOfIsCompl']
    rw [hej]
    set y := A ((bW j : W) : V)
    have hy : e (e.symm y) = y := e.apply_symm_apply y
    have hsplit : y = ((e.symm y).1 : V) + ((e.symm y).2 : V) := by
      conv_lhs => rw [← hy]
      simp [e, Submodule.coe_prodEquivOfIsCompl']
    have hmkQ : U.mkQ y = U.mkQ ((e.symm y).1 : V) := by
      conv_lhs => rw [hsplit]
      simp [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr (e.symm y).2.2]
    have hq_apply : ∀ w : W, q w = U.mkQ (w : V) := fun w => rfl
    have hmapQ : U.mapQ U A (fun x hx => hU x hx) (q (bW j)) = q (e.symm y).1 := by
      rw [hq_apply, hq_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.mapQ_apply]
      simpa [Submodule.mkQ_apply] using hmkQ
    rw [hmapQ]
    simp [LinearEquiv.trans_apply, q.symm_apply_apply, Module.Basis.prod_repr_inl]
  have h22 : ∀ (i j : Fin (Module.finrank F U)),
      LinearMap.toMatrix b b B (Sum.inr i) (Sum.inr j) =
        LinearMap.toMatrix bU bU (A.restrict hU) i j := by
    intro i j
    simp only [LinearMap.toMatrix_apply, b, Module.Basis.prod_apply, Sum.elim_inr,
      Function.comp_apply, LinearMap.inr_apply, B, LinearEquiv.conj_apply,
      LinearEquiv.symm_symm, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hej : e (0, bU j) = ((bU j : U) : V) := by
      simp [e, Submodule.coe_prodEquivOfIsCompl']
    rw [hej]
    have hres : e.symm (A ((bU j : U) : V)) = (0, (A.restrict hU) (bU j)) := by
      rw [e.symm_apply_eq]
      simp [e, Submodule.coe_prodEquivOfIsCompl']
    rw [hres]
    simp [Module.Basis.prod_repr_inr]
  have hmat : LinearMap.toMatrix b b B = Matrix.fromBlocks
      (LinearMap.toMatrix (bW.map q) (bW.map q) (U.mapQ U A (fun x hx => hU x hx))) 0
      (Matrix.of fun i j => LinearMap.toMatrix b b B (Sum.inr i) (Sum.inl j))
      (LinearMap.toMatrix bU bU (A.restrict hU)) := by
    ext (i | i) (j | j)
    · exact h11 i j
    · exact h12 i j
    · rfl
    · exact h22 i j
  rw [hmat, Matrix.charpoly_fromBlocks_zero₁₂, LinearMap.charpoly_toMatrix,
    LinearMap.charpoly_toMatrix]

lemma one_not_mem (p : ℕ) (hp : p.Prime) :
    (1 : Polynomial ℤ) ∉ Ideal.span {((p : ℤ) : Polynomial ℤ), Polynomial.X} := by
  intro h
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp h
  have h0 := congrArg (Polynomial.eval 0) hab
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_intCast,
    Polynomial.eval_X, mul_zero, add_zero, Polynomial.eval_one] at h0
  have hd : (p : ℤ) ∣ 1 := ⟨_, by rw [mul_comm]; exact h0.symm⟩
  exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hd)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_302838.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F _ V _ _ _ T K hK
    have h := OMA_Helpers.charpoly_eq_mul_of_invariant T K hK
    exact ⟨K.mapQ K T (fun x hx => hK x hx), fun x => rfl, by rw [h, mul_comm],
      ⟨_, h⟩⟩
  · intro p hp f g f₀ g₀ μf μg hf hg hfg hf0 _ hg0 hpg
    have hp0 : ((p : ℤ) : Polynomial ℤ) ≠ 0 := by
      exact_mod_cast hp.out.ne_zero
    have hle : μf ≤ μg := by
      by_contra hlt
      apply hpg
      have h1 : ((p : ℤ) : Polynomial ℤ) ^ (μg + 1) ∣ ((p : ℤ) : Polynomial ℤ) ^ μg * g₀ := by
        rw [← hg0]
        exact ((pow_dvd_pow _ (by omega)).trans ⟨f₀, hf0⟩).trans hfg
      rw [pow_succ] at h1
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ hp0)).mp h1
    exact ⟨hle, fun h => by omega, Polynomial.natDegree_le_of_dvd hfg hg⟩
  · intro p hp m
    refine ⟨OMA_Helpers.one_not_mem p hp, ?_, ?_⟩
    · intro a x ha hx
      exact (smul_eq_zero.mp hx).resolve_left ha
    · rintro ⟨g, hg⟩
      have hp0 : ((p : ℤ) : Polynomial ℤ) ≠ 0 := by
        exact_mod_cast hp.ne_zero
      have h1 : g ∣ ((p : ℤ) : Polynomial ℤ) := by
        rw [← Ideal.mem_span_singleton, ← hg]
        exact Ideal.subset_span (by simp)
      have h2 : g ∣ Polynomial.X := by
        rw [← Ideal.mem_span_singleton, ← hg]
        exact Ideal.subset_span (by simp)
      have hd : g.natDegree = 0 := by
        have := Polynomial.natDegree_le_of_dvd h1 hp0
        rw [Polynomial.natDegree_intCast] at this
        omega
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd
      have hc : c ∣ 1 := by
        simpa using (Polynomial.C_dvd_iff_dvd_coeff c _).mp h2 1
      apply OMA_Helpers.one_not_mem p hp
      change (1 : Polynomial ℤ) ∈ m
      rw [hg, Ideal.mem_span_singleton]
      simpa using map_dvd Polynomial.C hc
  · intro F _ V _ _ _ R
    rw [Subspace.dual_finrank_eq, Subspace.dual_finrank_eq, Subspace.dual_finrank_eq]
    exact Submodule.finrank_quotient_add_finrank R
