import OMAStatements.S_arxiv_2611_14105
import Mathlib

-- With the power basis 1, x, ..., x^r and its dual basis, the matrix of the pairing has entries
-- λ(x^(i+j)), which vanish for i + j < r and equal 1 for i + j = r. Reversing the rows gives an
-- upper triangular matrix with ones on the diagonal, so the determinant is ±1 and the pairing
-- is an isomorphism.

namespace OMA.P2611_14105

open OMA.S_arxiv_2611_14105 Polynomial Matrix

theorem entry {B : Type} [CommRing B] (p : B[X]) (hp : p.Monic) (r : ℕ)
    (i j : Fin (AdjoinRoot.powerBasis' hp).dim) :
    LinearMap.toMatrix (AdjoinRoot.powerBasis' hp).basis
      (AdjoinRoot.powerBasis' hp).basis.dualBasis (pairing p hp r) i j =
      (X ^ ((i : ℕ) + j) %ₘ p).coeff r := by
  rw [LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr]
  simp only [pairing, LinearMap.compr₂_apply, LinearMap.mul_apply',
    PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_pow, ← map_mul, ← pow_add]
  show (Polynomial.lcoeff B r) (AdjoinRoot.modByMonicHom hp (AdjoinRoot.mk p _)) = _
  rw [AdjoinRoot.modByMonicHom_mk, add_comm]
  rfl

end OMA.P2611_14105

open OMA.S_arxiv_2611_14105 OMA.P2611_14105 Polynomial Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2611_14105.main := by
  intro B _ p hp r hdeg
  refine ⟨hp.free_adjoinRoot, hp.finite_adjoinRoot, ?_⟩
  have hnt : Nontrivial B := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : p = 0 := Subsingleton.elim _ _
    simp [this] at hdeg
  have hdim : (AdjoinRoot.powerBasis' hp).dim = r + 1 := by
    rw [AdjoinRoot.powerBasis'_dim, hdeg]
  have hc : ∀ k, k ≤ r → (X ^ k %ₘ p).coeff r = if k = r then 1 else 0 := by
    intro k hk
    rw [(Polynomial.modByMonic_eq_self_iff hp).2, Polynomial.coeff_X_pow]
    · by_cases h : k = r
      · simp [h]
      · simp [h, Ne.symm h]
    · rw [Polynomial.degree_X_pow, Polynomial.degree_eq_natDegree hp.ne_zero, hdeg]
      exact_mod_cast Nat.lt_succ_of_le hk
  have htri : ((LinearMap.toMatrix (AdjoinRoot.powerBasis' hp).basis
      (AdjoinRoot.powerBasis' hp).basis.dualBasis (pairing p hp r)).submatrix Fin.revPerm id).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · apply Finset.prod_eq_one
      intro i _
      simp only [Matrix.submatrix_apply, id, entry, Fin.revPerm_apply, Fin.val_rev]
      rw [hc _ (by omega), if_pos (by omega)]
    · intro i j hij
      simp only [Matrix.submatrix_apply, id, entry, Fin.revPerm_apply, Fin.val_rev]
      have : (j : ℕ) < i := hij
      rw [hc _ (by omega), if_neg (by omega)]
  have hdet : IsUnit (LinearMap.toMatrix (AdjoinRoot.powerBasis' hp).basis
      (AdjoinRoot.powerBasis' hp).basis.dualBasis (pairing p hp r)).det := by
    rw [Matrix.det_permute] at htri
    exact IsUnit.of_mul_eq_one (((Equiv.Perm.sign Fin.revPerm : ℤˣ) : ℤ) : B)
      (by rw [mul_comm]; first | exact htri | exact_mod_cast htri)
  have := (LinearEquiv.ofIsUnitDet hdet).bijective
  have h2 := LinearEquiv.coe_ofIsUnitDet hdet
  rw [← h2]
  exact this
