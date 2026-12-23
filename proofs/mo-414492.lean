import OMAStatements.S_mo_414492

namespace OMA.P_mo_414492
open OMA.S_mo_414492 MvPolynomial

lemma map_pencil {I R S : Type} [Fintype I] [CommRing R] [CommRing S] {d : ℕ} (φ : R →+* S)
    (A : I → Sq d R) : MvPolynomial.map φ (pencil A) = pencil (fun i => (A i).map φ) := by
  unfold pencil
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [Matrix.map_apply, MvPolynomial.map_X]

lemma eval_products {I F : Type} [Fintype I] [Field F] {d k : ℕ} (r : I → Fin (k+1))
    (z : Params d r → F) (i : I) :
    (products r X i).map (eval z) = products r z i := by
  ext a b
  simp [products, Matrix.mul_apply, Matrix.map_apply, map_sum]

lemma map_disc {I F : Type} [Fintype I] [Field F] {d k : ℕ} (f : MvPolynomial I F)
    (r : I → Fin (k+1)) (z : Params d r → F) :
    MvPolynomial.map (eval z) (discrepancy f d r) = pencil (products r z) - f := by
  unfold discrepancy
  rw [map_sub, map_pencil, MvPolynomial.map_map]
  simp only [eval_products]
  rw [show (eval z).comp C = RingHom.id F from RingHom.ext fun a => eval_C a, MvPolynomial.map_id]

lemma zero_iff {I F : Type} [Fintype I] [Field F] {d k : ℕ} (f : MvPolynomial I F)
    (r : I → Fin (k+1)) (z : Params d r → F) :
    (∀ q ∈ testIdeal f d r, eval z q = 0) ↔
      MvPolynomial.map (eval z) (discrepancy f d r) = 0 := by
  constructor
  · intro h
    ext m
    rw [coeff_map, coeff_zero]
    by_cases hm : m ∈ (discrepancy f d r).support
    · exact h _ (Ideal.subset_span ⟨m, hm, rfl⟩)
    · rw [notMem_support_iff.1 hm, map_zero]
  · intro h q hq
    have hle : testIdeal f d r ≤ RingHom.ker (eval z) := by
      unfold testIdeal
      rw [Ideal.span_le]
      rintro _ ⟨m, -, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, ← coeff_map, h, coeff_zero]
    exact hle hq

lemma factor {F : Type} [Field F] {d : ℕ} (M : Sq d F) :
    ∃ (B : Matrix (Fin d) (Fin M.rank) F) (C : Matrix (Fin M.rank) (Fin d) F), M = B * C := by
  classical
  obtain ⟨V, U, e, hV, hU, h⟩ := M.exists_rank_normal_form
  let P : Matrix (Fin d) (Fin M.rank) F := fun a j => if e a = Sum.inl j then 1 else 0
  let Q : Matrix (Fin M.rank) (Fin d) F := fun j b => if e b = Sum.inl j then 1 else 0
  have hPQ : (Matrix.fromBlocks 1 0 0 0 : Matrix _ _ F).submatrix e e = P * Q := by
    ext a b
    rw [Matrix.mul_apply, Matrix.submatrix_apply]
    simp only [P, Q]
    rcases ha : e a with j | j <;> rcases hb : e b with l | l <;>
      simp [ha, hb, eq_comm, Matrix.fromBlocks, Matrix.one_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']
  have hV' := (Matrix.isUnit_iff_isUnit_det V).1 hV
  have hU' := (Matrix.isUnit_iff_isUnit_det U).1 hU
  refine ⟨V⁻¹ * P, Q * U⁻¹, ?_⟩
  have : M = V⁻¹ * (V * M * U) * U⁻¹ := by
    rw [Matrix.mul_assoc V, ← Matrix.mul_assoc V⁻¹, Matrix.nonsing_inv_mul _ hV', Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hU', Matrix.mul_one]
  refine this.trans ?_
  rw [h, hPQ]
  simp only [Matrix.mul_assoc]

end OMA.P_mo_414492

open OMA.S_mo_414492 OMA.P_mo_414492 MvPolynomial in
/-- Rank-at-most-k matrices are exactly products of d×r and r×d matrices (rank normal form), and by the weak Nullstellensatz the test ideal is proper iff such factor entries realize the pencil. -/
theorem OMA.solution : type_of% @OMA.S_mo_414492.main := by
  intro F I _ _ _ f d k
  constructor
  · rintro ⟨A, hA, hf⟩
    choose B C hBC using fun i => factor (A i)
    let r : I → Fin (k+1) := fun i => ⟨(A i).rank, Nat.lt_succ_of_le (hA i)⟩
    let z : Params d r → F := fun p =>
      match p with
      | ⟨i, Sum.inl (a, j)⟩ => B i a j
      | ⟨i, Sum.inr (j, b)⟩ => C i j b
    have hp : ∀ i, products r z i = A i := by
      intro i
      rw [hBC i]
      rfl
    refine ⟨r, fun h1 => ?_⟩
    have h0 : MvPolynomial.map (eval z) (discrepancy f d r) = 0 := by
      rw [map_disc, show products r z = A from funext hp, hf, sub_self]
    have := (zero_iff f r z).2 h0 1 h1
    simp at this
  · rintro ⟨r, hr⟩
    have hne : (zeroLocus F (testIdeal f d r)).Nonempty := by
      by_contra hc
      rw [Set.not_nonempty_iff_eq_empty] at hc
      have h1 := vanishingIdeal_zeroLocus_eq_radical (K := F) (testIdeal f d r)
      rw [hc, vanishingIdeal_empty, eq_comm, Ideal.radical_eq_top] at h1
      exact hr (h1 ▸ Submodule.mem_top)
    obtain ⟨z, hz⟩ := hne
    rw [mem_zeroLocus_iff] at hz
    have h0 := (zero_iff f r z).1 (fun q hq => by simpa [coe_aeval_eq_eval] using hz q hq)
    rw [map_disc, sub_eq_zero] at h0
    refine ⟨products r z, fun i => ?_, h0⟩
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_width _).trans (Fin.is_le _))
