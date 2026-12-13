-- Credit: @deetilya
import OMAStatements.S_mo_482481

open scoped BigOperators
open Matrix Module Polynomial

namespace OMA.Mo482481

private theorem quotient_blocks {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {r s : Type*} [Fintype r] [Fintype s] [DecidableEq r] [DecidableEq s]
    (W : Submodule K V) (f : Module.End K V) (hf : W ≤ W.comap f)
    (bW : Basis r K W) (bQ : Basis s K (V ⧸ W)) :
    let B := LinearMap.toMatrix (bW.sumQuot bQ) (bW.sumQuot bQ) f
    B.toBlocks₂₁ = 0 ∧
      B.toBlocks₂₂ = LinearMap.toMatrix bQ bQ (W.mapQ W f hf) := by
  constructor
  · ext i j
    simpa only [Matrix.toBlocks₂₁, Matrix.of_apply, LinearMap.toMatrix_apply, Basis.sumQuot_inl,
      Matrix.zero_apply] using bW.sumQuot_repr_inr_of_mem bQ _ (hf (bW j).property) i
  · ext i j
    simp only [Matrix.toBlocks₂₂, LinearMap.toMatrix_apply,
      Basis.sumQuot_repr_inr]
    rw [← bW.sumQuot_inr bQ j, W.mapQ_apply]
    rfl

private theorem exists_triangular_basis {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (n : ℕ) (hn : finrank K V = n)
    (f : Module.End K V) (hs : f.charpoly.Splits) :
    ∃ b : Basis (Fin n) K V, (LinearMap.toMatrix b b f).IsUpperTriangular := by
  classical
  induction n generalizing V with
  | zero =>
    exact ⟨Module.finBasisOfFinrankEq K V hn, fun _ j _ => Fin.elim0 j⟩
  | succ n ih =>
    have hdeg : f.charpoly.degree ≠ 0 :=
      degree_ne_of_natDegree_ne (by simp [LinearMap.charpoly_natDegree, hn])
    obtain ⟨μ, hμ⟩ := hs.exists_eval_eq_zero hdeg
    obtain ⟨v, hv⟩ := ((f.hasEigenvalue_iff_isRoot_charpoly μ).2 hμ).exists_hasEigenvector
    let W : Submodule K V := K ∙ v
    have hW : W ≤ W.comap f := by
      intro x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change f (a • v) ∈ W
      rw [map_smul, hv.apply_eq_smul, smul_smul]
      exact Submodule.smul_mem W _ (Submodule.mem_span_singleton_self v)
    have hw : finrank K W = 1 :=
      finrank_span_singleton (Module.End.hasEigenvector_iff.mp hv).2
    have hq : finrank K (V ⧸ W) = n := by
      have h := W.finrank_quotient_add_finrank
      rw [hw, hn] at h
      omega
    let bW := Module.finBasisOfFinrankEq K W hw
    let bQ := Module.finBasisOfFinrankEq K (V ⧸ W) hq
    let g := W.mapQ W f hW
    have hg : g.charpoly.Splits := by
      apply hs.of_dvd (LinearMap.charpoly_monic f).ne_zero
      let B := LinearMap.toMatrix (bW.sumQuot bQ) (bW.sumQuot bQ) f
      obtain ⟨h21, h22⟩ := quotient_blocks W f hW bW bQ
      change B.toBlocks₂₁ = 0 at h21
      change B.toBlocks₂₂ = LinearMap.toMatrix bQ bQ g at h22
      rw [← LinearMap.charpoly_toMatrix f (bW.sumQuot bQ), ← LinearMap.charpoly_toMatrix g bQ]
      change (LinearMap.toMatrix bQ bQ g).charpoly ∣ B.charpoly
      rw [← Matrix.fromBlocks_toBlocks B, h21, h22, Matrix.charpoly_fromBlocks_zero₂₁]
      exact dvd_mul_left _ _
    obtain ⟨c, hc⟩ := ih hq g hg
    let e : Fin 1 ⊕ Fin n ≃ Fin (n + 1) :=
      finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))
    have e0 : e.symm 0 = Sum.inl 0 := by
      apply e.injective
      apply Fin.ext
      simp [e, finSumFinEquiv_apply_left]
    have es (i : Fin n) : e.symm i.succ = Sum.inr i := by
      apply e.injective
      apply Fin.ext
      simp [e, finSumFinEquiv_apply_right]
    obtain ⟨h21, h22⟩ := quotient_blocks W f hW bW c
    refine ⟨(bW.sumQuot c).reindex e, ?_⟩
    intro i j hij
    simp only [LinearMap.toMatrix_apply, Basis.repr_reindex_apply, Basis.reindex_apply]
    cases i using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ hij).elim
    | succ i =>
      cases j using Fin.cases with
      | zero =>
        rw [e0, es]
        simpa only [Matrix.toBlocks₂₁, Matrix.of_apply, LinearMap.toMatrix_apply, Matrix.zero_apply] using
          congrFun (congrFun h21 i) 0
      | succ j =>
        rw [es, es]
        have hij' : j < i := Fin.succ_lt_succ_iff.mp hij
        simpa only [Matrix.toBlocks₂₂, Matrix.of_apply, LinearMap.toMatrix_apply] using
          (congrFun (congrFun h22 i) j).trans (hc hij')

private abbrev commutator (K : Type*) {B : Type*} [Field K] [Ring B] [Algebra K B] (a : B) :
    Module.End K B :=
  LinearMap.mulLeft K a - LinearMap.mulRight K a

private theorem charpoly_commutator_equiv {K B D : Type*} [Field K] [Ring B] [Ring D]
    [Algebra K B] [Algebra K D] [FiniteDimensional K B] [FiniteDimensional K D]
    (e : B ≃ₐ[K] D) (a : B) :
    (commutator K (e a)).charpoly = (commutator K a).charpoly := by
  have h : e.toLinearEquiv.conj (commutator K a) = commutator K (e a) := by
    ext x
    change e (a * e.symm x - e.symm x * a) = e a * x - x * e a
    simp
  rw [← h, LinearEquiv.charpoly_conj]

private theorem commutator_matrix_apply {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (i j k l : Fin n) :
    LinearMap.toMatrix (Matrix.stdBasis K (Fin n) (Fin n))
      (Matrix.stdBasis K (Fin n) (Fin n)) (commutator K A) (i, j) (k, l) =
        (if j = l then A i k else 0) - (if i = k then A l j else 0) := by
  rw [LinearMap.toMatrix_apply, Matrix.stdBasis_eq_single]
  have h (B : Matrix (Fin n) (Fin n) K) :
      (Matrix.stdBasis K (Fin n) (Fin n)).repr B (i, j) = B i j := by
    simp [Matrix.stdBasis, Pi.basis_repr]
  rw [h]
  change (A * Matrix.single k l (1 : K)) i j - (Matrix.single k l (1 : K) * A) i j = _
  by_cases h₁ : j = l <;> by_cases h₂ : i = k
  all_goals simp [h₁, h₂, Matrix.mul_single_apply_same, Matrix.single_mul_apply_same,
    Matrix.mul_single_apply_of_ne, Matrix.single_mul_apply_of_ne]

private theorem charpoly_commutator_map {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) F) :
    (commutator F A).charpoly.map (algebraMap F K) =
      (commutator K (A.map (algebraMap F K))).charpoly := by
  rw [← LinearMap.charpoly_toMatrix (commutator F A) (Matrix.stdBasis F _ _),
    ← LinearMap.charpoly_toMatrix (commutator K (A.map (algebraMap F K))) (Matrix.stdBasis K _ _),
    ← Matrix.charpoly_map]
  congr 1
  ext ⟨i, j⟩ ⟨k, l⟩ : 1
  rw [Matrix.map_apply, commutator_matrix_apply, commutator_matrix_apply, map_sub]
  by_cases h₁ : j = l <;> by_cases h₂ : i = k <;> simp [h₁, h₂]

private theorem charpoly_commutator_triangular {K : Type*} [Field K] {n : ℕ}
    (T : Matrix (Fin n) (Fin n) K) (hT : T.IsUpperTriangular) :
    (commutator K T).charpoly = ∏ i, ∏ j, (X - C (T i i - T j j)) := by
  let M := LinearMap.toMatrix (Matrix.stdBasis K (Fin n) (Fin n))
    (Matrix.stdBasis K (Fin n) (Fin n)) (commutator K T)
  let e : (Fin n × Fin n) ≃ Lex (Fin n × Fin n) :=
    (Equiv.prodCongr (Equiv.refl _) Fin.revPerm).trans toLex
  rw [← LinearMap.charpoly_toMatrix (commutator K T) (Matrix.stdBasis K _ _)]
  change M.charpoly = _
  rw [← Matrix.charpoly_reindex e M, Matrix.charpoly_of_isUpperTriangular]
  · rw [← Finset.prod_product']
    apply Fintype.prod_equiv e.symm
    rintro ⟨i, j⟩
    change X - C (M (i, j.rev) (i, j.rev)) = X - C (T i i - T j.rev j.rev)
    exact congrArg (fun x => X - C x) (by
      simpa only [if_pos rfl, if_true] using commutator_matrix_apply T i j.rev i j.rev)
  · rintro ⟨i, j⟩ ⟨k, l⟩ hab
    have hab' : k < i ∨ k = i ∧ l < j := Prod.Lex.lt_iff.mp hab
    change M (i, j.rev) (k, l.rev) = 0
    have hentry := commutator_matrix_apply T i j.rev k l.rev
    change M (i, j.rev) (k, l.rev) = _ at hentry
    rw [hentry]
    rcases hab' with h | ⟨rfl, h⟩
    · simp [hT h, h.ne']
    · have hrev : j.rev < l.rev := Fin.rev_lt_rev.mpr h
      have hzero : T l.rev j.rev = 0 := hT hrev
      rw [if_neg hrev.ne, if_pos rfl, hzero, sub_zero]

private theorem roots_linear_factors {K : Type*} [Field K] {n : ℕ} (d : Fin n → K) :
    (∏ i, (X - C (d i))).roots = Finset.univ.val.map d := by
  simpa only [Multiset.map_map, Function.comp_def, Finset.prod] using
    Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map d)

private theorem pairwise_product_eq {K : Type*} [Field K] {n : ℕ} {d e : Fin n → K}
    (h : (∏ i, (X - C (d i))) = ∏ i, (X - C (e i))) :
    (∏ i, ∏ j, (X - C (d i - d j))) = ∏ i, ∏ j, (X - C (e i - e j)) := by
  have hr := congrArg Polynomial.roots h
  rw [roots_linear_factors, roots_linear_factors] at hr
  let factors (s : Multiset K) :=
    (s.map fun x => (s.map fun y => X - C (x - y)).prod).prod
  have hp (v : Fin n → K) :
      factors (Finset.univ.val.map v) = ∏ i, ∏ j, (X - C (v i - v j)) := by
    simp only [factors, Multiset.map_map, Function.comp_def, Finset.prod]
  rw [← hp d, ← hp e, hr]

private theorem split_case {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (ev : Fin n → K)
    (h : A.charpoly = ∏ i, (X - C (ev i))) :
    (commutator K A).charpoly = ∏ i, ∏ j, (X - C (ev i - ev j)) := by
  classical
  let f := Matrix.toLinAlgEquiv' A
  have hf : f.charpoly = ∏ i, (X - C (ev i)) := by
    change A.toLin'.charpoly = _
    rwa [Matrix.charpoly_toLin']
  obtain ⟨b, hb⟩ := exists_triangular_basis n (by simp) f
    (by rw [hf]; exact Splits.prod fun i _ => Splits.X_sub_C (ev i))
  let e := Matrix.toLinAlgEquiv'.trans (LinearMap.toMatrixAlgEquiv b)
  let T := LinearMap.toMatrix b b f
  have hT : T.charpoly = ∏ i, (X - C (T i i)) := Matrix.charpoly_of_isUpperTriangular T hb
  have heT : e A = T := rfl
  rw [← charpoly_commutator_equiv e A, heT, charpoly_commutator_triangular T hb]
  apply pairwise_product_eq
  rw [← hT, LinearMap.charpoly_toMatrix, hf]

end OMA.Mo482481

open OMA.Mo482481 in
theorem OMA.solution : type_of% @OMA.S_mo_482481.main := by
  intro F K _ _ _ n A ev h
  change (commutator F A).charpoly.map (algebraMap F K) = _
  rw [charpoly_commutator_map]
  exact split_case _ ev ((Matrix.charpoly_map A (algebraMap F K)).trans h)