import OMAStatements.S_mo_66493

namespace OMA.S_mo_66493

open Polynomial IntermediateField

lemma exists_good_extension (F : Type) [Field F] [Fintype F] (D : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra F K) (t : K),
      ∀ p : F[X], p ≠ 0 → p.natDegree ≤ D → Polynomial.aeval t p ≠ 0 := by
  classical
  let L := AlgebraicClosure F
  have h := Polynomial.bUnion_roots_finite (algebraMap F L) D (Set.finite_univ : (Set.univ : Set F).Finite)
  obtain ⟨t, ht⟩ := h.exists_notMem
  let K := F⟮t⟯
  let : FiniteDimensional F K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := F) t)
  let : Fintype K := Fintype.ofEquiv _ (Module.finBasis F K).equivFun.toEquiv.symm
  refine ⟨K, inferInstance, inferInstance, inferInstance, AdjoinSimple.gen F t, ?_⟩
  intro p hp hd hzero
  apply ht
  apply Set.mem_iUnion_of_mem p
  apply Set.mem_iUnion_of_mem (And.intro hd (fun _ => Set.mem_univ _))
  change t ∈ p.rootSet L
  apply Polynomial.mem_rootSet.mpr
  refine ⟨hp, ?_⟩
  rw [← AdjoinSimple.coe_aeval_gen_apply, hzero]
  rfl

end OMA.S_mo_66493

namespace OMA.S_mo_66493
open Polynomial Equiv Finset

private def weight {n : ℕ} (d : Fin n → ℕ) (σ : Perm (Fin n)) := ∑ i, d (σ i)*d i

private lemma weight_bound {n : ℕ} (d : Fin n → ℕ) (σ : Perm (Fin n)) :
    weight d σ ≤ ∑ i, (d i)^2 := by
  have he := Equiv.sum_comp σ (fun i => (d i)^2)
  have h : ∑ i, 2*(d (σ i)*d i) ≤ ∑ i, ((d (σ i))^2 + (d i)^2) := by
    apply sum_le_sum
    intro i _
    simpa [mul_assoc] using two_mul_le_add_sq (d (σ i)) (d i)
  rw [← mul_sum,sum_add_distrib,he] at h
  unfold weight
  omega

private lemma weight_lt {n : ℕ} (d : Fin n → ℕ) (hd : Function.Injective d)
    (σ : Perm (Fin n)) (hσ : σ≠1) : weight d σ < ∑ i, (d i)^2 := by
  obtain ⟨j,hj⟩ : ∃ j, σ j ≠ j := by
    by_contra! h
    exact hσ (Equiv.ext h)
  have hdj : d (σ j) ≠ d j := fun h => hj (hd h)
  have h : ∑ i, 2*(d (σ i)*d i) < ∑ i, ((d (σ i))^2 + (d i)^2) := by
    apply sum_lt_sum (fun i _ => (by simpa [mul_assoc] using two_mul_le_add_sq (d (σ i)) (d i)))
    refine ⟨j,mem_univ _,?_⟩
    rcases lt_or_gt_of_ne hdj with hl | hl
    · nlinarith [Nat.sub_add_cancel hl.le,Nat.sub_pos_of_lt hl,sq_nonneg ((d j:ℤ)-d (σ j))]
    · nlinarith [Nat.sub_add_cancel hl.le,Nat.sub_pos_of_lt hl,sq_nonneg ((d j:ℤ)-d (σ j))]
  rw [← mul_sum,sum_add_distrib,Equiv.sum_comp σ (fun i => (d i)^2)] at h
  unfold weight
  omega

private noncomputable def pol {n : ℕ} {F : Type} [Field F]
    (d : Fin n → ℕ) (R : Matrix (Fin n) (Fin n) F) : F[X] :=
  ∑ σ : Perm (Fin n), monomial (weight d σ) (((↑(Perm.sign σ) : ℤ) : F)*∏ i, R (σ i) i)

private lemma pol_degree {n : ℕ} {F : Type} [Field F] (d : Fin n → ℕ) (R : Matrix (Fin n) (Fin n) F) :
    (pol d R).natDegree ≤ ∑ i, (d i)^2 := by
  exact natDegree_sum_le_of_forall_le _ _ (fun σ _ => (natDegree_monomial_le _).trans (weight_bound d σ))

private lemma pol_nonzero {n : ℕ} {F : Type} [Field F] (d : Fin n → ℕ) (hd : Function.Injective d)
    (R : Matrix (Fin n) (Fin n) F) (hR : ∀ i j, R i j≠0) : pol d R ≠ 0 := by
  intro he
  have h := congrArg (fun p : F[X] => p.coeff (∑ i, (d i)^2)) he
  have heq : (pol d R).coeff (∑ i, (d i)^2) = ∏ i, R i i := by
    rw [pol,finsetSum_coeff,sum_eq_single 1]
    · simp [weight,pow_two]
    · intro σ _ hσ
      rw [coeff_monomial,if_neg (weight_lt d hd σ hσ).ne]
    · simp
  change (pol d R).coeff _ = (0:F[X]).coeff _ at h
  rw [heq,coeff_zero] at h
  exact (prod_ne_zero_iff.mpr (fun i _ => hR i i)) h

private lemma eval_pol {n : ℕ} {F K : Type} [Field F] [Field K] [Algebra F K]
    (d : Fin n → ℕ) (R : Matrix (Fin n) (Fin n) F) (t : K) :
    aeval t (pol d R) = (twisted d R (fun j => t^(d j))).det := by
  rw [pol,map_sum,Matrix.det_apply']
  apply sum_congr rfl
  intro σ _
  simp [aeval_monomial,twisted,weight,prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← pow_mul,mul_comm,mul_left_comm,mul_assoc]

end OMA.S_mo_66493

open OMA.S_mo_66493

theorem OMA.solution : type_of% @OMA.S_mo_66493.main := by
  constructor
  · let A : Matrix (Fin 2) (Fin 2) ℝ := !![1,1; -1,1]
    exact ⟨A,A,by norm_num [A,Matrix.det_fin_two],by norm_num [A,Matrix.det_fin_two],
      by norm_num [A,Matrix.det_fin_two,Matrix.hadamard]⟩
  · intro F _ _ n d
    constructor
    · intro hd
      obtain ⟨K,hK,fK,aK,t,ht⟩ := exists_good_extension F (∑ i, (d i)^2)
      refine ⟨K,hK,fK,aK,t,ht,?_⟩
      intro R hR
      rw [← eval_pol]
      exact ht _ (pol_nonzero d hd R hR) (pol_degree d R)
    · intro hd K _ _ x
      unfold Function.Injective at hd
      push Not at hd
      obtain ⟨i,j,he,hij⟩ := hd
      apply Matrix.det_zero_of_row_eq hij
      funext k
      simp [twisted,he]
