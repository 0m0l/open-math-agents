import OMAStatements.S_mo_130132

open OMA.S_mo_130132
open scoped BigOperators

namespace OMA.P_mo_130132

variable {n : ℕ} {ι : Type} [Fintype ι]
variable {P : RootPairing ι ℤ (Lattice n) (Lattice n)}

private lemma mem_positive (b : P.Base) (i : ι) :
    i ∈ positive b ↔ b.IsPos i := by
  classical
  simp [positive]

private lemma rhoShift_eq_inversionShift (b : P.Base) (w : P.weylGroup) :
    rhoShift b w = inversionShift b w := by
  classical
  let := P.indexNeg
  let e := P.weylGroupToPerm w
  have neg_root (i : ι) : P.root (-i) = -P.root i :=
    P.root_eq_neg_iff.mpr rfl
  have pos_neg (i : ι) : b.IsPos (-i) ↔ ¬ b.IsPos i :=
    RootPairing.Base.IsPos.neg_iff_not b i
  have act_root (i : ι) : w • P.root i = P.root (e i) :=
    P.weylGroup_apply_root w i
  have e_neg (i : ι) : e (-i) = -(e i) := by
    apply P.root.injective
    calc
      P.root (e (-i)) = w • P.root (-i) := (act_root (-i)).symm
      _ = -P.root (e i) := by rw [neg_root, smul_neg, act_root]
      _ = P.root (-(e i)) := (neg_root _).symm
  have einv_neg (i : ι) : e.symm (-i) = -(e.symm i) := by
    apply e.injective
    rw [e.apply_symm_apply, e_neg, e.apply_symm_apply]
  have kept :
      ∑ i ∈ (positive b).filter (fun i => b.IsPos (e i)), P.root (e i) =
        ∑ i ∈ (positive b).filter (fun i => b.IsPos (e.symm i)), P.root i := by
    refine Finset.sum_nbij' e e.symm ?_ ?_ (fun i _ => e.symm_apply_apply i)
      (fun i _ => e.apply_symm_apply i) (fun _ _ => rfl)
    · intro i hi
      simp only [Finset.mem_filter, mem_positive] at hi ⊢
      simpa only [e.symm_apply_apply] using hi.symm
    · intro i hi
      simp only [Finset.mem_filter, mem_positive] at hi ⊢
      simpa only [e.apply_symm_apply] using hi.symm
  have reversed :
      ∑ i ∈ (positive b).filter (fun i => ¬ b.IsPos (e i)), P.root (e i) =
        ∑ i ∈ (positive b).filter (fun i => ¬ b.IsPos (e.symm i)), -P.root i := by
    refine Finset.sum_nbij' (fun i => -(e i)) (fun i => e.symm (-i)) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, mem_positive] at hi ⊢
      simpa only [pos_neg, einv_neg, e.symm_apply_apply, not_not] using hi.symm
    · intro i hi
      simp only [Finset.mem_filter, mem_positive] at hi ⊢
      simpa only [einv_neg, e_neg, pos_neg, e.apply_symm_apply, not_not] using hi.symm
    · intro i _
      rw [neg_neg, e.symm_apply_apply]
    · intro i _
      rw [e.apply_symm_apply, neg_neg]
    · intro i _
      rw [neg_root, neg_neg]
  have hsum :
      w • twoRho b =
        (∑ i ∈ (positive b).filter (fun i => b.IsPos (e.symm i)), P.root i) -
        ∑ i ∈ (positive b).filter (fun i => ¬ b.IsPos (e.symm i)), P.root i := by
    simp only [twoRho, Finset.smul_sum, act_root]
    rw [← Finset.sum_filter_add_sum_filter_not (positive b) (fun i => b.IsPos (e i)),
      kept, reversed, Finset.sum_neg_distrib, sub_eq_add_neg]
  have hpart :
      (∑ i ∈ (positive b).filter (fun i => b.IsPos (e.symm i)), P.root i) +
        ∑ i ∈ (positive b).filter (fun i => ¬ b.IsPos (e.symm i)), P.root i =
      twoRho b :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hshift : w • twoRho b = twoRho b + inversionShift b w + inversionShift b w := by
    rw [hsum, ← hpart, inversionShift]
    abel
  funext j
  have hj := congrFun hshift j
  simp only [Pi.add_apply] at hj
  change ((w • twoRho b) j - twoRho b j) / 2 = inversionShift b w j
  omega

private lemma denominator_ne_zero (b : P.Base) : denominator b ≠ 0 := by
  unfold denominator
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro i _ hi
  have hm : monomial (-P.root i) = 1 := (sub_eq_zero.mp hi).symm
  have h : AddMonoidAlgebra.of ℂ (Lattice n) (.ofAdd (-P.root i)) =
      AddMonoidAlgebra.of ℂ (Lattice n) 1 := by
    simpa only [monomial, AddMonoidAlgebra.of'_eq_of, map_one] using hm
  have hr := congrArg Multiplicative.toAdd (AddMonoidAlgebra.of_injective h)
  exact P.ne_zero i (neg_eq_zero.mp hr)

private lemma specialize_monomial (s : Multiplicative (Lattice n) →* ℂˣ) (ν : Lattice n) :
    specialize s (monomial ν) = (s (.ofAdd ν) : ℂ) := by
  simp only [specialize, monomial, AddMonoidAlgebra.of'_eq_of, AddMonoidAlgebra.lift_of,
    MonoidHom.comp_apply, Units.coeHom_apply]

end OMA.P_mo_130132

open OMA.P_mo_130132

theorem OMA.solution : type_of% @OMA.S_mo_130132.main := by
  intro n ι _ P _ _ b p f _ _ μ _ whittaker character hCS hWeyl s
  have hshift : inversionShift b = rhoShift b := funext fun w =>
    (rhoShift_eq_inversionShift b w).symm
  rw [hshift, ← hWeyl, ← mul_assoc] at hCS
  have h : whittaker =
      algebraMap ℂ (GroupAlgebra n) (modulusFactor b (p ^ f) μ) *
      deformedFactor b ((p ^ f : ℕ) : ℂ) * character :=
    mul_right_cancel₀ (denominator_ne_zero b) hCS
  rw [h]
  simp only [deformedFactor, map_mul, map_prod, map_sub, map_one, AlgHom.commutes,
    Algebra.algebraMap_self_apply, specialize_monomial]
