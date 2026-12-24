import OMAStatements.S_mo_376572
-- Credit: @NotAnonymous33
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace LeafIndex
open OMA.S_mo_376572 Matrix Module
open scoped ComplexOrder
noncomputable section

variable {n k : ℕ}

lemma detFormula (C : Charts n k) (ε : ℝ) (p : Fin C.count) :
    jac C ε p = ε ^ k * (if Even (morseIndex C p) then 1 else -1) := by
  unfold jac morseIndex
  rw [det_fromBlocks_zero₂₁, det_one, one_mul, det_diagonal, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.prod_filter,
    Finset.prod_const, neg_one_pow_eq_ite]

lemma transverse (C : Charts n k) {ε : ℝ} (he : 0 < ε) (p : Fin C.count) :
    jac C ε p ≠ 0 := by
  rw [detFormula]
  split <;> exact mul_ne_zero (pow_ne_zero _ he.ne') (by norm_num)

lemma signs (C : Charts n k) {ε : ℝ} (he : 0 < ε) :
    intersection C ε = ∑ p, (if Even (morseIndex C p) then (1:ℤ) else -1) := by
  apply Finset.sum_congr rfl
  intro p _
  have hp := pow_pos he k
  rw [detFormula]
  by_cases hv : Even (morseIndex C p)
  · simp [hv,hp]
  · simp [hv,hp,hp.le]

lemma total (C : Charts n k) {ε : ℝ} (he : 0 < ε) :
    intersection C ε = (Fintype.card (Pos C) : ℤ) - (Fintype.card (Neg C) : ℤ) := by
  rw [signs C he]
  unfold Pos OMA.S_mo_376572.Neg
  rw [Fintype.card_subtype,Fintype.card_subtype,← Finset.sum_boole,← Finset.sum_boole,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : Even (morseIndex C p) <;> simp [h]

lemma nullity {a b : Type} [Fintype a] [Fintype b] (D : Matrix b a ℂ) :
    D.rank + finrank ℂ (LinearMap.ker D.mulVecLin) = Fintype.card a := by
  unfold Matrix.rank
  rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_fintype_fun_eq_card]

lemma interpreted (C : Charts n k) {ε : ℝ} (he : 0 < ε) (D : Fold C) :
    intersection C ε = eulerIndex C D := by
  have h := nullity D
  have t := nullity D.conjTranspose
  rw [Matrix.rank_conjTranspose] at t
  rw [total C he]
  unfold eulerIndex
  omega

lemma parity (C : Charts n k) {ε : ℝ} (he : 0 < ε) :
    intersection C ε % 2 = (C.count:ℤ) % 2 := by
  rw [total C he]
  unfold Pos OMA.S_mo_376572.Neg
  rw [Fintype.card_subtype_compl,Fintype.card_fin]
  have h := Fintype.card_subtype_le (fun p => Even (morseIndex C p))
  rw [Fintype.card_fin] at h
  omega

end
end LeafIndex

namespace LeafIndex
open OMA.S_mo_376572 Matrix Module
noncomputable section

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

lemma unitaryCompact (U : H ≃ₗᵢ[ℂ] K) (A : H →L[ℂ] H) (h : IsCompactOperator A) :
    IsCompactOperator (U.conjStarAlgEquiv A) := by
  exact (h.comp_clm U.symm.toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    U.toContinuousLinearEquiv.toContinuousLinearMap

lemma algebra (U : H ≃ₗᵢ[ℂ] K) :
    U.conjStarAlgEquiv '' {A : H →L[ℂ] H | IsCompactOperator A} =
      {B : K →L[ℂ] K | IsCompactOperator B} := by
  ext B
  constructor
  · rintro ⟨A,hA,rfl⟩
    exact unitaryCompact U A hA
  · intro h
    refine ⟨U.symm.conjStarAlgEquiv B,unitaryCompact U.symm B h,?_⟩
    ext x
    simp

lemma sphereCount (ε : ℝ) (he : 0 < ε) : intersection sphere ε = 2 := by
  rw [signs sphere he]
  decide

lemma torusCount (n : ℕ) (ε : ℝ) (he : 0 < ε) : intersection (torus n) ε = 0 := by
  rw [signs (torus n) he]
  change (∑ p : Fin 4, if Even ((Finset.univ.filter (fun i : Fin 2 =>
    (if i.val = 0 then decide (p.val ≥ 2) else decide (p.val % 2 = 1)) = true)).card) then
    (1 : ℤ) else -1) = 0
  decide

lemma disjoint (ε : ℝ) (he : 0 < ε) (hs : ε < 1) (p : T × T) : shift ε p ≠ p := by
  intro h
  have hh : (ε : T) = 0 := by
    have h' : p.1 + (ε : T) = p.1 := congrArg Prod.fst h
    exact add_left_cancel (h'.trans (add_zero p.1).symm)
  have h0 : ε = 0 :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := 1) (a := 0)
      (show ε ∈ Set.Ico (0:ℝ) (0+1) from ⟨he.le,by simpa using hs⟩)
      (show (0:ℝ) ∈ Set.Ico 0 (0+1) by simp)).mp (by simpa using hh)
  exact he.ne' h0

end
end LeafIndex

open LeafIndex OMA.S_mo_376572 in
theorem OMA.solution : type_of% @OMA.S_mo_376572.main := by
  refine ⟨?_,?_,algebra,?_,disjoint⟩
  · intro n k C ε he
    exact ⟨transverse C he,interpreted C he,parity C he⟩
  · intro n k I C D ε he
    exact iSup_congr fun i => by rw [interpreted (C i) (he i) (D i)]
  · intro ε he
    exact ⟨sphereCount ε he,torusCount 2 ε he,torusCount 3 ε he⟩
