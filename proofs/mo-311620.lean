import OMAStatements.S_mo_311620

namespace OMA.S_mo_311620

open Matrix
open scoped Matrix

private lemma det_one_add {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    (1+M).det = ∑ s : Finset ι, (M.submatrix (fun i : s => i.val) (fun j : s => j.val)).det := by
  rw [add_comm]
  let D := (detRowAlternating : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ)
  change D (M.row + (1 : Matrix ι ι ℝ).row) = _
  rw [D.map_add_univ]
  exact Finset.sum_congr rfl fun s _ ↦ det_piecewise_one_eq_submatrix_det M s

private lemma det_offdiag_ne {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) (h : Fintype.card ι ≠ Fintype.card κ) :
    (fromBlocks 0 A B 0).det = 0 := by
  by_contra hh
  let H := fromBlocks 0 A B 0
  have hs : H*H = fromBlocks (A*B) 0 0 (B*A) := by simp [H,fromBlocks_multiply]
  have hd := congrArg Matrix.det hs
  rw [det_mul,det_fromBlocks_zero₂₁] at hd
  have hp : (A*B).det * (B*A).det ≠ 0 := hd ▸ mul_ne_zero hh hh
  have hAB := Matrix.rank_of_det_ne_zero (left_ne_zero_of_mul hp)
  have hBA := Matrix.rank_of_det_ne_zero (right_ne_zero_of_mul hp)
  exact h (le_antisymm (hAB ▸ (rank_mul_le_left A B).trans A.rank_le_card_width)
    (hBA ▸ (rank_mul_le_left B A).trans B.rank_le_card_width))

private lemma det_offdiag {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ) :
    (fromBlocks 0 A B 0).det = (-1 : ℝ)^Fintype.card ι * A.det * B.det := by
  let I : Matrix ι ι ℝ := 1
  let K := fromBlocks (0 : Matrix ι ι ℝ) I I 0
  let L := fromBlocks I (0 : Matrix ι ι ℝ) I I
  have hL : L.det=1 := by simp [L,I]
  have hKL : K*L = fromBlocks I I I (0 : Matrix ι ι ℝ) := by simp [I,K,L,fromBlocks_multiply]
  have hK := congrArg Matrix.det hKL
  rw [det_mul,hL,mul_one] at hK
  have hK' : K.det=(-1:ℝ)^Fintype.card ι := by simpa [I,det_neg] using hK
  have hb : fromBlocks A 0 0 B * K = fromBlocks 0 A B 0 := by simp [K,I,fromBlocks_multiply]
  rw [← hb,det_mul,hK',det_fromBlocks_zero₂₁]; ring

private def splitEquiv {α β : Type*} (s : Finset α) (t : Finset β) :
    (s ⊕ t) ≃ (s.disjSum t) where
  toFun
    | .inl i => ⟨.inl i.val, Finset.inl_mem_disjSum.mpr i.property⟩
    | .inr j => ⟨.inr j.val, Finset.inr_mem_disjSum.mpr j.property⟩
  invFun
    | ⟨.inl i,h⟩ => .inl ⟨i, Finset.inl_mem_disjSum.mp h⟩
    | ⟨.inr j,h⟩ => .inr ⟨j, Finset.inr_mem_disjSum.mp h⟩
  left_inv := by rintro (i | j) <;> rfl
  right_inv := by rintro ⟨(i | j), h⟩ <;> rfl

private lemma det_restrict {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (A : Matrix ι κ ℝ) (B : Matrix κ ι ℝ) (s : Finset ι) (t : Finset κ) :
    ((fromBlocks 0 A B 0).submatrix (fun x : s.disjSum t => x.val) (fun x : s.disjSum t => x.val)).det =
    (fromBlocks 0 (A.submatrix (fun i : s => i.val) (fun j : t => j.val))
      (B.submatrix (fun i : t => i.val) (fun j : s => j.val)) 0).det := by
  rw [← det_submatrix_equiv_self (splitEquiv s t)]
  congr 1
  ext (i | i) (j | j) <;> rfl

end OMA.S_mo_311620
namespace OMA.S_mo_311620

open Matrix
open scoped Matrix

private lemma minor_term {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (d : Fin n → ℝ)
    (T : Finset (Fin r)) (J : Finset (Fin n)) :
    ((fromBlocks 0 U.transpose (diagonal d * U) 0).submatrix
      (fun x : T.disjSum J => x.val) (fun x : T.disjSum J => x.val)).det =
    (-1 : ℝ)^T.card * minorSq U J T * ∏ j ∈ J, d j := by
  rw [det_restrict]
  by_cases h : T.card = J.card
  · let e := rowEquiv T J h
    let W := U.submatrix (fun i : T => (e i : Fin n)) (fun j : T => (j : Fin r))
    let g : T → ℝ := fun i => d (e i).val
    let E := Equiv.sumCongr (Equiv.refl T) e
    have hre : ((fromBlocks 0
        (U.transpose.submatrix (fun i : T => i.val) (fun j : J => j.val))
        ((diagonal d * U).submatrix (fun i : J => i.val) (fun j : T => j.val)) 0).submatrix
        E E) = fromBlocks 0 W.transpose (diagonal g * W) 0 := by
      ext (i | i) (j | j)
      · rfl
      · rfl
      · change (diagonal d * U) (e i).val j.val = (diagonal g * W) i j
        simp [diagonal_mul,g,W]
      · rfl
    have hw : ∏ i : T, g i = ∏ j ∈ J, d j :=
      (e.prod_comp (fun j : J => d j.val)).trans (Finset.prod_coe_sort J d)
    rw [← det_submatrix_equiv_self E,hre,det_offdiag,det_transpose,det_mul,det_diagonal,hw]
    simp only [minorSq,dif_pos h,Fintype.card_coe]
    change (-1:ℝ)^T.card * W.det * ((∏ j ∈ J, d j)*W.det) = _ * W.det^2 * _
    ring
  · rw [det_offdiag_ne _ _ (by simpa using h)]
    simp [minorSq,h]

private lemma det_weighted {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) (d : Fin n → ℝ) :
    (1 - U.transpose * diagonal d * U).det =
      ∑ T : Finset (Fin r), ∑ J : Finset (Fin n),
        (-1 : ℝ)^T.card * minorSq U J T * ∏ j ∈ J, d j := by
  let H := fromBlocks 0 U.transpose (diagonal d * U) 0
  have hH : 1 + H = fromBlocks 1 U.transpose (diagonal d * U) 1 := by
    dsimp only [H]
    rw [← fromBlocks_one (l := Fin r) (m := Fin n), fromBlocks_add]
    simp
  rw [Matrix.mul_assoc,← det_fromBlocks_one₂₂,← hH,det_one_add]
  let f (w : Finset (Fin r ⊕ Fin n)) := (H.submatrix (fun i : w => i.val) (fun j : w => j.val)).det
  change ∑ w, f w = _
  rw [← Finset.sumEquiv.symm.toEquiv.sum_comp f,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun J _ ↦ minor_term U d T J

end OMA.S_mo_311620

open OMA.S_mo_311620 in
theorem OMA.solution : type_of% @OMA.S_mo_311620.main := by
  intro n r U eigenvalue t _
  simpa [div_eq_mul_inv,Finset.prod_inv_distrib] using det_weighted U (fun i => (t-eigenvalue i)⁻¹)
