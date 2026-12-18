import OMAStatements.S_mo_467005

namespace OMA.S_mo_467005
open scoped Fin.NatCast
variable {R : Type*} [CommRing R] {n : ℕ} (x : Fin (n+1) → R)

lemma path_step (i : Fin (n+1)) (k : ℕ) :
    path x i (k+1) = x i * path x (i+1) k := by
  simp only [path,Finset.prod_range_succ',Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro t ht
  congr 1
  ac_rfl

lemma path_cycle (i : Fin (n+1)) : path x i (n+1) = ∏ j, x j := by
  rw [path,Finset.prod_range]
  simpa using Equiv.prod_comp (Equiv.addLeft i) x

lemma difference_entry (i j : Fin (n+1)) :
    circular x i j - x i * circular x (i+1) j =
      if i=j then 1-∏ k, x k else 0 := by
  change path x i (j-i).val - x i * path x (i+1) (j-(i+1)).val = _
  by_cases h : i=j
  · subst j
    simp only [sub_self,Fin.val_zero,if_true]
    rw [show i-(i+1) = -1 by abel, Fin.coe_neg_one, ←path_step, path_cycle]
    simp [path]
  · rw [if_neg h,sub_eq_zero,←path_step]
    congr 1
    have hn : j-i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    rw [show j-(i+1) = (j-i)-1 by abel,Fin.val_sub_one_of_ne_zero hn]
    have := Fin.val_ne_zero_iff.mpr hn
    omega

lemma shift_mul (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (i j : Fin (n+1)) :
    (shift x * M) i j = x i * M (i+1) j := by
  simp [Matrix.mul_apply,shift,ite_mul]

lemma cyclic_difference :
    (1-shift x) * circular x = (1-∏ i, x i) • 1 := by
  ext i j
  simp only [sub_mul,one_mul,Matrix.sub_apply,shift_mul,difference_entry,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply]
  split_ifs <;> simp

private def upperStep : Matrix (Fin (n+1)) (Fin (n+1)) R := 1-Matrix.of
    (fun i j => if i = Fin.last n then 0 else shift x i j)

private lemma upper_mul (M : Matrix (Fin (n+1)) (Fin (n+1)) R) (i j : Fin (n+1)) :
    (upperStep x * M) i j = if i=Fin.last n then M i j else M i j - x i*M (i+1) j := by
  by_cases h : i=Fin.last n <;> simp [upperStep,sub_mul,one_mul,Matrix.mul_apply,h,shift,ite_mul,Matrix.one_apply]

private lemma fin_succ_gt (i : Fin (n+1)) (hi : i ≠ Fin.last n) : i < i+1 := by
  have hv : i.val+1 < n+1 := by have := i.isLt; have := Fin.val_ne_of_ne hi; simp at this; omega
  change i.val < (i+1).val
  rw [Fin.val_add_one_of_lt' hv]
  omega

lemma circular_det : (circular x).det = (1-∏ i, x i)^n := by
  classical
  have hU : (upperStep x).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    by_cases hi : i=Fin.last n
    · subst i
      simp [upperStep,hji.ne']
    · have hn : i+1 ≠ j := ne_of_gt (hji.trans (fin_succ_gt i hi))
      simp [upperStep,hji.ne',hi,shift,hn]
  have hd : (upperStep x).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU]
    apply Finset.prod_eq_one
    intro i _
    by_cases hi : i=Fin.last n
    · simp [upperStep,hi]
    · simp [upperStep,hi,shift,(fin_succ_gt i hi).ne']
  have hL : (upperStep x * circular x).IsLowerTriangular := by
    intro i j hij
    change i<j at hij
    have hi : i ≠ Fin.last n := ne_of_lt (hij.trans_le (Fin.le_last j))
    simp [upper_mul,hi,difference_entry,hij.ne]
  have hdiag (i : Fin (n+1)) : (upperStep x * circular x) i i =
      if i=Fin.last n then 1 else 1-∏ j, x j := by
    by_cases hi : i=Fin.last n
    · simp [upper_mul,hi,circular,path]
    · simp only [upper_mul,if_neg hi,difference_entry,if_true]
  calc
    (circular x).det = (upperStep x).det * (circular x).det := by rw [hd,one_mul]
    _ = _ := by
      rw [←Matrix.det_mul,Matrix.det_of_isLowerTriangular _ hL,Fin.prod_univ_castSucc]
      simp [hdiag,Fin.castSucc_ne_last]

end OMA.S_mo_467005

theorem OMA.solution : type_of% @OMA.S_mo_467005.main := by
  intro n x _
  refine ⟨OMA.S_mo_467005.circular_det x,?_⟩
  intro hp
  apply Matrix.inv_eq_left_inv
  rw [Matrix.smul_mul,OMA.S_mo_467005.cyclic_difference,smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr hp.symm), one_smul]
