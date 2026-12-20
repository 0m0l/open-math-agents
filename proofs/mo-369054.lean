import OMAStatements.S_mo_369054
import Mathlib
open Matrix hiding row
open OMA.S_mo_369054
private def row (n : ℕ) (a : Fin (n+1)) : Fin n → ℤ := fun j => if a.val ≤ j.val then 1 else 0 
private lemma stepR (n : ℕ) (a : Fin (n+1)) : (_root_.row n a) ᵥ* M n = _root_.row n (a+1) - _root_.row n 0 := by
  have hd : IsUnit (C n).det := by
    rw [Matrix.det_of_upperTriangular]
    · simp [C]
    · intro i j h
      exact if_neg (not_le_of_gt h)
  by_cases ha : a.val < n
  · let i : Fin n := ⟨a.val,ha⟩
    rw [M, Matrix.vecMul_neg]
    change -(C n * ((C n)⁻¹ * (C n).transpose)) i = _
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd, one_mul]
    funext j
    have hv : (a+1).val = a.val+1 := by rw [Fin.val_add_one]; split <;> simp_all [Fin.ext_iff] <;> omega
    simp [_root_.row,C,Matrix.transpose_apply,i,hv,Fin.le_def]; split <;> split <;> omega
  · have he : _root_.row n a = 0 := by funext j; simp [_root_.row,show ¬ a.val ≤ j.val by omega]
    have hh : a = Fin.last n := Fin.ext (by simp; omega)
    rw [he,hh]; simp
open scoped Fin.NatCast
private lemma iterR (n k : ℕ) (a b : Fin (n+1)) : (_root_.row n a - _root_.row n b) ᵥ* (M n ^ k) = _root_.row n (a+k) - _root_.row n (b+k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.sub_vecMul, stepR, stepR]; simp [Nat.cast_succ,add_assoc]
theorem OMA.solution : type_of% @OMA.S_mo_369054.main := by
  intro n hn
  have hz : _root_.row n (Fin.last n) = 0 := by funext j; simp [_root_.row, Nat.not_le_of_lt j.isLt]
  constructor
  · ext i j
    let a : Fin (n+1) := i.castSucc
    have he : _root_.row n a - _root_.row n (a+1) = Pi.single i 1 := by
      funext t
      have hv : (a+1).val = i.val+1 := by rw [Fin.val_add_one]; split <;> simp_all [a,Fin.ext_iff] <;> omega
      simp [_root_.row,hv,a,Pi.single_apply,Fin.ext_iff]; split <;> split <;> split <;> omega
    have h := iterR n (n+1) a (a+1)
    simp only [Fin.natCast_self,add_zero,he,Matrix.single_vecMul,one_smul] at h
    simpa [Matrix.one_apply,Pi.single_apply,eq_comm] using congrFun h j
  · intro k hk hkn h
    have hh := iterR n k 0 (Fin.last n)
    rw [h,Matrix.vecMul_one,hz,sub_zero] at hh
    have hv : (k : Fin (n+1)).val = k := Nat.mod_eq_of_lt (by omega)
    have hj := congrFun hh (⟨0,by omega⟩ : Fin n)
    simp [_root_.row,hv,show ¬ k ≤ 0 by omega] at hj
    split at hj <;> omega
