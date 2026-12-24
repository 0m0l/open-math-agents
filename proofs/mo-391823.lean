import OMAStatements.S_mo_391823
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

open OMA.S_mo_391823

namespace OMA.P_mo_391823

lemma cramer {n : ℕ} (Z : Module.Basis (Nat.Partition n) ℚ (Profile n)) (l : Nat.Partition n)
    (x : Profile n) : ((rows Z).updateRow l x).det = Z.repr x l * (rows Z).det := by
  have h := Matrix.det_updateRow_sum (rows Z) l (fun k => Z.repr x k)
  have hs : (∑ k, (fun k => Z.repr x k) k • (rows Z) k) = x := Z.sum_repr x
  rw [hs] at h
  exact h.trans (smul_eq_mul _ _)

lemma det_ne {n : ℕ} (Z : Module.Basis (Nat.Partition n) ℚ (Profile n)) :
    (rows Z).det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
  apply hv
  have hli := Fintype.linearIndependent_iff.mp Z.linearIndependent v
  funext i
  apply hli
  funext j
  have := congrFun hv0 j
  simpa [Matrix.vecMul, dotProduct, rows, Finset.sum_apply] using this

end OMA.P_mo_391823

theorem OMA.solution : type_of% @OMA.S_mo_391823.main := by
  intro m d Z f V l
  have hdet := OMA.P_mo_391823.det_ne Z
  have key : ∀ w : Profile d, evaluation (skew Z f V l) w =
      ((rows Z).updateRow l (replacement f V w)).det / (rows Z).det := by
    intro w
    rw [OMA.P_mo_391823.cramer, mul_div_cancel_right₀ _ hdet]
    simp only [evaluation, skew, replacement, map_sum, map_smul, Finsupp.coe_finset_sum,
      Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => by ring
  refine ⟨hdet, key, ?_, fun N => key _⟩
  intro t
  rw [← key]
  simp [evaluation, unitWeight]
