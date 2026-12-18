import OMAStatements.S_mo_92098
import Mathlib

open OMA.S_mo_92098

namespace MO92098

lemma det_rank_one {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) (a b : ℝ) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • Matrix.vecMulVec x x).det =
      a ^ (n - 1) * (a + b * ∑ i, x i ^ 2) := by
  have key : ∀ a : ℝ, a ≠ 0 →
      (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • Matrix.vecMulVec x x).det =
        a ^ (n - 1) * (a + b * ∑ i, x i ^ 2) := by
    intro a ha
    have e : a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • Matrix.vecMulVec x x =
        a • (1 + Matrix.replicateCol Unit ((b / a) • x) * Matrix.replicateRow Unit x) := by
      rw [← Matrix.vecMulVec_eq]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul, mul_add]
      field_simp
    rw [e, Matrix.det_smul, Matrix.det_one_add_replicateCol_mul_replicateRow,
      Fintype.card_fin, dotProduct_smul, smul_eq_mul]
    have hd : x ⬝ᵥ x = ∑ i, x i ^ 2 := by simp [dotProduct, sq]
    rw [hd]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
  by_cases ha : a ≠ 0
  · exact key a ha
  · push Not at ha
    subst ha
    have hc1 : Continuous fun a : ℝ =>
        (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • Matrix.vecMulVec x x).det := by
      fun_prop
    have hc2 : Continuous fun a : ℝ => a ^ (n - 1) * (a + b * ∑ i, x i ^ 2) := by
      fun_prop
    have := Continuous.ext_on (dense_compl_singleton (0 : ℝ)) hc1 hc2
      (fun a (ha : a ∈ ({0} : Set ℝ)ᶜ) => key a ha)
    exact congrFun this 0

end MO92098

open MO92098

theorem OMA.solution : type_of% @OMA.S_mo_92098.main := by
  intro n hn f hf hf' x
  let Q : (Fin n → ℝ) → ℝ := fun y => ∑ i, y i ^ 2
  have hQ : ∀ y : Fin n → ℝ, HasFDerivAt Q
      (∑ i : Fin n, ((2 : ℕ) • y i ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ) i) y := by
    intro y
    exact HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i y).pow 2
  have hL : ∀ (y : Fin n → ℝ) (j : Fin n),
      (∑ i : Fin n, ((2 : ℕ) • y i ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ) i)
        (Pi.single j 1) = 2 * y j := by
    intro y j
    simp [Pi.single_apply]
  have D1 : ∀ j : Fin n, (fun y => fderiv ℝ (fun y => f (∑ i, y i ^ 2)) y (Pi.single j 1)) =
      fun y => deriv f (Q y) * (2 * y j) := by
    intro j
    funext y
    have h := (hf (Q y)).hasDerivAt.comp_hasFDerivAt y (hQ y)
    have h2 : HasFDerivAt (fun y => f (∑ i, y i ^ 2)) _ y := h
    rw [h2.fderiv, ContinuousLinearMap.coe_smul', Pi.smul_apply, hL, smul_eq_mul]
  have H : hessian (fun y => f (∑ i, y i ^ 2)) x =
      (2 * deriv f (Q x)) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (4 * deriv (deriv f) (Q x)) • Matrix.vecMulVec x x := by
    ext i j
    simp only [hessian]
    rw [D1 j]
    have h := ((hf' (Q x)).hasDerivAt.comp_hasFDerivAt x (hQ x)).mul
      ((hasFDerivAt_apply j x).const_mul (2 : ℝ))
    have h2 : HasFDerivAt (fun y => deriv f (Q y) * (2 * y j)) _ x := h
    rw [h2.fderiv]
    simp only [ContinuousLinearMap.coe_add', Pi.add_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply, hL, smul_eq_mul,
      ContinuousLinearMap.proj_apply, Function.comp_apply]
    simp [Matrix.one_apply, Matrix.vecMulVec_apply, Pi.single_apply, eq_comm]
    split_ifs <;> ring
  rw [H, det_rank_one hn]
  simp only [Q]
  ring
