import OMAStatements.S_mo_88159
import Mathlib

-- Problem: mo-88159
-- Upstream: https://mathoverflow.net/questions/88159
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MvPolynomial OMA.S_mo_88159

namespace OMA.Aux_mo_88159

variable {k : ℕ} (Q : Matrix.orthogonalGroup (Fin k) ℝ)

lemma chain (P : MvPolynomial (Fin k) ℝ) (j : Fin k) :
    pderiv j (orthAct Q P) = ∑ i, C (Q.val i j) * orthAct Q (pderiv i P) := by
  unfold orthAct
  induction P using MvPolynomial.induction_on with
  | C a => simp [algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p n hp =>
    simp only [map_mul, pderiv_mul, hp, aeval_X, map_sum,
      pderiv_X, Pi.single_apply, map_add, mul_add, Finset.sum_add_distrib,
      Finset.sum_mul, mul_assoc]
    simp [apply_ite, mul_comm]

lemma contract (P : MvPolynomial (Fin k) ℝ) (i : Fin k) :
    ∑ j, C (Q.val i j) * pderiv j (orthAct Q P) = orthAct Q (pderiv i P) := by
  have h (l : Fin k) : ∑ j, Q.val i j * Q.val l j = if i = l then 1 else 0 := by
    have e : Q.val * star Q.val = 1 := Q.property.2
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.one_apply] using
      congrArg (fun M => M i l) e
  simp only [chain, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, h]
  simp [apply_ite]

end OMA.Aux_mo_88159

theorem OMA.solution : type_of% @OMA.S_mo_88159.main := by
  intro k Q P
  unfold laplacian
  simp only [OMA.Aux_mo_88159.chain Q P, map_sum, pderiv_C_mul]
  rw [Finset.sum_comm]
  simp only [OMA.Aux_mo_88159.contract]
  unfold orthAct
  rw [map_sum]
