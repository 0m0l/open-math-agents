import OMAStatements.S_mo_285860
import Mathlib.Tactic

open OMA.S_mo_285860

namespace Casimir
variable {n : ℕ} {k : Type} [Field k]

lemma splitGL (n : ℕ) (k : Type) [Field k] :
    glSplitCasimir n k = swapOp2 n k := by
  funext T p
  have term (a b : Fin n) :
      tensorAct (matUnit k a b) (matUnit k b a) T p =
        if p.1 = a then (if p.2 = b then T (b, a) else 0) else 0 := by
    by_cases ha : p.1 = a <;> by_cases hb : p.2 = b <;>
      simp [tensorAct, matUnit, ha, hb, ite_mul, mul_ite]
  simp [glSplitCasimir, term, Finset.sum_ite_irrel, swapOp2]

lemma quad (hn : (n : k) ≠ 0) (i j : Fin n) :
    slQuadCasimir n k i j = (((n : k) * (n : k) - 1) * (n : k)⁻¹) * matId n k i j := by
  have term (a b : Fin n) :
      matMul (matUnit k a b) (matUnit k b a) i j =
        if i = a then (if j = a then (1 : k) else 0) else 0 := by
    by_cases ha : i = a <;> by_cases hj : j = a <;>
      simp [matMul, matUnit, ha, hj]
  by_cases h : i = j
  · subst j
    simp [slQuadCasimir, term, matId, Finset.sum_ite_irrel]
    field_simp
  · simp [slQuadCasimir, term, matId, h, Ne.symm h, Finset.sum_ite_irrel]

lemma diag (X : Mat n k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    diagAct X T p = (∑ a, X p.1 a * T (a, p.2)) + ∑ b, X p.2 b * T (p.1, b) := by
  simp [diagAct, op2Add, tensorAct, matId, ite_mul, mul_ite, Finset.sum_ite_irrel]

lemma commute (a b : k) (X : Mat n k) (T : Fin n × Fin n → k) (p : Fin n × Fin n) :
    op2Comm (fun S q => a * S q + b * S (q.2, q.1)) (diagAct X) T p = 0 := by
  simp only [op2Comm, diag, mul_add, Finset.sum_add_distrib, Finset.mul_sum,
    mul_left_comm (X _ _) a, mul_left_comm (X _ _) b]
  ring

end Casimir

open Casimir

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_285860.main := by
  constructor
  · intro n k inst
    have sl : slSplitCasimir n k =
        op2Sub (swapOp2 n k) (op2Smul ((n : k)⁻¹) (idOp2 n k)) := by
      rw [slSplitCasimir, splitGL]
    have rat (u : k) : yangR n k u =
        op2Add (idOp2 n k) (op2Smul u⁻¹ (swapOp2 n k)) := by
      funext T p
      simp [yangR, sl, op2Add, op2Smul, op2Sub]
    have poly (u : k) : yangRPoly n k u =
        op2Add (op2Smul u (idOp2 n k)) (swapOp2 n k) := by
      funext T p
      simp only [yangRPoly, sl, op2Add, op2Smul, op2Sub]
      ring
    refine ⟨splitGL n k, sl, fun hn => quad hn, ?_, ?_, fun u => ⟨rat u, poly u⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro X T p
      rw [sl]
      unfold op2Sub swapOp2 op2Smul idOp2
      simpa only [one_mul, neg_mul, sub_eq_add_neg, add_comm] using commute (-(n : k)⁻¹) 1 X T p
    · intro u X T p
      rw [rat]
      unfold op2Add swapOp2 op2Smul idOp2
      simpa only [one_mul] using commute 1 u⁻¹ X T p
    · intro u v T p
      simp only [poly, embed12, embed13, embed23, op2Add, op2Smul, idOp2, swapOp2]
      ring
    · intro u v hu hv huv T p
      have hd := sub_ne_zero.mpr huv
      simp only [rat, embed12, embed13, embed23, op2Add, op2Smul, idOp2, swapOp2]
      field_simp
      <;> ring
    · intro u T p
      simp only [rat, op2Add, op2Smul, idOp2, swapOp2, inv_neg]
      ring
    · intro T p
      constructor <;>
        simp only [op3Comm, op3Add, embed12, embed13, embed23, sl, op2Sub,
          op2Smul, idOp2, swapOp2] <;> ring
    · intro u v hu hv huv T p
      have hd := sub_ne_zero.mpr huv
      simp only [op3Comm, embed12, embed13, embed23, classicalR, sl, op2Sub,
        op2Smul, idOp2, swapOp2]
      generalize (n : k)⁻¹ = c
      field_simp
      <;> ring
  · intro k inst h
    constructor
    · funext T p
      obtain ⟨i, j⟩ := p
      fin_cases i <;> fin_cases j <;>
        norm_num [sl2ChevalleySplitCasimir, slSplitCasimir, splitGL, op2Add, op2Sub,
          op2Smul, idOp2, swapOp2, tensorAct, sl2E, sl2F, sl2H, matUnit, Fin.sum_univ_two] <;>
        field_simp <;> ring
    · intro i j
      fin_cases i <;> fin_cases j <;>
        norm_num [sl2ChevalleyQuadCasimir, matMul, sl2E, sl2F, sl2H, matUnit, matId,
          Fin.sum_univ_two] <;> field_simp <;> ring
