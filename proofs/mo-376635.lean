import OMAStatements.S_mo_376635
import Mathlib

-- Problem: mo-376635
-- Upstream: https://mathoverflow.net/questions/376635
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_376635
open OMA.S_mo_376635

lemma sym : matTranspose e8Mat = e8Mat := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma right : matMul e8Mat e8Inv = matId 8 := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma left : matMul e8Inv e8Mat = matId 8 := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma signs : matMul (matMul (matTranspose e8SignDiag) e8Mat) e8SignDiag = e8MatPlus := by
  funext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma sum8 (f : Fin 8 → ℤ) :
    intFinSum f = ∑ i, f i := by
  simp [Fin.sum_univ_succ, intFinSum, Fin.succ, add_assoc]

lemma cancelVec (A B : Fin 8 → Fin 8 → ℤ) (h : matMul A B = matId 8)
    (v : Fin 8 → ℤ) : matVec A (matVec B v) = v := by
  funext i
  simp only [matVec, sum8, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← sum8]
  change matVec (matMul A B) v i = v i
  rw [h]
  simp [matVec, sum8, matId, ← Fin.ext_iff]

lemma diag (P : Fin 8 → Fin 8 → ℤ) :
    matMul (matMul (matTranspose P) e8Mat) P 0 0 =
      quadForm e8Mat (fun i => P i 0) := by
  simp only [matMul, matTranspose, quadForm, matVec, sum8, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

lemma expand (v : Fin 8 → ℤ) :
    quadForm e8Mat v = 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 +
      v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2 - v 0 * v 1 - v 1 * v 2 -
      v 2 * v 3 - v 3 * v 4 - v 4 * v 5 - v 5 * v 6 - v 4 * v 7) := by
  simp [quadForm, matVec, intFinSum, e8Mat, e8Adj]
  ring

lemma scaled (v : Fin 8 → ℤ) : 840 * quadForm e8Mat v = e8ScaledSOS v := by
  rw [expand]
  unfold e8ScaledSOS
  ring!

lemma bounds (v : Fin 8 → ℤ) :
    0 ≤ quadForm e8Mat v ∧ (quadForm e8Mat v = 0 → v = fun _ => 0) := by
  have h := scaled v
  change 840 * quadForm e8Mat v =
    420 * (2 * v 0 - v 1) * (2 * v 0 - v 1) +
    140 * (3 * v 1 - 2 * v 2) * (3 * v 1 - 2 * v 2) +
    70 * (4 * v 2 - 3 * v 3) * (4 * v 2 - 3 * v 3) +
    42 * (5 * v 3 - 4 * v 4) * (5 * v 3 - 4 * v 4) +
    28 * (6 * v 4 - 5 * v 5 - 5 * v 7) * (6 * v 4 - 5 * v 5 - 5 * v 7) +
    20 * (7 * v 5 - 6 * v 6 - 5 * v 7) * (7 * v 5 - 6 * v 6 - 5 * v 7) +
    15 * (8 * v 6 - 5 * v 7) * (8 * v 6 - 5 * v 7) +
    105 * (v 7) * (v 7) at h
  simp only [mul_assoc] at h
  have n0 := mul_self_nonneg (2 * v 0 - v 1)
  have n1 := mul_self_nonneg (3 * v 1 - 2 * v 2)
  have n2 := mul_self_nonneg (4 * v 2 - 3 * v 3)
  have n3 := mul_self_nonneg (5 * v 3 - 4 * v 4)
  have n4 := mul_self_nonneg (6 * v 4 - 5 * v 5 - 5 * v 7)
  have n5 := mul_self_nonneg (7 * v 5 - 6 * v 6 - 5 * v 7)
  have n6 := mul_self_nonneg (8 * v 6 - 5 * v 7)
  have n7 := mul_self_nonneg (v 7)
  refine ⟨by omega, fun hz => ?_⟩
  have z0 : 2 * v 0 - v 1 = 0 := mul_self_eq_zero.mp (by omega)
  have z1 : 3 * v 1 - 2 * v 2 = 0 := mul_self_eq_zero.mp (by omega)
  have z2 : 4 * v 2 - 3 * v 3 = 0 := mul_self_eq_zero.mp (by omega)
  have z3 : 5 * v 3 - 4 * v 4 = 0 := mul_self_eq_zero.mp (by omega)
  have z4 : 6 * v 4 - 5 * v 5 - 5 * v 7 = 0 := mul_self_eq_zero.mp (by omega)
  have z5 : 7 * v 5 - 6 * v 6 - 5 * v 7 = 0 := mul_self_eq_zero.mp (by omega)
  have z6 : 8 * v 6 - 5 * v 7 = 0 := mul_self_eq_zero.mp (by omega)
  have z7 : v 7 = 0 := mul_self_eq_zero.mp (by omega)
  funext i
  fin_cases i
  · change v 0 = 0
    omega
  · change v 1 = 0
    omega
  · change v 2 = 0
    omega
  · change v 3 = 0
    omega
  · change v 4 = 0
    omega
  · change v 5 = 0
    omega
  · change v 6 = 0
    omega
  · change v 7 = 0
    omega

lemma trivialImage {A : Type} (G : AbelianGroupData A) (a b c : A)
    (h : IsPoincareAbelianImage G a b c) :
    a = G.one ∧ b = G.one ∧ c = G.one := by
  let _ : CommGroup A := {
    one := G.one
    mul := G.mul
    inv := G.inv
    mul_assoc := G.mul_assoc
    one_mul := G.one_mul
    mul_one := G.mul_one
    inv_mul_cancel := G.mul_left_inv
    mul_comm := G.mul_comm }
  obtain ⟨ha, hb, hc⟩ := h
  simp only [abPow, G.one_mul] at ha hb hc
  change a * a = a * b * c at ha
  change b * b * b = a * b * c at hb
  change c * c * c * c * c = a * b * c at hc
  rw [mul_assoc] at ha
  have ea := mul_left_cancel ha
  have eb : b = c * c := by
    apply mul_left_cancel (a := b * b)
    rw [hb, ea]
    ac_rfl
  have ec : c = 1 := by
    apply mul_left_cancel (a := c * c * c * c * c)
    rw [mul_one]
    apply Eq.trans _ hc.symm
    rw [ea, eb]
    ac_rfl
  change a = 1 ∧ b = 1 ∧ c = 1
  simp [ea, eb, ec]

lemma evenQ (v : Fin 8 → ℤ) : ∃ k : ℤ, quadForm e8Mat v = 2 * k := by
  rw [expand]
  exact ⟨_, rfl⟩

end OMA.Aux_mo_376635

open OMA.S_mo_376635 OMA.Aux_mo_376635

theorem OMA.solution : type_of% @OMA.S_mo_376635.main := by
  refine ⟨⟨OMA.Aux_mo_376635.sym, right, left, ?_, ?_, signs⟩,
    ⟨evenQ, scaled, fun v => (bounds v).1, ?_, ?_, ?_, by decide⟩,
    trivialImage, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w
    exact ⟨matVec e8Inv w, cancelVec _ _ right w⟩
  · intro x y h
    simpa only [cancelVec _ _ left] using congrArg (matVec e8Inv) h
  · intro v
    refine ⟨(bounds v).2, ?_⟩
    rintro rfl
    simp [expand]
  · intro v hv
    have hn := (bounds v).1
    have hz := mt (bounds v).2 hv
    obtain ⟨k, hk⟩ := evenQ v
    omega
  · rintro ⟨P, hp⟩
    have h := diag P
    rw [hp] at h
    change 1 = _ at h
    obtain ⟨k, hk⟩ := evenQ (fun i => P i 0)
    omega
  all_goals first | (funext i; fin_cases i <;> rfl) | (intro h; exact absurd (congrFun h 0) (by decide))
