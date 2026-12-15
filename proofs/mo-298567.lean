import OMAStatements.S_mo_298567

open OMA.S_mo_298567
open scoped Quaternion

namespace OMA.P_mo_298567

noncomputable def mkUnit (a b c d : ℝ) (h : a^2 + b^2 + c^2 + d^2 = 1) : SU2 :=
  ⟨QuaternionAlgebra.mk a b c d, (Quaternion.normSq_def' (R := ℝ) _).trans h⟩

noncomputable def circleQ : SU2 := mkUnit (3/5) (4/5) 0 0 (by norm_num)

noncomputable def cycleQ : SU2 := mkUnit (1/2) (1/2) (1/2) (1/2) (by norm_num)

lemma circle_mem : FirstCircle circleQ := ⟨rfl, rfl⟩

lemma adj_formula (q : SU2) (u : Fin 3 → ℝ) :
    adjointCoordinates q u =
      ![(q.val.re^2 + q.val.imI^2 - q.val.imJ^2 - q.val.imK^2)*u 0 +
          2*(q.val.imI*q.val.imJ-q.val.re*q.val.imK)*u 1 +
          2*(q.val.imI*q.val.imK+q.val.re*q.val.imJ)*u 2,
        2*(q.val.imI*q.val.imJ+q.val.re*q.val.imK)*u 0 +
          (q.val.re^2-q.val.imI^2+q.val.imJ^2-q.val.imK^2)*u 1 +
          2*(q.val.imJ*q.val.imK-q.val.re*q.val.imI)*u 2,
        2*(q.val.imI*q.val.imK-q.val.re*q.val.imJ)*u 0 +
          2*(q.val.imJ*q.val.imK+q.val.re*q.val.imI)*u 1 +
          (q.val.re^2-q.val.imI^2-q.val.imJ^2+q.val.imK^2)*u 2] := by
  unfold adjointCoordinates imaginaryCoordinates
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  have hr : (imaginaryQuaternion u).re = 0 := rfl
  have hi : (imaginaryQuaternion u).imI = u 0 := rfl
  have hj : (imaginaryQuaternion u).imJ = u 1 := rfl
  have hk : (imaginaryQuaternion u).imK = u 2 := rfl
  simp only [hr,hi,hj,hk]
  congr 1 <;> ring

lemma circle_j : adjointCoordinates circleQ ![0,1,0] = ![0,-7/25,24/25] := by
  rw [adj_formula]
  norm_num [circleQ, mkUnit, show (![0,1,0] : Fin 3 → ℝ) 2 = 0 from rfl]

lemma cycle_i : adjointCoordinates cycleQ ![1,0,0] = ![0,1,0] := by
  rw [adj_formula]
  norm_num [cycleQ, mkUnit, show (![1,0,0] : Fin 3 → ℝ) 2 = 0 from rfl]

lemma adj_zero (q : SU2) : adjointCoordinates q (0 : Fin 3 → ℝ) = 0 := by
  have hz : imaginaryQuaternion 0 = 0 := rfl
  funext i
  fin_cases i <;> simp [adjointCoordinates, imaginaryCoordinates, hz]

lemma circle_eq (A B : Fin 3 → ℝ) (ha : ∀ i, 0 < A i) (hb : ∀ i, 0 < B i)
    (h : Preserves A B (rightAction circleQ)) : A 1 = A 2 ∧ B 1 = B 2 := by
  have h1 := h.1 (circleQ, circleQ) (![0,1,0], 0) (![0,1,0], 0)
  have h2 := h.1 (circleQ, circleQ) (0, ![0,1,0]) (0, ![0,1,0])
  norm_num [rightAction, metric, Fin.sum_univ_three, circle_j, adj_zero] at h1 h2
  simp only [show (![0,-(7/25),24/25] : Fin 3 → ℝ) 2 = 24/25 from rfl,
    show (![0,1,0] : Fin 3 → ℝ) 2 = 0 from rfl, mul_zero, add_zero] at h1 h2
  constructor
  · apply (sq_eq_sq₀ (ha 1).le (ha 2).le).mp
    nlinarith only [h1]
  · apply (sq_eq_sq₀ (hb 1).le (hb 2).le).mp
    nlinarith only [h2]

lemma cycle_eq (A B : Fin 3 → ℝ) (ha : ∀ i, 0 < A i) (hb : ∀ i, 0 < B i)
    (h : Preserves A B (rightAction cycleQ)) : A 0 = A 1 ∧ B 0 = B 1 := by
  have h1 := h.1 (cycleQ, cycleQ) (![1,0,0], 0) (![1,0,0], 0)
  have h2 := h.1 (cycleQ, cycleQ) (0, ![1,0,0]) (0, ![1,0,0])
  norm_num [rightAction, metric, Fin.sum_univ_three, cycle_i, adj_zero] at h1 h2
  simp only [show (![0,1,0] : Fin 3 → ℝ) 2 = 0 from rfl,
    show (![1,0,0] : Fin 3 → ℝ) 2 = 0 from rfl, mul_zero, add_zero] at h1 h2
  constructor
  · apply (sq_eq_sq₀ (ha 0).le (ha 1).le).mp
    nlinarith only [h1]
  · apply (sq_eq_sq₀ (hb 0).le (hb 1).le).mp
    nlinarith only [h2]

end OMA.P_mo_298567

open OMA.P_mo_298567

theorem OMA.solution : type_of% @OMA.S_mo_298567.main := by
  intro A B ha hb
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact ⟨fun p u v => rfl, fun p u v => rfl, fun p u v w => rfl⟩
  · intro h
    exact circle_eq A B ha hb (h circleQ circle_mem)
  · intro h
    obtain ⟨hA, hB⟩ := circle_eq A B ha hb (h circleQ)
    obtain ⟨hA', hB'⟩ := cycle_eq A B ha hb (h cycleQ)
    exact ⟨⟨hA', hA⟩, ⟨hB', hB⟩⟩
