import OMAStatements.S_mo_186504
import Mathlib

namespace OMA.P_mo_186504

open OMA.S_mo_186504

private lemma qG2_s1 (v : Fin 2 → ℤ) : qG2 (s1G2.mulVec v) = qG2 v := by
  simp only [qG2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, s1G2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

private lemma qG2_s2 (v : Fin 2 → ℤ) : qG2 (s2G2.mulVec v) = qG2 v := by
  simp only [qG2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, s2G2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  ring

private lemma qG2_pow (k : ℕ) (v : Fin 2 → ℤ) : qG2 (((s1G2 * s2G2) ^ k).mulVec v) = qG2 v := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, qG2_s1, qG2_s2, ih]

end OMA.P_mo_186504

open OMA.P_mo_186504 OMA.S_mo_186504 in
theorem OMA.solution : type_of% @OMA.S_mo_186504.main := by
  refine ⟨⟨by unfold cartanG2; exact (Matrix.det_fin_two _).trans (by norm_num),
    by decide, by decide, by decide, by decide,
    fun k h1 h5 => by interval_cases k <;> decide⟩,
    ⟨by decide, by decide, ?_⟩,
    ⟨by decide, by decide, by decide⟩,
    by norm_num,
    ⟨by decide, by decide, by decide⟩,
    ?_, ?_, by decide⟩
  · intro w hw v
    unfold weylG2 at hw
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range] at hw
    rcases hw with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
    · exact qG2_pow k v
    · rw [← Matrix.mulVec_mulVec, qG2_s1, qG2_pow k v]
  · intro x
    have hf4 : ∀ f : Fin 4 → ℝ, ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 :=
      fun f => Fin.sum_univ_four f
    have hcZ : ∀ i j : Fin 4, symF4 i j =
        if i = 0 ∧ j = 0 then 2
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1
        else if i = 1 ∧ j = 1 then 2
        else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -2
        else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 4
        else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -2
        else 0 := by
      intro i j; fin_cases i <;> fin_cases j <;> decide
    have hc : ∀ i j : Fin 4, (symF4 i j : ℝ) =
        if i = 0 ∧ j = 0 then 2
        else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1
        else if i = 1 ∧ j = 1 then 2
        else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -2
        else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 4
        else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -2
        else 0 := by
      intro i j; rw [hcZ i j]; split_ifs <;> norm_num
    simp_rw [hf4, hc]
    simp only [Fin.isValue, Fin.reduceEq, true_and, false_and, and_true, and_false,
      true_or, false_or, or_true, or_false, ite_true, ite_false]
    ring
  · intro x h0
    have hq : ∑ i : Fin 4, ∑ j : Fin 4, x i * (symF4 i j : ℝ) * x j =
        2 * (x 0 - x 1 / 2) ^ 2 + (3 / 2 : ℝ) * (x 1 - 4 * x 2 / 3) ^ 2 +
        (4 / 3 : ℝ) * (x 2 - 3 * x 3 / 2) ^ 2 + x 3 ^ 2 := by
      have hf4 : ∀ f : Fin 4 → ℝ, ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 :=
        fun f => Fin.sum_univ_four f
      have hcZ : ∀ i j : Fin 4, symF4 i j =
          if i = 0 ∧ j = 0 then 2
          else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1
          else if i = 1 ∧ j = 1 then 2
          else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -2
          else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 4
          else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -2
          else 0 := by
        intro i j; fin_cases i <;> fin_cases j <;> decide
      have hc : ∀ i j : Fin 4, (symF4 i j : ℝ) =
          if i = 0 ∧ j = 0 then 2
          else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -1
          else if i = 1 ∧ j = 1 then 2
          else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -2
          else if (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3) then 4
          else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -2
          else 0 := by
        intro i j; rw [hcZ i j]; split_ifs <;> norm_num
      simp_rw [hf4, hc]
      simp only [Fin.isValue, Fin.reduceEq, true_and, false_and, and_true, and_false,
        true_or, false_or, or_true, or_false, ite_true, ite_false]
      ring
    rw [hq] at h0
    have s0 := sq_nonneg (x 0 - x 1 / 2)
    have s1 := sq_nonneg (x 1 - 4 * x 2 / 3)
    have s2 := sq_nonneg (x 2 - 3 * x 3 / 2)
    have s3 := sq_nonneg (x 3)
    have z0 : x 0 - x 1 / 2 = 0 := sq_eq_zero_iff.mp (by linarith only [h0, s0, s1, s2, s3])
    have z1 : x 1 - 4 * x 2 / 3 = 0 := sq_eq_zero_iff.mp (by linarith only [h0, s0, s1, s2, s3])
    have z2 : x 2 - 3 * x 3 / 2 = 0 := sq_eq_zero_iff.mp (by linarith only [h0, s0, s1, s2, s3])
    have e3 : x 3 = 0 := sq_eq_zero_iff.mp (by linarith only [h0, s0, s1, s2, s3])
    have e2 : x 2 = 0 := by linarith only [z2, e3]
    have e1 : x 1 = 0 := by linarith only [z1, e2]
    have e0 : x 0 = 0 := by linarith only [z0, e1]
    funext i; fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
