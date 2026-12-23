import OMAStatements.S_mo_434419
import Mathlib

-- Problem: mo-434419
-- Upstream: https://mathoverflow.net/questions/434419
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_434419
namespace OMA.Aux_mo_434419
open Finsupp
variable (m : ℤ) (f g h : (ℕ × ℕ) →₀ ℚ)

lemma left : ksMul m (f + g) h = ksMul m f h + ksMul m g h := by
  unfold ksMul
  apply sum_add_index'
  · intro a
    simp
  · intro a b c
    simp only [mul_add, add_mul, single_add, sum_add]

lemma right : ksMul m f (g + h) = ksMul m f g + ksMul m f h := by
  unfold ksMul
  rw [← sum_add]
  apply Finset.sum_congr rfl
  intro i _
  apply sum_add_index'
  · intro a
    simp
  · intro a b c
    simp only [mul_add, single_add]

lemma zl : ksMul m 0 f = 0 := by simp [ksMul]
lemma zr : ksMul m f 0 = 0 := by simp [ksMul]

lemma mono (u v : ℕ × ℕ) (x y : ℚ) :
    ksMul m (single u x) (single v y) =
      single (u.1 + v.1, u.2 + v.2)
        (((-1 : ℚ) ^ (m * ((u.1 : ℤ) * v.2 - (u.2 : ℤ) * v.1))) * x * y) := by
  unfold ksMul
  rw [sum_single_index, sum_single_index] <;> simp

end OMA.Aux_mo_434419

open OMA.Aux_mo_434419

theorem OMA.solution : type_of% @OMA.S_mo_434419.main := by
  intro m
  refine ⟨?_, ?_, ?_, left m, right m, ?_⟩
  · intro a b c d
    simp [mono, Finsupp.smul_single]
  · intro f
    induction f using Finsupp.induction_linear with
    | zero => simp [zl, zr]
    | add f g hf hg => simp [left, right, hf, hg]
    | single u x => simp [ksOne, mono]
  · intro f g h
    induction f using Finsupp.induction_linear with
    | zero => simp [zl]
    | add f f' hf hf' => simp only [left, hf, hf']
    | single u x =>
      induction g using Finsupp.induction_linear with
      | zero => simp [zl, zr]
      | add g g' hg hg' => simp only [left, right, hg, hg']
      | single v y =>
        induction h using Finsupp.induction_linear with
        | zero => simp [zr]
        | add h h' hh hh' => simp only [right, hh, hh']
        | single w z =>
          simp only [mono, add_assoc, Nat.cast_add]
          congr 1
          have he : m * ((u.1 + (v.1 : ℤ)) * w.2 - (u.2 + (v.2 : ℤ)) * w.1) +
              m * ((u.1 : ℤ) * v.2 - (u.2 : ℤ) * v.1) =
              m * ((u.1 : ℤ) * (v.2 + (w.2 : ℤ)) - (u.2 : ℤ) * (v.1 + (w.1 : ℤ))) +
              m * ((v.1 : ℤ) * w.2 - (v.2 : ℤ) * w.1) := by ring
          have hp := congrArg (fun n : ℤ => (-1 : ℚ) ^ n) he
          rw [zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0)] at hp
          simp only [← mul_assoc]
          rw [hp]
          ring
  · intro r f g
    induction f using Finsupp.induction_linear with
    | zero => simp [zl]
    | add f f' hf hf' => simp [smul_add, left, hf, hf']
    | single u x =>
      induction g using Finsupp.induction_linear with
      | zero => simp [zr]
      | add g g' hg hg' => simp only [smul_add, right, hg.1, hg.2, hg'.1, hg'.2, and_self]
      | single v y =>
        simp only [Finsupp.smul_single, mono, smul_eq_mul]
        constructor <;> congr 1 <;> ring
