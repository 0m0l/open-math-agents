import OMAStatements.S_mo_210945
import Mathlib

-- Problem: mo-210945
-- Upstream: https://mathoverflow.net/questions/210945
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_210945

namespace OMA.Aux_mo_210945

lemma prodNZ (xs : List Int) : listProd xs ≠ 0 ↔ 0 ∉ xs := by
  induction xs with
  | nil => simp [listProd]
  | cons x xs ih => rw [listProd, mul_ne_zero_iff, ih, List.mem_cons, not_or, eq_comm (a := (0 : Int)) (b := x)]

lemma tensors (k : Nat) (ys : List Int) (hy : ∀ y ∈ ys, y = 1) :
    0 ∉ realTensorSummands (List.replicate k 0) ys ∧
    0 ∉ complexTensorSummands (List.replicate k 0) ys := by
  induction k with
  | zero => simp [realTensorSummands, complexTensorSummands]
  | succ k ih =>
    simp [List.replicate_succ, realTensorSummands, complexTensorSummands, ih]
    grind

lemma symOnes (k : Nat) : 0 ∉ complexSym2Summands (List.replicate k 1) := by
  induction k with
  | zero => simp [complexSym2Summands]
  | succ k ih =>
    simp [List.replicate_succ, complexSym2Summands, ih, List.mem_replicate]

end OMA.Aux_mo_210945

open OMA.Aux_mo_210945

theorem OMA.solution : type_of% @OMA.S_mo_210945.main := by
  refine ⟨?_, ⟨fun x y => y*y - x*x, ?_⟩, ⟨fun x y => x+y, ?_⟩,
    ⟨fun x => 2*x, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · simp [w1Tensor, w1Sym2]
  · simp [eulerRealTensor, realTensorSummands, listProd, eulerClass]
  · simp [eulerComplexTensor, complexTensorSummands, listProd, eulerClass]
  · simp [eulerComplexSym2, complexSym2Summands, listProd, eulerClass]
  · rintro (_ | ⟨x, xs⟩) h
    · contradiction
    · simp [eulerRealSym2, realSym2Summands, listProd]
  · intro x y
    simp [eulerComplexSym2, complexSym2Summands, listProd, eulerClass, c1]
    ring
  · rintro (_ | _ | m) (_ | n) hm hn ⟨f, hf⟩ <;> try omega
    let ys : List Int := 1 :: List.replicate n 1
    have h := hf (-1 :: 0 :: List.replicate m 0) ys (by simp) (by simp [ys])
    have g := hf (List.replicate (m+2) 0) ys (by simp) (by simp [ys])
    apply (prodNZ _).mpr (tensors (m+2) ys (by simp [ys, List.mem_replicate])).1
    change eulerRealTensor _ _ = 0
    rw [g]
    simpa [ys, eulerRealTensor, realTensorSummands, listProd, eulerClass,
      List.replicate_succ] using h.symm
  · rintro (_ | _ | m) (_ | n) hm hn ⟨f, hf⟩ <;> try omega
    let ys : List Int := 1 :: List.replicate n 1
    have h := hf (-1 :: 0 :: List.replicate m 0) ys (by simp) (by simp [ys])
    have g := hf (List.replicate (m+2) 0) ys (by simp) (by simp [ys])
    apply (prodNZ _).mpr (tensors (m+2) ys (by simp [ys, List.mem_replicate])).2
    change eulerComplexTensor _ _ = 0
    rw [g]
    simpa [ys, eulerComplexTensor, complexTensorSummands, listProd, eulerClass,
      List.replicate_succ] using h.symm
  · rintro (_ | _ | m) hm ⟨f, hf⟩ <;> try omega
    have h := hf (-2 :: 2 :: List.replicate m 1) (by simp)
    have g := hf (-4 :: List.replicate (m+1) 1) (by simp)
    have nz : eulerComplexSym2 (-4 :: List.replicate (m+1) 1) ≠ 0 := by
      apply (prodNZ _).mpr
      rw [complexSym2Summands]
      simp [symOnes, List.mem_replicate]
    apply nz
    rw [g]
    have z : eulerComplexSym2 (-2 :: 2 :: List.replicate m 1) = 0 := by
      simp [eulerComplexSym2, complexSym2Summands, listProd]
    rw [z] at h
    simpa [eulerClass, List.replicate_succ, listProd, ← mul_assoc] using h.symm
