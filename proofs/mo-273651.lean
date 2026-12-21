import OMAStatements.S_mo_273651
import Mathlib

/-!
Expand the two by two matrix operations entrywise and normalize in the
coefficient ring. The four trace tests recover the entries successively.
-/

open OMA.S_mo_273651 in
theorem OMA.solution : type_of% @OMA.S_mo_273651.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B _ e f a b c d M N
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case' refine_1 | refine_2 | refine_3 | refine_4 | refine_5 | refine_6 =>
      funext i j
      fin_cases i <;> fin_cases j
    all_goals
      simp [matTrace, matMul, matSmul, matSub, matAdd, matOne, matZero, nhY1,
        nhY2, nhPsi1, mat2] <;> ring
  · intro B _ e f
    constructor
    · intro r s
      fin_cases r <;> fin_cases s <;>
        simp [nhPBW, nhDualPBW, matTrace, matMul, matSmul, matSub, matAdd,
          matOne, nhY1, nhPsi1, mat2]
    · intro A
      refine ⟨?_, ?_, ?_⟩
      case refine_3 =>
        intro h
        have h0 := h 0
        have h1 := h 1
        have h2 := h 2
        have h3 := h 3
        simp [nhPBW, matTrace, matMul, matOne, nhY1, nhPsi1, mat2] at h0 h1 h2 h3
        simp [h2, h3] at h0 h1
        funext i j
        fin_cases i <;> fin_cases j <;> simp [matZero, mat2, h0, h1, h2, h3]
      all_goals
        funext i j
        fin_cases i <;> fin_cases j <;>
          simp [nhPBW, nhDualPBW, matTrace, matMul, matSmul, matSub, matAdd,
            matOne, nhY1, nhPsi1, mat2]
        all_goals ring
  · intro B _ e f M N
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case' refine_1 | refine_2 | refine_3 | refine_4 | refine_5 | refine_6 | refine_7 =>
      funext i j
      fin_cases i <;> fin_cases j
    all_goals
      simp [klrAntiInv, klrJ, klrJInv, matTranspose, matTrace, matMul, matOne,
        nhY1, nhY2, nhPsi1, mat2] <;> ring
  · intro B _ x y p q M N
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    case' refine_1 | refine_2 | refine_3 | refine_4 | refine_5 | refine_6 | refine_7 | refine_8 |
        refine_9 | refine_10 | refine_11 | refine_12 | refine_13 | refine_14 | refine_17 =>
      funext i j
      fin_cases i <;> fin_cases j
    all_goals
      simp [colEij, colEji, colPsi1, colY1, colY2, signGauge, matTrace,
        matTranspose, matMul, matSmul, matAdd, matOne, matZero, mat2] <;> ring
