import OMAStatements.S_mo_251138
import Mathlib.Tactic

open OMA.S_mo_251138

theorem OMA.solution : type_of% @OMA.S_mo_251138.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [tauPlane, Prod.mk.injEq]
    omega
  · intro u v
    dsimp only [a1Quot]
    exact ⟨by simp only [neg_mul_neg], by ring⟩
  · intro u s
    refine ⟨?_, ?_, ?_⟩
    · simp only [blowupChart1, tauChart1, tauPlane, neg_mul]
    · simp only [tauChart1, Prod.mk.injEq, and_true]
      omega
    · simp only [smoothQuot1, tauChart1, neg_mul_neg]
  · intro r v
    refine ⟨?_, ?_, ?_⟩
    · simp only [blowupChart2, tauChart2, tauPlane, mul_neg]
    · simp only [tauChart2, Prod.mk.injEq, true_and]
      omega
    · simp only [smoothQuot2, tauChart2, neg_mul_neg]
  · intro D
    have evenValue : ∃ q : Int, pairX D D = 2 * q := by
      refine ⟨-D.a ^ 2 + D.a * (D.b 0 + D.b 1 + D.b 2 + D.b 3) -
        (D.b 0 ^ 2 + D.b 1 ^ 2 + D.b 2 ^ 2 + D.b 3 ^ 2), ?_⟩
      unfold pairX
      ring
    have squares : 2 * pairX D D =
        -((D.a - 2 * D.b 0) ^ 2 + (D.a - 2 * D.b 1) ^ 2 +
          (D.a - 2 * D.b 2) ^ 2 + (D.a - 2 * D.b 3) ^ 2) := by
      unfold pairX
      ring
    have h0 := sq_nonneg (D.a - 2 * D.b 0)
    have h1 := sq_nonneg (D.a - 2 * D.b 1)
    have h2 := sq_nonneg (D.a - 2 * D.b 2)
    have h3 := sq_nonneg (D.a - 2 * D.b 3)
    refine ⟨evenValue, by omega, ?_, ?_, ?_⟩
    · obtain ⟨q, hq⟩ := evenValue
      omega
    · constructor
      · intro hz
        have z0 := sq_eq_zero_iff.mp (show (D.a - 2 * D.b 0) ^ 2 = 0 by omega)
        have z1 := sq_eq_zero_iff.mp (show (D.a - 2 * D.b 1) ^ 2 = 0 by omega)
        have z2 := sq_eq_zero_iff.mp (show (D.a - 2 * D.b 2) ^ 2 = 0 by omega)
        have z3 := sq_eq_zero_iff.mp (show (D.a - 2 * D.b 3) ^ 2 = 0 by omega)
        exact ⟨by omega, by omega, by omega, by omega⟩
      · rintro ⟨ha, hb1, hb2, hb3⟩
        unfold pairX
        rw [ha, hb1, hb2, hb3]
        ring
    · simp only [pairX, fiberX]
      ring
  · intro i
    fin_cases i <;> decide
  · intro D1 D2
    simp only [pairY, pairX, pullDiv]
    ring
  · intro D
    simp only [pairY, fiberY]
    ring
  · intro i
    fin_cases i <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
