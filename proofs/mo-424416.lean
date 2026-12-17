import OMAStatements.S_mo_424416
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel

open OMA.S_mo_424416

theorem OMA.solution : type_of% @OMA.S_mo_424416.main := by
  intro L _ _ K P hKK hKP hPP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    ext <;> dsimp [cBracket] <;> simp only [add_lie] <;> abel
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    ext <;> dsimp [cBracket] <;> simp only [lie_add] <;> abel
  · intro r ⟨a1, a2⟩ ⟨b1, b2⟩
    ext <;> dsimp [cBracket] <;> simp only [smul_lie, smul_sub, smul_add]
  · intro r ⟨a1, a2⟩ ⟨b1, b2⟩
    ext <;> dsimp [cBracket] <;> simp only [lie_smul, smul_sub, smul_add]
  · intro ⟨a1, a2⟩
    ext <;> dsimp [cBracket]
    · simp only [lie_self, sub_self]
    · rw [← lie_skew a2 a1, add_neg_cancel]
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩
    ext <;> dsimp [cBracket]
    · simp only [lie_sub, lie_add]
      have h1 := lie_jacobi a1 b1 c1
      have h2 := lie_jacobi a1 b2 c2
      have h3 := lie_jacobi a2 b1 c2
      have h4 := lie_jacobi a2 b2 c1
      calc (⁅a1, ⁅b1, c1⁆⁆ - ⁅a1, ⁅b2, c2⁆⁆ - (⁅a2, ⁅b1, c2⁆⁆ + ⁅a2, ⁅b2, c1⁆⁆)) +
            (⁅b1, ⁅c1, a1⁆⁆ - ⁅b1, ⁅c2, a2⁆⁆ - (⁅b2, ⁅c1, a2⁆⁆ + ⁅b2, ⁅c2, a1⁆⁆)) +
            (⁅c1, ⁅a1, b1⁆⁆ - ⁅c1, ⁅a2, b2⁆⁆ - (⁅c2, ⁅a1, b2⁆⁆ + ⁅c2, ⁅a2, b1⁆⁆))
          = (⁅a1, ⁅b1, c1⁆⁆ + ⁅b1, ⁅c1, a1⁆⁆ + ⁅c1, ⁅a1, b1⁆⁆) -
            (⁅a1, ⁅b2, c2⁆⁆ + ⁅b2, ⁅c2, a1⁆⁆ + ⁅c2, ⁅a1, b2⁆⁆) -
            (⁅a2, ⁅b1, c2⁆⁆ + ⁅b1, ⁅c2, a2⁆⁆ + ⁅c2, ⁅a2, b1⁆⁆) -
            (⁅a2, ⁅b2, c1⁆⁆ + ⁅b2, ⁅c1, a2⁆⁆ + ⁅c1, ⁅a2, b2⁆⁆) := by abel
        _ = 0 - 0 - 0 - 0 := by rw [h1, h2, h3, h4]
        _ = 0 := by abel
    · simp only [lie_sub, lie_add]
      have h1 := lie_jacobi a1 b1 c2
      have h2 := lie_jacobi a1 b2 c1
      have h3 := lie_jacobi a2 b1 c1
      have h4 := lie_jacobi a2 b2 c2
      calc (⁅a1, ⁅b1, c2⁆⁆ + ⁅a1, ⁅b2, c1⁆⁆ + (⁅a2, ⁅b1, c1⁆⁆ - ⁅a2, ⁅b2, c2⁆⁆)) +
            (⁅b1, ⁅c1, a2⁆⁆ + ⁅b1, ⁅c2, a1⁆⁆ + (⁅b2, ⁅c1, a1⁆⁆ - ⁅b2, ⁅c2, a2⁆⁆)) +
            (⁅c1, ⁅a1, b2⁆⁆ + ⁅c1, ⁅a2, b1⁆⁆ + (⁅c2, ⁅a1, b1⁆⁆ - ⁅c2, ⁅a2, b2⁆⁆))
          = (⁅a1, ⁅b1, c2⁆⁆ + ⁅b1, ⁅c2, a1⁆⁆ + ⁅c2, ⁅a1, b1⁆⁆) +
            (⁅a1, ⁅b2, c1⁆⁆ + ⁅b2, ⁅c1, a1⁆⁆ + ⁅c1, ⁅a1, b2⁆⁆) +
            (⁅a2, ⁅b1, c1⁆⁆ + ⁅b1, ⁅c1, a2⁆⁆ + ⁅c1, ⁅a2, b1⁆⁆) -
            (⁅a2, ⁅b2, c2⁆⁆ + ⁅b2, ⁅c2, a2⁆⁆ + ⁅c2, ⁅a2, b2⁆⁆) := by abel
        _ = 0 + 0 + 0 - 0 := by rw [h1, h2, h3, h4]
        _ = 0 := by abel
  · intro ⟨a1, a2⟩ ⟨b1, b2⟩ ha1 ha2 hb1 hb2
    dsimp [cBracket]
    refine ⟨K.sub_mem (hKK a1 ha1 b1 hb1) (hPP a2 ha2 b2 hb2),
      P.add_mem (hKP a1 ha1 b2 hb2) ?_⟩
    rw [← neg_neg ⁅a2, b1⁆, lie_skew]
    exact P.neg_mem (hKP b1 hb1 a2 ha2)
