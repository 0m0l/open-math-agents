import OMAStatements.S_mo_260796
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_260796.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M V _ L _ loc U x
    exact ⟨by simp [AddSubgroup.mem_iInf, AddMonoidHom.mem_ker],
           by simp [AddSubgroup.mem_iInf, AddSubgroup.mem_comap]⟩
  · intro A _ _ n
    dsimp only
    let μ : A →+ A := nsmulAddMonoidHom n
    have h1 : Nat.card A = Nat.card (A ⧸ μ.ker) * Nat.card μ.ker := by rw [← μ.ker.index_mul_card, AddSubgroup.index_eq_card]
    have hq : Nat.card (A ⧸ μ.ker) = Nat.card μ.range :=
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange μ).toEquiv
    rw [hq] at h1
    have h2 : Nat.card A = Nat.card (A ⧸ μ.range) * Nat.card μ.range := by rw [← μ.range.index_mul_card, AddSubgroup.index_eq_card]
    have hpos : 0 < Nat.card μ.range := Nat.card_pos
    refine ⟨h1.symm, ?_⟩
    have heq : Nat.card μ.range * Nat.card μ.ker = Nat.card μ.range * Nat.card (A ⧸ μ.range) := by
      rw [← h1, h2, mul_comm]
    exact mul_left_cancel₀ hpos.ne' heq
  · intro p _
    exact IsLocalization.Away.algebraMap_isUnit (p : ℤ)
