import OMAStatements.S_mo_301102
import Mathlib.Data.Int.Order.Basic
import Mathlib.Order.MinMax

namespace OMA.S_mo_301102_Proof

open OMA.S_mo_301102

private theorem minFin_spec (n : Nat) (f : Fin (n + 1) → Int) :
    (∀ i, minFin n f ≤ f i) ∧ ∃ i, f i = minFin n f := by
  induction n with
  | zero =>
    refine ⟨fun i => ?_, ⟨⟨0, Nat.zero_lt_succ 0⟩, rfl⟩⟩
    have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    rw [hi]
    exact le_refl _
  | succ n ih =>
    let g : Fin (n + 1) → Int := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let last : Fin (n + 2) := ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    obtain ⟨hbound, j, hj⟩ := ih g
    change (∀ i, min (minFin n g) (f last) ≤ f i) ∧
      ∃ i, f i = min (minFin n g) (f last)
    constructor
    · intro i
      by_cases h : i.val = n + 1
      · rw [show i = last from Fin.ext h]
        exact min_le_right _ _
      · have hlt : i.val < n + 1 := by omega
        exact le_trans (min_le_left _ _) (hbound ⟨i.val, hlt⟩)
    · rcases le_total (minFin n g) (f last) with h | h
      · exact ⟨⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, hj.trans (min_eq_left h).symm⟩
      · exact ⟨last, (min_eq_right h).symm⟩

end OMA.S_mo_301102_Proof

open OMA.S_mo_301102 in
theorem OMA.solution : type_of% @OMA.S_mo_301102.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m F
    let delta : Fin (m + 1) → Int := fun j =>
      F.spoke ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ +
      F.spoke ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ - F.cycle j
    obtain ⟨hbound, j, hj⟩ := S_mo_301102_Proof.minFin_spec m delta
    constructor
    · intro i
      have hi := hbound i
      dsimp [delta] at hi
      dsimp [fanCostLR, fanMinDelta, fanLRPathCost]
      omega
    · refine ⟨j, ?_⟩
      dsimp [delta] at hj
      dsimp [fanCostLR, fanMinDelta, fanLRPathCost]
      omega
  · intro m F cw
    dsimp [contractWeights, contractOffset, fanCostLP, fanCostRP, fanCostLR]
    refine ⟨?_, ?_, ?_⟩ <;> omega
  · intro m F cw extLP extRP extLR
    dsimp [contractWeights, contractOffset, fanCostLP, fanCostRP, fanCostLR]
    omega
  · intro n W
    exact S_mo_301102_Proof.minFin_spec (n + 2) (wheelTourCost W)
  · intro F cw d0 d1 d2
    dsimp [wheelOpt, minFin, wheelTourCost, sumFin,
      contractOffset, contractWeights, fanCostLP, fanCostRP,
      fanLRPathCost, fanMinDelta, fanCycleSum]
    omega
