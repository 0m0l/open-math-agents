import OMAStatements.S_mo_258440
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_258440.main := by
  intro V _ _ F t k l hk hl
  let S := powersetCard t (univ : Finset V)
  have hT (T : Finset V) (h : T ∈ S) : (F.filter (fun B => T ⊆ B)).card = l :=
    hl T (mem_powersetCard.mp h).2
  have hB (B : Finset V) (h : B ∈ F) : (S.filter (fun T => T ⊆ B)).card = k.choose t := by
    have e : S.filter (fun T => T ⊆ B) = powersetCard t B := by
      ext T
      simp [S, and_comm]
    rw [e, card_powersetCard, hk B h]
  calc
    l * (Fintype.card V).choose t = ∑ T ∈ S, l := by simp [S, Nat.mul_comm]
    _ = ∑ T ∈ S, (F.filter (fun B => T ⊆ B)).card := sum_congr rfl fun T h => (hT T h).symm
    _ = ∑ B ∈ F, (S.filter (fun T => T ⊆ B)).card := by
      simp only [card_filter]
      exact sum_comm
    _ = ∑ B ∈ F, k.choose t := sum_congr rfl hB
    _ = _ := by simp
