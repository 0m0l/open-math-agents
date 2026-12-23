import OMAStatements.S_mo_381907
import Mathlib
open Finset
theorem OMA.solution : type_of% @OMA.S_mo_381907.main := by
  intro n hn ⟨c, hprop, heq⟩
  set i0 := c 0 with hi0
  have hcls : (univ.filter fun v => c v = i0) = {0} := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hv
      by_contra hne
      have hadj : OMA.S_mo_381907.adj n 0 v := ⟨fun h => hne h.symm, Or.inl rfl⟩
      exact hprop 0 v hadj hv.symm
    · rintro rfl; rfl
  have h1 : (univ.filter fun v => c v = i0).card = 1 := by rw [hcls]; rfl
  have hle : ∀ i, (univ.filter fun v => c v = i).card ≤ 2 := by
    intro i; have := heq i i0; omega
  have htot : (univ : Finset (Fin (n + 1))).card =
      ∑ i : Fin 4, (univ.filter fun v => c v = i).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_fin, ← add_sum_erase _ _ (mem_univ i0), h1] at htot
  have hrest : ∑ i ∈ univ.erase i0, (univ.filter fun v => c v = i).card ≤ 3 * 2 := by
    calc _ ≤ ∑ i ∈ univ.erase i0, 2 := sum_le_sum (fun i _ => hle i)
      _ = 3 * 2 := by simp [card_erase_of_mem]
  omega
