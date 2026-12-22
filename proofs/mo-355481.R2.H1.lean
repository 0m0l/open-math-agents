import OMAReductions.R_mo_355481_R2

-- Credit: @longvvy

/-! Directed coarea identity via Finset double counting. -/

open Finset

theorem OMA.solution : OMA.R_mo_355481_R2.H1 := by
  intro n A f d hf
  have hnat :
      ∑ i ∈ range d, (A.filter (fun e => f e.1 ≤ i ∧ i < f e.2)).card =
        ∑ e ∈ A, (f e.2 - f e.1) := by
    simp only [card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    rw [← card_filter]
    have hset : (range d).filter (fun i => f e.1 ≤ i ∧ i < f e.2) = Ico (f e.1) (f e.2) := by
      ext i
      simp only [mem_filter, mem_range, mem_Ico]
      have h2 : f e.2 ≤ d := hf e.2
      omega
    rw [hset, Nat.card_Ico]
  exact_mod_cast hnat
