import OMAReductions.R_oeis_a259260_R1

-- Step oeis-a259260.R1.H1: hypothesis H1 of reduction oeis-a259260.R1
-- Credit: @kent234535

open OMA.S_oeis_a259260 OMA.R_oeis_a259260_R1

theorem OMA.solution : OMA.R_oeis_a259260_R1.H1 := by
  intro n
  rw [a_succ_succ]
  let p := pre n
  let bound := p.toFinset.sum id
  let s := p.getLastD 0 + bound + 1
  let m := 2 * s ^ 2 - p.getLastD 0
  have hs : p.getLastD 0 + bound + 1 ≤ s ^ 2 := by
    simpa only [pow_two] using Nat.le_mul_self s
  have hm : bound < m := by
    dsimp only [m]
    omega
  have hfresh : m ∉ p := by
    intro h
    have hle : m ≤ bound :=
      Finset.single_le_sum (fun i _ => Nat.zero_le (id i)) (List.mem_toFinset.mpr h)
    exact (not_le_of_gt hm) hle
  have hcandidate : m ∈ {x : ℕ | 0 < x ∧ x ∉ p ∧ ∃ t : ℕ, p.getLastD 0 + x = 2 * t ^ 2} := by
    refine ⟨by omega, hfresh, s, ?_⟩
    dsimp only [m]
    omega
  have hmin := Nat.sInf_mem ⟨m, hcandidate⟩
  exact ⟨hmin.1, hmin.2.1⟩
