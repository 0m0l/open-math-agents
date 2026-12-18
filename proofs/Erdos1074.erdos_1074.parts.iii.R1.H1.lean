import OMAReductions.R_Erdos1074_erdos_1074_parts_iii_R1

open Finset Classical in
theorem OMA.solution : OMA.R_Erdos1074_erdos_1074_parts_iii_R1.H1 := fun h => by
  have E (N : ℕ) : Erdos1074.PillaiPrimes.partialDensity {p | p.Prime} N = (((range N).filter (· ∈ Erdos1074.PillaiPrimes)).card : ℝ) / ((range N).filter Nat.Prime).card := by
    rw [Set.partialDensity, ← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
    congr 3 <;> ext p <;> simp <;> tauto
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := h (K + 1) (by omega)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, E, E]
  refine (hN n N hn le_rfl).trans_lt ?_
  rw [div_lt_iff₀ hε] at hK
  rw [div_lt_iff₀ (by positivity)]
  push_cast
  nlinarith
