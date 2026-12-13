import OMAStatements.S_mo_444265

open Finset

-- Reindex any finite family by Fin, repeat each point floor(c i * t) times via a sigma type,
-- and pass to the limit of the scaled sums with ge_of_tendsto'.
theorem OMA.solution : type_of% @OMA.S_mo_444265.main := fun f => ⟨fun h n x => by simpa using h n x 1 (by simp), fun h n x c hc => by
  have h' (ι) [Fintype ι] (y : ι → ℝ) : 0 ≤ ∑ a, ∑ b, f (y a - y b) := by simp only [← (Fintype.equivFin ι).symm.sum_comp]; exact h _ _
  have w i := tendsto_nat_floor_mul_div_atTop (hc i)
  exact ge_of_tendsto' (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ((w i).mul (w j)).mul_const _) fun t => by simpa [Fintype.sum_sigma, mul_sum, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using mul_nonneg (h' _ fun a : Σ i, Fin ⌊c i * t⌋₊ => x a.1) (mul_self_nonneg t⁻¹)⟩
