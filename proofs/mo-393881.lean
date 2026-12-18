import OMAStatements.S_mo_393881
import Mathlib

-- Problem: mo-393881
-- Upstream: https://mathoverflow.net/questions/393881
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_393881.main := by
  intro n l D _ f hf hne m hm
  let F := ∑ i, f i ^ (2 * m)
  have he (a : Fin (n + 1) → ℚ) :
      MvPolynomial.eval a F = 0 ↔ ∀ i, MvPolynomial.eval a (f i) = 0 := by
    have hn (i : Fin l) : 0 ≤ MvPolynomial.eval a (f i) ^ (2 * m) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    simp only [F, map_sum, map_pow]
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)]
    simp [pow_eq_zero_iff (show 2 * m ≠ 0 by omega)]
  refine ⟨F, ?_, ?_, fun a => and_congr_right fun _ => he a⟩
  · obtain ⟨i, hi⟩ := hne
    intro h
    apply hi
    apply MvPolynomial.funext
    intro a
    rw [map_zero]
    exact (he a).mp (by rw [h, map_zero]) i
  · apply MvPolynomial.IsHomogeneous.sum
    intro i _
    rw [Nat.mul_comm (2 * m) D]
    exact (hf i).pow _
