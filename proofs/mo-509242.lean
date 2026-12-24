import OMAStatements.S_mo_509242
import Mathlib

-- Problem: mo-509242
-- Upstream: https://mathoverflow.net/questions/509242
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_509242.main := by
  have growth (a b A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
      (h : ∀ n : ℕ, 1 ≤ n → B * (n : ℝ) ^ a ≤ C * (A * (n : ℝ) ^ b)) :
      a ≤ b := by
    by_contra! hlt
    have hd := sub_pos.mpr hlt
    obtain ⟨n, hn⟩ := exists_nat_gt ((C * A / B) ^ (a - b)⁻¹)
    have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
    have hnNat : 0 < n := by exact_mod_cast hn'
    have hpow := Real.rpow_lt_rpow (by positivity) hn hd
    rw [Real.rpow_inv_rpow (by positivity) hd.ne', Real.rpow_sub hn',
      div_lt_div_iff₀ hB (Real.rpow_pos_of_pos hn' b)] at hpow
    linarith [h n hnNat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d s t p q A B C hA hB hC h
    exact growth _ _ A B C hA hB hC fun n hn => h n (by exact_mod_cast hn)
  · intro X m μ N r I f hr hI hd hint heq
    have point (x : X) : |∑ i, f i x| ^ r = ∑ i, |f i x| ^ r := by
      by_cases hx : ∀ i, f i x = 0
      · simp [hx, Real.zero_rpow hr.ne']
      push Not at hx
      obtain ⟨i, hi⟩ := hx
      have hz (j : Fin N) (hne : j ≠ i) : f j x = 0 := by
        by_contra hj
        exact Set.disjoint_left.mp (hd j i hne) (show x ∈ Function.support (f j) from hj) hi
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hj => hz j hj),
        Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
          (fun j _ hj => by simp [hz j hj, Real.zero_rpow hr.ne'])]
    simp_rw [point]
    rw [integral_finsetSum _ (fun i _ => hint i)]
    simp [heq, Real.mul_rpow (Nat.cast_nonneg N) hI]
  · intro p q A B C hp hq hA hB hC h
    exact (one_div_le_one_div hq hp).mp (growth _ _ A B C hA hB hC h)
  · intro d s t p q hp hpq h
    linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) d) hp hpq]
