import OMAReductions.R_Erdos322_erdos_322_R1

namespace OMA.R_Erdos322_erdos_322_R1_H2_R2

open Erdos322

-- Each tuple contributes to just one sum. For sums at most X all coordinates
-- lie in [1, floor(X^(1/k))], so the whole box contains at most X tuples.
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ X : ℕ,
    (∑ n ∈ Finset.Icc 1 X, representationCount k n) ≤ X

-- Count ordered systems of m+1 rows of k positive integers whose sums
-- of kth powers agree and lie in (X, 2X]. The open step is to beat a
-- quadratic bound for some fixed number of rows at arbitrarily large scales.
-- This permits counting families without prescribing their common value.
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ m : ℕ, 0 < m ∧ ∀ B : ℕ, ∃ X : ℕ, B < X ∧
    (2 * X) ^ 2 < ∑ n ∈ Finset.Ioc X (2 * X), representationCount k n ^ (m + 1)

theorem main : H1 → H2 → OMA.R_Erdos322_erdos_322_R1.H2 := by
  intro mass collisions k hk
  obtain ⟨m, hm, scales⟩ := collisions k hk
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨1 / (m : ℝ), by positivity, Set.infinite_of_forall_exists_gt ?_⟩
  intro B
  obtain ⟨X, hX, hlarge⟩ := scales B
  by_contra h
  apply (not_le_of_gt hlarge)
  calc
    _ ≤ ∑ n ∈ Finset.Ioc X (2 * X), (2 * X) * representationCount k n := by
      refine Finset.sum_le_sum fun n hn => ?_
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
      have hsmall : (representationCount k n : ℝ) ≤ (n : ℝ) ^ (1 / (m : ℝ)) :=
        le_of_not_gt fun hn' => h ⟨n, hn', lt_trans hX hlo⟩
      have hp := pow_le_pow_left₀ (by positivity) hsmall m
      rw [← Real.rpow_mul_natCast (by positivity : (0 : ℝ) ≤ n),
        div_mul_cancel₀ _ hm'.ne', Real.rpow_one] at hp
      have hnat : representationCount k n ^ m ≤ n := by exact_mod_cast hp
      rw [pow_succ]
      exact Nat.mul_le_mul_right _ (hnat.trans hhi)
    _ ≤ (2 * X) ^ 2 := by
      rw [← Finset.mul_sum, sq]
      apply Nat.mul_le_mul_left
      refine le_trans ?_ (mass k hk (2 * X))
      apply Finset.sum_le_sum_of_subset
      intro n hn
      obtain ⟨hl, hu⟩ := Finset.mem_Ioc.mp hn
      exact Finset.mem_Icc.mpr ⟨by omega, hu⟩

end OMA.R_Erdos322_erdos_322_R1_H2_R2
