import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2
import Mathlib

/-! A positive endpoint of the prime-peeling iteration satisfies a product balance
over the distinct primes removed. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R2_H1_R2.H1
  intro peel n b k
  induction k generalizing n b with
  | zero =>
      intro v hv endpoint
      exact ⟨∅, by simp, by simpa using endpoint⟩
  | succ k ih =>
      intro v hv endpoint
      rw [Function.iterate_succ_apply] at endpoint
      let candidates := n.primeFactors \ {2, 3, 139}
      let p := candidates.sup id
      let forbidden : Finset ℕ := {5, 19, 23, 137, 151, 547, 4831, 9661}
      have step : peel (n, b) =
          if p = 0 then (n, b) else if p < b ∧ p ∉ forbidden
          then (n / p * (p + 1), p) else (0, 0) := rfl
      rw [step] at endpoint
      by_cases hp : p = 0
      · rw [if_pos hp] at endpoint
        exact ih n b v hv endpoint
      rw [if_neg hp] at endpoint
      by_cases allowed : p < b ∧ p ∉ forbidden
      · rw [if_pos allowed] at endpoint
        obtain ⟨P, primes, balance⟩ := ih (n / p * (p + 1)) p v hv endpoint
        have nonempty : candidates.Nonempty := by
          apply Finset.nonempty_iff_ne_empty.mpr
          intro empty
          exact hp (by simp [p, empty])
        obtain ⟨q, hq, hmax⟩ := Finset.exists_mem_eq_sup candidates nonempty id
        have mem : p ∈ candidates := by
          change p = q at hmax
          exact hmax.symm ▸ hq
        obtain ⟨factor, outside⟩ := Finset.mem_sdiff.mp mem
        obtain ⟨prime, divides, _⟩ := Nat.mem_primeFactors.mp factor
        have excluded : p ∉ ({2, 3, 5, 19, 23, 137, 139, 151, 547, 4831, 9661} : Finset ℕ) := by
          have hforbidden := allowed.2
          dsimp only [forbidden] at hforbidden
          simp only [Finset.mem_insert, Finset.mem_singleton] at outside hforbidden ⊢
          tauto
        -- Every prime from the remaining steps is strictly below the current prime.
        have fresh : p ∉ P := fun h => (lt_irrefl p) (primes p h).2.1
        refine ⟨insert p P, ?_, ?_⟩
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hq
          · exact ⟨prime, allowed.1, excluded⟩
          · obtain ⟨hqPrime, hlt, hqExcluded⟩ := primes q hq
            exact ⟨hqPrime, hlt.trans allowed.1, hqExcluded⟩
        · rw [Finset.prod_insert fresh, Finset.prod_insert fresh]
          calc
            _ = (n / p * (p + 1) * (∏ q ∈ P, (q + 1))) * p := by
              conv_lhs => rw [← Nat.div_mul_cancel divides]
              ac_rfl
            _ = _ := by
              rw [balance]
              ac_rfl
      · have zero_fixed : peel (0, 0) = (0, 0) := by simp [peel]
        rw [if_neg allowed, Function.iterate_fixed zero_fixed] at endpoint
        exact (hv.ne' endpoint.symm).elim
