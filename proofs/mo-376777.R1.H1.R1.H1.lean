import OMAReductions.R_mo_376777_R1_H1_R1

open ArithmeticFunction

theorem OMA.solution : OMA.R_mo_376777_R1_H1_R1.H1 := by
  intro m n _ hn heq hm
  subst hm
  by_contra hne
  have hn2 : 2 ≤ n := by omega
  have h4 : 4 ≤ n ^ 2 := by nlinarith
  have hs : n ^ 2 + 1 ≤ sigma 1 (n ^ 2) := by
    have hsub : ({1, n ^ 2} : Finset ℕ) ⊆ (n ^ 2).divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact Nat.one_mem_divisors.mpr (by positivity)
      · exact Nat.mem_divisors_self _ (by positivity)
    have := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
    rw [sigma_one_apply]
    have hne' : (1 : ℕ) ≠ n ^ 2 := by omega
    rw [Finset.sum_pair hne'] at this
    omega
  have ht : 1 ≤ Nat.totient (n ^ 2) := Nat.totient_pos.mpr (by positivity)
  have h1 : Nat.totient (1 ^ 2) * sigma 1 (1 ^ 2) = 1 := by decide
  rw [h1] at heq
  have : 5 ≤ Nat.totient (n ^ 2) * sigma 1 (n ^ 2) := by nlinarith
  omega
