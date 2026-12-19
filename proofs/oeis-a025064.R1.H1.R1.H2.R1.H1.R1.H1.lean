import OMAReductions.R_oeis_a025064_R1_H1_R1_H2_R1_H1_R1

-- Step oeis-a025064.R1.H1.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a025064.R1.H1.R1.H2.R1.H1.R1
-- Credit: @qwe75983
-- H1 := ∀ p : ℕ, p.Prime →     let n := 2*p-1     1848 < n → ¬ n.Prime → Squarefree n →     (∀ d a : ℕ, d ≤ 43 → 0 < a → 2*a < d → ¬ d ∣ n+a^2) →     n.primeFactors.card = 1 → Representable n

theorem OMA.solution : OMA.R_oeis_a025064_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro p _ n _ hcomp hsq _ hcard
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
  have hp : q.Prime := Nat.prime_of_mem_primeFactors (n := n) (by simp [hq])
  have heq := Nat.prod_primeFactors_of_squarefree hsq
  rw [hq, Finset.prod_singleton] at heq
  exact (hcomp (heq ▸ hp)).elim
