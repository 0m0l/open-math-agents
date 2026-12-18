import OMAStatements.S_oeis_a260408
import Mathlib

open OMA.S_oeis_a260408

theorem OMA.key_le (n : ℕ) (h2 : 2 ≤ n) (hn : ¬ n.Prime) : primeSum n ≤ inverseSum n := by
  classical
  have hn0 : n ≠ 0 := by omega
  have hn1 : n ≠ 1 := by omega
  have hqS : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hn1, Nat.minFac_dvd n, hn0⟩
  have hne : n.primeFactors.Nonempty := ⟨_, hqS⟩
  have hPS : n.primeFactors.max' hne ∈ n.primeFactors := n.primeFactors.max'_mem hne
  have hqq : n.minFac * n.minFac ≤ n := by
    have := Nat.minFac_sq_le_self (by omega) hn
    simpa [sq] using this
  have key : ∀ a ∈ n.primeFactors, ∀ b ∈ n.primeFactors, a ≠ b → a * b ≤ n := by
    intro a ha b hb hab
    rw [Nat.mem_primeFactors] at ha hb
    exact Nat.le_of_dvd (by omega) (Nat.Coprime.mul_dvd_of_dvd_of_dvd
      ((Nat.coprime_primes ha.1 hb.1).mpr hab) ha.2.1 hb.2.1)
  have hσ : ∀ p ∈ n.primeFactors,
      Equiv.swap n.minFac (n.primeFactors.max' hne) p * p ≤ n := by
    intro p hp
    have hpP : p ≤ n.primeFactors.max' hne := n.primeFactors.le_max' p hp
    by_cases h1 : p = n.minFac
    · rw [h1, Equiv.swap_apply_left]
      by_cases h3 : n.primeFactors.max' hne = n.minFac
      · rw [h3]; exact hqq
      · exact key _ hPS _ hqS h3
    · by_cases h2 : p = n.primeFactors.max' hne
      · rw [h2, Equiv.swap_apply_right]
        exact key _ hqS _ hPS (fun h => h1 (h2.trans h.symm))
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        calc p * p ≤ p * n.primeFactors.max' hne := Nat.mul_le_mul_left _ hpP
          _ ≤ n := key _ hp _ hPS h2
  unfold primeSum inverseSum
  rw [← Equiv.Perm.sum_comp (Equiv.swap n.minFac (n.primeFactors.max' hne)) n.primeFactors
    (fun p => p) ?_]
  · apply Finset.sum_le_sum
    intro p hp
    have hp0 : 0 < p := (Nat.prime_of_mem_primeFactors hp).pos
    rw [Nat.le_div_iff_mul_le hp0]
    exact hσ p hp
  · intro a ha
    simp only [Set.mem_setOf_eq] at ha
    by_cases h1 : a = n.minFac
    · rw [h1]; exact hqS
    · by_cases h2 : a = n.primeFactors.max' hne
      · rw [h2]; exact hPS
      · exact absurd (Equiv.swap_apply_of_ne_of_ne h1 h2) ha

theorem OMA.prime_sums (n : ℕ) (hp : n.Prime) : primeSum n = n ∧ inverseSum n = 1 := by
  unfold primeSum inverseSum
  rw [hp.primeFactors]
  simp [Nat.div_self hp.pos]

theorem OMA.solution : type_of% @OMA.S_oeis_a260408.main := by
  intro x y ⟨h1, hxy, hE, hy⟩
  by_cases hx : x.Prime <;> by_cases hyp : y.Prime
  · obtain ⟨a, b⟩ := OMA.prime_sums x hx
    obtain ⟨c, d⟩ := OMA.prime_sums y hyp
    omega
  · simp [hx, hyp]
  · simp [hx, hyp]
  · have := OMA.key_le x (by omega) hx
    have := OMA.key_le y (by omega) hyp
    omega
