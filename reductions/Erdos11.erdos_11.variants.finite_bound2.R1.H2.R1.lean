import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1

-- Reduction Erdos11.erdos_11.variants.finite_bound2.R1.H2.R1 of step Erdos11.erdos_11.variants.finite_bound2.R1.H2
-- Credit: @EN1AK

namespace OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R1

/-- The kernel-verifiable part of the range.  The merged certificate for
`Erdos11.erdos_11.variants.all_odd.R2.H1` proves this with an exponent at most nine. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 13 < n → n < 2 ^ 24 →
    ∃ i : Fin 13, Squarefree (n - 2 ^ (i.val + 1))

/-- The remaining part of Hercher's verified range. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 2 ^ 24 ≤ n → n < 2 ^ 50 → ¬ 3 ∣ n →
    ∀ p : Fin 13 → ℕ,
      Set.InjOn p {i | ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1)} →
      (∀ i, ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1) →
        (p i).Prime ∧ 3 < p i ∧ p i < 2 ^ 25 ∧ p i ^ 2 ∣ n - 2 ^ (i.val + 1)) →
      False

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1.H2 := by
  intro hlow hhigh n hn h13 h50 h3 p hinj hp
  by_cases h24 : n < 2 ^ 24
  · obtain ⟨i, hi⟩ := hlow n hn h13 h24
    have h9 : ¬ 3 ^ 2 ∣ n - 2 ^ (i.val + 1) := by
      intro hdiv
      exact (Nat.squarefree_iff_prime_squarefree.mp hi 3 (by decide))
        (by simpa only [pow_two] using hdiv)
    obtain ⟨hprime, -, -, hdiv⟩ := hp i h9
    exact (Nat.squarefree_iff_prime_squarefree.mp hi (p i) hprime)
      (by simpa only [pow_two] using hdiv)
  · exact hhigh n hn (Nat.le_of_not_gt h24) h50 h3 p hinj hp

end OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H2_R1
