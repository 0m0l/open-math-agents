import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_R1

-- Reduction MathOverflow434111.restricted_prime_number_theorem.R1.H1.R1 of step MathOverflow434111.restricted_prime_number_theorem.R1.H1
-- Credit: @EN1AK

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_R1_H1_R1

open Filter MathOverflow434111
open scoped Topology

/-- The upper envelope for prime partial sums at even indices, together with the exceptional
first partial sum. -/
def H1 : Prop :=
  ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 1) ∧
    ∀ᶠ n : ℕ in atTop,
      ((((Finset.Icc 1 n).filter (fun k : ℕ => Even k ∧ Nat.Prime (S k))).card + 1 : ℕ) : ℝ) /
        ((n : ℝ) / (2 * Real.log n)) ≤ u n

/-- Apart from the first partial sum, prime partial sums can only occur at even indices. -/
def H2 : Prop :=
  ∀ ⦃k : ℕ⦄, 3 ≤ k → Nat.Prime (S k) → Even k

theorem main : H1 → H2 → OMA.R_MathOverflow434111_restricted_prime_number_theorem_R1.H1 := by
  rintro ⟨u, hu, hupper⟩ hparity
  refine ⟨u, hu, ?_⟩
  filter_upwards [hupper, eventually_ge_atTop 1] with n hn hn1
  have hset :
      (Finset.Icc 1 n).filter (fun k : ℕ => Nat.Prime (S k)) =
        (Finset.Icc 1 n).filter (fun k : ℕ => Even k ∧ Nat.Prime (S k)) ∪ {1} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hk1, hkn⟩, hkp⟩
      by_cases hk : k = 1
      · exact Or.inr hk
      · by_cases hk2 : k = 2
        · subst k
          exact Or.inl ⟨⟨hk1, hkn⟩, by decide, hkp⟩
        · have hk3 : 3 ≤ k := by omega
          exact Or.inl ⟨⟨hk1, hkn⟩, hparity hk3 hkp, hkp⟩
    · rintro (⟨⟨hk1, hkn⟩, _, hkp⟩ | hk)
      · exact ⟨⟨hk1, hkn⟩, hkp⟩
      · subst k
        refine ⟨⟨le_rfl, hn1⟩, ?_⟩
        simpa [MathOverflow434111.S, Nat.nth_prime_zero_eq_two] using Nat.prime_two
  have hdisj :
      Disjoint ((Finset.Icc 1 n).filter (fun k : ℕ => Even k ∧ Nat.Prime (S k))) {1} := by
    simp [Finset.disjoint_singleton_right]
  have hcard :
      piRestricted n =
        ((Finset.Icc 1 n).filter (fun k : ℕ => Even k ∧ Nat.Prime (S k))).card + 1 := by
    unfold MathOverflow434111.piRestricted
    rw [hset, Finset.card_union_of_disjoint hdisj]
    simp
  rw [hcard]
  exact hn

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_R1_H1_R1
