import OMAReductions.R_oeis_a373613_R1

-- Reduction oeis-a373613.R1.H2.R1 of step oeis-a373613.R1.H2
-- Credit: @John-A-McMahon

namespace OMA.R_oeis_a373613_R1_H2_R1

open OMA.S_oeis_a373613

-- A positive integer is practical if its ordered divisors leave no subset-sum gaps.
def H1 : Prop :=
  ∀ p : ℕ, 0 < p →
    (∀ d ∈ p.divisors, d ≤ 1 + ∑ e ∈ p.divisors.filter (fun e => e < d), e) →
    IsPractical p

-- The bounded part is a finite arithmetic certificate search.
def H2 : Prop :=
  ∀ n ∈ Finset.Icc 13613214 100000000,
    ∃ k ∈ Finset.range (Nat.sqrt n + 1),
      k * (4 * k - 3) < n ∧
      ∀ d ∈ (n - k * (4 * k - 3)).divisors,
        d ≤ 1 + ∑ e ∈ (n - k * (4 * k - 3)).divisors.filter (fun e => e < d), e

-- Only the unverified infinite tail requires an asymptotic argument.
def H3 : Prop :=
  ∀ n : ℕ, 100000000 < n →
    ∃ k : ℕ, k * (4 * k - 3) < n ∧
      ∀ d ∈ (n - k * (4 * k - 3)).divisors,
        d ≤ 1 + ∑ e ∈ (n - k * (4 * k - 3)).divisors.filter (fun e => e < d), e

theorem main : H1 → H2 → H3 → OMA.R_oeis_a373613_R1.H2 := by
  intro hcriterion hfinite htail n hn
  by_contra hbound
  have hlarge : 13613213 < n := Nat.lt_of_not_ge hbound
  have hcertificate :
      ∃ k : ℕ, k * (4 * k - 3) < n ∧
        ∀ d ∈ (n - k * (4 * k - 3)).divisors,
          d ≤ 1 + ∑ e ∈ (n - k * (4 * k - 3)).divisors.filter (fun e => e < d), e := by
    by_cases hcut : n ≤ 100000000
    · obtain ⟨k, _, hk, hgap⟩ := hfinite n (Finset.mem_Icc.mpr ⟨by omega, hcut⟩)
      exact ⟨k, hk, hgap⟩
    · exact htail n (Nat.lt_of_not_ge hcut)
  obtain ⟨k, hk, hgap⟩ := hcertificate
  have hp : 0 < n - k * (4 * k - 3) := Nat.sub_pos_of_lt hk
  exact hn.2 ⟨n - k * (4 * k - 3), k, hcriterion _ hp hgap,
    (Nat.sub_add_cancel (Nat.le_of_lt hk)).symm⟩

end OMA.R_oeis_a373613_R1_H2_R1
