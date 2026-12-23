import OMAReductions.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1

namespace OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R1

open Filter
open scoped Pointwise Classical

/-- Every sum of distinct powers of three and four is a member of the base-digit sumset. -/
def H1 : Prop :=
  ∀ s t : Finset ℕ,
    (∑ i ∈ s, (3 : ℕ) ^ i) + (∑ j ∈ t, (4 : ℕ) ^ j) ∈
      ({x : ℕ | (Nat.digits 3 x).toFinset ⊆ ({0, 1} : Finset ℕ)} +
        {x : ℕ | (Nat.digits 4 x).toFinset ⊆ ({0, 1} : Finset ℕ)})

/-- The distinct-power sums of three and four have a uniform positive counting proportion. -/
def H2 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧
    N ≤ c * ((Finset.range N).filter fun n =>
      ∃ s t : Finset ℕ, n = (∑ i ∈ s, (3 : ℕ) ^ i) + (∑ j ∈ t, (4 : ℕ) ^ j)).card

theorem main :
    H1 → H2 →
      OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1.H2 := by
  intro hsum hcnt
  obtain ⟨c, hc, hN⟩ := hcnt
  let A : Set ℕ := {x : ℕ | (Nat.digits 3 x).toFinset ⊆ ({0, 1} : Finset ℕ)}
  let B : Set ℕ := {x : ℕ | (Nat.digits 4 x).toFinset ⊆ ({0, 1} : Finset ℕ)}
  change 0 < (A + B).upperDensity
  have hfreq : ∃ᶠ N in atTop, (1 : ℝ) / (c : ℝ) ≤ (A + B).partialDensity Set.univ N := by
    rw [Filter.frequently_atTop]
    intro M
    obtain ⟨N, hMN, hN1, hcnt⟩ := hN M
    refine ⟨N, hMN, ?_⟩
    let S :=
      (Finset.range N).filter fun n =>
        ∃ s t : Finset ℕ, n = (∑ i ∈ s, (3 : ℕ) ^ i) + (∑ j ∈ t, (4 : ℕ) ^ j)
    have hsub : (S : Set ℕ) ⊆ ((A + B) ∩ Set.univ) ∩ Set.Iio N := by
      intro n hn
      obtain ⟨hnN, s, t, hn⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hn)
      refine ⟨⟨hn ▸ hsum s t, Set.mem_univ _⟩, Finset.mem_range.mp hnN⟩
    have hcard := Set.ncard_le_ncard hsub ((Set.finite_Iio N).subset Set.inter_subset_right)
    rw [Set.ncard_coe_finset] at hcard
    have hden_eq : (Set.univ ∩ Set.Iio N).ncard = N := by
      rw [Set.univ_inter, ← Finset.coe_Iio, Set.ncard_coe_finset, Nat.card_Iio]
    rw [Set.partialDensity, hden_eq]
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm]
    exact_mod_cast hcnt.trans (Nat.mul_le_mul_left c hcard)
  exact lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (c : ℝ))
    (le_limsup_of_frequently_le hfreq (isBoundedUnder_of ⟨1, Set.partialDensity_le_one _ _⟩))

end OMA.R_Erdos125_erdos_125_variants_zero_lower_positive_upper_density_R1_H2_R1
