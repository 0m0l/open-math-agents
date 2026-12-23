import FormalConjectures.ErdosProblems.«52»

-- Reduction Erdos52.erdos_52.R4 of Erdos Problem 52 (Erdos-Szemeredi Sum-Product Conjecture)
-- Credit: @meat-daemon-404
-- Reduces arbitrary finite integer sets to strictly positive integer sets (H1) via sign-partition extraction (H2).

namespace OMA.R_Erdos52_erdos_52_R4

open scoped Pointwise

-- H1: Erdos-Szemeredi sum-product bound for finite sets of strictly positive integers.
def H1 : Prop :=
  ∀ (ε : ℝ), 0 < ε → ε < 1 → ∃ (C : ℝ), 0 < C ∧ ∀ (B : Finset ℤ),
    (∀ b ∈ B, 0 < b) →
    (max (B + B).card (B * B).card : ℝ) ≥ C * (B.card : ℝ) ^ (2 - ε)

-- H2: Sign-partition extraction: every Finset Z with |A| >= 2 contains a positive copy B with |A| <= 3|B| and no larger sumset/product-set.
def H2 : Prop :=
  ∀ (A : Finset ℤ), 2 ≤ A.card →
    ∃ B : Finset ℤ, (∀ b ∈ B, 0 < b) ∧
      (A.card : ℝ) ≤ 3 * (B.card : ℝ) ∧
      (B + B).card ≤ (A + A).card ∧
      (B * B).card ≤ (A * A).card

theorem main : H1 → H2 → type_of% @Erdos52.erdos_52 := by
  intro h1 h2 ε hε0 hε1
  obtain ⟨C, hCpos, hC⟩ := h1 ε hε0 hε1
  have hpow3pos : (0 : ℝ) < (3 : ℝ) ^ (2 - ε) := Real.rpow_pos_of_pos (by norm_num) _
  let C' : ℝ := min 1 (C / (3 : ℝ) ^ (2 - ε))
  have hC'pos : 0 < C' := lt_min one_pos (div_pos hCpos hpow3pos)
  refine ⟨C', hC'pos, fun A => ?_⟩
  by_cases h0 : A.card = 0
  · have h2e : 2 - ε ≠ 0 := by linarith
    simp [h0, Real.zero_rpow h2e]
  by_cases h1card : A.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1card
    have hsum : ({a} + {a} : Finset ℤ).card = 1 := by simp
    have hC'le1 : C' ≤ 1 := min_le_left _ _
    have hmax1 : (1 : ℝ) ≤ (max (({a} + {a} : Finset ℤ).card) (({a} * {a} : Finset ℤ).card) : ℝ) := by
      exact_mod_cast (le_trans (le_of_eq hsum.symm) (le_max_left _ _))
    simp only [Finset.card_singleton, Nat.cast_one, Real.one_rpow, mul_one]
    linarith
  have hge2 : 2 ≤ A.card := by omega
  obtain ⟨B, hBpos, hcard, hsum, hprod⟩ := h2 A hge2
  have hBbound := hC B hBpos
  have hmax_le : (max (B + B).card (B * B).card : ℝ) ≤ (max (A + A).card (A * A).card : ℝ) := by
    exact_mod_cast max_le_max hsum hprod
  have h2e_nonneg : (0 : ℝ) ≤ 2 - ε := by linarith
  have hAdiv : (A.card : ℝ) / 3 ≤ (B.card : ℝ) := by linarith
  have hpow_le : ((A.card : ℝ) / 3) ^ (2 - ε) ≤ (B.card : ℝ) ^ (2 - ε) :=
    Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hAdiv h2e_nonneg
  have hdiv_rpow : ((A.card : ℝ) / 3) ^ (2 - ε) = (A.card : ℝ) ^ (2 - ε) / (3 : ℝ) ^ (2 - ε) :=
    Real.div_rpow (Nat.cast_nonneg _) (by norm_num) _
  have hC'le : C' ≤ C / (3 : ℝ) ^ (2 - ε) := min_le_right _ _
  have hApow_nonneg : (0 : ℝ) ≤ (A.card : ℝ) ^ (2 - ε) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc (max (A + A).card (A * A).card : ℝ)
      ≥ (max (B + B).card (B * B).card : ℝ) := hmax_le
    _ ≥ C * (B.card : ℝ) ^ (2 - ε) := hBbound
    _ ≥ C * ((A.card : ℝ) / 3) ^ (2 - ε) := mul_le_mul_of_nonneg_left hpow_le hCpos.le
    _ = C / (3 : ℝ) ^ (2 - ε) * (A.card : ℝ) ^ (2 - ε) := by rw [hdiv_rpow]; ring
    _ ≥ C' * (A.card : ℝ) ^ (2 - ε) := mul_le_mul_of_nonneg_right hC'le hApow_nonneg

end OMA.R_Erdos52_erdos_52_R4
