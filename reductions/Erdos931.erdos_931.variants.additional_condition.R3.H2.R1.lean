import OMAReductions.R_Erdos931_erdos_931_variants_additional_condition_R3

/-! # Erdős 931: prime-free discharge, doubled-prime window, and smoothness reduction of `R3.H2`

This reduction unconditionally proves four structural facts for every pair `(n₁, n₂)` in
`OMA.R_Erdos931_erdos_931_variants_additional_condition_R3.H2`:
1. The small regime `n₁ ≤ 2 * k₁ + k₂` lies in a finite rectangle.
2. The second block `[n₂ + 1, n₂ + k₂]` is unconditionally prime-free.
3. For `2 * k₁ + k₂ < n₁`, if the first block `[n₁ + 1, n₁ + k₁]` contains a prime `p`, then
   `2 * p ∈ [n₂ + 1, n₂ + k₂]` (via `double_in_second_block` from `R3`), unconditionally forcing
   the tight window `2 * (n₁ + 1) ≤ n₂ + k₂ ∧ n₂ + 1 ≤ 2 * (n₁ + k₁)` and discharging the entire
   out-of-window prime-present region.
4. Inside that tight window, every `n₁ + i` (`1 ≤ i ≤ k₁`) whose double `2 * (n₁ + i)` misses
   `[n₂ + 1, n₂ + k₂]` is unconditionally `(2 * k₁ + k₂ - 3)`-smooth
   (`∀ r ∈ (n₁ + i).primeFactors, r < 2 * k₁ + k₂ - 2`).

The remaining large pairs split into two disjoint, non-vacuous hypotheses:
* `H1`: both blocks `[n₁ + 1, n₁ + k₁]` and `[n₂ + 1, n₂ + k₂]` are prime-free
  (witnessed e.g. by `(k₁, k₂, n₁, n₂) = (3, 3, 33, 48), (3, 3, 168, 322)`).
* `H2`: first block contains a prime, forcing the tight window, doubled-prime containment,
  prime-free second block, and `(2 * k₁ + k₂ - 3)`-smoothness outside the half-window
  (witnessed e.g. by `(k₁, k₂, n₁, n₂) = (3, 3, 11, 25), (4, 3, 21, 43)`; note that doubled-prime
  containment automatically implies the prime-separation clause from `R3.H2`).
-/

namespace OMA.R_Erdos931_erdos_931_variants_additional_condition_R3_H2_R1

open scoped BigOperators

section Helpers

private lemma block_prod_ne_zero (a b : ℕ) :
    (∏ i ∈ Finset.Icc 1 b, (a + i)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  have := (Finset.mem_Icc.mp hi).1
  omega

private lemma second_block_prime_free {k₁ k₂ n₁ n₂ : ℕ}
    (hdisjoint : n₁ + k₁ ≤ n₂)
    (heq : (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors) :
    ∀ j ∈ Finset.Icc 1 k₂, ¬ (n₂ + j).Prime := by
  intro j hj hq
  have hmem₂ : n₂ + j ∈ (∏ j' ∈ Finset.Icc 1 k₂, (n₂ + j')).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, Finset.dvd_prod_of_mem (fun j' => n₂ + j') hj,
      block_prod_ne_zero n₂ k₂⟩
  rw [← heq] at hmem₂
  obtain ⟨i, hi, hdvd⟩ :=
    (hq.prime.dvd_finsetProd_iff (fun i => n₁ + i)).mp (Nat.dvd_of_mem_primeFactors hmem₂)
  have hi' := Finset.mem_Icc.mp hi
  have hj' := Finset.mem_Icc.mp hj
  have hle : n₂ + j ≤ n₁ + i := Nat.le_of_dvd (by omega) hdvd
  omega

private lemma double_of_large_prime_factor {k₁ k₂ n₁ n₂ i r : ℕ}
    (hwin1 : 2 * (n₁ + 1) ≤ n₂ + k₂)
    (hwin2 : n₂ + 1 ≤ 2 * (n₁ + k₁))
    (heq : (∏ i' ∈ Finset.Icc 1 k₁, (n₁ + i')).primeFactors =
      (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors)
    (hi : i ∈ Finset.Icc 1 k₁)
    (hr : r ∈ (n₁ + i).primeFactors)
    (hlarge : 2 * k₁ + k₂ - 2 ≤ r) :
    n₂ + 1 ≤ 2 * (n₁ + i) ∧ 2 * (n₁ + i) ≤ n₂ + k₂ := by
  have hi' := Finset.mem_Icc.mp hi
  have ⟨hr_prime, hr_dvd_i, _⟩ := Nat.mem_primeFactors.mp hr
  have hmem₁ : r ∈ (∏ i' ∈ Finset.Icc 1 k₁, (n₁ + i')).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hr_prime,
      dvd_trans hr_dvd_i (Finset.dvd_prod_of_mem (fun i' => n₁ + i') hi),
      block_prod_ne_zero n₁ k₁⟩
  rw [heq] at hmem₁
  obtain ⟨j, hj, hr_dvd_j⟩ :=
    (hr_prime.prime.dvd_finsetProd_iff (fun j => n₂ + j)).mp (Nat.dvd_of_mem_primeFactors hmem₁)
  have hj' := Finset.mem_Icc.mp hj
  have hr_dvd_2i : r ∣ 2 * (n₁ + i) := dvd_mul_of_dvd_right hr_dvd_i 2
  have heq_val : n₂ + j = 2 * (n₁ + i) := by
    by_cases hle : n₂ + j ≤ 2 * (n₁ + i)
    · have hdvd_sub : r ∣ 2 * (n₁ + i) - (n₂ + j) := Nat.dvd_sub hr_dvd_2i hr_dvd_j
      have hlt : 2 * (n₁ + i) - (n₂ + j) < r := by omega
      have hzero : 2 * (n₁ + i) - (n₂ + j) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_sub hlt
      omega
    · have hdvd_sub : r ∣ (n₂ + j) - 2 * (n₁ + i) := Nat.dvd_sub hr_dvd_j hr_dvd_2i
      have hlt : (n₂ + j) - 2 * (n₁ + i) < r := by omega
      have hzero : (n₂ + j) - 2 * (n₁ + i) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd_sub hlt
      omega
  omega

end Helpers

/-- Large pairs (`2 * k₁ + k₂ < n₁`) whose first and second blocks are both prime-free. -/
def H1 : Prop :=
  ∀ (k₁ k₂ : ℕ), 3 ≤ k₂ → k₂ ≤ k₁ →
    {(n₁, n₂) : ℕ × ℕ | 2 * k₁ + k₂ < n₁ ∧
      n₁ + k₁ ≤ n₂ ∧ n₂ ≤ 2 * (n₁ + k₁) ∧
      (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
        (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors ∧
      (∀ i ∈ Finset.Icc 1 k₁, ¬ (n₁ + i).Prime) ∧
      (∀ j ∈ Finset.Icc 1 k₂, ¬ (n₂ + j).Prime)}.Finite

/-- Large pairs (`2 * k₁ + k₂ < n₁`) with a prime in the first block, forcing the tight
doubling window, prime-free second block, and `(2 * k₁ + k₂ - 3)`-smoothness outside
the half-window. -/
def H2 : Prop :=
  ∀ (k₁ k₂ : ℕ), 3 ≤ k₂ → k₂ ≤ k₁ →
    {(n₁, n₂) : ℕ × ℕ | 2 * k₁ + k₂ < n₁ ∧
      n₁ + k₁ ≤ n₂ ∧
      2 * (n₁ + 1) ≤ n₂ + k₂ ∧ n₂ + 1 ≤ 2 * (n₁ + k₁) ∧
      (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
        (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors ∧
      (∃ p : ℕ, p.Prime ∧ n₁ + 1 ≤ p ∧ p ≤ n₁ + k₁) ∧
      (∀ p : ℕ, p.Prime → n₁ + 1 ≤ p → p ≤ n₁ + k₁ →
        ∃ j ∈ Finset.Icc 1 k₂, n₂ + j = 2 * p) ∧
      (∀ j ∈ Finset.Icc 1 k₂, ¬ (n₂ + j).Prime) ∧
      (∀ i ∈ Finset.Icc 1 k₁,
        (n₂ + 1 ≤ 2 * (n₁ + i) ∧ 2 * (n₁ + i) ≤ n₂ + k₂) ∨
        (∀ r ∈ (n₁ + i).primeFactors, r < 2 * k₁ + k₂ - 2))}.Finite

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_variants_additional_condition_R3.H2 := by
  intro hFree hPrime k₁ k₂ hk₂ hk
  let B := 2 * k₁ + k₂
  have hbox : (Set.Iic B ×ˢ Set.Iic (2 * (B + k₁))).Finite :=
    (Set.finite_Iic B).prod (Set.finite_Iic (2 * (B + k₁)))
  apply ((hbox.union (hFree k₁ k₂ hk₂ hk)).union (hPrime k₁ k₂ hk₂ hk)).subset
  rintro ⟨n₁, n₂⟩ ⟨hdisjoint, hupper, heq, _⟩
  by_cases hle : n₁ ≤ B
  · exact Or.inl (Or.inl ⟨Set.mem_Iic.mpr hle, Set.mem_Iic.mpr (by dsimp only [B] at hle ⊢; omega)⟩)
  · have hlarge : 2 * k₁ + k₂ < n₁ := by dsimp only [B] at hle; omega
    have hno_p₂ := second_block_prime_free hdisjoint heq
    by_cases hhas : ∃ p : ℕ, p.Prime ∧ n₁ + 1 ≤ p ∧ p ≤ n₁ + k₁
    · obtain ⟨p, hp, hlo, hhi⟩ := hhas
      have hdbl : ∀ q : ℕ, q.Prime → n₁ + 1 ≤ q → q ≤ n₁ + k₁ →
          ∃ j ∈ Finset.Icc 1 k₂, n₂ + j = 2 * q := fun q hq hqlo hqhi =>
        OMA.R_Erdos931_erdos_931_variants_additional_condition_R3.double_in_second_block
          hlarge hdisjoint hupper heq hq hqlo hqhi
      obtain ⟨j₀, hj₀, h2p⟩ := hdbl p hp hlo hhi
      have hj₀' := Finset.mem_Icc.mp hj₀
      have hwin1 : 2 * (n₁ + 1) ≤ n₂ + k₂ := by omega
      have hwin2 : n₂ + 1 ≤ 2 * (n₁ + k₁) := by omega
      refine Or.inr ⟨hlarge, hdisjoint, hwin1, hwin2, heq, ⟨p, hp, hlo, hhi⟩, hdbl, hno_p₂, ?_⟩
      intro i hi
      by_cases h_in : n₂ + 1 ≤ 2 * (n₁ + i) ∧ 2 * (n₁ + i) ≤ n₂ + k₂
      · exact Or.inl h_in
      · right
        intro r hr
        by_contra hge
        exact h_in (double_of_large_prime_factor hwin1 hwin2 heq hi hr (by omega))
    · refine Or.inl (Or.inr ⟨hlarge, hdisjoint, hupper, heq, ?_, hno_p₂⟩)
      intro i hi hprime
      have hi' := Finset.mem_Icc.mp hi
      exact hhas ⟨n₁ + i, hprime, by omega, by omega⟩

end OMA.R_Erdos931_erdos_931_variants_additional_condition_R3_H2_R1
