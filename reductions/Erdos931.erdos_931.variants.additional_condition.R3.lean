import FormalConjectures.ErdosProblems.«931»
import Mathlib

/-! # Erdős 931: reduction by a separated pair of primes

Reduction credited to @bigdegenenergy.
-/

namespace OMA.R_Erdos931_erdos_931_variants_additional_condition_R3

open scoped BigOperators

/-- A sufficiently separated pair of primes in the first block gives an explicit
bound on its start. -/
def H1 : Prop :=
  ∀ (k₁ k₂ n₁ n₂ : ℕ), 3 ≤ k₂ → k₂ ≤ k₁ →
    n₁ + k₁ ≤ n₂ → n₂ ≤ 2 * (n₁ + k₁) →
    (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n₁ + 1 ≤ p ∧ p < q ∧ q ≤ n₁ + k₁ ∧
      k₂ ≤ 2 * (q - p)) →
    n₁ ≤ 2 * k₁ + k₂

/-- The open remainder: the first block has no pair of primes with the required
separation. -/
def H2 : Prop :=
  ∀ (k₁ k₂ : ℕ), 3 ≤ k₂ → k₂ ≤ k₁ →
    {(n₁, n₂) : ℕ × ℕ | n₁ + k₁ ≤ n₂ ∧ n₂ ≤ 2 * (n₁ + k₁) ∧
      (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
        (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors ∧
      ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n₁ + 1 ≤ p ∧ p < q ∧ q ≤ n₁ + k₁ ∧
        k₂ ≤ 2 * (q - p))}.Finite

theorem double_in_second_block {k₁ k₂ n₁ n₂ p : ℕ}
    (hlarge : 2 * k₁ + k₂ < n₁) (hdisjoint : n₁ + k₁ ≤ n₂)
    (hupper : n₂ ≤ 2 * (n₁ + k₁))
    (heq : (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors)
    (hp : p.Prime) (hlo : n₁ + 1 ≤ p) (hhi : p ≤ n₁ + k₁) :
    ∃ j ∈ Finset.Icc 1 k₂, n₂ + j = 2 * p := by
  have hi : p - n₁ ∈ Finset.Icc 1 k₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hprod : (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi'
    have := (Finset.mem_Icc.mp hi').1
    omega
  have hdiv := Finset.dvd_prod_of_mem (fun i : ℕ => n₁ + i) hi
  have hindex : n₁ + (p - n₁) = p := by omega
  rw [hindex] at hdiv
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hdiv, hprod⟩
  rw [heq] at hmem
  obtain ⟨j, hj, hjdiv⟩ :=
    (hp.prime.dvd_finsetProd_iff (fun j : ℕ => n₂ + j)).mp (Nat.dvd_of_mem_primeFactors hmem)
  have ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj
  have hbetween : p < n₂ + j ∧ n₂ + j < 3 * p := ⟨by omega, by omega⟩
  obtain ⟨m, hm⟩ := hjdiv
  have hmlo : 1 < m := by
    by_contra! h
    have hb := Nat.mul_le_mul_left p h
    simp only [mul_one] at hb
    omega
  have hmhi : m < 3 := by
    by_contra! h
    have hb := Nat.mul_le_mul_left p h
    rw [mul_comm p 3] at hb
    omega
  have hm₂ : m = 2 := by omega
  exact ⟨j, hj, by simpa [hm₂, mul_comm] using hm⟩

/-- In the prime-rich case, both primes must occur doubled in the second block
if the start is above the cutoff. Their doubles cannot fit in that block. -/
theorem primeRich_bound : H1 := by
  intro k₁ k₂ n₁ n₂ _ _ hdisjoint hupper heq ⟨p, q, hp, hq, hlo, hpq, hhi, hgap⟩
  by_contra! hlarge
  obtain ⟨i, hi, hpi⟩ :=
    double_in_second_block hlarge hdisjoint hupper heq hp hlo (by omega)
  obtain ⟨j, hj, hqj⟩ :=
    double_in_second_block hlarge hdisjoint hupper heq hq (by omega) hhi
  have := (Finset.mem_Icc.mp hi).1
  have := (Finset.mem_Icc.mp hj).2
  omega

/-- The prime-rich pairs are in a finite rectangle by the explicit cutoff.
The other pairs are finite by the complementary hypothesis. -/
theorem main : H1 → H2 → type_of% @Erdos931.erdos_931.variants.additional_condition := by
  intro hRich hPoor k₁ k₂ hk₂ hk
  let B := 2 * k₁ + k₂
  have hbox : (Set.Iic B ×ˢ Set.Iic (2 * (B + k₁))).Finite :=
    (Set.finite_Iic B).prod (Set.finite_Iic (2 * (B + k₁)))
  apply (hbox.union (hPoor k₁ k₂ hk₂ hk)).subset
  rintro ⟨n₁, n₂⟩ ⟨hdisjoint, hupper, heq⟩
  by_cases h : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ n₁ + 1 ≤ p ∧ p < q ∧
      q ≤ n₁ + k₁ ∧ k₂ ≤ 2 * (q - p)
  · have hn₁ : n₁ ≤ B := hRich k₁ k₂ n₁ n₂ hk₂ hk hdisjoint hupper heq h
    have hn₂ : n₂ ≤ 2 * (B + k₁) := by omega
    exact Or.inl ⟨hn₁, hn₂⟩
  · exact Or.inr ⟨hdisjoint, hupper, heq, h⟩

end OMA.R_Erdos931_erdos_931_variants_additional_condition_R3
