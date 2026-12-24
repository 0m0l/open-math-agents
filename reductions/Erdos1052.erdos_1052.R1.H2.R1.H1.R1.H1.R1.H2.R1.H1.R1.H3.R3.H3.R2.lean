import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3

/-! Cancel the two mandatory primes 23 and 31 in the branch without 37.
Their successors contribute eight powers of two and one factor of three.
The remaining successors have exactly four factors of three between them.
The first question also records the small primes forced when there are
three recipients. The next two questions concern the resulting balances.

The starting balance is from PR 43647. Desk note 237635 independently
excludes all three of 47, 61 and 71 by a product bound. Desk note 360713
reports a finite prime search across the five valuation partitions. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R2
open Finset

private theorem cancel_pair {a : ℕ} {T : Finset ℕ}
    (bal : (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T, p))
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let U := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p ∈ U, (p+1)) = 2^(a+1)*282007899*(∏ p ∈ U, p) ∧
    ∑ p ∈ U, (p+1).factorization 3 = 4 := by
  classical
  dsimp only
  have still31 : 31 ∈ T.erase 23 := mem_erase.mpr ⟨by decide, h31⟩
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h23, ← mul_prod_erase T (fun p : ℕ => p) h23,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p+1) still31,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p) still31] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^29*(∏ p ∈ (T.erase 23).erase 31, (p+1))) =
          (2^a+1)*2^21*((23+1)*((31+1)*(∏ p ∈ (T.erase 23).erase 31, (p+1)))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(23*(31*(∏ p ∈ (T.erase 23).erase 31, p))) := bal
      _ = 3*(2^(a+1)*282007899*(∏ p ∈ (T.erase 23).erase 31, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h23,
      ← add_sum_erase (T.erase 23) (fun p : ℕ => (p+1).factorization 3) still31] at cost
    simp only [show (23+1 : ℕ).factorization 3 = 1 by decide +kernel,
      show (31+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at cost
    omega

/-- Classify the recipients of the remaining four factors of three.
With exactly three recipients the support contains exactly two of 47, 61 and 71. -/
def H1 : Prop :=
  ∀ (a : ℕ) (U : Finset ℕ), 262 ≤ a →
    (∀ r ∈ U, r.Prime ∧ r ∉ ({2,3,5,7,11,17,19,23,31,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^29*(∏ r ∈ U, (r+1)) = 2^(a+1)*282007899*(∏ r ∈ U, r) →
    (∀ r ∈ U, ¬257 ∣ r+1) → (∑ r ∈ U, (r+1).factorization 3) = 4 →
    (U.filter (fun r => 3 ∣ r+1)).card = 4 ∨
      ((U.filter (fun r => 3 ∣ r+1)).card = 3 ∧ (U ∩ {47,61,71}).card = 2)

/-- Bound the exponent when three primes receive the four factors of three. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (U : Finset ℕ), 262 ≤ a →
    (∀ r ∈ U, r.Prime ∧ r ∉ ({2,3,5,7,11,17,19,23,31,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^29*(∏ r ∈ U, (r+1)) = 2^(a+1)*282007899*(∏ r ∈ U, r) →
    (∀ r ∈ U, ¬257 ∣ r+1) → (∑ r ∈ U, (r+1).factorization 3) = 4 →
    (U.filter (fun r => 3 ∣ r+1)).card = 3 → (U ∩ {47,61,71}).card = 2 → a ≤ A

/-- Bound the exponent when four primes each receive a single factor of three. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ (a : ℕ) (U : Finset ℕ), 262 ≤ a →
    (∀ r ∈ U, r.Prime ∧ r ∉ ({2,3,5,7,11,17,19,23,31,37,43,67,83,257,331,661} : Finset ℕ)) →
    (2^a+1)*2^29*(∏ r ∈ U, (r+1)) = 2^(a+1)*282007899*(∏ r ∈ U, r) →
    (∀ r ∈ U, ¬257 ∣ r+1) → (∑ r ∈ U, (r+1).factorization 3) = 4 →
    (U.filter (fun r => 3 ∣ r+1)).card = 4 → a ≤ A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.H3 := by
  rintro classify ⟨A, three⟩ ⟨B, four⟩
  refine ⟨max A B, ?_⟩
  intro a T _ ha _ pr bal free _ budget no37 h23 h31
  let U := (T.erase 23).erase 31
  obtain ⟨reduced, total⟩ := cancel_pair bal budget h23 h31
  have sub : U ⊆ T := fun _ h => mem_of_mem_erase (mem_of_mem_erase h)
  have ordinary (r : ℕ) (hr : r ∈ U) :
      r.Prime ∧ r ∉ ({2,3,5,7,11,17,19,23,31,37,43,67,83,257,331,661} : Finset ℕ) := by
    obtain ⟨prime, n2, old⟩ := pr r (sub hr)
    obtain ⟨n31, rest⟩ := mem_erase.mp hr
    have n23 := (mem_erase.mp rest).1
    have n37 : r ≠ 37 := fun eq => no37 (eq ▸ sub hr)
    have split : ({2,3,5,7,11,17,19,23,31,37,43,67,83,257,331,661} : Finset ℕ) =
        insert 2 (insert 23 (insert 31 (insert 37
          ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)))) := by decide
    exact ⟨prime, by simpa only [split, mem_insert, not_or] using
      (show r ≠ 2 ∧ r ≠ 23 ∧ r ≠ 31 ∧ r ≠ 37 ∧ _ from ⟨n2,n23,n31,n37,old⟩)⟩
  have unused (r : ℕ) (hr : r ∈ U) := (free r (sub hr)).2
  rcases classify a U ha ordinary reduced unused total with h | ⟨h, pair⟩
  · exact (four a U ha ordinary reduced unused total h).trans (le_max_right _ _)
  · exact (three a U ha ordinary reduced unused total h pair).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R2
