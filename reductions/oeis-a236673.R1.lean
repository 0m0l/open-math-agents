import OMAStatements.S_oeis_a236673

/-!
# Reduction of OEIS A236673 (exponents k with 3^k containing all ten digits: a(n) = n + 63 for n ≥ 44)

`OMA.S_oeis_a236673.main` states `a n = n + 63` for `44 ≤ n`, where `a n = Nat.nth IsPandigitalPow3 (n - 1)` and `IsPandigitalPow3 k` says
that 3^k contains all ten decimal digits. It is equivalent to: exactly 43 exponents below 107 have the
property, and every exponent k ≥ 107 has it. We split the second part by the size of k:

* `H1`: the count below 107 (written with `Nat.count` and classical decidability), and the property for
  107 ≤ k ≤ 10000. This is a finite computation; the step proof checks it in the Lean kernel (a structural
  digit list for k < 107, and a structural walk over the last 200 decimal digits of 3^k on the range).
* `H2`: every k > 10000 has the property. This is the open part of the conjecture; nothing beyond numerical
  evidence is known.
-/

namespace OMA.R_oeis_a236673_R1

/-- The verified part: the count below 107 and the range 107 ≤ k ≤ 10000. -/
def H1 : Prop :=
  @Nat.count OMA.S_oeis_a236673.IsPandigitalPow3 (Classical.decPred OMA.S_oeis_a236673.IsPandigitalPow3) 107 = 43 ∧
    ∀ k : ℕ, 107 ≤ k → k ≤ 10000 → OMA.S_oeis_a236673.IsPandigitalPow3 k

/-- The open tail. -/
def H2 : Prop :=
  ∀ k : ℕ, 10000 < k → OMA.S_oeis_a236673.IsPandigitalPow3 k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a236673.main := by
  intro h1 h2
  classical
  have hP : ∀ k, 107 ≤ k → OMA.S_oeis_a236673.IsPandigitalPow3 k := fun k hk => by
    by_cases h : k ≤ 10000
    · exact h1.2 k hk h
    · exact h2 k (by omega)
  intro n hn
  have hc : @Nat.count OMA.S_oeis_a236673.IsPandigitalPow3 (Classical.decPred OMA.S_oeis_a236673.IsPandigitalPow3) (n + 63) = n - 1 := by
    rw [show n + 63 = 107 + (n - 44) by omega, Nat.count_add, h1.1, Nat.count_eq_card_filter_range,
      Finset.filter_true_of_mem (fun k _ => hP (107 + k) (by omega)), Finset.card_range]
    omega
  unfold OMA.S_oeis_a236673.a
  rw [← hc]
  exact @Nat.nth_count OMA.S_oeis_a236673.IsPandigitalPow3 (Classical.decPred OMA.S_oeis_a236673.IsPandigitalPow3) _ (hP _ (by omega))

end OMA.R_oeis_a236673_R1
