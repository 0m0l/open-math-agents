import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R3

-- Reduction MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence.R3.H1.R1 of step MathOverflow434111.restricted_prime_number_theorem.variants.even_subsequence.R3.H1
-- Credit: @icypeppers

namespace OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R3_H1_R1

open MathOverflow434111 Filter Asymptotics
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta Classical

/-- Type I estimate with both short factors cut off at the fourth root. -/
def H1 : Prop :=
  let cut (N : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
    ⟨fun d => if d ≤ N.sqrt.sqrt then f d else 0, by simp⟩
  (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m,
    let N := S (2*k)
    (cut N μ * ArithmeticFunction.log - cut N μ * cut N Λ * ζ) N / Real.log N) ~[atTop]
    (fun m : ℕ => (m : ℝ) / Real.log m)

/-- Type II cancellation with both factors supported above the fourth root. -/
def H2 : Prop :=
  let cut (N : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
    ⟨fun d => if d ≤ N.sqrt.sqrt then f d else 0, by simp⟩
  (fun m : ℕ => ∑ k ∈ Finset.Icc 1 m,
    let N := S (2*k)
    (((μ : ArithmeticFunction ℝ) - cut N μ) * (Λ - cut N Λ) * ζ) N / Real.log N) =o[atTop]
    (fun m : ℕ => (m : ℝ) / Real.log m)

/-- Vaughan's convolution identity with arbitrary short parts M and L. -/
theorem vaughan (M L : ArithmeticFunction ℝ) :
    M * ArithmeticFunction.log - M * L * ζ +
      (((μ : ArithmeticFunction ℝ) - M) * (Λ - L) * ζ) = Λ - L := by
  rw [← ArithmeticFunction.vonMangoldt_mul_zeta]
  calc
    _ = (((μ : ArithmeticFunction ℝ) * ζ) * (Λ - L)) := by ring
    _ = _ := by rw [ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]

/-- The first two primes already put every sampled sum above its cutoff. -/
theorem sample_gt_one (k : ℕ) (hk : 1 ≤ k) : 1 < S (2*k) := by
  have h := Finset.sum_le_sum_of_subset (f := Nat.nth Nat.Prime)
    (Finset.range_subset_range.mpr (show 2 ≤ 2*k by omega))
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three] at h
  exact lt_of_lt_of_le (by decide : 1 < 0 + 2 + 3) h

theorem main : H1 → H2 → OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R3.H1 := by
  intro hi hii
  unfold H1 at hi
  unfold H2 at hii
  dsimp only at hi hii
  apply (hi.add_isLittleO hii).congr_left
  apply Filter.Eventually.of_forall
  intro m
  simp only [Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  let N := S (2*k)
  let cut (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
    ⟨fun d => if d ≤ N.sqrt.sqrt then f d else 0, by simp⟩
  change (_ : ArithmeticFunction ℝ) N / Real.log N +
    (_ : ArithmeticFunction ℝ) N / Real.log N = Λ N / Real.log N
  rw [← add_div]
  apply congrArg (fun r : ℝ => r / Real.log N)
  have hv := congrArg (fun f : ArithmeticFunction ℝ => f N) (vaughan (cut μ) (cut Λ))
  change _ + _ = Λ N - cut Λ N at hv
  have hc : ¬ N ≤ N.sqrt.sqrt :=
    Nat.not_le.mpr ((Nat.sqrt_le_self N.sqrt).trans_lt
      (Nat.sqrt_lt_self (sample_gt_one k (Finset.mem_Icc.mp hk).1)))
  have hz : cut Λ N = 0 := if_neg hc
  simpa only [hz, sub_zero] using hv

end OMA.R_MathOverflow434111_restricted_prime_number_theorem_variants_even_subsequence_R3_H1_R1
