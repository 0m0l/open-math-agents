import FormalConjectures.ErdosProblems.«686»

/-!
For gap d and length k the centered approximation to the ratio is
(1 + d / (n + (k+1)/2))^k. Solving for a ratio of four and rounding up
selects a lower start from k and d alone. H1 asks for an error bound
at this candidate. H2 is a one-sided carry test in finitely many bases.
Kummer's theorem makes that test sufficient for divisibility of the two
binomial coefficients. H1 then forces the integral quotient to be four.
-/
-- Credit: @aptimass

namespace OMA.R_Erdos686_erdos_686_variants_four_R2

private theorem block_choose (n k : ℕ) :
    (∏ i ∈ Finset.Icc 1 k, (n+i)) = k.factorial * (n+k).choose k := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.ascFactorial_succ]
    ring

/-- At the rounded center, the quotient lies strictly between three and five. -/
def H1 : Prop :=
  ∀ k d : ℕ, 5 ≤ k → k ≤ d →
    let n := ⌈(d : ℝ) / ((4 : ℝ) ^ (1 / (k : ℝ)) - 1) - ((k : ℝ) + 1) / 2⌉₊
    3 * (n + k).choose k < (n + d + k).choose k ∧
      (n + d + k).choose k < 5 * (n + k).choose k

/-- Find a length and gap for which adding the length to the upper start produces
at least as many base-p carries as adding it to the lower start, at each relevant prime. -/
def H2 : Prop :=
  ∃ k d : ℕ, 5 ≤ k ∧ k ≤ d ∧
    let n := ⌈(d : ℝ) / ((4 : ℝ) ^ (1 / (k : ℝ)) - 1) - ((k : ℝ) + 1) / 2⌉₊
    ∀ p ≤ n + k, p.Prime →
      ((Finset.Ico 1 (Nat.log p (n + k) + 1)).filter
        (fun j => p ^ j ≤ k % p ^ j + n % p ^ j)).card ≤
      ((Finset.Ico 1 (Nat.log p (n + d + k) + 1)).filter
        (fun j => p ^ j ≤ k % p ^ j + (n + d) % p ^ j)).card

theorem main : H1 → H2 → type_of% @Erdos686.erdos_686.variants.four := by
  intro hbounds ⟨k, d, hk, hd, hc⟩
  let n := ⌈(d : ℝ) / ((4 : ℝ) ^ (1 / (k : ℝ)) - 1) - ((k : ℝ) + 1) / 2⌉₊
  obtain ⟨hl, hu⟩ := hbounds k d hk hd
  change 3 * (n+k).choose k < (n+d+k).choose k at hl
  change (n+d+k).choose k < 5 * (n+k).choose k at hu
  have hA : 0 < (n+k).choose k := Nat.choose_pos (by omega)
  have hB : 0 < (n+d+k).choose k := Nat.choose_pos (by omega)
  have hdiv : (n+k).choose k ∣ (n+d+k).choose k := by
    apply (Nat.factorization_le_iff_dvd hA.ne' hB.ne').mp
    intro p
    by_cases hp : p.Prime
    · by_cases hle : p ≤ n + k
      · rw [Nat.factorization_choose' hp (Nat.lt_succ_self _),
            Nat.factorization_choose' hp (Nat.lt_succ_self _)]
        exact hc p hle hp
      · rw [Nat.factorization_choose_eq_zero_of_lt (by omega : n+k < p)]
        exact Nat.zero_le _
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨q, hq⟩ := hdiv
  rw [hq, Nat.mul_comm _ q] at hl hu
  have h4 : q = 4 := by
    have := (Nat.mul_lt_mul_right hA).mp hl
    have := (Nat.mul_lt_mul_right hA).mp hu
    omega
  refine ⟨k, by omega, n, n+d, by omega, ?_⟩
  rw [block_choose, block_choose, eq_div_iff (by positivity)]
  exact_mod_cast (show 4 * (k.factorial * (n+k).choose k) =
      k.factorial * (n+d+k).choose k by rw [hq, h4]; ring)

end OMA.R_Erdos686_erdos_686_variants_four_R2
