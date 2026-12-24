import OMAReductions.R_oeis_a123233_R1

-- Reduction of oeis-a123233.R1.H1
-- Credit: @cngilliland

namespace OMA.R_oeis_a123233_R1_H1_R1

open OMA.S_oeis_a123233

-- At rank m = 10^n count primes through the nearest integer to Rinv m.
-- Divide the discrepancy by sqrt ((n+1)m). This is asymptotically a constant
-- times the usual normalized prime counting error with harmonic weight 1/n.
-- The signed sum has no persistent negative bias on the logarithmic scale.
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ N : ℕ,
    -(C + ε * Real.log ((N : ℝ)+1)) ≤
    ∑ n ∈ Finset.range N,
      (((10 : ℝ)^n - (Nat.primeCounting (round (Rinv (10^n))).toNat : ℝ)) /
      Real.sqrt (((n : ℝ)+1)*10^n))

-- The unsigned sum has positive upper logarithmic growth rate.
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ B : ℝ, ∃ N : ℕ,
    B + δ * Real.log ((N : ℝ)+1) ≤
    ∑ n ∈ Finset.range N,
      |(((10 : ℝ)^n - (Nat.primeCounting (round (Rinv (10^n))).toNat : ℝ)) /
      Real.sqrt (((n : ℝ)+1)*10^n))|

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5ab779cb1581613423aabe5770e2d459418d1b8b/reductions/oeis-a247603.R1.lean#L113-L118 (via LTS Wiki)
lemma primeCounting_le_iff_lt_nth_prime (X s : ℕ) :
    Nat.primeCounting X ≤ s ↔ X < Nat.nth Nat.Prime s := by
  rw [Nat.primeCounting, Nat.primeCounting',
    Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime]
  change X + 1 ≤ Nat.nth Nat.Prime s ↔ X < Nat.nth Nat.Prime s
  omega

lemma rank_test (n : ℕ) :
    0 < (((10 : ℝ)^n - (Nat.primeCounting (round (Rinv (10^n))).toNat : ℝ)) /
      Real.sqrt (((n : ℝ)+1)*10^n)) ↔ 0 < a n := by
  have den : 0 < Real.sqrt (((n : ℝ)+1)*10^n) := by positivity
  rw [lt_div_iff₀ den, zero_mul, sub_pos]
  have pow : 0 < (10:ℕ)^n := by positivity
  have cast : ((Nat.primeCounting (round (Rinv (10^n))).toNat : ℝ) < (10:ℝ)^n) ↔
      Nat.primeCounting (round (Rinv (10^n))).toNat ≤ 10^n-1 := by
    rw [show (10:ℝ)^n = ((10^n : ℕ) : ℝ) by norm_cast, Nat.cast_lt]
    omega
  rw [cast, primeCounting_le_iff_lt_nth_prime]
  have := Nat.add_two_le_nth_prime (10^n-1)
  unfold a
  omega

-- If only finitely many terms are positive, unsigned mass plus signed
-- mass is bounded by twice the sum of the positive terms.
lemma finite_cap (f : ℕ → ℝ) (hf : Set.Finite {n | 0 < f n}) :
    ∃ K : ℝ, ∀ N : ℕ,
      (∑ n ∈ Finset.range N, |f n|) + (∑ n ∈ Finset.range N, f n) ≤ K := by
  let S := hf.toFinset
  refine ⟨∑ n ∈ S, (|f n| + f n), fun N => ?_⟩
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ n ∈ Finset.range N ∪ S, (|f n| + f n) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
      intro n _ _
      linarith [neg_le_abs (f n)]
    _ = _ := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro n _ hn
      have h : f n ≤ 0 := le_of_not_gt fun hpos => hn (hf.mem_toFinset.mpr hpos)
      rw [abs_of_nonpos h, neg_add_cancel]

theorem main : H1 → H2 → OMA.R_oeis_a123233_R1.H1 := by
  intro signed mass
  obtain ⟨δ,hd,unbd⟩ := mass
  obtain ⟨C,low⟩ := signed δ hd
  let f : ℕ → ℝ := fun n => (((10 : ℝ)^n - (Nat.primeCounting (round (Rinv (10^n))).toNat : ℝ)) /
      Real.sqrt (((n : ℝ)+1)*10^n))
  have eq : {n | 0 < f n} = {n | 0 < a n} := Set.ext fun n => rank_test n
  change Set.Infinite {n | 0 < a n}
  rw [← eq]
  intro hfin
  obtain ⟨K,cap⟩ := finite_cap f hfin
  obtain ⟨N,high⟩ := unbd (K+C+1)
  have h := cap N
  unfold f at h
  linarith [low N]

end OMA.R_oeis_a123233_R1_H1_R1
