import OMAReductions.R_Erdos28_erdos_28_R2

open AdditiveCombinatorics Finset
open scoped Classical
namespace OMA.R_Erdos28_erdos_28_R2_H1_R2
open OMA.R_Erdos28_erdos_28_R2

/-- Twice the odd mass is bounded by the total pair count. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (N : ℕ), S ⊆ Finset.Iic N →
    2 * (∑ n ∈ range (N + 1), if Odd n then sumRep (S : Set ℕ) n else 0) ≤ S.card ^ 2

theorem odd_mass : OMA.R_Erdos28_erdos_28_R2_H1_R2.H1 := by
  intro S N hs
  let r := fun n => sumRep (S : Set ℕ) n
  suffices 2 * (∑ n ∈ range (2*N + 1), if Odd n then r n else 0) ≤ S.card ^ 2 from
    le_trans (Nat.mul_le_mul_left 2 (sum_le_sum_of_subset (range_mono (by omega)))) this
  have hp := poly_sq_real_coeff S N hs 1
  simp only [one_pow, mul_one, sum_const, nsmul_eq_mul] at hp
  have hm := poly_sq_real_coeff S N hs (-1)
  have he : (∑ n ∈ range (2*N+1), (r n : ℝ) * (-1 : ℝ)^n) =
      (∑ n ∈ range (2*N+1), (r n : ℝ)) -
      2 * (∑ n ∈ range (2*N+1), if Odd n then (r n : ℝ) else 0) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    by_cases h : Odd n
    · rw [h.neg_one_pow, if_pos h]; ring
    · rw [(Nat.not_odd_iff_even.mp h).neg_one_pow, if_neg h]; ring
  rw [← hm, ← hp] at he
  have hb : 2 * (∑ n ∈ range (2*N+1), if Odd n then (r n : ℝ) else 0) ≤
      (S.card : ℝ)^2 := by nlinarith [sq_nonneg (∑ a ∈ S, (-1 : ℝ)^a)]
  exact_mod_cast hb

/-- In a bounded exact basis, eventually the odd sums with at least three
unordered representations outnumber or match those with just one,
counting each representation beyond the second as one unit. -/
def H2 : Prop :=
  ∀ (B : Set ℕ) (M : ℕ), (∀ n, 1 ≤ sumRep B n ∧ sumRep B n ≤ M) →
    ∃ K : ℕ, ∀ N ≥ K,
      (∑ n ∈ range (N+1), if Odd n ∧ sumRep B n = 2 then 2 else 0) ≤
      ∑ n ∈ range (N+1), if Odd n then sumRep B n - 4 else 0

theorem main : H1 → H2 → OMA.R_Erdos28_erdos_28_R2.H1 := by
  intro mass balance B M _ _ cap _ _ _ _ thin
  obtain ⟨K, hk⟩ := balance B M cap
  obtain ⟨N, hn, ht⟩ := thin K
  specialize hk N hn
  have hc : ∀ k : ℕ, 2*k ≤ ∑ n ∈ range (k+1), if Odd n then 4 else 0 := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one => norm_num [sum_range_succ, Nat.odd_iff]
    | more k ih _ =>
      rw [sum_range_succ, sum_range_succ (n := k+1)]
      simp only [Nat.odd_iff] at *
      split_ifs <;> omega
  let S := (Iic N).filter (· ∈ B)
  have hm := mass S N (filter_subset _ _)
  have hle : (∑ n ∈ range (N+1), if Odd n then 4 else 0) +
      (∑ n ∈ range (N+1), if Odd n then sumRep B n - 4 else 0) ≤
      (∑ n ∈ range (N+1), if Odd n then sumRep (S : Set ℕ) n else 0) +
      (∑ n ∈ range (N+1), if Odd n ∧ sumRep B n = 2 then 2 else 0) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro n h
    have hl : n ≤ N := by simpa using h
    unfold S
    rw [sumRep_filter_eq hl]
    by_cases ho : Odd n
    · obtain ⟨a, ha⟩ := sumRep_even_of_not_double B n (by
        rintro ⟨b, _, hb⟩
        rw [Nat.odd_iff] at ho
        omega)
      have := (cap n).1
      simp only [ho, true_and, if_true]
      split <;> omega
    · simp [ho]
  specialize hc N
  change S.card ^ 2 < 4*N at ht
  omega

end OMA.R_Erdos28_erdos_28_R2_H1_R2
