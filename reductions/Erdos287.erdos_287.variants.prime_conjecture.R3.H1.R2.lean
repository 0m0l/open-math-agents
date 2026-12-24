import OMAReductions.R_Erdos287_erdos_287_variants_prime_conjecture_R3

namespace OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H1_R2

open scoped BigOperators

/-- Pure lower sieve weights for density 1/φ(2d). The level exponent
0.499 gives s = 2.495, leaving room for a 2 percent margin. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop, ∃ w : ℕ → ℝ,
    (∀ d ∈ ((Finset.Icc 1 N).filter fun d => d ^ 1000 ≤ N ^ 499), |w d| ≤ 1) ∧
    (∀ m : ℕ, (∑ d ∈ ((Finset.Icc 1 N).filter fun d => d ^ 1000 ≤ N ^ 499), w d * (if d ∣ m then 1 else 0)) ≤
      (if N < m.minFac ^ 5 then (1 : ℝ) else 0)) ∧
    1.02 * ((N : ℝ) / (Real.log N) ^ 2) ≤ ∑ d ∈ ((Finset.Icc 1 N).filter fun d => d ^ 1000 ≤ N ^ 499), w d * ((∑ n ∈ Finset.Icc N (2 * N), 1 / Real.log n) / (Nat.totient (2 * d) : ℝ))

/-- Mean absolute error for the residue -1 modulo 2d. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in Filter.atTop,
    (∑ d ∈ ((Finset.Icc 1 N).filter fun d => d ^ 1000 ≤ N ^ 499), |(∑ p ∈ ((Finset.Icc N (2 * N)).filter Nat.Prime), (if 2 * d ∣ p + 1 then (1 : ℝ) else 0)) - ((∑ n ∈ Finset.Icc N (2 * N), 1 / Real.log n) / (Nat.totient (2 * d) : ℝ))|) ≤
      0.02 * ((N : ℝ) / (Real.log N) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3.H1 := by
  intro hw he
  unfold H1 at hw
  unfold H2 at he
  unfold OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3.H1
  filter_upwards [hw, he, Filter.eventually_ge_atTop 3] with N hw he hN
  obtain ⟨w, hb, hs, hm⟩ := hw
  let A := fun d => ∑ p ∈ ((Finset.Icc N (2 * N)).filter Nat.Prime), (if 2 * d ∣ p + 1 then (1 : ℝ) else 0)
  have lower : ((N : ℝ) / (Real.log N) ^ 2) ≤ ∑ d ∈ ((Finset.Icc 1 N).filter fun d => d ^ 1000 ≤ N ^ 499), w d * A d := by
    have err : (∑ d ∈ ((Finset.Icc 1 N).filter fun d => d ^ 1000 ≤ N ^ 499), w d * ((∑ n ∈ Finset.Icc N (2 * N), 1 / Real.log n) / (Nat.totient (2 * d) : ℝ))) -
        (∑ d ∈ ((Finset.Icc 1 N).filter fun d => d ^ 1000 ≤ N ^ 499), w d * A d) ≤ 0.02 * ((N : ℝ) / (Real.log N) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.sum_le_sum ?_) he
      intro d hd
      rw [← mul_sub]
      apply le_trans (le_abs_self _)
      rw [abs_mul, abs_sub_comm (((∑ n ∈ Finset.Icc N (2 * N), 1 / Real.log n) / (Nat.totient (2 * d) : ℝ)))]
      exact mul_le_of_le_one_left (abs_nonneg _) (hb d hd)
    linarith
  refine lower.trans ?_
  dsimp only [A]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  let good := fun p : ℕ => N < ((p + 1) / 2).minFac ^ 5
  change _ ≤ (( (((Finset.Icc N (2 * N)).filter Nat.Prime)).filter good).card : ℝ)
  have count : (((((Finset.Icc N (2 * N)).filter Nat.Prime)).filter good).card : ℝ) =
      ∑ p ∈ ((Finset.Icc N (2 * N)).filter Nat.Prime), if good p then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [count]
  refine Finset.sum_le_sum ?_
  intro p hp
  obtain ⟨hi, hprime⟩ := Finset.mem_filter.mp hp
  have hpn := (Finset.mem_Icc.mp hi).1
  have odd := hprime.eq_two_or_odd.resolve_left (by omega)
  have eq : p + 1 = 2 * ((p + 1) / 2) := by omega
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (hs ((p + 1) / 2))
  intro d hd
  have iff : 2 * d ∣ p + 1 ↔ d ∣ (p + 1) / 2 := by
    conv => lhs; rhs; rw [eq]
    exact Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)
  simp only [iff]

end OMA.R_Erdos287_erdos_287_variants_prime_conjecture_R3_H1_R2
