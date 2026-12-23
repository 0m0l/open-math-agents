import OMAReductions.R_mo_338377_R1

-- Reduction mo-338377.R1.H2.R1 of step mo-338377.R1.H2
-- Credit: @EN1AK

namespace OMA.R_mo_338377_R1_H2_R1

open Filter Topology

def H1 : Prop :=
  Tendsto (fun i : ℕ => (((i + 1 : ℕ) : ℝ) / Nat.nth Nat.Prime i)) atTop (𝓝 0)

def H2 : Prop :=
  ∃ q : ℝ, Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m,
    (((2 * k + 1 : ℕ) : ℝ) / Nat.nth Nat.Prime (2 * k) -
      ((2 * k + 2 : ℕ) : ℝ) / Nat.nth Nat.Prime (2 * k + 1))) atTop (𝓝 q)

lemma paired_even_sum (a : ℕ → ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range (2 * m), (-1 : ℝ) ^ i * a i) =
      ∑ k ∈ Finset.range m, (a (2 * k) - a (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp only [pow_succ, pow_mul]
      norm_num
      ring

lemma alternating_converges_of_pair (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    (q : ℝ) (hq : Tendsto (fun m : ℕ =>
      ∑ k ∈ Finset.range m, (a (2 * k) - a (2 * k + 1))) atTop (𝓝 q)) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * a i) atTop (𝓝 q) := by
  let S : ℕ → ℝ := fun n => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * a i
  have heven : Tendsto (fun m => S (2 * m)) atTop (𝓝 q) := by
    apply hq.congr'
    filter_upwards [] with m
    exact (paired_even_sum a m).symm
  have htwo : Tendsto (fun m : ℕ => 2 * m) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have hodd : Tendsto (fun m => S (2 * m + 1)) atTop (𝓝 q) := by
    have h := heven.add (ha.comp htwo)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [] with m
    simp only [S, Finset.sum_range_succ, pow_succ, pow_mul]
    norm_num
  change Tendsto S atTop (𝓝 q)
  rw [Metric.tendsto_atTop] at heven hodd ⊢
  intro ε hε
  obtain ⟨Ne, hNe⟩ := heven ε hε
  obtain ⟨No, hNo⟩ := hodd ε hε
  refine ⟨max (2 * Ne) (2 * No + 1), fun n hn => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rcases hm with rfl | rfl
  · exact hNe m (by omega)
  · exact hNo m (by omega)

theorem main : H1 → H2 → OMA.R_mo_338377_R1.H2 := by
  intro ha ⟨q, hq⟩
  refine ⟨q, alternating_converges_of_pair _ ha q ?_⟩
  apply hq.congr'
  filter_upwards [] with m
  apply Finset.sum_congr rfl
  intro k hk
  push_cast
  ring

end OMA.R_mo_338377_R1_H2_R1
