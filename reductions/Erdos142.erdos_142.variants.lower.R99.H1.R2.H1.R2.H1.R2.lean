import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R2

open Real

/-- The quasipolynomial progression-free bound on initial intervals. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ C c e : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < e ∧
    ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (A : Set ℕ).IsAPOfLengthFree k →
      (A.card : ℝ) ≤ C * (N : ℝ) * exp (-(c * (log N) ^ e))

/-- Stretched exponential decay in the logarithm dominates any fixed
power of the dyadic index, uniformly down to the first shell. -/
def H2 : Prop :=
  ∀ c e : ℝ, 0 < c → 0 < e → ∀ m : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ j : ℕ,
    (2 : ℝ) ^ (j + 1) * exp (-(c * (log ((2 : ℝ) ^ (j + 1))) ^ e)) ≤
      K * 2 ^ j / ((j : ℝ) + 1) ^ m

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2.H1 := by
  intro hcount hdecay k hk _
  obtain ⟨C, c, e, hC, hc, he, h⟩ := hcount k hk
  obtain ⟨K, hK, hscale⟩ := hdecay c e hc he 4
  refine ⟨C * K, mul_nonneg hC hK, ?_⟩
  intro B hB j
  let A := B.filter (fun n => 2 ^ j ≤ n ∧ n < 2 ^ (j + 1))
  have hinterval : A ⊆ Finset.Icc 1 (2 ^ (j + 1)) := by
    intro n hn
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨le_trans (by positivity : 0 < (2 : ℕ) ^ j) hlo, hhi.le⟩
  have hfree : (A : Set ℕ).IsAPOfLengthFree k := by
    intro t ht
    exact hB t (fun n hn => (Finset.mem_filter.mp (ht hn)).1)
  have hN : 2 ≤ (2 : ℕ) ^ (j + 1) := by
    rw [pow_succ]
    have := Nat.two_pow_pos j
    omega
  have hbound := h _ hN A hinterval hfree
  push_cast at hbound
  rw [mul_assoc] at hbound
  exact (hbound.trans (mul_le_mul_of_nonneg_left (hscale j) hC)).trans_eq (by ring)

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R2
