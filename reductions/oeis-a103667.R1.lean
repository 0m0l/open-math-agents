import OMAStatements.S_oeis_a103667

namespace OMA.R_oeis_a103667_R1

open Filter Topology

def H1 : Prop :=
  ∀ k : ℕ, ∃ N0 : ℕ, ∀ M N : ℕ, N0 ≤ M → N0 ≤ N →
    |(OMA.S_oeis_a103667.countGood M : ℝ) / (OMA.S_oeis_a103667.primePi M : ℝ) -
      (OMA.S_oeis_a103667.countGood N : ℝ) / (OMA.S_oeis_a103667.primePi N : ℝ)| ≤
      1 / ((k + 1 : ℕ) : ℝ)

def H2 : Prop :=
  ∃ m N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    OMA.S_oeis_a103667.primePi N ≤ (m + 1) * OMA.S_oeis_a103667.countGood N

section Helpers

private theorem primePi_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < OMA.S_oeis_a103667.primePi N := by
  unfold OMA.S_oeis_a103667.primePi
  exact Finset.card_pos.mpr ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hN⟩, Nat.prime_two⟩⟩

private theorem countGood_le_primePi (N : ℕ) :
    OMA.S_oeis_a103667.countGood N ≤ OMA.S_oeis_a103667.primePi N := by
  unfold OMA.S_oeis_a103667.countGood OMA.S_oeis_a103667.primePi
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1⟩

private theorem lpf_six : OMA.S_oeis_a103667.lpf 6 = 3 := by
  unfold OMA.S_oeis_a103667.lpf
  apply le_antisymm
  · apply Finset.sup_le
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    have := Nat.le_of_dvd (by norm_num) hq.2.1
    interval_cases q <;> first | (dsimp; omega) | (norm_num at hq)
  · apply Finset.le_sup (f := id)
    rw [Nat.mem_primeFactors]
    exact ⟨by decide, by norm_num, by norm_num⟩

private theorem lpf_eight : OMA.S_oeis_a103667.lpf 8 = 2 := by
  unfold OMA.S_oeis_a103667.lpf
  apply le_antisymm
  · apply Finset.sup_le
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    have h8 : 8 = 2 ^ 3 := by norm_num
    have hdiv : q ∣ 2 ^ 3 := h8 ▸ hq.2.1
    exact Nat.le_of_dvd (by norm_num) (hq.1.dvd_of_dvd_pow hdiv)
  · apply Finset.le_sup (f := id)
    rw [Nat.mem_primeFactors]
    exact ⟨Nat.prime_two, by norm_num, by norm_num⟩

private theorem countGood_pos {N : ℕ} (hN : 7 ≤ N) :
    0 < OMA.S_oeis_a103667.countGood N := by
  unfold OMA.S_oeis_a103667.countGood
  refine Finset.card_pos.mpr ⟨7, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hN⟩, ?_⟩⟩
  refine ⟨by decide, ?_⟩
  rw [show 7 + 1 = 8 by omega, show 7 - 1 = 6 by omega, lpf_eight, lpf_six]
  omega

end Helpers

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a103667.main := by
  intro h1 h2
  let f : ℕ → ℝ := fun N => (OMA.S_oeis_a103667.countGood N : ℝ) / (OMA.S_oeis_a103667.primePi N : ℝ)
  have hcauchy : CauchySeq f := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hk_lt : 1 / ((k + 1 : ℕ) : ℝ) < ε := by
      have hk1 : 1 / ε < ((k + 1 : ℕ) : ℝ) := by
        push_cast
        linarith
      have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [div_lt_iff₀ hpos]
      have := (div_lt_iff₀ hε).mp hk1
      linarith
    rcases h1 k with ⟨N0, hN0⟩
    refine ⟨N0, fun M hM N hN => ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hN0 M N hM hN) hk_lt
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete hcauchy
  rcases h2 with ⟨m, N0, hN0⟩
  have hlb : ∀ᶠ N : ℕ in atTop, 1 / ((m + 1 : ℕ) : ℝ) ≤ f N := by
    filter_upwards [eventually_ge_atTop (max N0 2)] with N hN
    have hNN0 : N0 ≤ N := le_trans (le_max_left N0 2) hN
    have hN2 : 2 ≤ N := le_trans (le_max_right N0 2) hN
    have hpi_pos : (0 : ℝ) < (OMA.S_oeis_a103667.primePi N : ℝ) := by
      exact_mod_cast primePi_pos hN2
    have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hnatR : (OMA.S_oeis_a103667.primePi N : ℝ) ≤
        ((m + 1 : ℕ) : ℝ) * (OMA.S_oeis_a103667.countGood N : ℝ) := by
      exact_mod_cast hN0 N hNN0
    dsimp [f]
    rw [div_le_div_iff₀ hm_pos hpi_pos]
    linarith
  have hd_ge : 1 / ((m + 1 : ℕ) : ℝ) ≤ d :=
    ge_of_tendsto hd hlb
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd_ge
  exact ⟨d, hd_pos, hd⟩

end OMA.R_oeis_a103667_R1
