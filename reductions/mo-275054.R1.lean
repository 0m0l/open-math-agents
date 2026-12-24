import OMAStatements.S_mo_275054

/-! Credit: @bigdegenenergy.

The three cases are prime-power groups, other nilpotent groups, and non-nilpotent
groups. The first case has a uniform logarithmic bound, independent of the prime.
-/

namespace OMA.R_mo_275054_R1

open OMA.S_mo_275054
open Filter
open scoped Topology

/-- Uniform vanishing for finite `p`-groups, with the prime allowed to vary. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 8 < n →
    ∀ (G : Type) [Group G] [Fintype G] (p : ℕ), p.Prime → IsPGroup p G →
      ElementOrderSpectrumWithin G n → elementOrderDensity G n < ε

/-- The nilpotent case after excluding all prime-power groups. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 8 < n →
    ∀ (G : Type) [Group G] [Fintype G], Group.IsNilpotent G →
      (∀ p : ℕ, p.Prime → ¬ IsPGroup p G) →
      ElementOrderSpectrumWithin G n → elementOrderDensity G n < ε

/-- The non-nilpotent case. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 8 < n →
    ∀ (G : Type) [Group G] [Fintype G], ¬ Group.IsNilpotent G →
      ElementOrderSpectrumWithin G n → elementOrderDensity G n < ε

lemma pGroup_card_le (G : Type) [Group G] [Fintype G] {p n : ℕ}
    (hp : p.Prime) (hG : IsPGroup p G) (hn : ElementOrderSpectrumWithin G n) :
    (elementOrderSpectrum G).card ≤ Nat.log 2 n + 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hsub : elementOrderSpectrum G ⊆
      (Finset.range (Nat.log 2 n + 1)).image (fun k => p ^ k) := by
    intro d hd
    rw [elementOrderSpectrum] at hd
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨k, hk⟩ := hG.exists_orderOf_eq_pow g
    have hpow : p ^ k ≤ n := hk ▸ (Finset.mem_Icc.mp (hn g)).2
    have hk' : k ≤ Nat.log 2 n :=
      Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le k).trans hpow)
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk'), hk.symm⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq (Finset.card_range _))

/-- The prime-power case follows from the uniform bound `1 + Nat.log 2 n`. -/
theorem pGroup_case : H1 := by
  intro ε hε
  have hlog : Tendsto (fun x : ℝ => Real.logb 2 x / x) atTop (𝓝 0) := by
    simpa using (Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 (by norm_num))
  have hlogNat : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    hlog.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => (Real.logb 2 (n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [add_div, zero_add] using
      (hlogNat.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually_lt_const hε)
  refine ⟨N, ?_⟩
  intro n hn h8 G _ _ p hp hG hwithin
  have hcard : ((elementOrderSpectrum G).card : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
    exact_mod_cast pGroup_card_le G hp hG hwithin
  have hbound : ((elementOrderSpectrum G).card : ℝ) ≤ Real.logb 2 (n : ℝ) + 1 :=
    hcard.trans (add_le_add (Real.natLog_le_logb n 2) (le_refl (1 : ℝ)))
  exact (div_le_div_of_nonneg_right hbound (Nat.cast_nonneg n)).trans_lt (hN n hn)

/-- The maximum of the three thresholds works for every admissible group. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_275054.main := by
  intro h1 h2 h3 ε hε
  obtain ⟨N₁, hN₁⟩ := h1 ε hε
  obtain ⟨N₂, hN₂⟩ := h2 ε hε
  obtain ⟨N₃, hN₃⟩ := h3 ε hε
  refine ⟨max N₁ (max N₂ N₃), ?_⟩
  intro n hn h8 G _ _ hG
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂₃ : max N₂ N₃ ≤ n := (le_max_right _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_left _ _).trans hn₂₃
  have hn₃ : N₃ ≤ n := (le_max_right _ _).trans hn₂₃
  classical
  by_cases hp : ∃ p : ℕ, p.Prime ∧ IsPGroup p G
  · obtain ⟨p, hprime, hpG⟩ := hp
    exact hN₁ n hn₁ h8 G p hprime hpG hG
  · by_cases hnil : Group.IsNilpotent G
    · exact hN₂ n hn₂ h8 G hnil (fun p hprime hpG => hp ⟨p, hprime, hpG⟩) hG
    · exact hN₃ n hn₃ h8 G hnil hG

end OMA.R_mo_275054_R1
