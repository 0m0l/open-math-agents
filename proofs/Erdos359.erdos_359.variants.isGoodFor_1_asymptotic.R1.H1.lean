import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1
import Mathlib

/-! `IsGoodFor A 1` unfolds to the explicit greedy conditions of the hypothesis. Then
`|A_k L - g| M ≤ g` (with `L = log log k > 0`, `g = k log k`) gives
`|A_k - g / L| ≤ (1/M) g / L`, and `M ≥ 1/c` gives the little-o bound. -/

namespace Erdos359Bridge

lemma key (f L g M c : ℝ) (hL : 0 < L) (hg : 0 ≤ g) (hc : 0 < c) (hMc : 1 ≤ c * M)
    (h : |f * L - g| * M ≤ g) : |f - g / L| ≤ c * |g / L| := by
  have e : f - g / L = (f * L - g) / L := by field_simp
  rw [e, abs_div, abs_of_pos hL, abs_div, abs_of_nonneg hg, abs_of_pos hL, div_le_iff₀ hL]
  have e2 : c * (g / L) * L = c * g := by field_simp
  rw [e2]
  have h1 : 0 ≤ |f * L - g| := abs_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hMc h1, mul_le_mul_of_nonneg_left h hc.le]

end Erdos359Bridge

theorem OMA.solution : OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1.H1 := by
  intro h A hA
  obtain ⟨h0, hmono, hleast⟩ := hA
  have hcond : ∀ j : ℕ, (∀ a b : ℕ, a ≤ b → b ≤ j → A (j + 1) ≠ ∑ i ∈ Finset.Icc a b, A i) ∧
      ∀ m : ℕ, A j < m → m < A (j + 1) →
        ∃ a b : ℕ, a ≤ b ∧ b ≤ j ∧ m = ∑ i ∈ Finset.Icc a b, A i := by
    intro j
    obtain ⟨hmem, hlb⟩ := hleast j
    refine ⟨fun a b hab hbj => hmem.2 a b (fun x hx => ?_), fun m hm1 hm2 => ?_⟩
    · rw [Finset.mem_Icc] at hx
      rw [Finset.mem_Iic]
      omega
    · by_contra hne
      push_neg at hne
      have hin : m ∈ {m : ℕ | A j < m ∧ ∀ a b, Finset.Icc a b ⊆ Finset.Iic j →
          m ≠ ∑ i ∈ Finset.Icc a b, A i} := by
        refine ⟨hm1, fun a b hsub => ?_⟩
        by_cases hab : a ≤ b
        · have hb := hsub (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)
          rw [Finset.mem_Iic] at hb
          exact hne a b hab hb
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
          omega
      exact absurd (hlb hin) (not_le.mpr hm2)
  have hb := h A h0 hmono hcond
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨K0, hK⟩ := hb (⌈1 / c⌉₊ + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨max K0 16, fun k hk => ?_⟩
  have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast le_of_max_le_right hk
  have he : Real.exp 1 < k := by have := Real.exp_one_lt_d9; linarith
  have hlog : 1 < Real.log k := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he
  have hL : 0 < Real.log (Real.log k) := Real.log_pos hlog
  have hg : 0 ≤ (k : ℝ) * Real.log k := by positivity
  have hMc : 1 ≤ c * (((⌈1 / c⌉₊ + 1 : ℕ)) : ℝ) := by
    have h1 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hc] at h1
    push_cast
    nlinarith
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  exact Erdos359Bridge.key _ _ _ _ c hL hg hc hMc (hK k (le_of_max_le_left hk))
