import OMAReductions.R_opg_the_crossing_number_of_the_hypercube_R1_H2_R1
import Mathlib

/-! From `5 k 4^d ≤ 32 (k cr + 4^d)` for every `k ≥ 1` to `(5/32 - ε) 4^d ≤ cr` eventually:
take `k ≥ 1/ε`. -/

namespace HypercubeBridge

lemma key (k X C ε : ℝ) (hk : 0 < k) (hkε : 1 ≤ k * ε) (hX : 0 ≤ X)
    (h : 5 * k * X ≤ 32 * (k * C + X)) : (5 / 32 - ε) * X ≤ C := by
  have h1 : X ≤ k * ε * X := by nlinarith
  have h2 : 32 * k * ((5 / 32 - ε) * X) ≤ 32 * k * C := by nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)

end HypercubeBridge

open OMA.S_opg_the_crossing_number_of_the_hypercube in
theorem OMA.solution : OMA.R_opg_the_crossing_number_of_the_hypercube_R1_H2_R1.H1 := by
  intro h ε hε
  have hk1 : 1 ≤ max 1 ⌈1 / ε⌉₊ := le_max_left _ _
  have hkpos : (0 : ℝ) < (max 1 ⌈1 / ε⌉₊ : ℕ) := by exact_mod_cast (by omega : 0 < max 1 ⌈1 / ε⌉₊)
  have hkε : 1 ≤ ((max 1 ⌈1 / ε⌉₊ : ℕ) : ℝ) * ε := by
    have : 1 / ε ≤ ((max 1 ⌈1 / ε⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hε] at this
    linarith
  obtain ⟨D, hD⟩ := h _ hk1
  rw [Filter.eventually_atTop]
  refine ⟨D, fun d hd => ?_⟩
  have hn := hD d hd
  have hr : (5 : ℝ) * ((max 1 ⌈1 / ε⌉₊ : ℕ) : ℝ) * (4 : ℝ) ^ d ≤
      32 * (((max 1 ⌈1 / ε⌉₊ : ℕ) : ℝ) * (cr (hypercube d) : ℝ) + (4 : ℝ) ^ d) := by
    exact_mod_cast hn
  exact HypercubeBridge.key _ _ _ ε hkpos hkε (by positivity) hr
