import OMAReductions.R_OeisA2_density_one_R1_H1_R1
import Mathlib

/-!
Step OeisA2.density_one.R1.H1.R1.H1: hypothesis H1 of reduction OeisA2.density_one.R1.H1.R1.

If for every `k ≥ 1` and all large `b`, `2 * k * c b ≤ (k + 2) * b`, where `c b` counts the
`n < b` with `a n = 1`, then for every `ε > 0` the partial density of `{n | a n = 1}` is
eventually at most `1/2 + ε`.

Proof. The partial density of `{n | a n = 1}` at `b` is `c b / b`. Take `k = ⌈1/ε⌉ + 1`, so
`ε * k ≥ 1`. For `b ≥ 1` the assumption gives `c b / b ≤ 1/2 + 1/k ≤ 1/2 + ε`.
-/

namespace OMA.OeisA2DensityOneR1H1R1H1Proof

/-- The partial density of a set of naturals at `b` is its count below `b` divided by `b`. -/
theorem density_eq (p : ℕ → Prop) [DecidablePred p] (b : ℕ) :
    ({n : ℕ | p n} : Set ℕ).partialDensity Set.univ b =
      (((Finset.range b).filter p).card : ℝ) / b := by
  have h1 : ({n : ℕ | p n} ∩ Set.univ) ∩ Set.Iio b = ↑((Finset.range b).filter p) := by
    ext n
    simp [and_comm]
  have h2 : (Set.univ ∩ Set.Iio b : Set ℕ) = ↑(Finset.range b) := by
    ext n
    simp
  simp only [Set.partialDensity, h1, h2, Set.ncard_coe_finset, Finset.card_range]

/-- The choice `k = ⌈1/ε⌉ + 1` satisfies `ε * k ≥ 1`. -/
theorem one_le_mul (ε : ℝ) (hε : 0 < ε) : 1 ≤ ε * ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := by
  have hc : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ hε] at hc
  push_cast
  nlinarith

end OMA.OeisA2DensityOneR1H1R1H1Proof

theorem OMA.solution : OMA.R_OeisA2_density_one_R1_H1_R1.H1 := by
  intro h ε hε
  obtain ⟨B, hB⟩ := h (⌈1 / ε⌉₊ + 1) (by omega)
  rw [Filter.eventually_atTop]
  refine ⟨max B 1, fun b hb => ?_⟩
  have hb1 : 1 ≤ b := le_of_max_le_right hb
  have hineq := hB b (le_of_max_le_left hb)
  rw [OMA.OeisA2DensityOneR1H1R1H1Proof.density_eq (fun n => OeisA2.a n = 1) b]
  have hbpos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hkε := OMA.OeisA2DensityOneR1H1R1H1Proof.one_le_mul ε hε
  have hkpos : (0 : ℝ) < ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hreal : 2 * ((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) *
      (((Finset.range b).filter (fun n => OeisA2.a n = 1)).card : ℝ) ≤
        (((⌈1 / ε⌉₊ + 1 : ℕ) : ℝ) + 2) * b := by
    exact_mod_cast hineq
  rw [div_le_iff₀ hbpos]
  nlinarith [mul_le_mul_of_nonneg_right hkε hbpos.le]
