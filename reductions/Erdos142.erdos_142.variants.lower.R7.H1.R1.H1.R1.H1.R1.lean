import OMAReductions.R_Erdos142_erdos_142_variants_lower_R7_H1_R1_H1_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R1_H1_R1_H1_R1

open Erdos142 Filter Real

/-- A single interval of controlled length has sufficiently small extremal density. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ D : ℕ, ∀ᶠ t : ℝ in atTop, ∃ m : ℕ,
    0 < m ∧ (m : ℝ) ≤ exp (t ^ D) ∧
    2 * (r k m : ℝ) * exp t ≤ m

/-- Partitioning into intervals of length m costs at most a factor of two
in density, including the final incomplete interval. -/
def H2 : Prop :=
  ∀ k m N : ℕ, 3 ≤ k → 0 < m → m ≤ N →
    r k N * m ≤ 2 * r k m * N

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R1_H1_R1.H1 := by
  intro hscale hblocks k hk
  obtain ⟨D, hD⟩ := hscale k hk
  refine ⟨D, ?_⟩
  filter_upwards [hD] with t ht
  obtain ⟨m, hm, hsize, hdensity⟩ := ht
  intro N hN
  have hle : m ≤ N := by exact_mod_cast hsize.trans hN
  have htransfer : (r k N : ℝ) * m ≤ 2 * (r k m : ℝ) * N := by
    exact_mod_cast hblocks k m N hk hm hle
  have hpos : (0 : ℝ) < m := by exact_mod_cast hm
  apply (le_of_mul_le_mul_right · hpos)
  calc
    (r k N : ℝ) * exp t * m = ((r k N : ℝ) * m) * exp t := by ring
    _ ≤ (2 * (r k m : ℝ) * N) * exp t :=
      mul_le_mul_of_nonneg_right htransfer (exp_pos t).le
    _ = (2 * (r k m : ℝ) * exp t) * N := by ring
    _ ≤ (m : ℝ) * N := mul_le_mul_of_nonneg_right hdensity (Nat.cast_nonneg N)
    _ = (N : ℝ) * m := mul_comm _ _

end OMA.R_Erdos142_erdos_142_variants_lower_R7_H1_R1_H1_R1_H1_R1
