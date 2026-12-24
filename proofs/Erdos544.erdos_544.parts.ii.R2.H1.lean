import OMAReductions.R_Erdos544_erdos_544_parts_ii_R2
import Mathlib

-- Step Erdos544.erdos_544.parts.ii.R2.H1: the little-o bridge from integer bounds.

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_ii_R2.H1 := by
  unfold OMA.R_Erdos544_erdos_544_parts_ii_R2.H1
  intro h
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N, hN⟩ := h (⌈1 / c⌉₊ + 1)
  rw [Filter.eventually_atTop]
  refine ⟨N, fun k hk => ?_⟩
  have h1 := hN k hk
  set M : ℕ := ⌈1 / c⌉₊ + 1 with hM
  set d : ℤ := (SimpleGraph.classicalRamsey 3 (k + 1) : ℤ) - (SimpleGraph.classicalRamsey 3 k : ℤ)
    with hd
  have h2 : ((M : ℤ) : ℝ) * ((|d| : ℤ) : ℝ) ≤ ((k : ℤ) : ℝ) := by exact_mod_cast h1
  have hdR : ((d : ℤ) : ℝ) = (SimpleGraph.classicalRamsey 3 (k + 1) : ℝ)
      - (SimpleGraph.classicalRamsey 3 k : ℝ) := by rw [hd]; push_cast; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← hdR, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  push_cast at h2
  have hMc : 1 ≤ c * M := by
    have h3 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
    have h4 : (M : ℝ) = (⌈1 / c⌉₊ : ℝ) + 1 := by rw [hM]; push_cast; ring
    have h5 : 1 / c * c = 1 := by field_simp
    nlinarith
  have habs : (0 : ℝ) ≤ |(d : ℝ)| := abs_nonneg _
  nlinarith
