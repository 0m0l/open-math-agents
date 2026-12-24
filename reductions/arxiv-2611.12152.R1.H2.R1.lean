import OMAReductions.R_arxiv_2611_12152_R1

-- Reduction arxiv-2611.12152.R1.H2.R1 of step arxiv-2611.12152.R1.H2
-- Credit: @AB6162
-- Split of Sheth--Voo Conjecture 1.5 (at most one turn) by conductor:
--   H1: conductors > 97 (the range where Sheth--Voo report no turning point numerically);
--   H2: conductors <= 97 (a finite range, where turning points do occur).
-- The main implication is a case split and is unconditional.

namespace OMA.R_arxiv_2611_12152_R1_H2_R1

open Complex Real Set Filter Topology MeasureTheory Finset Asymptotics
open scoped Real

/-- Conductor above 97: the large-conductor part of the one-turn claim. -/
def H1 : Prop :=
  ∀ (N : ℕ) (hN : NeZero N),
    letI := hN
    ∀ χ : DirichletCharacter ℂ N,
      χ.IsPrimitive → χ ≠ 1 → χ * χ = 1 → χ.Even →
      97 < N →
      ¬ (∀ t : ℝ, 1 ≤ t →
        0 < ∑' m : ℕ, (χ (m + 1 : ℕ)).re *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) →
      ∀ i j : ℕ, i < j →
        (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * i) * t ^ (-(3 / 4 : ℝ))) <
        (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * (i + 1)) * t ^ (-(3 / 4 : ℝ))) →
        (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * j) * t ^ (-(3 / 4 : ℝ))) ≤
        (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * (j + 1)) * t ^ (-(3 / 4 : ℝ)))

/-- Conductor at most 97: the finite-range part of the one-turn claim. -/
def H2 : Prop :=
  ∀ (N : ℕ) (hN : NeZero N),
    letI := hN
    ∀ χ : DirichletCharacter ℂ N,
      χ.IsPrimitive → χ ≠ 1 → χ * χ = 1 → χ.Even →
      N ≤ 97 →
      ¬ (∀ t : ℝ, 1 ≤ t →
        0 < ∑' m : ℕ, (χ (m + 1 : ℕ)).re *
          Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) →
      ∀ i j : ℕ, i < j →
        (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * i) * t ^ (-(3 / 4 : ℝ))) <
        (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * (i + 1)) * t ^ (-(3 / 4 : ℝ))) →
        (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * j) * t ^ (-(3 / 4 : ℝ))) ≤
        (∫ t : ℝ in Set.Ioi (1 : ℝ),
          (∑' m : ℕ, (χ (m + 1 : ℕ)).re *
            Real.exp (-Real.pi * t * ((m + 1 : ℝ) ^ 2) / (N : ℝ))) *
          (Real.log t / 2) ^ (2 * (j + 1)) * t ^ (-(3 / 4 : ℝ)))

theorem main : H1 → H2 → OMA.R_arxiv_2611_12152_R1.H2 := by
  intro h1 h2 N hN χ hprim hne hsq hev hnot i j hij hlt
  by_cases hN97 : 97 < N
  · exact h1 N hN χ hprim hne hsq hev hN97 hnot i j hij hlt
  · exact h2 N hN χ hprim hne hsq hev (by omega) hnot i j hij hlt

end OMA.R_arxiv_2611_12152_R1_H2_R1
