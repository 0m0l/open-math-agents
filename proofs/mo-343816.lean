import OMAStatements.S_mo_343816
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.Real.Lemmas

open OMA.S_mo_343816

private lemma cauchy_schwarz_2d (x₁ y₁ x₂ y₂ : ℝ) :
    x₁ * x₂ + y₁ * y₂ ≤ Real.sqrt (x₁ ^ 2 + y₁ ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
  have hsq : (x₁ * x₂ + y₁ * y₂) ^ 2 ≤ (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by
    nlinarith [sq_nonneg (x₁ * y₂ - y₁ * x₂)]
  have hr : 0 ≤ Real.sqrt (x₁ ^ 2 + y₁ ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by positivity
  have hr2 : (Real.sqrt (x₁ ^ 2 + y₁ ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2)) ^ 2 =
      (x₁ ^ 2 + y₁ ^ 2) * (x₂ ^ 2 + y₂ ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith

private lemma sqrt_convex_2d {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x₁ y₁ x₂ y₂ : ℝ) :
    Real.sqrt ((a * x₁ + b * x₂) ^ 2 + (a * y₁ + b * y₂) ^ 2) ≤
      a * Real.sqrt (x₁ ^ 2 + y₁ ^ 2) + b * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
  have hr : 0 ≤ a * Real.sqrt (x₁ ^ 2 + y₁ ^ 2) + b * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) := by
    positivity
  rw [Real.sqrt_le_left hr]
  have hcs := cauchy_schwarz_2d x₁ y₁ x₂ y₂
  have h1 : Real.sqrt (x₁ ^ 2 + y₁ ^ 2) ^ 2 = x₁ ^ 2 + y₁ ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : Real.sqrt (x₂ ^ 2 + y₂ ^ 2) ^ 2 = x₂ ^ 2 + y₂ ^ 2 := Real.sq_sqrt (by positivity)
  have h1a : a ^ 2 * Real.sqrt (x₁ ^ 2 + y₁ ^ 2) ^ 2 = a ^ 2 * (x₁ ^ 2 + y₁ ^ 2) := by rw [h1]
  have h2b : b ^ 2 * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) ^ 2 = b ^ 2 * (x₂ ^ 2 + y₂ ^ 2) := by rw [h2]
  have hcross : 2 * a * b * (x₁ * x₂ + y₁ * y₂) ≤
      2 * a * b * (Real.sqrt (x₁ ^ 2 + y₁ ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2)) :=
    mul_le_mul_of_nonneg_left hcs (by positivity)
  linarith [show (a * Real.sqrt (x₁ ^ 2 + y₁ ^ 2) + b * Real.sqrt (x₂ ^ 2 + y₂ ^ 2)) ^ 2 =
      a ^ 2 * Real.sqrt (x₁ ^ 2 + y₁ ^ 2) ^ 2 +
      2 * a * b * (Real.sqrt (x₁ ^ 2 + y₁ ^ 2) * Real.sqrt (x₂ ^ 2 + y₂ ^ 2)) +
      b ^ 2 * Real.sqrt (x₂ ^ 2 + y₂ ^ 2) ^ 2 by ring,
    show (a * x₁ + b * x₂) ^ 2 + (a * y₁ + b * y₂) ^ 2 =
      a ^ 2 * (x₁ ^ 2 + y₁ ^ 2) + 2 * a * b * (x₁ * x₂ + y₁ * y₂) +
      b ^ 2 * (x₂ ^ 2 + y₂ ^ 2) by ring]

theorem OMA.solution : type_of% @OMA.S_mo_343816.main := by
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨(0, 0, 0), by simp [solidCone]⟩
  · intro p hp q hq a b ha hb hab
    rcases hp with ⟨hp1, hp2⟩
    rcases hq with ⟨hq1, hq2⟩
    refine ⟨?_, ?_⟩
    · show 0 ≤ a * p.2.2 + b * q.2.2
      positivity
    · show a * p.2.2 + b * q.2.2 ≤
        1 - Real.sqrt ((a * p.1 + b * q.1) ^ 2 + (a * p.2.1 + b * q.2.1) ^ 2)
      have htri := sqrt_convex_2d ha hb p.1 p.2.1 q.1 q.2.1
      nlinarith
  · have hclosed : IsClosed solidCone := by
      have hc1 : IsClosed {p : ℝ × ℝ × ℝ | 0 ≤ p.2.2} :=
        isClosed_le continuous_const (continuous_snd.comp continuous_snd)
      have hc2 : IsClosed {p : ℝ × ℝ × ℝ | p.2.2 ≤ 1 - Real.sqrt (p.1 ^ 2 + p.2.1 ^ 2)} :=
        isClosed_le (continuous_snd.comp continuous_snd)
          (continuous_const.sub
            (Real.continuous_sqrt.comp
              ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2))))
      exact hc1.inter hc2
    have hbox : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    refine hbox.of_isClosed_subset hclosed ?_
    rintro ⟨x, y, z⟩ ⟨hz0, hz1⟩
    have hsq : Real.sqrt (x ^ 2 + y ^ 2) ≤ 1 := by linarith
    have hxy : x ^ 2 + y ^ 2 ≤ 1 := by
      have := (Real.sqrt_le_one).mp hsq
      exact this
    have hz_le : z ≤ 1 := by
      have : 0 ≤ Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_nonneg _
      linarith
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ⟨hz0, hz_le⟩⟩
