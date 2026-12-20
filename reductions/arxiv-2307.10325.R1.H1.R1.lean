import OMAReductions.R_arxiv_2307_10325_R1

namespace OMA.R_arxiv_2307_10325_R1_H1_R1

open Filter MeasureTheory OMA.S_arxiv_2307_10325
open scoped Topology

/-- All samples give a common real limit. Positivity is a separate estimate. -/
def H1 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p →
    (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d) →
    ∃ c : ℝ,
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
        BrownianSample P W Y (ballInitial d) →
        Tendsto (fun n : ℕ =>
          (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
            (ballOccupation W Y n ω) ∂P) /
            (((n : ℝ) / ballCapacity d) ^ exponent d p * (volume (unitBall d)).toReal))
          atTop (𝓝 c)

/-- A positive cost per unit of expected occupation, at the Brownian length scale. -/
def H2 : Prop :=
  ∀ (d : ℕ) (p : ℝ), 0 < p →
    (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d) →
    ∃ k : ℝ, 0 < k ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
        BrownianSample P W Y (ballInitial d) →
        ∀ᶠ n : ℕ in atTop,
          k * ((∫ ω, (ballOccupation W Y n ω (unitBall d)).toReal ∂P) / (n : ℝ)) ≤
          (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
            (ballOccupation W Y n ω) ∂P) /
            (((n : ℝ) / ballCapacity d) ^ exponent d p * (volume (unitBall d)).toReal)

/-- The mean time spent inside the ball per path is a fixed positive number. -/
def H3 : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∃ a : ℝ, 0 < a ∧
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Motion d Ω) (Y : ℕ → Ω → Vec d),
      BrownianSample P W Y (ballInitial d) →
      ∀ n : ℕ, (∫ ω, (ballOccupation W Y n ω (unitBall d)).toReal ∂P) = n * a

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2307_10325_R1.H1 := by
  intro limit lower mass d p hp hd
  have hd3 : 3 ≤ d := by
    rcases hd with ⟨h, _⟩ | h
    · omega
    · exact le_trans (by decide : 3 ≤ 5) h
  obtain ⟨c, hc⟩ := limit d p hp hd
  obtain ⟨k, hk, hl⟩ := lower d p hp hd
  obtain ⟨a, ha, hm⟩ := mass d hd3
  -- In the absence of a sample the universal conclusion is vacuous.
  by_cases h : k * a ≤ c
  · exact ⟨c, (mul_pos hk ha).trans_le h, hc⟩
  refine ⟨k * a, mul_pos hk ha, ?_⟩
  intro Ω _ P _ W Y hs
  refine (h (ge_of_tendsto (hc Ω P W Y hs) ?_)).elim
  filter_upwards [hl Ω P W Y hs, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
  rw [hm Ω P W Y hs n, mul_div_cancel_left₀ _ hne] at hn
  exact hn

end OMA.R_arxiv_2307_10325_R1_H1_R1
