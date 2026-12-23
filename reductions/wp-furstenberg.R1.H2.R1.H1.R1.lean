import OMAReductions.R_wp_furstenberg_R1_H2_R1

/-!
# Multiplicative Fourier-Decay Split for Furstenberg's ×2 ×3 Conjecture

Decomposes `OMA.R_wp_furstenberg_R1_H2_R1.H1` (singular atomless `(×2, ×3)`-invariant
probability measures on `Circle1 = AddCircle (1 : ℝ)` for which at least one of `mulBy 2`
or `mulBy 3` is ergodic) following Lyons's (1988) Rajchman / Fourier-decay rigidity criterion:

* `H1`: rules out all measures whose Fourier-Stieltjes coefficients decay to `0` along
  powers of `2` or powers of `3` at every nonzero frequency `n ≠ 0` (strictly subsuming
  all Rajchman measures, whose Fourier-Stieltjes coefficients vanish as `|n| → ∞`).
* `H2`: the residual non-Rajchman / persistent-Fourier-mode singular case, where some
  nonzero frequency `n ≠ 0` fails to decay to `0` along both `2 ^ k * n` and `3 ^ k * n`.
-/

namespace OMA.R_wp_furstenberg_R1_H2_R1_H1_R1

open MeasureTheory OMA.S_wp_furstenberg

/-- The multiplicative Fourier-decay (including all Rajchman measures) branch:
at every nonzero frequency `n ≠ 0`, the Fourier-Stieltjes coefficients of `μ` decay
to `0` along either `2 ^ k * n` or `3 ^ k * n`. -/
def H1 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    (Ergodic (mulBy 2) μ ∨ Ergodic (mulBy 3) μ) →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    (∀ n : ℤ, n ≠ 0 →
      Filter.Tendsto (fun k : ℕ => ∫ x : Circle1, @fourier (1 : ℝ) ((2 : ℤ) ^ k * n) x ∂μ)
          Filter.atTop (nhds 0) ∨
      Filter.Tendsto (fun k : ℕ => ∫ x : Circle1, @fourier (1 : ℝ) ((3 : ℤ) ^ k * n) x ∂μ)
          Filter.atTop (nhds 0)) →
    False

/-- The residual non-Rajchman / persistent-Fourier-mode singular branch:
some nonzero frequency `n ≠ 0` fails to decay to `0` along both `2 ^ k * n` and `3 ^ k * n`. -/
def H2 : Prop :=
  ∀ μ : Measure Circle1, IsProbabilityMeasure μ →
    MeasurePreserving (mulBy 2) μ μ → MeasurePreserving (mulBy 3) μ μ →
    (Ergodic (mulBy 2) μ ∨ Ergodic (mulBy 3) μ) →
    (∀ x : Circle1, μ {x} = 0) → μ ⟂ₘ volume →
    (∃ n : ℤ, n ≠ 0 ∧
      ¬ Filter.Tendsto (fun k : ℕ => ∫ x : Circle1, @fourier (1 : ℝ) ((2 : ℤ) ^ k * n) x ∂μ)
          Filter.atTop (nhds 0) ∧
      ¬ Filter.Tendsto (fun k : ℕ => ∫ x : Circle1, @fourier (1 : ℝ) ((3 : ℤ) ^ k * n) x ∂μ)
          Filter.atTop (nhds 0)) →
    False

theorem main : H1 → H2 → OMA.R_wp_furstenberg_R1_H2_R1.H1 := by
  intro h1 h2 μ hμ h₂ h₃ herg hatom hsing
  classical
  by_cases hdec :
      ∀ n : ℤ, n ≠ 0 →
        Filter.Tendsto (fun k : ℕ => ∫ x : Circle1, @fourier (1 : ℝ) ((2 : ℤ) ^ k * n) x ∂μ)
            Filter.atTop (nhds 0) ∨
        Filter.Tendsto (fun k : ℕ => ∫ x : Circle1, @fourier (1 : ℝ) ((3 : ℤ) ^ k * n) x ∂μ)
            Filter.atTop (nhds 0)
  · exact h1 μ hμ h₂ h₃ herg hatom hsing hdec
  · obtain ⟨n, hn⟩ := not_forall.mp hdec
    obtain ⟨hn0, hndec⟩ := Classical.not_imp.mp hn
    obtain ⟨hn2, hn3⟩ := not_or.mp hndec
    exact h2 μ hμ h₂ h₃ herg hatom hsing ⟨n, hn0, hn2, hn3⟩

end OMA.R_wp_furstenberg_R1_H2_R1_H1_R1
