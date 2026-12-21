import OMAStatements.S_arxiv_2210_13935

-- Reduction arxiv-2210.13935.R1 of Pulled, pushed or failed: the demographic impact of a gene drive can change the nature of its spatial spread
-- Credit: @dr-jun
-- Each H becomes its own step once this file is accepted. Proving both closes the problem.
--
-- H1: Universal minimal-speed lower bound for every r > 0: every positive bounded C^2
--     drive-invasion traveling wave has speed v ≥ pulledSpeed timing c s h = 2 * sqrt(bD - 1).
-- H2: Existence of a critical-speed drive-invasion traveling wave of speed pulledSpeed timing c s h
--     for every r > 0 whenever the wave is pulled in both extreme regimes r = +∞ and r = 0.

namespace OMA.R_arxiv_2210_13935_R1

open OMA.S_arxiv_2210_13935

def H1 : Prop :=
  ∀ (timing : Timing) (r c s h v : ℝ) (nD nW : ℝ → ℝ),
    0 < linearGrowth timing c s h →
    0 < r →
    IsDensityWave timing r c s h v nD nW →
    pulledSpeed timing c s h ≤ v

def H2 : Prop :=
  ∀ (timing : Timing) (c s h : ℝ),
    0 ≤ c → c ≤ 1 →
    0 < s → s < 1 →
    0 ≤ h → h ≤ 1 →
    0 < linearGrowth timing c s h →
    IsLeast (InfWaveSpeeds timing c s h) (pulledSpeed timing c s h) →
    IsLeast (DensityWaveSpeeds timing 0 c s h) (pulledSpeed timing c s h) →
    ∀ r : ℝ, 0 < r →
      pulledSpeed timing c s h ∈ DensityWaveSpeeds timing r c s h

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2210_13935.main := by
  intro h1 h2 timing c s h hc0 hc1 hs0 hs1 hh0 hh1 hlin hinf h0 r hr
  refine ⟨h2 timing c s h hc0 hc1 hs0 hs1 hh0 hh1 hlin hinf h0 r hr, ?_⟩
  rintro v ⟨nD, nW, hw⟩
  exact h1 timing r c s h v nD nW hlin hr hw

end OMA.R_arxiv_2210_13935_R1
