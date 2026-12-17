import Mathlib

/-!
# Pulled, pushed or failed: the demographic impact of a gene drive can change the nature of its spatial spread

Source: https://arxiv.org/abs/2210.13935
Credit: @dr-jun

What is stated: Klay, Girardin, Calvez, and Debarre (arXiv:2210.13935, J. Math. Biol. 2023)
study a one-dimensional reaction-diffusion model coupling demographic dynamics and gene drive
allelic dynamics, with intrinsic growth rate `r > 0`, gene conversion probability `c ∈ [0, 1]`,
drive homozygote fitness cost `s ∈ (0, 1)`, and dominance `h ∈ [0, 1]`, under either zygote
conversion (system (17), reducing to system (6) at `c = 1`) or germline conversion (system (27)).

In terms of allelic densities `(nD, nW)` with total population density `n = nD + nW` and drive
frequency `p = nD / n`, both timings share the unified allelic reaction-diffusion system
  `∂_t nD - ∂_xx nD = nD * (((r * (1 - n) + 1) / n) * (aD * nD + bD * nW) - 1)`
  `∂_t nW - ∂_xx nW = nW * (((r * (1 - n) + 1) / n) * (aW * nW + bW * nD) - 1)`
with:
- zygote conversion: `aD = 1 - s`, `bD = 2 * c * (1 - s) + (1 - s * h) * (1 - c)`,
  `aW = 1`, `bW = (1 - s * h) * (1 - c)`;
- germline conversion: `aD = 1 - s`, `bD = (1 - s * h) * (1 + c)`,
  `aW = 1`, `bW = (1 - s * h) * (1 - c)`.

Its two extreme demographic limits are:
1. `r = 0` (vanishing intrinsic growth rate, systems (15), (25), (33)): obtained by setting `r = 0`
   in the allelic system; Appendix D proves a pulled drive-invasion traveling wave of speed
   `v_lin = 2 * sqrt(bD - 1)` whenever `bD - 1 > 0`.
2. `r = +∞` (instantaneous demographic restoration, scalar frequency equations (13), (22), (30)):
   `∂_t p - ∂_xx p = p * (1 - p) * (wD(p) - wW(p)) / meanFitness(p)`.

The authors conjecture (Abstract and Section 4 Discussion) that whenever the drive-invasion wave
is pulled in both extreme regimes `r = 0` and `r = +∞` (i.e., its minimal positive traveling wave
speed equals the linearized speed `v_lin = 2 * sqrt(bD - 1)`), the drive-invasion wave is pulled
for every finite intrinsic growth rate `r > 0`, with minimal wave speed equal to `v_lin`
(independent of `r`).

Reading choices:
- Pulledness in each regime is formalized via `IsLeast` on the set of admissible speeds of
  positive bounded `C^2` drive-invasion traveling waves connecting the behind-the-front drive
  equilibrium `(p* n*, (1 - p*) n*)` at `-∞` to the wild-type steady state `(0, 1)` at `+∞`,
  where `p*` is the stable drive frequency equilibrium (1 for fixation, or the unique interior
  root of `wD(p) = wW(p)` for coexistence) and `n* = max(0, 1 - (1 - F(p*)) / (r * F(p*)))`
  corrects the typographical `min` for `max` in Appendix F.2 equations (105)-(106).
- Both extreme-regime pulledness hypotheses (`r = +∞` and `r = 0`) are included explicitly to
  match the abstract verbatim.
-/

namespace OMA.S_arxiv_2210_13935

/-- Life-cycle timing of gene conversion in heterozygotes (Section 2.1). -/
inductive Timing
  | zygote
  | germline
  deriving DecidableEq

/-- Drive-by-drive transmission-weighted fitness coefficient `a_D`. -/
def aD (_ : Timing) (_ s _ : ℝ) : ℝ := 1 - s

/-- Drive-by-wild-type transmission-weighted fitness coefficient `b_D`. -/
def bD : Timing → ℝ → ℝ → ℝ → ℝ
  | .zygote, c, s, h => 2 * c * (1 - s) + (1 - s * h) * (1 - c)
  | .germline, c, s, h => (1 - s * h) * (1 + c)

/-- Wild-type-by-wild-type fitness coefficient `a_W`. -/
def aW (_ : Timing) (_ _ _ : ℝ) : ℝ := 1

/-- Wild-type-by-drive transmission-weighted fitness coefficient `b_W`. -/
def bW (_ : Timing) (c s h : ℝ) : ℝ := (1 - s * h) * (1 - c)

/-- Marginal reproductive rate of the drive allele at drive frequency `p`. -/
def wD (timing : Timing) (c s h p : ℝ) : ℝ :=
  aD timing c s h * p + bD timing c s h * (1 - p)

/-- Marginal reproductive rate of the wild-type allele at drive frequency `p`. -/
def wW (timing : Timing) (c s h p : ℝ) : ℝ :=
  bW timing c s h * p + aW timing c s h * (1 - p)

/-- Mean population fitness `F(p)` at drive frequency `p` (equations (21), (29), (107)). -/
def meanFitness (timing : Timing) (c s h p : ℝ) : ℝ :=
  p * wD timing c s h p + (1 - p) * wW timing c s h p

/-- Allelic reaction term `F_D(nD, nW)` for the drive allele at growth rate `r ≥ 0`
(systems (6), (17), (25), (27), (33)). -/
noncomputable def reactD (timing : Timing) (r c s h nD nW : ℝ) : ℝ :=
  let n := nD + nW
  nD * (((r * (1 - n) + 1) / n) * (aD timing c s h * nD + bD timing c s h * nW) - 1)

/-- Allelic reaction term `F_W(nD, nW)` for the wild-type allele at growth rate `r ≥ 0`
(systems (6), (17), (25), (27), (33)). -/
noncomputable def reactW (timing : Timing) (r c s h nD nW : ℝ) : ℝ :=
  let n := nD + nW
  nW * (((r * (1 - n) + 1) / n) * (aW timing c s h * nW + bW timing c s h * nD) - 1)

/-- Limiting `r = +∞` scalar frequency reaction term (equations (13), (22), (30)). -/
noncomputable def reactInf (timing : Timing) (c s h p : ℝ) : ℝ :=
  p * (1 - p) * (wD timing c s h p - wW timing c s h p) / meanFitness timing c s h p

/-- Linearized per-capita growth rate of the drive allele at the wild-type steady state `(0, 1)`
(equations (11), (18), (28)). -/
def linearGrowth (timing : Timing) (c s h : ℝ) : ℝ :=
  bD timing c s h - 1

/-- Linearized (pulled) minimal wave speed `v_lin = 2 * sqrt(b_D - 1)` (equations (11), (18), (28)). -/
noncomputable def pulledSpeed (timing : Timing) (c s h : ℝ) : ℝ :=
  2 * Real.sqrt (linearGrowth timing c s h)

/-- Behind-the-front drive equilibrium frequency `p* ∈ (0, 1]`: `1` for drive fixation
(`b_W ≤ a_D`, i.e. `s ≤ s_1`) and the unique coexistence equilibrium `(b_D - 1) / ((b_D - 1) + (b_W - a_D))`
when `a_D < b_W` and `0 < b_D - 1` (equations (108)). -/
noncomputable def eqFreq (timing : Timing) (c s h : ℝ) : ℝ :=
  if bW timing c s h ≤ aD timing c s h then 1
  else (bD timing c s h - 1) / ((bD timing c s h - 1) + (bW timing c s h - aD timing c s h))

/-- Behind-the-front total equilibrium density `n* ≥ 0` at growth rate `r ≥ 0`:
`0` at `r = 0` or below the persistence threshold, and `1 - (1 - F(p*)) / (r * F(p*))`
above the persistence threshold (Appendix F.2, equations (105)-(106)). -/
noncomputable def eqDensity (timing : Timing) (r c s h : ℝ) : ℝ :=
  if r ≤ 0 then 0
  else
    let f := meanFitness timing c s h (eqFreq timing c s h)
    max 0 (1 - (1 - f) / (r * f))

/-- Positive `C^2` drive-invasion traveling wave of speed `v` for the `r = +∞` frequency equation
connecting `p*` at `-∞` to `0` at `+∞`. -/
def IsInfWave (timing : Timing) (c s h v : ℝ) (p : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 p ∧
  (∀ z : ℝ, 0 < p z ∧ p z < eqFreq timing c s h) ∧
  (∀ z : ℝ, -v * deriv p z - deriv (deriv p) z = reactInf timing c s h (p z)) ∧
  Filter.Tendsto p Filter.atBot (nhds (eqFreq timing c s h)) ∧
  Filter.Tendsto p Filter.atTop (nhds 0)

/-- Set of admissible speeds of positive drive-invasion traveling waves at `r = +∞`. -/
def InfWaveSpeeds (timing : Timing) (c s h : ℝ) : Set ℝ :=
  {v : ℝ | ∃ p : ℝ → ℝ, IsInfWave timing c s h v p}

/-- Positive bounded `C^2` drive-invasion traveling wave of speed `v` for the finite-`r` (or `r = 0`)
allelic reaction-diffusion system connecting `(p* n*, (1 - p*) n*)` at `-∞` to `(0, 1)` at `+∞`. -/
def IsDensityWave (timing : Timing) (r c s h v : ℝ) (nD nW : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 nD ∧
  ContDiff ℝ 2 nW ∧
  (∀ z : ℝ, 0 < nD z ∧ 0 < nW z) ∧
  BddAbove (Set.range nD) ∧
  BddAbove (Set.range nW) ∧
  (∀ z : ℝ, -v * deriv nD z - deriv (deriv nD) z = reactD timing r c s h (nD z) (nW z)) ∧
  (∀ z : ℝ, -v * deriv nW z - deriv (deriv nW) z = reactW timing r c s h (nD z) (nW z)) ∧
  Filter.Tendsto nD Filter.atBot (nhds (eqFreq timing c s h * eqDensity timing r c s h)) ∧
  Filter.Tendsto nW Filter.atBot (nhds ((1 - eqFreq timing c s h) * eqDensity timing r c s h)) ∧
  Filter.Tendsto nD Filter.atTop (nhds 0) ∧
  Filter.Tendsto nW Filter.atTop (nhds 1)

/-- Set of admissible speeds of positive bounded drive-invasion traveling waves at growth rate `r ≥ 0`. -/
def DensityWaveSpeeds (timing : Timing) (r c s h : ℝ) : Set ℝ :=
  {v : ℝ | ∃ nD nW : ℝ → ℝ, IsDensityWave timing r c s h v nD nW}

theorem main :
    ∀ (timing : Timing) (c s h : ℝ),
      0 ≤ c → c ≤ 1 →
      0 < s → s < 1 →
      0 ≤ h → h ≤ 1 →
      0 < linearGrowth timing c s h →
      IsLeast (InfWaveSpeeds timing c s h) (pulledSpeed timing c s h) →
      IsLeast (DensityWaveSpeeds timing 0 c s h) (pulledSpeed timing c s h) →
      ∀ r : ℝ, 0 < r →
        IsLeast (DensityWaveSpeeds timing r c s h) (pulledSpeed timing c s h) := by
  sorry

end OMA.S_arxiv_2210_13935
