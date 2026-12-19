import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Fourier.AddCircle

/-!
# Interlacing of period doublings and speed turning points of Stokes waves

Source: Sergey A. Dyachenko and Anastassiya Semenova, *Quasiperiodic
perturbations of Stokes waves: Secondary bifurcations and stability*,
Section 6.1, equation (50), https://arxiv.org/html/2306.17377v1#S6.SS1.
Credit: @samuelmichelich

Set the wavelength to 2π and use gravity units with g = 1. The Fourier
multiplier in (23) and (24) is |n/2| on the circle of length 4π, which also
contains the 2π-periodic waves. Steepness is crest-to-trough height divided
by 2π. The primary branch is the analytic continuation from the first
small-amplitude bifurcation to crest stagnation, using the local analytic
arcs of Buffoni, Dancer and Toland, Theorem 3.1,
https://doi.org/10.1007/s002050000087. The real branch coordinate below
allows local analytic reparametrization at a singular point. The
inequalities in (50) compare steepness, independently of that coordinate.

A period-doubling point is a limit of waves of least period 4π in the
speed and H¹ topology, as in the subharmonic bifurcation terminology of
Buffoni, Dancer and Toland, Section 4. The sequences enumerate the actual
events on the primary branch, starting at the flat-wave endpoint. Their
steepnesses converge to the limiting steepness of the branch.
-/

namespace OMA.S_arxiv_2306_17377

open Filter Set
open scoped ContDiff Topology

noncomputable section

def wavelength : ℝ := 2 * Real.pi

def doubleWavelength : ℝ := 4 * Real.pi

instance : Fact (0 < doubleWavelength) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

abbrev Profiles := C(AddCircle doubleWavelength, ℝ)
abbrev Wave := ℝ × Profiles

def profile (y : Profiles) (u : ℝ) : ℝ := y (u : AddCircle doubleWavelength)

def absD (y : Profiles) (u : ℝ) : ℝ :=
  (∑' n : ℤ, ((|(n : ℝ)| / 2 : ℝ) : ℂ) *
    fourierCoeff (fun v => (y v : ℂ)) n * fourier n (u : AddCircle doubleWavelength)).re

def IsWave (w : Wave) : Prop :=
  0 < w.1 ∧ ContDiff ℝ ∞ (profile w.2) ∧
    ∀ u : ℝ,
      0 < w.1 ^ 2 - 2 * profile w.2 u ∧
      0 < 1 + absD w.2 u ∧
      w.1 ^ 2 * absD w.2 u =
        profile w.2 u * (1 + absD w.2 u) + absD (w.2 * w.2) u / 2

def IsOneCrest (w : Wave) : Prop :=
  IsWave w ∧ Function.Periodic (profile w.2) wavelength ∧
    (∀ u, profile w.2 (-u) = profile w.2 u) ∧
    StrictAntiOn (profile w.2) (Icc 0 Real.pi)

def linearized (w : Wave) (f : Profiles) (u : ℝ) : ℝ :=
  w.1 ^ 2 * absD f u - profile f u -
    (profile w.2 u * absD f u + profile f u * absD w.2 u +
      absD (w.2 * f) u)

/-- On even, co-periodic perturbations, regularity excludes a zero mode.
The translational mode belongs to the odd subspace. -/
def IsRegular (w : Wave) : Prop :=
  ∀ f : Profiles, ContDiff ℝ ∞ (profile f) →
    Function.Periodic (profile f) wavelength →
    (∀ u, profile f (-u) = profile f u) →
    (∀ u, linearized w f u = 0) → f = 0

def crestGap (w : Wave) : ℝ := w.1 ^ 2 - 2 * profile w.2 0

def IsPrimary (branch : ℝ → Wave) : Prop :=
  ContinuousOn branch (Ici 0) ∧ branch 0 = (1, 0) ∧
    (∀ t > 0, IsOneCrest (branch t)) ∧
    Tendsto (fun t => crestGap (branch t)) atTop (𝓝 0) ∧
    InjOn branch {t | 0 < t ∧ IsRegular (branch t)} ∧
    ∀ t > 0, ∃ a b ε : ℝ, 0 < a ∧ a < t ∧ t < b ∧ 0 < ε ∧
      (∀ v ∈ Ioo a b, v ≠ t → IsRegular (branch v)) ∧
      ∃ ρ : ℝ → ℝ, ρ 0 = t ∧
        ContinuousOn ρ (Ioo (-ε) ε) ∧ StrictMonoOn ρ (Ioo (-ε) ε) ∧
        ρ '' Ioo (-ε) ε = Ioo a b ∧
        InjOn (branch ∘ ρ) (Ioo (-ε) ε) ∧
        AnalyticOnNhd ℝ (branch ∘ ρ) (Ioo (-ε) ε)

def steepness (w : Wave) : ℝ :=
  (profile w.2 0 - profile w.2 Real.pi) / wavelength

def h1Distance (y z : Profiles) : ℝ :=
  Real.sqrt (∫ u in 0..doubleWavelength,
    (profile y u - profile z u) ^ 2 + (deriv (profile y) u - deriv (profile z) u) ^ 2)

def HasLeastDoublePeriod (w : Wave) : Prop :=
  ∀ T : ℝ, 0 < T → Function.Periodic (profile w.2) T → doubleWavelength ≤ T

def IsPeriodDoubling (w : Wave) : Prop :=
  ∀ ε > (0 : ℝ), ∃ v : Wave, IsWave v ∧ HasLeastDoublePeriod v ∧
    |v.1 - w.1| + h1Distance v.2 w.2 < ε

def IsSpeedTurningPoint (branch : ℝ → Wave) (t : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    ((∀ v ∈ Ioo (t - ε) (t + ε), v ≠ t → (branch v).1 < (branch t).1) ∨
     (∀ v ∈ Ioo (t - ε) (t + ε), v ≠ t → (branch t).1 < (branch v).1))

theorem main :
    ∃ branch : ℝ → Wave, IsPrimary branch ∧
      ∃ (sLimit : ℝ) (speed periodDoubling : ℕ → ℝ),
        IsLUB (steepness '' (branch '' Ici 0)) sLimit ∧
        Tendsto (fun t => steepness (branch t)) atTop (𝓝 sLimit) ∧
        speed 0 = 0 ∧ periodDoubling 0 = 0 ∧
        StrictMono speed ∧ StrictMono periodDoubling ∧
        Tendsto speed atTop atTop ∧ Tendsto periodDoubling atTop atTop ∧
        (∀ t > 0, IsSpeedTurningPoint branch t ↔ ∃ k : ℕ, t = speed (k + 1)) ∧
        (∀ t > 0, IsPeriodDoubling (branch t) ↔ ∃ k : ℕ, t = periodDoubling (k + 1)) ∧
        (∀ k : ℕ,
          steepness (branch (speed k)) < steepness (branch (periodDoubling (k + 1))) ∧
          steepness (branch (periodDoubling (k + 1))) < steepness (branch (speed (k + 1)))) := by
  sorry

end

end OMA.S_arxiv_2306_17377
