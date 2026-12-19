import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Critical global regularity for the reduced inviscid micropolar system

F. Fanelli, P. G. Fernández-Dalgo, and M. E. Martínez Martini,
https://arxiv.org/abs/2606.11812, Theorems 1.1 and 1.2 and Section 6.2.
This is the critical global persistence question for the theorems on ℝ²,
with the finite-p hypotheses (G.1)–(G.3) and the stated endpoint hypothesis.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_2606_11812

open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff InnerProductSpace

noncomputable section

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev SpaceTime := ℝ × Plane

/-- The radial cutoff in Section 2.1. -/
def IsCutoff (χ : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ x y, ‖x‖ ≤ ‖y‖ → χ y ≤ χ x) ∧
  (∃ r > 1, ∀ x, ‖x‖ < r → χ x = 1) ∧
  (∃ R < 2, ∀ x, R ≤ ‖x‖ → χ x = 0)

/-- Apply a real even Fourier multiplier by convolution with its inverse transform. -/
def applyMultiplier {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Plane → ℝ) (f : Plane → E) (x : Plane) : E :=
  ∫ y : Plane, (∫ ξ : Plane, Real.cos (2 * Real.pi * ⟪x - y, ξ⟫_ℝ) * a ξ) • f y

/-- Definition 2.2 for Besov summability index one. The first term is the
block of index -1. This function representation is valid for the nonnegative
orders used here, since these Besov spaces embed in the corresponding Lᵖ. -/
def besovNorm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : Plane → ℝ) (p : ℝ≥0∞) (s : ℝ) (f : Plane → E) : ℝ≥0∞ :=
  ENNReal.ofReal ((2 : ℝ) ^ (-s)) * eLpNorm (applyMultiplier χ f) p volume +
    ∑' j : ℕ,
      let a := fun ξ : Plane =>
        χ (((2 : ℝ) ^ j)⁻¹ • ξ) - χ ((2 * ((2 : ℝ) ^ j)⁻¹) • ξ)
      ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s)) * eLpNorm (applyMultiplier a f) p volume

def MemBesov {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (χ : Plane → ℝ) (p : ℝ≥0∞) (s : ℝ) (f : Plane → E) : Prop :=
  MemLp f p volume ∧ besovNorm χ p s f < ⊤

def ContinuousInNorm {E : Type} [Sub E] (N : E → ℝ≥0∞) (f : ℝ → E) : Prop :=
  ∀ t ≥ 0, Tendsto (fun r => N (f r - f t)) (𝓝[Ici (0 : ℝ)] t) (𝓝 0)

def LocallyIntegrableInTime (N : ℝ → ℝ≥0∞) : Prop :=
  ∀ T > 0, AEMeasurable N (volume.restrict (Icc 0 T)) ∧ (∫⁻ t in Icc 0 T, N t) < ⊤

def e (j : Fin 2) : Plane := EuclideanSpace.single j 1

def curl (v : Plane → Plane) (x : Plane) : ℝ :=
  fderiv ℝ v x (e 0) 1 - fderiv ℝ v x (e 1) 0

def IsDivergenceFree (v : Plane → Plane) : Prop :=
  ∀ x, ∑ i : Fin 2, fderiv ℝ v x (e i) i = 0

def spatialDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SpaceTime → E) (j : Fin 2) (z : SpaceTime) : E :=
  fderiv ℝ f z (0, e j)

def IsTestFunction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : SpaceTime → E) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioi 0 ×ˢ (univ : Set Plane)

/-- Equation (2) with the pressure eliminated by testing the momentum
equation against divergence-free vector fields. The microrotation
equation is tested against arbitrary scalar test functions. -/
def SatisfiesSystem (α κ : ℝ) (u : ℝ → Plane → Plane) (m : ℝ → Plane → ℝ) : Prop :=
  (∀ t ≥ 0, IsDivergenceFree (u t)) ∧
  (∀ φ : SpaceTime → Plane, IsTestFunction φ →
    (∀ z, ∑ j : Fin 2, spatialDeriv φ j z j = 0) →
    (∫ z : SpaceTime,
      let v := u z.1 z.2
      ⟪v, fderiv ℝ φ z (1, 0)⟫_ℝ +
        (∑ j : Fin 2, v j * ⟪v, spatialDeriv φ j z⟫_ℝ) +
        α * m z.1 z.2 * (spatialDeriv φ 0 z 1 - spatialDeriv φ 1 z 0)) = 0) ∧
  (∀ ψ : SpaceTime → ℝ, IsTestFunction ψ →
    (∫ z : SpaceTime,
      m z.1 z.2 * (fderiv ℝ ψ z (1, 0) +
        ∑ j : Fin 2, u z.1 z.2 j * spatialDeriv ψ j z) +
      κ * m z.1 z.2 * (∑ j : Fin 2, spatialDeriv (spatialDeriv ψ j) j z) +
      α * (u z.1 z.2 0 * spatialDeriv ψ 1 z - u z.1 z.2 1 * spatialDeriv ψ 0 z)) = 0)

def HasEnergyRegularity (u : ℝ → Plane → Plane) (m : ℝ → Plane → ℝ) : Prop :=
  (∀ t ≥ 0, MemLp (u t) 2 volume ∧ MemLp (m t) 2 volume) ∧
  ContinuousInNorm (fun f => eLpNorm f 2 volume) u ∧
  ContinuousInNorm (fun f => eLpNorm f 2 volume) m ∧
  LocallyIntegrableInTime (fun t => (eLpNorm (m t) 2 volume) ^ 2 +
    ∑ j : Fin 2, (eLpNorm (fun x => fderiv ℝ (m t) x (e j)) 2 volume) ^ 2)

def HasVorticityRegularity (q : ℝ≥0∞) (u : ℝ → Plane → Plane)
    (m : ℝ → Plane → ℝ) : Prop :=
  (∀ t ≥ 0, MemLp (curl (u t)) q volume ∧ MemLp (m t) q volume) ∧
  ContinuousInNorm (fun f => eLpNorm f q volume) (fun t => curl (u t)) ∧
  ContinuousInNorm (fun f => eLpNorm f q volume) m

/-- At p = ∞, Proposition 3.3 supplies the Lᵠ⁰ Biot–Savart velocity.
A bounded initial velocity can differ from it by a constant. A fixed
Galilean translation accounts for this constant throughout the evolution. -/
def HasEndpointVelocity (q : ℝ≥0∞) (u : ℝ → Plane → Plane) : Prop :=
  let q₀ := ENNReal.ofReal (2 * q.toReal / (2 - q.toReal))
  ∃ c : Plane,
    (∀ t ≥ 0, MemLp (fun x => u t x - c) q₀ volume) ∧
    ContinuousInNorm (fun f => eLpNorm f q₀ volume) (fun t x => u t x - c)

/-- Global propagation at s = 1 + 2/p, including p = ∞ and s = 1. The
velocity is represented by its C¹ spatial representative, supplied
by the critical Besov embedding at summability index one. -/
theorem main :
    ∀ (α κ : ℝ), 0 < α → 0 < κ →
    ∀ (χ : Plane → ℝ), IsCutoff χ →
    ∀ (p : ℝ≥0∞), 1 < p →
    ∀ (u₀ : Plane → Plane) (m₀ : Plane → ℝ),
    let s := 1 + 2 * (p⁻¹).toReal
    let energyData := p ≤ 2 ∨
      (2 < p ∧ p < ⊤ ∧ MemLp u₀ 2 volume ∧ MemLp m₀ 2 volume)
    let vorticityData := fun q : ℝ≥0∞ => 1 < q ∧ q < 2 ∧
      MemLp (curl u₀) q volume ∧ MemLp m₀ q volume
    ContDiff ℝ 1 u₀ → IsDivergenceFree u₀ →
    MemBesov χ p s u₀ → MemBesov χ p (s - 1) m₀ →
    (energyData ∨ (2 < p ∧ ∃ q, vorticityData q)) →
    ∃ (u : ℝ → Plane → Plane) (m : ℝ → Plane → ℝ),
      u 0 = u₀ ∧ (m 0 =ᵐ[volume] m₀) ∧
      (∀ t ≥ 0, ContDiff ℝ 1 (u t) ∧ Continuous (m t) ∧
        MemBesov χ p s (u t) ∧ MemBesov χ p (s - 1) (m t)) ∧
      ContinuousInNorm (besovNorm χ p s) u ∧
      ContinuousInNorm (besovNorm χ p (s - 1)) m ∧
      LocallyIntegrableInTime (fun t => besovNorm χ p (s + 1) (m t)) ∧
      SatisfiesSystem α κ u m ∧
      (energyData → HasEnergyRegularity u m) ∧
      (2 < p → ∀ q, vorticityData q → HasVorticityRegularity q u m) ∧
      (p = ⊤ → ∀ q, vorticityData q → HasEndpointVelocity q u) := by
  sorry

end

end OMA.S_arxiv_2606_11812
