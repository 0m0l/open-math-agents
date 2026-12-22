import Mathlib

/-!
# A wave with no `L²` initial or lateral trace

Source: https://mathoverflow.net/questions/382589/partial-hypoellipticity

This answers the initial displacement and lateral trace questions in the negative.
On `(0,1) × Ω`, with the spatial domain `Ω = (0,1)²`, the wave
`u(t,x,y) = (t+x)^(-1/2)` is in `L²` and solves the wave equation
against compactly supported smooth test functions. The trace is a limit
against test functions on the initial face or the lateral face `x = 0`.
The lateral face has the ordinary two-dimensional surface measure in `(t,y)`,
so an `L²` trace on the entire lateral boundary would restrict to one on this
face. The initial velocity question is separate.
-/

namespace OMA.S_mo_382589

open Set MeasureTheory Filter
open scoped ENNReal Distributions LineDeriv

abbrev Spacetime := (ℝ × ℝ) × ℝ

def timeWindow : Set ℝ := Ioo 0 1

def face : TopologicalSpace.Opens (ℝ × ℝ) :=
  ⟨timeWindow ×ˢ timeWindow, isOpen_Ioo.prod isOpen_Ioo⟩

def cylinder : TopologicalSpace.Opens Spacetime :=
  ⟨(face : Set (ℝ × ℝ)) ×ˢ timeWindow, face.isOpen.prod isOpen_Ioo⟩

noncomputable def weight (s : ℝ) : ℝ := (Real.sqrt s)⁻¹

noncomputable def wave (z : Spacetime) : ℝ := weight (z.1.1 + z.1.2)

def timeVec : Spacetime := ((1, 0), 0)

def spaceVec : Spacetime := ((0, 1), 0)

def transverseVec : Spacetime := ((0, 0), 1)

def SolvesWaveEquation (u : Spacetime → ℝ) : Prop :=
  ∀ φ : 𝓓(cylinder, ℝ),
    (∫ z, u z * (∂_{timeVec} (∂_{timeVec} φ)) z) =
      (∫ z, u z * (∂_{spaceVec} (∂_{spaceVec} φ)) z) +
        (∫ z, u z * (∂_{transverseVec} (∂_{transverseVec} φ)) z)

def HasDistributionalTrace (slices : ℝ → (ℝ × ℝ) → ℝ) (g : ℝ × ℝ → ℝ) : Prop :=
  ∀ φ : 𝓓(face, ℝ),
    Tendsto (fun r => ∫ p, φ p * slices r p) (nhdsWithin 0 timeWindow)
      (nhds (∫ p, φ p * g p))

theorem main :
    MemLp wave 2 (volume.restrict (cylinder : Set Spacetime)) ∧
    SolvesWaveEquation wave ∧
    (¬ ∃ g : ℝ × ℝ → ℝ, MemLp g 2 (volume.restrict (face : Set (ℝ × ℝ))) ∧
      HasDistributionalTrace (fun t p => wave ((t, p.1), p.2)) g) ∧
    (¬ ∃ g : ℝ × ℝ → ℝ, MemLp g 2 (volume.restrict (face : Set (ℝ × ℝ))) ∧
      HasDistributionalTrace (fun x p => wave ((p.1, x), p.2)) g) := by
  sorry

end OMA.S_mo_382589
