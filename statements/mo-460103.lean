import Mathlib
/-! # A question about the regularity of the Schrödinger equation
https://mathoverflow.net/questions/460103

Reduction to the global Dirichlet Poisson regularity theorem on domains where that theorem applies. -/
namespace OMA.S_mo_460103
open MeasureTheory Set
abbrev E := EuclideanSpace ℝ (Fin 3)
noncomputable def D (i : Fin 3) (v : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ v x (EuclideanSpace.single i 1)
def test (Ω : Set E) (v : E → ℝ) : Prop := ContDiff ℝ ⊤ v ∧ HasCompactSupport v ∧ tsupport v ⊆ Ω
def weakD (Ω : Set E) (u w : E → ℝ) (i : Fin 3) : Prop :=
  ∀ v, test Ω v → (∫ x in Ω, u x * D i v x) = -(∫ x in Ω, w x * v x)
noncomputable def H10 (Ω : Set E) (u : E → ℝ) (g : Fin 3 → E → ℝ) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ (∀ i, MemLp (g i) 2 (volume.restrict Ω) ∧ weakD Ω u (g i) i) ∧
  ∀ ε : ℝ, 0 < ε → ∃ v, test Ω v ∧ eLpNorm (u - v) 2 (volume.restrict Ω) < ENNReal.ofReal ε ∧
    ∀ i, eLpNorm (g i - D i v) 2 (volume.restrict Ω) < ENNReal.ofReal ε
def second (Ω : Set E) (g : Fin 3 → E → ℝ) : Prop :=
  ∀ i j, ∃ w, MemLp w 2 (volume.restrict Ω) ∧ weakD Ω (g i) w j
noncomputable def energy (Ω : Set E) (g h : Fin 3 → E → ℝ) : ℝ :=
  ∑ i, ∫ x in Ω, g i x * h i x
noncomputable def V (x : E) : ℝ := ‖x‖⁻¹
/-- Global L² regularity of the weak Dirichlet Poisson problem on Ω. -/
def PoissonRegular (Ω : Set E) : Prop := ∀ f : E → ℝ, MemLp f 2 (volume.restrict Ω) →
  ∀ u g, H10 Ω u g → (∀ v h, H10 Ω v h → energy Ω g h = ∫ x in Ω, f x * v x) → second Ω g

theorem main : ∀ Ω : Set E, IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω → PoissonRegular Ω →
  ∀ (lam : ℝ) (u : E → ℝ) (g : Fin 3 → E → ℝ), H10 Ω u g → (∫ x in Ω, u x ^ 2) = 1 →
  MemLp (fun x => V x * u x) 2 (volume.restrict Ω) →
  (∀ v h, H10 Ω v h → energy Ω g h + (∫ x in Ω, V x * u x * v x) = lam * ∫ x in Ω, u x * v x) →
  second Ω g := by sorry
end OMA.S_mo_460103
