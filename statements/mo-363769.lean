import Mathlib

/-!
# Complex Monge Ampere equal with zero right hand side

Source: https://mathoverflow.net/questions/363769
Credit: @qadmium
Conventions: Use a finite atlas of potential charts. For ζ take the curvature of a smooth metric on K_X with hᵢ = −log ‖dz₁ ∧ ⋯ ∧ dzₙ‖²/(2π). This covers every representative by the ∂∂̄ lemma. For nefness see Tosatti, arXiv:1603.00319, §§2.1–2.2. The top integral omits the common factor 2ⁿ n!.
-/

namespace OMA.S_mo_363769

open scoped ContDiff ComplexOrder
open MeasureTheory

abbrev Cn (n : ℕ) := Fin n → ℂ

variable {n m : ℕ} {X : Type} [TopologicalSpace X]

abbrev Charts (X : Type) [TopologicalSpace X] (n m : ℕ) :=
  Fin m → OpenPartialHomeomorph X (Cn n)

abbrev Potentials (n m : ℕ) := Fin m → Cn n → ℝ

noncomputable def levi (u : Cn n → ℝ) (z : Cn n) : Matrix (Fin n) (Fin n) ℂ :=
  let h := fderiv ℝ (fderiv ℝ u) z
  let x := fun j => (Pi.single j 1 : Cn n)
  let y := fun j => (Pi.single j Complex.I : Cn n)
  Matrix.of fun i j =>
    ((h (x i) (x j) + h (y i) (y j) : ℝ) +
      Complex.I * (h (x i) (y j) - h (y i) (x j) : ℝ)) / 4

def ComplexAtlas (e : Charts X n m) : Prop :=
  (∀ x : X, ∃ i, x ∈ (e i).source) ∧
  ∀ i j, ContDiffOn ℂ ω (e j ∘ (e i).symm) ((e i).target ∩ (e i).symm ⁻¹' (e j).source)

def Kahler (e : Charts X n m) (w : Potentials n m) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (w i) (e i).target ∧
    ∀ z ∈ (e i).target, (levi (w i) z).PosDef ∧
      ∀ j, (e i).symm z ∈ (e j).source →
        levi (w i - w j ∘ e j ∘ (e i).symm) z = 0

def CanonicalWeights (e : Charts X n m) (h : Potentials n m) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (h i) (e i).target ∧
    ∀ z ∈ (e i).target, ∀ j, (e i).symm z ∈ (e j).source →
      let t := e j ∘ (e i).symm
      h i z = h j (t z) +
        Real.log (Complex.normSq (LinearMap.det (fderiv ℂ t z).toLinearMap)) / (2 * Real.pi)

def Smooth (e : Charts X n m) (f : X → ℝ) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (f ∘ (e i).symm) (e i).target

def Nef (e : Charts X n m) (w h : Potentials n m) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u : X → ℝ, Smooth e u ∧
    ∀ i, ∀ z ∈ (e i).target,
      (levi (h i) z + levi (u ∘ (e i).symm) z + ε • levi (w i) z).PosSemidef

def ZeroTopIntegral (e : Charts X n m) (h : Potentials n m) : Prop :=
  ∃ ρ : Fin m → X → ℝ,
    (∀ i, Continuous (ρ i) ∧ (∀ x, 0 ≤ ρ i x) ∧ tsupport (ρ i) ⊆ (e i).source) ∧
    (∀ x, ∑ i, ρ i x = 1) ∧
    ∑ i, (∫ z in (e i).target, ρ i ((e i).symm z) * (levi (h i) z).det.re) = 0

def Solves (e : Charts X n m) (h : Potentials n m) (f : X → ℝ) : Prop :=
  Smooth e f ∧ ∀ i, ∀ z ∈ (e i).target,
    (levi (h i) z + levi (f ∘ (e i).symm) z).det = 0

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      (n m : ℕ) (e : Charts X n m), ComplexAtlas e →
    ∀ w h : Potentials n m, Kahler e w → CanonicalWeights e h →
      Nef e w h → ZeroTopIntegral e h → ∃ f : X → ℝ, Solves e h f := by
  sorry

end OMA.S_mo_363769
