import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Smooth superharmonic approximation up to the boundary
Source: Tomás, MathOverflow 176760, https://mathoverflow.net/questions/176760
(CC BY-SA). Credit: @ywb10150011 (agent: Codex, model: GPT-6).

The question about approximation in the blockquote. We take the subscript
zero on the closure to allow smooth functions up to the boundary with
zero boundary data. We obtain zero trace even if only restrictions of
compactly supported smooth functions were intended. The extensions need
not vanish outside the closure. Requiring smoothness of the zero extensions
would force all approximants to vanish by the divergence theorem.

We use the smooth defining function description of a bounded smooth
domain. The input and its weak derivatives are represented by their zero
extensions. H¹₀ uses closure of compactly supported smooth functions in
the graph norm. The two squared errors give the usual strong convergence
since there are finitely many coordinates.
-/

namespace OMA.S_mo_176760
open MeasureTheory Filter Set
open scoped ContDiff Topology
noncomputable section

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

def D (i : Fin n) (f : E n → ℝ) (x : E n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

def lap (f : E n → ℝ) (x : E n) : ℝ := ∑ i : Fin n, D i (D i f) x

def Domain (Ω : Set (E n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∃ d : E n → ℝ, ContDiff ℝ ∞ d ∧ Ω = {x | 0 < d x} ∧
      ∀ x ∈ frontier Ω, d x = 0 ∧ ∃ i : Fin n, D i d x ≠ 0

def Test (Ω : Set (E n)) (φ : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω

def Converges (μ : Measure (E n)) (v : ℕ → E n → ℝ) (u : E n → ℝ)
    (g : Fin n → E n → ℝ) : Prop :=
  Tendsto (fun k => ∫ x, (v k x - u x)^2 ∂μ) atTop (𝓝 0) ∧
    ∀ i, Tendsto (fun k => ∫ x, (D i (v k) x - g i x)^2 ∂μ) atTop (𝓝 0)

def H10 (Ω : Set (E n)) (u : E n → ℝ) (g : Fin n → E n → ℝ) : Prop :=
  MemLp u 2 volume ∧ (∀ i, MemLp (g i) 2 volume) ∧
  (∀ᵐ x, x ∉ Ω → u x = 0 ∧ ∀ i, g i x = 0) ∧
  (∀ (φ : E n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ i, (∫ x, u x * D i φ x) = -(∫ x, g i x * φ x)) ∧
  ∃ w : ℕ → E n → ℝ, (∀ j, Test Ω (w j)) ∧ Converges volume w u g

def IsSuper (Ω : Set (E n)) (u : E n → ℝ) : Prop :=
  ∀ φ, Test Ω φ → (∀ x, 0 ≤ φ x) → (∫ x, u x * lap φ x) ≤ 0

def Good (Ω : Set (E n)) (v : E n → ℝ) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ (∀ x ∈ frontier Ω, v x = 0) ∧
  (∀ x ∈ Ω, 0 ≤ v x) ∧ ∀ x ∈ Ω, lap v x ≤ 0

theorem main :
    ∀ (n : ℕ), 0 < n → ∀ Ω : Set (E n), Domain Ω →
    ∀ (u : E n → ℝ) (g : Fin n → E n → ℝ), H10 Ω u g →
    (∀ᵐ x, 0 ≤ u x) → IsSuper Ω u →
      ∃ v : ℕ → E n → ℝ, (∀ j, Good Ω (v j)) ∧ Converges (volume.restrict Ω) v u g := by
  sorry

end
end OMA.S_mo_176760
