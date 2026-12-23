import Mathlib

/-!
Source: https://mathoverflow.net/questions/445349

For n ≥ 3 and 2 ≤ k ≤ n, consider positive smooth conformal factors v on the unit
round sphere with g_v = v^(4/(n-2)) g₀. The equation prescribes σ_k of the
Schouten eigenvalues relative to g_v as K and requires the eigenvalues to lie
in Γ_k, the component of {σ_k > 0} containing the positive cone.

The question asks for a representation like the Newtonian potential.
Following the linear interpretation in Jeffrey Case's comment, the claim is
that no fixed kernel G(x,y) recovers every admissible v by integrating
G(x,y) K(y) against a fixed measure on the sphere. The measure can in particular
be round volume. The kernel may depend on n and k.

We use the conformal Schouten formula in the question and A_g₀ = g₀/2.
The ambient second derivative of a smooth extension is restricted to the
tangent plane. Subtracting the normal derivative times the round metric gives
the spherical Hessian. We express the relative eigenvalues by diagonalizing
in a round orthonormal tangent basis and dividing by the metric scale.
-/

namespace OMA.S_mo_445349

open MeasureTheory
open scoped BigOperators InnerProductSpace ContDiff

abbrev Ambient (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))
abbrev Sphere (n : ℕ) := ↥(Metric.sphere (0 : Ambient n) 1)

noncomputable abbrev Tangent {n : ℕ} (p : Sphere n) :=
  (ℝ ∙ (p : Ambient n))ᗮ

def sigma {n : ℕ} (k : ℕ) (l : Fin n → ℝ) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, l i

def gamma (n k : ℕ) : Set (Fin n → ℝ) :=
  connectedComponentIn {l | 0 < sigma k l} (fun _ => 1)

noncomputable def metricScale (n : ℕ) (c : ℝ) : ℝ :=
  c ^ (4 / ((n : ℝ) - 2))

noncomputable def schouten {n : ℕ} (f : Ambient n → ℝ) (p : Sphere n)
    (a b : Tangent p) : ℝ :=
  let x : Ambient n := p
  let d := fderiv ℝ f x
  let g := inner ℝ a b
  let h := fderiv ℝ (fderiv ℝ f) x (a : Ambient n) (b : Ambient n) - d x * g
  let m := (n : ℝ) - 2
  g / 2 - (2 / m) * (f x)⁻¹ * h
    + (2 * n / m ^ 2) * ((f x)⁻¹) ^ 2 * d a * d b
    - (2 / m ^ 2) * ((f x)⁻¹) ^ 2 * ‖d.comp (Tangent p).subtypeL‖ ^ 2 * g

def Solves {n : ℕ} (k : ℕ) (K v : Sphere n → ℝ) : Prop :=
  (∀ p, 0 < v p) ∧
  ∃ f : Ambient n → ℝ, ContDiff ℝ ∞ f ∧ (∀ p : Sphere n, f p = v p) ∧
    ∀ p : Sphere n,
      ∃ (b : OrthonormalBasis (Fin n) ℝ (Tangent p)) (l : Fin n → ℝ),
        (∀ i j, schouten f p (b i) (b j) =
          metricScale n (v p) * l i * inner ℝ (b i) (b j)) ∧
        l ∈ gamma n k ∧ sigma k l = K p

def HasKernel {n : ℕ} (k : ℕ) (μ : Measure (Sphere n)) : Prop :=
  ∃ G : Sphere n → Sphere n → ℝ,
    ∀ K v, Solves k K v → ∀ x,
      Integrable (fun y => G x y * K y) μ ∧ v x = ∫ y, G x y * K y ∂μ

theorem main :
    ∀ (n k : ℕ), 3 ≤ n → 2 ≤ k → k ≤ n →
      ∀ μ : Measure (Sphere n), ¬ HasKernel k μ := by
  sorry

end OMA.S_mo_445349
