import Mathlib

/-!
# Proof of Dolbeault-Grothendieck lemma for currents (Demailly Ch. I, Section 3.E)

Source: https://mathoverflow.net/questions/491639

We formalize both questions from MathOverflow 491639 concerning the proof of the
Dolbeault-Grothendieck lemma in Demailly, Complex Analytic and Differential Geometry, Ch. I, 3.E:
1. On the Euclidean unit ball `ω = B(0, 1) ⊂ ℂⁿ`, the set
   `U = {(z, w) ∈ ω × ω | ∀ ζ ∉ ω, Re((z - ζ) · (w - conj(ζ))) > 0}`
   is open, contains `(z, conj(z))`, `(z, 0)`, and `(0, w)` for `z, w ∈ ω`, has convex slices in
   `z` and `w`, and ensures that the denominator `(z - ζ) · (w - conj(ζ))` of the Koppelman /
   Bochner-Martinelli kernel `K(z, w, ζ)` never vanishes for `ζ ∉ ω`. Consequently, for any
   compact `K ⊆ ωᶜ` (such as `supp(d''ψ)` for a cutoff `ψ = 1` on `ω`) and any order-`s` current
   `T` supported on `K` (and in particular for Lebesgue integration against any integrable
   coefficient `g` on `K`), pairing `T` with each kernel coefficient
   `F_j(z, w, ζ) = (w_j - conj(ζ_j)) / ((z - ζ) · (w - conj(ζ)))ⁿ`
   yields a holomorphic function on `U`, with complex Fréchet derivative computed by differentiating
   under `T` (respectively under the integral sign).
2. In the case `q = 0`, for any holomorphic function `f` on `U` (in particular each coefficient of
   `v₁`), the pullback `g* f(z) = f(z, conj(z))` satisfies the Wirtinger identity
   `∂_{conj(z_k)}(g* f)(z) = ∂_{w_k} f(z, conj(z))` on `ω`. Hence `d''(g* f) = 0` on `ω` implies
   `∂_{w_k} f = 0` on all of `U` (by the identity theorem from the conjugate-diagonal), so
   `f(z, w) = f(z, 0)` does not depend on `w`, and `g* f` is holomorphic on `ω`.
-/

namespace OMA.S_mo_491639

/-- Complex Euclidean `n`-space `ℂⁿ` with the standard `ℓ²` norm. -/
abbrev Cn (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

/-- The bilinear complex dot product `a · b = ∑ j, a_j b_j` on `ℂⁿ`. -/
def cdot {n : ℕ} (a b : Cn n) : ℂ :=
  ∑ j : Fin n, a j * b j

/-- Coordinatewise complex conjugation on `ℂⁿ`. -/
def conjVec {n : ℕ} (z : Cn n) : Cn n :=
  WithLp.toLp 2 (fun j : Fin n => starRingEnd ℂ (z j))

/-- The open Euclidean unit ball `ω = B(0, 1) ⊂ ℂⁿ`. -/
def unitBall (n : ℕ) : Set (Cn n) :=
  Metric.ball (0 : Cn n) 1

/-- The holomorphy domain
`U = {(z, w) ∈ ω × ω | ∀ ζ ∉ ω, Re((z - ζ) · (w - conj(ζ))) > 0}` from Demailly Ch. I, 3.E. -/
def domainU (n : ℕ) : Set (Cn n × Cn n) :=
  { p : Cn n × Cn n |
    p.1 ∈ unitBall n ∧ p.2 ∈ unitBall n ∧
      ∀ ζ : Cn n, ζ ∉ unitBall n → 0 < (cdot (p.1 - ζ) (p.2 - conjVec ζ)).re }

/-- The `j`-th scalar coefficient `(w_j - conj(ζ_j)) / ((z - ζ) · (w - conj(ζ)))ⁿ` of the
extended Bochner-Martinelli / Koppelman kernel `K(z, w, ζ)`. -/
noncomputable def kernelCoeff {n : ℕ} (j : Fin n) (z w ζ : Cn n) : ℂ :=
  (w j - starRingEnd ℂ (ζ j)) / (cdot (z - ζ) (w - conjVec ζ)) ^ n

/-- A current (distribution) of order `≤ s` supported on a compact set `K ⊂ ℂⁿ`: a functional
`T : (ℂⁿ → ℂ) → ℂ` that is `ℂ`-linear on functions smooth on an open neighborhood of `K` and
satisfies an order-`s` `C^s(K)` seminorm bound `‖T φ‖ ≤ C * M` whenever
`‖iteratedFDeriv ℝ k φ ζ‖ ≤ M` for all `k ≤ s` and `ζ ∈ K`. -/
def IsOrderSCurrentOn (n : ℕ) (K : Set (Cn n)) (s : ℕ) (T : (Cn n → ℂ) → ℂ) : Prop :=
  (∀ (V : Set (Cn n)), IsOpen V → K ⊆ V →
    ∀ (φ₁ φ₂ : Cn n → ℂ), ContDiffOn ℝ ⊤ φ₁ V → ContDiffOn ℝ ⊤ φ₂ V →
      T (φ₁ + φ₂) = T φ₁ + T φ₂) ∧
  (∀ (V : Set (Cn n)), IsOpen V → K ⊆ V →
    ∀ (c : ℂ) (φ : Cn n → ℂ), ContDiffOn ℝ ⊤ φ V →
      T (fun ζ => c * φ ζ) = c * T φ) ∧
  (∃ C : ℝ, 0 ≤ C ∧
    ∀ (V : Set (Cn n)), IsOpen V → K ⊆ V →
      ∀ (φ : Cn n → ℂ), ContDiffOn ℝ ⊤ φ V →
        ∀ M : ℝ, (∀ k ≤ s, ∀ ζ ∈ K, ‖iteratedFDeriv ℝ k φ ζ‖ ≤ M) →
          ‖T φ‖ ≤ C * M)

/-- The `k`-th standard basis vector `e_k` of `ℂⁿ`. -/
def unitVec (n : ℕ) (k : Fin n) : Cn n :=
  WithLp.toLp 2 (Pi.single k (1 : ℂ))

/-- The Wirtinger antiholomorphic partial derivative
`∂F/∂conj(z_k) = (1/2) * (D_ℝ F(z)(e_k) + i * D_ℝ F(z)(i • e_k))`. -/
noncomputable def dbarPartial {n : ℕ} (F : Cn n → ℂ) (k : Fin n) (z : Cn n) : ℂ :=
  ((2 : ℂ)⁻¹) * (fderiv ℝ F z (unitVec n k) + Complex.I * fderiv ℝ F z (Complex.I • unitVec n k))

/-- The holomorphic partial derivative `∂f/∂w_k = D_ℂ f(z, w)(0, e_k)` in the `w`-variables. -/
noncomputable def dWPartial {n : ℕ} (f : Cn n × Cn n → ℂ) (k : Fin n) (p : Cn n × Cn n) : ℂ :=
  fderiv ℂ f p (0, unitVec n k)

/-- Complete formalization of both questions in MathOverflow 491639 (Demailly Ch. I, 3.E). -/
theorem main :
    ∀ (n : ℕ),
      (IsOpen (domainU n) ∧
        (∀ z ∈ unitBall n, (z, conjVec z) ∈ domainU n) ∧
        (∀ z ∈ unitBall n, (z, 0) ∈ domainU n) ∧
        (∀ w ∈ unitBall n, (0, w) ∈ domainU n) ∧
        (∀ z : Cn n, Convex ℝ { w : Cn n | (z, w) ∈ domainU n }) ∧
        (∀ w : Cn n, Convex ℝ { z : Cn n | (z, w) ∈ domainU n }) ∧
        (∀ p ∈ domainU n, ∀ ζ : Cn n, ζ ∉ unitBall n → cdot (p.1 - ζ) (p.2 - conjVec ζ) ≠ 0)) ∧
      (∀ (K : Set (Cn n)), IsCompact K → K ⊆ (unitBall n)ᶜ →
        ∀ (s : ℕ) (T : (Cn n → ℂ) → ℂ), IsOrderSCurrentOn n K s T →
        ∀ (j : Fin n),
          DifferentiableOn ℂ (fun p : Cn n × Cn n => T (fun ζ => kernelCoeff j p.1 p.2 ζ))
            (domainU n) ∧
          ∀ p ∈ domainU n, ∀ h : Cn n × Cn n,
            fderiv ℂ (fun q : Cn n × Cn n => T (fun ζ => kernelCoeff j q.1 q.2 ζ)) p h =
              T (fun ζ => fderiv ℂ (fun q : Cn n × Cn n => kernelCoeff j q.1 q.2 ζ) p h)) ∧
      (∀ (K : Set (Cn n)), IsCompact K → K ⊆ (unitBall n)ᶜ →
        ∀ (μ : MeasureTheory.Measure (Cn n)) (g : Cn n → ℂ),
        MeasureTheory.IntegrableOn g K μ →
        ∀ (j : Fin n),
          DifferentiableOn ℂ
            (fun p : Cn n × Cn n => ∫ ζ in K, kernelCoeff j p.1 p.2 ζ * g ζ ∂μ)
            (domainU n) ∧
          ∀ p ∈ domainU n, ∀ h : Cn n × Cn n,
            fderiv ℂ
              (fun q : Cn n × Cn n => ∫ ζ in K, kernelCoeff j q.1 q.2 ζ * g ζ ∂μ) p h =
              ∫ ζ in K, fderiv ℂ (fun q : Cn n × Cn n => kernelCoeff j q.1 q.2 ζ) p h * g ζ ∂μ) ∧
      (∀ (f : Cn n × Cn n → ℂ), DifferentiableOn ℂ f (domainU n) →
        (∀ z ∈ unitBall n, ∀ k : Fin n,
          dbarPartial (fun z' => f (z', conjVec z')) k z = dWPartial f k (z, conjVec z)) ∧
        ((∀ z ∈ unitBall n, ∀ k : Fin n,
            dbarPartial (fun z' => f (z', conjVec z')) k z = 0) →
          (∀ p ∈ domainU n, ∀ k : Fin n, dWPartial f k p = 0) ∧
          (∀ p ∈ domainU n, f p = f (p.1, 0)) ∧
          DifferentiableOn ℂ (fun z => f (z, conjVec z)) (unitBall n))) := by
  sorry

end OMA.S_mo_491639
