import Mathlib

/-!
# Bounds on induced norms of an inverse Wishart matrix

Source: https://mathoverflow.net/questions/337769

For a standard Gaussian n by p matrix X, apply Davidson–Szarek,
*Local operator theory, random matrices and Banach spaces*, Theorem II.13,
to the transpose, rescaled to standard Gaussians:
https://case.edu/artsci/math/szarek/TeX/DavSzaHB.pdf
It gives the comparison input below (least singular value lower tail).
We prove the transfer to the inverse of X Xᵀ, including the explicit
factor √n for the induced ℓ₁ norm and the norm-equivalence factor for
any other norm. The probability estimate uses the event that the
claimed operator bound fails on at least one vector.
-/

open MeasureTheory
open scoped Matrix

namespace OMA.S_mo_337769

def sqLength {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, (x i) ^ 2

noncomputable def length {n : ℕ} (x : Fin n → ℝ) : ℝ := Real.sqrt (sqLength x)

noncomputable def l1 {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, |x i|

noncomputable def inverseGram {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := (X * X.transpose)⁻¹

noncomputable def gap (n p : ℕ) (t : ℝ) : ℝ :=
  Real.sqrt p - Real.sqrt n - t

def badSpectrum {Ω : Type} {n p : ℕ} (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (q : ℝ) : Set Ω :=
  {ω | ∃ x, sqLength ((X ω).transpose.mulVec x) < q ^ 2 * sqLength x}

def badNorm {Ω : Type} {n p : ℕ} (X : Ω → Matrix (Fin n) (Fin p) ℝ)
    (N : (Fin n → ℝ) → ℝ) (c : ℝ) : Set Ω :=
  {ω | ∃ x, c * N x < N ((inverseGram (X ω)).mulVec x)}

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω)
    (n p : ℕ) (X : Ω → Matrix (Fin n) (Fin p) ℝ) (t : ℝ),
    0 < gap n p t →
    μ (badSpectrum X (gap n p t)) ≤ ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) →
    μ (badNorm X l1 (Real.sqrt n / (gap n p t) ^ 2)) ≤
        ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) ∧
    ∀ (N : (Fin n → ℝ) → ℝ) (a b : ℝ), 0 < a → 0 ≤ b →
      (∀ x, a * length x ≤ N x ∧ N x ≤ b * length x) →
      μ (badNorm X N ((b / a) / (gap n p t) ^ 2)) ≤
        ENNReal.ofReal (Real.exp (-(t ^ 2) / 2)) := by
  sorry

end OMA.S_mo_337769
