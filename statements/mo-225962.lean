import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrability of complex gaussian random matrix model

Source: https://mathoverflow.net/questions/225962

The question is whether the complex matrix partition function is related to an integrable
hierarchy. We use its eigenvalue integral on the positive half-line, with the normalization
independent of the couplings omitted as in the question. The Vandermonde determinant is squared.

In KP times \(s_j=-Nt_j/j\), a negative Miwa shift by \(a\) multiplies the one-eigenvalue
weight by \(1-ax\), since \(\exp(-\sum_{j\geq1}(ax)^j/j)=1-ax\). The four-point Fay addition
identity in these shifts is a generating form of the full KP hierarchy (Shigyo,
*On Addition Formulae of KP, mKP and BKP Hierarchies*, Theorem 1,
https://arxiv.org/abs/1212.1952). Recentring at the base time minus all four shifts
exchanges the complementary pairs and gives the negative-shift form below.
The assertion is made for all four shift parameters,
all positive matrix sizes and all potentials for which the moments needed in the identity
are absolutely integrable. The potential is a function, so its representation by a
convergent coupling sum imposes no support restriction on the couplings.

The algebraic assertion also allows moments taking values in any integral domain, including
formal power series rings. Expanding the squared Vandermonde expresses the eigenvalue
integral as a finite sum of products of moments. This expression defines the partition
function coefficientwise for formal couplings, using the same two shift factors.
-/

namespace OMA.S_mo_225962

open MeasureTheory

/-- The one-eigenvalue measure for the eigenvalue integral. -/
noncomputable def halfLine : Measure ℝ := volume.restrict (Set.Ioi 0)

/-- The base weight \(\exp(-Nx-NV(x))\) of the complex matrix model. -/
noncomputable def matrixWeight (n : ℕ) (V : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(n : ℂ) * (Complex.ofReal x + V x))

/-- The four-point KP Fay identity, written using pairs of negative Miwa shifts. -/
def KPFay {R : Type*} [CommRing R] (τ : R → R → R) : Prop :=
  ∀ a b c d : R,
    ((a - b) * τ a b) * ((c - d) * τ c d) -
      ((a - c) * τ a c) * ((b - d) * τ b d) +
      ((a - d) * τ a d) * ((b - c) * τ b c) = 0

/-- The eigenvalue partition integral after the two negative Miwa shifts. -/
noncomputable def shiftedPartition (n : ℕ) (w : ℝ → ℂ) (a b : ℂ) : ℂ :=
  ∫ x : Fin n → ℝ,
    (Matrix.vandermonde (fun i ↦ Complex.ofReal (x i))).det ^ 2 *
      ∏ i, ((1 - a * Complex.ofReal (x i)) * (1 - b * Complex.ofReal (x i)) * w (x i))
    ∂Measure.pi (fun _ ↦ halfLine)

/-- The moments of \((1-ax)(1-bx)\) times the original weight form a Hankel matrix. -/
def shiftedHankel {R : Type*} [CommRing R] (n : ℕ) (mom : ℕ → R) (a b : R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    mom (i.val + j.val) - (a + b) * mom (i.val + j.val + 1) +
      a * b * mom (i.val + j.val + 2)

/-- The squared Vandermonde expansion evaluated against the shifted moments. -/
def momentPartition {R : Type*} [CommRing R] (n : ℕ) (mom : ℕ → R) (a b : R) : R :=
  ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
    (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) *
      ∏ i : Fin n, shiftedHankel n mom a b (σ i) (τ i)

theorem main :
    (∀ (n : ℕ) (_ : 0 < n) (V : ℝ → ℂ),
      (∀ k ≤ 2 * n, Integrable (fun x ↦ Complex.ofReal x ^ k * matrixWeight n V x) halfLine) →
      KPFay (shiftedPartition n (matrixWeight n V))) ∧
    (∀ (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) (mom : ℕ → R),
      KPFay (momentPartition n mom)) := by sorry

end OMA.S_mo_225962
