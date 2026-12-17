import Mathlib

/-!
# The de Almeida-Thouless condition for the Sherrington-Kirkpatrick model

Source: https://arxiv.org/abs/2602.04383
Credit: Sudharsan Rajendiran

arXiv 2602.04383 shows that the generalized de Almeida-Thouless (AT) criterion of Jagannath and
Tobasco does not characterize the replica symmetric (RS) regime of general mixed p-spin glasses,
and states that, by contrast, the validity of the classical AT condition for the
Sherrington-Kirkpatrick (SK) model remains open. This file states the classical AT line
conjecture for the SK model with positive external field: the model is replica symmetric exactly
when the AT condition holds.

Conventions. SK model with N Ising spins σ ∈ {-1,1}^N (encoded as Bool), inverse temperature
β > 0 and external field h > 0:
Z_N = ∑_σ exp((β / √N) ∑_{i<j} g_ij σ_i σ_j + h ∑_i σ_i), with i.i.d. standard Gaussian
couplings g_ij (the family g is indexed by all pairs; only pairs i < j enter).
F_N = (1/N) E log Z_N. With z standard Gaussian, q is the solution of q = E tanh²(β √q z + h)
(unique for h > 0, by Latala-Guerra), the RS formula is
RS(β, h, q) = log 2 + E log cosh(β √q z + h) + (β² / 4) (1 - q)², and the AT condition is
β² E sech⁴(β √q z + h) ≤ 1. Replica symmetry is expressed as F_N → RS(β, h, q); for h > 0 this
is equivalent to the Parisi measure being a Dirac mass, since by the Parisi formula the limit of
F_N is the infimum of the Parisi functional, whose value at a Dirac mass δ_q is RS(β, h, q), and an
optimal Dirac mass must sit at the unique fixed point q. The direction (RS implies AT) is due to
Toninelli; the converse is the open direction.
-/

namespace OMA.S_arxiv_2602_04383

open MeasureTheory ProbabilityTheory

/-- The Ising spin ±1 encoded by a Boolean. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

/-- The SK partition function for couplings g. -/
noncomputable def Z (N : ℕ) (β h : ℝ) (g : Fin N × Fin N → ℝ) : ℝ :=
  ∑ σ : Fin N → Bool, Real.exp (β / Real.sqrt N *
      (∑ ij ∈ Finset.univ.filter (fun ij : Fin N × Fin N => ij.1 < ij.2),
        g ij * spin (σ ij.1) * spin (σ ij.2)) + h * ∑ i, spin (σ i))

/-- The free energy F_N = (1/N) E log Z_N with i.i.d. standard Gaussian couplings. -/
noncomputable def F (N : ℕ) (β h : ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∫ g, Real.log (Z N β h g)
    ∂(Measure.pi fun _ : Fin N × Fin N => gaussianReal 0 1)

/-- The replica symmetric formula RS(β, h, q). -/
noncomputable def RS (β h q : ℝ) : ℝ :=
  Real.log 2 + (∫ z, Real.log (Real.cosh (β * Real.sqrt q * z + h)) ∂(gaussianReal 0 1)) +
    β ^ 2 / 4 * (1 - q) ^ 2

theorem main :
    ∀ β h q : ℝ, 0 < β → 0 < h → 0 ≤ q →
      q = (∫ z, Real.tanh (β * Real.sqrt q * z + h) ^ 2 ∂(gaussianReal 0 1)) →
      (Filter.Tendsto (fun N : ℕ => F N β h) Filter.atTop (nhds (RS β h q)) ↔
        β ^ 2 * (∫ z, 1 / Real.cosh (β * Real.sqrt q * z + h) ^ 4 ∂(gaussianReal 0 1)) ≤ 1) := by
  sorry

end OMA.S_arxiv_2602_04383
