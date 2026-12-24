import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# A uniform minimum-spacing bound for a deterministically shifted GUE

Source: Guido Li, MathOverflow 424795, "Expected minimal distance of eigenvalues".
https://mathoverflow.net/questions/424795/expected-minimal-distance-of-eigenvalues

Here is a finite-dimensional estimate valid for every deterministic Hermitian A,
in particular every real symmetric A. For any desired gap s > 0 and radius r > 0,
we give an explicit positive lower bound independent of A on the probability that
all eigenvalue spacings are at least s. Multiplying by s bounds the expectation
from below. There is no independence assumption on the spacings. The estimate
is intended to be uniform in the shift, not sharp in the dimension.

We use the usual density definition of GUE on the real vector space of complex
Hermitian matrices: c exp(-β tr(B²)) relative to Lebesgue measure, with β > 0
setting the scale. See e.g. Feier, "Methods of Proof in Random Matrix Theory",
§5.2, (5.1), https://www.math.harvard.edu/media/feier.pdf#page=46 .
Hermitian matrices are represented as self-adjoint operators on complex
Euclidean space. For these matrices the sum of squared column lengths is
tr(B²). We allow any Lebesgue normalization (additive Haar measure), and prove
the bounds for every c > 0, so in particular for the normalizing constant making
the measure a probability. Equivalently that constant can be absorbed into
Haar measure. The balls in the bound are in the operator norm.

The eigenvalues in gap are counted with multiplicity. Thus even a repeated
eigenvalue would give gap zero. The proof uses no asymptotic approximation.
-/

-- Credit: @fallen-blossom

open MeasureTheory Metric
open scoped ENNReal

namespace OMA.S_mo_424795

noncomputable section

abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev Herm (n : ℕ) := ↥(selfAdjoint (Vec n →L[ℂ] Vec n))

variable {n : ℕ}

def eig (T : Herm n) : Fin n → ℝ :=
  (IsSelfAdjoint.isSymmetric (show IsSelfAdjoint T.val from T.property)).eigenvalues
    finrank_euclideanSpace_fin

def gap (T : Herm n) : ℝ≥0∞ :=
  ⨅ (i : Fin n) (j : Fin n) (_ : i ≠ j), ENNReal.ofReal |eig T i - eig T j|

def energy (B : Herm n) : ℝ :=
  ∑ i : Fin n, ‖B.val (EuclideanSpace.single i 1)‖ ^ 2

def gue [MeasurableSpace (Herm n)] (m : Measure (Herm n)) (β c : ℝ) : Measure (Herm n) :=
  m.withDensity fun B => ENNReal.ofReal (c * Real.exp (-β * energy B))

def bound [MeasurableSpace (Herm n)] (m : Measure (Herm n)) (β c s r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (c * Real.exp (-β * ((n : ℝ) * (((n : ℝ) / 2) * (s + 2*r) + r)^2))) *
    m (ball 0 r)

theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ [MeasurableSpace (Herm n)] [BorelSpace (Herm n)]
      (m : Measure (Herm n)) [m.IsAddHaarMeasure]
      (β c s r : ℝ), 0 < β → 0 < c → 0 < s → 0 < r →
    0 < bound m β c s r ∧
    ∀ A : Herm n,
      Measurable (fun B => gap (A + B)) ∧
      bound m β c s r ≤ gue m β c {B | ENNReal.ofReal s ≤ gap (A + B)} ∧
      ENNReal.ofReal s * bound m β c s r ≤ ∫⁻ B, gap (A + B) ∂gue m β c := by
  sorry

end
end OMA.S_mo_424795

