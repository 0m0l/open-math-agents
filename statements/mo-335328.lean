import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Intrinsic volumes by a single signed Lebesgue integral

Source: https://mathoverflow.net/questions/335328
Credit: @siddsg7. Background on Steiner's formula and intrinsic volumes:
https://arxiv.org/abs/1810.12412

The question asks for a simpler integral for well-structured sets. Use
the tube-coefficient convention. For a compact set with polynomial
parallel volume P below radius R, the j-th coefficient is the volume
of the j-dimensional unit ball times the intrinsic volume of index
n-j. This includes e.g. compact convex bodies and smooth compact
embedded submanifolds without boundary below the tube radius. We take
the polynomial tube law as the definition of the class, without
reproving a tube theorem or assuming such a law for arbitrary subsets.

Choose any n+1 distinct radii in (0,R). For the j-th coefficient the
integrand is a step function of distance alone. Add weight i whenever
the point lies within radius i, then divide the integral by the above
unit-ball volume for the conventional intrinsic volume. No section
topology or derivatives are needed. The same precomputed weights give
a sharp error interval from independent absolute errors on the tube
volumes. Sharpness refers to measurement errors, which can have either
sign independently, even if the reported samples lose monotonicity.
-/

namespace OMA.S_mo_335328
noncomputable section
open MeasureTheory Metric Polynomial
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Data (n : ℕ) := Fin (n+1) → ℝ
variable {n : ℕ}

def samples (A : Set (Space n)) (v : Data n) : Data n :=
  fun i => volume.real (cthickening (v i) A)

def weight (v : Data n) (j : ℕ) (i : Fin (n+1)) : ℝ :=
  (Lagrange.basis Finset.univ v i).coeff j

def shell (A : Set (Space n)) (v : Data n) (j : ℕ) (x : Space n) : ℝ :=
  ∑ i, (cthickening (v i) A).indicator (fun _ => weight v j i) x

def estimate (v : Data n) (j : ℕ) (y : Data n) : ℝ :=
  ∑ i, y i * weight v j i

def radius (v : Data n) (j : ℕ) (e : Data n) : ℝ :=
  ∑ i, e i * |weight v j i|

def Claim : Prop :=
  ∀ (n : ℕ) (A : Set (Space n)) (R : ℝ) (P : ℝ[X]), IsCompact A →
    P.natDegree ≤ n →
    (∀ t ∈ Set.Ioo 0 R, volume.real (cthickening t A) = P.eval t) →
    ∀ v : Data n, Function.Injective v → (∀ i, v i ∈ Set.Ioo 0 R) →
    ∀ j ≤ n, (∫ x, shell A v j x) = P.coeff j ∧
      estimate v j (samples A v) = P.coeff j ∧
      ∀ e : Data n, (∀ i, 0 ≤ e i) →
        IsGreatest {b : ℝ | ∃ y : Data n, (∀ i, |y i - samples A v i| ≤ e i) ∧
          b = |estimate v j y - P.coeff j|} (radius v j e)
end
theorem main : Claim := by
  sorry
end OMA.S_mo_335328
