import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Finding a generated algebra in a prescribed linear subspace

Source: https://mathoverflow.net/questions/90325 (Kim Morrison).
Formalization and projection criterion: QYshen-0521.

The question asks for a numerical method to locate generators in a complex
linear space V, explicitly allowing restriction to self-adjoint generators.
For the unital algebra ℂ[x], a scalar generator is uninformative whenever
the identity belongs to V. For a genuinely non-scalar generator the test
is a search for a nonzero, proper orthogonal projection in V. Without the
unit, the test for a nonzero generator is a search for any nonzero
orthogonal projection in V. The latter convention only uses polynomials
with zero constant coefficient, written as X times an arbitrary polynomial.

Thus the only nonlinear feasibility equations in either search are P²=P,
and the additional equations P*=P and P∈V are real linear. One may search
numerically over unitary conjugates of a coordinate projection, minimizing
distance to V in the operator norm. Every orthogonal projection occurs
in this search. The minimum is attained; it is zero exactly when the
orbit contains a projection in V. The distance between projections at two
unitaries is at most twice their operator-norm distance. Finite ε-nets
exist, and a best sampled unitary returns a projection whose objective is
within 2ε of the objective at every unitary. The ambient matrix model includes finite direct sums of matrix
algebras by taking block-diagonal subspaces.
-/

namespace OMA.S_mo_90325

open scoped Matrix.Norms.L2Operator

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

def NonScalar {n : ℕ} (x : Mat n) : Prop :=
  ∀ z : ℂ, x ≠ algebraMap ℂ (Mat n) z

def Projection {n : ℕ} (p : Mat n) : Prop := p.IsHermitian ∧ p * p = p

noncomputable def candidate {n : ℕ} (s : Finset (Fin n)) (u : unitary (Mat n)) : Mat n :=
  Unitary.conjStarAlgAut ℂ (Mat n) u (Matrix.diagonal (fun i => if i ∈ s then 1 else 0))

noncomputable def err {n : ℕ} (V : Submodule ℂ (Mat n)) (s : Finset (Fin n))
    (u : unitary (Mat n)) : ℝ := Metric.infDist (candidate s u) (V : Set (Mat n))

theorem main : ∀ (n : ℕ) (V : Submodule ℂ (Mat n)),
    (((∃ x : Mat n, x.IsHermitian ∧ NonScalar x ∧
      ∀ f : Polynomial ℂ, Polynomial.aeval x f ∈ V) ↔
      (1 : Mat n) ∈ V ∧ ∃ p : Mat n, p ∈ V ∧ Projection p ∧ p ≠ 0 ∧ p ≠ 1) ∧
    ((∃ x : Mat n, x.IsHermitian ∧ x ≠ 0 ∧
      ∀ f : Polynomial ℂ, x * Polynomial.aeval x f ∈ V) ↔
      ∃ p : Mat n, p ∈ V ∧ Projection p ∧ p ≠ 0)) ∧
    (∀ p : Mat n, Projection p ↔ ∃ (s : Finset (Fin n)) (u : unitary (Mat n)),
      candidate s u = p) ∧
    (∀ s : Finset (Fin n), ∃ u : unitary (Mat n), (∀ w, err V s u ≤ err V s w) ∧
      (err V s u = 0 ↔ ∃ w, candidate s w ∈ V)) ∧
    (∀ (s : Finset (Fin n)) (u w : unitary (Mat n)),
      dist (candidate s u) (candidate s w) ≤ 2 * dist (u : Mat n) (w : Mat n)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : Finset (unitary (Mat n)), ∀ u : unitary (Mat n),
      ∃ w ∈ N, dist (w : Mat n) (u : Mat n) < ε) ∧
    (∀ (s : Finset (Fin n)) (N : Finset (unitary (Mat n))) (ε : ℝ),
      (∀ u : unitary (Mat n), ∃ w ∈ N, dist (w : Mat n) (u : Mat n) < ε) →
      ∃ w ∈ N, (∀ v ∈ N, err V s w ≤ err V s v) ∧ Projection (candidate s w) ∧
        ∀ u : unitary (Mat n), err V s w ≤ err V s u + 2 * ε) := by
  sorry

end OMA.S_mo_90325
