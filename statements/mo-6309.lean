import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
Source: https://mathoverflow.net/questions/6309
Credit: @Kay0k1

Obstruction to patching exact quadratic time-one models on a fixed
standard torus. A real matrix descends to a torus endomorphism only
if it takes the integer lattice into itself. Even this weaker condition
forces a continuous family on a connected patch to be constant.
For H(q,p)=a p^2/2 the time-t shear solves Hamilton's equations;
its time-one map preserves equivalence modulo the lattice iff a is
integral, and always fixes a nonzero vector, excluding hyperbolicity.
Thus neither existence nor Anosov behavior follows from quadraticity.
No statistical approximation or changing-lattice model is considered.
-/

namespace OMA.S_mo_6309

def congruent (x y : ℝ × ℝ) : Prop :=
  (∃ m : ℤ, x.1 - y.1 = m) ∧ (∃ n : ℤ, x.2 - y.2 = n)

noncomputable def shear (a : ℝ) (x : ℝ × ℝ) := (x.1 + a * x.2, x.2)

theorem main :
    (∀ (X : Type) [TopologicalSpace X] [PreconnectedSpace X]
      (ι : Type) [Fintype ι] (A : X → ι → ι → ℝ),
      (∀ i j, Continuous (fun x => A x i j)) →
      (∀ x i (v : ι → ℤ), ∃ k : ℤ, ∑ j, A x i j * v j = (k : ℝ)) →
      ∀ x y, A x = A y) ∧
    (∀ a : ℝ, ((∀ x y, congruent x y → congruent (shear a x) (shear a y)) ↔
      ∃ k : ℤ, a = k) ∧ ∃ v : ℝ × ℝ, v ≠ 0 ∧ shear a v = v) := by
  sorry

end OMA.S_mo_6309
