import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Lattice.Fold

/-!
Source: https://mathoverflow.net/questions/484566
Credit: @Kay0k1

Reduced convention. The issue is that a free dual need not give a
finite cell splitting. This is the p-inversion obstruction in the
E-module homotopy category, formulated solely in its additive Hom groups.
Let X be E smashed with reduced BC for a nontrivial finite p-group C.
For E such as p-complete periodic K-theory the inputs are:

* Maps from each suspension of E to X are elementwise p-power torsion
  (reduced BC vanishes after inverting p, and E is compact as E-module).
* Maps from X to E contain a class of infinite p-height in the sense
  that no power of p kills it (positive free rank of reduced cohomology).

We prove the stronger conclusion that X is not even a retract of a finite
sum of suspensions. A proposed retraction would express the identity as
a finite sum of composites. We bound the exponent of every dual class
uniformly from any such expression. A, B, D and H are respectively
maps into X from the summands, maps back, endomorphisms of X, and maps
from X to E. Only additivity in the variable used is required.
The stable inputs above are hypotheses, not formal computations of spectra.
-/

namespace OMA.S_mo_484566

theorem main :
    ∀ (p : ℕ) (I : Type) [Fintype I]
      (A B : I → Type) [∀ i, AddCommGroup (A i)]
      (D H : Type) [AddCommGroup D] [AddCommGroup H]
      (compose : ∀ i, B i → (A i →+ D)) (pre : H → (D →+ H))
      (idX : D), (∀ h, pre h idX = h) →
      (∀ i (a : A i), ∃ n : ℕ, (p ^ n) • a = 0) →
      ((∃ (a : ∀ i, A i) (b : ∀ i, B i), ∑ i, compose i (b i) (a i) = idX) →
        ∃ n : ℕ, ∀ h : H, (p ^ n) • h = 0) ∧
      ((∃ h : H, ∀ n : ℕ, (p ^ n) • h ≠ 0) →
        ∀ (a : ∀ i, A i) (b : ∀ i, B i), ∑ i, compose i (b i) (a i) ≠ idX) := by
  sorry

end OMA.S_mo_484566
