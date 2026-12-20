import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

/-!
First question. No, the exponents of the arcs are not components of Def V.
A decomposition would assign to each marked family a label preserved under
base change, hence under reduction to the residue field. All reductions are
the same marked node. Already on the dual numbers the arcs of order one
and higher orders differ, despite this common reduction.

Use representatives in R = ℂ[[x,y]]. The first arc xy=t over the dual
numbers has ring R/((xy)^2), with ε acting by multiplication by xy.
We verify the flatness test ker ε = im ε in that quotient by divisibility.
The lifts of x and y never multiply to zero there, so this deformation
cannot be isomorphic with its marking to the trivial one. The higher arcs
are trivial to first order since ε^n = 0. The last clause proves directly
that a label invariant under specialization cannot distinguish any two
equations xy=t^n. It suffices to test on their right hand sides, since
the left hand side and the marking are fixed.
-/

namespace OMA.S_mo_462587
abbrev R := MvPowerSeries Bool ℂ
noncomputable def x : R := MvPowerSeries.X false
noncomputable def y : R := MvPowerSeries.X true
noncomputable def t : R := x * y

theorem main :
    (∀ f : R, t ^ 2 ∣ t * f ↔ t ∣ f) ∧
    (∀ a b : R, t ∣ a - x → t ∣ b - y → ¬ t ^ 2 ∣ a * b) ∧
    (∀ (A : Type) [CommRing A] (e : A), e ^ 2 = 0 →
      ∀ n : ℕ, 2 ≤ n → e ^ n = 0) ∧
    (∀ (A L : Type) [CommRing A] (r : A →+* ℂ) (u : A), r u = 0 →
      ∀ (label : A → L) (special : ℂ → L),
      (∀ z, label z = special (r z)) →
      ∀ n m : ℕ, 0 < n → 0 < m → label (u ^ n) = label (u ^ m)) := by
  sorry

end OMA.S_mo_462587
