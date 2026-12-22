import Mathlib.Topology.Maps.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith

/-!
# MO 339717. Direction of the specialization order for HN types

Use the usual upper-convex-envelope definition of the HN polygon on
a smooth projective curve. Its heights at integer abscissas are prefix
sums of the decreasing slopes repeated with rank. All subsheaf points
lie below it. Each corner is attained by a filtration step. Indeed the
intersections of a subsheaf with the filtration give subsheaves of the
semistable quotients, each of degree at most its rank times the
corresponding slope. Saturation only increases degree.

Work on the underlying topological space S of the rank n, degree D
moduli stack (or any family). Q(k,d) is the relative Quot space of
quotients with kernel of rank k and degree d; allow torsion in the
quotient. Nonintegral d gives the empty space. The only geometric
input is closedness of the forgetful maps: they are projective by
the relative Quot theorem for a fixed Hilbert polynomial. In particular
we do not assume any specialization of subbundles or of polygons.

A vertex of the generic polygon forces a single Quot image containing
the entire stratum. Between vertices the comparison is obtained by
discrete concavity. The final differences are precisely the tail sums
asked for. Rank and degree can be fixed since they are locally constant.
-/

open Finset

namespace OMA.S_mo_339717

def height (q : ℕ → ℚ) (k : ℕ) := ∑ i ∈ range k, q i

def stratum {S : Type} {Q : ℕ → ℚ → Type}
    (forget : ∀ k d, Q k d → S) (n : ℕ) (D : ℚ) (q : ℕ → ℚ) : Set S :=
  {x | height q n = D ∧
    (∀ i, i+1 < n → q (i+1) ≤ q i) ∧
    (∀ k, k ≤ n → ∀ d, x ∈ Set.range (forget k d) → d ≤ height q k) ∧
    (∀ i, i+1 < n → q (i+1) < q i →
      x ∈ Set.range (forget (i+1) (height q (i+1))))}

theorem main : ∀ (S : Type) [TopologicalSpace S]
    (Q : ℕ → ℚ → Type) [∀ k d, TopologicalSpace (Q k d)]
    (forget : ∀ k d, Q k d → S), (∀ k d, IsClosedMap (forget k d)) →
    ∀ (n : ℕ) (D : ℚ) (p q : ℕ → ℚ),
    (stratum forget n D p ∩ closure (stratum forget n D q)).Nonempty →
    height p n = height q n ∧
    ∀ k, k ≤ n → height q k ≤ height p k ∧
      height p n - height p k ≤ height q n - height q k := by
  sorry

end OMA.S_mo_339717
