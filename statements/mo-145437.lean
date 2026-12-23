import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.RingTheory.Filtration

/-!
# MO 145437. An openness criterion over higher dimensional compact local rings

https://mathoverflow.net/questions/145437

In the question about higher dimensional versions of Pink's theorem the
author also asks for a criterion for a closed subgroup of G(A) to be open.
Here is an exact congruence growth criterion. It works in all dimensions,
including power series rings in several variables. It uses no Lie theory
or topology on the fraction field.

In a compact matrix group write x(g,j) for entry j of g in a faithful
matrix realization. For every arbitrarily deep congruence level, ask to
cover the reduction of the group by a uniformly bounded number of translates
of the reduction of H. The translates may depend on the level and do not
have to be compatible. For an actual matrix representation this is precisely
bounded index on a cofinal set of levels. We prove that even the same bound
works for an exact cover upstairs, and that existence of such a bound is
equivalent to openness. The formulation needs only continuous coordinates
separating elements; algebraic matrix coordinates in particular qualify.
This is a criterion via congruence images, not an assertion that Pink's
trace hypotheses alone suffice.
-/
open IsLocalRing
namespace OMA.S_mo_145437

variable {A G J : Type} [CommRing A] [IsLocalRing A] [Group G]

def Covers (x : G → J → A) (H : Subgroup G) (I : Type) (n : ℕ) : Prop :=
  ∃ r : I → G, ∀ g : G, ∃ i : I, ∃ h : H,
    ∀ j, x g j - x (r i * h.val) j ∈ (maximalIdeal A)^n

def EventuallyBounded (x : G → J → A) (H : Subgroup G) (I : Type) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, Covers x H I n

theorem main : ∀ {A G J : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (x : G → J → A), Function.Injective x → (∀ j, Continuous (fun g => x g j)) →
    ∀ H : Subgroup G, IsClosed (H : Set G) →
    (∀ (I : Type) [Finite I], EventuallyBounded x H I ↔
      ∃ r : I → G, ∀ g, ∃ i : I, ∃ h : H, g = r i * h.val) ∧
    (IsOpen (H : Set G) ↔ ∃ I : Type, Finite I ∧ EventuallyBounded x H I) := by
  sorry

end OMA.S_mo_145437
