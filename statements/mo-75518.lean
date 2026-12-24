import Mathlib.LinearAlgebra.Trace
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Source: https://mathoverflow.net/questions/75518
Credit: @Kay0k1

Finite-cover Lefschetz formula for the torsion case. Take a normal
torsion-free subgroup of finite index stable under the involution, and
let G be the finite quotient. Use the invariant part of upstairs
cohomology for downstairs cohomology. E and O collect the even and odd
degrees (omit degree zero for the reduced convention of the question).
The lifted action need only preserve invariants, so it can normalize
rather than centralize G.

The downstairs Lefschetz number equals the average of the upstairs
Lefschetz numbers for all twisted lifts. Thus any upstairs fixed point
formula applies termwise, without requiring a free finite group action.
This proves the transfer step, not the geometric comparison with
invariants or the individual upstairs fixed point theorems.
-/

namespace OMA.S_mo_75518

variable {K G V : Type} [Field K] [Group G] [AddCommGroup V] [Module K V]

def fixed (r : G →* Module.End K V) : Submodule K V where
  carrier := {x | ∀ g, r g x = x}
  add_mem' := by
    intro x y hx hy g
    rw [map_add,hx g,hy g]
  zero_mem' := fun g => map_zero (r g)
  smul_mem' := by
    intro a x hx g
    rw [map_smul,hx g]

theorem main :
    ∀ (K G E O : Type) [Field K] [Group G] [Fintype G]
      [AddCommGroup E] [Module K E] [FiniteDimensional K E]
      [AddCommGroup O] [Module K O] [FiniteDimensional K O],
      (Fintype.card G : K) ≠ 0 →
      ∀ (r : G →* Module.End K E) (s : G →* Module.End K O)
        (T : Module.End K E) (U : Module.End K O)
        (ht : ∀ x ∈ fixed r, T x ∈ fixed r)
        (hu : ∀ x ∈ fixed s, U x ∈ fixed s),
      LinearMap.trace K _ (T.restrict ht) - LinearMap.trace K _ (U.restrict hu) =
        (Fintype.card G : K)⁻¹ * ∑ g : G,
          (LinearMap.trace K E (T * r g) - LinearMap.trace K O (U * s g)) := by
  sorry

end OMA.S_mo_75518
