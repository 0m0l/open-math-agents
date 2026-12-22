import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# Cohomology of root data
Source: https://mathoverflow.net/questions/298877

A root datum is represented by Mathlib's integral root pairing on two finite free
lattices, with a finite root index set. Semisimplicity says that the root lattice
has full rational span, expressed integrally by requiring a nonzero multiple of
every character to lie in the root lattice. This covers reduced and nonreduced
data of every isogeny type. The coefficient module is the cocharacter lattice with
the usual left Weyl action, dual to the inverse action on characters.

This gives a uniform computation in every degree. Degree zero vanishes.
In degree `n + 1`, form the single integer matrix of the inhomogeneous
differential from degree `n` to degree `n + 1`, using any cocharacter basis.
The answer is the subgroup killed by the Weyl group order in the cokernel
of this matrix. A Smith reduction of this matrix gives the cyclic factors. Each
nonzero diagonal entry contributes a cyclic factor whose order is the gcd of
its absolute value and the Weyl group order. Free cokernel coordinates give
trivial factors. The formula also applies to the rank-zero datum.
-/

namespace OMA.S_mo_298877

open CategoryTheory

/-- The left action on the cocharacter lattice takes the transpose of the inverse
character action. -/
noncomputable def cocharacters {ι X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing ι ℤ X Y) : Rep ℤ P.weylGroup :=
  Rep.of (P.weylGroupCorootRep.comp
    { toFun := fun w => P.weylGroup.equivOp w⁻¹
      map_one' := by rw [inv_one]; rfl
      map_mul' := by intro a b; rw [mul_inv_rev]; rfl })

/-- The cokernel of the matrix that takes degree-`n` cochains to degree-`n + 1`
cochains. Its calculation uses only the Weyl group multiplication table and
the integral cocharacter action. -/
noncomputable abbrev differentialCokernel {G : Type} [Group G] (A : Rep ℤ G) (n : ℕ) :=
  (CategoryTheory.Limits.cokernel (inhomogeneousCochains.d A n) : ModuleCat.{0} ℤ)

theorem main :
    ∀ {ι X Y : Type} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootPairing ι ℤ X Y),
    (∀ x : X, ∃ a : ℤ, a ≠ 0 ∧ a • x ∈ Submodule.span ℤ (Set.range P.root)) →
    Finite P.weylGroup ∧
    Subsingleton (groupCohomology (cocharacters P) 0) ∧
    ∀ n : ℕ, Nonempty
      (groupCohomology (cocharacters P) (n + 1) ≃+
        AddSubgroup.torsionBy (differentialCokernel (cocharacters P) n)
          (Nat.card P.weylGroup : ℤ)) := by
  sorry

end OMA.S_mo_298877
