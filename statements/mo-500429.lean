import Mathlib

/-!
# Eilenberg–Moore spectral sequence for differential graded algebras

Source: https://mathoverflow.net/questions/500429

The post asks about the two gradings of Tor and Ext over a graded cohomology ring.
We formalize its explicit Ext claim for a commutative unital ring `R` in degree zero:

  `Ext_R^{p,q}(H^*(M), H^*(N)) ≃ ⨁_{i+j=q} Ext_R^p(H^i(M), H^j(N))`.

Here `p : ℕ` is the derived functor degree and `i, j, q : ℤ` are cohomological
degrees. With the degree convention in the comments, a map of internal degree `q`
sends degree `i` to degree `i + q`. Thus graded Ext in bidegree `(p,q)` is
ordinary degree-`p` Ext in the category of graded modules, with target component
at `i` given by `N (i + q)`. We retain the sum index `i + j = q` on the
right-hand side as posted. The asserted equality is interpreted as an additive
isomorphism.

Since `R` is in degree zero, graded modules are arbitrary families of
`R`-modules indexed by `ℤ`. Each such family is the cohomology of a cochain
complex with zero differential. There is no boundedness or finite support
assumption.
-/

namespace OMA.S_mo_500429

open CategoryTheory CategoryTheory.Abelian
open scoped DirectSum

/-- The category of integer-graded modules over a ring concentrated in degree zero. -/
abbrev GradedModules (R : Type) [CommRing R] :=
  Discrete ℤ ⥤ ModuleCat.{0} R

instance gradedModulesHasExt (R : Type) [CommRing R] :
    HasExt.{1} (GradedModules R) :=
  HasExt.standard _

/-- Ext in the graded category, using maps of internal degree `q`. -/
abbrev GradedExt {R : Type} [CommRing R] (M N : ℤ → ModuleCat.{0} R)
    (p : ℕ) (q : ℤ) :=
  Ext (Discrete.functor M) (Discrete.functor (fun i => N (i + q))) p

theorem main :
    ∀ (R : Type) [CommRing R] (M N : ℤ → ModuleCat.{0} R) (p : ℕ) (q : ℤ),
      Nonempty (GradedExt M N p q ≃+
        (⨁ ij : {ij : ℤ × ℤ // ij.1 + ij.2 = q}, Ext (M ij.1.1) (N ij.1.2) p)) := by
  sorry

end OMA.S_mo_500429
