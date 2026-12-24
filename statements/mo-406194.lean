import Mathlib.RepresentationTheory.Homological.Resolution
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.CategoryTheory.Abelian.Projective.Resolution
import Mathlib.Algebra.Module.Projective
import Mathlib.Tactic.Abel

/-!
# MO 406194. Fundamental cycle and dual in homogeneous bar coordinates

https://mathoverflow.net/questions/406194

Use the closed connected convention. Let P be augmented singular chains of the
universal cover. This is the projective resolution model of an aspherical
manifold: the deck group acts freely on lifted simplices and the cover is
contractible. Coinvariants are the chains downstairs. An oriented fundamental
cycle z generates top homology freely. The group of boundaries one degree lower
is projective as a subgroup of a free abelian group. These are the input data.
No map to or from the bar resolution and no orientation cocycle are inputs.

The target is Mathlib's standard resolution, i.e. the homogeneous bar resolution
with diagonal G-action on (n+1)-tuples and alternating deletion differential.
Compare the two resolutions by recursively lifting the identity of the trivial
module in both directions. This amounts to filling boundaries of previously
assigned faces on orbit representatives. Write f and g for the resulting maps
on coinvariants. Our cycle is f(z). To evaluate the dual on a tuple, take its
coinvariant generator x, remove a chosen linear filling of the boundary of g(x)
from g(x), then take its integral coordinate relative to z modulo boundaries.
We prove the resulting functional exists, is linear, vanishes on boundaries,
and takes the value one on f(z). The comparison carries f(z) back to z up to an
explicit boundary. The method uses no metric.
-/
noncomputable section
open CategoryTheory
namespace OMA.S_mo_406194

abbrev Chains := ChainComplex (ModuleCat.{0} ℤ) ℕ
abbrev Cover (G : Type) [Group G] := ProjectiveResolution (Rep.trivial ℤ G ℤ)
abbrev down {G : Type} [Group G] (P : Cover G) : Chains :=
  ((Rep.coinvariantsFunctor ℤ G).mapHomologicalComplex (ComplexShape.down ℕ)).obj P.complex
abbrev Bar (G : Type) [Group G] : Chains := down (Rep.standardResolution ℤ G)

def compareBar {G : Type} [Group G] (P : Cover G) : HomotopyEquiv (down P) (Bar G) :=
  (Rep.coinvariantsFunctor ℤ G).mapHomotopyEquiv
    (ProjectiveResolution.homotopyEquiv P (Rep.standardResolution ℤ G))

def HasProjectiveImage {R M N : Type} [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) : Prop := Module.Projective R f.range

def Fundamental (C : Chains) (n : ℕ) (z : C.X n) : Prop :=
  C.d n (n-1) z = 0 ∧ ∀ x : C.X n, C.d n (n-1) x = 0 →
    ∃! k : ℤ, ∃ y : C.X (n+1), x = k • z + C.d (n+1) n y

def Representatives {C D : Chains} (e : HomotopyEquiv C D) (n : ℕ) (z : C.X n) : Prop :=
  let b := e.hom.f n z
  D.d n (n-1) b = 0 ∧
  (∃ t : C.X (n+1), e.inv.f n b = z + C.d (n+1) n t) ∧
  ∃ (s : LinearMap.range (C.d n (n-1)).hom →+ C.X n) (w : D.X n →+ ℤ),
    (∀ y, C.d n (n-1) (s y) = y.val) ∧
    (∀ x : D.X n, ∃ y : C.X (n+1),
      e.inv.f n x - s ((C.d n (n-1)).hom.rangeRestrict (e.inv.f n x)) =
        w x • z + C.d (n+1) n y) ∧
    (∀ t : D.X (n+1), w (D.d (n+1) n t) = 0) ∧ w b = 1

theorem main : ∀ (G : Type) [Group G] (P : Cover G) (n : ℕ)
    (_hp : HasProjectiveImage ((down P).d n (n-1)).hom)
    (z : (down P).X n), Fundamental (down P) n z → Representatives (compareBar P) n z := by
  sorry

end OMA.S_mo_406194
