import Mathlib

/-!
# Is there excision for fppf cohomology?

Source: https://mathoverflow.net/questions/122550
Asker: Kestutis Cesnavicius
Credit: @evnsnclr

For an fppf morphism that is an isomorphism over a closed subscheme, is
the canonical restriction on fppf cohomology with supports an isomorphism
in every degree?

The sentence `let f be fppf` uses the asker's convention that f is
faithfully flat and locally of finite presentation
(https://msp.org/ant/2017/11-9/ant-v11-n9-p02-s.pdf#page=7).
The sentence defining Z' as the preimage uses the scheme-theoretic fiber
product, with its projections to Z and X'. The stated inclusion of
complements is kept explicitly.

In `Let F be a sheaf on X_fppf`, X_fppf is the big site of X-schemes
with jointly surjective flat locally finitely presented covers, as in
Česnavičius, Topology on cohomology of local fields, Notation and conventions
(https://doi.org/10.1017/fms.2015.18). The wording `cohomology groups with
supports` calls for abelian sheaves and all nonnegative degrees.

For an open immersion U → T over X, write Q for the cokernel of the map
from the free abelian sheaf on the representable U to the one on T.
By Yoneda, Hom(Q, F) is the kernel of F(T) → F(U), the sections vanishing
on U as in the question. Ext in the second variable gives its right
derived groups. The big site over X' is the slice at X' of the big site
over X. Restriction to this slice is the pullback of F and preserves
injectives. Its left adjoint takes objectwise direct sums over maps
to X' and then sheafifies, both exact operations on abelian groups or
presheaves, respectively. Thus the target Ext group, computed over X
using U' → X', gives cohomology with
supports on X' with coefficients in f*F. The map is precomposition with
the cokernel map induced by the square of open complements. Bijectivity
of this additive map is the requested isomorphism.

Not stated here: the separate question in the final sentence about the
essential image of pushforward from Z.

Controls in degree zero: for disjoint unions of one to three spectra of
an algebraically closed field, compared pullback on supported sections
with all supported sections on the source of f. Enumerated coefficients
in ℤ/2 and ℤ/3, all supports, and fiber sizes one to three away from the
support. All 168 cases matched, including 68 with nonempty proper support
and a repeated fiber away from the support. For a map with a non-étale
fiber off the support, also enumerated additive sections for the ring
map 𝔽₂ × 𝔽₂ → 𝔽₂ × 𝔽₂[ε]/(ε²), with support on the first component.
Pullback matched the two supported sections on each side.
-/

namespace OMA.S_mo_122550

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u

abbrev FppfAb (X : Scheme.{u}) :=
  Sheaf (Scheme.fppfTopology.over X) AddCommGrpCat.{u + 1}

instance (X : Scheme.{u}) : HasExt.{u + 2} (FppfAb X) :=
  HasExt.standard _

def complement {X Z : Scheme.{u}} (z : Z ⟶ X) [IsClosedImmersion z] : X.Opens :=
  ⟨(Set.range z)ᶜ, z.isClosedEmbedding.isClosed_range.isOpen_compl⟩

noncomputable def freeRepresentable (X : Scheme.{u}) : Over X ⥤ FppfAb X :=
  uliftYoneda.{u + 1} ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf _ _

noncomputable def supportObject {X : Scheme.{u}} {U T : Over X} (j : U ⟶ T) :
    FppfAb X :=
  cokernel ((freeRepresentable X).map j)

noncomputable def supportObjectMap {X : Scheme.{u}} {U' T' U T : Over X}
    (j' : U' ⟶ T') (j : U ⟶ T) (a : U' ⟶ U) (b : T' ⟶ T)
    (h : j' ≫ b = a ≫ j) : supportObject j' ⟶ supportObject j :=
  cokernel.map _ _ ((freeRepresentable X).map a) ((freeRepresentable X).map b)
    (by simp only [← Functor.map_comp, h])

noncomputable def supportRestriction {X : Scheme.{u}} {U' T' U T : Over X}
    (j' : U' ⟶ T') (j : U ⟶ T) (a : U' ⟶ U) (b : T' ⟶ T)
    (h : j' ≫ b = a ≫ j) (F : FppfAb X) (i : ℕ) :
    Ext (supportObject j) F i →+ Ext (supportObject j') F i :=
  (Ext.mk₀ (supportObjectMap j' j a b h)).precomp F (zero_add i)

noncomputable def excisionMap {X X' : Scheme.{u}} (f : X' ⟶ X)
    (U : X.Opens) (F : FppfAb X) (i : ℕ) :=
  let U' := f ⁻¹ᵁ U
  let T := Over.mk (𝟙 X)
  let T' := Over.mk f
  let S := Over.mk U.ι
  let S' := Over.mk (U'.ι ≫ f)
  let j : S ⟶ T := Over.homMk U.ι (Category.comp_id _)
  let j' : S' ⟶ T' := Over.homMk U'.ι rfl
  let a : S' ⟶ S := Over.homMk (f ∣_ U) (morphismRestrict_ι f U)
  let b : T' ⟶ T := Over.homMk f (Category.comp_id _)
  supportRestriction j' j a b (by
    ext
    exact (morphismRestrict_ι f U).symm) F i

theorem main :
    ∀ {X X' Z : Scheme.{u}} (f : X' ⟶ X) [Flat f] [LocallyOfFinitePresentation f]
      [Surjective f] (z : Z ⟶ X) [IsClosedImmersion z]
      [IsIso (pullback.fst z f)],
      f '' (Set.range (pullback.snd z f : pullback z f ⟶ X'))ᶜ ⊆ (Set.range z)ᶜ →
      ∀ (F : FppfAb X) (i : ℕ), Function.Bijective (excisionMap f (complement z) F i) := by
  sorry

end OMA.S_mo_122550
