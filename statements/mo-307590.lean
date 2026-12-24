import Mathlib

/-!
# Convolution of sheaves on R

Source: https://mathoverflow.net/questions/307590
Asked by Convolution confusion
Credit: @evnsnclr

The proposed isomorphism says that the convolution of the constant sheaf
on (a,b), extended by zero, with the constant sheaf on [0,∞), extended by
zero, is the constant sheaf on [a,∞), extended by zero and placed in
cohomological degree 1.

The opening paragraph specifies the real line as a topological group and an
arbitrary base field. We use sheaves of modules over that field. The real
line and its relevant subspaces are universe-lifted to match the coefficient
universe. We take a < b, as intended by the computation for t > b, which
calls the fiber support a nonempty open interval (A,B) with A < B.

The sentence giving the compactly supported fiber cohomology specifies
convolution by the derived proper-support direct image under addition.
For this pair of sheaves, we compute that direct image using the
compactification (a,b) × [0,∞) ⊂ [a,b] × [0,∞) over the real line.
The coordinate change (x,y) ↦ (x,x+y) makes addition on the larger strip
the projection of a closed subset of [a,b] × ℝ, so it is proper. The
exterior product, extended by zero to the larger strip, is the kernel of
restriction of the constant sheaf to {a,b} × [0,∞), the closed complement
of (a,b) × [0,∞) in the strip. We apply ordinary direct image to an
injective resolution of that kernel. On the right we use the direct
image along the closed inclusion of [a,∞). The displayed shift [-1] places
this sheaf in degree 1 under the cohomological convention.

An exact rational-arithmetic check with a = 1 and b = 3 compared the strip
intersections for t = 0, 1, 2, 3, 4 with the geometric fiber description.
The first-coordinate sets are ∅, {1}, [1,2], [1,3], [1,3], respectively.
Removing the two vertical edges leaves ∅, ∅, (1,2], (1,3), (1,3).
At t = 1 this yields a zero stalk on the left, whereas the
proposed closed ray has stalk k in degree 1. The endpoint correction is
https://mathoverflow.net/questions/307590#comment765274_307590.

Not stated here: the separate pointwise stalk table, since the proposed
isomorphism is the central convolution claim.
-/

namespace OMA.S_mo_307590

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

abbrev ModuleSheaf (k : Type u) [Field k] (X : TopCat.{u}) :=
  X.Sheaf (ModuleCat.{u} k)

noncomputable def constantCoefficients (k : Type u) [Field k] (X : TopCat.{u}) :
    ModuleSheaf k X :=
  (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj (ModuleCat.of k k)

noncomputable def restrictConstant (k : Type u) [Field k] {X Y : TopCat.{u}}
    (f : X ⟶ Y) :
    constantCoefficients k Y ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{u} k) f).obj (constantCoefficients k X) :=
  let coeff := ModuleCat.of k k
  let preimage := (Opens.map f).op
  ((sheafificationAdjunction (Opens.grothendieckTopology Y) (ModuleCat.{u} k)).homEquiv
    ((Functor.const (Opens Y)ᵒᵖ).obj coeff) _).symm
    ((Functor.constCompWhiskeringLeftIso (Opens Y)ᵒᵖ preimage).inv.app coeff ≫
      Functor.whiskerLeft preimage
        (toSheafify (Opens.grothendieckTopology X) ((Functor.const (Opens X)ᵒᵖ).obj coeff)))

abbrev realLine := TopCat.of (ULift.{u} ℝ)

abbrev strip (a b : ℝ) := TopCat.of
  (ULift.{u} {p : ℝ × ℝ // p.1 ∈ Set.Icc a b ∧ p.2 ∈ Set.Ici 0})

abbrev boundary (a b : ℝ) := TopCat.of
  {p : strip.{u} a b // p.down.val.1 = a ∨ p.down.val.1 = b}

def boundaryInclusion (a b : ℝ) : boundary.{u} a b ⟶ strip.{u} a b :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

def stripAddition (a b : ℝ) : strip.{u} a b ⟶ realLine.{u} :=
  TopCat.ofHom ⟨fun p => ULift.up (p.down.val.1 + p.down.val.2),
    continuous_uliftUp.comp
      ((continuous_fst.add continuous_snd).comp
        (continuous_subtype_val.comp continuous_uliftDown))⟩

abbrev closedRay (a : ℝ) := TopCat.of {t : realLine.{u} // a ≤ t.down}

def rayInclusion (a : ℝ) : closedRay.{u} a ⟶ realLine.{u} :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

noncomputable def stripSheaf (k : Type u) [Field k] (a b : ℝ) :
    ModuleSheaf k (strip.{u} a b) :=
  kernel (restrictConstant k (boundaryInclusion a b))

noncomputable def closedRaySheaf (k : Type u) [Field k] (a : ℝ) :
    ModuleSheaf k realLine.{u} :=
  (TopCat.Sheaf.pushforward (ModuleCat.{u} k) (rayInclusion a)).obj
    (constantCoefficients k (closedRay a))

noncomputable instance derivedRealLine (k : Type u) [Field k] :
    HasDerivedCategory (ModuleSheaf k realLine.{u}) :=
  HasDerivedCategory.standard _

noncomputable def convolution (k : Type u) [Field k] (a b : ℝ) :
    DerivedCategory (ModuleSheaf k realLine.{u}) :=
  DerivedCategory.Q.obj
    (((TopCat.Sheaf.pushforward (ModuleCat.{u} k) (stripAddition a b)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj
      ((injectiveResolution (stripSheaf k a b)).cocomplex.extend ComplexShape.embeddingUpNat))

theorem main : ∀ (k : Type u) [Field k] (a b : ℝ), a < b →
    Nonempty (convolution k a b ≅
      (DerivedCategory.singleFunctor (ModuleSheaf k realLine.{u}) 1).obj
        (closedRaySheaf k a)) := by
  sorry

end OMA.S_mo_307590
