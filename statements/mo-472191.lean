import Mathlib

/-!
# Is there an integral fusion category of the Ising type?

Source: https://mathoverflow.net/questions/472191
Credit: @chenyangsu

Question (S. Palcoux, base field `ℂ`): is there an integral braided fusion category of the
Ising type?

Following [EGNO, Section 8.27.3] and [DGNO, Definition 5.30], as quoted in the question, a
braided fusion category `C` is of the Ising type if

* `C` is weakly anisotropic: `C` has no nontrivial Tannakian subcategory that is stable under
  all braided autoequivalences of `C`;
* `C' = Vec`: the Müger center of `C` is trivial;
* `C_pt ∩ (C_pt)' = sVec`, where `C_pt` is the maximal pointed fusion subcategory of `C`.

The question remarks that this definition includes non-degeneracy and weak anisotropy. The
post does not say which answer it expects, and the question has no answer. `main` states
the affirmative polarity (existence) only as a way to pose the question. A proof of `main`
or of `¬ main` settles it. Background from the post: by [Nat, Theorem 4.1] such a category
cannot be weakly group-theoretical.

Mathlib has monoidal, rigid, braided, linear and abelian categories and the symmetric
monoidal category `FDRep ℂ G` of finite-dimensional complex representations of a group `G`,
but no fusion categories. The notions are written out below from those primitives.

* `IsFusionCategory` (EGNO Def. 4.1.1): a `ℂ`-linear abelian rigid monoidal category with
  bilinear tensor product, finite-dimensional Hom spaces, every object a finite direct sum of
  simple objects, finitely many simple objects up to isomorphism, and simple unit object
  (so `End(𝟙) = ℂ`).
* `IsIntegral`: `FPdim X ∈ ℤ` for every object. This is stated as the existence of a function
  `d : C → ℕ` that is invariant under isomorphism, additive on direct sums, multiplicative on
  tensor products and positive on simple objects. Such a `d` gives a character of the
  Grothendieck ring that is positive on the basis of simple objects. By the uniqueness of the
  Frobenius-Perron character (EGNO Prop. 3.3.6) it equals `FPdim`. Conversely `FPdim` is such
  a function when `C` is integral.
* `Centralizes X Y`: the double braiding `β_{Y,X} ∘ β_{X,Y}` is the identity of `X ⊗ Y`.
* `IsNondegenerate` (`C' = Vec`): every simple object that centralizes every object is `≅ 𝟙`.
* `IsInvertible X`: there is `Y` with `X ⊗ Y ≅ 𝟙` and `Y ⊗ X ≅ 𝟙` (EGNO Def. 2.11.1).
  `C_pt` is the fusion subcategory of direct sums of invertible objects, and its simple objects
  are the invertible objects. Since the double braiding is natural and compatible with direct
  sums, an object centralizes `C_pt` iff it centralizes every invertible object. So the simple
  objects of `C_pt ∩ (C_pt)'` are the invertible objects that centralize every invertible
  object.
* `PtCenterIsSVec` (`C_pt ∩ (C_pt)' = sVec`): up to isomorphism the simple objects of
  `C_pt ∩ (C_pt)'` are exactly `𝟙` and one object `f ≇ 𝟙` with `f ⊗ f ≅ 𝟙` and
  `β_{f,f} = -id`. This is braided equivalence with `sVec`: pointed braided fusion categories
  are classified by pre-metric groups `(A, q)` with `q(a) = β_{a,a}` (Joyal-Street, EGNO
  Section 8.4), and `sVec` is `(ℤ/2, q)` with `q(f) = -1`. (`β_{f,f} = id` would be
  `Rep(ℤ/2)`.)
* `IsTannakianSubcategory P`: the full subcategory with objects `P` is braided equivalent to
  `Rep(G)` for a finite group `G`, with its standard symmetric braiding (DGNO Def. 2.47(iv)). It is
  stated as: there is a `ℂ`-linear, additive, braided (strong) monoidal, fully faithful functor
  `F : FDRep ℂ G ⥤ C` whose essential image is `P`. Such an `F` is an equivalence of braided
  categories onto that full subcategory.
* `IsAutStable P`: every `ℂ`-linear additive braided monoidal autoequivalence `Φ` of `C` maps
  `P` into `P`. These `Φ` form the group of braided autoequivalences of `C`.
* `IsWeaklyAnisotropic` (DGNO Def. 5.16): every Tannakian subcategory stable under all
  braided autoequivalences is trivial, i.e. all of its simple objects are `≅ 𝟙` (it is `Vec`).

The category is taken with objects and morphisms in `Type`, as in `mo-434900`. This loses
nothing: a fusion category is determined up to equivalence by finite data (its F- and
R-symbols over `ℂ`), and all the properties above are invariant under braided equivalence.
Finite groups are likewise taken in `Type`.

References.
[DGNO] Drinfeld, Gelaki, Nikshych, Ostrik, On braided fusion categories I, Selecta Math. 16
(2010), 1-119.
[EGNO] Etingof, Gelaki, Nikshych, Ostrik, Tensor categories, AMS Math. Surveys Monogr. 205
(2015).
[Nat] Natale, The core of a weakly group-theoretical braided fusion category, Internat. J.
Math. 29 (2018), 1850012.
-/

open CategoryTheory MonoidalCategory Limits

namespace OMA.S_mo_472191

section

variable (C : Type) [Category.{0} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]

/-- Fusion category over `ℂ` (EGNO Def. 4.1.1). Given the instance arguments (`ℂ`-linear
abelian rigid monoidal, tensor product bilinear), it adds: finite-dimensional Homs,
semisimplicity, finitely many simple objects up to isomorphism, and a simple unit. -/
def IsFusionCategory : Prop :=
  letI : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  (∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)) ∧
  (∀ X : C, ∃ (n : ℕ) (S : Fin n → C), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S)) ∧
  (∃ (n : ℕ) (S : Fin n → C), ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)) ∧
  Simple (𝟙_ C)

/-- Integrality: Frobenius-Perron dimensions are integers. Equivalently, there is an
`ℕ`-valued dimension function that is isomorphism-invariant, additive, multiplicative and
positive on simple objects. By uniqueness of the FP character (EGNO Prop. 3.3.6) it is
`FPdim`. -/
def IsIntegral : Prop :=
  ∃ d : C → ℕ, (∀ X Y : C, Nonempty (X ≅ Y) → d X = d Y) ∧
    (∀ X Y : C, d (X ⊞ Y) = d X + d Y) ∧
    (∀ X Y : C, d (X ⊗ Y) = d X * d Y) ∧
    (∀ X : C, Simple X → 0 < d X)

/-- Invertible object (EGNO Def. 2.11.1). -/
def IsInvertible (X : C) : Prop :=
  ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C) ∧ Nonempty (Y ⊗ X ≅ 𝟙_ C)

variable [BraidedCategory C]

/-- `X` centralizes `Y`: the double braiding `β_{Y,X} ∘ β_{X,Y}` is the identity. -/
def Centralizes (X Y : C) : Prop :=
  (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)

/-- `C' = Vec`: every simple object of the Müger center of `C` is isomorphic to `𝟙`. -/
def IsNondegenerate : Prop :=
  ∀ X : C, Simple X → (∀ Y : C, Centralizes C X Y) → Nonempty (X ≅ 𝟙_ C)

/-- `C_pt ∩ (C_pt)' = sVec`: up to isomorphism, the invertible objects that centralize
every invertible object are exactly `𝟙` and a fermion `f`
(`f ≇ 𝟙`, `f ⊗ f ≅ 𝟙`, `β_{f,f} = -id`). -/
def PtCenterIsSVec : Prop :=
  ∃ f : C, Simple f ∧ IsInvertible C f ∧
    (∀ Y : C, IsInvertible C Y → Centralizes C f Y) ∧
    ¬ Nonempty (f ≅ 𝟙_ C) ∧ Nonempty (f ⊗ f ≅ 𝟙_ C) ∧
    (β_ f f).hom = -𝟙 (f ⊗ f) ∧
    ∀ X : C, Simple X → IsInvertible C X →
      (∀ Y : C, IsInvertible C Y → Centralizes C X Y) →
      Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ f)

/-- `P` (a class of objects of `C`) is a Tannakian subcategory: it is the essential image of a
`ℂ`-linear additive braided monoidal fully faithful functor `FDRep ℂ G ⥤ C` for a finite
group `G`, so the full subcategory on `P` is braided equivalent to `Rep(G)`. -/
def IsTannakianSubcategory (P : C → Prop) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Finite G) (F : FDRep ℂ G ⥤ C) (_ : F.Braided)
    (_ : F.Additive) (_ : F.Linear ℂ) (_ : F.Full) (_ : F.Faithful),
    ∀ X : C, P X ↔ ∃ V : FDRep ℂ G, Nonempty (X ≅ F.obj V)

/-- `P` is stable under every braided autoequivalence of `C` (`ℂ`-linear, additive, braided
strong monoidal, and an equivalence of categories). -/
def IsAutStable (P : C → Prop) : Prop :=
  ∀ (Φ : C ⥤ C) (_ : Φ.Braided) (_ : Φ.Additive) (_ : Φ.Linear ℂ) (_ : Φ.IsEquivalence),
    ∀ X : C, P X → P (Φ.obj X)

/-- Weakly anisotropic (DGNO Def. 5.16): every Tannakian subcategory of `C` that is stable
under all braided autoequivalences is trivial (all of its simple objects are `≅ 𝟙`). -/
def IsWeaklyAnisotropic : Prop :=
  ∀ P : C → Prop, IsTannakianSubcategory C P → IsAutStable C P →
    ∀ X : C, P X → Simple X → Nonempty (X ≅ 𝟙_ C)

/-- Ising type (EGNO 8.27.3, DGNO Def. 5.30): weakly anisotropic, `C' = Vec` and
`C_pt ∩ (C_pt)' = sVec`. -/
def IsIsingType : Prop :=
  IsWeaklyAnisotropic C ∧ IsNondegenerate C ∧ PtCenterIsSVec C

end

/-- MO 472191 (open; existence polarity): there is an integral braided fusion category over
`ℂ` of the Ising type. -/
theorem main :
    ∃ (C : Type) (_ : Category.{0} C) (_ : Abelian C) (_ : Linear ℂ C)
      (_ : MonoidalCategory C) (_ : MonoidalPreadditive C) (_ : MonoidalLinear ℂ C)
      (_ : RigidCategory C) (_ : BraidedCategory C),
      IsFusionCategory C ∧ IsIntegral C ∧ IsIsingType C := by
  sorry

end OMA.S_mo_472191
