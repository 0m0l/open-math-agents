import Mathlib

/-!
# Is the Frobenius property invariant by Morita equivalence?

Source: https://mathoverflow.net/questions/434904
Credit: @chenyangsu

Question (S. Palcoux, base field `ℂ`). Following [ENO11], a spherical fusion category `C` over
`ℂ` has the Frobenius property if `FPdim(C) / FPdim(X)` is an algebraic integer for every
simple object `X` of `C`. Is the Frobenius property invariant by Morita equivalence?

The post recalls that [BP22, Cor. 4.10] shows: the Frobenius property holds for every
spherical fusion category over `ℂ` iff it is invariant by Morita equivalence. So the question
is equivalent to [ENO11, Question 1], which contains Kaplansky's sixth conjecture. It has no
answer on MathOverflow and no resolution was found in the literature. `main` states the
affirmative polarity (invariance) only as a way to pose the question. A proof of `main` or
of `¬ main` settles it.

Invariance means: whenever `C` and `D` are spherical fusion categories over `ℂ` that are
categorically Morita equivalent and `C` has the Frobenius property, `D` has it too. (Morita
equivalence is symmetric, so this is the same as asking that the property holds for both or
for neither.)

Mathlib has monoidal, rigid, braided, linear and abelian categories, duals of objects and
morphisms (`Xᘁ`, `fᘁ`), the canonical isomorphism `(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`
(`rightDualTensorIso`) and the Drinfeld center `Center C` with its braiding, but no fusion
categories, pivotal structures or Frobenius-Perron dimensions. These are written out below
(EGNO = Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*).

* `IsFusionCategory` (EGNO Def. 4.1.1), as in `mo-434900`: a `ℂ`-linear abelian rigid monoidal
  category with bilinear tensor product, finite-dimensional Hom spaces, every object a finite
  direct sum of simple objects, finitely many simple objects up to isomorphism, and simple
  unit object.
* `HasSphericalStructure` (EGNO Def. 4.7.8 and 4.7.14). A pivotal structure is a natural
  isomorphism `a_X : X ≅ Xᘁᘁ` that is monoidal: under the canonical isomorphism
  `(X ⊗ Y)ᘁᘁ ≅ (Yᘁ ⊗ Xᘁ)ᘁ ≅ Xᘁᘁ ⊗ Yᘁᘁ` built from `rightDualTensorIso`, `a_{X ⊗ Y}` is
  `a_X ⊗ a_Y`. (For a natural isomorphism the unit condition follows from this one.) The left
  and right traces of `f : X ⟶ X` are the composites
  `𝟙 ⟶ Xᘁ ⊗ Xᘁᘁ ⟶ Xᘁ ⊗ X ⟶ 𝟙` (using `a_X⁻¹ ≫ f`) and
  `𝟙 ⟶ X ⊗ Xᘁ ⟶ Xᘁᘁ ⊗ Xᘁ ⟶ 𝟙` (using `f ≫ a_X`).
  The pivotal structure is spherical if the two traces agree for every endomorphism of every
  object. In a fusion category this is the same as `dim(X) = dim(Xᘁ)` for every object
  (EGNO Def. 4.7.14), since both traces are additive and `End(X) = ℂ` for simple `X`.
  A spherical fusion category is a fusion category that admits a spherical structure. The
  Frobenius property and Morita equivalence do not depend on the choice of that structure.
* `IsFPdimFunction d`: `d : C → ℝ` is invariant under isomorphism, additive on direct sums,
  multiplicative on tensor products and positive on simple objects. Such a `d` is determined
  by its values on simple objects (semisimplicity) and induces a character of the Grothendieck
  ring that is positive on the basis of simple objects. By the Frobenius-Perron theorem
  (EGNO Prop. 3.3.6) such a character exists and is unique: it is `FPdim`, the Frobenius-Perron
  eigenvalue of the matrix of left multiplication by `[X]`. So `d X = FPdim X` for every `X`.
* `IsSimpleRepresentatives S`: `S : Fin n → C` lists every simple object of `C` exactly once up
  to isomorphism. Then `FPdim(C) = ∑ i, FPdim(S i) ^ 2`, the Frobenius-Perron dimension of `C`
  as in [ENO11] and EGNO Ch. 3-4. It does not depend on the choice of `S`.
* `HasFrobeniusProperty` [ENO11]: for the Frobenius-Perron dimension `d` and any such list `S`,
  `(∑ i, d (S i) ^ 2) / d X` is an algebraic integer (`IsIntegral ℤ` in `ℝ`) for every simple
  `X`. Since `d` and `FPdim(C)` are unique, quantifying over all `d` and `S` loses nothing.
* `AreMoritaEquivalent C D`. By [ENO10, Thm. 3.1] (EGNO Thm. 8.12.3), two fusion categories over
  `ℂ` are categorically Morita equivalent iff their Drinfeld centers are equivalent as braided
  tensor categories. This is the criterion used here: there is a braided (strong) monoidal
  functor `F : Center C ⥤ Center D` that is an equivalence of categories and is `ℂ`-linear.
  Mathlib puts no linear structure on `Center C`; its Hom spaces are the subspaces of the Hom
  spaces of `C` cut out by the half-braiding condition, so `ℂ`-linearity is stated through the
  underlying morphisms `Center.Hom.f`. Mathlib's half-braidings are `X ⊗ U ≅ U ⊗ X` rather
  than `U ⊗ X ≅ X ⊗ U`. The two conventions give braided-equivalent centers up to reversing
  the braiding on both sides, so the relation is the same.

The categories are taken with objects and morphisms in `Type`, as in `mo-434900`. This loses
nothing: a fusion category is determined up to equivalence by finite data (its F-symbols over
`ℂ`), so it is equivalent to one in `Type`, and all the notions above are invariant under
equivalence.

References.
[BP22] S. Burciu, S. Palcoux, Structure constants, Isaacs property and Extended Haagerup fusion
categories, arXiv:2210.13936; Comm. Algebra 53 (2025), 1438-1452.
[EGNO] P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, Tensor categories, AMS Math. Surveys
Monogr. 205 (2015).
[ENO10] P. Etingof, D. Nikshych, V. Ostrik, Fusion categories and homotopy theory, Quantum
Topol. 1 (2010), 209-273.
[ENO11] P. Etingof, D. Nikshych, V. Ostrik, Weakly group-theoretical and solvable fusion
categories, Adv. Math. 226 (2011), 176-205.
-/

open CategoryTheory MonoidalCategory Limits HasRightDual

namespace OMA.S_mo_434904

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

/-- The canonical isomorphism `(X ⊗ Y)ᘁᘁ ⟶ Xᘁᘁ ⊗ Yᘁᘁ`: the dual of
`(X ⊗ Y)ᘁ ≅ Yᘁ ⊗ Xᘁ`, followed by `(Yᘁ ⊗ Xᘁ)ᘁ ≅ Xᘁᘁ ⊗ Yᘁᘁ`. -/
noncomputable def doubleDualTensor (X Y : C) :
    rightDual (rightDual (X ⊗ Y)) ⟶ rightDual (rightDual X) ⊗ rightDual (rightDual Y) :=
  rightAdjointMate (rightDualTensorIso X Y).inv ≫
    (rightDualTensorIso (rightDual Y) (rightDual X)).hom

/-- Pivotal structure (EGNO Def. 4.7.8): a natural isomorphism `a_X : X ≅ Xᘁᘁ` that is
monoidal. -/
def IsPivotalStructure (a : ∀ X : C, X ≅ rightDual (rightDual X)) : Prop :=
  (∀ (X Y : C) (f : X ⟶ Y), f ≫ (a Y).hom = (a X).hom ≫ rightAdjointMate (rightAdjointMate f)) ∧
  (∀ X Y : C, (a (X ⊗ Y)).hom ≫ doubleDualTensor C X Y = (a X).hom ⊗ₘ (a Y).hom)

/-- Left trace of `f : X ⟶ X` for the pivotal structure `a`:
`𝟙 ⟶ Xᘁ ⊗ Xᘁᘁ ⟶ Xᘁ ⊗ X ⟶ 𝟙`. -/
def leftTrace (a : ∀ X : C, X ≅ rightDual (rightDual X)) {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ (rightDual X) (rightDual (rightDual X)) ≫ (rightDual X ◁ ((a X).inv ≫ f)) ≫
    ε_ X (rightDual X)

/-- Right trace of `f : X ⟶ X` for the pivotal structure `a`:
`𝟙 ⟶ X ⊗ Xᘁ ⟶ Xᘁᘁ ⊗ Xᘁ ⟶ 𝟙`. -/
def rightTrace (a : ∀ X : C, X ≅ rightDual (rightDual X)) {X : C} (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X (rightDual X) ≫ ((f ≫ (a X).hom) ▷ rightDual X) ≫
    ε_ (rightDual X) (rightDual (rightDual X))

/-- `C` admits a spherical structure (EGNO Def. 4.7.14): a pivotal structure whose left and
right traces agree on every endomorphism of every object. -/
def HasSphericalStructure : Prop :=
  ∃ a : ∀ X : C, X ≅ rightDual (rightDual X), IsPivotalStructure C a ∧
    ∀ (X : C) (f : X ⟶ X), leftTrace C a f = rightTrace C a f

/-- Spherical fusion category over `ℂ`: a fusion category admitting a spherical structure. -/
def IsSphericalFusionCategory : Prop :=
  IsFusionCategory C ∧ HasSphericalStructure C

/-- `d` is the Frobenius-Perron dimension: isomorphism-invariant, additive, multiplicative and
positive on simple objects. In a fusion category exactly one such `d` exists, namely
`FPdim` (EGNO Prop. 3.3.6). -/
def IsFPdimFunction (d : C → ℝ) : Prop :=
  (∀ X Y : C, Nonempty (X ≅ Y) → d X = d Y) ∧
  (∀ X Y : C, d (X ⊞ Y) = d X + d Y) ∧
  (∀ X Y : C, d (X ⊗ Y) = d X * d Y) ∧
  (∀ X : C, Simple X → 0 < d X)

/-- `S` lists every simple object of `C` exactly once up to isomorphism. -/
def IsSimpleRepresentatives {n : ℕ} (S : Fin n → C) : Prop :=
  (∀ i, Simple (S i)) ∧ (∀ i j, Nonempty (S i ≅ S j) → i = j) ∧
  ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i)

/-- Frobenius property [ENO11]: `FPdim(C) / FPdim(X)` is an algebraic integer for every simple
object `X`, where `FPdim(C) = ∑ i, FPdim(S i) ^ 2` over representatives `S` of the simple
objects. -/
def HasFrobeniusProperty : Prop :=
  ∀ d : C → ℝ, IsFPdimFunction C d →
    ∀ (n : ℕ) (S : Fin n → C), IsSimpleRepresentatives C S →
      ∀ X : C, Simple X → IsIntegral ℤ ((∑ i, d (S i) ^ 2) / d X)

end

/-- Categorical Morita equivalence of fusion categories over `ℂ`, through the criterion of
[ENO10, Thm. 3.1] (EGNO Thm. 8.12.3): the Drinfeld centers are equivalent as braided tensor
categories, by a braided monoidal, `ℂ`-linear functor that is an equivalence of categories. -/
def AreMoritaEquivalent (C D : Type) [Category.{0} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [Category.{0} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D] :
    Prop :=
  ∃ (F : Center C ⥤ Center D) (_ : F.Braided) (_ : F.IsEquivalence),
    ∀ (X Y : Center C) (f g h : X ⟶ Y) (c : ℂ), h.f = c • f.f + g.f →
      (F.map h).f = c • (F.map f).f + (F.map g).f

/-- MO 434904 (open; equivalent to [ENO11, Question 1] by [BP22, Cor. 4.10]): the Frobenius
property of spherical fusion categories over `ℂ` is invariant by Morita equivalence. -/
theorem main :
    ∀ (C : Type) [Category.{0} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
      [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
      (D : Type) [Category.{0} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
      [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D],
      IsSphericalFusionCategory C → IsSphericalFusionCategory D →
        AreMoritaEquivalent C D → HasFrobeniusProperty C → HasFrobeniusProperty D := by
  sorry

end OMA.S_mo_434904
