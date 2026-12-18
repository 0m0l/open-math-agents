import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.SingleObj
import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# MathOverflow 267562 — Definition of an Attractor of a Stack under an Action of Gₘ

This file formalizes the groupoid-valued attractor construction for a stack `Z` equipped with a
weak `G`-action (in the sense of Romagny) and its affine `Gₘ`-scheme specialization (Drinfeld):

1. **Equivariant mapping groupoid `Map(X, Z)^G`**:
   - For any group `G`, any `G`-set `X`, and any groupoid `Z` with a weak `G`-action
     `(act, u, μ)` (autoequivalences `act g : Z ⥤ Z` with unit isomorphism `u : 𝟭 Z ≅ act 1`
     and multiplication isomorphisms `μ g h : act h ⋙ act g ≅ act (g * h)`), an object of
     `Map(X, Z)^G` is a pair `(f, θ)` consisting of `f : X → Z` and equivariance isomorphisms
     `θ g x : f (g • x) ⟶ (act g).obj (f x)` satisfying unit and cocycle coherence, and a
     morphism `(f₁, θ₁) → (f₂, θ₂)` is a `G`-equivariant natural isomorphism `η : f₁ → f₂`.
   - These objects and morphisms canonically form a **groupoid** (`CategoryTheory.Groupoid`).
2. **Recovery of ordinary `Map(X, Z₀)^G` for algebraic spaces / discrete groupoids**:
   - When `Z = Discrete Z₀` is a set with a `MulAction G Z₀`, the mapping groupoid has
     subsingleton Hom-sets (trivial automorphisms) and its objects are in canonical bijection
     with the ordinary set `{ f : X → Z₀ // ∀ g x, f (g • x) = g • f x }`.
3. **Attractor groupoid `Z⁺(R) = Map(𝔸¹(R), Z)^{Gₘ(R)}` and stacky automorphisms**:
   - For any commutative ring `R` (with `Gₘ(R) = Rˣ` acting on `𝔸¹(R) = R` by dilation and
     trivially on `PUnit`), `Z⁺(R)` and the fixed-point groupoid `Z⁰(R) = Map(PUnit, Z)^{Gₘ(R)}`
     carry groupoid structures linked by the limit functor `ev₀ : Z⁺(R) ⥤ Z⁰(R)`, the constant
     section `const : Z⁰(R) ⥤ Z⁺(R)` satisfying `const ⋙ ev₀ = 𝟭 (Z⁰(R))`, and the evaluation
     functor `ev₁ : Z⁺(R) ⥤ Z` sending `p ↦ p(1)`.
   - On the classifying stack `Z = B H = SingleObj H` (with trivial `Rˣ`-action), the
     automorphism group of the trivial fixed point is equivalent to `H` and injects into the
     automorphism group of the trivial attractor object, showing `Z⁺` is genuinely a groupoid.
4. **Affine `Gₘ`-scheme specialization (Drinfeld's theorem)**:
   - For any commutative ring `A` with a `ℤ`-grading `𝒜` (representing `Z = Spec A` with a
     `Gₘ`-action) and any commutative ring `R`, the set of `ℤ`-graded ring homomorphisms
     `A → R[t]` (representing `Gₘ`-equivariant morphisms `Spec R × 𝔸¹ → Spec A`) is in
     canonical bijection with `RingHom (A ⧸ I_{<0}) R`, where `I_{<0}` is the ideal generated
     by all homogeneous elements of strictly negative degree.
-/

namespace OMA.S_mo_267562

open CategoryTheory

/-- Objects of the equivariant mapping groupoid `Map(X, Z)^G` for a weak `G`-action `(act, u, μ)`
on a groupoid `Z`. -/
abbrev EquivMapObj {G X Z : Type*} [Group G] [MulAction G X] [Groupoid Z]
    (act : G → Z ⥤ Z) (u : 𝟭 Z ≅ act 1)
    (μ : ∀ g h : G, act h ⋙ act g ≅ act (g * h)) : Type _ :=
  { p : Σ f : X → Z, ∀ (g : G) (x : X), f (g • x) ⟶ (act g).obj (f x) //
    (∀ x : X, eqToHom (congrArg p.1 (one_smul G x).symm) ≫ p.2 1 x = u.hom.app (p.1 x)) ∧
    (∀ (g h : G) (x : X),
      eqToHom (congrArg p.1 (mul_smul g h x)) ≫ p.2 g (h • x) ≫
        (act g).map (p.2 h x) ≫ (μ g h).hom.app (p.1 x) =
      p.2 (g * h) x) }

/-- Morphisms in the equivariant mapping groupoid `Map(X, Z)^G`: families of morphisms
`η x : f₁ x ⟶ f₂ x` commuting with the equivariance isomorphisms. -/
abbrev EquivMapHom {G X Z : Type*} [Group G] [MulAction G X] [Groupoid Z]
    {act : G → Z ⥤ Z} {u : 𝟭 Z ≅ act 1}
    {μ : ∀ g h : G, act h ⋙ act g ≅ act (g * h)}
    (p q : EquivMapObj (X := X) act u μ) : Type _ :=
  { η : ∀ x : X, p.1.1 x ⟶ q.1.1 x //
    ∀ (g : G) (x : X), p.1.2 g x ≫ (act g).map (η x) = η (g • x) ≫ q.1.2 g x }

/-- The canonical groupoid structure on a discrete category `Discrete Z₀`. -/
abbrev discreteGroupoid (Z₀ : Type*) : Groupoid (Discrete Z₀) where
  inv f := Discrete.eqToHom (Discrete.eq_of_hom f).symm
  inv_comp _ := Subsingleton.elim _ _
  comp_inv _ := Subsingleton.elim _ _

/-- The `G`-action on `Discrete Z₀` induced by `MulAction G Z₀`. -/
def discreteAct (G Z₀ : Type*) [Group G] [MulAction G Z₀] (g : G) :
    Discrete Z₀ ⥤ Discrete Z₀ :=
  Discrete.functor (fun z => Discrete.mk (g • z))

/-- Unit natural isomorphism `𝟭 (Discrete Z₀) ≅ discreteAct G Z₀ 1`. -/
def discreteUnitIso (G Z₀ : Type*) [Group G] [MulAction G Z₀] :
    𝟭 (Discrete Z₀) ≅ discreteAct G Z₀ 1 :=
  Discrete.natIso (fun z => Discrete.eqToIso (one_smul G z.as).symm)

/-- Multiplication natural isomorphism `discreteAct h ⋙ discreteAct g ≅ discreteAct (g * h)`. -/
def discreteMulIso (G Z₀ : Type*) [Group G] [MulAction G Z₀] (g h : G) :
    discreteAct G Z₀ h ⋙ discreteAct G Z₀ g ≅ discreteAct G Z₀ (g * h) :=
  Discrete.natIso (fun z => Discrete.eqToIso (mul_smul g h z.as).symm)

/-- Ideal of a `ℤ`-graded commutative ring `A` generated by all homogeneous elements of strictly
negative degree. -/
def negDegIdeal {A : Type*} [CommRing A] (𝒜 : ℤ → AddSubgroup A) : Ideal A :=
  Ideal.span { a : A | ∃ n : ℤ, n < 0 ∧ a ∈ 𝒜 n }

/-- `ℤ`-graded ring homomorphisms `A → R[t]` where `R[t]` carries the dilation grading `deg(t) = 1`,
representing `Gₘ`-equivariant morphisms `Spec R × 𝔸¹ → Spec A`. -/
abbrev GradedAttrHom {A R : Type*} [CommRing A] [CommRing R] (𝒜 : ℤ → AddSubgroup A) : Type _ :=
  { φ : A →+* Polynomial R //
    ∀ (n : ℤ) (a : A), a ∈ 𝒜 n →
      (n < 0 → φ a = 0) ∧
      (∀ m : ℕ, n = (m : ℤ) → ∃ r : R, φ a = Polynomial.monomial m r) }

/-- Main theorem for MathOverflow 267562: groupoid structure on `Map(X, Z)^G`, discrete-groupoid
recovery of ordinary `G`-equivariant maps, attractor/fixed-point functors with nontrivial stacky
automorphisms on `B H`, and Drinfeld's affine representation `Spec(A / I_{<0})`. -/
theorem main :
    (∀ (G X Z : Type) [Group G] [MulAction G X] [Groupoid.{0, 0} Z]
      (act : G → Z ⥤ Z) (u : 𝟭 Z ≅ act 1)
      (μ : ∀ g h : G, act h ⋙ act g ≅ act (g * h)),
      ∃ inst : Groupoid.{0, 0} (EquivMapObj (X := X) act u μ),
        ∀ p q : EquivMapObj (X := X) act u μ,
          Nonempty ((@Quiver.Hom _ inst.toQuiver p q) ≃ EquivMapHom (X := X) p q)) ∧
    (∀ (G X Z₀ : Type) [Group G] [MulAction G X] [MulAction G Z₀],
      letI : Groupoid (Discrete Z₀) := discreteGroupoid Z₀
      (∀ p q : EquivMapObj (X := X) (discreteAct G Z₀) (discreteUnitIso G Z₀) (discreteMulIso G Z₀),
        Subsingleton (EquivMapHom (X := X) p q)) ∧
      Nonempty (EquivMapObj (X := X) (discreteAct G Z₀) (discreteUnitIso G Z₀) (discreteMulIso G Z₀) ≃
        { f : X → Z₀ // ∀ (g : G) (x : X), f (g • x) = g • f x })) ∧
    (∀ (R Z : Type) [CommRing R] [Groupoid.{0, 0} Z]
      (act : Rˣ → Z ⥤ Z) (u : 𝟭 Z ≅ act 1)
      (μ : ∀ g h : Rˣ, act h ⋙ act g ≅ act (g * h)),
      ∃ (instA : Groupoid.{0, 0} (EquivMapObj (X := R) act u μ))
        (instF : Groupoid.{0, 0} (EquivMapObj (X := PUnit) act u μ)),
        letI := instA
        letI := instF
        ∃ (ev₀ : EquivMapObj (X := R) act u μ ⥤ EquivMapObj (X := PUnit) act u μ)
          (const : EquivMapObj (X := PUnit) act u μ ⥤ EquivMapObj (X := R) act u μ)
          (ev₁ : EquivMapObj (X := R) act u μ ⥤ Z),
          const ⋙ ev₀ = 𝟭 (EquivMapObj (X := PUnit) act u μ) ∧
          (∀ p, (ev₀.obj p).1.1 PUnit.unit = p.1.1 0) ∧
          (∀ p, ev₁.obj p = p.1.1 1)) ∧
    (∀ (R H : Type) [CommRing R] [Group H],
      let act : Rˣ → SingleObj H ⥤ SingleObj H := fun _ => 𝟭 (SingleObj H)
      let u : 𝟭 (SingleObj H) ≅ act 1 := Iso.refl (𝟭 (SingleObj H))
      let μ : ∀ g h : Rˣ, act h ⋙ act g ≅ act (g * h) := fun _ _ => Iso.refl (𝟭 (SingleObj H))
      ∃ (p₀ : EquivMapObj (X := PUnit) act u μ) (pA : EquivMapObj (X := R) act u μ),
        Nonempty (EquivMapHom (X := PUnit) p₀ p₀ ≃ H) ∧
        ∃ ι : H → EquivMapHom (X := R) pA pA, Function.Injective ι) ∧
    (∀ (A R : Type) [CommRing A] [CommRing R]
      (𝒜 : ℤ → AddSubgroup A) [GradedRing 𝒜],
      Nonempty (GradedAttrHom (R := R) 𝒜 ≃ ((A ⧸ negDegIdeal 𝒜) →+* R))) := by
  sorry

end OMA.S_mo_267562
