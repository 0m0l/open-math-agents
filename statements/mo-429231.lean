import Mathlib

/-!
# Lifting morphisms along a finite-group quotient

Source: https://mathoverflow.net/questions/429231

Given complex projective varieties `X` and `Y` and a finite group `G` acting on `Y` by
`ℂ`-automorphisms with complex projective categorical quotient `π : Y → Y/G`, one may ask
whether any `ℂ`-morphism `g₀ : X → Y/G` admits an analytic open neighborhood `W` in
`Hom_ℂ(X, Y/G)` together with an étale morphism `h : U → X` from a connected quasi-projective
complex variety `U` such that every `g ∈ W` lifts along `π` after pulling back along `h`.

Complex schemes are modeled over `Spec ℂ`, projective space `ℙⁿ_ℂ` as `Proj ℂ[x₀, …, x_n]`,
`Y/G` as a categorical quotient in the category of `ℂ`-schemes, the analytic topology on `X(ℂ)`
as the initial topology making local regular functions continuous to `ℂ`, and the analytic
topology on `Hom_ℂ(X, Q)` as the compact-open topology on the induced maps `X(ℂ) → Q(ℂ)`.
-/

namespace OMA.S_mo_429231

open AlgebraicGeometry CategoryTheory

/-- The base scheme `Spec ℂ`. -/
noncomputable def baseC : Scheme.{0} :=
  Spec (CommRingCat.of ℂ)

/-- Complex projective `n`-space `ℙⁿ_ℂ = Proj ℂ[x₀, …, x_n]`. -/
noncomputable def projC (n : ℕ) : Scheme.{0} :=
  @Proj _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) MvPolynomial.gradedAlgebra

/-- The structure morphism `ℙⁿ_ℂ ⟶ Spec ℂ`. -/
noncomputable def projCStruct (n : ℕ) : projC n ⟶ baseC :=
  @Proj.toSpecZero _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
      MvPolynomial.gradedAlgebra ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0)))

/-- A `ℂ`-scheme `(X, sX)` is a complex projective variety if it is integral and admits a
closed immersion into `projC n` over `baseC` for some `n`. -/
def IsProjVariety (X : Scheme.{0}) (sX : X ⟶ baseC) : Prop :=
  IsIntegral X ∧
    ∃ (n : ℕ) (ι : X ⟶ projC n), IsClosedImmersion ι ∧ ι ≫ projCStruct n = sX

/-- A `ℂ`-scheme `(U, sU)` is a connected quasi-projective complex variety if it is reduced,
connected, and admits an immersion into `projC n` over `baseC` for some `n`. -/
def IsConnQuasiProjVariety (U : Scheme.{0}) (sU : U ⟶ baseC) : Prop :=
  IsReduced U ∧ ConnectedSpace U ∧
    ∃ (n : ℕ) (ι : U ⟶ projC n), IsImmersion ι ∧ ι ≫ projCStruct n = sU

/-- A morphism of schemes over `Spec ℂ`. -/
def OverCMor {X Y : Scheme.{0}} (sX : X ⟶ baseC) (sY : Y ⟶ baseC) : Type :=
  {f : X ⟶ Y // f ≫ sY = sX}

/-- Composition of morphisms over `Spec ℂ`. -/
def overCComp {U X Q : Scheme.{0}} {sU : U ⟶ baseC} {sX : X ⟶ baseC} {sQ : Q ⟶ baseC}
    (h : OverCMor sU sX) (g : OverCMor sX sQ) : OverCMor sU sQ :=
  ⟨h.1 ≫ g.1, (Category.assoc h.1 g.1 sQ).trans ((congrArg (h.1 ≫ ·) g.2).trans h.2)⟩

/-- A left action of a group `G` on a `ℂ`-scheme `(Y, sY)` by `ℂ`-scheme morphisms. -/
structure FinGroupAction (G : Type) [Group G] {Y : Scheme.{0}} (sY : Y ⟶ baseC) where
  /-- Action morphism for each group element. -/
  onElem : G → OverCMor sY sY
  /-- The identity element acts trivially. -/
  onElem_one : (onElem 1).1 = 𝟙 Y
  /-- Compatibility with group multiplication (left action convention). -/
  onElem_mul : ∀ a b : G, (onElem (a * b)).1 = (onElem b).1 ≫ (onElem a).1

/-- A `ℂ`-morphism `π : Y ⟶ Q` exhibits `Q` as the categorical quotient `Y/G` in `ℂ`-schemes. -/
def IsCatQuotient {G : Type} [Group G] {Y Q : Scheme.{0}}
    {sY : Y ⟶ baseC} {sQ : Q ⟶ baseC}
    (act : FinGroupAction G sY) (π : OverCMor sY sQ) : Prop :=
  (∀ a : G, (act.onElem a).1 ≫ π.1 = π.1) ∧
    ∀ (Z : Scheme.{0}) (sZ : Z ⟶ baseC) (φ : OverCMor sY sZ),
      (∀ a : G, (act.onElem a).1 ≫ φ.1 = φ.1) →
      ∃! ψ : OverCMor sQ sZ, π.1 ≫ ψ.1 = φ.1

/-- The set `X(ℂ) = Hom_ℂ(Spec ℂ, X)` of complex points of `(X, sX)`. -/
noncomputable def ComplexPts {X : Scheme.{0}} (sX : X ⟶ baseC) : Type :=
  OverCMor (𝟙 baseC) sX

/-- Evaluation of a local regular function `f ∈ Γ(X, V)` at a complex point `x ∈ V(ℂ)`. -/
noncomputable def evalReg {X : Scheme.{0}} {sX : X ⟶ baseC}
    (V : X.Opens) (f : Γ(X, V)) (x : ComplexPts sX) (hx : ⊤ ≤ x.1 ⁻¹ᵁ V) : ℂ :=
  (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom.hom ((x.1.appLE V ⊤ hx).hom f)

/-- The complex analytic topology on `X(ℂ)`. -/
instance complexPtsTop {X : Scheme.{0}} (sX : X ⟶ baseC) : TopologicalSpace (ComplexPts sX) :=
  TopologicalSpace.generateFrom
    {S : Set (ComplexPts sX) | ∃ (V : X.Opens) (f : Γ(X, V)) (O : Set ℂ),
      IsOpen O ∧ S = {x : ComplexPts sX | ∃ hx : ⊤ ≤ x.1 ⁻¹ᵁ V, evalReg V f x hx ∈ O}}

/-- The induced map on complex points `X(ℂ) → Q(ℂ)`. -/
noncomputable def mapComplexPts {X Q : Scheme.{0}} {sX : X ⟶ baseC} {sQ : Q ⟶ baseC}
    (g : OverCMor sX sQ) (x : ComplexPts sX) : ComplexPts sQ :=
  overCComp x g

/-- The compact-open (analytic) topology on `Hom_ℂ(X, Q)`. -/
instance overCMorTop {X Q : Scheme.{0}} (sX : X ⟶ baseC) (sQ : Q ⟶ baseC) :
    TopologicalSpace (OverCMor sX sQ) :=
  TopologicalSpace.generateFrom
    {W : Set (OverCMor sX sQ) | ∃ (K : Set (ComplexPts sX)) (V : Set (ComplexPts sQ)),
      IsCompact K ∧ IsOpen V ∧ W = {g : OverCMor sX sQ | Set.MapsTo (mapComplexPts g) K V}}

/-- A `ℂ`-morphism `f : W ⟶ Q` lifts along `π : Y ⟶ Q` if it factors through `π` over `ℂ`. -/
def LiftsAlong {W Y Q : Scheme.{0}} {sW : W ⟶ baseC} {sY : Y ⟶ baseC} {sQ : Q ⟶ baseC}
    (π : OverCMor sY sQ) (f : OverCMor sW sQ) : Prop :=
  ∃ fLift : OverCMor sW sY, fLift.1 ≫ π.1 = f.1

/-- Must every `ℂ`-morphism `g₀ : X ⟶ Y/G` between complex projective varieties (with `Y/G` a
projective categorical quotient by a finite group `G`) have an analytic open neighborhood `W`
in `Hom_ℂ(X, Y/G)` and an étale morphism `h : U ⟶ X` from a connected quasi-projective
complex variety `U` such that `g ∘ h` lifts along `π : Y ⟶ Y/G` for all `g ∈ W`? -/
theorem main :
    ∀ (X Y Q : Scheme.{0}) (sX : X ⟶ baseC) (sY : Y ⟶ baseC) (sQ : Q ⟶ baseC),
      IsProjVariety X sX →
      IsProjVariety Y sY →
      IsProjVariety Q sQ →
      ∀ (G : Type) [Group G] [Finite G]
        (act : FinGroupAction G sY) (π : OverCMor sY sQ),
        IsCatQuotient act π →
        ∀ g₀ : OverCMor sX sQ,
          ∃ W : Set (OverCMor sX sQ),
            IsOpen W ∧ g₀ ∈ W ∧
            ∃ (U : Scheme.{0}) (sU : U ⟶ baseC) (h : OverCMor sU sX),
              IsConnQuasiProjVariety U sU ∧ Etale h.1 ∧
              ∀ g ∈ W, LiftsAlong π (overCComp h g) := by
  sorry

end OMA.S_mo_429231
