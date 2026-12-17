import Mathlib

/-!
# Uniqueness of Galois descent

Source: https://mathoverflow.net/questions/425950 (fool rabbit, 2022-07-03; CC BY-SA).
Credit: @Toolbloxindex

Let $Y,Z$ be $\mathbb{F}_p$-schemes equipped with identifications of their base changes with the same $\overline{\mathbb{F}_p}$-scheme $X$, and let $F$ be the absolute Frobenius of $\operatorname{Spec}\overline{\mathbb{F}_p}$. If $1_Y\times F$ and $1_Z\times F$, two endomorphisms of X are equal, can we deduce that $Y\cong Z$?

Conventions: The prime $p$ is a natural number. The field $\mathbb{F}_p$ is `ZMod p`, lifted by `ULift` to the common universe of the schemes, and $\overline{\mathbb{F}_p}$ is its `AlgebraicClosure`. Schemes over a field are objects of `Over` its spectrum. Base change is `Over.pullback` along the spectrum map of the algebra inclusion, and the model identifications are isomorphisms over the algebraic closure. The map $F$ is contravariantly induced on the spectrum by the $p$th-power ring homomorphism `frobenius`. The endomorphisms of $X$ are morphisms of the underlying scheme. Each transported product map is characterized by preserving the projection to its model and acting by $F$ on the algebraic-closure projection. Their equality is expressed by the existence of one morphism satisfying both characterizations. The conclusion asserts an isomorphism over $\mathbb{F}_p$.

Not stated here: the source comment’s suggested argument using the pushforward of the structure sheaf of the graph of an isomorphism.
-/

namespace OMA.S_mo_425950

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

/-- The spectrum of the prime field in the universe of the schemes. -/
noncomputable abbrev primeFieldSpec (p : ℕ) : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} (ZMod p)))

/-- The spectrum of the algebraic closure of the prime field. -/
noncomputable abbrev closureSpec (p : ℕ) [Fact p.Prime] : Scheme.{u} :=
  Spec (CommRingCat.of (AlgebraicClosure (ULift.{u} (ZMod p))))

/-- The spectrum map of the inclusion of the prime field into its algebraic closure. -/
noncomputable def closureToPrimeField (p : ℕ) [Fact p.Prime] :
    closureSpec.{u} p ⟶ primeFieldSpec.{u} p :=
  Scheme.Spec.map
    (CommRingCat.ofHom (algebraMap (ULift.{u} (ZMod p))
      (AlgebraicClosure (ULift.{u} (ZMod p))))).op

/-- The absolute Frobenius on the spectrum of the algebraic closure. -/
noncomputable def closureFrobenius (p : ℕ) [Fact p.Prime] :
    closureSpec.{u} p ⟶ closureSpec.{u} p :=
  Scheme.Spec.map
    (CommRingCat.ofHom (frobenius (AlgebraicClosure (ULift.{u} (ZMod p))) p)).op

/-- The two projection equations characterizing the transported product of the identity
on a model and the absolute Frobenius on the base. -/
def IsModelFrobenius (p : ℕ) [Fact p.Prime]
    {Y : Over (primeFieldSpec.{u} p)} {X : Over (closureSpec.{u} p)}
    (e : (Over.pullback (closureToPrimeField p)).obj Y ≅ X)
    (φ : X.left ⟶ X.left) : Prop :=
  let π := e.inv.left ≫ pullback.fst Y.hom (closureToPrimeField p)
  (φ ≫ π = π) ∧ (φ ≫ X.hom = X.hom ≫ closureFrobenius p)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime]
      (Y Z : Over (primeFieldSpec.{u} p)) (X : Over (closureSpec.{u} p))
      (eY : (Over.pullback (closureToPrimeField p)).obj Y ≅ X)
      (eZ : (Over.pullback (closureToPrimeField p)).obj Z ≅ X),
      ((∃ φ : X.left ⟶ X.left, IsModelFrobenius p eY φ ∧ IsModelFrobenius p eZ φ) →
        Nonempty (Y ≅ Z)) := by
  sorry

end OMA.S_mo_425950
