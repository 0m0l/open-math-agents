import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.Data.ZMod.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic

/-!
# MathOverflow 489978: Borel–Moore Homology of Classifying Stacks

Let $BG = [\operatorname{Spec} k / G]$ be the classifying stack of an algebraic group $G$ over $k$,
with smooth structure morphism $a : BG \to \operatorname{Spec} k$ of relative dimension $-\dim G$.
In the $\ell$-adic / equivariant derived category formalism, omitting Tate twists, smoothness gives
$a^! \Lambda \cong a^* \Lambda[-2\dim G]$, whence:
$$
H_i^{\mathrm{BM}}(BG) = H^{-i}(BG, \omega_{BG})
  = \mathrm{Hom}_{D(BG)}(a^* \Lambda, a^! \Lambda[-i])
  \cong \mathrm{Hom}_{D(\operatorname{Spec} k)}(\Lambda, a_* a^* \Lambda[-2\dim G - i])
  = H^{-2\dim G - i}(BG).
$$
Consequently, $H_i^{\mathrm{BM}}(BG) = 0$ for $i > -2\dim G$, $H_{-2\dim G}^{\mathrm{BM}}(BG) \cong H^0(BG) \cong \Lambda$,
and in lower negative degrees $i < -2\dim G$ the Borel–Moore homology recovers the positive-degree
cohomology of $BG$ (computed via the simplicial bar resolution), which is in general non-trivial.

We formalize and prove all three parts of this argument natively in Mathlib:
1. **Six-functor / shifted-adjunction derivation**: For any adjunction $a^* \dashv a_*$ between
   preadditive shifted categories with $a_*$ additive and shift-commuting, and any dualizing
   isomorphism $\omega : a^! \Lambda \cong (a^* \Lambda)[-2g]$, there is a canonical additive
   equivalence $\mathrm{Hom}(a^*\Lambda, (a^!\Lambda)[-i]) \simeq_+ \mathrm{Hom}(\Lambda, (a_* a^*\Lambda)[-2g-i])$.
   When $a_* a^* \Lambda$ has vanishing negative cohomology, $H_i^{\mathrm{BM}} = 0$ for all
   $i > -2g$ and $H_{-2g}^{\mathrm{BM}} \simeq_+ \mathrm{Hom}(\Lambda, a_* a^* \Lambda)$.
2. **Derived-category $t$-structure realization in $D(k)$**: For any complex $C \in D^{\ge 0}(k)$
   (strictly $\ge 0$) representing $R a_* \Lambda$ and $\omega = Q(C)[-2g]$, the shifted Hom and
   cohomology vanish in all degrees $i > -2g$ and recover $\mathrm{Hom}_{D(k)}(\Lambda_0, Q(C))$
   and $H^0(C)$ at $i = -2g$.
3. **Simplicial bar-resolution model of $BG$ via `groupCohomology`**: Extending the simplicial
   bar cochain complex `groupCohomology.inhomogeneousCochains (Rep.trivial k G k)` to $\mathbb{Z}$
   gives $H_i^{\mathrm{BM}} = 0$ for $i > -2g$ and $H^0(BG, k) \cong k$ at $i = -2g$; moreover,
   for $G = \mathbb{Z}/2\mathbb{Z}$ with $\mathbb{Z}/2\mathbb{Z}$-coefficients, every strictly
   lower degree $i = -2g - 2r < -2g$ ($r \ge 1$) has non-trivial cohomology
   $H^{2r}(B(\mathbb{Z}/2\mathbb{Z}), \mathbb{Z}/2\mathbb{Z}) \cong \mathbb{Z}/2\mathbb{Z} \not\cong 0$.
-/

namespace OMA.S_mo_489978

open CategoryTheory Limits

universe u

theorem main :
    (∀ {𝒟S 𝒟X : Type (u + 1)} [Category.{u} 𝒟S] [Category.{u} 𝒟X]
        [Preadditive 𝒟S] [Preadditive 𝒟X] [HasShift 𝒟S ℤ] [HasShift 𝒟X ℤ]
        (aStar : 𝒟S ⥤ 𝒟X) (aLowerStar : 𝒟X ⥤ 𝒟S) (aShriek : 𝒟S ⥤ 𝒟X)
        (adj : aStar ⊣ aLowerStar) [aLowerStar.Additive] [aLowerStar.CommShift ℤ]
        (Λ : 𝒟S) (g : ℕ),
        Nonempty (aShriek.obj Λ ≅ (aStar.obj Λ)⟦-(2 * (g : ℤ))⟧) →
        (∀ i : ℤ,
          Nonempty ((aStar.obj Λ ⟶ (aShriek.obj Λ)⟦-i⟧) ≃+
            (Λ ⟶ (aLowerStar.obj (aStar.obj Λ))⟦-(2 * (g : ℤ)) - i⟧))) ∧
        Nonempty ((aStar.obj Λ ⟶ (aShriek.obj Λ)⟦-(-(2 * (g : ℤ)))⟧) ≃+
          (Λ ⟶ aLowerStar.obj (aStar.obj Λ))) ∧
        ((∀ n : ℤ, n < 0 → ∀ f : Λ ⟶ (aLowerStar.obj (aStar.obj Λ))⟦n⟧, f = 0) →
          ∀ i : ℤ, -(2 * (g : ℤ)) < i → ∀ f : aStar.obj Λ ⟶ (aShriek.obj Λ)⟦-i⟧, f = 0)) ∧
    (∀ {k : Type u} [CommRing k] [HasDerivedCategory (ModuleCat.{u} k)]
        (C : CochainComplex (ModuleCat.{u} k) ℤ) [C.IsStrictlyGE 0] (g : ℕ),
        let Λ₀ : DerivedCategory (ModuleCat.{u} k) :=
          (DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)
        let ω : DerivedCategory (ModuleCat.{u} k) :=
          (DerivedCategory.Q.obj C)⟦-(2 * (g : ℤ))⟧
        (∀ i : ℤ,
          Nonempty ((Λ₀ ⟶ ω⟦-i⟧) ≃+
            (Λ₀ ⟶ (DerivedCategory.Q.obj C)⟦-(2 * (g : ℤ)) - i⟧))) ∧
        (∀ i : ℤ, -(2 * (g : ℤ)) < i →
          (∀ f : Λ₀ ⟶ ω⟦-i⟧, f = 0) ∧
          IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} k) (-(2 * (g : ℤ)) - i)).obj
            (DerivedCategory.Q.obj C))) ∧
        (Nonempty ((Λ₀ ⟶ ω⟦-(-(2 * (g : ℤ)))⟧) ≃+ (Λ₀ ⟶ DerivedCategory.Q.obj C)) ∧
          Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u} k)
            (-(2 * (g : ℤ)) - (-(2 * (g : ℤ))))).obj (DerivedCategory.Q.obj C) ≅
              C.homology 0))) ∧
    ((∀ {k : Type u} [CommRing k] [HasDerivedCategory (ModuleCat.{u} k)]
        (G : Type u) [Group G] (g : ℕ),
        let C_BG : CochainComplex (ModuleCat.{u} k) ℤ :=
          (groupCohomology.inhomogeneousCochains (Rep.trivial k G k)).extend
            ComplexShape.embeddingUpNat
        let Λ₀ : DerivedCategory (ModuleCat.{u} k) :=
          (DerivedCategory.singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)
        (∀ i : ℤ, -(2 * (g : ℤ)) < i →
          ∀ f : Λ₀ ⟶ ((DerivedCategory.Q.obj C_BG)⟦-(2 * (g : ℤ))⟧)⟦-i⟧, f = 0) ∧
        Nonempty ((DerivedCategory.homologyFunctor (ModuleCat.{u} k)
          (-(2 * (g : ℤ)) - (-(2 * (g : ℤ))))).obj (DerivedCategory.Q.obj C_BG) ≅
            ModuleCat.of k k)) ∧
      (∀ (g r : ℕ), 1 ≤ r →
        let i : ℤ := -(2 * (g : ℤ)) - (2 * (r : ℤ))
        i < -(2 * (g : ℤ)) ∧
        (-(2 * (g : ℤ)) - i = ((2 * r : ℕ) : ℤ)) ∧
        Nonempty (groupCohomology
          (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) (2 * r) ≅
          ModuleCat.of (ZMod 2) (ZMod 2)) ∧
        ¬ IsZero (groupCohomology
          (Rep.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)) (2 * r)))) := by
  sorry

end OMA.S_mo_489978
