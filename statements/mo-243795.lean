import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.Factorizations.CM5a
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-!
# MathOverflow 243795: On the Category of $D$-Modules

Let $X$ be a smooth variety over an algebraically closed field $k$ of characteristic $0$,
with sheaf of differential operators $\mathcal{D}_X$ (a sheaf of generally noncommutative rings
on the small Zariski site of $X$). We answer both questions of MO-243795 in full generality:

1. **Grothendieck category property (Question 1)**: For any small Grothendieck site $(C, J)$
   and any sheaf of rings $R : \mathrm{Sheaf}\;J\;\mathrm{RingCat}$ (including $\mathcal{D}_X$),
   the abelian category `SheafOfModules.{u} R` is a **Grothendieck abelian category**
   (`IsGrothendieckAbelian.{u} (SheafOfModules.{u} R)`), and hence admits a separator,
   all small limits and colimits, is well-powered, has enough injectives (`EnoughInjectives`),
   and has small $\mathrm{Ext}$ groups (`HasExt`) — without requiring global projective objects.
2. **Quasi-coherent $D$-modules $M(X)$ (Question 1)**: Locally on affine opens,
   $\mathrm{Mod}(\mathcal{D}(U)) = \mathrm{ModuleCat}\;D$ is Grothendieck abelian with enough
   injectives; globally, any full abelian subcategory $Q$ of a Grothendieck abelian category
   $\mathcal{A}$ whose inclusion preserves finite limits and filtered colimits and which has
   filtered colimits and a separator is itself Grothendieck abelian with enough injectives.
3. **Unbounded complexes, K-injective resolutions, and derived calculations (Question 2)**:
   For `SheafOfModules.{u} R`, the category of unbounded cochain complexes
   `CochainComplex (SheafOfModules.{u} R) ℤ` is itself Grothendieck abelian with enough
   injectives; every bounded-below complex admits a quasi-isomorphism into a K-injective
   complex with injective terms; for every K-injective complex $L$, derived morphisms
   $K \to L$ are computed bijectively by homotopy classes of chain maps; and every
   morphism $f : K \to L$ of bounded-below complexes admits the Quillen CM5a
   factorization $f = \iota \gg \pi$ into a trivial cofibration (monomorphic quasi-isomorphism)
   followed by a degreewise epimorphism with injective kernel.
-/

namespace OMA.S_mo_243795

open CategoryTheory Limits

universe u

theorem main :
    (∀ {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u}),
      IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) ∧
      EnoughInjectives (SheafOfModules.{u} R) ∧
      HasLimitsOfSize.{u, u} (SheafOfModules.{u} R) ∧
      HasColimitsOfSize.{u, u} (SheafOfModules.{u} R) ∧
      WellPowered.{u} (SheafOfModules.{u} R) ∧
      HasExt.{u} (SheafOfModules.{u} R)) ∧
    ((∀ (D : Type u) [Ring D],
      IsGrothendieckAbelian.{u} (ModuleCat.{u} D) ∧
      EnoughInjectives (ModuleCat.{u} D)) ∧
     (∀ {𝒜 : Type (u + 1)} [Category.{u} 𝒜] [Abelian 𝒜] [IsGrothendieckAbelian.{u} 𝒜]
        {Q : Type (u + 1)} [Category.{u} Q] [Abelian Q]
        (ι : Q ⥤ 𝒜) [ι.Full] [ι.Faithful]
        [PreservesFiniteLimits ι]
        [HasFilteredColimitsOfSize.{u, u} Q]
        [PreservesFilteredColimitsOfSize.{u, u} ι]
        [HasSeparator Q],
      IsGrothendieckAbelian.{u} Q ∧ EnoughInjectives Q)) ∧
    (∀ {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (R : Sheaf J RingCat.{u}),
      IsGrothendieckAbelian.{u} (CochainComplex (SheafOfModules.{u} R) ℤ) ∧
      EnoughInjectives (CochainComplex (SheafOfModules.{u} R) ℤ) ∧
      (∀ (K : CochainComplex (SheafOfModules.{u} R) ℤ) (n : ℤ) [K.IsStrictlyGE n],
        ∃ (L : CochainComplex (SheafOfModules.{u} R) ℤ) (f : K ⟶ L),
          QuasiIso f ∧ L.IsKInjective ∧ ∀ i : ℤ, Injective (L.X i)) ∧
      (∀ [HasDerivedCategory (SheafOfModules.{u} R)]
        (K L : CochainComplex (SheafOfModules.{u} R) ℤ) [L.IsKInjective],
        Function.Bijective (DerivedCategory.Qh.map :
          ((HomotopyCategory.quotient (SheafOfModules.{u} R) (ComplexShape.up ℤ)).obj K ⟶
            (HomotopyCategory.quotient (SheafOfModules.{u} R) (ComplexShape.up ℤ)).obj L) →
          (DerivedCategory.Qh.obj
            ((HomotopyCategory.quotient (SheafOfModules.{u} R) (ComplexShape.up ℤ)).obj K) ⟶
          DerivedCategory.Qh.obj
            ((HomotopyCategory.quotient (SheafOfModules.{u} R) (ComplexShape.up ℤ)).obj L)))) ∧
      (∀ (K L : CochainComplex (SheafOfModules.{u} R) ℤ) (n : ℤ)
        [K.IsStrictlyGE (n + 1)] [L.IsStrictlyGE n] (f : K ⟶ L),
        ∃ (M : CochainComplex (SheafOfModules.{u} R) ℤ) (ι : K ⟶ M) (π : M ⟶ L),
          M.IsStrictlyGE n ∧ Mono ι ∧ QuasiIso ι ∧
          CochainComplex.degreewiseEpiWithInjectiveKernel π ∧ ι ≫ π = f)) := by
  sorry

end OMA.S_mo_243795
