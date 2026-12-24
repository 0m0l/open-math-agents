import Mathlib

/-!
# Right adjoint preserving all colimits from compact generators and stability

Source: https://mathoverflow.net/questions/447468
Location: Comment [0] on the question (clarifying Hoyois's Lefschetz formula paper, Appendix C,
Proposition C.12(3): if $f^*$ preserves compact generators, then its right adjoint $f_*$ preserves
direct sums; combining with stability of $\mathbf{SH}$, $f_*$ preserves finite limits, hence finite
colimits, and therefore $f_*$ preserves all colimits).

Statement formalized:
For small preadditive cocomplete categories `C` and `D` (`Category.{0}`, `Preadditive`,
`HasColimitsOfSize.{0, 0}`) and an adjunction `adj : L ⊣ R` between additive functors
`L : C ⥤ D` and `R : D ⥤ C`:
- Define `compactMap K X` as the canonical additive map `⨁_{j : J} Hom(K, X j) → Hom(K, ∐ X)`
  and `IsCompactObj K` as bijectivity of `compactMap K X` for every small family `X : J → A`.
- Define `IsGeneratingFamily G` as the property that a morphism `u : A ⟶ B` is an isomorphism
  whenever postcomposition with `u` induces a bijection `Hom(G i, A) → Hom(G i, B)` for every `i`.
Then:
1. If `G : ι → C` is a family of compact generators of `C` and `L.obj (G i)` is compact in `D` for
   every `i`, then `R` preserves all small coproducts.
2. If `R` preserves all small coproducts and all finite colimits, then `R` preserves all small
   colimits (`PreservesColimitsOfSize.{0, 0} R`).
3. Consequently, under the stability property `PreservesFiniteLimits R → PreservesFiniteColimits R`
   (together with the automatic fact that the right adjoint `R` preserves finite limits), if `L`
   maps a family of compact generators `G` to compact objects, then `R` preserves all small
   colimits.

Conventions and limitations:
- Models the exact argument in comment [0] for preadditive cocomplete 1-categories rather than
  stable $\infty$-categories / stable homotopical algebraic derivators; the equivalence between
  preserving finite limits and preserving finite colimits in a stable setting enters explicitly as
  the hypothesis `PreservesFiniteLimits R → PreservesFiniteColimits R`.
- Does not formalize Nisnevich sheaf descent or Hoyois's motivic theorem itself.

Credit: @yhay81
-/

namespace OMA.S_mo_447468

open CategoryTheory CategoryTheory.Limits

/-- The canonical comparison map from the direct sum of Hom-groups into `K ⟶ ∐ X`. -/
noncomputable def compactMap {A : Type} [Category.{0} A] [Preadditive A] [HasCoproducts.{0} A]
    (K : A) {J : Type} [DecidableEq J] (X : J → A) :
    (Π₀ j : J, K ⟶ X j) →+ (K ⟶ ∐ X) :=
  DFinsupp.liftAddHom fun j =>
    { toFun := fun g => g ≫ Sigma.ι X j
      map_zero' := by simp
      map_add' := fun g₁ g₂ => Preadditive.add_comp _ _ _ _ _ _ }

/-- An object `K` in a preadditive category with small coproducts is compact if
`Hom(K, -)` preserves all small coproducts (equivalently, `compactMap K X` is bijective). -/
def IsCompactObj {A : Type} [Category.{0} A] [Preadditive A] [HasCoproducts.{0} A]
    (K : A) : Prop :=
  ∀ (J : Type) [DecidableEq J] (X : J → A), Function.Bijective (compactMap K X)

/-- A family `G : ι → A` generates `A` (in the conservative-Yoneda sense) if a morphism inducing
bijections on `Hom(G i, -)` for all `i` is an isomorphism. -/
def IsGeneratingFamily {A : Type} [Category.{0} A] {ι : Type} (G : ι → A) : Prop :=
  ∀ {X Y : A} (u : X ⟶ Y),
    (∀ i : ι, Function.Bijective (fun f : G i ⟶ X => f ≫ u)) → IsIso u

theorem main :
    ∀ (C D : Type) [Category.{0} C] [Category.{0} D] [Preadditive C] [Preadditive D]
      [HasColimitsOfSize.{0, 0} C] [HasColimitsOfSize.{0, 0} D]
      (L : C ⥤ D) (R : D ⥤ C) [L.Additive] [R.Additive] (adj : L ⊣ R)
      {ι : Type} (G : ι → C),
      ((∀ i : ι, IsCompactObj (G i)) → IsGeneratingFamily G →
        (∀ i : ι, IsCompactObj (L.obj (G i))) →
        ∀ J : Type, PreservesColimitsOfShape (Discrete.{0} J) R) ∧
      ((∀ J : Type, PreservesColimitsOfShape (Discrete.{0} J) R) →
        PreservesFiniteColimits R →
        PreservesColimitsOfSize.{0, 0} R) ∧
      ((∀ i : ι, IsCompactObj (G i)) → IsGeneratingFamily G →
        (∀ i : ι, IsCompactObj (L.obj (G i))) →
        (PreservesFiniteLimits R → PreservesFiniteColimits R) →
        PreservesColimitsOfSize.{0, 0} R) := by
  sorry

end OMA.S_mo_447468
