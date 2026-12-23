import Mathlib

/-!
# Is every orientable I-bundle over an orientable surface trivial?

Source: https://mathoverflow.net/questions/323574
Asked by Jake B.
Credit: @evnsnclr

Every interval bundle over an orientable surface whose total space is orientable
admits a fiber-preserving homeomorphism to the product of the closed unit interval
and the surface.

In the first sentence, the surface is a Hausdorff second-countable topological
2-manifold, allowing boundary since the question imposes no boundary restriction.
The quantifier also includes disconnected and noncompact surfaces.
The closed unit interval is the interval in the product I × F from that
sentence. The follow-up asking for a homeomorphism motivates the topological
category. Triviality is over the given surface, as in the comment on
fiber-preserving bundle isomorphisms.
The correction at https://mathoverflow.net/questions/323574#comment807280_323574
identifies the orientability of the bundle with that of its total space.
For both spaces, orientability means a locally coherent choice of integral
local homology generators at the interior points. Relative singular homology
is computed by the mapping cone of the inclusion of singular chain complexes.

Controls. For affine gluing models over the annulus and the two-torus,
enumerated the two and four endpoint monodromies, respectively. Compared
the signs of the product-chart gluing determinants with the endpoint
permutations for each generator. In both models, every determinant was
positive exactly when every permutation fixed both endpoints.

Not stated here: The vector-bundle follow-up and the twisted-bundle claim over
nonorientable surfaces are separate questions from the title claim.
-/

namespace OMA.S_mo_323574

open CategoryTheory

universe u

/-- Interior points admit charts into the full Euclidean model. -/
def manifoldInterior (n : ℕ) (X : Type u) [TopologicalSpace X] : Set X :=
  {x | ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ e.source}

noncomputable def singularChains :
    TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))

noncomputable def complementInclusion {X : Type u} [TopologicalSpace X] (S : Set X) :
    (singularChains.{u}).obj (TopCat.of ↑(Sᶜ)) ⟶
      (singularChains.{u}).obj (TopCat.of X) :=
  singularChains.map (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩)

/-- Integral singular homology of the pair consisting of X and the complement of S. -/
noncomputable def relativeHomology {X : Type u} [TopologicalSpace X] (n : ℕ) (S : Set X) :
    ModuleCat.{u} ℤ :=
  (HomologicalComplex.homotopyCofiber (complementInclusion S)).homology n

/-- The map of relative homology groups induced by inclusion of complements. -/
noncomputable def restrictHomology {X : Type u} [TopologicalSpace X]
    (n : ℕ) {S T : Set X} (h : T ⊆ S) : relativeHomology n S ⟶ relativeHomology n T :=
  (HomologicalComplex.homologyFunctor _ _ n).map
    (HomologicalComplex.homotopyCofiber.mapArrowHom (complementInclusion S)
      (complementInclusion T) (fun j => ⟨j + 1, rfl⟩)
      (Arrow.homMk
        (singularChains.map (TopCat.ofHom
          ⟨fun x => ⟨x.val, fun hx => x.property (h hx)⟩,
            continuous_subtype_val.subtype_mk _⟩))
        (𝟙 _)
        (by
          dsimp only [Arrow.mk, complementInclusion]
          rw [Category.comp_id, ← Functor.map_comp]
          rfl)))

/-- A coherent choice of generators of the integral local homology on the interior. -/
def IsOrientable (n : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ orientation : ∀ x : manifoldInterior n X, relativeHomology n ({x.val} : Set X),
    (∀ x, Function.Bijective (fun m : ℤ => m • orientation x)) ∧
    ∀ x : manifoldInterior n X, ∃ U : Set X, IsOpen U ∧ x.val ∈ U ∧
      U ⊆ manifoldInterior n X ∧ ∃ c : relativeHomology n U,
        ∀ (y : manifoldInterior n X) (hy : y.val ∈ U),
          restrictHomology n (Set.singleton_subset_iff.mpr hy) c = orientation y

abbrev Interval := Set.Icc (0 : ℝ) 1

def IsIntervalBundle {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) : Prop :=
  ∀ b : B, ∃ t : Bundle.Trivialization Interval p, b ∈ t.baseSet

theorem main :
    ∀ {F E : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
      [ChartedSpace (EuclideanHalfSpace 2) F] [TopologicalSpace E] (p : E → F),
      IsIntervalBundle p → IsOrientable 2 F → IsOrientable 3 E →
        ∃ e : E ≃ₜ Interval × F, ∀ x, (e x).2 = p x := by
  sorry

end OMA.S_mo_323574
