import Mathlib

/-!
# Hurewicz fibration in CG vs Top

Source: https://mathoverflow.net/questions/269749
Credit: @kent234535

All Hurewicz fibrations in the category `Top` of topological spaces are Hurewicz fibrations in
the subcategory `CG` of compactly generated spaces, but not conversely. This statement asks for
an example of a continuous map `p : E → B` between compactly generated Hausdorff spaces `E` and `B`
that is a Hurewicz fibration in `CG` (satisfies the homotopy lifting property with respect to all
compactly generated spaces `Z`) yet is not a Hurewicz fibration in `Top`.
-/

namespace OMA.S_mo_269749

/-- A topological space `X` is compactly generated (a `k`-space) if a subset `U ⊆ X` is open
whenever its preimage under every continuous map from a compact Hausdorff space `K → X` is open. -/
def IsCompactlyGenerated (X : Type) [TopologicalSpace X] : Prop :=
  ∀ U : Set X,
    (∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [T2Space K]
      (g : K → X), Continuous g → IsOpen (g ⁻¹' U)) →
    IsOpen U

/-- A continuous map `p : E → B` satisfies the homotopy lifting property with respect to a
topological space `Z` (using the unit interval `unitInterval`). -/
def HasHLP {E B Z : Type} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace Z]
    (p : E → B) : Prop :=
  ∀ (f : Z → E) (H : Z × unitInterval → B),
    Continuous f → Continuous H → (∀ z : Z, p (f z) = H (z, 0)) →
    ∃ Ht : Z × unitInterval → E,
      Continuous Ht ∧ (∀ z : Z, Ht (z, 0) = f z) ∧ (∀ z : Z, ∀ t : unitInterval, p (Ht (z, t)) = H (z, t))

/-- A continuous map `p : E → B` is a Hurewicz fibration in `Top` if it has the homotopy lifting
property with respect to every topological space `Z`. -/
def IsHurewiczFibrationTop {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) : Prop :=
  Continuous p ∧ ∀ (Z : Type) [TopologicalSpace Z], HasHLP (Z := Z) p

/-- A continuous map `p : E → B` between compactly generated spaces is a Hurewicz fibration in
`CG` if it has the homotopy lifting property with respect to every compactly generated space `Z`.
(Note that for `Z` compactly generated, the `CG`-product `Z ×_CG I` coincides with `Z × I`.) -/
def IsHurewiczFibrationCG {E B : Type} [TopologicalSpace E] [TopologicalSpace B]
    (p : E → B) : Prop :=
  Continuous p ∧ IsCompactlyGenerated E ∧ IsCompactlyGenerated B ∧
    ∀ (Z : Type) [TopologicalSpace Z], IsCompactlyGenerated Z → HasHLP (Z := Z) p

/-- Question of MathOverflow 269749: there exists a Hurewicz fibration in `CG` (in fact between
compactly generated Hausdorff spaces) that is not a Hurewicz fibration in `Top`. -/
theorem main :
    ∃ (E B : Type) (instE : TopologicalSpace E) (instB : TopologicalSpace B) (p : E → B),
      @T2Space E instE ∧ @T2Space B instB ∧
      @IsHurewiczFibrationCG E B instE instB p ∧
      ¬ @IsHurewiczFibrationTop E B instE instB p := by
  sorry

end OMA.S_mo_269749
