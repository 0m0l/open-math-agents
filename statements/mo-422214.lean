import Mathlib

/-!
# Limits of affine schemes and inverse limits with affine transition maps

Source: https://mathoverflow.net/questions/422214 (question body and comment [2], score 2).

Formalizes the ordinary-schemes results stated in the question and comment [2] (citing
https://stacks.math.columbia.edu/tag/01YV):
> "the second step follows from the fact that the Spec-construction is a right adjoint from the
> opposite category of (derived) rings therefore preserve small limits."

For ordinary schemes (`Scheme.{0}`) and commutative rings (`CommRingCat.{0}`):
1. `Scheme.Spec : CommRingCat.{0}ᵒᵖ ⥤ Scheme.{0}` is a right adjoint and preserves all small
   limits (`PreservesLimitsOfSize.{0, 0} Scheme.Spec`).
2. For any small diagram `R : I ⥤ CommRingCat.{0}` and colimit cocone `s` of `R`,
   `Scheme.Spec.mapCone s.op` is a limit cone of `R.op ⋙ Scheme.Spec` (so `Spec (colim Rᵢ) ≅
   lim Spec Rᵢ`).
3. Every small diagram `D : I ⥤ Scheme.{0}` of affine schemes admits a limit in `Scheme.{0}`,
   and the limit object of any limit cone of `D` is affine (`IsAffine c.pt`).
4. For every small cofiltered diagram `D : I ⥤ Scheme.{0}` of quasi-compact, quasi-separated
   schemes with affine transition maps (`∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)`), given any
   limit cone `c` of `D`, every projection `c.π.app i` is an affine morphism, and global sections
   send `c.op` to a colimit cocone in `CommRingCat.{0}` (`Γ(lim Dᵢ) ≅ colim Γ(Dᵢ)`).

Notes on conventions:
- Formalizes the ordinary-schemes setting (`CommRingCat.{0}`, `Scheme.{0}`) referenced as known
  in the question and proved via comment [2]; does not formalize derived schemes or homotopy
  limits.
- Does not formalize the existence of general inverse limits with affine transition maps over a
  non-affine base (only existence for diagrams of affine schemes, plus the properties of any
  given limit cone for cofiltered qcqs diagrams with affine transition maps).

Credit: @yhay81
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_422214

theorem main :
    (Scheme.Spec.{0}.IsRightAdjoint ∧
      PreservesLimitsOfSize.{0, 0} Scheme.Spec.{0}) ∧
    (∀ (I : Type 0) [SmallCategory I] (R : I ⥤ CommRingCat.{0}) (s : Cocone R),
      IsColimit s → Nonempty (IsLimit (Scheme.Spec.{0}.mapCone s.op))) ∧
    (∀ (I : Type 0) [SmallCategory I] (D : I ⥤ Scheme.{0}) [∀ i, IsAffine (D.obj i)],
      HasLimit D ∧ ∀ (c : Cone D), IsLimit c → IsAffine c.pt) ∧
    (∀ (I : Type 0) [SmallCategory I] [IsCofiltered I] (D : I ⥤ Scheme.{0})
      [∀ {i j : I} (f : i ⟶ j), IsAffineHom (D.map f)]
      [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
      (c : Cone D), IsLimit c →
        (∀ i : I, IsAffineHom (c.π.app i)) ∧
        Nonempty (IsColimit (Scheme.Γ.mapCocone c.op))) := by
  sorry

end OMA.S_mo_422214
