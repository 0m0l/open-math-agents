import Mathlib

/-!
# Morphisms of sites with finite limits: flatness, finite-limit preservation, and continuity

Source: https://mathoverflow.net/questions/355344 (question body, score 7).

Formalizes the classical 1-categorical site-theoretic theorem recalled in the question:
> "Recall that a morphism of sites is a covering-flat functor that preserves covering families.
> If both sites have finite limits, then covering-flat functors are precisely the functors that
> preserve finite limits."

Specifically, for any small categories `C` and `D` with finite limits (`HasFiniteLimits C`,
`HasFiniteLimits D`), any Grothendieck topologies `J` on `C` and `K` on `D`, and any functor
`F : C ⥤ D`:
1. `RepresentablyFlat F ↔ PreservesFiniteLimits F`.
2. If `F` preserves finite limits (equivalently is flat), then `F` is a continuous functor of
   sites (`Functor.IsContinuous F J K`) if and only if `F` preserves covering sieves
   (`CoverPreserving J K F`).
3. Consequently, `PreservesFiniteLimits F ∧ CoverPreserving J K F ↔ RepresentablyFlat F ∧ F.IsContinuous J K`,
   and any such functor preserves all `1`-hypercovers (`Functor.PreservesOneHypercovers F J K`).
4. Moreover, any functor `F` preserving finite limits induces the exact same continuity
   equivalence for every choice of Grothendieck topologies `J, K`.

Notes on conventions:
- Stated in `CategoryTheory` using Mathlib's `RepresentablyFlat`, `PreservesFiniteLimits`,
  `GrothendieckTopology`, `CoverPreserving`, `Functor.IsContinuous`, and
  `Functor.PreservesOneHypercovers` (in `Type 0` / `Category.{0, 0}`).
- This formalizes the 1-categorical site-morphism theorem recalled in `mo-355344`; it does not
  formalize `∞`-sites or nonhypercompleted `∞`-toposes.

Credit: @yhay81
-/

namespace OMA.S_mo_355344

open CategoryTheory CategoryTheory.Limits

theorem main :
    ∀ (C D : Type) [SmallCategory C] [SmallCategory D]
      [HasFiniteLimits C] [HasFiniteLimits D]
      (J : GrothendieckTopology C) (K : GrothendieckTopology D)
      (F : C ⥤ D),
      (RepresentablyFlat F ↔ PreservesFiniteLimits F) ∧
      (PreservesFiniteLimits F → (F.IsContinuous J K ↔ CoverPreserving J K F)) ∧
      ((PreservesFiniteLimits F ∧ CoverPreserving J K F) ↔
        (RepresentablyFlat F ∧ F.IsContinuous J K)) ∧
      (PreservesFiniteLimits F → CoverPreserving J K F →
        Functor.PreservesOneHypercovers.{0} F J K) := by
  sorry

end OMA.S_mo_355344
