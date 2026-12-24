import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
Source: https://mathoverflow.net/questions/137527
Credit: @Kay0k1

Scheme pushouts with a flat, quasi-compact surjection f. This includes
proper flat surjections; the other leg g need not even be etale. Write R
for the kernel pair of f. A scheme map q out of Z completes the span to a
pushout exactly when it is the categorical quotient of R acting via the
two composites to Z (the coequalizer, without any freeness hypothesis).
In particular a flat quasi-compact surjection q works if the induced
comparison of kernel pairs exists and is epimorphic. This is a sufficient
geometric test requiring neither a closed immersion nor a group action.

The characterization reduces existence to representability of a specific
quotient in schemes. It does not assert that all such quotients exist, or
treat stacks or derived pushouts.
-/

namespace OMA.S_mo_137527

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

def Equalizes {X Y Z T : Scheme.{0}} (f : X ⟶ Y) (g : X ⟶ Z) (q : Z ⟶ T) : Prop :=
  pullback.fst f f ≫ g ≫ q = pullback.snd f f ≫ g ≫ q

def QuotientMap {X Y Z T : Scheme.{0}} (f : X ⟶ Y) (g : X ⟶ Z) (q : Z ⟶ T) : Prop :=
  Equalizes f g q ∧ ∀ (W : Scheme.{0}) (v : Z ⟶ W), Equalizes f g v →
    ∃! d : T ⟶ W, q ≫ d = v

theorem main :
    ∀ {X Y Z T : Scheme.{0}} (f : X ⟶ Y) [Flat f] [QuasiCompact f] [Surjective f]
      (g : X ⟶ Z) (q : Z ⟶ T),
      ((∃ u : Y ⟶ T, IsPushout f g u q) ↔ QuotientMap f g q) ∧
      (∀ [Flat q] [QuasiCompact q] [Surjective q]
        (e : pullback f f ⟶ pullback q q), Epi e →
        e ≫ pullback.fst q q = pullback.fst f f ≫ g →
        e ≫ pullback.snd q q = pullback.snd f f ≫ g →
        ∃ u : Y ⟶ T, IsPushout f g u q) := by
  sorry

end OMA.S_mo_137527
