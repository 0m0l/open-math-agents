import Mathlib.CategoryTheory.Subfunctor.Basic
import Mathlib.CategoryTheory.Limits.Types.Multicoequalizer

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_arxiv_2311_00200

-- Lemma 2.16: the intersection-union square before localization.
theorem main :
    ∀ {C : Type*} [Category C] {X : Cᵒᵖ ⥤ Type*} (A B : Subfunctor X),
    IsPushout
      (Subfunctor.homOfLe (inf_le_left : A ⊓ B ≤ A))
      (Subfunctor.homOfLe (inf_le_right : A ⊓ B ≤ B))
      (Subfunctor.homOfLe (le_sup_left : A ≤ A ⊔ B))
      (Subfunctor.homOfLe (le_sup_right : B ≤ A ⊔ B)) := by sorry

end OMA.S_arxiv_2311_00200
