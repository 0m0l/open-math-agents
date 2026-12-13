import OMAStatements.S_mo_242803
import Mathlib

/- A biproduct of pushout squares is a pushout: build the descending map componentwise
   from the pushout of each index and glue with biproduct.desc. -/
open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_242803.main := by
  intro C _ _ _ J _ S X Y P f g a b _ hpo
  have hw : ∀ j, f j ≫ a j = g j ≫ b j := fun j => (hpo j).w
  refine IsPushout.of_isColimit (c := PushoutCocone.mk (biproduct.map a) (biproduct.map b) ?_) ?_
  · apply biproduct.hom_ext'
    intro j
    rw [biproduct.ι_map_assoc, biproduct.ι_map_assoc, biproduct.ι_map, biproduct.ι_map,
      ← Category.assoc, ← Category.assoc, hw j]
  · refine PushoutCocone.IsColimit.mk _
      (fun s => biproduct.desc fun j => (hpo j).desc (biproduct.ι X j ≫ s.inl)
        (biproduct.ι Y j ≫ s.inr) (by
          have := congrArg (fun t => biproduct.ι S j ≫ t) s.condition
          simpa only [biproduct.ι_map_assoc, Category.assoc] using this)) ?_ ?_ ?_
    · intro s
      apply biproduct.hom_ext'
      intro j
      rw [biproduct.ι_map_assoc, biproduct.ι_desc, IsPushout.inl_desc]
    · intro s
      apply biproduct.hom_ext'
      intro j
      rw [biproduct.ι_map_assoc, biproduct.ι_desc, IsPushout.inr_desc]
    · intro s m h1 h2
      apply biproduct.hom_ext'
      intro j
      rw [biproduct.ι_desc]
      apply (hpo j).hom_ext
      · rw [IsPushout.inl_desc, ← h1, biproduct.ι_map_assoc]
      · rw [IsPushout.inr_desc, ← h2, biproduct.ι_map_assoc]

