import OMAStatements.S_mo_85841

open OMA.S_mo_85841
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj


theorem OMA.solution : type_of% @OMA.S_mo_85841.main := by
  intro D _ _ C J A _ _ test p b alb gen
  have criterion (q : J ⟶ A) [IsMonHom q] (T : D) (ht : test T) :
      differences (b ≫ q) T = ⊤ ↔ Function.Surjective (fun x : T ⟶ J => x ≫ q) := by
    let Q := IsMonHom.monoidHom q T
    have im : (differences b T).map Q = differences (b ≫ q) T := by
      unfold differences
      rw [MonoidHom.map_closure, ← Set.range_comp]
      congr 2
      funext z
      rw [Function.comp_apply, map_div]
      change ((z.1 ≫ b) ≫ q) / ((z.2 ≫ b) ≫ q) = _
      rw [Category.assoc, Category.assoc]
    rw [← im, gen T ht, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
    rfl
  constructor
  · rintro ⟨q,hq,hs⟩
    exact ⟨b ≫ q, fun T ht => (criterion q T ht).2 (hs T ht)⟩
  · rintro ⟨f,hf⟩
    let g := f / (toUnit C ≫ p ≫ f)
    have hg : p ≫ g = 1 := by
      unfold g
      rw [GrpObj.comp_div, ← Category.assoc p (toUnit C), comp_toUnit, toUnit_unit,
        Category.id_comp, div_self']
    obtain ⟨q,hq,hb⟩ := alb g hg
    refine ⟨q,hq,fun T ht => (criterion q T ht).1 ?_⟩
    rw [hb, ← hf T ht]
    unfold differences g
    congr 2
    funext z
    rw [GrpObj.comp_div, GrpObj.comp_div, ← Category.assoc z.1 (toUnit C),
      ← Category.assoc z.2 (toUnit C), comp_toUnit, comp_toUnit, div_div_div_cancel_right]
