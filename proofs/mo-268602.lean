import OMAStatements.S_mo_268602
import Mathlib

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal in
theorem OMA.solution : type_of% @OMA.S_mo_268602.main := by
  intro C D _ _ _ _ _ _ F _ _ hsep hlift X Y
  have key : ∀ p' : 𝟙_ C ⟶ (ihom X).obj Y,
      MonoidalClosed.uncurry ((ε F ≫ F.map p') ≫ OMA.S_mo_268602.comparison F X Y)
        = (F.obj X ◁ ε F ≫ μ F X (𝟙_ C)) ≫ F.map (MonoidalClosed.uncurry p') := by
    intro p'
    unfold OMA.S_mo_268602.comparison
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      MonoidalClosed.uncurry_eq]
    simp
  constructor
  intro Z a b hab
  apply hsep.def
  intro h
  obtain ⟨p', hp'⟩ := hlift _ (h ≫ a)
  obtain ⟨q', hq'⟩ := hlift _ (h ≫ b)
  have hp'' : ε F ≫ F.map p' = h ≫ a := hp'
  have hq'' : ε F ≫ F.map q' = h ≫ b := hq'
  rw [← hp'', ← hq'']
  have e1 : (ε F ≫ F.map p') ≫ OMA.S_mo_268602.comparison F X Y
      = (ε F ≫ F.map q') ≫ OMA.S_mo_268602.comparison F X Y := by
    rw [hp'', hq'', Category.assoc, Category.assoc, hab]
  have e2 := congrArg MonoidalClosed.uncurry e1
  rw [key, key] at e2
  have e3 := (cancel_epi _).mp e2
  have e4 := F.map_injective e3
  have e5 := MonoidalClosed.uncurry_injective e4
  rw [e5]
