import OMAStatements.S_mo_262563

/-!
Source: https://mathoverflow.net/questions/262563
Credit: @Kay0k1

Split gerbe case in an arbitrary category: a split atlas projection coequalizes its kernel pair universally, even after any functor (in particular a change of category modeling analytification). No analytic stack construction or nonsplit descent.
-/

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_262563.main := by
  intro C D _ _ F A B q s hs V f hf
  have e : F.map s ≫ F.map q = 𝟙 (F.obj B) := by rw [← F.map_comp, hs, F.map_id]
  refine ⟨F.map s ≫ f, ?_, ?_⟩
  · have h := hf _ (F.map q ≫ F.map s) (𝟙 _) (by simp [e])
    simpa using h
  · intro g hg
    rw [← hg, ← CategoryTheory.Category.assoc, e, CategoryTheory.Category.id_comp]
