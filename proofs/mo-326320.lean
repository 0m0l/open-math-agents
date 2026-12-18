import OMAStatements.S_mo_326320

open CategoryTheory Limits

theorem OMA.solution : type_of% @OMA.S_mo_326320.main := by
  intro J C _ _ F t ht c
  constructor
  · intro h
    refine ⟨fun {W} f g hfg => h W f g fun j => ?_⟩
    rw [← ht.fac c j, ← Category.assoc, hfg, Category.assoc]
  · intro hm W f g hfg
    apply hm.right_cancellation
    apply ht.hom_ext
    intro j
    simp only [Category.assoc, ht.fac]
    exact hfg j
