import OMAStatements.S_mo_285593

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_285593.main := by
  intro C _ S I W e he diag hdiag swap hswap X f H hH
  let Z : OMA.S_mo_285593.Pre S :=
    { X := fun n => I.obj (X n)
      step := fun n => swap (X n) ≫ diag (S.obj (X n)) ≫ I.map (H n) }
  refine ⟨Z, fun b => ⟨⟨fun n => (e b).app (X n), ?_⟩, fun n => he b (X n)⟩⟩
  intro n
  change S.map ((e b).app (X n)) ≫ swap (X n) ≫ diag (S.obj (X n)) ≫ I.map (H n) =
    f b n ≫ (e b).app (X (n + 1))
  have naturality :
      H n ≫ (e b).app (X (n + 1)) = (e b).app (I.obj (S.obj (X n))) ≫ I.map (H n) :=
    (e b).naturality (H n)
  rw [← Category.assoc, hswap, ← Category.assoc, hdiag, Category.assoc,
    ← naturality, ← Category.assoc, hH]
