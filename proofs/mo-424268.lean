import OMAStatements.S_mo_424268

open CategoryTheory

noncomputable section

private abbrev Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

private abbrev zeroDifferential : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := Z
  d _ _ := 0

private abbrev singleDifferential : CochainComplex (ModuleCat.{0} ℤ) ℤ where
  X _ := Z
  d i j := if i = 0 ∧ j = 1 then 𝟙 Z else 0
  shape i j hij := by
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact (hij (by decide)).elim
    · rfl
  d_comp_d' i j k _ _ := by
    by_cases h : i = 0 ∧ j = 1 <;> simp [h]

private def step (i j : ℤ) : Z ⟶ Z :=
  if j + 1 = i then 𝟙 Z else 0

private theorem step_zero (i j : ℤ) (h : ¬ (ComplexShape.up ℤ).Rel j i) : step i j = 0 :=
  if_neg h

private def alpha : Homotopy (0 : zeroDifferential ⟶ zeroDifferential) 0 where
  hom := step
  zero := step_zero
  comm i := by simp [dNext, prevD, zeroDifferential]

private def g : zeroDifferential ⟶ singleDifferential := Homotopy.nullHomotopicMap step

private def beta : Homotopy g 0 :=
  Homotopy.nullHomotopy (C := zeroDifferential) (D := singleDifferential) step step_zero

/-- The two whiskered composites differ at the component from degree 2 to degree 1. -/
theorem OMA.solution : type_of% @OMA.S_mo_424268.main := by
  intro interchange
  have h := interchange zeroDifferential zeroDifferential singleDifferential 0 0 g 0 alpha beta
  have component := congrArg (fun s => Homotopy.hom s 2 1) h
  have hg : g.f 1 = 𝟙 Z := by
    rw [g, Homotopy.nullHomotopicMap_f (ComplexShape.up_mk 0 1 (by decide))
      (ComplexShape.up_mk 1 2 (by decide))]
    simp [step, zeroDifferential, singleDifferential]
  have hid : (𝟙 Z) = 0 := by
    simpa [Homotopy.trans_hom, Homotopy.compRight_hom, Homotopy.compLeft_hom,
      alpha, step, hg] using component
  have hOne : (1 : ℤ) = 0 := congrArg (fun m : Z ⟶ Z => m (1 : ℤ)) hid
  exact one_ne_zero hOne
