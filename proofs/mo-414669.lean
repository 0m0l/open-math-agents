import OMAStatements.S_mo_414669

namespace OMA.S_mo_414669_Proof

open CategoryTheory Simplicial OMA.S_mo_414669

universe u

private def pt : SSet.{u} where
  obj _ := PUnit.{u + 1}
  map _ := ↾(fun _ => PUnit.unit)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl

private lemma joinObj_map_apply {A B : SSet.{u}} {n m : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) (x : Cell A B n) :
    (joinObj A B).map f x = restrict f x := rfl

private def δ0_2 : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ (n := 1) 0
private def δ1_2 : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ (n := 1) 1
private def δ2_2 : ⦋1⦌ ⟶ ⦋2⦌ := SimplexCategory.δ (n := 1) 2
private def δ0_1 : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (n := 0) 0
private def δ1_1 : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ (n := 0) 1

private def HasBad2Simplex (X : SSet.{u}) : Prop :=
  ∃ s : X.obj (Opposite.op ⦋2⦌),
    X.map δ0_1.op (X.map δ0_2.op s) = X.map δ1_1.op (X.map δ0_2.op s) ∧
    X.map δ1_2.op s ≠ X.map δ2_2.op s

private lemma hasBad2Simplex_of_iso {X Y : SSet.{u}} (e : X ≅ Y)
    (h : HasBad2Simplex X) : HasBad2Simplex Y := by
  rcases h with ⟨s, hdeg, hne⟩
  refine ⟨e.hom.app (Opposite.op ⦋2⦌) s, ?_, ?_⟩
  · have nat1 (f : Opposite.op ⦋2⦌ ⟶ Opposite.op ⦋1⦌) (x : X.obj (Opposite.op ⦋2⦌)) :
        Y.map f (e.hom.app _ x) = e.hom.app _ (X.map f x) :=
      ConcreteCategory.congr_hom (e.hom.naturality f).symm x
    have nat0 (f : Opposite.op ⦋1⦌ ⟶ Opposite.op ⦋0⦌) (x : X.obj (Opposite.op ⦋1⦌)) :
        Y.map f (e.hom.app _ x) = e.hom.app _ (X.map f x) :=
      ConcreteCategory.congr_hom (e.hom.naturality f).symm x
    rw [nat1, nat0, nat0, hdeg]
  · intro heq
    have nat1 (f : Opposite.op ⦋2⦌ ⟶ Opposite.op ⦋1⦌) :
        Y.map f (e.hom.app _ s) = e.hom.app _ (X.map f s) :=
      ConcreteCategory.congr_hom (e.hom.naturality f).symm s
    rw [nat1, nat1] at heq
    have hinv := congrArg (fun z => e.inv.app (Opposite.op ⦋1⦌) z) heq
    have hl : e.inv.app (Opposite.op ⦋1⦌) (e.hom.app (Opposite.op ⦋1⦌) (X.map δ1_2.op s)) =
        X.map δ1_2.op s :=
      ConcreteCategory.congr_hom (e.hom_inv_id_app (Opposite.op ⦋1⦌)) (X.map δ1_2.op s)
    have hr : e.inv.app (Opposite.op ⦋1⦌) (e.hom.app (Opposite.op ⦋1⦌) (X.map δ2_2.op s)) =
        X.map δ2_2.op s :=
      ConcreteCategory.congr_hom (e.hom_inv_id_app (Opposite.op ⦋1⦌)) (X.map δ2_2.op s)
    rw [hl, hr] at hinv
    exact hne hinv

private def t01Hom : ⦋1⦌ ⟶ ⦋1⦌ := 𝟙 ⦋1⦌

private def t001Hom : ⦋2⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i = 2 then 1 else 0, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

private def t011Hom : ⦋2⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i = 0 then 0 else 1, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

private lemma t01Hom_ne_const0 : t01Hom ≠ ⦋1⦌.const ⦋1⦌ 0 := by
  intro h
  have := SimplexCategory.congr_toOrderHom_apply h 1
  exact (by decide : (1 : Fin 2) ≠ 0) this

private lemma t01Hom_ne_const1 : t01Hom ≠ ⦋1⦌.const ⦋1⦌ 1 := by
  intro h
  have := SimplexCategory.congr_toOrderHom_apply h 0
  exact (by decide : (0 : Fin 2) ≠ 1) this

private lemma t001Hom_ne_const0 : t001Hom ≠ ⦋2⦌.const ⦋1⦌ 0 := by
  intro h
  have := SimplexCategory.congr_toOrderHom_apply h 2
  exact (by decide : (1 : Fin 2) ≠ 0) this

private lemma t001Hom_ne_const1 : t001Hom ≠ ⦋2⦌.const ⦋1⦌ 1 := by
  intro h
  have := SimplexCategory.congr_toOrderHom_apply h 0
  exact (by decide : (0 : Fin 2) ≠ 1) this

private lemma t011Hom_ne_const0 : t011Hom ≠ ⦋2⦌.const ⦋1⦌ 0 := by
  intro h
  have := SimplexCategory.congr_toOrderHom_apply h 1
  exact (by decide : (1 : Fin 2) ≠ 0) this

private lemma t011Hom_ne_const1 : t011Hom ≠ ⦋2⦌.const ⦋1⦌ 1 := by
  intro h
  have := SimplexCategory.congr_toOrderHom_apply h 0
  exact (by decide : (0 : Fin 2) ≠ 1) this

private def t01 : Interior ⦋1⦌ := ⟨t01Hom, t01Hom_ne_const0, t01Hom_ne_const1⟩
private def t001 : Interior ⦋2⦌ := ⟨t001Hom, t001Hom_ne_const0, t001Hom_ne_const1⟩
private def t011 : Interior ⦋2⦌ := ⟨t011Hom, t011Hom_ne_const0, t011Hom_ne_const1⟩

private lemma comp_δ0_t001 : δ0_2 ≫ t001Hom = t01Hom := by
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i <;> decide

private lemma comp_δ1_t001 : δ1_2 ≫ t001Hom = t01Hom := by
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i <;> decide

private lemma comp_δ2_t001 : δ2_2 ≫ t001Hom = ⦋1⦌.const ⦋1⦌ 0 := by
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i <;> decide

private lemma comp_δ0_t011 : δ0_2 ≫ t011Hom = ⦋1⦌.const ⦋1⦌ 1 := by
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i <;> decide

private lemma comp_δ1_t011 : δ1_2 ≫ t011Hom = t01Hom := by
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i <;> decide

private lemma comp_δ2_t011 : δ2_2 ≫ t011Hom = t01Hom := by
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i <;> decide

private lemma comp_δ0_t01 : δ0_1 ≫ t01Hom = ⦋0⦌.const ⦋1⦌ 1 := by
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i
  decide

private lemma comp_δ1_t01 : δ1_1 ≫ t01Hom = ⦋0⦌.const ⦋1⦌ 0 := by
  apply SimplexCategory.Hom.ext
  ext i
  fin_cases i
  decide

private lemma const1_ne_const0 (n : SimplexCategory) :
    n.const ⦋1⦌ 1 ≠ n.const ⦋1⦌ 0 := by
  intro h
  have := SimplexCategory.congr_toOrderHom_apply h 0
  exact (by decide : (1 : Fin 2) ≠ 0) this

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

private lemma interior2_cases (t : Interior ⦋2⦌) : t = t001 ∨ t = t011 := by
  have h0 : t.val.toOrderHom 0 = 0 := by
    rcases fin2_eq_zero_or_one (t.val.toOrderHom 0) with h | h1
    · exact h
    · exfalso
      apply t.property.2
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      have hle : t.val.toOrderHom 0 ≤ t.val.toOrderHom i :=
        t.val.toOrderHom.monotone (Fin.zero_le i)
      rw [h1] at hle
      exact le_antisymm (Fin.le_last _) hle
  have h2 : t.val.toOrderHom 2 = 1 := by
    rcases fin2_eq_zero_or_one (t.val.toOrderHom 2) with h0' | h
    · exfalso
      apply t.property.1
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      have hle : t.val.toOrderHom i ≤ t.val.toOrderHom 2 :=
        t.val.toOrderHom.monotone (Fin.le_last i)
      rw [h0'] at hle
      exact le_antisymm hle (Fin.zero_le _)
    · exact h
  rcases fin2_eq_zero_or_one (t.val.toOrderHom 1) with h1 | h1
  · left
    apply Subtype.ext
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · right
    apply Subtype.ext
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

private lemma hasBad2Simplex_left :
    HasBad2Simplex (joinObj (joinObj pt.{u} pt.{u}) pt.{u}) := by
  let x : Cell pt.{u} pt.{u} (Opposite.op ⦋2⦌) := .inr (.inr (PUnit.unit, t001, PUnit.unit))
  let s : Cell (joinObj pt.{u} pt.{u}) pt.{u} (Opposite.op ⦋2⦌) :=
    .inr (.inr (x, t011, PUnit.unit))
  refine ⟨s, ?_, ?_⟩
  · simp only [s, joinObj_map_apply, restrict, collapse, Quiver.Hom.unop_op, t011, comp_δ0_t011,
      const1_ne_const0, ↓reduceDIte]
    rfl
  · simp only [s, x, joinObj_map_apply, restrict, collapse, Quiver.Hom.unop_op,
      t011, t001, comp_δ1_t011, comp_δ2_t011, comp_δ1_t001, comp_δ2_t001,
      t01Hom_ne_const0, t01Hom_ne_const1, ↓reduceDIte]
    intro h
    cases h

private lemma not_hasBad2Simplex_right :
    ¬ HasBad2Simplex (joinObj pt.{u} (joinObj pt.{u} pt.{u})) := by
  rintro ⟨s, hdeg, hne⟩
  rcases s with a | (y | ⟨a, tout, y⟩)
  · exact hne rfl
  · rcases y with b | (c | ⟨b, tin, c⟩)
    · exact hne rfl
    · exact hne rfl
    · rcases interior2_cases tin with rfl | rfl
      · simp only [joinObj_map_apply, restrict, collapse, Quiver.Hom.unop_op, t001,
          comp_δ0_t001, t01Hom_ne_const0, t01Hom_ne_const1, comp_δ0_t01, comp_δ1_t01,
          const1_ne_const0, ↓reduceDIte] at hdeg
        cases hdeg
      · apply hne
        simp only [joinObj_map_apply, restrict, collapse, Quiver.Hom.unop_op, t011,
          comp_δ1_t011, comp_δ2_t011, t01Hom_ne_const0, t01Hom_ne_const1, ↓reduceDIte]
        rfl
  · rcases interior2_cases tout with rfl | rfl
    · simp only [joinObj_map_apply, restrict, collapse, Quiver.Hom.unop_op, t001,
        comp_δ0_t001, t01Hom_ne_const0, t01Hom_ne_const1, comp_δ0_t01, comp_δ1_t01,
        const1_ne_const0, ↓reduceDIte] at hdeg
      cases hdeg
    · rcases y with b | (c | ⟨b, tin, c⟩)
      · apply hne
        simp only [joinObj_map_apply, restrict, collapse, Quiver.Hom.unop_op, t011,
          comp_δ1_t011, comp_δ2_t011, t01Hom_ne_const0, t01Hom_ne_const1, ↓reduceDIte]
        rfl
      · apply hne
        simp only [joinObj_map_apply, restrict, collapse, Quiver.Hom.unop_op, t011,
          comp_δ1_t011, comp_δ2_t011, t01Hom_ne_const0, t01Hom_ne_const1, ↓reduceDIte]
        rfl
      · rcases interior2_cases tin with rfl | rfl
        · simp only [joinObj_map_apply, restrict, collapse, Quiver.Hom.unop_op,
            t011, t001, comp_δ0_t011, comp_δ0_t001, const1_ne_const0,
            t01Hom_ne_const0, t01Hom_ne_const1, comp_δ0_t01, comp_δ1_t01, ↓reduceDIte] at hdeg
          cases hdeg
        · apply hne
          simp only [joinObj_map_apply, restrict, collapse, Quiver.Hom.unop_op, t011,
            comp_δ1_t011, comp_δ2_t011, t01Hom_ne_const0, t01Hom_ne_const1, ↓reduceDIte]
          rfl

private theorem solution_aux : IsEmpty (leftAssoc.{u} ≅ rightAssoc.{u}) := by
  refine ⟨fun α => ?_⟩
  let e : joinObj (joinObj pt.{u} pt.{u}) pt.{u} ≅
      joinObj pt.{u} (joinObj pt.{u} pt.{u}) :=
    α.app (pt.{u}, (pt.{u}, pt.{u}))
  exact not_hasBad2Simplex_right (hasBad2Simplex_of_iso e hasBad2Simplex_left)

end OMA.S_mo_414669_Proof

theorem OMA.solution : type_of% @OMA.S_mo_414669.main :=
  OMA.S_mo_414669_Proof.solution_aux
