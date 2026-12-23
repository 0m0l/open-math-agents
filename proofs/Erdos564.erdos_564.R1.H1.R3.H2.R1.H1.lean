import OMAReductions.R_Erdos564_erdos_564_R1_H1_R3_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

/-! Count the extensions of a partial choice by freely assigning the complement. -/

private theorem count_fiber (n : ℕ) (S : Finset (Fin n)) (a : ↥S → Fin n) :
    (Finset.univ.filter (fun x : Fin n → Fin n => (fun i : ↥S => x i.val) = a)).card =
      n ^ (n - S.card) := by
  classical
  let e : {x : Fin n → Fin n // (fun i : ↥S => x i.val) = a} ≃
      ({i : Fin n // i ∉ S} → Fin n) :=
    { toFun := fun x i => x.val i.val
      invFun := fun y => ⟨fun i => if hi : i ∈ S then a ⟨i, hi⟩ else y ⟨i, hi⟩, by
        funext i
        simp [i.property]⟩
      left_inv := by
        intro x
        apply Subtype.ext
        funext i
        dsimp
        split <;> rename_i hi
        · exact (congrFun x.property ⟨i, hi⟩).symm
        · rfl
      right_inv := by
        intro y
        funext i
        simp [i.property] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun]
  simp [Fintype.card_subtype_compl]

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R3_H2_R1.H1 := count_fiber

