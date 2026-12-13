import OMAReductions.R_Erdos564_erdos_564_R1_H1_R3_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R1_H1_R3_H2_R1.H1 := by
  intro n S a
  let extend (g : ↥(Sᶜ) → Fin n) (i : Fin n) :=
    if h : i ∈ S then a ⟨i, h⟩ else g ⟨i, mem_compl.mpr h⟩
  have inj : Function.Injective extend := by
    intro g g' he
    funext i
    simpa [extend, mem_compl.mp i.property] using congrFun he i.val
  have fiber :
      univ.filter (fun x : Fin n → Fin n => (fun i : ↥S => x i.val) = a) =
        univ.image extend := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hx
      refine ⟨fun i => x i.val, ?_⟩
      funext i
      by_cases h : i ∈ S
      · simpa [extend, h] using (congrFun hx ⟨i, h⟩).symm
      · simp [extend, h]
    · rintro ⟨g, rfl⟩
      funext i
      simp [extend, i.property]
  rw [fiber, card_image_of_injective _ inj]
  simp [Fintype.card_fun, card_compl]
