import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1.H1 := by
  intro V G S hLeft hRight
  classical
  obtain ⟨c⟩ := hLeft
  obtain ⟨d⟩ := hRight
  let color (v : V) : Fin 8 :=
    if h : v ∈ S then ⟨(c ⟨v, h⟩).val, by omega⟩
    else ⟨4 + (d ⟨v, h⟩).val, by omega⟩
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro u v huv he
  have hv := congrArg Fin.val he
  by_cases hu : u ∈ S <;> by_cases hw : v ∈ S
  · simp only [color, dif_pos hu, dif_pos hw] at hv
    exact c.valid (v := ⟨u, hu⟩) (w := ⟨v, hw⟩) huv (Fin.ext hv)
  · simp only [color, dif_pos hu, dif_neg hw] at hv
    omega
  · simp only [color, dif_neg hu, dif_pos hw] at hv
    omega
  · simp only [color, dif_neg hu, dif_neg hw] at hv
    exact d.valid (v := ⟨u, hu⟩) (w := ⟨v, hw⟩) huv (Fin.ext (by omega))
