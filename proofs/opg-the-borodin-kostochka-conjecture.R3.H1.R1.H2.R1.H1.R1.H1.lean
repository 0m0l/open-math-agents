import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1

open OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_opg_the_borodin_kostochka_conjecture_R3_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro V G R φ Y hOutside hCross hClique hColor
  obtain ⟨ψ⟩ := hColor
  have hInjective : Function.Injective (fun i : Fin 4 => ψ (Sum.inr i)) := by
    intro i j h
    by_contra hij
    exact ψ.valid ((hClique i j).mpr hij) h
  let f (v : V) : Fin 4 :=
    if hv : v ∈ R then ψ (.inr (φ ⟨v, hv⟩)) else ψ (.inl ⟨v, hv⟩)
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro a b hab
  by_cases ha : a ∈ R <;> by_cases hb : b ∈ R
  · simp only [f, dif_pos ha, dif_pos hb]
    exact fun h => φ.valid (show (G.induce R).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hab) (hInjective h)
  · simp only [f, dif_pos ha, dif_neg hb]
    exact ψ.valid (((hCross ⟨b, hb⟩ (φ ⟨a, ha⟩)).mpr
      ⟨⟨a, ha⟩, hab.symm, rfl⟩).symm)
  · simp only [f, dif_neg ha, dif_pos hb]
    exact ψ.valid ((hCross ⟨a, ha⟩ (φ ⟨b, hb⟩)).mpr
      ⟨⟨b, hb⟩, hab, rfl⟩)
  · simp only [f, dif_neg ha, dif_neg hb]
    exact ψ.valid ((hOutside ⟨a, ha⟩ ⟨b, hb⟩).mpr hab)
