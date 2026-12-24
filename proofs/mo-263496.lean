import OMAStatements.S_mo_263496
import Mathlib

open MeasureTheory Filter Topology Set

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_263496.main) := by
  intro h
  have hexit : OMA.S_mo_263496.exit (Ioo (-1:ℝ) 1) (fun t (_ : Unit) => t) () = 1 := by
    unfold OMA.S_mo_263496.exit
    have : {t : ℝ | 0 < t ∧ t ∉ Ioo (-1:ℝ) 1} = Ici 1 := by
      ext t; simp only [mem_setOf_eq, mem_Ioo, mem_Ici, not_and, not_lt]
      constructor
      · rintro ⟨h1, h2⟩; exact h2 (by linarith)
      · intro h1; exact ⟨by linarith, fun _ => h1⟩
    rw [this, csInf_Ici]
  have key := h ℝ Unit (Measure.dirac ()) (Ioo (-1) 1) isOpen_Ioo
    (isConnected_Ioo (by norm_num)) 0 (by norm_num) (fun t _ => t)
    (fun _ _ => measurable_const) (by simp)
    (Eventually.of_forall (fun ω => ⟨fun t _ => continuousWithinAt_id,
      fun t _ => ⟨t, tendsto_nhdsWithin_of_tendsto_nhds tendsto_id⟩⟩))
    1 0 (by simp) (by simp)
    (by
      intro n t _ _ u
      rw [integral_dirac]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      simp [OMA.S_mo_263496.exponent]
      ring)
  have hs : {ω : Unit | (∃ s > 0, (fun t (_ : Unit) => t) s ω ∉ Ioo (-1:ℝ) 1) ∧
      0 < OMA.S_mo_263496.exit (Ioo (-1:ℝ) 1) (fun t (_ : Unit) => t) ω ∧
      ∃ y ∈ frontier (Ioo (-1:ℝ) 1),
        Tendsto (fun s => (fun t (_ : Unit) => t) s ω) (𝓝[<] (OMA.S_mo_263496.exit (Ioo (-1:ℝ) 1) (fun t (_ : Unit) => t) ω)) (𝓝 y)} = univ := by
    ext ω
    cases ω
    simp only [mem_setOf_eq, mem_univ, iff_true, hexit]
    refine ⟨⟨2, by norm_num, by norm_num⟩, by norm_num, 1, ?_, tendsto_nhdsWithin_of_tendsto_nhds tendsto_id⟩
    rw [frontier_Ioo (by norm_num)]; simp
  rw [hs] at key
  simp at key
