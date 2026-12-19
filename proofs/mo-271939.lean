import OMAStatements.S_mo_271939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_271939.main := by
  intro n adj _ hall
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun s : Fin n => Finset.univ.filter (fun t => adj s t))).mp hall
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hinj
  refine ⟨fun s t => if f s = t then (1 : ℝ) else 0, ?_, ?_, ?_, ?_⟩
  · intro s t; dsimp only; split_ifs <;> norm_num
  · intro s t hst
    have := hf s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
    have hne : f s ≠ t := fun h => hst (h ▸ this)
    simp [hne]
  · intro s; simp
  · intro t
    obtain ⟨s0, hs0⟩ := hbij.2 t
    rw [Finset.sum_eq_single s0]
    · simp [hs0]
    · intro b _ hb
      have : f b ≠ t := fun h => hb (hinj (h.trans hs0.symm))
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
