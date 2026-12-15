import OMAReductions.R_Erdos1055_erdos_1055_R1

/-!
Erdős problem 1055 (https://www.erdosproblems.com/1055), Formal Conjectures authors.
For the registered amplification step, apply the maximum principle from
Mathlib.Data.Set.Finite.Lemmas (Johannes Hölzl, Mario Carneiro, Kyle Miller).
-/

theorem OMA.solution : OMA.R_Erdos1055_erdos_1055_R1.H3 := by
  intro seed larger r hfin
  obtain ⟨p, hp, hmax⟩ := Set.exists_max_image _ id hfin (seed r)
  obtain ⟨q, hpq, hq⟩ := larger r p hp
  exact (not_le_of_gt hpq) (hmax q hq)
