import OMAStatements.S_mo_235432
import Mathlib

open OMA.S_mo_235432 Module

theorem OMA.solution : type_of% @OMA.S_mo_235432.main := by
  refine ⟨rfl, rfl, ⟨fun i _ _ => Basis.finTwoProd ℝ i, fun _ => continuous_const, by simp, by simp, fun _ _ => (Basis.finTwoProd ℝ).linearIndependent⟩, ?_, ⟨fun _ _ _ => (1, 0), fun _ => continuous_const, by simp, by simp, fun _ _ => by simp⟩, ?_⟩
  · rintro ⟨v, _, _, _, h⟩
    simpa [finrank_prod] using (h 0 0).fintype_card_le_finrank
  rintro ⟨v, hc, _, ht, hi⟩
  let d x := (v 0 x 0).1 * (v 1 x 0).2 - (v 1 x 0).1 * (v 0 x 0).2
  have cv i : Continuous fun x => v i x 0 := (hc i).comp (continuous_id.prodMk continuous_const)
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := 0) (b := 1) (f := d) (((cv 0).fst.mul (cv 1).snd).sub ((cv 1).fst.mul (cv 0).snd)).continuousOn (show 0 ∈ Set.uIcc (d 0) (d 1) by simp [d, fun i => show v i 1 0 = ((v i 0 0).1, -(v i 0 0).2) by simpa using ht i 0 0, Set.mem_uIcc];exact le_total _ _)
  have L := Fintype.linearIndependent_iff.1 (hi x 0)
  have h1 := L ![1, 0]
  have h2 := L ![(v 1 x 0).2, -(v 0 x 0).2]
  have h3 := L ![(v 1 x 0).1, -(v 0 x 0).1]
  simp [Fin.sum_univ_two, Prod.ext_iff, Fin.forall_fin_two, d] at h1 h2 h3 hx
  exact h1 (h3 (by linarith) (by linarith)).2 (h2 (by linarith) (by linarith)).2
