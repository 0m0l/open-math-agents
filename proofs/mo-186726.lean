import OMAStatements.S_mo_186726
open OMA.S_mo_186726
-- q = (1,1,1,0,0,0): tangentSmooth always fails at x = 0, t = 1; the vertex line and chart tests close by simp.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_186726.main) := fun h => by
  simpa [form, grad] using (h ![1,1,1,0,0,0] fun x => by simp [grad, funext_iff, Fin.forall_fin_succ]).2 (fun i x hi => by fin_cases i <;> contrapose! <;> simp_all [grad, form, Fin.forall_fin_succ]) 0 1
