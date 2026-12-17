import OMAStatements.S_mo_187867
import Mathlib
open OMA.S_mo_187867
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187867.main) := by
  intro h
  have := congrFun (h (fun x v => ![-v 1,v 0,-v 3,v 2,x 0*v 4-(1+x 0^2)*v 5,v 4-x 0*v 5]) ?_ ?_ ?_ ?_ ?_ 0 ![1,0,0,0,0,0] ![0,0,0,0,1,0]) 5
  · simp [nij, d] at this
  · intro z _
    have (i : Fin 6) : AnalyticAt ℝ (fun x : V × V => x.1 i) z := analyticAt_pi_iff.1 analyticAt_fst i
    have (i : Fin 6) : AnalyticAt ℝ (fun x : V × V => x.2 i) z := analyticAt_pi_iff.1 analyticAt_snd i
    apply AnalyticAt.pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  all_goals intros; ext i; fin_cases i <;> simp [inc, ii] <;> ring
