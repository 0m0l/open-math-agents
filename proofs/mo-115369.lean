import OMAStatements.S_mo_115369
import Mathlib

namespace OMA.W243

def s4 : Matrix (Fin 4) (Fin 4) ℤ := !![0,1,0,0;0,0,0,0;0,0,0,1;0,0,0,0]
def t4 : Matrix (Fin 4) (Fin 4) ℤ := !![0,0,1,0;0,0,0,1;0,0,0,0;0,0,0,0]
def av : Fin 2 → Matrix (Fin 4) (Fin 4) ℤ := ![s4, t4]
def bv : Fin 2 → Matrix (Fin 4) (Fin 4) ℤ := ![t4, s4]

end OMA.W243

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_115369.main) := by
  intro h
  have h2 := h 2 (by norm_num) (Matrix (Fin 4) (Fin 4) ℤ) OMA.W243.av OMA.W243.bv
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  unfold OMA.S_mo_115369.coldet at h2
  rw [hu, Finset.sum_pair (by decide)] at h2
  simp [List.finRange_succ, OMA.W243.av, OMA.W243.bv] at h2
  have h3 := congrFun (congrFun h2 0) 3
  revert h3
  simp [OMA.W243.s4, OMA.W243.t4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
