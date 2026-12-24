import OMAStatements.S_mo_295120
import Mathlib
open OMA.S_mo_295120

theorem OMA.solution : type_of% @OMA.S_mo_295120.main := by
  refine ⟨fun m dm r dr g z hr => ?_, fun v vt dρ dp dz D ρ ρt g hρ => and_congr_right fun _ => and_congr_right fun ht => forall_congr' fun i => ?_⟩
  · have hl (a b : ℝ) : HasDerivAt (fun s : ℝ => a + s * b) b 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
    have := ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hl (m i) (dm i)).pow 2).div ((hl r dr).const_mul 2) (by simp [hr.ne'])).add (((hl r dr).mul_const g).mul_const z)
    convert this using 1 <;> try rfl
    simp [Fin.sum_univ_three]
    field_simp
    ring
  subst ht
  simp [momentumRhs, Fin.sum_univ_three]
  constructor <;> intro h <;> field_simp at * <;> linarith
