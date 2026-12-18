import OMAStatements.S_mo_242232
import Mathlib
open OMA.S_mo_242232
private def tr (t : ℤ) : Mat := !![1,t;0,1]
private lemma eqcos (N p m : ℕ) : cos N (B p m) = cos N (B p 0) := by
  ext X
  refine ⟨fun ⟨g,hg,e⟩ => ⟨g * tr (-m), ?_, ?_⟩, fun ⟨g,hg,e⟩ => ⟨g * tr m, ?_, ?_⟩⟩
  all_goals first
    | exact ⟨by simp [Matrix.det_mul, hg.1, tr, Matrix.det_fin_two], by simpa [Matrix.mul_apply, tr, Fin.sum_univ_two] using hg.2⟩
    | simp [← e, Matrix.mul_assoc, tr, B]
theorem OMA.solution : type_of% @OMA.S_mo_242232.main := by
  intro N p hN hp hdiv
  refine ⟨fun m _ => eqcos N p m, _, ⟨1, by simp [G], !![1,0;(N:ℤ),1], by simp [G, Matrix.det_fin_two], rfl⟩, fun m hm => ?_⟩
  rw [eqcos]
  rintro ⟨g, ⟨-, k, hk⟩, he⟩
  have := congrArg (· 1 0) he
  simp [B, Matrix.mul_apply, Fin.sum_univ_two, hk, mul_assoc, hN.ne'] at this
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.1 ⟨k, by simp [← this, mul_comm]⟩)
