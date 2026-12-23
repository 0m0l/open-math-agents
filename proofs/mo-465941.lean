import OMAStatements.S_mo_465941
import Mathlib.Analysis.Calculus.Deriv.Mul

theorem OMA.solution : type_of% @OMA.S_mo_465941.main := by
  intro E _ _ b u u' t hs hu
  have hb : HasDerivAt (fun s => b (u s)) (b u') t := by
    simpa [Function.comp_def] using (b.hasFDerivAt.comp t hu.hasFDerivAt).hasDerivAt
  have h : HasDerivAt (fun s => b (u s) (u s)) (2 * b u' (u t)) t := by
    simpa only [hs (u t) u', two_mul] using hb.clm_apply hu
  refine ⟨h, ?_⟩
  rw [h.deriv]
  ring
