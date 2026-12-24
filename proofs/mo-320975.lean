import OMAStatements.S_mo_320975

/-!
Source: https://mathoverflow.net/questions/320975
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: only the residue side of the analogy, made precise. For f holomorphic on a disc and continuous on its closure, the integral of the closed form f(z) dz / (z - w) over the boundary circle equals 2 pi i f(w) for every interior point w, so the value does not depend on which enclosing circle (homologous cycle) is used. The BV formalism, odd symplectic geometry and any functorial relation between the two are not formalized.
-/

open OMA.S_mo_320975

theorem OMA.solution : type_of% @OMA.S_mo_320975.main := by
  intro f c w R hf hw
  exact hf.circleIntegral_sub_inv_smul hw
