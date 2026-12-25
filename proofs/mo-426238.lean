import OMAStatements.S_mo_426238
import Mathlib

namespace OMA.P_mo_426238

open OMA.S_mo_426238

end OMA.P_mo_426238

open OMA.P_mo_426238 OMA.S_mo_426238 in
theorem OMA.solution : type_of% @OMA.S_mo_426238.main := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · intro L _ B hsym u v w
    constructor
    · simp only [mukaiPair, hsym u.2.1 v.2.1]; ring
    · simp only [mukaiPair, Prod.fst_add, Prod.snd_add, map_add, AddMonoidHom.add_apply]; ring
  · intro L _ B M hM
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext <;> simp
    · simp [mukaiPair]
    · simp [mukaiPair, hM]
    · simp [mukaiPair, hM]
    · simp [mukaiPair]
  · intro L _ B M k hM
    simp only [mukaiPair, hM]
    omega
  · intro h0 h1 h2 e0 e2 h; omega
  · intro e0 e1 e2 h0 h2 h; omega
  · intro L _ B H M hMH
    simp [slopeOf, hMH]
