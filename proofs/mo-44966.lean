import OMAStatements.S_mo_44966
import Mathlib

-- Problem: mo-44966
-- Upstream: https://mathoverflow.net/questions/44966
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_44966 OMA.S_mo_44966.Presentation

theorem OMA.solution : type_of% @OMA.S_mo_44966.main := by
  intro caseAC k _ _ n d P f ha hc hr x hx ho
  have hg : (P.baseChange f).groupPoints (RingHom.id _) = P.groupPoints f := by
    ext g
    simp [groupPoints, baseChange, zeros]
  have hv : (P.baseChange f).varietyPoints (RingHom.id _) = P.varietyPoints f := by
    ext y
    simp [varietyPoints, baseChange, zeros]
  have he : (P.baseChange f).act (RingHom.id _) = P.act f := by
    funext g y i
    simp [act, baseChange, MvPolynomial.eval₂_map]
  have hb : (P.baseChange f).IsAction (RingHom.id _) := by
    constructor <;> simp only [hg, hv, he]
    · exact ha.one_mem
    · exact ha.mul_mem
    · exact ha.inv_mem
    · exact ha.act_mem
    · exact ha.one_act
    · exact ha.mul_act
  have hy : f ∘ x ∈ P.varietyPoints f := by
    intro p hp
    rw [id_eq, ← MvPolynomial.eval₂_comp]
    have hz : MvPolynomial.eval x p = 0 := hx p hp
    rw [hz, map_zero]
  have h := caseAC (AlgebraicClosure k) n d (P.baseChange f) hb
  simp only [orbit, stabilizer, hg, hv, he] at h
  exact h hc hr (f ∘ x) hy ho
