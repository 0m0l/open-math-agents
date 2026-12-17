import OMAStatements.S_mo_209013
import Mathlib

-- Credit: @pankajarm


open OMA.S_mo_209013 in
theorem OMA.solution : type_of% @OMA.S_mo_209013.main := by
  intro k _ n d hd f hf hz p
  have hcv : coneVertex k n ≠ 0 := by
    intro h
    have h1 := congrFun h (Fin.last n)
    simp [coneVertex] at h1
  constructor
  · intro h
    have hv := hz _ h
    have hp : p = Projectivization.mk k p.rep p.rep_nonzero := (Projectivization.mk_rep p).symm
    rw [hp]
    unfold coneVertexPt
    rw [Projectivization.mk_eq_mk_iff' k _ _ p.rep_nonzero hcv]
    refine ⟨p.rep (Fin.last n), ?_⟩
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [coneVertex]
    · have := congrFun hv j
      simp only [Function.comp_apply, Pi.zero_apply] at this
      simp [coneVertex, this, Fin.castSucc_ne_last]
  · intro h
    have hp : Projectivization.mk k p.rep p.rep_nonzero =
        Projectivization.mk k (coneVertex k n) hcv := by
      rw [Projectivization.mk_rep p, h]; rfl
    rw [Projectivization.mk_eq_mk_iff' k _ _ p.rep_nonzero hcv] at hp
    obtain ⟨a, ha⟩ := hp
    have h0 : p.rep ∘ Fin.castSucc = 0 := by
      funext j
      rw [← ha]
      simp [coneVertex, Fin.castSucc_ne_last]
    rw [h0, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    apply hf.coeff_eq_zero
    simp
    omega
