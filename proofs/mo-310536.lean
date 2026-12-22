import OMAStatements.S_mo_310536
-- Same chart p x = (x, 0), q = Prod.fst; the image identity is closed by aesop and independence by one simpa.

open OMA.S_mo_310536

theorem OMA.solution : type_of% @OMA.S_mo_310536.main := by
  intro n r U hU
  refine ⟨fun j _ => Fintype.linearIndependent_iff.2 fun c hc i => ?_, fun x => (x, 0), Prod.fst, by fun_prop, by fun_prop,
      hU.preimage (by fun_prop), by ext; aesop (add simp singular), fun _ => rfl, fun j _ h => Prod.ext rfl h.symm⟩
  let L (i) : Jet n r →L[ℝ] ℝ := .proj i ∘L .snd ℝ _ _
  have h (i) : fderiv ℝ (Y i) j = L i := (L i).hasFDerivAt.fderiv
  simpa [h, L, Pi.single_apply] using DFunLike.congr_fun hc (0, Pi.single i 1)
