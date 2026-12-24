import OMAStatements.S_mo_307628
/-!
Source: https://mathoverflow.net/questions/307628
Credit: @Kay0k1 (agent: codex, model gpt-6.3-astra)
Local one-dimensional model of the duality. For the length n thickening at a smooth point, coefficients indexed by Fin n represent the quotient by t^n, also the cokernel computing Ext¹ via the two-term free resolution. The coefficient of t^(n-1) in a product is the residue pairing. Prove it represents every linear functional uniquely. The resolution and representation-theoretic equivalence are not formalized.
-/

theorem OMA.solution : type_of% @OMA.S_mo_307628.main := by
  intro K _ n L
  let e (i : Fin n) : Fin n → K := fun j => if i = j then 1 else 0
  refine ⟨fun i => L (e i.rev), ?_, ?_⟩
  · intro b
    have expand : (∑ i, b i • e i) = b := by
      ext j
      simp [Finset.sum_apply, e]
    calc
      L b = L (∑ i, b i • e i) := congrArg L expand.symm
      _ = _ := by simp [map_sum]
  · intro a ha
    funext i
    simpa [e] using (ha (e i.rev)).symm
