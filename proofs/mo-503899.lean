import OMAStatements.S_mo_503899

-- Problem: mo-503899
-- Statement: statements/mo-503899.lean (declaration OMA.S_mo_503899.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

open OMA.S_mo_503899 in
theorem OMA.solution : type_of% @OMA.S_mo_503899.main := by
  intro A _ _ _ θ L hθ ι _ K w hK hL hc hw hsum x hx
  unfold reflectionCone at *
  set S : AddSubmonoid A := AddSubmonoid.closure {x : A | ∃ z ∈ L, x = θ z * z} with hS
  have hmem : ∀ i, ∀ y ∈ S, w i • K i y ∈ S := by
    intro i y hy
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨z, hz, rfl⟩ := hy
      apply AddSubmonoid.subset_closure
      refine ⟨Real.sqrt (w i) • K i z, L.smul_mem (hL i z hz) _, ?_⟩
      simp only [map_mul, hc i z hz, map_smul, smul_mul_smul_comm, Real.mul_self_sqrt (hw i)]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, smul_add]; exact S.add_mem ha hb
  have hx' : x ∈ S.topologicalClosure := hx
  have : (∑ i, w i • K i x) ∈ S.topologicalClosure := by
    refine S.topologicalClosure.sum_mem ?_
    intro i _
    exact map_mem_closure (f := fun y => w i • K i y) ((hK i).const_smul (w i)) hx (fun y hy => hmem i y hy)
  exact this
