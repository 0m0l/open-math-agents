import OMAStatements.S_mo_217873

theorem OMA.solution : type_of% @OMA.S_mo_217873.main := by
  intro X _ _ _ Y _ I r hc _ hsep hfin
  let F : X → (I → Y) := fun x i => r i x
  have hF : Continuous F := continuous_pi hc
  have hinj : Function.Injective F := fun x z h => hsep x z (congrFun h)
  have hsurj : Function.Surjective F := by
    intro v
    let fiber (i : I) : Set X := {x | r i x = v i}
    have hfiber (i : I) : IsClosed (fiber i) :=
      isClosed_eq (hc i) continuous_const
    have hfinite (s : Finset I) : (⋂ i ∈ s, fiber i).Nonempty := by
      obtain ⟨x, hx⟩ := hfin s v
      exact ⟨x, Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr (hx i)⟩
    obtain ⟨x, hx⟩ := CompactSpace.iInter_nonempty hfiber hfinite
    exact ⟨x, funext (Set.mem_iInter.mp hx)⟩
  let e := Equiv.ofBijective F ⟨hinj, hsurj⟩
  exact ⟨e.toHomeomorphOfContinuousClosed hF hF.isClosedMap⟩
