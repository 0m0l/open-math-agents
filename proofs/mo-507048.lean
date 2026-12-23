import OMAStatements.S_mo_507048

open OMA.S_mo_507048

theorem OMA.solution : type_of% @OMA.S_mo_507048.main := by
  intro S Test Section data A zero add morphism addMor addUnit rigid
  intro etale fiber comm assoc shearIso criterion sectionExists fiberLaw
  intro commOf assocOf shearOf addComm addAssoc
  have lifts : ∀ t, UniqueLift (data t) := by
    intro t
    let d := data t
    change UniqueLift d
    have vanishes : d.obs = d.zero :=
      d.kunneth _ _ (d.leftVanish.trans d.leftZero.symm)
        (d.rightVanish.trans d.rightZero.symm)
    obtain ⟨initial⟩ := d.complete vanishes
    obtain ⟨f, hf⟩ := d.adjust initial (d.eval d.identity)
    refine ⟨f, ⟨d.axisInj _ _ ((d.compatL f).trans hf),
      d.axisInj _ _ ((d.compatR f).trans hf)⟩, ?_⟩
    intro g hg
    apply d.originInj
    calc
      d.origin g = d.eval (d.left g) := (d.compatL g).symm
      _ = d.eval d.identity := congrArg d.eval hg.1
      _ = d.origin f := hf.symm
  have fibers : ∀ s, One (fun f => morphism s f ∧ unital (zero s) f) := by
    intro s
    refine ⟨add s, ⟨addMor s, addUnit s⟩, ?_⟩
    intro f hf
    have u := hf.2
    have a := addUnit s
    funext x y
    simpa only [(a x).1, (a y).2, (u x).1, (u y).2] using
      rigid s f hf.1 (u (zero s)).1 x (zero s) (zero s) y
  obtain ⟨g⟩ := sectionExists (criterion lifts) fibers
  have eqAdd : ∀ s, fiber g s = add s := by
    intro s
    obtain ⟨f, _, unique⟩ := fibers s
    exact (unique _ (fiberLaw g s)).trans (unique _ ⟨addMor s, addUnit s⟩).symm
  refine ⟨lifts, g, eqAdd, commOf g ?_, assocOf g ?_, shearOf g eqAdd⟩
  · simpa only [eqAdd] using addComm
  · simpa only [eqAdd] using addAssoc
