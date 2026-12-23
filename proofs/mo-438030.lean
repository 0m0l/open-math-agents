import OMAStatements.S_mo_438030

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438030.main) := by
  rintro ⟨C, _, _, _, _, _, ⟨X, Y, p, q, hpq⟩, n, m, f, g, hfg, hinterp⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hfg
  have hι := congrArg (fun k => Sigma.ι (fun _ : Fin n => ⊤_ C) i ≫ k) hinterp
  simp [OMA.S_mo_438030.interp] at hι
  let e : ⊤_ C ≅ 𝟙_ C := terminalIsTerminal.uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit
  let lift (r : X ⟶ Y) := e.hom ≫ MonoidalClosed.curry ((ρ_ X).hom ≫ r)
  let desc : (∐ fun _ : Fin m => ⊤_ C) ⟶ (ihom X).obj Y := Sigma.desc (fun k => if k = f i then lift p else lift q)
  have he : lift p = lift q := by
    simpa [desc, hi.symm] using congrArg (· ≫ desc) hι
  have he' := congrArg MonoidalClosed.uncurry ((cancel_epi e.hom).mp he)
  apply hpq
  simpa using (cancel_epi (ρ_ X).hom).mp (by simpa using he' : (ρ_ X).hom ≫ p = (ρ_ X).hom ≫ q)
