import OMAStatements.S_mo_452231

open CategoryTheory Limits Opposite OMA.S_mo_452231

theorem OMA.solution : type_of% @OMA.S_mo_452231.main := by
  intro C _
  refine ⟨?_, ?_, ?_⟩
  · intro hC
    refine ⟨colimit (𝟭 C ⋙ yoneda), ?_, ?_⟩
    · exact IsIndObject.mk
        (IndObjectPresentation.ofCocone (colimit.cocone (𝟭 C ⋙ yoneda))
          (colimit.isColimit _))
    · intro X
      exact ⟨(colimit.ι (𝟭 C ⋙ yoneda) X).app (op X) (𝟙 X)⟩
  · rintro ⟨P, hP, hfull⟩ X Y
    have := hP.isFiltered
    obtain ⟨x⟩ := hfull X
    obtain ⟨y⟩ := hfull Y
    let a : CostructuredArrow yoneda P := CostructuredArrow.mk (yonedaEquiv.symm x)
    let b : CostructuredArrow yoneda P := CostructuredArrow.mk (yonedaEquiv.symm y)
    exact ⟨(IsFiltered.max a b).left, ⟨(IsFiltered.leftToMax a b).left⟩,
      ⟨(IsFiltered.rightToMax a b).left⟩⟩
  · rintro hdir ⟨A, hA⟩
    choose Z hZ1 hZ2 using hdir
    let B : ℕ → C := fun n => Nat.rec (A 0) (fun k b => Z b (A (k + 1))) n
    let f : ∀ n, B n ⟶ B (n + 1) := fun n => (hZ1 (B n) (A (n + 1))).some
    let g : ∀ n, A n ⟶ B n := fun n =>
      match n with
      | 0 => 𝟙 (A 0)
      | k + 1 => (hZ2 (B k) (A (k + 1))).some
    let F : ℕ ⥤ C := Functor.ofSequence f
    refine ⟨colimit (F ⋙ yoneda), ?_, ?_⟩
    · exact IsIndObject.mk
        (IndObjectPresentation.ofCocone (colimit.cocone (F ⋙ yoneda))
          (colimit.isColimit _))
    · intro X
      obtain ⟨n, ⟨h⟩⟩ := hA X
      exact ⟨(colimit.ι (F ⋙ yoneda) n).app (op X) (h ≫ g n)⟩
