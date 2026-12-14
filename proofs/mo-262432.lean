import OMAStatements.S_mo_262432

open OMA.S_mo_262432
open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_262432.main := by
  classical
  intro I _ _ A B C _ _ _ _ fA fB fC hAid hBid hCid hAcomp hBcomp hCcomp ι π hι hπ hinj hsurj hexact
  constructor
  · intro c hc
    let D (i : I) := {b : B i // π i b = c i}
    let F : Iᵒᵖ ⥤ Type := {
      obj i := D i.unop
      map {i j} g := TypeCat.ofHom fun b =>
        ⟨fB j.unop i.unop (leOfHom g.unop) b.val, by
          have e := DFunLike.congr_fun (hπ j.unop i.unop (leOfHom g.unop)) b.val
          change π j.unop (fB j.unop i.unop (leOfHom g.unop) b.val) =
            fC j.unop i.unop (leOfHom g.unop) (π i.unop b.val) at e
          rw [e, b.property, hc]⟩
      map_id i := by
        apply (TypeCat.homEquiv (X := D i.unop) (Y := D i.unop)).injective
        funext b
        apply Subtype.ext
        change fB i.unop i.unop _ b.val = b.val
        rw [hBid] <;> rfl
      map_comp {i j k} g h := by
        apply (TypeCat.homEquiv (X := D i.unop) (Y := D k.unop)).injective
        funext b
        apply Subtype.ext
        change fB k.unop i.unop _ b.val =
          fB k.unop j.unop (leOfHom h.unop) (fB j.unop i.unop (leOfHom g.unop) b.val)
        exact (DFunLike.congr_fun
          (hBcomp k.unop j.unop i.unop (leOfHom h.unop) (leOfHom g.unop)) b.val).symm
    }
    letI : ∀ i : Iᵒᵖ, Finite (F.obj i) := fun i => by
      change Finite (D i.unop)
      dsimp [D]
      infer_instance
    letI : ∀ i : Iᵒᵖ, Nonempty (F.obj i) := fun i => by
      obtain ⟨b, hb⟩ := hsurj i.unop (c i.unop)
      exact ⟨⟨b, hb⟩⟩
    obtain ⟨s, hs⟩ := nonempty_sections_of_finite_cofiltered_system F
    refine ⟨fun i => (s (op i)).val, ?_, fun i => (s (op i)).property⟩
    intro i j h
    have e := hs (homOfLE h).op
    exact congrArg Subtype.val e
  · intro b hb hz
    choose a ha using fun i => (hexact i (b i)).mp (hz i)
    refine ⟨a, ?_, ha⟩
    intro i j h
    apply hinj i
    have e := DFunLike.congr_fun (hι i j h) (a j)
    change ι i (fA i j h (a j)) = fB i j h (ι j (a j)) at e
    rw [e, ha, hb, ha]
