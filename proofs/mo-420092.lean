import OMAStatements.S_mo_420092

open OMA.S_mo_420092
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_420092.main := by
  intro C _ F
  have universal :
      ∀ (R : C) (u : F.obj (Opposite.op R)),
        (∃ e : yoneda.obj R ≅ F, yonedaEquiv e.hom = u) ↔
          ∀ X : C, Function.Bijective (fun f : X ⟶ R => F.map f.op u) := by
    intro R u
    constructor
    · rintro ⟨e, rfl⟩
      intro X
      have hfun :
          (fun f : X ⟶ R => F.map f.op (yonedaEquiv e.hom)) =
            e.hom.app (Opposite.op X) := by
        funext f
        have hnat := congrArg
          (fun k : (yoneda.obj R).obj (Opposite.op R) ⟶ F.obj (Opposite.op X) =>
            (ConcreteCategory.hom k) (𝟙 R))
          (e.hom.naturality f.op)
        simpa [yonedaEquiv] using hnat.symm
      rw [hfun]
      exact (isIso_iff_bijective _).mp (by infer_instance)
    · intro h
      let τ : yoneda.obj R ⟶ F := yonedaEquiv.symm u
      have (X : Cᵒᵖ) : IsIso (τ.app X) := by
        rw [isIso_iff_bijective]
        change Function.Bijective (fun f : X.unop ⟶ R => F.map f.op u)
        exact h X.unop
      have : IsIso τ := NatIso.isIso_of_isIso_app τ
      refine ⟨asIso τ, ?_⟩
      exact yonedaEquiv.apply_symm_apply u
  have representation :
      F.IsRepresentable ↔ ∃ (R : C) (u : F.obj (Opposite.op R)),
        ∀ (X : C) (a : F.obj (Opposite.op X)), ∃! f : X ⟶ R, F.map f.op u = a := by
    constructor
    · intro hF
      rcases hF.has_representation with ⟨R, τ, hτ⟩
      refine ⟨R, τ (𝟙 R), ?_⟩
      have hmap : ∀ {X : C} (f : X ⟶ R),
          F.map f.op (τ (𝟙 R)) = τ f := by
        intro X f
        simpa using (hτ f (𝟙 R)).symm
      intro X a
      obtain ⟨f, rfl⟩ := τ.surjective a
      refine ⟨f, hmap f, ?_⟩
      intro g hg
      exact τ.injective ((hmap g).symm.trans hg)
    · rintro ⟨R, u, hu⟩
      have hb : ∀ X : C, Function.Bijective (fun f : X ⟶ R => F.map f.op u) := by
        intro X
        constructor
        · intro f g hfg
          rcases hu X (F.map f.op u) with ⟨k, _, unique⟩
          exact (unique f rfl).trans (unique g hfg.symm).symm
        · intro a
          rcases hu X a with ⟨f, hf, _⟩
          exact ⟨f, hf⟩
      let τ : ∀ {X : C}, (X ⟶ R) ≃ F.obj (Opposite.op X) :=
        fun {X} => Equiv.ofBijective (fun f : X ⟶ R => F.map f.op u) (hb X)
      have hτ : ∀ {X Y : C} (f : X ⟶ Y) (g : Y ⟶ R),
          τ (f ≫ g) = F.map f.op (τ g) := by
        intro X Y f g
        change F.map (f ≫ g).op u = F.map f.op (F.map g.op u)
        simp
      exact ⟨⟨R, τ, hτ⟩⟩
  refine ⟨representation, universal, ?_⟩
  intro R S eR eS
  exact ⟨yoneda.preimageIso (eR ≪≫ eS.symm)⟩
