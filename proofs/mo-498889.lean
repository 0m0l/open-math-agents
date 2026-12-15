import OMAStatements.S_mo_498889

namespace OMA.P_mo_498889

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

private lemma homLift_rightFunc_eq {C : Type*} [Category C]
    {a b : Arrow C} {g : Arrow.rightFunc.obj a ⟶ Arrow.rightFunc.obj b} {χ : a ⟶ b}
    (h : Arrow.rightFunc.IsHomLift g χ) : g = χ.right := by
  have hgen : ∀ {R S : C} {a' b' : Arrow C} {g' : R ⟶ S} {χ' : a' ⟶ b'},
      Arrow.rightFunc.IsHomLift g' χ' →
        ∃ (h1 : Arrow.rightFunc.obj a' = R) (h2 : Arrow.rightFunc.obj b' = S),
          g' = eqToHom h1.symm ≫ Arrow.rightFunc.map χ' ≫ eqToHom h2 := by
    intro R S a' b' g' χ' h'
    induction h' with
    | map φ => exact ⟨rfl, rfl, by simp⟩
  obtain ⟨_, _, heq⟩ := hgen h
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at heq
  exact heq

private lemma part1 :
    ∀ (E B : Type*) [Category E] [Category B] (p : E ⥤ B)
      (a b c : E) (f : a ⟶ b) (g : b ⟶ c),
      IsStronglyCartesian p (p.map g) g →
      (IsStronglyCartesian p (p.map f) f ↔
       IsStronglyCartesian p (p.map (f ≫ g)) (f ≫ g)) := by
  intro E B _ _ p a b c f g hg
  constructor
  · intro hf
    rw [p.map_comp]
    exact IsStronglyCartesian.comp p (f := p.map f) (g := p.map g) (φ := f) (ψ := g)
  · intro hfg
    rw [p.map_comp] at hfg
    have : p.IsHomLift (p.map f) f := Functor.IsHomLift.map f
    exact IsStronglyCartesian.of_comp p (f := p.map f) (g := p.map g) (φ := f) (ψ := g)

private lemma part2 :
    ∀ (C : Type*) [Category C] (a b : Arrow C) (f : a ⟶ b),
      IsStronglyCartesian Arrow.rightFunc f.right f ↔
        IsPullback f.left a.hom b.hom f.right := by
  intro C _ a b f
  constructor
  · intro hc
    have hex : ∀ (s : PullbackCone b.hom f.right),
        ∃! χ : Arrow.mk s.snd ⟶ a,
          Arrow.rightFunc.IsHomLift (𝟙 a.right) χ ∧
            χ ≫ f = Arrow.homMk (f := Arrow.mk s.snd) (g := b) s.fst f.right s.condition := by
      intro s
      let c : Arrow C := Arrow.mk s.snd
      let φ' : c ⟶ b := Arrow.homMk (f := c) (g := b) s.fst f.right s.condition
      have hl : Arrow.rightFunc.IsHomLift (𝟙 a.right ≫ f.right) φ' := by
        rw [Category.id_comp]
        exact Functor.IsHomLift.map (p := Arrow.rightFunc) φ'
      exact @IsStronglyCartesian.universal_property' _ _ _ _ _ _ _ _ _ _ _ hc c
        (𝟙 a.right) φ' hl
    refine IsPullback.mk ⟨f.w⟩ ⟨PullbackCone.IsLimit.mk f.w ?_ ?_ ?_ ?_⟩
    · intro s
      exact (hex s).choose.left
    · intro s
      have hspec := (hex s).choose_spec.1.2
      exact congrArg CommaMorphism.left hspec
    · intro s
      have hspec := (hex s).choose_spec.1
      have hright : (𝟙 a.right : Arrow.rightFunc.obj (Arrow.mk s.snd) ⟶ Arrow.rightFunc.obj a) =
          (hex s).choose.right :=
        homLift_rightFunc_eq hspec.1
      have hw := (hex s).choose.w
      rw [hw, ← hright]
      exact Category.comp_id s.snd
    · intro s m hm1 hm2
      let c : Arrow C := Arrow.mk s.snd
      let φ' : c ⟶ b := Arrow.homMk (f := c) (g := b) s.fst f.right s.condition
      let χ' : c ⟶ a := Arrow.homMk (f := c) (g := a) m (𝟙 a.right) (by simpa [c] using hm2)
      have hχ' : Arrow.rightFunc.IsHomLift (𝟙 a.right) χ' ∧ χ' ≫ f = φ' := by
        refine ⟨Functor.IsHomLift.map (p := Arrow.rightFunc) χ', ?_⟩
        ext
        · simp [χ', φ', hm1]
        · change 𝟙 a.right ≫ f.right = f.right
          exact Category.id_comp _
      exact congrArg CommaMorphism.left ((hex s).choose_spec.2 χ' hχ')
  · intro hp
    have hL : IsLimit (PullbackCone.mk f.left a.hom f.w) := hp.isLimit'.some
    refine IsStronglyCartesian.mk
      (toIsHomLift := Functor.IsHomLift.map (p := Arrow.rightFunc) f) ?_
    intro a' g φ' hl
    change a'.right ⟶ a.right at g
    have hgφ : g ≫ f.right = φ'.right := homLift_rightFunc_eq hl
    have hs_eq : φ'.left ≫ b.hom = (a'.hom ≫ g) ≫ f.right := by
      rw [φ'.w, ← hgφ, Category.assoc]
    let s : PullbackCone b.hom f.right := PullbackCone.mk φ'.left (a'.hom ≫ g) hs_eq
    have hfac_r : hL.lift s ≫ a.hom = a'.hom ≫ g := by
      change hL.lift s ≫ (PullbackCone.mk f.left a.hom f.w).snd = s.snd
      exact hL.fac s WalkingCospan.right
    have hfac_l : hL.lift s ≫ f.left = φ'.left := by
      change hL.lift s ≫ (PullbackCone.mk f.left a.hom f.w).fst = s.fst
      exact hL.fac s WalkingCospan.left
    let χ : a' ⟶ a := Arrow.homMk (f := a') (g := a) (hL.lift s) g hfac_r
    refine ⟨χ, ⟨?_, ?_⟩, ?_⟩
    · exact Functor.IsHomLift.map (p := Arrow.rightFunc) χ
    · ext
      · exact hfac_l
      · exact hgφ
    · intro χ' ⟨hl', hcomp⟩
      have hr : g = χ'.right := homLift_rightFunc_eq hl'
      have hleft : χ'.left ≫ f.left = s.fst := by
        simpa [s] using congrArg CommaMorphism.left hcomp
      have hright : χ'.left ≫ a.hom = s.snd := by
        dsimp [s]
        rw [χ'.w, hr]
      have hlift : χ'.left = hL.lift s :=
        hL.uniq s χ'.left (by
          rintro (_ | _ | _)
          · simp [s]
            change χ'.left ≫ a.hom ≫ f.right = a'.hom ≫ φ'.right
            rw [← Category.assoc, χ'.w, Category.assoc, ← hr, hgφ]
          · exact hleft
          · exact hright)
      ext
      · exact hlift
      · exact hr.symm

end OMA.P_mo_498889

theorem OMA.solution : type_of% @OMA.S_mo_498889.main :=
  ⟨OMA.P_mo_498889.part1, OMA.P_mo_498889.part2⟩
