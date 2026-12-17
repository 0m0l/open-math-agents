import OMAStatements.S_mo_266148

open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_266148

namespace OMA.S_mo_266148.Proof

universe u v w z

private def intoTarget {C : Type u} [Category.{v} C] {X : C}
    {J : Type z} [Preorder J] (F : J ⥤ Under X) (B : Under X) :
    Jᵒᵖ ⥤ Type v where
  obj i := F.obj i.unop ⟶ B
  map f := TypeCat.ofHom (fun g => F.map f.unop ≫ g)
  map_id i := by ext g; simp
  map_comp f g := by ext h; simp [Category.assoc]

end OMA.S_mo_266148.Proof

open OMA.S_mo_266148.Proof

theorem OMA.solution : type_of% @OMA.S_mo_266148.main := by
  intro C _ X U J _ _ S points F c hc mono stable stages finiteMaps lift eventual
  classical
  have target {B : Under X} (hB : closed U S B) (i : J) :
      splitsAt U S (points i) B := hB _
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨i, a, rfl⟩ := lift y
    obtain ⟨j, f, hj⟩ := eventual i a
    have h := stable _ _ (c.ι.app j).right _ hj
    have hw := congrArg (fun k : F.obj i ⟶ c.pt => k.right) (c.w f)
    change (F.map f).right ≫ (c.ι.app j).right = (c.ι.app i).right at hw
    rw [← hw, U.map_comp]
    exact h
  · intro B hB
    let G := intoTarget F B
    have (i : Jᵒᵖ) : Finite (G.obj i) := finiteMaps i.unop B hB
    have (i : Jᵒᵖ) : Nonempty (G.obj i) :=
      (stages i.unop).2.1 B (target hB i.unop)
    obtain ⟨t, ht⟩ := nonempty_sections_of_finite_inverse_system G
    let a (i : J) : F.obj i ⟶ B := t (Opposite.op i)
    let d : Cocone F :=
      { pt := B
        ι :=
          { app := a
            naturality := by
              intro i j f
              have compatible := ht f.op
              change F.map f ≫ a j = a i at compatible
              change F.map f ≫ a j = a i ≫ 𝟙 B
              rw [Category.comp_id]
              exact compatible } }
    exact ⟨hc.desc d⟩
  · intro B hB f g
    have : Mono f := mono _ _ f
    have : Mono g := mono _ _ g
    have compare (p q : c.pt ⟶ B) [Mono p] : ∃ h : c.pt ⟶ c.pt, h ≫ p = q := by
      have stageCompare (i : J) :
          ∃ σ : F.obj i ≅ F.obj i,
            σ.hom ≫ (c.ι.app i ≫ p) = c.ι.app i ≫ q :=
        (stages i).2.2 B (target hB i) _ _
      choose σ hσ using stageCompare
      let d : Cocone F :=
        { pt := c.pt
          ι :=
            { app := fun i => (σ i).hom ≫ c.ι.app i
              naturality := by
                intro i j k
                simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.comp_id]
                apply (cancel_mono p).mp
                simp only [Category.assoc, hσ]
                rw [← Category.assoc, c.w k] } }
      refine ⟨hc.desc d, hc.hom_ext (fun i => ?_)⟩
      rw [← Category.assoc, hc.fac d i]
      simpa only [d, Category.assoc] using hσ i
    obtain ⟨h, hp⟩ := compare f g
    obtain ⟨k, hk⟩ := compare g f
    refine ⟨⟨h, k, ?_, ?_⟩, hp⟩
    · apply (cancel_mono g).mp
      rw [Category.assoc, hk, hp, Category.id_comp]
    · apply (cancel_mono f).mp
      rw [Category.assoc, hp, hk, Category.id_comp]
