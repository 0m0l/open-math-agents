import OMAStatements.S_mo_350307
open OMA.S_mo_350307
open CategoryTheory CategoryTheory.Limits
namespace OMAAux_S_mo_350307
open CategoryTheory CategoryTheory.Limits

def K (X : Type) [AddCommGroup X] : AddSubgroup X := AddMonoidHom.ker (nsmulAddMonoidHom 2)

lemma mem_K {X : Type} [AddCommGroup X] (x : X) : x ∈ K X ↔ 2 • x = 0 := Iff.rfl

def Km {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X →+ Y) : K X →+ K Y :=
  AddMonoidHom.codRestrict (f.comp (K X).subtype) (K Y) (fun x => by
    rw [mem_K, AddMonoidHom.comp_apply, ← map_nsmul]
    have : 2 • (x : X) = 0 := (mem_K _).1 x.2
    simp [this])

def TF : AddCommGrpCat.{0} ⥤ AddCommGrpCat.{0} where
  obj X := AddCommGrpCat.of (X × K X)
  map f := AddCommGrpCat.ofHom (AddMonoidHom.prodMap f.hom (Km f.hom))
  map_id X := rfl
  map_comp f g := rfl

def TM : Monad AddCommGrpCat.{0} where
  toFunctor := TF
  η := { app := fun X => AddCommGrpCat.ofHom (AddMonoidHom.inl X (K X))
         naturality := fun X Y f => by
           refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
           exact Prod.ext rfl (Subtype.ext (map_zero f.hom).symm) }
  μ := { app := fun X => AddCommGrpCat.ofHom (AddMonoidHom.prod
            ((AddMonoidHom.fst X (K X)).comp (AddMonoidHom.fst (X × K X) (K (X × K X))))
            ((AddMonoidHom.snd X (K X)).comp (AddMonoidHom.fst (X × K X) (K (X × K X)))
              + (Km (AddMonoidHom.fst X (K X))).comp (AddMonoidHom.snd (X × K X) (K (X × K X)))))
         naturality := fun X Y f => by
           refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
           refine Prod.ext rfl (Subtype.ext ?_)
           exact (map_add f.hom _ _).symm }
  assoc X := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
    refine Prod.ext rfl (Subtype.ext ?_)
    exact add_assoc (G := X) x.1.1.2.1 x.1.2.1.1 x.2.1.1.1
  left_unit X := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
    refine Prod.ext rfl (Subtype.ext ?_)
    exact add_zero _
  right_unit X := by
    refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
    refine Prod.ext rfl (Subtype.ext ?_)
    exact zero_add (M := X) x.2.1
theorem main_aux :
    ∃ (C : Type 1) (category : Category.{0} C),
      letI := category
      HasLimits C ∧ HasColimits C ∧
      ∃ T : CategoryTheory.Monad C,
        (∀ a : C, Mono (T.η.app a)) ∧
        T.toFunctor.PreservesMonomorphisms ∧
        T.toFunctor.ReflectsMonomorphisms ∧
        ∃ (a b : C) (f : a ⟶ b),
          (∃ h : T.obj a ⟶ b, h ≫ T.η.app b = T.map f) ∧
          ¬ ∃ c : C, IsIso (T.η.app c) ∧
            ∃ (g : a ⟶ c) (k : c ⟶ b), g ≫ k = f  := by
  have eta_inj : ∀ X : AddCommGrpCat.{0}, Function.Injective (TM.η.app X) := by
    intro X x y h
    exact congrArg Prod.fst h
  refine ⟨AddCommGrpCat.{0}, inferInstance, inferInstance, inferInstance, TM, ?_, ?_, ?_, ?_⟩
  · intro a
    exact (AddCommGrpCat.mono_iff_injective _).2 (eta_inj a)
  · refine ⟨fun {X Y} f _ => (AddCommGrpCat.mono_iff_injective _).2 ?_⟩
    have hf := (AddCommGrpCat.mono_iff_injective f).1 inferInstance
    intro x y h
    have h1 : f x.1 = f y.1 := congrArg Prod.fst h
    have h2 : f x.2.1 = f y.2.1 := congrArg (fun z => z.2.1) h
    exact Prod.ext (hf h1) (Subtype.ext (hf h2))
  · refine ⟨fun {X Y} f hm => (AddCommGrpCat.mono_iff_injective _).2 ?_⟩
    have hf := (AddCommGrpCat.mono_iff_injective (TM.toFunctor.map f)).1 hm
    intro x y h
    have : TM.toFunctor.map f (x, 0) = TM.toFunctor.map f (y, 0) :=
      Prod.ext h rfl
    exact congrArg Prod.fst (hf this)
  · let f0 : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by norm_num : 2 ∣ 4) (ZMod 2)).toAddMonoidHom
    let a : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 4)
    let b : AddCommGrpCat.{0} := AddCommGrpCat.of (ZMod 2)
    let f : a ⟶ b := AddCommGrpCat.ofHom f0
    have hk : ∀ y : ZMod 4, 2 • y = 0 → f0 y = 0 := by
      unfold f0
      decide
    have h1 : f0 1 ≠ 0 := by
      unfold f0
      decide
    refine ⟨a, b, f, ?_, ?_⟩
    · refine ⟨AddCommGrpCat.ofHom (f0.comp (AddMonoidHom.fst (ZMod 4) (K (ZMod 4)))), ?_⟩
      refine AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x => ?_)
      refine Prod.ext rfl (Subtype.ext ?_)
      exact (hk x.2.1 x.2.2).symm
    · rintro ⟨c, hc, g, k, hgk⟩
      have hK : ∀ y : c, 2 • y = 0 → y = 0 := by
        intro y hy
        have hs : Function.Surjective (TM.η.app c) :=
          (ConcreteCategory.bijective_of_isIso (TM.η.app c)).2
        obtain ⟨z, hz⟩ := hs ((0 : c), (⟨y, hy⟩ : K c))
        have := congrArg (fun w => w.2.1) hz
        exact this.symm
      have h4 : 4 • (g (1 : ZMod 4)) = 0 := by
        have e : (4 : ℕ) • (1 : ZMod 4) = 0 := by decide
        have := congrArg g.hom e
        rwa [map_nsmul, map_zero] at this
      have h2 : 2 • (g (1 : ZMod 4)) = 0 := by
        refine hK _ ?_
        rw [← mul_nsmul']
        exact h4
      have h0 := hK _ h2
      apply h1
      have := congrArg (fun m : a ⟶ b => m (1 : ZMod 4)) hgk
      change k (g (1 : ZMod 4)) = f0 1 at this
      rw [← this, h0]
      exact map_zero k.hom
end OMAAux_S_mo_350307

theorem OMA.solution : type_of% @OMA.S_mo_350307.main := by exact @OMAAux_S_mo_350307.main_aux
