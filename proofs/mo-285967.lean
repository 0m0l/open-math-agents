import OMAStatements.S_mo_285967

open CategoryTheory
open OMA.S_mo_285967

namespace OMA.P_mo_285967

abbrev A := Discrete (PEmpty : Type)
abbrev B := SingleObj ℕ

def g : A ⥤ B := functorOfIsEmpty A B
def f : A ⥤ Type := functorOfIsEmpty A (Type)

def L₀ : B ⥤ Type := (Functor.const B).obj Empty

def α₀ : f ⟶ g ⋙ L₀ where
  app x := isEmptyElim x
  naturality x _ _ := (isEmptyElim x : False).elim

theorem fullEmpty {D : Type*} [Category* D] (F : A ⥤ D) : F.Full :=
  ⟨fun {X} => (isEmptyElim X : False).elim⟩

theorem faithfulEmpty {D : Type*} [Category* D] (F : A ⥤ D) : F.Faithful :=
  ⟨fun {X} => (isEmptyElim X : False).elim⟩

def emptyNat (L : B ⥤ Type) : L₀ ⟶ L where
  app x := TypeCat.ofHom Empty.elim
  naturality x y m := by
    apply ConcreteCategory.hom_ext
    intro t
    exact Empty.elim t

def emptyMor (Y : Functor.LeftExtension g f) :
    Functor.LeftExtension.mk L₀ α₀ ⟶ Y :=
  StructuredArrow.homMk (emptyNat Y.right) (by
    ext x
    exact isEmptyElim x)

theorem kan : L₀.IsLeftKanExtension α₀ := by
  constructor
  refine ⟨Limits.IsInitial.ofUniqueHom emptyMor ?_⟩
  intro Y m
  apply StructuredArrow.hom_ext
  apply NatTrans.ext
  funext x
  apply ConcreteCategory.hom_ext
  intro t
  exact Empty.elim t

theorem emptyObj (L : B ⥤ Type) (α : f ⟶ g ⋙ L)
    (h : L.IsLeftKanExtension α) (x : B) (t : L.obj x) : False := by
  letI := h
  let η := L.descOfIsLeftKanExtension α L₀ α₀
  exact Empty.elim (η.app x t)

abbrev b : B := SingleObj.star ℕ
abbrev z : b ⟶ b := SingleObj.toEnd ℕ 0

theorem notFaithful (L : B ⥤ Type) (α : f ⟶ g ⋙ L)
    (h : L.IsLeftKanExtension α) : ¬ L.Faithful := by
  intro hf
  letI := hf
  have he : L.map z = L.map (𝟙 b) := by
    apply ConcreteCategory.hom_ext
    intro t
    exact (emptyObj L α h b t).elim
  have hz := L.map_injective he
  change (0 : ℕ) = 1 at hz
  exact Nat.zero_ne_one hz

theorem notReflects (L : B ⥤ Type) (α : f ⟶ g ⋙ L)
    (h : L.IsLeftKanExtension α) : ¬ L.ReflectsIsomorphisms := by
  intro hr
  letI := hr
  have hi : L.map z = 𝟙 (L.obj b) := by
    apply ConcreteCategory.hom_ext
    intro t
    exact (emptyObj L α h b t).elim
  haveI : IsIso (L.map z) := by rw [hi]; infer_instance
  haveI : IsIso z := isIso_of_reflects_iso z L
  have hz := (asIso z).hom_inv_id
  let n : ℕ := inv z
  have hn : n * 0 = (1 : ℕ) := hz
  simpa using hn

end OMA.P_mo_285967

open OMA.P_mo_285967

theorem OMA.solution : type_of% @OMA.S_mo_285967.main := by
  constructor
  · exact ⟨A, B, inferInstance, inferInstance, g, f, fullEmpty g, faithfulEmpty g,
      fullEmpty f, faithfulEmpty f, ⟨L₀, α₀, kan⟩, notFaithful⟩
  · exact ⟨A, B, inferInstance, inferInstance, g, f, fullEmpty g, faithfulEmpty g,
      fullEmpty f, faithfulEmpty f, ⟨L₀, α₀, kan⟩, notReflects⟩
