import OMAStatements.S_mo_66675
import Mathlib

namespace OMA.W262c
open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory MonoidalCategory

structure Pr : Type 1 where
  X : Type
  N : Set X
  h : N = Set.univ → Subsingleton X

instance : Category.{0} Pr where
  Hom A B := {f : A.X → B.X // ∀ x ∈ A.N, f x ∈ B.N}
  id A := ⟨id, fun x hx => hx⟩
  comp f g := ⟨g.1 ∘ f.1, fun x hx => g.2 _ (f.2 x hx)⟩

def T : Pr := ⟨PUnit, Set.univ, fun _ => inferInstance⟩

def pr (A B : Pr) : Pr := ⟨A.X × B.X, A.N ×ˢ B.N, by
  intro hu
  refine ⟨fun p q => ?_⟩
  have hA : A.N = Set.univ := by
    ext x
    have : (x, q.2) ∈ A.N ×ˢ B.N := hu ▸ Set.mem_univ _
    simp [this.1]
  have hB : B.N = Set.univ := by
    ext y
    have : (q.1, y) ∈ A.N ×ˢ B.N := hu ▸ Set.mem_univ _
    simp [this.2]
  have := A.h hA
  have := B.h hB
  exact Subsingleton.elim _ _⟩

def pfst (A B : Pr) : pr A B ⟶ A := ⟨Prod.fst, fun _ hx => hx.1⟩
def psnd (A B : Pr) : pr A B ⟶ B := ⟨Prod.snd, fun _ hx => hx.2⟩

def tc : LimitCone (Functor.empty.{0} Pr) :=
  ⟨asEmptyCone T, IsTerminal.ofUniqueHom (fun _ => ⟨fun _ => PUnit.unit, fun _ _ => trivial⟩)
    (fun _ _ => Subtype.ext (funext fun _ => rfl))⟩

def bc (A B : Pr) : LimitCone (pair A B) :=
  ⟨BinaryFan.mk (pfst A B) (psnd A B), BinaryFan.IsLimit.mk _
    (fun f g => ⟨fun t => (f.1 t, g.1 t), fun t ht => ⟨f.2 t ht, g.2 t ht⟩⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun f g m h1 h2 => by subst h1 h2; rfl)⟩

instance : CartesianMonoidalCategory Pr := CartesianMonoidalCategory.ofChosenFiniteProducts tc bc

def S : Pr ⥤ Type where
  obj A := A.X
  map f := TypeCat.ofHom f.1

instance : S.Faithful where
  map_injective h := by
    have h' := congrArg (fun k => (TypeCat.Hom.hom k).toFun) h
    exact Subtype.ext h'

instance (A B : Pr) : IsIso (CartesianMonoidalCategory.prodComparison S A B) := by
  rw [isIso_iff_bijective]
  refine ⟨fun a b h => ?_, fun b => ⟨b, rfl⟩⟩
  exact h

instance : IsIso (CartesianMonoidalCategory.terminalComparison S) := by
  rw [isIso_iff_bijective]
  exact ⟨fun a b _ => rfl, fun b => ⟨PUnit.unit, rfl⟩⟩

instance : PreservesFiniteProducts S :=
  have := preservesLimitsOfShape_discrete_walkingPair_of_isIso_prodComparison S
  have := preservesLimit_empty_of_isIso_terminalComparison S
  have := Limits.preservesLimitsOfShape_pempty_of_preservesTerminal S
  .of_preserves_binary_and_terminal _

abbrev G : Pr := ⟨ℤ, {z | 0 ≤ z}, fun h => by
  have : (-1 : ℤ) ∈ {z : ℤ | 0 ≤ z} := h ▸ Set.mem_univ _
  simp at this⟩

instance : MonObj G where
  one := ⟨fun _ => (0 : ℤ), fun _ _ => le_refl (0 : ℤ)⟩
  mul := ⟨fun p => ((p.1 : ℤ) + p.2 : ℤ), fun p hp => show (0:ℤ) ≤ p.1 + p.2 from add_nonneg hp.1 hp.2⟩
  one_mul := by
    apply Subtype.ext; funext ⟨u, z⟩; exact zero_add z
  mul_one := by
    apply Subtype.ext; funext ⟨z, u⟩; exact add_zero z
  mul_assoc := by
    apply Subtype.ext; funext ⟨⟨a, b⟩, c⟩; exact add_assoc a b c

open OMA.S_mo_66675

noncomputable instance instSM : S.Monoidal := Functor.Monoidal.ofChosenFiniteProducts S

lemma mu_apply (p : ℤ × ℤ) : (Functor.LaxMonoidal.μ S G G) p = p := by
  have h1 := ConcreteCategory.congr_hom (Functor.Monoidal.μ_fst S G G) p
  have h2 := ConcreteCategory.congr_hom (Functor.Monoidal.μ_snd S G G) p
  exact Prod.ext h1 h2

lemma inv_eq (ν : S.obj G ⟶ S.obj G) (h : @IsGroupInverse Type _ _ (S.obj G) (S.monObjObj G) ν)
    (z : ℤ) : ν z = -z := by
  have h1 := ConcreteCategory.congr_hom h.1 z
  have h2 : ((Functor.LaxMonoidal.μ S G G) (ν z, z)).1 + ((Functor.LaxMonoidal.μ S G G) (ν z, z)).2 = (0:ℤ) := h1
  have h3 : (show ℤ from ν z) + z = (0:ℤ) :=
    (congrArg (fun q : ℤ × ℤ => q.1 + q.2) (mu_apply ((show ℤ from ν z), z))).symm.trans h2
  have h4 : (show ℤ from ν z) = -z := by linarith
  exact h4

lemma dvirt : IsDVirtualGroupObject S G := by
  refine ⟨TypeCat.ofHom (fun z : ℤ => -z), ?_, ?_⟩
  · ext z
    exact (congrArg (fun q : ℤ × ℤ => q.1 + q.2) (mu_apply (-(show ℤ from z), (show ℤ from z)))).trans
      (neg_add_cancel (show ℤ from z))
  · ext z
    exact (congrArg (fun q : ℤ × ℤ => q.1 + q.2) (mu_apply ((show ℤ from z), -(show ℤ from z)))).trans
      (add_neg_cancel (show ℤ from z))

end OMA.W262c

namespace OMA.W262c
open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory MonoidalCategory
open OMA.S_mo_66675

def hk (z : ℤ) : G ⟶ G :=
  ⟨fun x : ℤ => if x = -1 then z else 0, fun (x : ℤ) hx => by
    have h0 : (0:ℤ) ≤ x := hx
    have h1 : ¬ (x = (-1:ℤ)) := by
      intro h; rw [h] at h0; exact absurd h0 (by decide)
    show (0:ℤ) ≤ (if x = -1 then z else 0)
    rw [if_neg h1]⟩

lemma nofd (F : Pr ⥤ Pr) (α : F ⋙ S ≅ S) (i : G ⟶ F.obj G)
    (hi : @IsGroupInverse Type _ _ (S.obj G) (S.monObjObj G) (S.map i ≫ α.hom.app G)) : False := by
  have hneg : ∀ z : ℤ, (show ℤ from (α.hom.app G) (i.1 z)) = -z := fun z => inv_eq _ hi z
  have nat : ∀ (k : G ⟶ G) (y : (F.obj G).X),
      (show ℤ from (α.hom.app G) ((F.map k).1 y)) = k.1 (show ℤ from (α.hom.app G) y) :=
    fun k y => ConcreteCategory.congr_hom (α.hom.naturality k) y
  have ainj : ∀ y y' : (F.obj G).X,
      (show ℤ from (α.hom.app G) y) = (show ℤ from (α.hom.app G) y') → y = y' := by
    intro y y' e
    have h1 : (α.inv.app G) ((α.hom.app G) y) = y :=
      ConcreteCategory.congr_hom (α.hom_inv_id_app G) y
    have h2 : (α.inv.app G) ((α.hom.app G) y') = y' :=
      ConcreteCategory.congr_hom (α.hom_inv_id_app G) y'
    have h3 : (α.inv.app G) ((α.hom.app G) y) = (α.inv.app G) ((α.hom.app G) y') :=
      congrArg (fun w => (α.inv.app G) w) e
    exact h1.symm.trans (h3.trans h2)
  have hN : (F.obj G).N = Set.univ := by
    ext y
    simp only [Set.mem_univ, iff_true]
    have h1 := nat (hk (show ℤ from (α.hom.app G) y)) (i.1 1)
    have h2 : (F.map (hk (show ℤ from (α.hom.app G) y))).1 (i.1 1) ∈ (F.obj G).N :=
      (F.map _).2 _ (i.2 1 (show (0:ℤ) ≤ 1 by norm_num))
    have h3 : (F.map (hk (show ℤ from (α.hom.app G) y))).1 (i.1 1) = y := by
      apply ainj
      rw [h1, hneg 1]
      simp [hk]
      rfl
    rwa [h3] at h2
  have hs := (F.obj G).h hN
  have e : i.1 0 = i.1 1 := Subsingleton.elim _ _
  have e0 := hneg 0
  have e1 := hneg 1
  rw [e] at e0
  have : (-(0:ℤ)) = -1 := e0.symm.trans e1
  omega

end OMA.W262c

open OMA.W262c in
theorem OMA.solution : type_of% @OMA.S_mo_66675.main := by
  intro h
  obtain ⟨F, α, i, hi⟩ := h Pr Type S G dvirt
  exact nofd F α i hi
