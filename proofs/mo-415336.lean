import OMAStatements.S_mo_415336

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace OMA.MO415336Aux

def B0 : EnrichedCategory (Type) Unit where
  Hom _ _ := ℕ
  id _ := TypeCat.ofHom fun _ => 0
  comp _ _ _ := TypeCat.ofHom fun (p : ℕ × ℕ) => p.1 + p.2
  id_comp _ _ := by ext x; show 0 + x = x; simp
  comp_id _ _ := by ext x; show x + 0 = x; simp
  assoc _ _ _ _ := by
    ext ⟨a, b, c⟩
    show (a + b) + c = a + (b + c)
    exact Nat.add_assoc a b c

def rel (a b : ℕ) : Prop := b = 2 * a

def dbl : ℕ ⟶ ℕ := TypeCat.ofHom fun n : ℕ => 2 * n

def qq : ℕ ⟶ Quot rel := TypeCat.ofHom (Quot.mk rel)

end OMA.MO415336Aux

open OMA.MO415336Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415336.main) := by
  intro H
  have hA : OMA.S_mo_415336.PreservesEnrichment B0 B0 (fun _ _ => 𝟙 _) := by
    constructor
    · intro X; rfl
    · intro X Y Z; rfl
  have hg : OMA.S_mo_415336.PreservesEnrichment B0 B0 (fun _ _ => dbl) := by
    constructor
    · intro X; ext x; rfl
    · intro X Y Z; ext ⟨a, b⟩; exact Nat.mul_add 2 _ _
  obtain ⟨E, e, hE⟩ := H (Type) Unit B0 B0 (fun _ _ => 𝟙 _)
    (fun _ _ => dbl) (fun _ _ => 𝟙 _) hA hg hA
    (fun _ _ => rfl) (fun _ _ => Quot rel) (fun _ _ => qq)
    (by
      intro X Y
      refine ⟨?_, ?_⟩
      · ext n; exact Quot.sound rfl
      intro Z k hk
      refine ⟨TypeCat.ofHom (Quot.lift (fun n => k n) (fun a b (hab : rel a b) => by
        rw [hab]; exact (congrArg (fun m => m a) hk : _))), rfl, ?_⟩
      intro l hl
      ext x
      induction x using Quot.ind with
      | mk a => exact (congrArg (fun m => m a) hl : _))
  have h1 := congrArg (fun m => m ((1 : ℕ), (1 : ℕ))) (hE.2 () () ())
  have h2 := congrArg (fun m => m ((1 : ℕ), (2 : ℕ))) (hE.2 () () ())
  have q12 : (Quot.mk rel 1 : Quot rel) = Quot.mk rel 2 := Quot.sound rfl
  simp only [types_comp_apply] at h1 h2
  have hinj : Function.Injective (eqToHom (congrFun (congrFun e ()) ()).symm :
      Quot rel ⟶ EnrichedCategory.Hom (V := Type) () ()) :=
    (mono_iff_injective _).1 inferInstance
  have r12 : (eqToHom (congrFun (congrFun e ()) ()).symm :
      Quot rel ⟶ EnrichedCategory.Hom (V := Type) () ()) (Quot.mk rel 1) =
      (eqToHom (congrFun (congrFun e ()) ()).symm :
      Quot rel ⟶ EnrichedCategory.Hom (V := Type) () ()) (Quot.mk rel 2) := by rw [q12]
  have h23 : (Quot.mk rel 2 : Quot rel) = Quot.mk rel 3 := by
    apply hinj
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact congrArg (fun z => (EnrichedCategory.comp (V := Type) () () ()) (_, z)) r12
  have key : ∀ a b : ℕ, rel a b → (3 ∣ a ↔ 3 ∣ b) := by
    intro a b h
    rw [h]; omega
  have := congrArg (Quot.lift (fun n : ℕ => decide (3 ∣ n))
    (fun a b h => by simp only [key a b h])) h23
  simp at this
