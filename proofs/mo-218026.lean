import OMAStatements.S_mo_218026
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_218026
open CategoryTheory
universe w

structure CD (α : Type w) where
  as : α

instance CD.cat (α : Type w) : SmallCategory (CD α) where
  Hom _ _ := PUnit.{w + 1}
  id _ := PUnit.unit
  comp _ _ := PUnit.unit

theorem CD.hom_eq {α : Type w} {x y : CD α} (f g : x ⟶ y) : f = g := rfl

theorem CD.natTrans_eq {C : Type w} [SmallCategory C] {α : Type w} {F G : C ⥤ CD α}
    (a b : F ⟶ G) : a = b := by
  ext x; rfl

def CD.trans {C : Type w} [SmallCategory C] {α : Type w} (F G : C ⥤ CD α) : F ⟶ G where
  app _ := PUnit.unit

def CD.natIso {C : Type w} [SmallCategory C] {α : Type w} (F G : C ⥤ CD α) : F ≅ G where
  hom := CD.trans F G
  inv := CD.trans G F
  hom_inv_id := CD.natTrans_eq _ _
  inv_hom_id := CD.natTrans_eq _ _

theorem CD.functor_eq_unit {C : Type w} [SmallCategory C] (F G : C ⥤ CD PUnit.{w + 1}) :
    F = G := by
  fapply CategoryTheory.Functor.ext
  · intro x
    rcases F.obj x with ⟨⟨⟩⟩
    rcases G.obj x with ⟨⟨⟩⟩
    rfl
  · intro x y f; rfl

theorem gcf_cd (S : Type w) (p : CD S ⥤ CD PUnit.{w + 1}) : GCF p := by
  intro X _ e b α
  refine ⟨e, CD.functor_eq_unit _ _, 𝟙 e, CD.natTrans_eq _ _, ?_⟩
  intro t k ψ _
  exact ⟨CD.natIso e t, CD.natTrans_eq _ _, CD.natTrans_eq _ _⟩

def qf : CD PUnit.{w + 1} ⥤ CD (ULift.{w} Bool) where
  obj _ := ⟨ULift.up false⟩
  map _ := PUnit.unit

def pf : CD (ULift.{w} Bool) ⥤ CD PUnit.{w + 1} where
  obj _ := ⟨PUnit.unit⟩
  map _ := PUnit.unit

def bf : CD PUnit.{w + 1} ⥤ CD (ULift.{w} Bool) where
  obj _ := ⟨ULift.up true⟩
  map _ := PUnit.unit

theorem not_gcf_qf : ¬ GCF qf.{w} := by
  intro h
  obtain ⟨s, hs, -⟩ := h (CD PUnit.{w + 1}) (𝟭 _) bf (CD.trans _ _)
  have := congrArg (fun F => (F.obj ⟨PUnit.unit⟩).as.down) hs
  simp [qf, bf] at this

theorem disproof_aux :
    ¬ (∀ (D E B : Type w) [SmallCategory D] [SmallCategory E] [SmallCategory B]
    (q : D ⥤ E) (p : E ⥤ B), GCF p → GCF (q ⋙ p) → GCF q) := by
  intro h
  exact not_gcf_qf (h _ _ _ qf pf (gcf_cd _ _) (gcf_cd _ _))

end OMA.S_mo_218026

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218026.main) :=
  OMA.S_mo_218026.disproof_aux
