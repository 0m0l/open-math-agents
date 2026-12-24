import OMAStatements.S_mo_365893
import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA_H_S
open OMA.S_mo_365893
universe u

lemma vert (A : SimplicialObject CommRingCat.{u}) (R : CommRingCat.{u})
    (g : A.obj (op (SimplexCategory.mk 0)) ⟶ R) (hg : A.δ 0 ≫ g = A.δ 1 ≫ g)
    (n : SimplexCategory) (a b : Fin (n.len+1)) (h : a ≤ b) :
    A.map (SimplexCategory.const (SimplexCategory.mk 0) n a).op ≫ g =
      A.map (SimplexCategory.const (SimplexCategory.mk 0) n b).op ≫ g := by
  have h1 : SimplexCategory.δ (n := 0) 1 ≫ SimplexCategory.mkOfLe a b h =
      SimplexCategory.const (SimplexCategory.mk 0) n a := by
    ext i : 3
    fin_cases i
    rfl
  have h0 : SimplexCategory.δ (n := 0) 0 ≫ SimplexCategory.mkOfLe a b h =
      SimplexCategory.const (SimplexCategory.mk 0) n b := by
    ext i : 3
    fin_cases i
    rfl
  rw [← h1, ← h0, op_comp, op_comp, A.map_comp, A.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun t => A.map (SimplexCategory.mkOfLe a b h).op ≫ t) hg.symm

lemma vert' (A : SimplicialObject CommRingCat.{u}) (R : CommRingCat.{u})
    (g : A.obj (op (SimplexCategory.mk 0)) ⟶ R) (hg : A.δ 0 ≫ g = A.δ 1 ≫ g)
    (n : SimplexCategory) (a b : Fin (n.len+1)) :
    A.map (SimplexCategory.const (SimplexCategory.mk 0) n a).op ≫ g =
      A.map (SimplexCategory.const (SimplexCategory.mk 0) n b).op ≫ g := by
  rcases le_total a b with h | h
  · exact vert A R g hg n a b h
  · exact (vert A R g hg n b a h).symm

lemma cond (A : SimplicialObject CommRingCat.{u}) (R : CommRingCat.{u})
    (f : A ⟶ constS.obj R) :
    A.δ 0 ≫ f.app (op (SimplexCategory.mk 0)) = A.δ 1 ≫ f.app (op (SimplexCategory.mk 0)) := by
  have h0 := f.naturality (SimplexCategory.δ (n := 0) 0).op
  have h1 := f.naturality (SimplexCategory.δ (n := 0) 1).op
  exact h0.trans h1.symm

noncomputable def q (A : SimplicialObject CommRingCat.{u}) :
    A.obj (op (SimplexCategory.mk 0)) ⟶ pi0Functor.obj A :=
  coequalizer.π (A.δ 0) (A.δ 1)

lemma q_cond (A : SimplicialObject CommRingCat.{u}) : A.δ 0 ≫ q A = A.δ 1 ≫ q A :=
  coequalizer.condition _ _

def f0 (A : SimplicialObject CommRingCat.{u}) (R : CommRingCat.{u}) (f : A ⟶ constS.obj R) :
    A.obj (op (SimplexCategory.mk 0)) ⟶ R := f.app (op (SimplexCategory.mk 0))

noncomputable def d (A : SimplicialObject CommRingCat.{u}) (R : CommRingCat.{u}) (f : A ⟶ constS.obj R) :
    pi0Functor.obj A ⟶ R :=
  coequalizer.desc (f0 A R f) (cond A R f)

lemma q_d (A : SimplicialObject CommRingCat.{u}) (R : CommRingCat.{u}) (f : A ⟶ constS.obj R) :
    q A ≫ d A R f = f0 A R f := coequalizer.π_desc _ _

lemma hom_q (A : SimplicialObject CommRingCat.{u}) (R : CommRingCat.{u}) (a b : pi0Functor.obj A ⟶ R)
    (h : q A ≫ a = q A ≫ b) : a = b := coequalizer.hom_ext h

noncomputable def g1 (A : SimplicialObject CommRingCat.{u}) (R : CommRingCat.{u})
    (g : pi0Functor.obj A ⟶ R) : A ⟶ constS.obj R where
  app n := A.map (SimplexCategory.const (SimplexCategory.mk 0) n.unop 0).op ≫ q A ≫ g
  naturality n m θ := by
    have hg : A.δ 0 ≫ q A ≫ g = A.δ 1 ≫ q A ≫ g := by
      rw [← Category.assoc, q_cond, Category.assoc]
    have h2 : A.map θ ≫ A.map (SimplexCategory.const (SimplexCategory.mk 0) m.unop 0).op ≫ q A ≫ g =
        A.map (SimplexCategory.const (SimplexCategory.mk 0) n.unop 0).op ≫ q A ≫ g := by
      rw [← Category.assoc, ← A.map_comp]
      have : θ ≫ (SimplexCategory.const (SimplexCategory.mk 0) m.unop 0).op =
          (SimplexCategory.const (SimplexCategory.mk 0) n.unop (θ.unop.toOrderHom 0)).op := rfl
      rw [this]
      exact vert' A R _ hg n.unop _ _
    exact h2.trans (Category.comp_id _).symm

lemma g1_app0 (A : SimplicialObject CommRingCat.{u}) (R : CommRingCat.{u})
    (g : pi0Functor.obj A ⟶ R) : f0 A R (g1 A R g) = q A ≫ g := by
  have : SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 0) 0 = 𝟙 _ :=
    SimplexCategory.hom_zero_zero _
  change A.map (SimplexCategory.const (SimplexCategory.mk 0) (SimplexCategory.mk 0) 0).op ≫ q A ≫ g = _
  rw [this, op_id, A.map_id, Category.id_comp]

noncomputable def e (A : SimplicialObject CommRingCat.{u}) (R : CommRingCat.{u}) :
    (pi0Functor.obj A ⟶ R) ≃ (A ⟶ constS.obj R) where
  toFun := g1 A R
  invFun := d A R
  left_inv g := hom_q _ _ _ _ ((q_d _ _ _).trans (g1_app0 _ _ _))
  right_inv f := by
    apply NatTrans.ext
    funext n
    change A.map _ ≫ q A ≫ d A R f = _
    rw [q_d]
    exact (f.naturality _).trans (Category.comp_id _)

lemma q_map {A B : SimplicialObject CommRingCat.{u}} (f : A ⟶ B) :
    q A ≫ pi0Functor.map f = f.app (op (SimplexCategory.mk 0)) ≫ q B :=
  coequalizer.π_desc _ _

noncomputable def adj : pi0Functor.{u} ⊣ constS.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := e
      homEquiv_naturality_left_symm := fun {X' X Y} f g => by
        change d X' Y (f ≫ g) = pi0Functor.map f ≫ d X Y g
        apply hom_q
        rw [q_d, ← Category.assoc, q_map, Category.assoc, q_d]
        rfl
      homEquiv_naturality_right := fun {X Y Y'} f g => by
        change g1 X Y' (f ≫ g) = g1 X Y f ≫ constS.map g
        apply NatTrans.ext
        funext n
        change X.map _ ≫ q X ≫ f ≫ g = (X.map _ ≫ q X ≫ f) ≫ g
        simp only [Category.assoc] }

end OMA_H_S

open OMA.S_mo_365893 in
theorem OMA.solution : type_of% @OMA.S_mo_365893.main := by
  refine ⟨?_, ?_, ⟨OMA_H_S.adj⟩, ?_⟩
  · intro C D E _ _ _ i H F hi hH ⟨α⟩
    exact preservesLimitsOfShape_of_natIso α
  · have := (OMA_H_S.adj).isRightAdjoint
    infer_instance
  · intro I _ _ A H α hα
    let adj := OMA_H_S.adj
    let E : ∀ R, Quotient (proSetoid A (constS.obj R)) ≃ Quotient (proSetoid (A ⋙ pi0Functor) R) :=
      fun R => Quotient.congr (Equiv.sigmaCongrRight fun i => (adj.homEquiv _ _).symm) (by
        rintro ⟨i, x⟩ ⟨j, y⟩
        refine exists_congr fun l => exists_congr fun h1 => exists_congr fun h2 => ?_
        change _ ↔ pi0Functor.map _ ≫ (adj.homEquiv _ _).symm x =
          pi0Functor.map _ ≫ (adj.homEquiv _ _).symm y
        have k : ∀ {X' X : SimplicialObject CommRingCat} (m : X' ⟶ X) (z : X ⟶ constS.obj R),
            pi0Functor.map m ≫ (adj.homEquiv _ _).symm z = (adj.homEquiv _ _).symm (m ≫ z) :=
          fun m z => (adj.homEquiv_naturality_left_symm m z).symm
        exact Iff.symm ((Iff.of_eq (congrArg₂ Eq (k _ x) (k _ y))).trans
          (adj.homEquiv _ _).symm.apply_eq_iff_eq))
    refine ⟨fun R => (E R).symm.trans (α R), fun R S g i f => ?_⟩
    have key : ∀ (T) (k : pi0Functor.obj (A.obj (Opposite.op i)) ⟶ T),
        (E T).symm (Quotient.mk _ ⟨i, k⟩) = Quotient.mk _ ⟨i, adj.homEquiv _ _ k⟩ := fun T k => rfl
    change α S ((E S).symm _) = H.map _ (α R ((E R).symm _))
    rw [key, key, adj.homEquiv_naturality_right]
    exact hα R S g i _
