import Mathlib

open CategoryTheory CategoryTheory.Limits

/-!
# Pullback preservation and pro-representability descent along constant simplicial rings

Source: https://mathoverflow.net/questions/365893 (comment on the question).

The question asks whether a functor F on discrete Artin rings whose homotopy Kan extension
hom F to simplicial Artin rings preserves pullbacks must itself preserve pullbacks. The comment
observes that the inclusion of discrete rings into simplicial rings preserves pullbacks, so F
must preserve pullbacks, and moreover if hom F is pro-represented by (A_i), then F is
pro-represented by (pi_0 A_i).

This formalizes:
1. General categorical lemma: if i : C => D preserves pullbacks, H : D => E preserves pullbacks,
   and i >>> H is naturally isomorphic to F : C => E, then F preserves pullbacks.
2. For simplicial commutative rings (SimplicialObject CommRingCat.{u}) with constant inclusion
   constS := Functor.const SimplexCategory^op and pi_0(A) := coequalizer (A.δ 0) (A.δ 1):
   - constS preserves pullbacks;
   - pi_0 is left adjoint to constS, giving a natural bijection
     (A => constS.obj R) ≃ (pi_0 A => R) for every simplicial commutative ring A and
     commutative ring R;
   - consequently, if a functor H : SimplicialObject CommRingCat.{u} => Type u is
     pro-represented by a directed system A : I^op => SimplicialObject CommRingCat.{u}, then
     its restriction constS >>> H to commutative rings is pro-represented by
     A >>> pi0Functor : I^op => CommRingCat.{u}.

Model structures, homotopy Kan extensions, and restriction to Artinian local rings are not
formalized.

Credit: @yhay81
-/

namespace OMA.S_mo_365893

universe u

/-- Constant inclusion of commutative rings into simplicial commutative rings. -/
def constS : CommRingCat.{u} ⥤ SimplicialObject CommRingCat.{u} :=
  Functor.const SimplexCategoryᵒᵖ

/-- Connected components functor `π₀(A) = coeq(d₀, d₁ : A₁ ⇉ A₀)` on simplicial commutative rings. -/
noncomputable def pi0Functor : SimplicialObject CommRingCat.{u} ⥤ CommRingCat.{u} where
  obj A := coequalizer (A.δ 0) (A.δ 1)
  map {A B} f :=
    coequalizer.desc (f.app (Opposite.op (SimplexCategory.mk 0)) ≫ coequalizer.π (B.δ 0) (B.δ 1))
      (by
        have h0 : A.δ 0 ≫ f.app (Opposite.op (SimplexCategory.mk 0)) =
            f.app (Opposite.op (SimplexCategory.mk 1)) ≫ B.δ 0 :=
          f.naturality (SimplexCategory.δ (n := 0) 0).op
        have h1 : A.δ 1 ≫ f.app (Opposite.op (SimplexCategory.mk 0)) =
            f.app (Opposite.op (SimplexCategory.mk 1)) ≫ B.δ 1 :=
          f.naturality (SimplexCategory.δ (n := 0) 1).op
        rw [← Category.assoc, h0, ← Category.assoc, h1, Category.assoc, Category.assoc,
          coequalizer.condition])
  map_id A := by
    apply coequalizer.hom_ext
    simp
  map_comp f g := by
    apply coequalizer.hom_ext
    simp

/-- The filtered-colimit equivalence relation for a directed pro-system `A : Iᵒᵖ ⥤ C`. -/
def proSetoid {C : Type*} [Category C] {I : Type*} [Preorder I] [IsDirected I (· ≤ ·)]
    (A : Iᵒᵖ ⥤ C) (R : C) : Setoid (Σ i : I, A.obj (Opposite.op i) ⟶ R) where
  r x y := ∃ (l : I) (h1 : x.1 ≤ l) (h2 : y.1 ≤ l),
    A.map (homOfLE h1).op ≫ x.2 = A.map (homOfLE h2).op ≫ y.2
  iseqv :=
    ⟨fun x => ⟨x.1, le_rfl, le_rfl, rfl⟩,
     fun ⟨l, h1, h2, h⟩ => ⟨l, h2, h1, h.symm⟩,
     fun {x y z} ⟨l1, h1, h2, e1⟩ ⟨l2, h3, h4, e2⟩ => by
       obtain ⟨m, hm1, hm2⟩ := IsDirected.directed (r := (· ≤ ·)) l1 l2
       refine ⟨m, h1.trans hm1, h4.trans hm2, ?_⟩
       have hc1 : A.map (homOfLE hm1).op ≫ A.map (homOfLE h1).op = A.map (homOfLE (h1.trans hm1)).op := by
         rw [← Functor.map_comp, ← op_comp]; rfl
       have hc2 : A.map (homOfLE hm1).op ≫ A.map (homOfLE h2).op = A.map (homOfLE (h2.trans hm1)).op := by
         rw [← Functor.map_comp, ← op_comp]; rfl
       have hc3 : A.map (homOfLE hm2).op ≫ A.map (homOfLE h3).op = A.map (homOfLE (h3.trans hm2)).op := by
         rw [← Functor.map_comp, ← op_comp]; rfl
       have hc4 : A.map (homOfLE hm2).op ≫ A.map (homOfLE h4).op = A.map (homOfLE (h4.trans hm2)).op := by
         rw [← Functor.map_comp, ← op_comp]; rfl
       calc A.map (homOfLE (h1.trans hm1)).op ≫ x.2
           = A.map (homOfLE hm1).op ≫ A.map (homOfLE h1).op ≫ x.2 := by rw [← Category.assoc, hc1]
         _ = A.map (homOfLE hm1).op ≫ A.map (homOfLE h2).op ≫ y.2 := by rw [e1]
         _ = A.map (homOfLE (h2.trans hm1)).op ≫ y.2 := by rw [← Category.assoc, hc2]
         _ = A.map (homOfLE (h3.trans hm2)).op ≫ y.2 := rfl
         _ = A.map (homOfLE hm2).op ≫ A.map (homOfLE h3).op ≫ y.2 := by rw [← Category.assoc, hc3]
         _ = A.map (homOfLE hm2).op ≫ A.map (homOfLE h4).op ≫ z.2 := by rw [e2]
         _ = A.map (homOfLE (h4.trans hm2)).op ≫ z.2 := by rw [← Category.assoc, hc4]⟩

theorem main :
    (∀ (C D E : Type*) [Category C] [Category D] [Category E]
       (i : C ⥤ D) (H : D ⥤ E) (F : C ⥤ E),
      PreservesLimitsOfShape WalkingCospan i →
      PreservesLimitsOfShape WalkingCospan H →
      Nonempty (i ⋙ H ≅ F) →
      PreservesLimitsOfShape WalkingCospan F) ∧
    PreservesLimitsOfShape WalkingCospan constS.{u} ∧
    Nonempty (pi0Functor.{u} ⊣ constS.{u}) ∧
    (∀ (I : Type u) [Preorder I] [IsDirected I (· ≤ ·)]
       (A : Iᵒᵖ ⥤ SimplicialObject CommRingCat.{u})
       (H : SimplicialObject CommRingCat.{u} ⥤ Type u)
       (α : ∀ R : CommRingCat.{u},
         Quotient (proSetoid A (constS.{u}.obj R)) ≃ H.obj (constS.{u}.obj R)),
      (∀ (R S : CommRingCat.{u}) (g : R ⟶ S) (i : I)
         (f : A.obj (Opposite.op i) ⟶ constS.{u}.obj R),
        α S (Quotient.mk _ ⟨i, f ≫ constS.{u}.map g⟩) =
          H.map (constS.{u}.map g) (α R (Quotient.mk _ ⟨i, f⟩))) →
      ∃ (β : ∀ R : CommRingCat.{u},
          Quotient (proSetoid (A ⋙ pi0Functor.{u}) R) ≃ H.obj (constS.{u}.obj R)),
        ∀ (R S : CommRingCat.{u}) (g : R ⟶ S) (i : I)
          (f : pi0Functor.{u}.obj (A.obj (Opposite.op i)) ⟶ R),
          β S (Quotient.mk _ ⟨i, f ≫ g⟩) =
            H.map (constS.{u}.map g) (β R (Quotient.mk _ ⟨i, f⟩))) := by
  sorry

end OMA.S_mo_365893
