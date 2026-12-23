import OMAStatements.S_mo_253704
import Mathlib

-- Problem: mo-253704
-- Upstream: https://mathoverflow.net/questions/253704
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated


namespace OMA.Aux_mo_253704
open Pretriangulated OMA.S_mo_253704
universe u v
variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor C n).Linear k]

noncomputable def ends (P : C) (m : ℤ) :
    (P ⟶ P) ≃ₗ[k] (P⟦m⟧ ⟶ P⟦m⟧) :=
  LinearEquiv.ofBijective ((shiftFunctor C m).mapLinearMap k)
    ⟨(shiftFunctor C m).map_injective, (shiftFunctor C m).map_surjective⟩

lemma shifts (S : C ⥤ C) (g : ℤ) (s : S ≅ shiftFunctor C g) (P : C) (m : ℤ) :
    IsPointLike k S P ↔ IsPointLike k S (P⟦m⟧) := by
  constructor
  · rintro ⟨_, h, ⟨d⟩⟩
    refine ⟨⟨g, ⟨s.app _⟩⟩, ?_, ⟨(ends P m).symm.trans d⟩⟩
    intro i hi f
    apply (cancel_mono (shiftComm P m i).hom).mp
    rw [zero_comp]
    obtain ⟨a, ha⟩ := (shiftFunctor C m).map_surjective
      (X := P) (Y := P⟦i⟧) (f ≫ (shiftComm P m i).hom)
    rw [← ha, h i hi a, Functor.map_zero]
  · rintro ⟨_, h, ⟨d⟩⟩
    refine ⟨⟨g, ⟨s.app _⟩⟩, ?_, ⟨(ends P m).trans d⟩⟩
    intro i hi f
    apply (shiftFunctor C m).map_injective
    rw [Functor.map_zero]
    apply (cancel_mono (shiftComm P i m).hom).mp
    rw [zero_comp]
    exact h i hi _

omit [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor C n).Linear k] in
lemma scalar {X : C} (d : (X ⟶ X) ≃ₗ[k] k) (f : X ⟶ X) :
    ∃ a : k, f = a • 𝟙 X := by
  have hn : d (𝟙 X) ≠ 0 := by
    intro h
    have hz := d.map_eq_zero_iff.mp h
    obtain ⟨b, hb⟩ := d.surjective 1
    have : b = 0 := by rw [← Category.id_comp b, hz, zero_comp]
    exact one_ne_zero (hb.symm.trans (by rw [this, map_zero]))
  refine ⟨d f / d (𝟙 X), d.injective ?_⟩
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hn]

variable [HasZeroObject C] [Pretriangulated C]

lemma intoMid {T : Triangle C} (ht : T ∈ distTriang C) {X : C}
    (l : ∀ a : X ⟶ T.obj₁, a = 0) (r : ∀ a : X ⟶ T.obj₃, a = 0)
    (f : X ⟶ T.obj₂) : f = 0 := by
  obtain ⟨a, ha⟩ := Triangle.coyoneda_exact₂ _ ht f (r _)
  rw [ha, l a, zero_comp]

lemma fromMid {T : Triangle C} (ht : T ∈ distTriang C) {X : C}
    (l : ∀ a : T.obj₁ ⟶ X, a = 0) (r : ∀ a : T.obj₃ ⟶ X, a = 0)
    (f : T.obj₂ ⟶ X) : f = 0 := by
  obtain ⟨a, ha⟩ := Triangle.yoneda_exact₂ _ ht f (l _)
  rw [ha, r a, comp_zero]

lemma midEnd {X P A : C} {i : X ⟶ P} {p : P ⟶ A} {e : A ⟶ X⟦(1 : ℤ)⟧}
    (ht : Triangle.mk i p e ∈ distTriang C) (he : e ≠ 0) (hp : p ≠ 0)
    (dx : (X ⟶ X) ≃ₗ[k] k) (da : (A ⟶ A) ≃ₗ[k] k)
    (xa : ∀ f : X ⟶ A, f = 0) (ax : ∀ f : A ⟶ X, f = 0) :
    Nonempty ((P ⟶ P) ≃ₗ[k] k) := by
  have vanish (h : P ⟶ X) : h = 0 := by
    obtain ⟨b, hb⟩ := scalar dx (i ≫ h)
    have hz : e ≫ (shiftFunctor C (1 : ℤ)).map i = 0 :=
      comp_distTriang_mor_zero₃₁ _ ht
    have hbe : b • e = 0 := by
      calc
        b • e = e ≫ (shiftFunctor C (1 : ℤ)).map (b • 𝟙 X) := by
          rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.comp_smul, Category.comp_id]
        _ = 0 := by rw [← hb, Functor.map_comp, ← Category.assoc, hz, zero_comp]
    have bz := (smul_eq_zero.mp hbe).resolve_right he
    rw [bz, zero_smul] at hb
    obtain ⟨c, hc⟩ := Triangle.yoneda_exact₂ _ ht h hb
    change h = p ≫ c at hc
    rw [hc, ax c, comp_zero]
  have hid : 𝟙 P ≠ 0 := by
    intro h
    exact hp (by rw [← Category.id_comp p, h, zero_comp])
  refine ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (P ⟶ P) (𝟙 P))
    ⟨smul_left_injective k hid, ?_⟩).symm⟩
  intro f
  obtain ⟨a, ha⟩ := Triangle.yoneda_exact₂ _ ht (f ≫ p) (xa _)
  obtain ⟨b, hb⟩ := scalar da a
  refine ⟨b, ?_⟩
  change b • 𝟙 P = f
  have hz : (f - b • 𝟙 P) ≫ p = 0 := by
    change f ≫ p = p ≫ a at ha
    rw [Preadditive.sub_comp, ha, hb, Linear.comp_smul, Linear.smul_comp,
      Category.comp_id, Category.id_comp, sub_self]
  obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₂ _ ht _ hz
  change P ⟶ X at c
  change f - b • 𝟙 P = c ≫ i at hc
  rw [vanish c, zero_comp] at hc
  exact (sub_eq_zero.mp hc).symm

end OMA.Aux_mo_253704

open CategoryTheory.Pretriangulated OMA.Aux_mo_253704

theorem OMA.solution : type_of% @OMA.S_mo_253704.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ C _ _ _ _ S g hs P
    exact ⟨fun h => h.2, fun h => ⟨⟨g, ⟨hs.some.app P⟩⟩, h⟩⟩
  · intro k _ C _ _ _ _ _ _ S g hs P m
    exact shifts S g hs.some P m
  · intro k _ C _ _ _ _ _ _ _ _ S g t hs L m hl hg d
    apply (shifts S g hs.some L m).mp
    refine ⟨⟨g, ⟨hs.some.app L⟩⟩, ?_, d⟩
    intro j hj f
    have := t.isGE_shift L 0 j (-j)
    exact t.zero f 0 (-j)
  · intro k _ C _ _ _ _ _ _ _ _ S g t hs A B al ag bl bg da db ab ab' e he
    obtain ⟨P, i, p, ht⟩ := distinguished_cocone_triangle₂ e
    have xl := t.isLE_shift B 0 1 (-1)
    have xg := t.isGE_shift B 0 1 (-1)
    have yl := t.isLE_shift (B⟦(1 : ℤ)⟧) (-1) 1 (-2)
    have hp : p ≠ 0 := by
      intro h
      obtain ⟨c, hc⟩ := Triangle.yoneda_exact₃ _ ht (𝟙 A)
        (show p ≫ 𝟙 A = 0 by rw [h, zero_comp])
      change B⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧ ⟶ A at c
      change 𝟙 A = e ≫ c at hc
      rw [t.zero c (-2) 0, comp_zero] at hc
      exact he (by rw [← Category.id_comp e, hc, zero_comp])
    have hi : i ≠ 0 := by
      intro h
      obtain ⟨c, hc⟩ := Triangle.coyoneda_exact₁ _ ht (𝟙 _)
        (by rw [Category.id_comp]; change (shiftFunctor C (1 : ℤ)).map i = 0; rw [h, Functor.map_zero])
      change B⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧ ⟶ A at c
      change 𝟙 (B⟦(1 : ℤ)⟧⟦(1 : ℤ)⟧) = c ≫ e at hc
      rw [t.zero c (-2) 0, zero_comp] at hc
      exact he (by rw [← Category.comp_id e, hc, comp_zero])
    refine ⟨P, ⟨⟨g, ⟨hs.some.app P⟩⟩, ?_, midEnd ht he hp
      ((ends B 1).symm.trans db.some) da.some (fun f => t.zero f (-1) 0) ab'⟩, ?_⟩
    · intro j hj f
      have aj := t.isGE_shift A 0 j (-j)
      have bj := t.isGE_shift (B⟦(1 : ℤ)⟧) (-1) j (-1-j)
      apply intoMid (Triangle.shift_distinguished _ ht j) _ _ f
      · change ∀ a : P ⟶ B⟦(1 : ℤ)⟧⟦j⟧, a = 0
        apply fromMid ht
        · change ∀ a : B⟦(1 : ℤ)⟧ ⟶ B⟦(1 : ℤ)⟧⟦j⟧, a = 0
          exact fun a => t.zero a (-1) (-1-j)
        · change ∀ a : A ⟶ B⟦(1 : ℤ)⟧⟦j⟧, a = 0
          intro a
          by_cases h : j = -1
          · subst j
            apply (cancel_mono ((shiftFunctorCompIsoId C (1 : ℤ) (-1) (by decide)).hom.app B)).mp
            rw [zero_comp]
            exact ab _
          · exact t.zero a 0 (-1-j)
      · change ∀ a : P ⟶ A⟦j⟧, a = 0
        exact fromMid ht (fun (a : B⟦(1 : ℤ)⟧ ⟶ A⟦j⟧) => t.zero a (-1) (-j))
          (fun (a : A ⟶ A⟦j⟧) => t.zero a 0 (-j))
    · intro L m ll lg
      constructor
      intro iso
      by_cases h : m ≤ 0
      · have := t.isGE_shift L 0 m (-m)
        have := t.isGE_of_iso iso.symm (-m)
        exact hi (t.zero i (-1) (-m))
      · have := t.isLE_shift L 0 m (-m)
        have := t.isLE_of_iso iso.symm (-m)
        exact hp (t.zero p (-m) 0)
