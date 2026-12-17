import OMAStatements.S_mo_358630
import Mathlib.CategoryTheory.Discrete.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Groupoid
import Mathlib.GroupTheory.GroupAction.Basic

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_358630.main := by
  constructor
  · intro G X D _ _ _
    refine ⟨{
      toFun := fun F =>
        { obj := fun x => F.obj ⟨x⟩
          act := fun g x => F.map (⟨g, rfl⟩ : OMA.S_mo_358630.ActionGpd.mk x ⟶ ⟨g • x⟩)
          act_one := fun x => by
            have hgen : ∀ (y : X) (hy : (1 : G) • x = y),
                F.map (⟨1, hy⟩ : OMA.S_mo_358630.ActionGpd.mk x ⟶ ⟨y⟩) =
                  eqToHom (congrArg (fun z => F.obj ⟨z⟩) (hy.symm.trans (one_smul G x)).symm) := by
              intro y hy
              have hxy : x = y := (one_smul G x).symm.trans hy
              subst hxy
              have heq : (⟨1, hy⟩ : OMA.S_mo_358630.ActionGpd.mk x ⟶ ⟨x⟩) =
                  𝟙 (OMA.S_mo_358630.ActionGpd.mk x) := rfl
              rw [heq, F.map_id]
              simp
            simpa using hgen ((1 : G) • x) rfl
          act_mul := fun g₂ g₁ x => by
            have hgen : ∀ (y : X) (hy : (g₂ * g₁) • x = y),
                F.map (⟨g₂ * g₁, hy⟩ : OMA.S_mo_358630.ActionGpd.mk x ⟶ ⟨y⟩) =
                  F.map (⟨g₁, rfl⟩ : OMA.S_mo_358630.ActionGpd.mk x ⟶ ⟨g₁ • x⟩) ≫
                  F.map (⟨g₂, rfl⟩ : OMA.S_mo_358630.ActionGpd.mk (g₁ • x) ⟶ ⟨g₂ • (g₁ • x)⟩) ≫
                  eqToHom (congrArg (fun z => F.obj ⟨z⟩) ((mul_smul g₂ g₁ x).symm.trans hy)) := by
              intro y hy
              have hy' : g₂ • (g₁ • x) = y := (mul_smul g₂ g₁ x).symm.trans hy
              subst hy'
              let f₁ : OMA.S_mo_358630.ActionGpd.mk x ⟶ ⟨g₁ • x⟩ := ⟨g₁, rfl⟩
              let f₂ : OMA.S_mo_358630.ActionGpd.mk (g₁ • x) ⟶ ⟨g₂ • (g₁ • x)⟩ := ⟨g₂, rfl⟩
              have hcomp : (⟨g₂ * g₁, hy⟩ : OMA.S_mo_358630.ActionGpd.mk x ⟶ ⟨g₂ • (g₁ • x)⟩) =
                  f₁ ≫ f₂ := Subtype.ext rfl
              rw [hcomp, F.map_comp]
              simp [f₁, f₂]
            simpa using hgen ((g₂ * g₁) • x) rfl }
      invFun := fun E =>
        { obj := fun a => E.obj a.val
          map := fun {a b} ⟨g, hg⟩ => E.act g a.val ≫ eqToHom (congrArg E.obj hg)
          map_id := fun a => by
            change E.act 1 a.val ≫ eqToHom (congrArg E.obj (one_smul G a.val)) = 𝟙 (E.obj a.val)
            rw [E.act_one a.val, eqToHom_trans, eqToHom_refl]
          map_comp := fun {a b c} ⟨g₁, h₁⟩ ⟨g₂, h₂⟩ => by
            cases a with | mk ax =>
            cases b with | mk bx =>
            cases c with | mk cx =>
            dsimp only at h₁ h₂
            subst h₁; subst h₂
            change E.act (g₂ * g₁) ax ≫ eqToHom (congrArg E.obj (mul_smul g₂ g₁ ax)) =
              (E.act g₁ ax ≫ eqToHom rfl) ≫ (E.act g₂ (g₁ • ax) ≫ eqToHom rfl)
            rw [E.act_mul g₂ g₁ ax, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
              Category.comp_id]
            simp }
      left_inv := fun F => by
        refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
        intro a b ⟨g, hg⟩
        cases a with | mk ax =>
        cases b with | mk bx =>
        dsimp only at hg
        subst hg
        simp
      right_inv := fun E => by
        cases E with | mk obj act act_one act_mul =>
        dsimp only
        congr 1
        funext g x
        simp }⟩
  · intro G X _ _
    constructor
    · intro hEq g x hgx
      have := hEq
      have hmap : (OMA.S_mo_358630.quotFunctor G X).map
          (⟨g, hgx⟩ : OMA.S_mo_358630.ActionGpd.mk x ⟶ ⟨x⟩) =
        (OMA.S_mo_358630.quotFunctor G X).map (𝟙 (OMA.S_mo_358630.ActionGpd.mk x)) :=
        Subsingleton.elim _ _
      have hinj := (OMA.S_mo_358630.quotFunctor G X).map_injective hmap
      exact congrArg Subtype.val hinj
    · intro hfree
      have : (OMA.S_mo_358630.quotFunctor G X).EssSurj := by
        constructor
        intro q
        cases q with | mk qv =>
        induction qv using Quotient.inductionOn with
        | h x => exact ⟨⟨x⟩, ⟨Iso.refl _⟩⟩
      have : (OMA.S_mo_358630.quotFunctor G X).Full := by
        constructor
        intro a b f
        have hq : Quotient.mk (MulAction.orbitRel G X) a.val =
            Quotient.mk (MulAction.orbitRel G X) b.val := Discrete.eq_of_hom f
        have hrel : (MulAction.orbitRel G X).r a.val b.val := Quotient.exact hq
        rcases hrel with ⟨g, hg⟩
        refine ⟨⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩, Subsingleton.elim _ _⟩
      have : (OMA.S_mo_358630.quotFunctor G X).Faithful := by
        constructor
        intro a b ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ _
        apply Subtype.ext
        change g₁ = g₂
        have hfix : (g₂⁻¹ * g₁) • a.val = a.val := by
          rw [mul_smul, hg₁, ← hg₂, inv_smul_smul]
        have h1 : g₂⁻¹ * g₁ = 1 := hfree (g₂⁻¹ * g₁) a.val hfix
        calc g₁ = g₂ * (g₂⁻¹ * g₁) := by rw [← mul_assoc, mul_inv_cancel, one_mul]
          _ = g₂ * 1 := by rw [h1]
          _ = g₂ := mul_one _
      exact ⟨inferInstance, inferInstance, inferInstance⟩
