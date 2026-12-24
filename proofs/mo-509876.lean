import OMAStatements.S_mo_509876
import Mathlib

open CategoryTheory TopologicalSpace OMA.S_mo_509876

namespace OMA_mo_509876_proof

universe u v w

section Helpers

variable {X : Type u} [TopologicalSpace X] (S : StackData.{u, v, w} X)

private lemma eqToHom_conj_of_heq {C : Type*} [Category* C]
    {X₁ X₂ Y₁ Y₂ : C} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) (h : HEq f g) :
    eqToHom hX.symm ≫ f ≫ eqToHom hY = g := by
  subst hX; subst hY; cases h; simp

private lemma res_id_hom {U : Opens X} {A B : S.obj U} (f : A ⟶ B) :
    eqToHom (S.res_id_obj A).symm ≫ (S.res le_rfl).map f ≫ eqToHom (S.res_id_obj B) = f :=
  eqToHom_conj_of_heq (S.res_id_obj A) (S.res_id_obj B) _ _ (S.res_id_map f)

private lemma res_comp_hom {U V W : Opens X} (h₁ : V ≤ U) (h₂ : W ≤ V)
    {A B : S.obj U} (f : A ⟶ B) :
    eqToHom (S.res_comp_obj h₁ h₂ A).symm ≫ (S.res h₂).map ((S.res h₁).map f) ≫
      eqToHom (S.res_comp_obj h₁ h₂ B) = (S.res (h₂.trans h₁)).map f :=
  eqToHom_conj_of_heq (S.res_comp_obj h₁ h₂ A) (S.res_comp_obj h₁ h₂ B) _ _
    (S.res_comp_map h₁ h₂ f)

private lemma resGlobalIso_hom {A B : S.obj ⊤} {U V : Opens X} (h : V ≤ U)
    (e : (S.res (le_top : U ≤ ⊤)).obj A ≅ (S.res (le_top : U ≤ ⊤)).obj B) :
    (resGlobalIso S h e).hom =
      eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h A).symm ≫
        (S.res h).map e.hom ≫
        eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h B) := rfl

private lemma resGlobalIso_inv {A B : S.obj ⊤} {U V : Opens X} (h : V ≤ U)
    (e : (S.res (le_top : U ≤ ⊤)).obj A ≅ (S.res (le_top : U ≤ ⊤)).obj B) :
    (resGlobalIso S h e).inv =
      eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h B).symm ≫
        (S.res h).map e.inv ≫
        eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h A) := by
  simp [resGlobalIso]

private lemma resGlobalIso_trans {A B C : S.obj ⊤} {U V : Opens X} (h : V ≤ U)
    (e₁ : (S.res (le_top : U ≤ ⊤)).obj A ≅ (S.res (le_top : U ≤ ⊤)).obj B)
    (e₂ : (S.res (le_top : U ≤ ⊤)).obj B ≅ (S.res (le_top : U ≤ ⊤)).obj C) :
    resGlobalIso S h (e₁.trans e₂) = (resGlobalIso S h e₁).trans (resGlobalIso S h e₂) := by
  apply Iso.ext
  simp [resGlobalIso_hom]

private lemma resGlobalIso_symm {A B : S.obj ⊤} {U V : Opens X} (h : V ≤ U)
    (e : (S.res (le_top : U ≤ ⊤)).obj A ≅ (S.res (le_top : U ≤ ⊤)).obj B) :
    resGlobalIso S h e.symm = (resGlobalIso S h e).symm := by
  apply Iso.ext
  simp [resGlobalIso_hom, resGlobalIso_inv]

private lemma resGlobalIso_id {A B : S.obj ⊤} {U : Opens X}
    (e : (S.res (le_top : U ≤ ⊤)).obj A ≅ (S.res (le_top : U ≤ ⊤)).obj B) :
    resGlobalIso S le_rfl e = e := by
  apply Iso.ext
  rw [resGlobalIso_hom]
  exact res_id_hom S e.hom

private lemma resGlobalIso_comp {A B : S.obj ⊤} {U V W : Opens X} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (e : (S.res (le_top : U ≤ ⊤)).obj A ≅ (S.res (le_top : U ≤ ⊤)).obj B) :
    resGlobalIso S h₂ (resGlobalIso S h₁ e) = resGlobalIso S (h₂.trans h₁) e := by
  apply Iso.ext
  rw [resGlobalIso_hom, resGlobalIso_hom, resGlobalIso_hom]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc]
  have h1 := res_comp_hom S h₁ h₂ e.hom
  have h2 := congrArg (fun k =>
    eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) (h₂.trans h₁) A).symm ≫ k ≫
    eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) (h₂.trans h₁) B)) h1
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at h2 ⊢
  exact h2

private lemma autRes_comp (F₀ : S.obj ⊤) {U V W : Opens X} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (g : AutGroup S F₀ U) :
    autRes S F₀ h₂ (autRes S F₀ h₁ g) = autRes S F₀ (h₂.trans h₁) g :=
  resGlobalIso_comp S h₁ h₂ g

private lemma iso_glue {A B : S.obj ⊤} {V : Opens X} {ι : Type u}
    (U : ι → Opens X) (hU : ∀ i, U i ≤ V) (hcov : ⨆ i, U i = V)
    (e : ∀ i, (S.res (le_top : U i ≤ ⊤)).obj A ≅ (S.res (le_top : U i ≤ ⊤)).obj B)
    (hcompat : ∀ i j,
      resGlobalIso S (inf_le_left : U i ⊓ U j ≤ U i) (e i) =
      resGlobalIso S (inf_le_right : U i ⊓ U j ≤ U j) (e j)) :
    ∃! t : (S.res (le_top : V ≤ ⊤)).obj A ≅ (S.res (le_top : V ≤ ⊤)).obj B,
      ∀ i, resGlobalIso S (hU i) t = e i := by
  have hcompat_hom : ∀ i j,
      eqToHom (S.res_comp_obj (hU i) inf_le_left ((S.res (le_top : V ≤ ⊤)).obj A)).symm ≫
        (S.res inf_le_left).map (eqToHom (S.res_comp_obj (le_top : V ≤ ⊤) (hU i) A) ≫ (e i).hom ≫
          eqToHom (S.res_comp_obj (le_top : V ≤ ⊤) (hU i) B).symm) ≫
        eqToHom (S.res_comp_obj (hU i) inf_le_left ((S.res (le_top : V ≤ ⊤)).obj B)) =
      eqToHom (S.res_comp_obj (hU j) inf_le_right ((S.res (le_top : V ≤ ⊤)).obj A)).symm ≫
        (S.res inf_le_right).map (eqToHom (S.res_comp_obj (le_top : V ≤ ⊤) (hU j) A) ≫ (e j).hom ≫
          eqToHom (S.res_comp_obj (le_top : V ≤ ⊤) (hU j) B).symm) ≫
        eqToHom (S.res_comp_obj (hU j) inf_le_right ((S.res (le_top : V ≤ ⊤)).obj B)) := by
    intro i j
    have hc := congrArg Iso.hom (hcompat i j)
    rw [resGlobalIso_hom, resGlobalIso_hom] at hc
    simp only [Functor.map_comp, eqToHom_map, Category.assoc]
    have := congrArg (fun k =>
      eqToHom (S.res_comp_obj (le_top : V ≤ ⊤) (inf_le_left.trans (hU i)) A) ≫ k ≫
      eqToHom (S.res_comp_obj (le_top : V ≤ ⊤) (inf_le_left.trans (hU i)) B).symm) hc
    simpa only [eqToHom_trans_assoc, eqToHom_trans, Category.assoc] using this
  have hcompat_inv : ∀ i j,
      eqToHom (S.res_comp_obj (hU i) inf_le_left ((S.res (le_top : V ≤ ⊤)).obj B)).symm ≫
        (S.res inf_le_left).map (eqToHom (S.res_comp_obj (le_top : V ≤ ⊤) (hU i) B) ≫ (e i).inv ≫
          eqToHom (S.res_comp_obj (le_top : V ≤ ⊤) (hU i) A).symm) ≫
        eqToHom (S.res_comp_obj (hU i) inf_le_left ((S.res (le_top : V ≤ ⊤)).obj A)) =
      eqToHom (S.res_comp_obj (hU j) inf_le_right ((S.res (le_top : V ≤ ⊤)).obj B)).symm ≫
        (S.res inf_le_right).map (eqToHom (S.res_comp_obj (le_top : V ≤ ⊤) (hU j) B) ≫ (e j).inv ≫
          eqToHom (S.res_comp_obj (le_top : V ≤ ⊤) (hU j) A).symm) ≫
        eqToHom (S.res_comp_obj (hU j) inf_le_right ((S.res (le_top : V ≤ ⊤)).obj A)) := by
    intro i j
    have hc := congrArg Iso.inv (hcompat i j)
    rw [resGlobalIso_inv, resGlobalIso_inv] at hc
    simp only [Functor.map_comp, eqToHom_map, Category.assoc]
    have := congrArg (fun k =>
      eqToHom (S.res_comp_obj (le_top : V ≤ ⊤) (inf_le_left.trans (hU i)) B) ≫ k ≫
      eqToHom (S.res_comp_obj (le_top : V ≤ ⊤) (inf_le_left.trans (hU i)) A).symm) hc
    simpa only [eqToHom_trans_assoc, eqToHom_trans, Category.assoc] using this
  obtain ⟨fh, hfh, hfh_uniq⟩ := S.hom_glue U hU hcov _ _ _ hcompat_hom
  obtain ⟨fi, hfi, _⟩ := S.hom_glue U hU hcov _ _ _ hcompat_inv
  have hcomp_id : fh ≫ fi = 𝟙 _ := by
    obtain ⟨_, _, hu⟩ := S.hom_glue U hU hcov _ _ (fun _ => 𝟙 _) (by intro i j; simp)
    refine (hu (fh ≫ fi) ?_).trans (hu (𝟙 _) (by intro i; simp)).symm
    intro i; simp [Functor.map_comp, hfh i, hfi i]
  have hcomp_id' : fi ≫ fh = 𝟙 _ := by
    obtain ⟨_, _, hu⟩ := S.hom_glue U hU hcov _ _ (fun _ => 𝟙 _) (by intro i j; simp)
    refine (hu (fi ≫ fh) ?_).trans (hu (𝟙 _) (by intro i; simp)).symm
    intro i; simp [Functor.map_comp, hfh i, hfi i]
  refine ⟨⟨fh, fi, hcomp_id, hcomp_id'⟩, ?_, ?_⟩
  · intro i
    apply Iso.ext
    rw [resGlobalIso_hom]
    simp [hfh i]
  · intro t ht
    apply Iso.ext
    refine hfh_uniq t.hom ?_
    intro i
    have hi := congrArg Iso.hom (ht i)
    rw [resGlobalIso_hom] at hi
    rw [← hi]; simp

private def global_iso_of_top {A B : S.obj ⊤}
    (e : (S.res (le_top : (⊤ : Opens X) ≤ ⊤)).obj A ≅ (S.res (le_top : (⊤ : Opens X) ≤ ⊤)).obj B) :
    A ≅ B :=
  eqToIso (S.res_id_obj A).symm ≪≫ e ≪≫ eqToIso (S.res_id_obj B)

private def isomTorsor (F₀ : S.obj ⊤) (B : { B : S.obj ⊤ // IsTwist S F₀ B }) :
    AutTorsor S F₀ where
  sec U := (S.res (le_top : U ≤ ⊤)).obj F₀ ≅ (S.res (le_top : U ≤ ⊤)).obj B.1
  res h α := resGlobalIso S h α
  res_id α := resGlobalIso_id S α
  res_comp h₁ h₂ α := resGlobalIso_comp S h₁ h₂ α
  act g α := g.trans α
  one_act α := by apply Iso.ext; exact Category.id_comp α.hom
  mul_act g₁ g₂ α := by apply Iso.ext; exact Category.assoc g₁.hom g₂.hom α.hom
  res_act h g α := resGlobalIso_trans S h g α
  glue U hU hcov s hcompat := iso_glue S U hU hcov s hcompat
  locally_nonempty := B.2
  simply_transitive s t :=
    ⟨t.trans s.symm,
     by apply Iso.ext; simp,
     fun g hg => by
       have := congrArg (fun k => k.trans s.symm) hg
       apply Iso.ext
       have h1 := congrArg Iso.hom this
       change (g.hom ≫ s.hom) ≫ s.inv = t.hom ≫ s.inv at h1
       simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h1⟩

private def cechSetoid (F₀ : S.obj ⊤) : Setoid (CechCocycle S F₀) where
  r := CechCohomologous
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro c
      refine ⟨c.g, fun i₁ i₂ j₁ j₂ => ?_⟩
      let W := (c.U i₁ ⊓ c.U i₂) ⊓ (c.U j₁ ⊓ c.U j₂)
      have h1 := c.cocycle i₁ i₂ j₂
      have h2 := c.cocycle i₁ j₁ j₂
      have hl := congrArg (autRes S F₀ (le_inf
        (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right))
        (inf_le_right.trans inf_le_right) : W ≤ c.U i₁ ⊓ c.U i₂ ⊓ c.U j₂)) h1
      have hr := congrArg (autRes S F₀ (le_inf
        (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
        (inf_le_right.trans inf_le_right) : W ≤ c.U i₁ ⊓ c.U j₁ ⊓ c.U j₂)) h2
      simp only [map_mul, autRes_comp] at hl hr
      exact hl.trans hr.symm
    · rintro c₁ c₂ ⟨h, hh⟩
      refine ⟨fun j i => (autRes S F₀ (le_inf inf_le_right inf_le_left : c₂.U j ⊓ c₁.U i ≤ c₁.U i ⊓ c₂.U j) (h i j))⁻¹,
        fun j₁ j₂ i₁ i₂ => ?_⟩
      let W := (c₂.U j₁ ⊓ c₂.U j₂) ⊓ (c₁.U i₁ ⊓ c₁.U i₂)
      have hsw := congrArg (autRes S F₀ (le_inf inf_le_right inf_le_left : W ≤ _)) (hh i₁ i₂ j₁ j₂)
      simp only [map_mul, autRes_comp] at hsw
      have hmul := congrArg (fun x =>
        (autRes S F₀ (le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans inf_le_left)) (h i₁ j₁))⁻¹ *
        x *
        (autRes S F₀ (le_inf (inf_le_right.trans inf_le_right) (inf_le_left.trans inf_le_right)) (h i₂ j₂))⁻¹) hsw
      simp only [map_inv, autRes_comp]
      simpa only [mul_assoc, inv_mul_cancel, mul_inv_cancel, mul_one, inv_mul_cancel_left, one_mul, mul_inv_cancel_left] using hmul.symm
    · rintro c₁ c₂ c₃ ⟨h₁₂, hh₁₂⟩ ⟨h₂₃, hh₂₃⟩
      have hgl : ∀ i k, ∃! t : AutGroup S F₀ (c₁.U i ⊓ c₃.U k),
          ∀ j : c₂.ι,
            autRes S F₀ (inf_le_left : (c₁.U i ⊓ c₃.U k) ⊓ c₂.U j ≤ c₁.U i ⊓ c₃.U k) t =
              autRes S F₀ (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (h₁₂ i j) *
              autRes S F₀ (le_inf inf_le_right (inf_le_left.trans inf_le_right)) (h₂₃ j k) := by
        intro i k
        have hcov : ⨆ j : c₂.ι, (c₁.U i ⊓ c₃.U k) ⊓ c₂.U j = c₁.U i ⊓ c₃.U k := by
          rw [← inf_iSup_eq, c₂.cov, inf_top_eq]
        refine iso_glue S (fun j => (c₁.U i ⊓ c₃.U k) ⊓ c₂.U j) (fun _ => inf_le_left) hcov _ ?_
        intro j₁ j₂
        let W := ((c₁.U i ⊓ c₃.U k) ⊓ c₂.U j₁) ⊓ ((c₁.U i ⊓ c₃.U k) ⊓ c₂.U j₂)
        have p1 := congrArg (autRes S F₀ (le_inf
          (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
            (inf_le_left.trans (inf_le_left.trans inf_le_left)))
          (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)) : W ≤ _)) (hh₁₂ i i j₁ j₂)
        have p2 := congrArg (autRes S F₀ (le_inf
          (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
          (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
            (inf_le_left.trans (inf_le_left.trans inf_le_right))) : W ≤ _)) (hh₂₃ j₁ j₂ k k)
        simp only [map_mul, autRes_comp, c₁.diag, c₃.diag, map_one, one_mul, mul_one] at p1 p2
        change autRes S F₀ inf_le_left (_ * _) = autRes S F₀ inf_le_right (_ * _)
        simp only [map_mul, autRes_comp]
        rw [← p2, ← mul_assoc, ← p1]
      refine ⟨fun i k => (hgl i k).choose, fun i₁ i₂ k₁ k₂ => ?_⟩
      let V := (c₁.U i₁ ⊓ c₁.U i₂) ⊓ (c₃.U k₁ ⊓ c₃.U k₂)
      have hcov : ⨆ j : c₂.ι, V ⊓ c₂.U j = V := by
        rw [← inf_iSup_eq, c₂.cov, inf_top_eq]
      obtain ⟨_, _, hu⟩ := iso_glue S (fun j => V ⊓ c₂.U j) (fun _ => inf_le_left) hcov
        (fun j => autRes S F₀ (inf_le_left : V ⊓ c₂.U j ≤ V)
          (autRes S F₀ (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)) (hgl i₁ k₁).choose *
           autRes S F₀ inf_le_right (c₃.g k₁ k₂)))
        (fun j₁ j₂ => by
          change autRes S F₀ _ (autRes S F₀ _ _) = autRes S F₀ _ (autRes S F₀ _ _)
          simp only [autRes_comp])
      refine (hu _ ?_).trans (hu _ (fun _ => rfl)).symm
      intro j
      change autRes S F₀ (inf_le_left : V ⊓ c₂.U j ≤ V) _ =
        autRes S F₀ (inf_le_left : V ⊓ c₂.U j ≤ V) _
      have s1 := congrArg (autRes S F₀ (le_inf
        (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_right))
          (inf_le_left.trans (inf_le_right.trans inf_le_right)))
        inf_le_right : V ⊓ c₂.U j ≤ _)) ((hgl i₂ k₂).choose_spec.1 j)
      have s2 := congrArg (autRes S F₀ (le_inf
        (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left))
          (inf_le_left.trans (inf_le_right.trans inf_le_left)))
        inf_le_right : V ⊓ c₂.U j ≤ _)) ((hgl i₁ k₁).choose_spec.1 j)
      have r1 := congrArg (autRes S F₀ (le_inf
        (inf_le_left.trans inf_le_left) (le_inf inf_le_right inf_le_right) : V ⊓ c₂.U j ≤ _)) (hh₁₂ i₁ i₂ j j)
      have r2 := congrArg (autRes S F₀ (le_inf
        (le_inf inf_le_right inf_le_right) (inf_le_left.trans inf_le_right) : V ⊓ c₂.U j ≤ _)) (hh₂₃ j j k₁ k₂)
      simp only [map_mul, autRes_comp, c₂.diag, map_one, one_mul, mul_one] at r1 r2 s1 s2 ⊢
      rw [s1, s2, ← mul_assoc, r1, mul_assoc, r2, ← mul_assoc]

private lemma make_cocycle_spec (F₀ : S.obj ⊤) (T : AutTorsor S F₀)
    {ι : Type u} (U : ι → Opens X) (t : ∀ i, T.sec (U i)) :
    let g : ∀ i j, AutGroup S F₀ (U i ⊓ U j) := fun i j =>
      (T.simply_transitive (T.res inf_le_right (t j)) (T.res inf_le_left (t i))).choose
    (∀ i, g i i = 1) ∧
    (∀ i j k,
      autRes S F₀ (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)) (g i j) *
        autRes S F₀ (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (g j k) =
      autRes S F₀ (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (g i k)) := by
  intro g
  refine ⟨fun i => ((T.simply_transitive _ _).choose_spec.2 1 (T.one_act _)).symm, fun i j k => ?_⟩
  let W := U i ⊓ U j ⊓ U k
  have hu := (T.simply_transitive
    (T.res (inf_le_right : W ≤ U k) (t k))
    (T.res (inf_le_left.trans inf_le_left : W ≤ U i) (t i))).choose_spec.2
  apply (hu _ ?_).trans (hu _ ?_).symm
  · rw [T.mul_act]
    have hj := congrArg (T.res (le_inf (inf_le_left.trans inf_le_right) inf_le_right : W ≤ U j ⊓ U k))
      (T.simply_transitive (T.res inf_le_right (t k)) (T.res inf_le_left (t j))).choose_spec.1
    have hi := congrArg (T.res (le_inf (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) : W ≤ U i ⊓ U j))
      (T.simply_transitive (T.res inf_le_right (t j)) (T.res inf_le_left (t i))).choose_spec.1
    simp only [T.res_act, T.res_comp] at hi hj
    rw [hj, hi]
  · have hk := congrArg (T.res (le_inf (inf_le_left.trans inf_le_left) inf_le_right : W ≤ U i ⊓ U k))
      (T.simply_transitive (T.res inf_le_right (t k)) (T.res inf_le_left (t i))).choose_spec.1
    simp only [T.res_act, T.res_comp] at hk
    exact hk

private lemma torsor_cohomologous_gen (F₀ : S.obj ⊤) (T : AutTorsor S F₀)
    (c₁ c₂ : CechCocycle S F₀)
    (t₁ : ∀ i : c₁.ι, T.sec (c₁.U i))
    (ht₁ : ∀ i j, T.act (c₁.g i j) (T.res inf_le_right (t₁ j)) = T.res inf_le_left (t₁ i))
    (t₂ : ∀ j : c₂.ι, T.sec (c₂.U j))
    (ht₂ : ∀ i j, T.act (c₂.g i j) (T.res inf_le_right (t₂ j)) = T.res inf_le_left (t₂ i)) :
    CechCohomologous c₁ c₂ := by
  let h : ∀ i j, AutGroup S F₀ (c₁.U i ⊓ c₂.U j) := fun i j =>
    (T.simply_transitive (T.res inf_le_right (t₂ j)) (T.res inf_le_left (t₁ i))).choose
  refine ⟨h, fun i₁ i₂ j₁ j₂ => ?_⟩
  let W := (c₁.U i₁ ⊓ c₁.U i₂) ⊓ (c₂.U j₁ ⊓ c₂.U j₂)
  have hu := (T.simply_transitive
    (T.res (inf_le_right.trans inf_le_right : W ≤ c₂.U j₂) (t₂ j₂))
    (T.res (inf_le_left.trans inf_le_left : W ≤ c₁.U i₁) (t₁ i₁))).choose_spec.2
  apply (hu _ ?_).trans (hu _ ?_).symm
  · rw [T.mul_act]
    have sh := congrArg (T.res (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right) : W ≤ _))
      (T.simply_transitive (T.res inf_le_right (t₂ j₂)) (T.res inf_le_left (t₁ i₂))).choose_spec.1
    have sg := congrArg (T.res (inf_le_left : W ≤ c₁.U i₁ ⊓ c₁.U i₂)) (ht₁ i₁ i₂)
    simp only [T.res_act, T.res_comp] at sh sg
    rw [sh, sg]
  · rw [T.mul_act]
    have sg := congrArg (T.res (inf_le_right : W ≤ c₂.U j₁ ⊓ c₂.U j₂)) (ht₂ j₁ j₂)
    have sh := congrArg (T.res (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left) : W ≤ _))
      (T.simply_transitive (T.res inf_le_right (t₂ j₁)) (T.res inf_le_left (t₁ i₁))).choose_spec.1
    simp only [T.res_act, T.res_comp] at sg sh
    rw [sg, sh]

private noncomputable def torsorToCocycle (F₀ : S.obj ⊤) (T : AutTorsor S F₀) :
    CechCocycle S F₀ :=
  let ι := T.locally_nonempty.choose
  let U := T.locally_nonempty.choose_spec.choose
  let hcov := T.locally_nonempty.choose_spec.choose_spec.1
  let t : ∀ i, T.sec (U i) := fun i => (T.locally_nonempty.choose_spec.choose_spec.2 i).some
  let spec := make_cocycle_spec S F₀ T U t
  ⟨ι, U, hcov,
   fun i j => (T.simply_transitive (T.res inf_le_right (t j)) (T.res inf_le_left (t i))).choose,
   spec.1, spec.2⟩

private lemma torsorToCocycle_triv (F₀ : S.obj ⊤) (T : AutTorsor S F₀) :
    ∃ t : ∀ i : (torsorToCocycle S F₀ T).ι, T.sec ((torsorToCocycle S F₀ T).U i),
      ∀ i j, T.act ((torsorToCocycle S F₀ T).g i j) (T.res inf_le_right (t j)) = T.res inf_le_left (t i) := by
  refine ⟨fun i => (T.locally_nonempty.choose_spec.choose_spec.2 i).some, fun i j => ?_⟩
  exact (T.simply_transitive _ _).choose_spec.1

private lemma cocycle_glue_twist (F₀ : S.obj ⊤) (c : CechCocycle S F₀) :
    ∃ (B : { B : S.obj ⊤ // IsTwist S F₀ B })
      (ψ : ∀ i : c.ι, (S.res (le_top : c.U i ≤ ⊤)).obj F₀ ≅ (S.res (le_top : c.U i ≤ ⊤)).obj B.1),
      ∀ i j,
        resGlobalIso S (inf_le_left : c.U i ⊓ c.U j ≤ c.U i) (ψ i) =
        (c.g i j).trans (resGlobalIso S (inf_le_right : c.U i ⊓ c.U j ≤ c.U j) (ψ j)) := by
  let A : ∀ i, S.obj (c.U i) := fun i => (S.res (le_top : c.U i ≤ ⊤)).obj F₀
  let φ : ∀ i j,
      (S.res (inf_le_left : c.U i ⊓ c.U j ≤ c.U i)).obj (A i) ≅
        (S.res (inf_le_right : c.U i ⊓ c.U j ≤ c.U j)).obj (A j) :=
    fun i j =>
      eqToIso (S.res_comp_obj (le_top : c.U i ≤ ⊤) inf_le_left F₀) ≪≫
        c.g i j ≪≫
        eqToIso (S.res_comp_obj (le_top : c.U j ≤ ⊤) inf_le_right F₀).symm
  have hdiag : ∀ i, (φ i i).hom = 𝟙 _ := by
    intro i
    change eqToHom (S.res_comp_obj (le_top : c.U i ≤ ⊤) inf_le_left F₀) ≫ (c.g i i).hom ≫
      eqToHom (S.res_comp_obj (le_top : c.U i ≤ ⊤) inf_le_right F₀).symm = 𝟙 _
    rw [c.diag i]
    change eqToHom _ ≫ 𝟙 _ ≫ eqToHom _ = 𝟙 _
    simp
  have hcoc : ∀ i j k,
      let p₁₂ : c.U i ⊓ c.U j ⊓ c.U k ≤ c.U i ⊓ c.U j := inf_le_left
      let p₂₃ : c.U i ⊓ c.U j ⊓ c.U k ≤ c.U j ⊓ c.U k := le_inf (inf_le_left.trans inf_le_right) inf_le_right
      let p₁₃ : c.U i ⊓ c.U j ⊓ c.U k ≤ c.U i ⊓ c.U k := le_inf (inf_le_left.trans inf_le_left) inf_le_right
      (eqToHom (S.res_comp_obj (inf_le_left : c.U i ⊓ c.U j ≤ c.U i) p₁₂ (A i)).symm ≫
          (S.res p₁₂).map (φ i j).hom ≫
          eqToHom (S.res_comp_obj (inf_le_right : c.U i ⊓ c.U j ≤ c.U j) p₁₂ (A j))) ≫
        (eqToHom (S.res_comp_obj (inf_le_left : c.U j ⊓ c.U k ≤ c.U j) p₂₃ (A j)).symm ≫
          (S.res p₂₃).map (φ j k).hom ≫
          eqToHom (S.res_comp_obj (inf_le_right : c.U j ⊓ c.U k ≤ c.U k) p₂₃ (A k))) =
      eqToHom (S.res_comp_obj (inf_le_left : c.U i ⊓ c.U k ≤ c.U i) p₁₃ (A i)).symm ≫
        (S.res p₁₃).map (φ i k).hom ≫
        eqToHom (S.res_comp_obj (inf_le_right : c.U i ⊓ c.U k ≤ c.U k) p₁₃ (A k)) := by
    intro i j k p₁₂ p₂₃ p₁₃
    have hc' : (resGlobalIso S p₁₂ (c.g i j)).hom ≫ (resGlobalIso S p₂₃ (c.g j k)).hom =
      (resGlobalIso S p₁₃ (c.g i k)).hom := congrArg Iso.hom (c.cocycle i j k)
    have h12 : (resGlobalIso S p₁₂ (c.g i j)).hom =
        eqToHom (S.res_comp_obj (le_top : c.U i ⊓ c.U j ≤ ⊤) p₁₂ F₀).symm ≫
        (S.res p₁₂).map (c.g i j).hom ≫
        eqToHom (S.res_comp_obj (le_top : c.U i ⊓ c.U j ≤ ⊤) p₁₂ F₀) := rfl
    have h23 : (resGlobalIso S p₂₃ (c.g j k)).hom =
        eqToHom (S.res_comp_obj (le_top : c.U j ⊓ c.U k ≤ ⊤) p₂₃ F₀).symm ≫
        (S.res p₂₃).map (c.g j k).hom ≫
        eqToHom (S.res_comp_obj (le_top : c.U j ⊓ c.U k ≤ ⊤) p₂₃ F₀) := rfl
    have h13 : (resGlobalIso S p₁₃ (c.g i k)).hom =
        eqToHom (S.res_comp_obj (le_top : c.U i ⊓ c.U k ≤ ⊤) p₁₃ F₀).symm ≫
        (S.res p₁₃).map (c.g i k).hom ≫
        eqToHom (S.res_comp_obj (le_top : c.U i ⊓ c.U k ≤ ⊤) p₁₃ F₀) := rfl
    rw [h12, h23, h13] at hc'
    have hconj := congrArg (fun m =>
      eqToHom (S.res_comp_obj (le_top : c.U i ≤ ⊤) (p₁₂.trans inf_le_left) F₀) ≫ m ≫
      eqToHom (S.res_comp_obj (le_top : c.U k ≤ ⊤) (p₂₃.trans inf_le_right) F₀).symm) hc'
    have hφ_hom : ∀ a b, (φ a b).hom =
        eqToHom (S.res_comp_obj (le_top : c.U a ≤ ⊤) inf_le_left F₀) ≫
        (c.g a b).hom ≫
        eqToHom (S.res_comp_obj (le_top : c.U b ≤ ⊤) inf_le_right F₀).symm := fun _ _ => rfl
    rw [hφ_hom i j, hφ_hom j k, hφ_hom i k]
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_trans] at hconj ⊢
    exact hconj
  obtain ⟨B, ψB, hψB⟩ := S.obj_glue c.U c.cov A φ hdiag hcoc
  refine ⟨⟨B, c.ι, c.U, c.cov, fun i => ⟨(ψB i).symm⟩⟩, fun i => (ψB i).symm, ?_⟩
  intro i j
  have h := hψB i j
  apply Iso.ext
  rw [resGlobalIso_hom]
  change _ = (c.g i j).hom ≫ (resGlobalIso S (inf_le_right : c.U i ⊓ c.U j ≤ c.U j) (ψB j).symm).hom
  rw [resGlobalIso_hom]
  have h1 : (eqToHom (S.res_comp_obj (le_top : c.U i ≤ ⊤) inf_le_left F₀) ≫ (c.g i j).hom ≫
      eqToHom (S.res_comp_obj (le_top : c.U j ≤ ⊤) inf_le_right F₀).symm) ≫
      (S.res inf_le_right).map (ψB j).inv =
      (S.res inf_le_left).map (ψB i).inv ≫
      eqToHom (S.res_comp_obj (le_top : c.U i ≤ ⊤) inf_le_left B) ≫
      eqToHom (S.res_comp_obj (le_top : c.U j ≤ ⊤) inf_le_right B).symm := by
    have hcomp := congrArg (fun m =>
      (S.res inf_le_left).map (ψB i).inv ≫
      eqToHom (S.res_comp_obj (le_top : c.U i ≤ ⊤) inf_le_left B) ≫ m ≫
      (S.res inf_le_right).map (ψB j).inv) h
    have hφ_hom : (φ i j).hom =
        eqToHom (S.res_comp_obj (le_top : c.U i ≤ ⊤) inf_le_left F₀) ≫
        (c.g i j).hom ≫
        eqToHom (S.res_comp_obj (le_top : c.U j ≤ ⊤) inf_le_right F₀).symm := rfl
    rw [hφ_hom] at hcomp
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id] at hcomp
    have hcomp' : eqToHom (S.res_comp_obj (le_top : c.U i ≤ ⊤) inf_le_left F₀) ≫
        (c.g i j).hom ≫
        eqToHom (S.res_comp_obj (le_top : c.U j ≤ ⊤) inf_le_right F₀).symm ≫
        (S.res inf_le_right).map (ψB j).inv =
      (S.res inf_le_left).map (ψB i).inv ≫
        eqToHom (S.res_comp_obj (le_top : c.U i ≤ ⊤) inf_le_left B) ≫
        eqToHom (S.res_comp_obj (le_top : c.U j ≤ ⊤) inf_le_right B).symm ≫
        ((S.res inf_le_right).map (ψB j).hom ≫ (S.res inf_le_right).map (ψB j).inv) := by
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using hcomp
    rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id] at hcomp'
    simpa only [Category.assoc] using hcomp'
  have h2 := congrArg (fun m =>
    eqToHom (S.res_comp_obj (le_top : c.U i ≤ ⊤) inf_le_left F₀).symm ≫ m ≫
    eqToHom (S.res_comp_obj (le_top : c.U j ≤ ⊤) inf_le_right B)) h1
  simp only [Iso.symm_hom, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp] at h2 ⊢
  exact h2.symm

private lemma resGlobalIso_aut_trans {F₀ B : S.obj ⊤} {U V : Opens X} (h : V ≤ U)
    (g : AutGroup S F₀ U) (e : (S.res (le_top : U ≤ ⊤)).obj F₀ ≅ (S.res (le_top : U ≤ ⊤)).obj B) :
    resGlobalIso S h (g.trans e) = (resGlobalIso S h g).trans (resGlobalIso S h e) :=
  resGlobalIso_trans S h g e

private lemma resGlobalIso_aut_comp {F₀ : S.obj ⊤} {U V W : Opens X} (h₁ : V ≤ U) (h₂ : W ≤ V)
    (g : AutGroup S F₀ U) :
    resGlobalIso S h₂ (resGlobalIso S h₁ g) = resGlobalIso S (h₂.trans h₁) g :=
  resGlobalIso_comp S h₁ h₂ g

private lemma resGlobalIso_iso_trans_aut {F₀ B : S.obj ⊤} {U V : Opens X} (h : V ≤ U)
    (e : (S.res (le_top : U ≤ ⊤)).obj B ≅ (S.res (le_top : U ≤ ⊤)).obj F₀)
    (e' : (S.res (le_top : U ≤ ⊤)).obj F₀ ≅ (S.res (le_top : U ≤ ⊤)).obj B) :
    resGlobalIso S h (e.trans e') = (resGlobalIso S h e).trans (resGlobalIso S h e') :=
  resGlobalIso_trans S h e e'

private lemma aut_trans_hom {F₀ B : S.obj ⊤} {U : Opens X}
    (g : AutGroup S F₀ U) (e : (S.res (le_top : U ≤ ⊤)).obj F₀ ≅ (S.res (le_top : U ≤ ⊤)).obj B) :
    (g.trans e).hom = g.hom ≫ e.hom := rfl

private lemma aut_trans_inv {F₀ B : S.obj ⊤} {U : Opens X}
    (g : AutGroup S F₀ U) (e : (S.res (le_top : U ≤ ⊤)).obj F₀ ≅ (S.res (le_top : U ≤ ⊤)).obj B) :
    (g.trans e).inv = e.inv ≫ g.inv := rfl

private lemma twists_iso_of_cohomologous (F₀ : S.obj ⊤)
    {c₁ c₂ : CechCocycle S F₀} {B₁ B₂ : S.obj ⊤}
    (ψ₁ : ∀ i : c₁.ι, (S.res (le_top : c₁.U i ≤ ⊤)).obj F₀ ≅ (S.res (le_top : c₁.U i ≤ ⊤)).obj B₁)
    (hψ₁ : ∀ i j, resGlobalIso S (inf_le_left : c₁.U i ⊓ c₁.U j ≤ c₁.U i) (ψ₁ i) =
      (c₁.g i j).trans (resGlobalIso S (inf_le_right : c₁.U i ⊓ c₁.U j ≤ c₁.U j) (ψ₁ j)))
    (ψ₂ : ∀ j : c₂.ι, (S.res (le_top : c₂.U j ≤ ⊤)).obj F₀ ≅ (S.res (le_top : c₂.U j ≤ ⊤)).obj B₂)
    (hψ₂ : ∀ i j, resGlobalIso S (inf_le_left : c₂.U i ⊓ c₂.U j ≤ c₂.U i) (ψ₂ i) =
      (c₂.g i j).trans (resGlobalIso S (inf_le_right : c₂.U i ⊓ c₂.U j ≤ c₂.U j) (ψ₂ j)))
    (hcoh : CechCohomologous c₁ c₂) : Nonempty (B₁ ≅ B₂) := by
  obtain ⟨h, hh⟩ := hcoh
  let f : ∀ p : c₁.ι × c₂.ι,
      (S.res (le_top : c₁.U p.1 ⊓ c₂.U p.2 ≤ ⊤)).obj B₁ ≅
        (S.res (le_top : c₁.U p.1 ⊓ c₂.U p.2 ≤ ⊤)).obj B₂ :=
    fun p =>
      (resGlobalIso S inf_le_left (ψ₁ p.1)).symm.trans
        ((h p.1 p.2).trans (resGlobalIso S inf_le_right (ψ₂ p.2)))
  have hcov : ⨆ p : c₁.ι × c₂.ι, c₁.U p.1 ⊓ c₂.U p.2 = ⊤ := by
    rw [eq_top_iff]; intro x _
    have h1 : x ∈ ⨆ i, c₁.U i := by rw [c₁.cov]; trivial
    have h2 : x ∈ ⨆ j, c₂.U j := by rw [c₂.cov]; trivial
    rw [Opens.mem_iSup] at h1 h2 ⊢
    obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj⟩ := h2
    exact ⟨(i, j), hi, hj⟩
  have hcompat : ∀ p₁ p₂ : c₁.ι × c₂.ι,
      resGlobalIso S (inf_le_left : (c₁.U p₁.1 ⊓ c₂.U p₁.2) ⊓ (c₁.U p₂.1 ⊓ c₂.U p₂.2) ≤ c₁.U p₁.1 ⊓ c₂.U p₁.2) (f p₁) =
        resGlobalIso S (inf_le_right : (c₁.U p₁.1 ⊓ c₂.U p₁.2) ⊓ (c₁.U p₂.1 ⊓ c₂.U p₂.2) ≤ c₁.U p₂.1 ⊓ c₂.U p₂.2) (f p₂) := by
    intro p₁ p₂
    let W := (c₁.U p₁.1 ⊓ c₂.U p₁.2) ⊓ (c₁.U p₂.1 ⊓ c₂.U p₂.2)
    have hL1 : W ≤ c₁.U p₁.1 := inf_le_left.trans inf_le_left
    have hL2 : W ≤ c₁.U p₂.1 := inf_le_right.trans inf_le_left
    have hR1 : W ≤ c₂.U p₁.2 := inf_le_left.trans inf_le_right
    have hR2 : W ≤ c₂.U p₂.2 := inf_le_right.trans inf_le_right
    have h12 : W ≤ c₁.U p₁.1 ⊓ c₁.U p₂.1 := le_inf hL1 hL2
    have h22 : W ≤ c₂.U p₁.2 ⊓ c₂.U p₂.2 := le_inf hR1 hR2
    have hq_le : W ≤ (c₁.U p₁.1 ⊓ c₁.U p₂.1) ⊓ (c₂.U p₁.2 ⊓ c₂.U p₂.2) := le_inf h12 h22
    have hLHS : resGlobalIso S (inf_le_left : W ≤ c₁.U p₁.1 ⊓ c₂.U p₁.2) (f p₁) =
        (resGlobalIso S hL1 (ψ₁ p₁.1)).symm.trans
          ((resGlobalIso S (inf_le_left : W ≤ c₁.U p₁.1 ⊓ c₂.U p₁.2) (h p₁.1 p₁.2)).trans
            (resGlobalIso S hR1 (ψ₂ p₁.2))) := by
      dsimp only [f]
      rw [resGlobalIso_trans, resGlobalIso_aut_trans, resGlobalIso_symm, resGlobalIso_comp, resGlobalIso_comp]
    have hRHS : resGlobalIso S (inf_le_right : W ≤ c₁.U p₂.1 ⊓ c₂.U p₂.2) (f p₂) =
        (resGlobalIso S hL2 (ψ₁ p₂.1)).symm.trans
          ((resGlobalIso S (inf_le_right : W ≤ c₁.U p₂.1 ⊓ c₂.U p₂.2) (h p₂.1 p₂.2)).trans
            (resGlobalIso S hR2 (ψ₂ p₂.2))) := by
      dsimp only [f]
      rw [resGlobalIso_trans, resGlobalIso_aut_trans, resGlobalIso_symm, resGlobalIso_comp, resGlobalIso_comp]
    have s1 : resGlobalIso S hL1 (ψ₁ p₁.1) =
        (resGlobalIso S h12 (c₁.g p₁.1 p₂.1)).trans (resGlobalIso S hL2 (ψ₁ p₂.1)) := by
      have := congrArg (resGlobalIso S h12) (hψ₁ p₁.1 p₂.1)
      rw [resGlobalIso_comp, resGlobalIso_aut_trans, resGlobalIso_comp] at this
      exact this
    have s2 : resGlobalIso S hR1 (ψ₂ p₁.2) =
        (resGlobalIso S h22 (c₂.g p₁.2 p₂.2)).trans (resGlobalIso S hR2 (ψ₂ p₂.2)) := by
      have := congrArg (resGlobalIso S h22) (hψ₂ p₁.2 p₂.2)
      rw [resGlobalIso_comp, resGlobalIso_aut_trans, resGlobalIso_comp] at this
      exact this
    have hqm : (resGlobalIso S h12 (c₁.g p₁.1 p₂.1)).hom ≫
          (resGlobalIso S (inf_le_right : W ≤ c₁.U p₂.1 ⊓ c₂.U p₂.2) (h p₂.1 p₂.2)).hom =
        (resGlobalIso S (inf_le_left : W ≤ c₁.U p₁.1 ⊓ c₂.U p₁.2) (h p₁.1 p₁.2)).hom ≫
          (resGlobalIso S h22 (c₂.g p₁.2 p₂.2)).hom := by
      have hq := congrArg (autRes S F₀ hq_le) (hh p₁.1 p₂.1 p₁.2 p₂.2)
      rw [map_mul, map_mul, autRes_comp, autRes_comp, autRes_comp, autRes_comp] at hq
      exact congrArg (fun g : AutGroup S F₀ W => g.hom) hq
    rw [hLHS, hRHS]
    apply Iso.ext
    have key : ∀ {A B₁ B₂ : S.obj W}
        (a₁ a₂ : A ≅ B₁) (g₁ : A ≅ A)
        (b₁ b₂ : A ≅ A)
        (d₁ d₂ : A ≅ B₂) (g₂ : A ≅ A),
        a₁ = g₁.trans a₂ → d₁ = g₂.trans d₂ → g₁.hom ≫ b₂.hom = b₁.hom ≫ g₂.hom →
        (a₁.symm.trans (b₁.trans d₁)).hom = (a₂.symm.trans (b₂.trans d₂)).hom := by
      intro _ _ _ a₁ a₂ g₁ b₁ b₂ d₁ d₂ g₂ ha hd hg
      subst ha; subst hd
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Category.assoc]
      rw [← Category.assoc b₁.hom, ← hg, Category.assoc, ← Category.assoc g₁.inv, Iso.inv_hom_id, Category.id_comp]
    exact key _ _ _ _ _ _ _ _ s1 s2 hqm
  obtain ⟨e, _, _⟩ := iso_glue S (fun p : c₁.ι × c₂.ι => c₁.U p.1 ⊓ c₂.U p.2) (fun _ => le_top) hcov f hcompat
  exact ⟨global_iso_of_top S e⟩

private lemma torsor_iso_from_cocycle (F₀ : S.obj ⊤) (T : AutTorsor S F₀)
    (c : CechCocycle S F₀) (B : { B : S.obj ⊤ // IsTwist S F₀ B })
    (t : ∀ i : c.ι, T.sec (c.U i))
    (ht : ∀ i j : c.ι,
      T.act (c.g i j) (T.res (inf_le_right : c.U i ⊓ c.U j ≤ c.U j) (t j)) =
        T.res (inf_le_left : c.U i ⊓ c.U j ≤ c.U i) (t i))
    (ψ : ∀ i : c.ι, (S.res (le_top : c.U i ≤ ⊤)).obj F₀ ≅ (S.res (le_top : c.U i ≤ ⊤)).obj B.1)
    (hψ : ∀ i j : c.ι, resGlobalIso S (inf_le_left : c.U i ⊓ c.U j ≤ c.U i) (ψ i) =
      (c.g i j).trans (resGlobalIso S (inf_le_right : c.U i ⊓ c.U j ≤ c.U j) (ψ j))) :
    Nonempty (TorsorIso (isomTorsor S F₀ B) T) := by
  let diffIso : ∀ {V : Opens X},
      ((S.res (le_top : V ≤ ⊤)).obj F₀ ≅ (S.res (le_top : V ≤ ⊤)).obj B.1) →
      (i : c.ι) → AutGroup S F₀ (V ⊓ c.U i) :=
    fun α i => (resGlobalIso S inf_le_left α).trans (resGlobalIso S inf_le_right (ψ i)).symm
  have hdiff_res : ∀ {V W : Opens X} (h : W ≤ V)
      (α : (S.res (le_top : V ≤ ⊤)).obj F₀ ≅ (S.res (le_top : V ≤ ⊤)).obj B.1) (i : c.ι),
      autRes S F₀ (le_inf (inf_le_left.trans h) inf_le_right : W ⊓ c.U i ≤ V ⊓ c.U i) (diffIso α i) =
        diffIso (resGlobalIso S h α) i := by
    intro V W h α i
    dsimp only [diffIso]
    change resGlobalIso S _ ((resGlobalIso S inf_le_left α).trans (resGlobalIso S inf_le_right (ψ i)).symm) = _
    rw [resGlobalIso_trans, resGlobalIso_symm, resGlobalIso_comp, resGlobalIso_comp, resGlobalIso_comp]
  have hdiff_mul : ∀ {V : Opens X} (g : AutGroup S F₀ V)
      (α : (S.res (le_top : V ≤ ⊤)).obj F₀ ≅ (S.res (le_top : V ≤ ⊤)).obj B.1) (i : c.ι),
      autRes S F₀ (inf_le_left : V ⊓ c.U i ≤ V) g * diffIso α i = diffIso (g.trans α) i := by
    intro V g α i
    apply Iso.ext
    change (resGlobalIso S inf_le_left g).hom ≫
        ((resGlobalIso S inf_le_left α).hom ≫ (resGlobalIso S inf_le_right (ψ i)).inv) =
      (resGlobalIso S inf_le_left (g.trans α)).hom ≫ (resGlobalIso S inf_le_right (ψ i)).inv
    rw [resGlobalIso_aut_trans, Iso.trans_hom]
    exact (Category.assoc _ _ _).symm
  have hto : ∀ (V : Opens X) (α : (S.res (le_top : V ≤ ⊤)).obj F₀ ≅ (S.res (le_top : V ≤ ⊤)).obj B.1),
      ∃! s : T.sec V, ∀ i : c.ι,
        T.res (inf_le_left : V ⊓ c.U i ≤ V) s =
          T.act (diffIso α i) (T.res (inf_le_right : V ⊓ c.U i ≤ c.U i) (t i)) := by
    intro V α
    have hcov : ⨆ i : c.ι, V ⊓ c.U i = V := by rw [← inf_iSup_eq, c.cov, inf_top_eq]
    refine T.glue (fun i => V ⊓ c.U i) (fun _ => inf_le_left) hcov _ ?_
    intro i j
    let W := (V ⊓ c.U i) ⊓ (V ⊓ c.U j)
    have hL : W ≤ V ⊓ c.U i := inf_le_left
    have hR : W ≤ V ⊓ c.U j := inf_le_right
    have hV : W ≤ V := hL.trans inf_le_left
    have hij : W ≤ c.U i ⊓ c.U j := le_inf (hL.trans inf_le_right) (hR.trans inf_le_right)
    rw [T.res_act, T.res_act, T.res_comp, T.res_comp]
    have hti := congrArg (T.res hij) (ht i j)
    rw [T.res_act, T.res_comp, T.res_comp] at hti
    rw [← hti, ← T.mul_act]
    congr 1
    have hψij := congrArg (resGlobalIso S hij) (hψ i j)
    rw [resGlobalIso_comp, resGlobalIso_aut_trans, resGlobalIso_comp] at hψij
    apply Iso.ext
    change (resGlobalIso S hL (diffIso α i)).hom ≫ (resGlobalIso S hij (c.g i j)).hom =
      (resGlobalIso S hR (diffIso α j)).hom
    dsimp only [diffIso]
    rw [resGlobalIso_trans, resGlobalIso_trans, resGlobalIso_symm, resGlobalIso_symm,
      resGlobalIso_comp, resGlobalIso_comp, resGlobalIso_comp, resGlobalIso_comp]
    have hi_inv : (resGlobalIso S (hL.trans inf_le_right) (ψ i)).inv =
        (resGlobalIso S (hR.trans inf_le_right) (ψ j)).inv ≫ (resGlobalIso S hij (c.g i j)).inv := by
      simpa only [Iso.trans_inv] using congrArg Iso.inv hψij
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [hi_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let toF : ∀ V : Opens X, ((S.res (le_top : V ≤ ⊤)).obj F₀ ≅ (S.res (le_top : V ≤ ⊤)).obj B.1) → T.sec V :=
    fun V α => (hto V α).choose
  have hto_spec : ∀ V α i,
      T.res (inf_le_left : V ⊓ c.U i ≤ V) (toF V α) =
        T.act (diffIso α i) (T.res (inf_le_right : V ⊓ c.U i ≤ c.U i) (t i)) :=
    fun V α i => (hto V α).choose_spec.1 i
  have hst : ∀ (V : Opens X) (s : T.sec V) (i : c.ι),
      ∃! g : AutGroup S F₀ (V ⊓ c.U i),
        T.act g (T.res (inf_le_right : V ⊓ c.U i ≤ c.U i) (t i)) =
          T.res (inf_le_left : V ⊓ c.U i ≤ V) s :=
    fun V s i => T.simply_transitive (T.res inf_le_right (t i)) (T.res inf_le_left s)
  let gOf : ∀ (V : Opens X), T.sec V → ∀ i : c.ι, AutGroup S F₀ (V ⊓ c.U i) :=
    fun V s i => (hst V s i).choose
  have hgOf_spec : ∀ (V : Opens X) (s : T.sec V) (i : c.ι),
      T.act (gOf V s i) (T.res (inf_le_right : V ⊓ c.U i ≤ c.U i) (t i)) =
        T.res (inf_le_left : V ⊓ c.U i ≤ V) s :=
    fun V s i => (hst V s i).choose_spec.1
  have hgOf_uniq : ∀ (V : Opens X) (s : T.sec V) (i : c.ι) (g : AutGroup S F₀ (V ⊓ c.U i)),
      T.act g (T.res (inf_le_right : V ⊓ c.U i ≤ c.U i) (t i)) =
        T.res (inf_le_left : V ⊓ c.U i ≤ V) s → g = gOf V s i :=
    fun V s i g hg => (hst V s i).choose_spec.2 g hg
  have hinv : ∀ (V : Opens X) (s : T.sec V),
      ∃! α : (S.res (le_top : V ≤ ⊤)).obj F₀ ≅ (S.res (le_top : V ≤ ⊤)).obj B.1,
        ∀ i : c.ι,
          resGlobalIso S (inf_le_left : V ⊓ c.U i ≤ V) α =
            (gOf V s i).trans (resGlobalIso S (inf_le_right : V ⊓ c.U i ≤ c.U i) (ψ i)) := by
    intro V s
    have hcov : ⨆ i : c.ι, V ⊓ c.U i = V := by rw [← inf_iSup_eq, c.cov, inf_top_eq]
    refine iso_glue S (fun i => V ⊓ c.U i) (fun _ => inf_le_left) hcov
      (fun i => (gOf V s i).trans (resGlobalIso S inf_le_right (ψ i))) ?_
    intro i j
    let W := (V ⊓ c.U i) ⊓ (V ⊓ c.U j)
    have hL : W ≤ V ⊓ c.U i := inf_le_left
    have hR : W ≤ V ⊓ c.U j := inf_le_right
    have hij : W ≤ c.U i ⊓ c.U j := le_inf (hL.trans inf_le_right) (hR.trans inf_le_right)
    rw [resGlobalIso_aut_trans, resGlobalIso_aut_trans, resGlobalIso_comp, resGlobalIso_comp]
    have hψij := congrArg (resGlobalIso S hij) (hψ i j)
    rw [resGlobalIso_comp, resGlobalIso_aut_trans, resGlobalIso_comp] at hψij
    rw [hψij]
    have hu := (T.simply_transitive (T.res (hR.trans inf_le_right) (t j))
      (T.res (hL.trans inf_le_left) s)).choose_spec.2
    have hge : autRes S F₀ hL (gOf V s i) * autRes S F₀ hij (c.g i j) =
        autRes S F₀ hR (gOf V s j) := by
      apply (hu _ ?_).trans (hu _ ?_).symm
      · rw [T.mul_act]
        have hg := congrArg (T.res hij) (ht i j)
        have hi := congrArg (T.res hL) (hgOf_spec V s i)
        rw [T.res_act, T.res_comp, T.res_comp] at hg
        rw [T.res_act, T.res_comp, T.res_comp] at hi
        rw [hg, hi]
      · have hj := congrArg (T.res hR) (hgOf_spec V s j)
        rw [T.res_act, T.res_comp, T.res_comp] at hj
        exact hj
    have hge_hom := congrArg Iso.hom hge
    apply Iso.ext
    change (autRes S F₀ hL (gOf V s i)).hom ≫ ((autRes S F₀ hij (c.g i j)).hom ≫ (resGlobalIso S (hR.trans inf_le_right) (ψ j)).hom) =
      (autRes S F₀ hR (gOf V s j)).hom ≫ (resGlobalIso S (hR.trans inf_le_right) (ψ j)).hom
    rw [← Category.assoc]
    exact congrArg (fun m => m ≫ (resGlobalIso S (hR.trans inf_le_right) (ψ j)).hom) hge_hom
  let invF : ∀ V : Opens X, T.sec V → ((S.res (le_top : V ≤ ⊤)).obj F₀ ≅ (S.res (le_top : V ≤ ⊤)).obj B.1) :=
    fun V s => (hinv V s).choose
  have hinv_spec : ∀ V s i,
      resGlobalIso S (inf_le_left : V ⊓ c.U i ≤ V) (invF V s) =
        (gOf V s i).trans (resGlobalIso S (inf_le_right : V ⊓ c.U i ≤ c.U i) (ψ i)) :=
    fun V s i => (hinv V s).choose_spec.1 i
  exact ⟨{
    toFun := fun V α => toF V α
    invFun := fun V s => invF V s
    left_inv := fun V α => by
      apply ((hinv V (toF V α)).choose_spec.2 α ?_).symm
      intro i
      have hg : diffIso α i = gOf V (toF V α) i :=
        hgOf_uniq V (toF V α) i (diffIso α i) (hto_spec V α i).symm
      rw [← hg]; dsimp only [diffIso]
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    right_inv := fun V s => by
      apply ((hto V (invF V s)).choose_spec.2 s ?_).symm
      intro i
      have hd : diffIso (invF V s) i = gOf V s i := by
        dsimp only [diffIso]
        rw [hinv_spec V s i]
        apply Iso.ext
        change ((gOf V s i).hom ≫ (resGlobalIso S inf_le_right (ψ i)).hom) ≫ (resGlobalIso S inf_le_right (ψ i)).inv = (gOf V s i).hom
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rw [hd, hgOf_spec V s i]
    map_res := fun {V W} h α => by
      have hα : resGlobalIso S h α = (isomTorsor S F₀ B).res h α := rfl
      apply ((hto W (resGlobalIso S h α)).choose_spec.2 (T.res h (toF V α)) ?_).symm
      intro i
      have hsp := congrArg (T.res (le_inf (inf_le_left.trans h) inf_le_right : W ⊓ c.U i ≤ V ⊓ c.U i)) (hto_spec V α i)
      rw [T.res_comp, T.res_act, T.res_comp] at hsp
      rw [T.res_comp, hsp, hdiff_res h α i]
    map_act := fun {V} g α => by
      apply ((hto V (g.trans α)).choose_spec.2 (T.act g (toF V α)) ?_).symm
      intro i
      rw [T.res_act, hto_spec V α i, ← T.mul_act, hdiff_mul g α i] }⟩

end Helpers

end OMA_mo_509876_proof

theorem OMA.solution : type_of% @OMA.S_mo_509876.main := by
  intro X _ S F₀
  let r := OMA_mo_509876_proof.cechSetoid S F₀
  let twistToTorsor : { B : S.obj ⊤ // IsTwist S F₀ B } → AutTorsor S F₀ :=
    OMA_mo_509876_proof.isomTorsor S F₀
  let t2c : AutTorsor S F₀ → CechCocycle S F₀ := OMA_mo_509876_proof.torsorToCocycle S F₀
  let c2b : CechCocycle S F₀ → { B : S.obj ⊤ // IsTwist S F₀ B } :=
    fun c => (OMA_mo_509876_proof.cocycle_glue_twist S F₀ c).choose
  have hc2b_spec : ∀ c : CechCocycle S F₀,
      ∃ ψ : ∀ i : c.ι, (S.res (le_top : c.U i ≤ ⊤)).obj F₀ ≅ (S.res (le_top : c.U i ≤ ⊤)).obj (c2b c).1,
        ∀ i j,
          resGlobalIso S (inf_le_left : c.U i ⊓ c.U j ≤ c.U i) (ψ i) =
          (c.g i j).trans (resGlobalIso S (inf_le_right : c.U i ⊓ c.U j ≤ c.U j) (ψ j)) :=
    fun c => (OMA_mo_509876_proof.cocycle_glue_twist S F₀ c).choose_spec
  have htw_eq : ∀ {B₁ B₂ : { B : S.obj ⊤ // IsTwist S F₀ B }},
      Nonempty (B₁.1 ≅ B₂.1) → Nonempty (TorsorIso (twistToTorsor B₁) (twistToTorsor B₂)) := by
    rintro B₁ B₂ ⟨e⟩
    exact ⟨{
      toFun := fun U α => α.trans ((S.res (le_top : U ≤ ⊤)).mapIso e)
      invFun := fun U β => β.trans ((S.res (le_top : U ≤ ⊤)).mapIso e.symm)
      left_inv := fun U α => by
        apply Iso.ext
        change (α.hom ≫ (S.res (le_top : U ≤ ⊤)).map e.hom) ≫ (S.res (le_top : U ≤ ⊤)).map e.inv = α.hom
        rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]
      right_inv := fun U β => by
        apply Iso.ext
        change (β.hom ≫ (S.res (le_top : U ≤ ⊤)).map e.inv) ≫ (S.res (le_top : U ≤ ⊤)).map e.hom = β.hom
        rw [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
      map_res := fun {U V} h α => by
        apply Iso.ext
        change (eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h F₀).symm ≫
            (S.res h).map α.hom ≫
            eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h B₁.1)) ≫ (S.res (le_top : V ≤ ⊤)).map e.hom =
          eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h F₀).symm ≫
            (S.res h).map (α.hom ≫ (S.res (le_top : U ≤ ⊤)).map e.hom) ≫
            eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h B₂.1)
        simp only [Functor.map_comp, Category.assoc]
        congr 2
        have hrc := OMA_mo_509876_proof.res_comp_hom S (le_top : U ≤ ⊤) h e.hom
        exact (congrArg (fun k => eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h B₁.1) ≫ k) hrc).symm |> fun q => by
          simpa only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using q
      map_act := fun g α => by apply Iso.ext; exact Category.assoc g.hom α.hom _ }⟩
  have hto_eq : ∀ {T₁ T₂ : AutTorsor S F₀},
      Nonempty (TorsorIso T₁ T₂) → CechCohomologous (t2c T₁) (t2c T₂) := by
    rintro T₁ T₂ ⟨e⟩
    obtain ⟨t₁, ht₁⟩ := OMA_mo_509876_proof.torsorToCocycle_triv S F₀ T₁
    obtain ⟨t₂, ht₂⟩ := OMA_mo_509876_proof.torsorToCocycle_triv S F₀ T₂
    refine OMA_mo_509876_proof.torsor_cohomologous_gen S F₀ T₂ (t2c T₁) (t2c T₂)
      (fun i => e.toFun _ (t₁ i)) ?_ t₂ ht₂
    intro i j
    rw [← e.map_res, ← e.map_act, ht₁ i j, e.map_res]
  have hc_to_tw : ∀ {c₁ c₂ : CechCocycle S F₀},
      CechCohomologous c₁ c₂ → Nonempty ((c2b c₁).1 ≅ (c2b c₂).1) := by
    intro c₁ c₂ hcoh
    obtain ⟨ψ₁, hψ₁⟩ := hc2b_spec c₁
    obtain ⟨ψ₂, hψ₂⟩ := hc2b_spec c₂
    exact OMA_mo_509876_proof.twists_iso_of_cohomologous S F₀ ψ₁ hψ₁ ψ₂ hψ₂ hcoh
  let tw2t : Quotient (TwistSetoid S F₀) → Quotient (TorsorSetoid S F₀) :=
    @Quotient.map _ _ (TwistSetoid S F₀) (TorsorSetoid S F₀) twistToTorsor (fun _ _ h => htw_eq h)
  let t2h : Quotient (TorsorSetoid S F₀) → Quotient r :=
    @Quotient.map _ _ (TorsorSetoid S F₀) r t2c (fun _ _ h => hto_eq h)
  let h2tw : Quotient r → Quotient (TwistSetoid S F₀) :=
    @Quotient.map _ _ r (TwistSetoid S F₀) c2b (fun _ _ h => hc_to_tw h)
  have htw_rt : ∀ q : Quotient (TwistSetoid S F₀), h2tw (t2h (tw2t q)) = q := by
    intro q
    induction q using Quotient.inductionOn with | h B =>
    apply Quotient.sound
    set c := t2c (twistToTorsor B)
    obtain ⟨ψ, hψ⟩ := hc2b_spec c
    obtain ⟨t, ht⟩ := OMA_mo_509876_proof.torsorToCocycle_triv S F₀ (twistToTorsor B)
    let t' : ∀ i : c.ι, (S.res (le_top : c.U i ≤ ⊤)).obj F₀ ≅ (S.res (le_top : c.U i ≤ ⊤)).obj B.1 := t
    let f : ∀ i : c.ι, (S.res (le_top : c.U i ≤ ⊤)).obj (c2b c).1 ≅ (S.res (le_top : c.U i ≤ ⊤)).obj B.1 :=
      fun i => (ψ i).symm.trans (t' i)
    obtain ⟨e, _, _⟩ := OMA_mo_509876_proof.iso_glue S c.U (fun _ => le_top) c.cov f (by
      intro i j
      dsimp only [f]
      rw [OMA_mo_509876_proof.resGlobalIso_trans, OMA_mo_509876_proof.resGlobalIso_trans,
        OMA_mo_509876_proof.resGlobalIso_symm, OMA_mo_509876_proof.resGlobalIso_symm]
      have hti : (c.g i j).trans (resGlobalIso S inf_le_right (t' j)) = resGlobalIso S inf_le_left (t' i) := ht i j
      rw [hψ i j, ← hti]
      apply Iso.ext
      have hg_id : (c.g i j).inv ≫ (c.g i j).hom = 𝟙 _ := (c.g i j).inv_hom_id
      change ((resGlobalIso S inf_le_right (ψ j)).inv ≫ (c.g i j).inv) ≫ ((c.g i j).hom ≫ (resGlobalIso S inf_le_right (t' j)).hom) =
        (resGlobalIso S inf_le_right (ψ j)).inv ≫ (resGlobalIso S inf_le_right (t' j)).hom
      rw [Category.assoc, ← Category.assoc (c.g i j).inv, hg_id, Category.id_comp])
    exact ⟨OMA_mo_509876_proof.global_iso_of_top S e⟩
  have ht_rt : ∀ q : Quotient (TorsorSetoid S F₀), tw2t (h2tw (t2h q)) = q := by
    intro q
    induction q using Quotient.inductionOn with | h T =>
    apply Quotient.sound
    set c := t2c T
    obtain ⟨ψ, hψ⟩ := hc2b_spec c
    obtain ⟨t, ht⟩ := OMA_mo_509876_proof.torsorToCocycle_triv S F₀ T
    exact OMA_mo_509876_proof.torsor_iso_from_cocycle S F₀ T c (c2b c) t ht ψ hψ
  have hh_rt : ∀ q : Quotient r, t2h (tw2t (h2tw q)) = q := by
    intro q
    induction q using Quotient.inductionOn with | h c =>
    apply Quotient.sound
    obtain ⟨ψ, hψ⟩ := hc2b_spec c
    obtain ⟨t, ht⟩ := OMA_mo_509876_proof.torsorToCocycle_triv S F₀ (twistToTorsor (c2b c))
    exact OMA_mo_509876_proof.torsor_cohomologous_gen S F₀ (twistToTorsor (c2b c))
      (t2c (twistToTorsor (c2b c))) c t ht ψ (fun i j => (hψ i j).symm)
  let e₁ : Quotient (TwistSetoid S F₀) ≃ Quotient (TorsorSetoid S F₀) :=
    { toFun := tw2t
      invFun := fun q => h2tw (t2h q)
      left_inv := htw_rt
      right_inv := ht_rt }
  let e₂ : Quotient (TorsorSetoid S F₀) ≃ Quotient r :=
    { toFun := t2h
      invFun := fun q => tw2t (h2tw q)
      left_inv := ht_rt
      right_inv := hh_rt }
  refine ⟨r, fun _ _ => Iff.rfl, e₁, e₂, ?_, ?_⟩
  · intro B
    exact ⟨twistToTorsor B, ⟨fun _ => Equiv.refl _, fun _ _ _ => rfl, fun _ _ => rfl⟩, rfl⟩
  · intro c B
    constructor
    · intro heq
      have hb : Quotient.mk (TwistSetoid S F₀) B = Quotient.mk (TwistSetoid S F₀) (c2b c) := by
        calc Quotient.mk (TwistSetoid S F₀) B
            = e₁.symm (e₂.symm (e₂ (e₁ (Quotient.mk (TwistSetoid S F₀) B)))) := by rw [e₂.symm_apply_apply, e₁.symm_apply_apply]
          _ = e₁.symm (e₂.symm (Quotient.mk r c)) := by rw [heq]
          _ = Quotient.mk (TwistSetoid S F₀) (c2b c) := by
                change h2tw (t2h (tw2t (h2tw (Quotient.mk r c)))) = _
                rw [htw_rt]; rfl
      obtain ⟨iso⟩ := Quotient.exact hb
      obtain ⟨ψ, hψ⟩ := hc2b_spec c
      refine ⟨fun i => (ψ i).trans ((S.res (le_top : c.U i ≤ ⊤)).mapIso iso.symm), fun i j => ?_⟩
      have hcomm : ∀ {U V : Opens X} (h : V ≤ U)
          (e : (S.res (le_top : U ≤ ⊤)).obj F₀ ≅ (S.res (le_top : U ≤ ⊤)).obj (c2b c).1),
          resGlobalIso S h (e.trans ((S.res (le_top : U ≤ ⊤)).mapIso iso.symm)) =
          (resGlobalIso S h e).trans ((S.res (le_top : V ≤ ⊤)).mapIso iso.symm) := by
        intro U V h e; apply Iso.ext
        rw [OMA_mo_509876_proof.resGlobalIso_hom]
        change _ = (resGlobalIso S h e).hom ≫ (S.res (le_top : V ≤ ⊤)).map iso.inv
        rw [OMA_mo_509876_proof.resGlobalIso_hom]
        simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
        congr 2
        exact (congrArg (fun k => eqToHom (S.res_comp_obj (le_top : U ≤ ⊤) h (c2b c).1) ≫ k)
          (OMA_mo_509876_proof.res_comp_hom S (le_top : U ≤ ⊤) h iso.inv)).symm |> fun q => by
          simpa only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using q.symm
      rw [hcomm, hcomm, hψ i j]
      apply Iso.ext; exact Category.assoc _ _ _
    · rintro ⟨ψ, hψ⟩
      apply Quotient.sound
      obtain ⟨t, ht⟩ := OMA_mo_509876_proof.torsorToCocycle_triv S F₀ (twistToTorsor B)
      exact OMA_mo_509876_proof.torsor_cohomologous_gen S F₀ (twistToTorsor B)
        (t2c (twistToTorsor B)) c t ht ψ (fun i j => (hψ i j).symm)
