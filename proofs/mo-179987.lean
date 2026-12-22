import OMAStatements.S_mo_179987
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.CategoryTheory.Adjunction.Unique

namespace OMA.P_mo_179987

open CategoryTheory Category Limits Preadditive Pretriangulated Triangulated ZeroObject
open OMA.S_mo_179987

universe u v

/-! ### General helper lemmas for pretriangulated categories and t-structures -/

@[simp] private lemma prodTri_comp_fst {C D : Type u} [Category.{v} C] [Category.{v} D]
    {X Y Z : ProdTri C D} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).1 = f.1 ≫ g.1 := rfl
@[simp] private lemma prodTri_comp_snd {C D : Type u} [Category.{v} C] [Category.{v} D]
    {X Y Z : ProdTri C D} (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).2 = f.2 ≫ g.2 := rfl

@[simp] private lemma prodTri_shift_obj_fst {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasShift C ℤ] [HasShift D ℤ] (n : ℤ) (X : ProdTri C D) :
    ((shiftFunctor (ProdTri C D) n).obj X).fst = (shiftFunctor C n).obj X.fst := rfl
@[simp] private lemma prodTri_shift_obj_snd {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasShift C ℤ] [HasShift D ℤ] (n : ℤ) (X : ProdTri C D) :
    ((shiftFunctor (ProdTri C D) n).obj X).snd = (shiftFunctor D n).obj X.snd := rfl
@[simp] private lemma prodTri_shift_map_fst {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasShift C ℤ] [HasShift D ℤ] (n : ℤ) {X Y : ProdTri C D} (f : X ⟶ Y) :
    ((shiftFunctor (ProdTri C D) n).map f).1 = (shiftFunctor C n).map f.1 := rfl
@[simp] private lemma prodTri_shift_map_snd {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasShift C ℤ] [HasShift D ℤ] (n : ℤ) {X Y : ProdTri C D} (f : X ⟶ Y) :
    ((shiftFunctor (ProdTri C D) n).map f).2 = (shiftFunctor D n).map f.2 := rfl
@[simp] private lemma prodTri_shiftZero_hom_fst {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasShift C ℤ] [HasShift D ℤ] (X : ProdTri C D) :
    ((shiftFunctorZero (ProdTri C D) ℤ).hom.app X).1 = (shiftFunctorZero C ℤ).hom.app X.fst := rfl
@[simp] private lemma prodTri_shiftZero_hom_snd {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasShift C ℤ] [HasShift D ℤ] (X : ProdTri C D) :
    ((shiftFunctorZero (ProdTri C D) ℤ).hom.app X).2 = (shiftFunctorZero D ℤ).hom.app X.snd := rfl
@[simp] private lemma prodTri_shiftZero_inv_fst {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasShift C ℤ] [HasShift D ℤ] (X : ProdTri C D) :
    ((shiftFunctorZero (ProdTri C D) ℤ).inv.app X).1 = (shiftFunctorZero C ℤ).inv.app X.fst := rfl
@[simp] private lemma prodTri_shiftZero_inv_snd {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasShift C ℤ] [HasShift D ℤ] (X : ProdTri C D) :
    ((shiftFunctorZero (ProdTri C D) ℤ).inv.app X).2 = (shiftFunctorZero D ℤ).inv.app X.snd := rfl
@[simp] private lemma prodTri_shiftAdd'_hom_fst {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasShift C ℤ] [HasShift D ℤ] (a b c : ℤ) (h : a + b = c) (X : ProdTri C D) :
    ((shiftFunctorAdd' (ProdTri C D) a b c h).hom.app X).1 = (shiftFunctorAdd' C a b c h).hom.app X.fst := by
  subst h; simp [shiftFunctorAdd']; rfl
@[simp] private lemma prodTri_shiftAdd'_hom_snd {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasShift C ℤ] [HasShift D ℤ] (a b c : ℤ) (h : a + b = c) (X : ProdTri C D) :
    ((shiftFunctorAdd' (ProdTri C D) a b c h).hom.app X).2 = (shiftFunctorAdd' D a b c h).hom.app X.snd := by
  subst h; simp [shiftFunctorAdd']; rfl
@[simp] private lemma prodTri_shiftAdd'_inv_fst {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasShift C ℤ] [HasShift D ℤ] (a b c : ℤ) (h : a + b = c) (X : ProdTri C D) :
    ((shiftFunctorAdd' (ProdTri C D) a b c h).inv.app X).1 = (shiftFunctorAdd' C a b c h).inv.app X.fst := by
  subst h; simp [shiftFunctorAdd']; rfl
@[simp] private lemma prodTri_shiftAdd'_inv_snd {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasShift C ℤ] [HasShift D ℤ] (a b c : ℤ) (h : a + b = c) (X : ProdTri C D) :
    ((shiftFunctorAdd' (ProdTri C D) a b c h).inv.app X).2 = (shiftFunctorAdd' D a b c h).inv.app X.snd := by
  subst h; simp [shiftFunctorAdd']; rfl

section GeneralHelpers

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

private lemma tStructure_ext {t₁ t₂ : TStructure C}
    (hle : ∀ n X, t₁.le n X ↔ t₂.le n X)
    (hge : ∀ n X, t₁.ge n X ↔ t₂.ge n X) : t₁ = t₂ := by
  have h1 : t₁.le = t₂.le := funext fun n => by ext X; exact hle n X
  have h2 : t₁.ge = t₂.ge := funext fun n => by ext X; exact hge n X
  cases t₁; cases t₂
  dsimp only at h1 h2
  subst h1; subst h2; rfl

/-- If `T = (X ⟶ Y ⟶ Z ⟶ X⟦1⟧)` is distinguished and `Z` is zero, then `X ⟶ Y` is an iso. -/
private lemma isIso₁_of_isZero₃ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (hZ : IsZero Z) : IsIso f := by
  have hc : contractibleTriangle Y ∈ distTriang C := contractible_distinguished Y
  have hcomm : (Triangle.mk f g h).mor₂ ≫ (0 : Z ⟶ (0 : C)) =
      (𝟙 Y) ≫ (contractibleTriangle Y).mor₂ := by
    apply (isZero_zero C).eq_of_tgt
  have hrot1 : (Triangle.mk f g h).rotate ∈ distTriang C :=
    (rotate_distinguished_triangle _).mp hT
  have hrot2 : (contractibleTriangle Y).rotate ∈ distTriang C :=
    (rotate_distinguished_triangle _).mp hc
  have hsq : (Triangle.mk f g h).rotate.mor₁ ≫ (0 : Z ⟶ (0 : C)) =
      (𝟙 Y) ≫ (contractibleTriangle Y).rotate.mor₁ := hcomm
  obtain ⟨c, hc1, hc2⟩ := complete_distinguished_triangle_morphism _ _ hrot1 hrot2 (𝟙 Y) 0 hsq
  have hφ_iso : IsIso c := by
    let φ : (Triangle.mk f g h).rotate ⟶ (contractibleTriangle Y).rotate :=
      { hom₁ := 𝟙 Y, hom₂ := 0, hom₃ := c, comm₁ := hsq, comm₂ := hc1, comm₃ := hc2 }
    have h1iso : IsIso φ.hom₁ := inferInstanceAs (IsIso (𝟙 Y))
    have h0iso : IsIso φ.hom₂ :=
      ⟨0, hZ.eq_of_src _ _, (isZero_zero C).eq_of_src _ _⟩
    exact @isIso₃_of_isIso₁₂ _ _ _ _ _ _ _ _ _ φ hrot1 hrot2 h1iso h0iso
  let c' : X⟦(1 : ℤ)⟧ ⟶ Y⟦(1 : ℤ)⟧ := c
  have hfc : f⟦(1 : ℤ)⟧' = c' := by
    have hneg : -f⟦(1 : ℤ)⟧' = -c' := by
      have hc2' : (-f⟦(1 : ℤ)⟧') ≫ (shiftFunctor C (1 : ℤ)).map (𝟙 Y) =
          c' ≫ (-(shiftFunctor C (1 : ℤ)).map (𝟙 Y)) := hc2
      rw [(shiftFunctor C (1 : ℤ)).map_id, comp_id, comp_neg, comp_id] at hc2'
      exact hc2'
    exact neg_injective hneg
  have hf1 : IsIso (f⟦(1 : ℤ)⟧') := hfc ▸ hφ_iso
  exact isIso_of_reflects_iso f (shiftFunctor C (1 : ℤ))

/-- If `T = (X ⟶ Y ⟶ Z ⟶ X⟦1⟧)` is distinguished and `X` is zero, then `Y ⟶ Z` is an iso. -/
private lemma isIso₂_of_isZero₁ {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (hX : IsZero X) : IsIso g := by
  have hrot : (Triangle.mk f g h).rotate ∈ distTriang C :=
    (rotate_distinguished_triangle _).mp hT
  have hX1 : IsZero (X⟦(1 : ℤ)⟧) := (shiftFunctor C (1 : ℤ)).map_isZero hX
  exact isIso₁_of_isZero₃ hrot hX1

/-- If two distinguished triangles have isomorphic second and third vertices compatibly with `mor₂`,
then their first vertices are isomorphic. -/
private lemma iso₁_of_dist_mor₂ {T₁ T₂ : Triangle C}
    (h₁ : T₁ ∈ distTriang C) (h₂ : T₂ ∈ distTriang C)
    (e₂ : T₁.obj₂ ≅ T₂.obj₂) (e₃ : T₁.obj₃ ≅ T₂.obj₃)
    (hcomm : T₁.mor₂ ≫ e₃.hom = e₂.hom ≫ T₂.mor₂) :
    Nonempty (T₁.obj₁ ≅ T₂.obj₁) := by
  have hr₁ : T₁.rotate ∈ distTriang C := (rotate_distinguished_triangle _).mp h₁
  have hr₂ : T₂.rotate ∈ distTriang C := (rotate_distinguished_triangle _).mp h₂
  obtain ⟨c, hc1, hc2⟩ :=
    complete_distinguished_triangle_morphism _ _ hr₁ hr₂ e₂.hom e₃.hom hcomm
  let φ : T₁.rotate ⟶ T₂.rotate :=
    { hom₁ := e₂.hom, hom₂ := e₃.hom, hom₃ := c, comm₁ := hcomm, comm₂ := hc1, comm₃ := hc2 }
  have h1iso : IsIso φ.hom₁ := inferInstanceAs (IsIso e₂.hom)
  have h2iso : IsIso φ.hom₂ := inferInstanceAs (IsIso e₃.hom)
  have hc_iso : IsIso c := @isIso₃_of_isIso₁₂ _ _ _ _ _ _ _ _ _ φ hr₁ hr₂ h1iso h2iso
  let e1 : T₁.obj₁⟦(1 : ℤ)⟧ ≅ T₂.obj₁⟦(1 : ℤ)⟧ := @asIso _ _ _ _ c hc_iso
  exact ⟨(shiftEquiv C (1 : ℤ)).unitIso.app T₁.obj₁ ≪≫
    (shiftFunctor C (-1 : ℤ)).mapIso e1 ≪≫
    (shiftEquiv C (1 : ℤ)).unitIso.symm.app T₂.obj₁⟩

/-- Every zero object lies in both `t.le n` and `t.ge n` for every t-structure `t`. -/
private lemma zero_mem_le (t : TStructure C) (n : ℤ) (Z : C) (hZ : IsZero Z) : t.le n Z := by
  obtain ⟨X, Y, hX, hY, f, g, h, mem⟩ := t.exists_triangle Z n (n + 1) rfl
  have hY0 : IsZero Y := by
    rw [IsZero.iff_id_eq_zero]
    have hcomp : g ≫ 𝟙 Y = 0 := by rw [hZ.eq_of_src g 0, zero_comp]
    have hcomp2 : (Triangle.mk f g h).mor₂ ≫ 𝟙 Y = 0 := hcomp
    obtain ⟨u, hu⟩ := Triangle.yoneda_exact₃ _ mem (𝟙 Y) hcomp2
    have hu0 : u = 0 := by
      have : t.IsLE ((shiftFunctor C (1 : ℤ)).obj (Triangle.mk f g h).obj₁) (n - 1) := ⟨t.le_shift n 1 (n - 1) (by omega) X hX⟩
      have : t.IsGE Y (n + 1) := ⟨hY⟩
      exact t.zero u (n - 1) (n + 1) (by omega)
    rw [hu, hu0, comp_zero]; rfl
  have hf : IsIso f := isIso₁_of_isZero₃ mem hY0
  exact (t.le n).prop_of_iso (@asIso _ _ _ _ f hf) hX

private lemma zero_mem_ge (t : TStructure C) (n : ℤ) (Z : C) (hZ : IsZero Z) : t.ge n Z := by
  obtain ⟨X, Y, hX, hY, f, g, h, mem⟩ := t.exists_triangle Z (n - 1) n (by omega)
  have hX0 : IsZero X := by
    rw [IsZero.iff_id_eq_zero]
    have hcomp : 𝟙 X ≫ f = 0 := by rw [hZ.eq_of_tgt f 0, comp_zero]
    have hrot : (Triangle.mk f g h).invRotate ∈ distTriang C :=
      inv_rot_of_distTriang _ mem
    have hcomp2 : 𝟙 X ≫ (Triangle.mk f g h).invRotate.mor₂ = 0 := hcomp
    obtain ⟨u, hu⟩ := Triangle.coyoneda_exact₂ _ hrot (𝟙 X) hcomp2
    have hu0 : u = 0 := by
      have : t.IsLE X (n - 1) := ⟨hX⟩
      have : t.IsGE (Triangle.mk f g h).invRotate.obj₁ (n + 1) := ⟨t.ge_shift n (-1) (n + 1) (by omega) Y hY⟩
      exact t.zero u (n - 1) (n + 1) (by omega)
    rw [hu, hu0, zero_comp]; rfl
  have hg : IsIso g := isIso₂_of_isZero₁ mem hX0
  exact (t.ge n).prop_of_iso (@asIso _ _ _ _ g hg).symm hY

/-- Shifting a t-structure by `k : ℤ`. -/
private def shiftTStructure (t : TStructure C) (k : ℤ) : TStructure C where
  le n := t.le (n + k)
  ge n := t.ge (n + k)
  le_isClosedUnderIsomorphisms n := t.le_isClosedUnderIsomorphisms (n + k)
  ge_isClosedUnderIsomorphisms n := t.ge_isClosedUnderIsomorphisms (n + k)
  le_shift n a n' h X hX := t.le_shift (n + k) a (n' + k) (by omega) X hX
  ge_shift n a n' h X hX := t.ge_shift (n + k) a (n' + k) (by omega) X hX
  zero' X Y f hX hY := by
    have : t.IsLE X (0 + k) := ⟨hX⟩
    have : t.IsGE Y (1 + k) := ⟨hY⟩
    exact t.zero f (0 + k) (1 + k) (by omega)
  le_zero_le := t.le_monotone (by omega)
  ge_one_le := t.ge_antitone (by omega)
  exists_triangle_zero_one A := t.exists_triangle A (0 + k) (1 + k) (by omega)

private lemma isShiftedTStructure_shift (t : TStructure C) (k : ℤ) :
    IsShiftedTStructure t (shiftTStructure t k) k :=
  ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

end GeneralHelpers

/-! ### Part 1: BBD Theorem 1.4.9 (Recollement Gluing of t-structures) -/

section BBDGluing

variable {D0 D01 D1 : Type u}
  [Category.{v} D0] [Category.{v} D01] [Category.{v} D1]
  [Preadditive D0] [Preadditive D01] [Preadditive D1]
  [HasZeroObject D0] [HasZeroObject D01] [HasZeroObject D1]
  [HasShift D0 ℤ] [HasShift D01 ℤ] [HasShift D1 ℤ]
  [∀ n : ℤ, (shiftFunctor D0 n).Additive]
  [∀ n : ℤ, (shiftFunctor D01 n).Additive]
  [∀ n : ℤ, (shiftFunctor D1 n).Additive]
  [Pretriangulated D0] [Pretriangulated D01] [Pretriangulated D1]

private lemma leftAdjoint_map_zero {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroObject C]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {A B : C} : F.map (0 : A ⟶ B) = 0 := by
  have hF0 : ∀ Z (u v : F.obj 0 ⟶ Z), u = v := fun Z u v =>
    (adj.homEquiv 0 Z).injective ((isZero_zero C).eq_of_src _ _)
  have h0 : (0 : A ⟶ B) = (0 : A ⟶ 0) ≫ (0 : 0 ⟶ B) := by simp
  rw [h0, Functor.map_comp, hF0 _ (F.map (0 : 0 ⟶ B)) 0, comp_zero]

private lemma rightAdjoint_map_zero {C D : Type u} [Category.{v} C] [Category.{v} D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroObject D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {A B : D} : G.map (0 : A ⟶ B) = 0 := by
  have hG0 : ∀ Z (u v : Z ⟶ G.obj 0), u = v := fun Z u v =>
    (adj.homEquiv Z 0).symm.injective ((isZero_zero D).eq_of_tgt _ _)
  have h0 : (0 : A ⟶ B) = (0 : A ⟶ 0) ≫ (0 : 0 ⟶ B) := by simp
  rw [h0, Functor.map_comp, hG0 _ (G.map (0 : A ⟶ 0)) 0, zero_comp]

private lemma recollement_iR_qR_zero (R : Recollement D0 D01 D1) (Y : D1) :
    IsZero (R.iR.obj (R.qR.obj Y)) := by
  rw [IsZero.iff_id_eq_zero]
  let A := R.iR.obj (R.qR.obj Y)
  have hzero_q : (R.adj_qR.homEquiv (R.i.obj A) Y).symm 0 = 0 := by
    rw [Adjunction.homEquiv_counit, leftAdjoint_map_zero R.adj_qR, zero_comp]
  have hzero_i : (R.adj_iR.homEquiv A (R.qR.obj Y)).symm 0 = 0 := by
    rw [Adjunction.homEquiv_counit, leftAdjoint_map_zero R.adj_iR, zero_comp]
  have h1 : (R.adj_iR.homEquiv A (R.qR.obj Y)).symm (𝟙 A) = 0 := by
    apply (R.adj_qR.homEquiv (R.i.obj A) Y).symm.injective
    rw [hzero_q]
    exact (R.qi_zero A).eq_of_src _ _
  exact (R.adj_iR.homEquiv A (R.qR.obj Y)).symm.injective (by rw [h1, hzero_i])

private lemma recollement_zero' (R : Recollement D0 D01 D1)
    (t0 : TStructure D0) (t1 : TStructure D1)
    {X Y : D01} (f : X ⟶ Y)
    (hX1 : t1.le 0 (R.q.obj X)) (hX0 : t0.le 0 (R.iL.obj X))
    (hY1 : t1.ge 1 (R.q.obj Y)) (hY0 : t0.ge 1 (R.iR.obj Y)) : f = 0 := by
  obtain ⟨δ, htri⟩ := R.dist_left X
  have hqf : R.q.map f = 0 := t1.zero' (R.q.map f) hX1 hY1
  have hcomp : R.adj_qL.counit.app X ≫ f = 0 := by
    have hzero : (R.adj_qL.homEquiv (R.q.obj X) Y) 0 = 0 := by
      rw [Adjunction.homEquiv_unit, leftAdjoint_map_zero R.adj_qR, comp_zero]
    apply (R.adj_qL.homEquiv (R.q.obj X) Y).injective
    rw [hzero]
    rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
      R.adj_qL.right_triangle_components, id_comp, hqf]
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ htri f hcomp
  let g' : R.i.obj (R.iL.obj X) ⟶ Y := g
  have hg' : f = R.adj_iL.unit.app X ≫ g' := hg
  have hg0 : g' = 0 := by
    have hzero : (R.adj_iR.homEquiv (R.iL.obj X) Y) 0 = 0 := by
      rw [Adjunction.homEquiv_unit, rightAdjoint_map_zero R.adj_iR, comp_zero]
    apply (R.adj_iR.homEquiv (R.iL.obj X) Y).injective
    rw [hzero]
    exact t0.zero' _ hX0 hY0
  rw [hg', hg0, comp_zero]

private noncomputable def recollementGlue [IsTriangulated D01]
    (R : Recollement D0 D01 D1) (t0 : TStructure D0) (t1 : TStructure D1) :
    TStructure D01 := by
  letI := R.i_commShift
  letI := R.iL_commShift
  letI := R.iR_commShift
  letI := R.q_commShift
  letI := R.qL_commShift
  letI := R.qR_commShift
  letI := R.i_tri
  letI := R.iL_tri
  letI := R.iR_tri
  letI := R.q_tri
  letI := R.qL_tri
  letI := R.qR_tri
  refine
    { le := fun n X => t1.le n (R.q.obj X) ∧ t0.le n (R.iL.obj X)
      ge := fun n X => t1.ge n (R.q.obj X) ∧ t0.ge n (R.iR.obj X)
      le_isClosedUnderIsomorphisms := fun n =>
        { of_iso := fun e h =>
            ⟨(t1.le n).prop_of_iso (R.q.mapIso e) h.1,
             (t0.le n).prop_of_iso (R.iL.mapIso e) h.2⟩ }
      ge_isClosedUnderIsomorphisms := fun n =>
        { of_iso := fun e h =>
            ⟨(t1.ge n).prop_of_iso (R.q.mapIso e) h.1,
             (t0.ge n).prop_of_iso (R.iR.mapIso e) h.2⟩ }
      le_shift := fun n a n' h X hX =>
        ⟨(t1.le n').prop_of_iso ((R.q.commShiftIso a).symm.app X) (t1.le_shift n a n' h _ hX.1),
         (t0.le n').prop_of_iso ((R.iL.commShiftIso a).symm.app X) (t0.le_shift n a n' h _ hX.2)⟩
      ge_shift := fun n a n' h X hX =>
        ⟨(t1.ge n').prop_of_iso ((R.q.commShiftIso a).symm.app X) (t1.ge_shift n a n' h _ hX.1),
         (t0.ge n').prop_of_iso ((R.iR.commShiftIso a).symm.app X) (t0.ge_shift n a n' h _ hX.2)⟩
      zero' := fun _ _ f hX hY => recollement_zero' R t0 t1 f hX.1 hX.2 hY.1 hY.2
      le_zero_le := fun _ hX => ⟨t1.le_zero_le _ hX.1, t0.le_zero_le _ hX.2⟩
      ge_one_le := fun _ hX => ⟨t1.ge_one_le _ hX.1, t0.ge_one_le _ hX.2⟩
      exists_triangle_zero_one := fun X => ?_ }
  -- Step 1: Truncate q X in D1
  obtain ⟨U', U'', hU', hU'', u, v, w, hU_dist⟩ := t1.exists_triangle_zero_one (R.q.obj X)
  -- Step 2: Form f : X ⟶ qR U'' and complete to A' --a--> X --f--> qR U'' --> A'[1]
  let f : X ⟶ R.qR.obj U'' := R.adj_qR.unit.app X ≫ R.qR.map v
  obtain ⟨A'1, g_f, h_f, hf_dist⟩ := distinguished_cocone_triangle f
  have hA'_rot : (Triangle.mk f g_f h_f).invRotate ∈ distTriang D01 :=
    inv_rot_of_distTriang _ hf_dist
  let A' : D01 := (Triangle.mk f g_f h_f).invRotate.obj₁
  let a : A' ⟶ X := (Triangle.mk f g_f h_f).invRotate.mor₁
  let w_f : R.qR.obj U'' ⟶ A'⟦(1 : ℤ)⟧ := (Triangle.mk f g_f h_f).invRotate.mor₃
  have hA'_dist : Triangle.mk a f w_f ∈ distTriang D01 := hA'_rot
  -- Compute q A' ≅ U'
  have hqA'_le : t1.le 0 (R.q.obj A') := by
    have hq_dist : R.q.mapTriangle.obj (Triangle.mk a f w_f) ∈ distTriang D1 :=
      R.q.map_distinguished _ hA'_dist
    have hcomm : R.q.map f ≫ R.adj_qR.counit.app U'' = (𝟙 (R.q.obj X)) ≫ v := by
      dsimp [f]
      rw [Functor.map_comp, Category.assoc]
      erw [R.adj_qR.counit.naturality v]
      rw [← Category.assoc, R.adj_qR.left_triangle_components, id_comp, id_comp]; rfl
    obtain ⟨e_qA'⟩ := iso₁_of_dist_mor₂ hq_dist hU_dist (Iso.refl (R.q.obj X))
      (@asIso _ _ _ _ (R.adj_qR.counit.app U'') (R.isIso_counit_qR U'')) hcomm
    exact (t1.le 0).prop_of_iso e_qA'.symm hU'
  -- Step 3: Truncate iL A' in D0
  obtain ⟨V', V'', hV', hV'', s, t, r, hV_dist⟩ := t0.exists_triangle_zero_one (R.iL.obj A')
  let g : A' ⟶ R.i.obj V'' := R.adj_iL.unit.app A' ≫ R.i.map t
  obtain ⟨A1, g_g, h_g, hg_dist⟩ := distinguished_cocone_triangle g
  have hA_rot : (Triangle.mk g g_g h_g).invRotate ∈ distTriang D01 :=
    inv_rot_of_distTriang _ hg_dist
  let A : D01 := (Triangle.mk g g_g h_g).invRotate.obj₁
  let c : A ⟶ A' := (Triangle.mk g g_g h_g).invRotate.mor₁
  let w_g : R.i.obj V'' ⟶ A⟦(1 : ℤ)⟧ := (Triangle.mk g g_g h_g).invRotate.mor₃
  have hA_dist : Triangle.mk c g w_g ∈ distTriang D01 := hA_rot
  -- Compute q A ≅ q A' ∈ t1.le 0
  have hqA_le : t1.le 0 (R.q.obj A) := by
    have hq_dist : R.q.mapTriangle.obj (Triangle.mk c g w_g) ∈ distTriang D1 :=
      R.q.map_distinguished _ hA_dist
    have hc_iso : IsIso (R.q.map c) := isIso₁_of_isZero₃ hq_dist (R.qi_zero V'')
    exact (t1.le 0).prop_of_iso (asIso (R.q.map c)).symm hqA'_le
  -- Compute iL A ≅ V' ∈ t0.le 0
  have hiLA_le : t0.le 0 (R.iL.obj A) := by
    have hiL_dist : R.iL.mapTriangle.obj (Triangle.mk c g w_g) ∈ distTriang D0 :=
      R.iL.map_distinguished _ hA_dist
    have hcomm : R.iL.map g ≫ R.adj_iL.counit.app V'' = (𝟙 (R.iL.obj A')) ≫ t := by
      dsimp [g]
      rw [Functor.map_comp, Category.assoc]
      erw [R.adj_iL.counit.naturality t]
      rw [← Category.assoc, R.adj_iL.left_triangle_components, id_comp, id_comp]; rfl
    obtain ⟨e_iLA⟩ := iso₁_of_dist_mor₂ hiL_dist hV_dist (Iso.refl (R.iL.obj A'))
      (@asIso _ _ _ _ (R.adj_iL.counit.app V'') (R.isIso_counit_iL V'')) hcomm
    exact (t0.le 0).prop_of_iso e_iLA.symm hV'
  -- Step 4: Octahedral axiom on c ≫ a : A ⟶ A' ⟶ X
  obtain ⟨B, b_mor, δ_B, hB_dist⟩ := distinguished_cocone_triangle (c ≫ a)
  obtain ⟨oct⟩ := IsTriangulated.octahedron_axiom (rfl : c ≫ a = c ≫ a) hA_dist hA'_dist hB_dist
  -- oct.mem : Triangle.mk oct.m₁ oct.m₃ _ ∈ distTriang D01, with vertices i V'', B, qR U''
  -- Compute q B ≅ q (qR U'') ≅ U'' ∈ t1.ge 1
  have hqB_ge : t1.ge 1 (R.q.obj B) := by
    have hq_oct := R.q.map_distinguished _ oct.mem
    have hm3_iso : IsIso (R.q.map oct.m₃) := isIso₂_of_isZero₁ hq_oct (R.qi_zero V'')
    exact (t1.ge 1).prop_of_iso ((asIso (R.q.map oct.m₃)) ≪≫ (@asIso _ _ _ _ (R.adj_qR.counit.app U'') (R.isIso_counit_qR U''))).symm hU''
  -- Compute iR B ≅ iR (i V'') ≅ V'' ∈ t0.ge 1
  have hiRB_ge : t0.ge 1 (R.iR.obj B) := by
    have hiR_oct := R.iR.map_distinguished _ oct.mem
    have hm1_iso : IsIso (R.iR.map oct.m₁) :=
      isIso₁_of_isZero₃ hiR_oct (recollement_iR_qR_zero R U'')
    exact (t0.ge 1).prop_of_iso ((@asIso _ _ _ _ (R.adj_iR.unit.app V'') (R.isIso_unit_iR V'')) ≪≫ (asIso (R.iR.map oct.m₁))) hV''
  exact ⟨A, B, ⟨hqA_le, hiLA_le⟩, ⟨hqB_ge, hiRB_ge⟩, c ≫ a, b_mor, δ_B, hB_dist⟩

private lemma part1_bbd_glue [IsTriangulated D01]
    (R : Recollement D0 D01 D1) (t0 : TStructure D0) (t1 : TStructure D1) :
    ∃! t : TStructure D01, IsGluedTStructure R t0 t1 t := by
  refine ⟨recollementGlue R t0 t1, ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, ?_⟩
  intro t ht
  exact tStructure_ext ht.1 ht.2

end BBDGluing

/-! ### Part 2: Associativity under Adjoint-Square Compatibility -/

section Associativity

variable {D0 D1 D2 D01 D12 D012 : Type u}
  [Category.{v} D0] [Category.{v} D1] [Category.{v} D2]
  [Category.{v} D01] [Category.{v} D12] [Category.{v} D012]
  [Preadditive D0] [Preadditive D1] [Preadditive D2]
  [Preadditive D01] [Preadditive D12] [Preadditive D012]
  [HasZeroObject D0] [HasZeroObject D1] [HasZeroObject D2]
  [HasZeroObject D01] [HasZeroObject D12] [HasZeroObject D012]
  [HasShift D0 ℤ] [HasShift D1 ℤ] [HasShift D2 ℤ]
  [HasShift D01 ℤ] [HasShift D12 ℤ] [HasShift D012 ℤ]
  [∀ n : ℤ, (shiftFunctor D0 n).Additive]
  [∀ n : ℤ, (shiftFunctor D1 n).Additive]
  [∀ n : ℤ, (shiftFunctor D2 n).Additive]
  [∀ n : ℤ, (shiftFunctor D01 n).Additive]
  [∀ n : ℤ, (shiftFunctor D12 n).Additive]
  [∀ n : ℤ, (shiftFunctor D012 n).Additive]
  [Pretriangulated D0] [Pretriangulated D1] [Pretriangulated D2]
  [Pretriangulated D01] [Pretriangulated D12] [Pretriangulated D012]

private lemma part2_associativity
    (R01 : Recollement D0 D01 D1)
    (R012 : Recollement D01 D012 D2)
    (R12 : Recollement D1 D12 D2)
    (R0_12 : Recollement D0 D012 D12)
    (hi : Nonempty (R0_12.i ≅ R01.i ⋙ R012.i))
    (hq : Nonempty (R012.q ≅ R0_12.q ⋙ R12.q))
    (hqR : Nonempty (R12.i ⋙ R0_12.qR ≅ R01.qR ⋙ R012.i))
    (hqL : Nonempty (R12.i ⋙ R0_12.qL ≅ R01.qL ⋙ R012.i)) :
    (Nonempty (R0_12.iL ≅ R012.iL ⋙ R01.iL) ∧
     Nonempty (R0_12.iR ≅ R012.iR ⋙ R01.iR) ∧
     Nonempty (R012.iL ⋙ R01.q ≅ R0_12.q ⋙ R12.iL) ∧
     Nonempty (R012.iR ⋙ R01.q ≅ R0_12.q ⋙ R12.iR)) ∧
    (∀ (t0 : TStructure D0) (t1 : TStructure D1) (t2 : TStructure D2)
      (t01 : TStructure D01) (tL : TStructure D012)
      (t12 : TStructure D12) (tR : TStructure D012),
      IsGluedTStructure R01 t0 t1 t01 →
      IsGluedTStructure R012 t01 t2 tL →
      IsGluedTStructure R12 t1 t2 t12 →
      IsGluedTStructure R0_12 t0 t12 tR →
      tL = tR) := by
  obtain ⟨e_i⟩ := hi
  obtain ⟨e_q⟩ := hq
  obtain ⟨e_qR⟩ := hqR
  obtain ⟨e_qL⟩ := hqL
  have e_iL : R0_12.iL ≅ R012.iL ⋙ R01.iL :=
    (R0_12.adj_iL.ofNatIsoRight e_i).leftAdjointUniq (R012.adj_iL.comp R01.adj_iL)
  have e_iR : R0_12.iR ≅ R012.iR ⋙ R01.iR :=
    (R0_12.adj_iR.ofNatIsoLeft e_i).rightAdjointUniq (R01.adj_iR.comp R012.adj_iR)
  have e_sqL : R012.iL ⋙ R01.q ≅ R0_12.q ⋙ R12.iL :=
    (R012.adj_iL.comp R01.adj_qR).leftAdjointUniq
      ((R0_12.adj_qR.comp R12.adj_iL).ofNatIsoRight e_qR)
  have e_sqR : R012.iR ⋙ R01.q ≅ R0_12.q ⋙ R12.iR :=
    (R01.adj_qL.comp R012.adj_iR).rightAdjointUniq
      ((R12.adj_iR.comp R0_12.adj_qL).ofNatIsoLeft e_qL)
  refine ⟨⟨⟨e_iL⟩, ⟨e_iR⟩, ⟨e_sqL⟩, ⟨e_sqR⟩⟩, ?_⟩
  intro t0 t1 t2 t01 tL t12 tR h01 hL h12 hR
  refine tStructure_ext (fun n X => ?_) (fun n X => ?_)
  · rw [hL.1, h01.1, hR.1, h12.1]
    have h2 : t2.le n (R012.q.obj X) ↔ t2.le n (R12.q.obj (R0_12.q.obj X)) :=
      (t2.le n).prop_iff_of_iso (e_q.app X)
    have h1 : t1.le n (R01.q.obj (R012.iL.obj X)) ↔ t1.le n (R12.iL.obj (R0_12.q.obj X)) :=
      (t1.le n).prop_iff_of_iso (e_sqL.app X)
    have h0 : t0.le n (R0_12.iL.obj X) ↔ t0.le n (R01.iL.obj (R012.iL.obj X)) :=
      (t0.le n).prop_iff_of_iso (e_iL.app X)
    tauto
  · rw [hL.2, h01.2, hR.2, h12.2]
    have h2 : t2.ge n (R012.q.obj X) ↔ t2.ge n (R12.q.obj (R0_12.q.obj X)) :=
      (t2.ge n).prop_iff_of_iso (e_q.app X)
    have h1 : t1.ge n (R01.q.obj (R012.iR.obj X)) ↔ t1.ge n (R12.iR.obj (R0_12.q.obj X)) :=
      (t1.ge n).prop_iff_of_iso (e_sqR.app X)
    have h0 : t0.ge n (R0_12.iR.obj X) ↔ t0.ge n (R01.iR.obj (R012.iR.obj X)) :=
      (t0.ge n).prop_iff_of_iso (e_iR.app X)
    tauto

end Associativity

/-! ### Part 3 & 4: Concrete Split Recollements on `ProdTri` and `DerivedCategory AddCommGrpCat` -/

section ConcreteProdRecollements

variable (C D E : Type u)
  [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [Preadditive C] [Preadditive D] [Preadditive E]
  [HasZeroObject C] [HasZeroObject D] [HasZeroObject E]
  [HasShift C ℤ] [HasShift D ℤ] [HasShift E ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]
  [∀ n : ℤ, (shiftFunctor D n).Additive]
  [∀ n : ℤ, (shiftFunctor E n).Additive]
  [Pretriangulated C] [Pretriangulated D] [Pretriangulated E]

private noncomputable def prodInlFunctor : C ⥤ ProdTri C D where
  obj X := ⟨X, 0⟩
  map f := (f, 0)
  map_id _ := Prod.ext rfl ((isZero_zero D).eq_of_src _ _)
  map_comp _ _ := Prod.ext rfl ((isZero_zero D).eq_of_src _ _)

private noncomputable def prodInrFunctor : D ⥤ ProdTri C D where
  obj Y := ⟨0, Y⟩
  map g := (0, g)
  map_id _ := Prod.ext ((isZero_zero C).eq_of_src _ _) rfl
  map_comp _ _ := Prod.ext ((isZero_zero C).eq_of_src _ _) rfl

private def prodFstFunctor : ProdTri C D ⥤ C where
  obj X := X.fst
  map f := f.1

private def prodSndFunctor : ProdTri C D ⥤ D where
  obj X := X.snd
  map f := f.2

private noncomputable instance prodFstCommShift : (prodFstFunctor C D).CommShift ℤ where
  commShiftIso _ := Iso.refl _
  commShiftIso_zero := by
    ext X
    simp [Functor.CommShift.isoZero, prodFstFunctor]
  commShiftIso_add a b := by
    ext X
    simp [Functor.CommShift.isoAdd, prodFstFunctor]

private noncomputable instance prodSndCommShift : (prodSndFunctor C D).CommShift ℤ where
  commShiftIso _ := Iso.refl _
  commShiftIso_zero := by
    ext X
    simp [Functor.CommShift.isoZero, prodSndFunctor]
  commShiftIso_add a b := by
    ext X
    simp [Functor.CommShift.isoAdd, prodSndFunctor]

private noncomputable instance prodInlCommShift : (prodInlFunctor C D).CommShift ℤ where
  commShiftIso n := NatIso.ofComponents
    (fun X =>
      { hom := (𝟙 _, 0)
        inv := (𝟙 _, 0)
        hom_inv_id := Prod.ext (comp_id _) ((isZero_zero D).eq_of_src _ _)
        inv_hom_id := Prod.ext (comp_id _) (((shiftFunctor D n).map_isZero (isZero_zero D)).eq_of_src _ _) })
    (fun f => Prod.ext (by simp [prodInlFunctor]) (((shiftFunctor D n).map_isZero (isZero_zero D)).eq_of_tgt _ _))
  commShiftIso_zero := by
    ext X
    refine Prod.ext ?_ (((shiftFunctor D 0).map_isZero (isZero_zero D)).eq_of_tgt _ _)
    simp [Functor.CommShift.isoZero, prodInlFunctor]
  commShiftIso_add a b := by
    ext X
    refine Prod.ext ?_ (((shiftFunctor D (a + b)).map_isZero (isZero_zero D)).eq_of_tgt _ _)
    simp [Functor.CommShift.isoAdd, prodInlFunctor]

private noncomputable instance prodInrCommShift : (prodInrFunctor C D).CommShift ℤ where
  commShiftIso n := NatIso.ofComponents
    (fun Y =>
      { hom := (0, 𝟙 _)
        inv := (0, 𝟙 _)
        hom_inv_id := Prod.ext ((isZero_zero C).eq_of_src _ _) (comp_id _)
        inv_hom_id := Prod.ext (((shiftFunctor C n).map_isZero (isZero_zero C)).eq_of_src _ _) (comp_id _) })
    (fun g => Prod.ext (((shiftFunctor C n).map_isZero (isZero_zero C)).eq_of_tgt _ _) (by simp [prodInrFunctor]))
  commShiftIso_zero := by
    ext Y
    refine Prod.ext (((shiftFunctor C 0).map_isZero (isZero_zero C)).eq_of_tgt _ _) ?_
    simp [Functor.CommShift.isoZero, prodInrFunctor]
  commShiftIso_add a b := by
    ext Y
    refine Prod.ext (((shiftFunctor C (a + b)).map_isZero (isZero_zero C)).eq_of_tgt _ _) ?_
    simp [Functor.CommShift.isoAdd, prodInrFunctor]

private lemma dist_of_triangle_eq {K : Type u} [Category.{v} K] [Preadditive K]
    [HasZeroObject K] [HasShift K ℤ] [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K]
    {X Y Z : K} {f₁ f₂ : X ⟶ Y} {g₁ g₂ : Y ⟶ Z} {h₁ h₂ : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f₁ g₁ h₁ ∈ distTriang K)
    (hf : f₂ = f₁) (hg : g₂ = g₁) (hh : h₂ = h₁) :
    Triangle.mk f₂ g₂ h₂ ∈ distTriang K := by
  subst hf; subst hg; subst hh; exact hT

private lemma zero_triangle_dist (K : Type u) [Category.{v} K] [Preadditive K]
    [HasZeroObject K] [HasShift K ℤ] [∀ n : ℤ, (shiftFunctor K n).Additive] [Pretriangulated K] :
    Triangle.mk (0 : (0 : K) ⟶ 0) 0 (0 : (0 : K) ⟶ (0 : K)⟦(1 : ℤ)⟧) ∈ distTriang K := by
  refine isomorphic_distinguished _ (contractible_distinguished (0 : K)) _
    (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · apply (isZero_zero K).eq_of_src
  · apply (isZero_zero K).eq_of_src
  · apply (isZero_zero K).eq_of_src

private lemma dist_id_zero {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (X : C) {Z : C} (hZ : IsZero Z) (f : X ⟶ X) (hf : f = 𝟙 X) (g : X ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧) :
    Triangle.mk f g h ∈ distTriang C := by
  subst hf
  refine isomorphic_distinguished _ (contractible_distinguished X) _
    (Triangle.isoMk _ _ (Iso.refl X) (Iso.refl X) (IsZero.iso hZ (isZero_zero C))
      rfl (by apply (isZero_zero C).eq_of_tgt) (by apply hZ.eq_of_src))

private lemma dist_zero_id {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (X : C) {Z : C} (hZ : IsZero Z) (f : Z ⟶ X) (g : X ⟶ X) (hg : g = 𝟙 X) (h : X ⟶ Z⟦(1 : ℤ)⟧) :
    Triangle.mk f g h ∈ distTriang C := by
  subst hg
  have hinv : (contractibleTriangle X).invRotate ∈ distTriang C :=
    inv_rot_of_distTriang _ (contractible_distinguished X)
  refine isomorphic_distinguished _ hinv _
    (Triangle.isoMk _ _ (IsZero.iso hZ ((shiftFunctor C (-1 : ℤ)).map_isZero (isZero_zero C)))
      (Iso.refl X) (Iso.refl X)
      (by apply hZ.eq_of_src) rfl
      (by apply ((shiftFunctor C 1).map_isZero ((shiftFunctor C (-1 : ℤ)).map_isZero (isZero_zero C))).eq_of_tgt))

private noncomputable def prodRecollement : Recollement C (ProdTri C D) D := by
  letI := prodInlCommShift C D
  letI := prodFstCommShift C D
  letI := prodSndCommShift C D
  letI := prodInrCommShift C D
  have hi_tri : (prodInlFunctor C D).IsTriangulated :=
    ⟨fun T hT =>
      ⟨dist_of_triangle_eq (f₁ := T.mor₁) (g₁ := T.mor₂) (h₁ := T.mor₃) hT rfl rfl (comp_id _),
       dist_of_triangle_eq (zero_triangle_dist D) ((isZero_zero D).eq_of_src _ _)
         ((isZero_zero D).eq_of_src _ _) ((isZero_zero D).eq_of_src _ _)⟩⟩
  have hfst_tri : (prodFstFunctor C D).IsTriangulated :=
    ⟨fun T hT => dist_of_triangle_eq hT.1 rfl rfl (comp_id _)⟩
  have hsnd_tri : (prodSndFunctor C D).IsTriangulated :=
    ⟨fun T hT => dist_of_triangle_eq hT.2 rfl rfl (comp_id _)⟩
  have hinr_tri : (prodInrFunctor C D).IsTriangulated :=
    ⟨fun T hT =>
      ⟨dist_of_triangle_eq (zero_triangle_dist C) ((isZero_zero C).eq_of_src _ _)
         ((isZero_zero C).eq_of_src _ _) ((isZero_zero C).eq_of_src _ _),
       dist_of_triangle_eq (f₁ := T.mor₁) (g₁ := T.mor₂) (h₁ := T.mor₃) hT rfl rfl (comp_id _)⟩⟩
  let adj_iL : prodFstFunctor C D ⊣ prodInlFunctor C D :=
    Adjunction.mkOfUnitCounit
      { unit := { app := fun X => (𝟙 X.fst, 0), naturality := fun _ _ f => Prod.ext (by simp [prodFstFunctor, prodInlFunctor]) ((isZero_zero D).eq_of_tgt _ _) }
        counit := { app := fun X => 𝟙 X, naturality := fun _ _ f => by simp [prodFstFunctor, prodInlFunctor] }
        left_triangle := by ext X; simp [prodFstFunctor, prodInlFunctor]
        right_triangle := by ext X; exact Prod.ext (by simp [prodFstFunctor, prodInlFunctor]; rfl) ((isZero_zero D).eq_of_src _ _) }
  let adj_iR : prodInlFunctor C D ⊣ prodFstFunctor C D :=
    Adjunction.mkOfUnitCounit
      { unit := { app := fun X => 𝟙 X, naturality := fun _ _ f => by simp [prodFstFunctor, prodInlFunctor] }
        counit := { app := fun X => (𝟙 X.fst, 0), naturality := fun _ _ f => Prod.ext (by simp [prodFstFunctor, prodInlFunctor]) ((isZero_zero D).eq_of_src _ _) }
        left_triangle := by ext X; exact Prod.ext (by simp [prodFstFunctor, prodInlFunctor]; rfl) ((isZero_zero D).eq_of_src _ _)
        right_triangle := by ext X; simp [prodFstFunctor, prodInlFunctor] }
  let adj_qL : prodInrFunctor C D ⊣ prodSndFunctor C D :=
    Adjunction.mkOfUnitCounit
      { unit := { app := fun Y => 𝟙 Y, naturality := fun _ _ g => by simp [prodSndFunctor, prodInrFunctor] }
        counit := { app := fun X => (0, 𝟙 X.snd), naturality := fun _ _ f => Prod.ext ((isZero_zero C).eq_of_src _ _) (by simp [prodSndFunctor, prodInrFunctor]) }
        left_triangle := by ext Y; exact Prod.ext ((isZero_zero C).eq_of_src _ _) (by simp [prodSndFunctor, prodInrFunctor]; rfl)
        right_triangle := by ext X; simp [prodSndFunctor, prodInrFunctor] }
  let adj_qR : prodSndFunctor C D ⊣ prodInrFunctor C D :=
    Adjunction.mkOfUnitCounit
      { unit := { app := fun X => (0, 𝟙 X.snd), naturality := fun _ _ f => Prod.ext ((isZero_zero C).eq_of_tgt _ _) (by simp [prodSndFunctor, prodInrFunctor]) }
        counit := { app := fun Y => 𝟙 Y, naturality := fun _ _ g => by simp [prodSndFunctor, prodInrFunctor] }
        left_triangle := by ext X; simp [prodSndFunctor, prodInrFunctor]
        right_triangle := by ext Y; exact Prod.ext ((isZero_zero C).eq_of_src _ _) (by simp [prodSndFunctor, prodInrFunctor]; rfl) }
  refine
    { i := prodInlFunctor C D
      iL := prodFstFunctor C D
      iR := prodFstFunctor C D
      q := prodSndFunctor C D
      qL := prodInrFunctor C D
      qR := prodInrFunctor C D
      i_commShift := prodInlCommShift C D
      iL_commShift := prodFstCommShift C D
      iR_commShift := prodFstCommShift C D
      q_commShift := prodSndCommShift C D
      qL_commShift := prodInrCommShift C D
      qR_commShift := prodInrCommShift C D
      i_tri := hi_tri
      iL_tri := hfst_tri
      iR_tri := hfst_tri
      q_tri := hsnd_tri
      qL_tri := hinr_tri
      qR_tri := hinr_tri
      adj_iL := adj_iL
      adj_iR := adj_iR
      adj_qL := adj_qL
      adj_qR := adj_qR
      qi_zero := fun _ => isZero_zero D
      isIso_counit_iL := fun _ => inferInstanceAs (IsIso (𝟙 _))
      isIso_unit_iR := fun _ => inferInstanceAs (IsIso (𝟙 _))
      isIso_unit_qL := fun _ => inferInstanceAs (IsIso (𝟙 _))
      isIso_counit_qR := fun _ => inferInstanceAs (IsIso (𝟙 _))
      dist_left := fun X => ⟨(0, 0), ?_, ?_⟩
      dist_right := fun X => ⟨(0, 0), ?_, ?_⟩ }
  · exact dist_zero_id X.fst (isZero_zero C) _ _ rfl _
  · exact dist_id_zero X.snd (isZero_zero D) _ rfl _ _
  · exact dist_id_zero X.fst (isZero_zero C) _ rfl _ _
  · exact dist_zero_id X.snd (isZero_zero D) _ _ rfl _

/-- Transport a recollement along a triangulated equivalence on the middle category.
Here we build the right-associated split recollement on `ProdTri (ProdTri C D) E` directly,
parametrized by a boolean `swap` (false = standard compatible associator, true = swapped open factors). -/
private noncomputable def assocInlFunctor : C ⥤ ProdTri (ProdTri C D) E where
  obj X := ⟨⟨X, 0⟩, 0⟩
  map f := ((f, 0), 0)
  map_id _ := Prod.ext (Prod.ext rfl ((isZero_zero D).eq_of_src _ _)) ((isZero_zero E).eq_of_src _ _)
  map_comp _ _ := Prod.ext (Prod.ext rfl ((isZero_zero D).eq_of_src _ _)) ((isZero_zero E).eq_of_src _ _)

private def assocFstFunctor : ProdTri (ProdTri C D) E ⥤ C where
  obj X := X.fst.fst
  map f := f.1.1

private def assocOpenFunctor : ProdTri (ProdTri C D) E ⥤ ProdTri D E where
  obj X := ⟨X.fst.snd, X.snd⟩
  map f := (f.1.2, f.2)

private noncomputable def assocOpenIncFunctor : ProdTri D E ⥤ ProdTri (ProdTri C D) E where
  obj Y := ⟨⟨0, Y.fst⟩, Y.snd⟩
  map g := ((0, g.1), g.2)
  map_id _ := Prod.ext (Prod.ext ((isZero_zero C).eq_of_src _ _) rfl) rfl
  map_comp _ _ := Prod.ext (Prod.ext ((isZero_zero C).eq_of_src _ _) rfl) rfl

private def swapOpenFunctor : ProdTri (ProdTri C D) E ⥤ ProdTri E D where
  obj X := ⟨X.snd, X.fst.snd⟩
  map f := (f.2, f.1.2)

private noncomputable def swapOpenIncFunctor : ProdTri E D ⥤ ProdTri (ProdTri C D) E where
  obj Y := ⟨⟨0, Y.snd⟩, Y.fst⟩
  map g := ((0, g.2), g.1)
  map_id _ := Prod.ext (Prod.ext ((isZero_zero C).eq_of_src _ _) rfl) rfl
  map_comp _ _ := Prod.ext (Prod.ext ((isZero_zero C).eq_of_src _ _) rfl) rfl

private noncomputable instance assocInlCommShift : (assocInlFunctor C D E).CommShift ℤ where
  commShiftIso n := NatIso.ofComponents
    (fun X =>
      { hom := ((𝟙 _, 0), 0)
        inv := ((𝟙 _, 0), 0)
        hom_inv_id := Prod.ext
          (Prod.ext (comp_id _) ((isZero_zero D).eq_of_src _ _))
          ((isZero_zero E).eq_of_src _ _)
        inv_hom_id := Prod.ext
          (Prod.ext (comp_id _) (((shiftFunctor D n).map_isZero (isZero_zero D)).eq_of_src _ _))
          (((shiftFunctor E n).map_isZero (isZero_zero E)).eq_of_src _ _) })
    (fun f => Prod.ext
      (Prod.ext (by simp [assocInlFunctor]) (((shiftFunctor D n).map_isZero (isZero_zero D)).eq_of_tgt _ _))
      (((shiftFunctor E n).map_isZero (isZero_zero E)).eq_of_tgt _ _))
  commShiftIso_zero := by
    ext X
    refine Prod.ext (Prod.ext ?_ (((shiftFunctor D 0).map_isZero (isZero_zero D)).eq_of_tgt _ _))
      (((shiftFunctor E 0).map_isZero (isZero_zero E)).eq_of_tgt _ _)
    simp [Functor.CommShift.isoZero, assocInlFunctor]
  commShiftIso_add a b := by
    ext X
    refine Prod.ext (Prod.ext ?_ (((shiftFunctor D (a + b)).map_isZero (isZero_zero D)).eq_of_tgt _ _))
      (((shiftFunctor E (a + b)).map_isZero (isZero_zero E)).eq_of_tgt _ _)
    simp [Functor.CommShift.isoAdd, assocInlFunctor]

private noncomputable instance assocFstCommShift : (assocFstFunctor C D E).CommShift ℤ where
  commShiftIso _ := Iso.refl _
  commShiftIso_zero := by ext X; simp [Functor.CommShift.isoZero, assocFstFunctor]
  commShiftIso_add a b := by ext X; simp [Functor.CommShift.isoAdd, assocFstFunctor]

private noncomputable instance assocOpenCommShift : (assocOpenFunctor C D E).CommShift ℤ where
  commShiftIso _ := Iso.refl _
  commShiftIso_zero := by ext X; refine Prod.ext ?_ ?_ <;> (simp [Functor.CommShift.isoZero, assocOpenFunctor]; rfl)
  commShiftIso_add a b := by ext X; refine Prod.ext ?_ ?_ <;> (simp [Functor.CommShift.isoAdd, assocOpenFunctor]; rfl)

private noncomputable instance assocOpenIncCommShift : (assocOpenIncFunctor C D E).CommShift ℤ where
  commShiftIso n := NatIso.ofComponents
    (fun Y =>
      { hom := ((0, 𝟙 _), 𝟙 _)
        inv := ((0, 𝟙 _), 𝟙 _)
        hom_inv_id := Prod.ext (Prod.ext ((isZero_zero C).eq_of_src _ _) (comp_id _)) (comp_id _)
        inv_hom_id := Prod.ext
          (Prod.ext (((shiftFunctor C n).map_isZero (isZero_zero C)).eq_of_src _ _) (comp_id _))
          (comp_id _) })
    (fun g => Prod.ext (Prod.ext (((shiftFunctor C n).map_isZero (isZero_zero C)).eq_of_tgt _ _)
      (by simp [assocOpenIncFunctor])) (by simp [assocOpenIncFunctor]))
  commShiftIso_zero := by
    ext Y
    refine Prod.ext (Prod.ext (((shiftFunctor C 0).map_isZero (isZero_zero C)).eq_of_tgt _ _) ?_) ?_ <;>
      simp [Functor.CommShift.isoZero, assocOpenIncFunctor]
  commShiftIso_add a b := by
    ext Y
    refine Prod.ext (Prod.ext (((shiftFunctor C (a + b)).map_isZero (isZero_zero C)).eq_of_tgt _ _) ?_) ?_ <;>
      simp [Functor.CommShift.isoAdd, assocOpenIncFunctor]

private noncomputable instance swapOpenCommShift : (swapOpenFunctor C D E).CommShift ℤ where
  commShiftIso _ := Iso.refl _
  commShiftIso_zero := by ext X; refine Prod.ext ?_ ?_ <;> (simp [Functor.CommShift.isoZero, swapOpenFunctor]; rfl)
  commShiftIso_add a b := by ext X; refine Prod.ext ?_ ?_ <;> (simp [Functor.CommShift.isoAdd, swapOpenFunctor]; rfl)

private noncomputable instance swapOpenIncCommShift : (swapOpenIncFunctor C D E).CommShift ℤ where
  commShiftIso n := NatIso.ofComponents
    (fun Y =>
      { hom := ((0, 𝟙 _), 𝟙 _)
        inv := ((0, 𝟙 _), 𝟙 _)
        hom_inv_id := Prod.ext (Prod.ext ((isZero_zero C).eq_of_src _ _) (comp_id _)) (comp_id _)
        inv_hom_id := Prod.ext
          (Prod.ext (((shiftFunctor C n).map_isZero (isZero_zero C)).eq_of_src _ _) (comp_id _))
          (comp_id _) })
    (fun g => Prod.ext (Prod.ext (((shiftFunctor C n).map_isZero (isZero_zero C)).eq_of_tgt _ _)
      (by simp [swapOpenIncFunctor])) (by simp [swapOpenIncFunctor]))
  commShiftIso_zero := by
    ext Y
    refine Prod.ext (Prod.ext (((shiftFunctor C 0).map_isZero (isZero_zero C)).eq_of_tgt _ _) ?_) ?_ <;>
      simp [Functor.CommShift.isoZero, swapOpenIncFunctor]
  commShiftIso_add a b := by
    ext Y
    refine Prod.ext (Prod.ext (((shiftFunctor C (a + b)).map_isZero (isZero_zero C)).eq_of_tgt _ _) ?_) ?_ <;>
      simp [Functor.CommShift.isoAdd, swapOpenIncFunctor]

private noncomputable def assocRecollement :
    Recollement C (ProdTri (ProdTri C D) E) (ProdTri D E) := by
  letI := assocInlCommShift C D E
  letI := assocFstCommShift C D E
  letI := assocOpenCommShift C D E
  letI := assocOpenIncCommShift C D E
  have hi_tri : (assocInlFunctor C D E).IsTriangulated :=
    ⟨fun T hT =>
      ⟨⟨dist_of_triangle_eq (f₁ := T.mor₁) (g₁ := T.mor₂) (h₁ := T.mor₃) hT rfl rfl (comp_id _),
        dist_of_triangle_eq (zero_triangle_dist D) ((isZero_zero D).eq_of_src _ _)
          ((isZero_zero D).eq_of_src _ _) ((isZero_zero D).eq_of_src _ _)⟩,
       dist_of_triangle_eq (zero_triangle_dist E) ((isZero_zero E).eq_of_src _ _)
         ((isZero_zero E).eq_of_src _ _) ((isZero_zero E).eq_of_src _ _)⟩⟩
  have hfst_tri : (assocFstFunctor C D E).IsTriangulated :=
    ⟨fun T hT => dist_of_triangle_eq hT.1.1 rfl rfl (comp_id _)⟩
  have hq_tri : (assocOpenFunctor C D E).IsTriangulated :=
    ⟨fun T hT => ⟨dist_of_triangle_eq hT.1.2 rfl rfl (comp_id _),
                  dist_of_triangle_eq hT.2 rfl rfl (comp_id _)⟩⟩
  have hqinc_tri : (assocOpenIncFunctor C D E).IsTriangulated :=
    ⟨fun T hT =>
      ⟨⟨dist_of_triangle_eq (zero_triangle_dist C) ((isZero_zero C).eq_of_src _ _)
          ((isZero_zero C).eq_of_src _ _) ((isZero_zero C).eq_of_src _ _),
        dist_of_triangle_eq hT.1 rfl rfl (comp_id _)⟩,
       dist_of_triangle_eq hT.2 rfl rfl (comp_id _)⟩⟩
  let adj_iL : assocFstFunctor C D E ⊣ assocInlFunctor C D E :=
    Adjunction.mkOfUnitCounit
      { unit := { app := fun X => ((𝟙 X.fst.fst, 0), 0),
                  naturality := fun _ _ f => Prod.ext (Prod.ext (by simp [assocFstFunctor, assocInlFunctor]) ((isZero_zero D).eq_of_tgt _ _)) ((isZero_zero E).eq_of_tgt _ _) }
        counit := { app := fun X => 𝟙 X, naturality := fun _ _ f => by simp [assocFstFunctor, assocInlFunctor] }
        left_triangle := by ext X; simp [assocFstFunctor, assocInlFunctor]
        right_triangle := by ext X; exact Prod.ext (Prod.ext (by simp [assocFstFunctor, assocInlFunctor]; rfl) ((isZero_zero D).eq_of_src _ _)) ((isZero_zero E).eq_of_src _ _) }
  let adj_iR : assocInlFunctor C D E ⊣ assocFstFunctor C D E :=
    Adjunction.mkOfUnitCounit
      { unit := { app := fun X => 𝟙 X, naturality := fun _ _ f => by simp [assocFstFunctor, assocInlFunctor] }
        counit := { app := fun X => ((𝟙 X.fst.fst, 0), 0),
                    naturality := fun _ _ f => Prod.ext (Prod.ext (by simp [assocFstFunctor, assocInlFunctor]) ((isZero_zero D).eq_of_src _ _)) ((isZero_zero E).eq_of_src _ _) }
        left_triangle := by ext X; exact Prod.ext (Prod.ext (by simp [assocFstFunctor, assocInlFunctor]; rfl) ((isZero_zero D).eq_of_src _ _)) ((isZero_zero E).eq_of_src _ _)
        right_triangle := by ext X; simp [assocFstFunctor, assocInlFunctor] }
  let adj_qL : assocOpenIncFunctor C D E ⊣ assocOpenFunctor C D E :=
    Adjunction.mkOfUnitCounit
      { unit := { app := fun Y => (𝟙 Y.fst, 𝟙 Y.snd),
                  naturality := fun _ _ g => Prod.ext (by simp [assocOpenFunctor, assocOpenIncFunctor]) (by simp [assocOpenFunctor, assocOpenIncFunctor]) }
        counit := { app := fun X => ((0, 𝟙 X.fst.snd), 𝟙 X.snd),
                    naturality := fun _ _ f => Prod.ext (Prod.ext ((isZero_zero C).eq_of_src _ _) (by simp [assocOpenFunctor, assocOpenIncFunctor])) (by simp [assocOpenFunctor, assocOpenIncFunctor]) }
        left_triangle := by ext Y; exact Prod.ext (Prod.ext ((isZero_zero C).eq_of_src _ _) (by simp [assocOpenFunctor, assocOpenIncFunctor]; rfl)) (by simp [assocOpenFunctor, assocOpenIncFunctor]; rfl)
        right_triangle := by ext X; exact Prod.ext (by simp [assocOpenFunctor, assocOpenIncFunctor]; rfl) (by simp [assocOpenFunctor, assocOpenIncFunctor]; rfl) }
  let adj_qR : assocOpenFunctor C D E ⊣ assocOpenIncFunctor C D E :=
    Adjunction.mkOfUnitCounit
      { unit := { app := fun X => ((0, 𝟙 X.fst.snd), 𝟙 X.snd),
                  naturality := fun _ _ f => Prod.ext (Prod.ext ((isZero_zero C).eq_of_tgt _ _) (by simp [assocOpenFunctor, assocOpenIncFunctor])) (by simp [assocOpenFunctor, assocOpenIncFunctor]) }
        counit := { app := fun Y => (𝟙 Y.fst, 𝟙 Y.snd),
                    naturality := fun _ _ g => Prod.ext (by simp [assocOpenFunctor, assocOpenIncFunctor]) (by simp [assocOpenFunctor, assocOpenIncFunctor]) }
        left_triangle := by ext X; exact Prod.ext (by simp [assocOpenFunctor, assocOpenIncFunctor]; rfl) (by simp [assocOpenFunctor, assocOpenIncFunctor]; rfl)
        right_triangle := by ext Y; exact Prod.ext (Prod.ext ((isZero_zero C).eq_of_src _ _) (by simp [assocOpenFunctor, assocOpenIncFunctor]; rfl)) (by simp [assocOpenFunctor, assocOpenIncFunctor]; rfl) }
  refine
    { i := assocInlFunctor C D E
      iL := assocFstFunctor C D E
      iR := assocFstFunctor C D E
      q := assocOpenFunctor C D E
      qL := assocOpenIncFunctor C D E
      qR := assocOpenIncFunctor C D E
      i_commShift := assocInlCommShift C D E
      iL_commShift := assocFstCommShift C D E
      iR_commShift := assocFstCommShift C D E
      q_commShift := assocOpenCommShift C D E
      qL_commShift := assocOpenIncCommShift C D E
      qR_commShift := assocOpenIncCommShift C D E
      i_tri := hi_tri
      iL_tri := hfst_tri
      iR_tri := hfst_tri
      q_tri := hq_tri
      qL_tri := hqinc_tri
      qR_tri := hqinc_tri
      adj_iL := adj_iL
      adj_iR := adj_iR
      adj_qL := adj_qL
      adj_qR := adj_qR
      qi_zero := fun _ =>
        ⟨fun _ => ⟨⟨⟨(0, 0)⟩, fun _ => Prod.ext ((isZero_zero D).eq_of_src _ _) ((isZero_zero E).eq_of_src _ _)⟩⟩,
         fun _ => ⟨⟨⟨(0, 0)⟩, fun _ => Prod.ext ((isZero_zero D).eq_of_tgt _ _) ((isZero_zero E).eq_of_tgt _ _)⟩⟩⟩
      isIso_counit_iL := fun _ => inferInstanceAs (IsIso (𝟙 _))
      isIso_unit_iR := fun _ => inferInstanceAs (IsIso (𝟙 _))
      isIso_unit_qL := fun _ => inferInstanceAs (IsIso (𝟙 _))
      isIso_counit_qR := fun _ => inferInstanceAs (IsIso (𝟙 _))
      dist_left := fun X => ⟨((0, 0), 0), ⟨?_, ?_⟩, ?_⟩
      dist_right := fun X => ⟨((0, 0), 0), ⟨?_, ?_⟩, ?_⟩ }
  · exact dist_zero_id X.fst.fst (isZero_zero C) _ _ rfl _
  · exact dist_id_zero X.fst.snd (isZero_zero D) _ rfl _ _
  · exact dist_id_zero X.snd (isZero_zero E) _ rfl _ _
  · exact dist_id_zero X.fst.fst (isZero_zero C) _ rfl _ _
  · exact dist_zero_id X.fst.snd (isZero_zero D) _ _ rfl _
  · exact dist_zero_id X.snd (isZero_zero E) _ _ rfl _

private noncomputable def twistedAssocRecollement :
    Recollement C (ProdTri (ProdTri C D) E) (ProdTri E D) := by
  letI := assocInlCommShift C D E
  letI := assocFstCommShift C D E
  letI := swapOpenCommShift C D E
  letI := swapOpenIncCommShift C D E
  have hi_tri : (assocInlFunctor C D E).IsTriangulated := by exact (assocRecollement C D E).i_tri
  have hfst_tri : (assocFstFunctor C D E).IsTriangulated := by exact (assocRecollement C D E).iL_tri
  have hq_tri : (swapOpenFunctor C D E).IsTriangulated :=
    ⟨fun T hT => ⟨dist_of_triangle_eq hT.2 rfl rfl (comp_id _),
                  dist_of_triangle_eq hT.1.2 rfl rfl (comp_id _)⟩⟩
  have hqinc_tri : (swapOpenIncFunctor C D E).IsTriangulated :=
    ⟨fun T hT =>
      ⟨⟨dist_of_triangle_eq (zero_triangle_dist C) ((isZero_zero C).eq_of_src _ _)
          ((isZero_zero C).eq_of_src _ _) ((isZero_zero C).eq_of_src _ _),
        dist_of_triangle_eq hT.2 rfl rfl (comp_id _)⟩,
       dist_of_triangle_eq hT.1 rfl rfl (comp_id _)⟩⟩
  let adj_qL : swapOpenIncFunctor C D E ⊣ swapOpenFunctor C D E :=
    Adjunction.mkOfUnitCounit
      { unit := { app := fun Y => (𝟙 Y.fst, 𝟙 Y.snd),
                  naturality := fun _ _ g => Prod.ext (by simp [swapOpenFunctor, swapOpenIncFunctor]) (by simp [swapOpenFunctor, swapOpenIncFunctor]) }
        counit := { app := fun X => ((0, 𝟙 X.fst.snd), 𝟙 X.snd),
                    naturality := fun _ _ f => Prod.ext (Prod.ext ((isZero_zero C).eq_of_src _ _) (by simp [swapOpenFunctor, swapOpenIncFunctor])) (by simp [swapOpenFunctor, swapOpenIncFunctor]) }
        left_triangle := by ext Y; exact Prod.ext (Prod.ext ((isZero_zero C).eq_of_src _ _) (by simp [swapOpenFunctor, swapOpenIncFunctor]; rfl)) (by simp [swapOpenFunctor, swapOpenIncFunctor]; rfl)
        right_triangle := by ext X; exact Prod.ext (by simp [swapOpenFunctor, swapOpenIncFunctor]; rfl) (by simp [swapOpenFunctor, swapOpenIncFunctor]; rfl) }
  let adj_qR : swapOpenFunctor C D E ⊣ swapOpenIncFunctor C D E :=
    Adjunction.mkOfUnitCounit
      { unit := { app := fun X => ((0, 𝟙 X.fst.snd), 𝟙 X.snd),
                  naturality := fun _ _ f => Prod.ext (Prod.ext ((isZero_zero C).eq_of_tgt _ _) (by simp [swapOpenFunctor, swapOpenIncFunctor])) (by simp [swapOpenFunctor, swapOpenIncFunctor]) }
        counit := { app := fun Y => (𝟙 Y.fst, 𝟙 Y.snd),
                    naturality := fun _ _ g => Prod.ext (by simp [swapOpenFunctor, swapOpenIncFunctor]) (by simp [swapOpenFunctor, swapOpenIncFunctor]) }
        left_triangle := by ext X; exact Prod.ext (by simp [swapOpenFunctor, swapOpenIncFunctor]; rfl) (by simp [swapOpenFunctor, swapOpenIncFunctor]; rfl)
        right_triangle := by ext Y; exact Prod.ext (Prod.ext ((isZero_zero C).eq_of_src _ _) (by simp [swapOpenFunctor, swapOpenIncFunctor]; rfl)) (by simp [swapOpenFunctor, swapOpenIncFunctor]; rfl) }
  refine
    { i := assocInlFunctor C D E
      iL := assocFstFunctor C D E
      iR := assocFstFunctor C D E
      q := swapOpenFunctor C D E
      qL := swapOpenIncFunctor C D E
      qR := swapOpenIncFunctor C D E
      i_commShift := assocInlCommShift C D E
      iL_commShift := assocFstCommShift C D E
      iR_commShift := assocFstCommShift C D E
      q_commShift := swapOpenCommShift C D E
      qL_commShift := swapOpenIncCommShift C D E
      qR_commShift := swapOpenIncCommShift C D E
      i_tri := hi_tri
      iL_tri := hfst_tri
      iR_tri := hfst_tri
      q_tri := hq_tri
      qL_tri := hqinc_tri
      qR_tri := hqinc_tri
      adj_iL := (assocRecollement C D E).adj_iL
      adj_iR := (assocRecollement C D E).adj_iR
      adj_qL := adj_qL
      adj_qR := adj_qR
      qi_zero := fun _ =>
        ⟨fun _ => ⟨⟨⟨(0, 0)⟩, fun _ => Prod.ext ((isZero_zero E).eq_of_src _ _) ((isZero_zero D).eq_of_src _ _)⟩⟩,
         fun _ => ⟨⟨⟨(0, 0)⟩, fun _ => Prod.ext ((isZero_zero E).eq_of_tgt _ _) ((isZero_zero D).eq_of_tgt _ _)⟩⟩⟩
      isIso_counit_iL := fun _ => inferInstanceAs (IsIso (𝟙 _))
      isIso_unit_iR := fun _ => inferInstanceAs (IsIso (𝟙 _))
      isIso_unit_qL := fun _ => inferInstanceAs (IsIso (𝟙 _))
      isIso_counit_qR := fun _ => inferInstanceAs (IsIso (𝟙 _))
      dist_left := (assocRecollement C D E).dist_left
      dist_right := (assocRecollement C D E).dist_right }

end ConcreteProdRecollements

/-! ### Instantiation on `DerivedCategory AddCommGrpCat.{0}` -/

section ConcreteDerivedAb

private lemma part3_concrete_assoc :
    let := HasDerivedCategory.standard AddCommGrpCat.{0}
    ∃ (R01 : Recollement (DerivedCategory AddCommGrpCat.{0})
         (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
         (DerivedCategory AddCommGrpCat.{0}))
      (R012 : Recollement
         (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
         (ProdTri (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
           (DerivedCategory AddCommGrpCat.{0}))
         (DerivedCategory AddCommGrpCat.{0}))
      (R12 : Recollement (DerivedCategory AddCommGrpCat.{0})
         (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
         (DerivedCategory AddCommGrpCat.{0}))
      (R0_12 : Recollement (DerivedCategory AddCommGrpCat.{0})
         (ProdTri (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
           (DerivedCategory AddCommGrpCat.{0}))
         (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))),
      Nonempty (R0_12.i ≅ R01.i ⋙ R012.i) ∧
      Nonempty (R012.q ≅ R0_12.q ⋙ R12.q) ∧
      Nonempty (R12.i ⋙ R0_12.qR ≅ R01.qR ⋙ R012.i) ∧
      Nonempty (R12.i ⋙ R0_12.qL ≅ R01.qL ⋙ R012.i) := by
  let := HasDerivedCategory.standard AddCommGrpCat.{0}
  let D := DerivedCategory AddCommGrpCat.{0}
  refine ⟨prodRecollement D D, prodRecollement (ProdTri D D) D,
    prodRecollement D D, assocRecollement D D D,
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp [assocRecollement, prodRecollement, assocInlFunctor, prodInlFunctor])⟩,
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp [assocRecollement, prodRecollement, assocOpenFunctor, prodSndFunctor])⟩,
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp [assocRecollement, prodRecollement, assocOpenIncFunctor, prodInlFunctor, prodInrFunctor])⟩,
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp [assocRecollement, prodRecollement, assocOpenIncFunctor, prodInlFunctor, prodInrFunctor])⟩⟩

private lemma part4_concrete_counterexample :
    let := HasDerivedCategory.standard AddCommGrpCat.{0}
    ∃ (R01 : Recollement (DerivedCategory AddCommGrpCat.{0})
         (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
         (DerivedCategory AddCommGrpCat.{0}))
      (R012 : Recollement
         (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
         (ProdTri (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
           (DerivedCategory AddCommGrpCat.{0}))
         (DerivedCategory AddCommGrpCat.{0}))
      (R12 : Recollement (DerivedCategory AddCommGrpCat.{0})
         (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
         (DerivedCategory AddCommGrpCat.{0}))
      (R0_12' : Recollement (DerivedCategory AddCommGrpCat.{0})
         (ProdTri (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
           (DerivedCategory AddCommGrpCat.{0}))
         (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0})))
      (t2 : TStructure (DerivedCategory AddCommGrpCat.{0}))
      (t01 : TStructure (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0})))
      (tL : TStructure (ProdTri (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
           (DerivedCategory AddCommGrpCat.{0})))
      (t12 : TStructure (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0})))
      (tR : TStructure (ProdTri (ProdTri (DerivedCategory AddCommGrpCat.{0}) (DerivedCategory AddCommGrpCat.{0}))
           (DerivedCategory AddCommGrpCat.{0}))),
      Nonempty (R0_12'.i ≅ R01.i ⋙ R012.i) ∧
      IsShiftedTStructure (DerivedCategory.TStructure.t (C := AddCommGrpCat.{0})) t2 (-1) ∧
      IsGluedTStructure R01 (DerivedCategory.TStructure.t (C := AddCommGrpCat.{0})) (DerivedCategory.TStructure.t (C := AddCommGrpCat.{0})) t01 ∧
      IsGluedTStructure R012 t01 t2 tL ∧
      IsGluedTStructure R12 (DerivedCategory.TStructure.t (C := AddCommGrpCat.{0})) t2 t12 ∧
      IsGluedTStructure R0_12' (DerivedCategory.TStructure.t (C := AddCommGrpCat.{0})) t12 tR ∧
      tL ≠ tR := by
  let := HasDerivedCategory.standard AddCommGrpCat.{0}
  let D := DerivedCategory AddCommGrpCat.{0}
  let t : TStructure D := DerivedCategory.TStructure.t (C := AddCommGrpCat.{0})
  let t2 : TStructure D := shiftTStructure t (-1)
  let R01 := prodRecollement D D
  let R012 := prodRecollement (ProdTri D D) D
  let R12 := prodRecollement D D
  let R0_12' := twistedAssocRecollement D D D
  let t01 := recollementGlue R01 t t
  let tL := recollementGlue R012 t01 t2
  let t12 := recollementGlue R12 t t2
  let tR := recollementGlue R0_12' t t12
  refine ⟨R01, R012, R12, R0_12', t2, t01, tL, t12, tR,
    ⟨NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp [R0_12', R01, R012, twistedAssocRecollement, prodRecollement, assocInlFunctor, prodInlFunctor])⟩, isShiftedTStructure_shift t (-1),
    ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩,
    ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩,
    ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩,
    ⟨fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩, ?_⟩
  intro hEq
  let Z0 : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ
  let X0 : D := (DerivedCategory.singleFunctor AddCommGrpCat.{0} 0).obj Z0
  have hX0_le : t.le 0 X0 := t.le_of_isLE X0 0
  have hX0_ge : t.ge 0 X0 := t.ge_of_isGE X0 0
  have hX0_nz : ¬ IsZero X0 := by
    intro hzero
    have hH0 : IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{0} 0).obj X0) :=
      (DerivedCategory.homologyFunctor AddCommGrpCat.{0} 0).map_isZero hzero
    have hZ0 : IsZero Z0 :=
      hH0.of_iso ((DerivedCategory.singleFunctorCompHomologyFunctorIso AddCommGrpCat.{0} 0).app Z0).symm
    have h10 : (𝟙 Z0 : Z0 ⟶ Z0) = 0 := hZ0.eq_of_src _ _
    have hval : (1 : ℤ) = 0 := by
      have h := congrArg (fun f : Z0 ⟶ Z0 => f (1 : ℤ)) h10
      simp [Z0] at h
    exact Int.one_ne_zero hval
  have hX0_not_le_neg1 : ¬ t.le (-1) X0 := by
    intro hle
    have : t.IsLE X0 (-1) := ⟨hle⟩
    have : t.IsGE X0 0 := ⟨hX0_ge⟩
    exact hX0_nz (t.isZero X0 (-1) 0 (by omega))
  let W : ProdTri (ProdTri D D) D := ⟨⟨0, X0⟩, 0⟩
  have hW_L : tL.le 0 W := by
    exact ⟨zero_mem_le t2 0 0 (isZero_zero D), hX0_le, zero_mem_le t 0 0 (isZero_zero D)⟩
  have hW_R : tR.le 0 W := hEq ▸ hW_L
  have hX0_t2 : t.le (0 + -1) X0 := hW_R.1.1
  exact hX0_not_le_neg1 (by simpa using hX0_t2)

end ConcreteDerivedAb

end OMA.P_mo_179987

theorem OMA.solution : type_of% @OMA.S_mo_179987.main :=
  ⟨fun R t0 t1 => OMA.P_mo_179987.part1_bbd_glue R t0 t1,
   fun R01 R012 R12 R0_12 hi hq hqR hqL =>
     OMA.P_mo_179987.part2_associativity R01 R012 R12 R0_12 hi hq hqR hqL,
   OMA.P_mo_179987.part3_concrete_assoc,
   OMA.P_mo_179987.part4_concrete_counterexample⟩
