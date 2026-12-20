import OMAReductions.R_mo_45421_R1
import Mathlib

-- Step mo-45421.R1.H4: hypothesis H4 of reduction mo-45421.R1
-- Credit: @timlantin (AI-assisted: Claude Code)
-- H4 := on a nonempty one-point ringed space, a nonzero locally free module M has a nonzero
-- morphism to the free module on one generator.
--
-- Proof. Suppose every M ⟶ free Unit is zero; then every M ⟶ unit is zero, since unit is a
-- retract of free Unit. Local freeness gives a cover and, over each member U, an isomorphism
-- free I ≅ M.over U. The space has one point, so some member U of the cover contains every
-- open set. For such U, sections of M.over U over (V ⟶ U) are sections of M over V, so
--   (a) a morphism f of modules with f.over U = 0 is zero, and
--   (b) every q : M.over U ⟶ unit lifts to p : M ⟶ unit with the same components.
-- By (b) every q : M.over U ⟶ unit is zero. Composing the isomorphism with the coordinate
-- projections free I ⟶ unit shows each inclusion unit ⟶ free I is zero, so free I and
-- M.over U are zero, and by (a) the identity of M is zero. This contradicts M ≠ 0.

namespace OMA.P_mo_45421_R1_H4

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite
open OMA.S_mo_45421 (ringCatSheaf)

variable {X : SheafedSpace.{1, 0, 0} CommRingCat.{0}} (U : Opens X)

/-- Every open set, as an object over the largest open set `U`. -/
def ov (hU : ∀ V : Opens X, V ≤ U) (V : Opens X) : Over U := Over.mk (homOfLE (hU V))

theorem over_faithful (hU : ∀ V : Opens X, V ≤ U) {M N : SheafOfModules.{0} (ringCatSheaf X)} (f : M ⟶ N)
    (h : f.over U = 0) : f = 0 := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  induction V using Opposite.rec with
  | op V =>
    ext m
    exact congrArg (fun k => k.val.app (op (ov U hU V)) m) h

theorem exists_lift (hU : ∀ V : Opens X, V ≤ U) (M : SheafOfModules.{0} (ringCatSheaf X))
    (q : M.over U ⟶ SheafOfModules.unit ((ringCatSheaf X).over U)) :
    ∃ p : M ⟶ SheafOfModules.unit (ringCatSheaf X), p = 0 → q = 0 := by
  let φ : M.val.presheaf ⟶ (SheafOfModules.unit (ringCatSheaf X)).val.presheaf :=
    { app := fun V => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun m => q.val.app (op (ov U hU V.unop)) m) (by intro a b; exact map_add _ a b))
      naturality := fun V W g => by
        ext x
        exact PresheafOfModules.naturality_apply q.val
          ((Over.homMk g.unop (by subsingleton) : ov U hU W.unop ⟶ ov U hU V.unop).op) x }
  refine ⟨⟨PresheafOfModules.homMk φ ?_⟩, ?_⟩
  · intro V r m
    exact (q.val.app (op (ov U hU V.unop))).hom.map_smul
      (show ((ringCatSheaf X).over U).obj.obj (op (ov U hU V.unop)) from r) m
  · intro hp
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro Y
    ext m
    obtain ⟨⟨V, ⟨⟨⟩⟩, g⟩⟩ := Y
    have hg : g = homOfLE (hU V) := Subsingleton.elim _ _
    subst hg
    exact congrArg (fun k => k.val.app (op V) m) hp

theorem eq_zero_of_split {C : Type*} [Category C] [Preadditive C] {A B D : C} (p : A ⟶ B)
    (ι : B ⟶ D) (π : D ⟶ B) (h : ι ≫ π = 𝟙 B) (h0 : p ≫ ι = 0) : p = 0 := by
  rw [← Category.comp_id p, ← h, ← Category.assoc, h0, zero_comp]

theorem eq_zero_of_inv_comp {C : Type*} [Category C] [Preadditive C] {A B D : C} (f : A ⟶ B)
    [IsIso f] (g : A ⟶ D) (h : inv f ≫ g = 0) : g = 0 := by
  rw [← Category.id_comp g, ← IsIso.hom_inv_id f, Category.assoc, h, comp_zero]

theorem incl_zero_of_proj_zero {C : Type*} [Category C] [Preadditive C] {B D : C}
    (ι : B ⟶ D) (π : D ⟶ B) (h : ι ≫ π = 𝟙 B) (h0 : π = 0) : ι = 0 := by
  rw [← Category.id_comp ι, ← h, h0, comp_zero, zero_comp]

theorem id_zero_of_iso {C : Type*} [Category C] [Preadditive C] {A B : C} (f : A ⟶ B)
    [IsIso f] (h : 𝟙 A = 0) : 𝟙 B = 0 := by
  have h1 : f = 0 := by rw [← Category.id_comp f, h, zero_comp]
  calc 𝟙 B = inv f ≫ f := (IsIso.inv_hom_id f).symm
    _ = inv f ≫ 0 := congrArg (fun k => inv f ≫ k) h1
    _ = 0 := comp_zero

end OMA.P_mo_45421_R1_H4

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry Opposite in
open OMA.S_mo_45421 (ringCatSheaf) in
open OMA.P_mo_45421_R1_H4 in
theorem OMA.solution : OMA.R_mo_45421_R1.H4 := by
  classical
  intro X hne hss M hM hnz
  by_contra hall
  have hall' : ∀ p : M ⟶ SheafOfModules.free (R := ringCatSheaf X) Unit, p = 0 := by
    intro p
    by_contra hp
    exact hall ⟨p, hp⟩
  apply hnz
  -- every morphism from `M` to the unit module vanishes
  have hunit : ∀ p : M ⟶ SheafOfModules.unit (ringCatSheaf X), p = 0 := fun p =>
    eq_zero_of_split p (SheafOfModules.ιFree (R := ringCatSheaf X) ())
      (Sigma.desc (fun _ : Unit => 𝟙 (SheafOfModules.unit (ringCatSheaf X))))
      (Sigma.ι_desc (fun _ : Unit => 𝟙 (SheafOfModules.unit (ringCatSheaf X))) ())
      (hall' (p ≫ SheafOfModules.ιFree (R := ringCatSheaf X) ()))
  obtain ⟨d, hd⟩ := hM.exists_isLocallyFreeData
  obtain ⟨x⟩ := hne
  obtain ⟨i, hi⟩ : ∃ i, ∀ V : Opens X, V ≤ d.X i := by
    obtain ⟨V, f, hf, hxV⟩ := d.coversTop ⊤ x trivial
    obtain ⟨i, ⟨g⟩⟩ := hf
    refine ⟨i, fun W y hy => ?_⟩
    rw [Subsingleton.elim y x]
    exact g.le hxV
  have hiso : IsIso (d.generators i).π := hd.isIso i
  -- every morphism from the restriction of `M` to the unit module vanishes
  have hq : ∀ q : M.over (d.X i) ⟶ SheafOfModules.unit ((ringCatSheaf X).over (d.X i)), q = 0 := by
    intro q
    obtain ⟨p, hp⟩ := exists_lift (d.X i) hi M q
    exact hp (hunit p)
  -- hence the free module is zero
  have hι : ∀ j : (d.generators i).I,
      SheafOfModules.ιFree (R := (ringCatSheaf X).over (d.X i)) j = 0 := by
    intro j
    let pj : SheafOfModules.free (R := (ringCatSheaf X).over (d.X i)) (d.generators i).I ⟶
        SheafOfModules.unit ((ringCatSheaf X).over (d.X i)) :=
      Sigma.desc (fun k => if k = j then 𝟙 _ else 0)
    have h1 : SheafOfModules.ιFree (R := (ringCatSheaf X).over (d.X i)) j ≫ pj = 𝟙 _ :=
      (Sigma.ι_desc (fun k : (d.generators i).I =>
        if k = j then 𝟙 (SheafOfModules.unit ((ringCatSheaf X).over (d.X i))) else 0) j).trans
        (if_pos rfl)
    have h2 : pj = 0 :=
      eq_zero_of_inv_comp (d.generators i).π pj (hq (inv (d.generators i).π ≫ pj))
    exact incl_zero_of_proj_zero _ pj h1 h2
  have hfree : 𝟙 (SheafOfModules.free (R := (ringCatSheaf X).over (d.X i)) (d.generators i).I) = 0 := by
    apply Sigma.hom_ext
    intro j
    exact (Category.comp_id _).trans ((hι j).trans comp_zero.symm)
  have hover : 𝟙 (M.over (d.X i)) = 0 := id_zero_of_iso (d.generators i).π hfree
  have hid : 𝟙 M = 0 := by
    apply over_faithful (d.X i) hi
    exact ((SheafOfModules.overFunctor (ringCatSheaf X) (d.X i)).map_id M).trans hover
  exact (IsZero.iff_id_eq_zero M).mpr hid
