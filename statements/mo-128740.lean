import Mathlib

/-!
Source: https://mathoverflow.net/questions/128740

The main question asks for a homotopy-theoretic obstruction to a presheaf
construction on sheaves yielding a sheaf. For any abelian-group-valued
presheaf `P`, the augmented Čech complex of each open cover has two
obstruction groups. Its degree −1 cohomology is the kernel of restriction.
Its degree 0 cohomology is the group of compatible families modulo
restrictions of sections on the union. The claim is that `P` is a sheaf
if and only if both groups vanish for every cover.

This applies to the underlying abelian presheaf of the sectionwise tensor
product in the question and to presheaf colimits of sheaves of modules.
-/

namespace OMA.S_mo_128740

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat

universe u

noncomputable section

variable {X : TopCat.{u}} (P : Presheaf AddCommGrpCat.{u} X)
  {ι : Type u} (U : ι → Opens X)

/-- The augmentation restricts a section on the union to each open set. -/
def restriction :
    P.obj (op (iSup U)) ⟶ AddCommGrpCat.of (∀ i, P.obj (op (U i))) :=
  AddCommGrpCat.ofHom
    { toFun := fun s i => P.map (Opens.leSupr U i).op s
      map_zero' := by
        funext i
        exact map_zero (P.map (Opens.leSupr U i).op).hom
      map_add' := by
        intro a b
        funext i
        exact map_add (P.map (Opens.leSupr U i).op).hom a b }

/-- The degree zero differential takes differences on pairwise intersections. -/
def difference :
    AddCommGrpCat.of (∀ i, P.obj (op (U i))) ⟶
      AddCommGrpCat.of (∀ i j, P.obj (op (U i ⊓ U j))) :=
  AddCommGrpCat.ofHom
    { toFun := fun s i j =>
        P.map (Opens.infLELeft (U i) (U j)).op (s i) -
          P.map (Opens.infLERight (U i) (U j)).op (s j)
      map_zero' := by ext i j; simp
      map_add' := by intro a b; ext i j; simp [map_add]; abel }

/-- The first three terms of the augmented Čech complex. -/
def augmentedCech : ShortComplex AddCommGrpCat.{u} :=
  ShortComplex.mk (restriction P U) (difference P U) (by
    ext s i j
    change P.map (Opens.infLELeft (U i) (U j)).op
        (P.map (Opens.leSupr U i).op s) -
      P.map (Opens.infLERight (U i) (U j)).op
        (P.map (Opens.leSupr U j).op s) = 0
    rw [sub_eq_zero]
    have h : (Opens.leSupr U i).op ≫ (Opens.infLELeft (U i) (U j)).op =
        (Opens.leSupr U j).op ≫ (Opens.infLERight (U i) (U j)).op :=
      Subsingleton.elim _ _
    exact (ConcreteCategory.congr_hom (P.map_comp _ _) s).symm.trans
      ((congrArg (fun f => P.map f s) h).trans
        (ConcreteCategory.congr_hom (P.map_comp _ _) s)))

/-- Both obstruction groups vanish on every open cover exactly when `P` is a sheaf. -/
theorem main : P.IsSheaf ↔
    ∀ (ι : Type u) (U : ι → Opens X),
      IsZero (kernel (augmentedCech P U).f) ∧ IsZero (augmentedCech P U).homology := by
  sorry

end

end OMA.S_mo_128740
