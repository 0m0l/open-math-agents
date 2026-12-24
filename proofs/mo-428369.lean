import OMAStatements.S_mo_428369
import Mathlib.Tactic

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SSet MonoidalCategory

namespace OMA.S_mo_428369

private def allVertices (A : Type) : SSet.{0} where
  obj m := (Fin (m.unop.len + 1) → A)
  map f := TypeCat.ofHom (fun x i => x (f.unop.toOrderHom i))
  map_id _ := rfl
  map_comp _ _ := rfl

private def fromVertices {A : Type} {Y : SSet.{0}} (f : Y _⦋0⦌ → A) :
    Y ⟶ allVertices A where
  app m := TypeCat.ofHom (fun y i => f (Y.map (SimplexCategory.const _ _ i).op y))
  naturality {m n} g := by
    apply ConcreteCategory.hom_ext _ _
    intro y
    funext i
    change f (Y.map (SimplexCategory.const _ n.unop i).op (Y.map g y)) =
      f (Y.map (SimplexCategory.const _ m.unop (g.unop.toOrderHom i)).op y)
    rw [← SimplexCategory.const_comp, op_comp, Functor.map_comp]
    rfl

private theorem fromVertices_zero {A : Type} {Y : SSet.{0}} (f : Y _⦋0⦌ → A)
    (y : Y _⦋0⦌) : (fromVertices f).app _ y 0 = f y := by
  change f (Y.map (SimplexCategory.const _ _ 0).op y) = f y
  simp

private theorem hom_ext_zero {A : Type} {Y : SSet.{0}}
    {f g : Y ⟶ allVertices A} (h : ∀ y : Y _⦋0⦌, f.app _ y 0 = g.app _ y 0) :
    f = g := by
  ext m : 1
  apply ConcreteCategory.hom_ext _ _
  intro y
  funext i
  let p := (SimplexCategory.const ⦋0⦌ m.unop i).op
  have hf := congrFun (f.naturality_apply p y) 0
  have hg := congrFun (g.naturality_apply p y) 0
  exact hf.symm.trans ((h (Y.map p y)).trans hg)

private theorem vertex_extension {A : Type} [Inhabited A] {Y Z : SSet.{0}} (i : Y ⟶ Z)
    (hi : Function.Injective (i.app (op ⦋0⦌))) (f : Y ⟶ allVertices A) :
    ∃ g : Z ⟶ allVertices A, i ≫ g = f := by
  classical
  let values : Z _⦋0⦌ → A := fun z =>
    if hz : ∃ y, i.app (op ⦋0⦌) y = z then f.app (op ⦋0⦌) hz.choose 0 else default
  refine ⟨fromVertices values, hom_ext_zero ?_⟩
  intro y
  change (fromVertices values).app _ (i.app _ y) 0 = f.app _ y 0
  rw [fromVertices_zero]
  have hex : ∃ y', i.app (op ⦋0⦌) y' = i.app (op ⦋0⦌) y := ⟨y, rfl⟩
  simp only [values, dif_pos hex, hi hex.choose_spec]

private theorem kan (A : Type) [Inhabited A] : KanComplex (allVertices A) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain ⟨g, hg⟩ := vertex_extension (horn (n+1) i).ι Subtype.val_injective hf.desc
  refine ⟨g, ?_⟩
  intro j hj
  rw [← horn.ι_ι i j hj, Category.assoc, hg]
  exact hf.ι_desc j hj

private theorem unique_arrow {Y : SSet.{0}} (f g : Y ⟶ allVertices PUnit) : f = g := by
  apply hom_ext_zero
  intro y
  exact Subsingleton.elim _ _

private def point : SSet.{0} := allVertices PUnit
private def interval : SSet.{0} := allVertices Bool

private def mark (b : Bool) : point ⟶ interval := fromVertices (fun _ => b)
private def collapse : interval ⟶ point := fromVertices (fun _ => PUnit.unit)

private theorem all_homotopic {A : Type} {Y : SSet.{0}} (f g : Y ⟶ allVertices A) :
    Nonempty (SSet.Homotopy f g) := by
  let values : (Y ⊗ Δ[1]) _⦋0⦌ → A := fun v =>
    if v.2 0 = 0 then f.app _ v.1 0 else g.app _ v.1 0
  refine ⟨{ h := fromVertices values, h₀ := ?_, h₁ := ?_, rel := ?_ }⟩
  · apply hom_ext_zero
    intro y
    change (fromVertices values).app _ (SSet.ι₀.app _ y) 0 = f.app _ y 0
    rw [fromVertices_zero]
    rfl
  · apply hom_ext_zero
    intro y
    change (fromVertices values).app _ (SSet.ι₁.app _ y) 0 = g.app _ y 0
    rw [fromVertices_zero]
    rfl
  · ext m x
    exact (show False from x.1.property).elim

private noncomputable def point_terminal : IsTerminal point :=
  @IsTerminal.ofUnique _ _ point (fun _ => ⟨⟨fromVertices (fun _ => PUnit.unit)⟩, fun f => unique_arrow f _⟩)

private def sameCone : PullbackCone (mark false) (mark false) :=
  PullbackCone.mk (𝟙 point) (𝟙 point) rfl

private noncomputable def sameCone_limit : IsLimit sameCone := by
  apply PullbackCone.IsLimit.mk _ (fun c => c.fst)
  · intro c
    simp
  · intro c
    exact unique_arrow _ _
  · intro c f _ _
    exact unique_arrow _ _

private theorem different_noCone (Y : SSet.{0}) (hy : Nonempty (Y _⦋0⦌))
    (f g : Y ⟶ point) : f ≫ mark false ≠ g ≫ mark true := by
  obtain ⟨y⟩ := hy
  intro h
  have hh := congrArg (fun z : Y ⟶ interval => z.app (op ⦋0⦌) y 0) h
  change (mark false).app _ (f.app _ y) 0 = (mark true).app _ (g.app _ y) 0 at hh
  change false = true at hh
  exact Bool.false_ne_true hh

end OMA.S_mo_428369

open OMA.S_mo_428369

theorem OMA.solution : type_of% @OMA.S_mo_428369.main := by
  exact ⟨point, interval, mark false, mark true, collapse,
    ⟨point_terminal⟩, kan _, kan _, unique_arrow _ _, unique_arrow _ _,
    all_homotopic _ _, all_homotopic _ _, ⟨sameCone, rfl, ⟨sameCone_limit⟩⟩,
    different_noCone⟩
