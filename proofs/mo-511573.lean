import OMAStatements.S_mo_511573
import Mathlib

-- Problem: mo-511573
-- Upstream: https://mathoverflow.net/questions/511573
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_511573
open CategoryTheory Limits Opposite OMA.S_mo_511573

variable {I : Type} [LinearOrder I]

def tail (i : I) : Submodule ℤ (I →₀ ℤ) where
  carrier := {x | ∀ k, k < i → x k = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy k hk
    simp [hx k hk, hy k hk]
  smul_mem' := by
    intro a x hx k hk
    simp [hx k hk]

noncomputable def A (i : I) : FreeAb :=
  ⟨AddCommGrpCat.of (tail i), by
    change Module.Free ℤ ↥(tail i)
    have he : tail i = Finsupp.supported ℤ ℤ (Set.Ici i) := by
      ext x
      rw [Finsupp.mem_supported']
      change (∀ k, k < i → x k = 0) ↔ _
      simp
    rw [he]
    exact Module.Free.of_equiv (Finsupp.supportedEquivFinsupp (Set.Ici i)).symm⟩

noncomputable def D (I : Type) [LinearOrder I] : I ⥤ FreeAbᵒᵖ where
  obj i := op (A i)
  map {i j} u := Quiver.Hom.op (ObjectProperty.homMk
    (AddCommGrpCat.ofHom (Submodule.inclusion (show tail j ≤ tail i from
      fun _ hx k hk => hx k (hk.trans_le (leOfHom u)))).toAddMonoidHom))
  map_id _ := rfl
  map_comp _ _ := rfl

def val {i : I} (x : (A i).obj) : I →₀ ℤ :=
  (show ↥(tail i) from x).val

lemma vanishes [NoMaxOrder I] (c : Cocone (D I)) (i : I) (x : c.pt.unop.obj) :
    (c.ι.app i).unop.hom x = 0 := by
  apply Subtype.ext
  apply Finsupp.ext
  intro k
  obtain ⟨j,hj⟩ := exists_gt (max i k)
  have e := congrArg (fun f : (D I).obj i ⟶ c.pt => val (i := i) (f.unop.hom x))
    (c.w (homOfLE ((le_max_left i k).trans hj.le)))
  change val (i := j) ((c.ι.app j).unop.hom x) = val (i := i) ((c.ι.app i).unop.hom x) at e
  change val (i := i) ((c.ι.app i).unop.hom x) k = 0
  rw [← e]
  exact (show ↥(tail j) from (c.ι.app j).unop.hom x).property k
    ((le_max_right i k).trans_lt hj)

noncomputable def test (Q : FreeAbᵒᵖ) (i : I) (q : Q.unop.obj) : Q ⟶ (D I).obj i :=
  Quiver.Hom.op (ObjectProperty.homMk (AddCommGrpCat.ofHom
    ((Finsupp.linearCombination ℤ (fun _ : I => q)).comp (tail i).subtype).toAddMonoidHom))

lemma trivial (κ : Cardinal.{0}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory FreeAbᵒᵖ κ]
    (Q : FreeAbᵒᵖ) [IsCardinalPresentable Q κ] : Subsingleton Q.unop.obj := by
  let J := κ.ord.ToType
  have : NoMaxOrder J := Cardinal.noMaxOrder (Cardinal.IsRegular.aleph0_le Fact.out)
  have := HasCardinalFilteredColimits.hasColimitsOfShape FreeAbᵒᵖ κ J
  have := isFiltered_of_isCardinalFiltered J κ
  obtain ⟨i⟩ := IsFiltered.nonempty (C := J)
  constructor
  intro a b
  let c := colimit.cocone (D J)
  have h : test Q i a ≫ c.ι.app i = test Q i b ≫ c.ι.app i := by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    apply ConcreteCategory.hom_ext
    intro x
    change (test Q i a).unop.hom ((c.ι.app i).unop.hom x) =
      (test Q i b).unop.hom ((c.ι.app i).unop.hom x)
    rw [vanishes, map_zero, map_zero]
  obtain ⟨j,u,e⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ
    (colimit.isColimit (D J)) (test Q i a) (test Q i b) h
  let y : ↥(tail j) := ⟨Finsupp.single j 1, fun k hk => Finsupp.single_eq_of_ne hk.ne⟩
  have r := congrArg (fun f : Q ⟶ (D J).obj j => f.unop.hom y) e
  change Finsupp.linearCombination ℤ (fun _ : J => a) (Finsupp.single j 1) =
    Finsupp.linearCombination ℤ (fun _ : J => b) (Finsupp.single j 1) at r
  simpa using r

lemma unique (κ : Cardinal.{0}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory FreeAbᵒᵖ κ]
    (X : FreeAbᵒᵖ) (f g : X ⟶ X) : f = g := by
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_generator FreeAbᵒᵖ κ
  obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape X
  apply p.isColimit.hom_ext
  intro j
  have : IsCardinalPresentable (p.diag.obj j) κ :=
    hP.le_isCardinalPresentable _ (p.prop_diag_obj j)
  have := trivial κ (p.diag.obj j)
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  apply ConcreteCategory.hom_ext
  intro x
  exact Subsingleton.elim _ _

end OMA.Aux_mo_511573

open CategoryTheory Opposite OMA.S_mo_511573

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_511573.main) := by
  intro h
  obtain ⟨κ, _, _⟩ := IsAccessibleCategory.exists_cardinal.{0} FreeAbᵒᵖ
  let X : FreeAb := ⟨AddCommGrpCat.of ℤ, by change Module.Free ℤ ℤ; infer_instance⟩
  let z : X ⟶ X := ObjectProperty.homMk (AddCommGrpCat.ofHom (0 : ℤ →+ ℤ))
  have e := OMA.Aux_mo_511573.unique κ (op X) (𝟙 _) z.op
  have r := congrArg (fun f : op X ⟶ op X => f.unop.hom (1 : ℤ)) e
  exact one_ne_zero (show (1 : ℤ) = 0 from r)
