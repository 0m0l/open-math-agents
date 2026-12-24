import OMAStatements.S_mo_325314

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OMA.S_mo_325314

universe u

namespace OMA.P_mo_325314

noncomputable section

private def fieldTop (L : Type u) [Field L] :
    (nonemptyOpens (Spec (CommRingCat.of L))).FullSubcategoryᵒᵖ :=
  op ⟨⊤, ⟨(⊥ : PrimeSpectrum L), trivial⟩⟩

private def fieldTopTerminal (L : Type u) [Field L] : IsTerminal (fieldTop L) := by
  have eqTop (j : (nonemptyOpens (Spec (CommRingCat.of L))).FullSubcategoryᵒᵖ) :
      j = fieldTop L := by
    apply (congrArg op : j.unop = (fieldTop L).unop → _)
    apply ObjectProperty.FullSubcategory.ext
    ext y
    constructor
    · intro _
      trivial
    · intro _
      obtain ⟨x, hx⟩ := j.unop.property
      have hy : x = y := Subsingleton.elim (α := PrimeSpectrum L) x y
      exact hy ▸ hx
  refine IsTerminal.ofUniqueHom (fun j => eqToHom (eqTop j)) ?_
  intro j f
  apply Quiver.Hom.unop_inj
  apply ObjectProperty.hom_ext
  apply Subsingleton.elim

private def fieldCocone (L : Type u) [Field L] :
    Cocone (sections (Spec (CommRingCat.of L))) :=
  (coconeOfDiagramTerminal (fieldTopTerminal L) _).extend (Scheme.ΓSpecIso _).hom

set_option maxHeartbeats 1500000 in
private lemma fieldCocone_top (L : Type u) [Field L] :
    (fieldCocone L).ι.app (fieldTop L) = (Scheme.ΓSpecIso (CommRingCat.of L)).hom := by
  let F := sections (Spec (CommRingCat.of L))
  have ht : (fieldTopTerminal L).from (fieldTop L) = 𝟙 (fieldTop L) :=
    (fieldTopTerminal L).hom_ext _ _
  let g : F.obj (fieldTop L) ⟶ CommRingCat.of L :=
    (Scheme.ΓSpecIso (CommRingCat.of L)).hom
  have h₁ : F.map ((fieldTopTerminal L).from (fieldTop L)) ≫ g =
      F.map (𝟙 (fieldTop L)) ≫ g :=
    congrArg (fun f => F.map f ≫ g) ht
  have h₂ : F.map (𝟙 (fieldTop L)) ≫ g = 𝟙 (F.obj (fieldTop L)) ≫ g :=
    congrArg (fun f => f ≫ g) (F.map_id (fieldTop L))
  exact h₁.trans (h₂.trans (Category.id_comp g))

set_option maxHeartbeats 1500000 in
private def fieldModel (k L : Type u) [Field k] [Field L] [Algebra k L] : Model k L where
  scheme := Spec (CommRingCat.of L)
  toBase := Spec.map (CommRingCat.ofHom (algebraMap k L))
  topNonempty := ⟨(⊥ : PrimeSpectrum L), trivial⟩
  functions := (fieldCocone L).ι
  isColimit := by
    change IsColimit (fieldCocone L)
    let F := sections (Spec (CommRingCat.of L))
    let e : F.obj (fieldTop L) ≅ CommRingCat.of L := Scheme.ΓSpecIso (CommRingCat.of L)
    haveI : IsIso e.hom := inferInstance
    exact IsColimit.extendIso e.hom (colimitOfDiagramTerminal (fieldTopTerminal L) F)
  baseComm := by
    let f := CommRingCat.ofHom (algebraMap k L)
    change (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (Spec.map f).appTop ≫
      (fieldCocone L).ι.app (fieldTop L) = f
    have ht := fieldCocone_top L
    calc
      _ = (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (Spec.map f).appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of L)).hom :=
        congrArg (fun g => (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (Spec.map f).appTop ≫ g) ht
      _ = _ := by rw [Scheme.ΓSpecIso_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private lemma fieldModel_legTop (k L : Type u) [Field k] [Field L] [Algebra k L] :
    (fieldModel k L).leg ⊤ (fieldModel k L).topNonempty = (Scheme.ΓSpecIso (CommRingCat.of L)).hom :=
  fieldCocone_top L

set_option maxHeartbeats 1500000 in
private lemma ratFunc_essFiniteType (k : Type u) [Field k] :
    Algebra.EssFiniteType k (RatFunc k) := by
  have h : (⊤ : IntermediateField k (RatFunc k)).FG := by
    refine ⟨({RatFunc.X} : Finset (RatFunc k)), ?_⟩
    rw [Finset.coe_singleton]
    exact RatFunc.adjoin_X
  exact IntermediateField.fg_top_iff.mp h

private def infinity (k : Type u) [Field k] : RelativeValuation k (RatFunc k) := by
  classical
  refine ⟨(RatFunc.inftyValuation k).valuationSubring, ?_⟩
  intro a
  rw [Valuation.mem_valuationSubring_iff, RatFunc.algebraMap_eq_C]
  by_cases ha : a = 0
  · simp [ha]
  · rw [RatFunc.inftyValuation.C k ha]

private lemma not_mem_infinity (k : Type u) [Field k] :
    (RatFunc.X : RatFunc k) ∉ (infinity k).val := by
  classical
  change ¬ RatFunc.inftyValuation k RatFunc.X ≤ 1
  rw [not_le, RatFunc.inftyValuation.X]
  calc
    1 = WithZero.exp (0 : ℤ) := WithZero.exp_zero.symm
    _ < WithZero.exp (1 : ℤ) := WithZero.exp_lt_exp.mpr Int.zero_lt_one

set_option maxHeartbeats 1500000 in
private lemma noInitial (k : Type u) [Field k] (M : Model k (RatFunc k))
    (hM : RealizesZR M) :
    ¬ ∃ f : M.scheme ⟶ (fieldModel k (RatFunc k)).scheme,
        RespectsModel M (fieldModel k (RatFunc k)) f := by
  classical
  rintro ⟨f, hf⟩
  obtain ⟨_, hfTop⟩ := hf.2 ⊤ (fieldModel k (RatFunc k)).topNonempty
  have hcomp : f.appTop ≫ M.leg ⊤ M.topNonempty =
      (Scheme.ΓSpecIso (CommRingCat.of (RatFunc k))).hom :=
    hfTop.trans (fieldModel_legTop k (RatFunc k))
  let x := (Scheme.ΓSpecIso (CommRingCat.of (RatFunc k))).inv RatFunc.X
  have hx : M.leg ⊤ M.topNonempty (f.appTop x) = RatFunc.X := by
    have h := congrArg (fun g : Γ(Spec (CommRingCat.of (RatFunc k)), ⊤) ⟶
      CommRingCat.of (RatFunc k) => g x) hcomp
    change M.leg ⊤ M.topNonempty (f.appTop x) =
      (Scheme.ΓSpecIso (CommRingCat.of (RatFunc k))).hom x at h
    exact h.trans (Iso.inv_hom_id_apply _ _)
  letI : TopologicalSpace (RelativeValuation k (RatFunc k)) := zrTopology k (RatFunc k)
  obtain ⟨e, he⟩ := hM
  obtain ⟨i, hi⟩ := he (infinity k)
  have hleg : M.leg ⊤ M.topNonempty =
      M.scheme.presheaf.germ ⊤ (e.symm (infinity k)) trivial ≫ i.hom ≫
        CommRingCat.ofHom (infinity k).val.toSubring.subtype :=
    hi ⊤ trivial
  have hmem : M.leg ⊤ M.topNonempty (f.appTop x) ∈ (infinity k).val := by
    rw [hleg]
    exact (i.hom (M.scheme.presheaf.germ ⊤ (e.symm (infinity k)) trivial (f.appTop x))).property
  rw [hx] at hmem
  exact not_mem_infinity k hmem

set_option maxHeartbeats 1500000 in
private theorem not_universal : ¬ (type_of% @OMA.S_mo_325314.main.{u}) := by
  intro h
  let k := ULift.{u} ℚ
  obtain ⟨M, hM, hU⟩ := @h k (RatFunc k) _ _ _ (ratFunc_essFiniteType k)
  obtain ⟨f, hf, _⟩ := hU (fieldModel k (RatFunc k))
  exact noInitial k M hM ⟨f, hf⟩

end

end OMA.P_mo_325314

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325314.main) :=
  OMA.P_mo_325314.not_universal
