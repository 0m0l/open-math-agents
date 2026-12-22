import OMAStatements.S_mo_103218

open CategoryTheory PartialOrder Opposite Limits OMA.S_mo_103218

namespace OMA.P_mo_103218

lemma nerve_inj {A B : PartOrd.{0}} {f g : A ⟶ B}
    (h : PartOrd.nerveFunctor.map f = PartOrd.nerveFunctor.map g) : f = g := by
  apply PartOrd.ext
  intro x
  have hh := congrArg (fun k : PartOrd.nerveFunctor.obj A ⟶ PartOrd.nerveFunctor.obj B =>
    nerveEquiv (k.app (op (SimplexCategory.mk 0)) (nerveEquiv.symm x))) h
  exact hh

noncomputable def toPart {A B : PartOrd.{0}}
    (f : PartOrd.nerveFunctor.obj A ⟶ PartOrd.nerveFunctor.obj B) : A ⟶ B :=
  PartOrd.ofHom ((show A ⥤ B from (nerveFunctor.preimage (X := Cat.of A) (Y := Cat.of B) f).toFunctor).toOrderHom)

lemma toPart_fac {A B : PartOrd.{0}}
    (f : PartOrd.nerveFunctor.obj A ⟶ PartOrd.nerveFunctor.obj B) :
    PartOrd.nerveFunctor.map (toPart f) = f := by
  have h : PartOrd.nerveFunctor.map (toPart f) =
      nerveFunctor.map (nerveFunctor.preimage (X := Cat.of A) (Y := Cat.of B) f) := by
    apply congrArg (fun F : A ⥤ B => nerveMap F)
    exact OrderHom.equivFunctor.right_inv _
  exact h.trans (nerveFunctor.map_preimage (X := Cat.of A) (Y := Cat.of B) f)

noncomputable def simplexMap {P : PartOrd.{0}} {n : SimplexCategory}
    (f : (uliftYoneda.{0} : SimplexCategory ⥤ SSet.{0}).obj n ⟶ PartOrd.nerveFunctor.obj P) :
    SimplexCategory.toPartOrd.obj n ⟶ P :=
  toPart (stdNerveIso.inv.app n ≫ f)

lemma simplexMap_fac {P : PartOrd.{0}} {n : SimplexCategory}
    (f : (uliftYoneda.{0} : SimplexCategory ⥤ SSet.{0}).obj n ⟶ PartOrd.nerveFunctor.obj P) :
    PartOrd.nerveFunctor.map (simplexMap f) = stdNerveIso.inv.app n ≫ f :=
  toPart_fac _

lemma simplexMap_comp {P : PartOrd.{0}} {m n : SimplexCategory}
    (g : m ⟶ n) (f : (uliftYoneda.{0} : SimplexCategory ⥤ SSet.{0}).obj n ⟶ PartOrd.nerveFunctor.obj P) :
    simplexMap ((uliftYoneda.{0} : SimplexCategory ⥤ SSet.{0}).map g ≫ f) =
      SimplexCategory.toPartOrd.map g ≫ simplexMap f := by
  apply nerve_inj
  rw [Functor.map_comp, simplexMap_fac, simplexMap_fac]
  erw [← Category.assoc, ← stdNerveIso.inv.naturality g]

noncomputable def chainCocone (P : PartOrd.{0}) :
    CostructuredArrow.proj (uliftYoneda.{0} : SimplexCategory ⥤ SSet.{0}) (PartOrd.nerveFunctor.obj P) ⋙ SimplexCategory.sd.{0} ⟶
      (CategoryTheory.Functor.const (CostructuredArrow (uliftYoneda.{0} : SimplexCategory ⥤ SSet.{0}) (PartOrd.nerveFunctor.obj P))).obj (PartOrd.nerveFunctor.obj (PartOrd.nonemptyFiniteChainsFunctor.obj P)) where
  app s := PartOrd.nerveFunctor.map (PartOrd.nonemptyFiniteChainsFunctor.map (simplexMap s.hom))
  naturality s t g := by
    change PartOrd.nerveFunctor.map (PartOrd.nonemptyFiniteChainsFunctor.map
      (SimplexCategory.toPartOrd.map g.left)) ≫
      PartOrd.nerveFunctor.map (PartOrd.nonemptyFiniteChainsFunctor.map (simplexMap t.hom)) =
      PartOrd.nerveFunctor.map (PartOrd.nonemptyFiniteChainsFunctor.map (simplexMap s.hom)) ≫ 𝟙 _
    rw [Category.comp_id, ← Functor.map_comp, ← Functor.map_comp, ← simplexMap_comp]
    rw [CostructuredArrow.w g]

noncomputable def sdUnit : SimplexCategory.sd.{0} ⟶
    (uliftYoneda.{0} : SimplexCategory ⥤ SSet.{0}) ⋙ SSet.sd :=
  SSet.stdSimplex.sdIso.inv

instance : SSet.sd.IsLeftKanExtension sdUnit :=
  inferInstanceAs (SSet.sd.IsLeftKanExtension SSet.stdSimplex.sdIso.inv)

noncomputable def sdColimit (P : PartOrd.{0}) :=
  Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension SSet.sd sdUnit
    (PartOrd.nerveFunctor.obj P)

noncomputable def comparison (P : PartOrd.{0}) :
    SSet.sd.obj (PartOrd.nerveFunctor.obj P) ⟶
      PartOrd.nerveFunctor.obj (PartOrd.nonemptyFiniteChainsFunctor.obj P) :=
  (sdColimit P).homEquiv.symm (chainCocone P)

lemma comparison_fac (P : PartOrd.{0}) :
    comparison P ≫ PartOrd.nerveFunctor.map (maxNat.app P) =
      lastVertexAt (PartOrd.nerveFunctor.obj P) := by
  let h := sdColimit P
  apply h.hom_ext'
  intro n f
  change sdUnit.app n ≫ SSet.sd.map f ≫ comparison P ≫
    PartOrd.nerveFunctor.map (maxNat.app P) = sdUnit.app n ≫ SSet.sd.map f ≫ lastVertexAt _ 
  have hh := h.comp_homEquiv_symm (chainCocone P) (CostructuredArrow.mk f)
  change sdUnit.app n ≫ SSet.sd.map f ≫ comparison P =
    _ at hh
  rw [← Category.assoc (SSet.sd.map f), ← Category.assoc, hh]
  change PartOrd.nerveFunctor.map (PartOrd.nonemptyFiniteChainsFunctor.map (simplexMap f)) ≫
    PartOrd.nerveFunctor.map (maxNat.app P) =
    sdUnit.app n ≫ SSet.sd.map f ≫ lastVertexAt _
  rw [← Functor.map_comp, maxNat.naturality, Functor.map_comp]
  change PartOrd.nerveFunctor.map (maxNat.app (SimplexCategory.toPartOrd.obj n)) ≫
    PartOrd.nerveFunctor.map (simplexMap f) = _
  erw [simplexMap_fac]
  erw [lastVertex.naturality f, ← Category.assoc]
  change _ = SSet.stdSimplex.sdIso.inv.app n ≫ lastVertexAt (SSet.stdSimplex.obj n) ≫ f
  have hfac := Functor.descOfIsLeftKanExtension_fac_app SSet.sd
    SSet.stdSimplex.sdIso.inv (𝟭 SSet.{0}) standardLast n
  change SSet.stdSimplex.sdIso.inv.app n ≫ lastVertexAt (SSet.stdSimplex.obj n) =
    PartOrd.nerveFunctor.map (maxNat.app (SimplexCategory.toPartOrd.obj n)) ≫
      stdNerveIso.inv.app n at hfac
  exact (congrArg (fun k : SimplexCategory.sd.obj n ⟶ SSet.stdSimplex.obj n => k ≫ f)
    hfac.symm).trans (Category.assoc _ _ _)

end OMA.P_mo_103218

open OMA.P_mo_103218

theorem OMA.solution : type_of% @OMA.S_mo_103218.main := by
  let P : PartOrd.{0} := PartOrd.of (Finset (Fin 2))
  let Q := PartOrd.nonemptyFiniteChainsFunctor.obj P
  let X := PartOrd.nerveFunctor.obj P
  let Y := PartOrd.nerveFunctor.obj Q
  let m : Cat.of Q ⟶ Cat.of P := (chainMaxHom P).toFunctor.toCatHom
  let e : SSet.hoFunctor.obj X ≅ Cat.of P := nerveFunctorCompHoFunctorIso.app (Cat.of P)
  let e' : SSet.hoFunctor.obj Y ≅ Cat.of Q := nerveFunctorCompHoFunctorIso.app (Cat.of Q)
  refine ⟨X, ?_⟩
  rintro ⟨lift, hlift⟩
  let s : Cat.of P ⟶ Cat.of Q := e.inv ≫ lift ≫
    SSet.hoFunctor.map (lastVertexAt (SSet.sd.obj X)) ≫
    SSet.hoFunctor.map (comparison P) ≫ e'.hom
  have hs : s ≫ m = 𝟙 (Cat.of P) := by
    change (e.inv ≫ lift ≫ SSet.hoFunctor.map (lastVertexAt (SSet.sd.obj X)) ≫
      SSet.hoFunctor.map (comparison P) ≫ e'.hom) ≫ m = _
    have h := nerveFunctorCompHoFunctorIso.hom.naturality m
    change SSet.hoFunctor.map (PartOrd.nerveFunctor.map (maxNat.app P)) ≫ e.hom =
      e'.hom ≫ m at h
    repeat' erw [Category.assoc]
    erw [← h, ← SSet.hoFunctor.map_comp_assoc (comparison P)
      (PartOrd.nerveFunctor.map (maxNat.app P)), comparison_fac,
      ← SSet.hoFunctor.map_comp_assoc (lastVertexAt (SSet.sd.obj X)) (lastVertexAt X)]
    erw [← Category.assoc lift, hlift, Category.id_comp, Iso.inv_hom_id]
  let a : P := {0}
  let b : P := {1}
  let c : P := {0, 1}
  have hm (x : P) : chainMax (s.toFunctor.obj x) = x := by
    exact congrArg (fun f : Cat.of P ⟶ Cat.of P => f.toFunctor.obj x) hs
  have ha : a ∈ (s.toFunctor.obj c).finset := by
    have h := chainMax_mem (s.toFunctor.obj a)
    rw [hm] at h
    exact ((show P ⥤ Q from s.toFunctor).monotone (show a ≤ c by decide)) h
  have hb : b ∈ (s.toFunctor.obj c).finset := by
    have h := chainMax_mem (s.toFunctor.obj b)
    rw [hm] at h
    exact ((show P ⥤ Q from s.toFunctor).monotone (show b ≤ c by decide)) h
  exact (show ¬ (a ≤ b ∨ b ≤ a) by decide)
    ((s.toFunctor.obj c).comparable ⟨a, ha⟩ ⟨b, hb⟩)
