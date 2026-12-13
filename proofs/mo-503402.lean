import OMAStatements.S_mo_503402

open OMA.S_mo_503402
open CategoryTheory CategoryTheory.Limits
open ZeroObject

namespace OMA.P_mo_503402

noncomputable def zobj (T : Grpd.{0, 0}) : Chn :=
  ⟨Opposite.op T, (Functor.const T).obj (0 : ChAb)⟩

noncomputable def zhom {T : Grpd.{0, 0}} {Y : Chn}
    (f : Y.base.unop ⥤ T) : zobj T ⟶ Y where
  base := Quiver.Hom.op f
  fiber := by
    change (f ⋙ (Functor.const T).obj (0 : ChAb)) ⟶ Y.fiber
    exact (CategoryTheory.Functor.isZero (f ⋙ (Functor.const T).obj (0 : ChAb))
      (fun _ => isZero_zero ChAb)).to_ (Y.fiber : Y.base.unop ⥤ ChAb)

abbrev U := Grpd.of (Discrete Unit)
abbrev D := Grpd.of (Discrete Bool)

lemma to_unit_eq {C : Type} [Category.{0} C] (f g : C ⥤ Discrete Unit) : f = g := by
  exact CategoryTheory.Functor.ext (F := f) (G := g)
    (fun _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)

lemma unit_unique (Y : Chn) (f g : zobj U ⟶ Y) : f = g := by
  have hb : f.base = g.base := by
    apply Quiver.Hom.unop_inj
    change (f.base.unop : Y.base.unop ⥤ U) = g.base.unop
    exact to_unit_eq (f.base.unop : Y.base.unop ⥤ Discrete Unit) g.base.unop
  apply Grothendieck.ext f g hb
  change _ = _
  apply NatTrans.ext
  funext x
  apply (isZero_zero ChAb).eq_of_src

noncomputable def arrow (b : Bool) : zobj D ⟶ zobj U :=
  zhom ((Functor.const U).obj (⟨b⟩ : Discrete Bool))

lemma arrows_ne : arrow true ≠ arrow false := by
  intro h
  have hh := congrArg (fun f : zobj D ⟶ zobj U =>
    ((f.base.unop : U ⥤ D).obj (⟨()⟩ : Discrete Unit)).as) h
  change true = false at hh
  contradiction

end OMA.P_mo_503402

open OMA.P_mo_503402

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503402.main) := by
  intro H
  obtain ⟨hp, ha⟩ := H
  letI : HasFiniteProducts Chn := hp
  letI := ha (zobj D)
  let adj := Adjunction.ofIsLeftAdjoint (prod.functor.obj (zobj D))
  let a := arrow true
  let b := arrow false
  let p : zobj D ⟶ zobj D ⨯ zobj U := prod.lift (𝟙 _) a
  let q : zobj D ⨯ zobj U ⟶ zobj D := prod.fst
  have he : q ≫ a = q ≫ b := by
    apply (adj.homEquiv (zobj U) (zobj U)).injective
    apply unit_unique
  have hd : a = b := by
    have h := congrArg (fun f => p ≫ f) he
    simpa only [p, q, ← Category.assoc, prod.lift_fst, Category.id_comp] using h
  exact arrows_ne hd
