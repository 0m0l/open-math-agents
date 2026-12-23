import OMAStatements.S_mo_503402
import Mathlib
open CategoryTheory CategoryTheory.Limits
open OMA.S_mo_503402
open scoped ZeroObject
noncomputable section
private abbrev pt := Grpd.of (Discrete Unit)
private abbrev two := Grpd.of (Discrete Bool)
private def Z (G : Grpd.{0,0}) : Chn := ⟨Opposite.op G, (Functor.const G).obj (0 : ChAb)⟩
private lemma initUniq (X : Chn) (f g : Z pt ⟶ X) : f = g := by
  have hb : f.base = g.base := by
    apply Quiver.Hom.unop_inj
    change (_ : X.base.unop ⥤ Discrete Unit) = _
    exact Functor.punit_ext' f.base.unop g.base.unop
  apply Grothendieck.ext f g hb
  apply NatTrans.ext
  funext i
  apply (isZero_zero ChAb).eq_of_src
private def pick (b : Bool) : Z two ⟶ Z pt := by
  let k : pt ⟶ two := (Functor.const pt).obj (Discrete.mk b)
  refine ⟨k.op, ?_⟩
  change (Functor.const pt).obj (0 : ChAb) ⟶ _
  exact 𝟙 ((Functor.const ↑pt).obj 0)
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503402.main) := by
  rintro ⟨hp, h⟩
  let A := Z pt
  let F := prod.functor.obj A
  letI : F.IsLeftAdjoint := h A
  have eqp : (prod.fst : A ⨯ A ⟶ A) = prod.snd := by
    apply ((Adjunction.ofIsLeftAdjoint F).homEquiv A A).injective
    apply initUniq
  have hh : pick true = pick false := calc
    _ = prod.lift (pick true) (pick false) ≫ (prod.fst : A ⨯ A ⟶ A) := (prod.lift_fst _ _).symm
    _ = _ := by rw [eqp, prod.lift_snd]
  have hb := congrArg (fun f : Z two ⟶ Z pt => ((show pt ⥤ two from f.base.unop).obj (Discrete.mk ())).as) hh
  exact Bool.noConfusion (show true = false from hb)
