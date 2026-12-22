import OMAStatements.S_mo_364204
import Mathlib

-- Problem: mo-364204
-- Upstream: https://mathoverflow.net/questions/364204
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_364204
open OMA.S_mo_364204

abbrev groupOf (M : AbGroup) : AddCommGroup M.G where
  zero := M.zero
  add := M.add
  neg := M.neg
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := M.add_zero
  add_comm := M.add_comm
  neg_add_cancel a := (M.add_comm _ _).trans (M.add_neg a)
  nsmul := @nsmulRec M.G ⟨M.zero⟩ ⟨M.add⟩
  zsmul := @zsmulRec M.G ⟨M.zero⟩ ⟨M.add⟩ ⟨M.neg⟩ (@nsmulRec M.G ⟨M.zero⟩ ⟨M.add⟩)

lemma rearr (M : AbGroup) (a b c d : M.G) :
    M.add (M.add a b) c = d ↔ M.add a c = M.add d (M.neg b) := by
  let _ := groupOf M
  change a + b + c = d ↔ a + c = d + -b
  rw [← sub_eq_add_neg, eq_sub_iff_add_eq, add_right_comm]

lemma cancel (M : AbGroup) (a b : M.G) :
    M.add (M.neg a) b = M.zero ↔ a = b := by
  let _ := groupOf M
  change -a + b = 0 ↔ a = b
  rw [neg_add_eq_zero]

variable {C : SmallCat} {A B D : ChainDiagram C}
variable (u : ChainNatTrans B D) (α : ChainNatTrans A D)

def splitCone (h : FunctorialNullHomotopy (ChainNatTrans.comp (coneIncl u) α)) :
    Σ β : ChainNatTrans A B, FunctorialHomotopy α (ChainNatTrans.comp u β) :=
  ⟨{
    app := fun X => {
      f := fun n => {
        toFun := fun x => (((h.atObj X).h n).toFun x).2
        map_zero := congrArg Prod.snd ((h.atObj X).h n).map_zero
        map_add := fun a b => congrArg Prod.snd (((h.atObj X).h n).map_add a b)
        map_neg := fun a => congrArg Prod.snd (((h.atObj X).h n).map_neg a)
      }
      comm := fun n x => (cancel ((B.obj X).deg n) _ _).mp
        (congrArg Prod.snd ((h.atObj X).atSucc n x))
    }
    nat := fun f n x => congrArg Prod.snd (h.nat f n x)
  }, {
    atObj := fun X => {
      s := fun n => {
        toFun := fun x => (((h.atObj X).h n).toFun x).1
        map_zero := congrArg Prod.fst ((h.atObj X).h n).map_zero
        map_add := fun a b => congrArg Prod.fst (((h.atObj X).h n).map_add a b)
        map_neg := fun a => congrArg Prod.fst (((h.atObj X).h n).map_neg a)
      }
      at0 := fun x => by
        let M := (D.obj X).deg 0
        rw [← M.add_zero (((D.obj X).d 0).toFun _)]
        apply (rearr M _ _ _ _).mp
        rw [M.add_zero]
        exact (h.atObj X).at0 x
      atSucc := fun n x => (rearr ((D.obj X).deg (n+1)) _ _ _ _).mp
        (congrArg Prod.fst ((h.atObj X).atSucc n x))
    }
    nat := fun f n x => congrArg Prod.fst (h.nat f n x)
  }⟩

def joinCone (p : Σ β : ChainNatTrans A B, FunctorialHomotopy α (ChainNatTrans.comp u β)) :
    FunctorialNullHomotopy (ChainNatTrans.comp (coneIncl u) α) where
  atObj X := {
    h := fun n => {
      toFun := fun x => (((p.2.atObj X).s n).toFun x, ((p.1.app X).f n).toFun x)
      map_zero := Prod.ext ((p.2.atObj X).s n).map_zero ((p.1.app X).f n).map_zero
      map_add := fun a b => Prod.ext (((p.2.atObj X).s n).map_add a b)
        (((p.1.app X).f n).map_add a b)
      map_neg := fun a => Prod.ext (((p.2.atObj X).s n).map_neg a)
        (((p.1.app X).f n).map_neg a)
    }
    at0 := fun x => by
      dsimp only [coneDiagram, mappingCone, ChainNatTrans.comp, ChainMap.comp, coneIncl]
      rw [(p.2.atObj X).at0]
      dsimp only [ChainNatTrans.comp, ChainMap.comp]
      let M := (D.obj X).deg 0
      rw [M.add_assoc, M.add_comm (M.neg _), M.add_neg, M.add_zero]
    atSucc := fun n x => Prod.ext
      ((rearr ((D.obj X).deg (n+1)) _ _ _ _).mpr ((p.2.atObj X).atSucc n x))
      ((cancel ((B.obj X).deg n) _ _).mpr ((p.1.app X).comm n x))
  }
  nat := fun f n x => Prod.ext (p.2.nat f n x) (p.1.nat f n x)

lemma distribute (M : AbGroup) (a b c d : M.G) :
    M.add (M.add a b) (M.neg (M.add c d)) =
    M.add (M.add a (M.neg c)) (M.add b (M.neg d)) := by
  let _ := groupOf M
  change a + b + -(c + d) = a + -c + (b + -d)
  abel

lemma flipNeg (M : AbGroup) (a b : M.G) :
    M.add (M.neg a) (M.neg (M.neg b)) = M.neg (M.add a (M.neg b)) := by
  let _ := groupOf M
  change -a + -(-b) = -(a + -b)
  abel

variable (τ : ChainNatTrans A D) (h : ∀ X, ChainNullHomotopy (τ.app X))

def defect {X Y : C.Obj} (f : C.Hom X Y) : Shift1Map (A.obj X) (D.obj Y) where
  g n := {
    toFun := fun x => ((D.obj Y).deg (n+1)).add
      (((D.map f).f (n+1)).toFun (((h X).h n).toFun x))
      (((D.obj Y).deg (n+1)).neg (((h Y).h n).toFun (((A.map f).f n).toFun x)))
    map_zero := by simp only [AbHom.map_zero, AbGroup.add_neg]
    map_add := fun a b => by simp only [AbHom.map_add, distribute]
    map_neg := fun a => by simp only [AbHom.map_neg, flipNeg]
  }
  at0 x := by
    dsimp only
    rw [AbHom.map_add, AbHom.map_neg, ChainMap.comm, (h X).at0, (h Y).at0,
      τ.nat, AbGroup.add_neg]
  atSucc n x := by
    dsimp only
    rw [AbHom.map_add, AbHom.map_neg, (D.map f).comm, ← (A.map f).comm,
      ← distribute, ← AbHom.map_add, (h X).atSucc, (h Y).atSucc, τ.nat, AbGroup.add_neg]

def trivialHom (M N : AbGroup) : AbHom M N where
  toFun _ := N.zero
  map_zero := rfl
  map_add _ _ := (N.zero_add _).symm
  map_neg _ := (N.zero_add _).symm.trans (N.add_neg _) |>.symm

lemma pointwise (x y : ArrowCat.Obj) (φ : ChainMap (cexA.obj x) (cexD.obj y)) :
    Nonempty (ChainNullHomotopy φ) := by
  cases y
  · exact ⟨⟨fun _ => trivialHom _ _, fun _ => rfl, fun _ _ => rfl⟩⟩
  cases x
  · refine ⟨⟨fun _ => trivialHom _ _, fun _ => rfl, ?_⟩⟩
    intro n a
    cases n
    · exact (φ.f 1).map_zero.symm
    · rfl
  · refine ⟨⟨fun n => ?_, fun _ => rfl, ?_⟩⟩
    · cases n
      · exact φ.f 1
      · exact trivialHom _ _
    · intro n a
      cases n
      · exact Int.zero_add ((φ.f 1).toFun a)
      · rfl

def arrow : ArrowCat.Hom false true := ⟨Or.inl rfl⟩

lemma impossibleVal (z : Int) (a : 0 + z = 1) (b : 0 = z) : False := by
  omega

end OMA.Aux_mo_364204

open OMA.S_mo_364204 OMA.Aux_mo_364204

theorem OMA.solution : type_of% @OMA.S_mo_364204.main := by
  refine ⟨?_, ⟨?_, ?_⟩, pointwise, ?_, ?_, ?_⟩
  · intro C A B D u α
    exact ⟨splitCone u α, joinCone u α, fun _ => rfl, fun _ => rfl⟩
  · intro C A D τ h
    refine ⟨fun f => defect τ h f, fun _ _ _ => rfl, ?_, ?_⟩
    · intro X n x
      simp only [defect, ChainDiagram.map_id, AbGroup.add_neg]
    · intro X Y Z g f n x
      dsimp only [defect]
      let M := (D.obj Z).deg (n+1)
      rw [D.map_comp, A.map_comp, AbHom.map_add, AbHom.map_neg,
        M.add_assoc, ← M.add_assoc (M.neg _), M.add_comm (M.neg _), M.add_neg, M.zero_add]
  · intro C A D τ hp hv
    let h := fun X => Classical.choice (hp X)
    refine ⟨⟨h, ?_⟩⟩
    intro X Y f
    obtain ⟨k⟩ := hv X Y (defect τ h f)
    exact ⟨k.k, k.at0, k.atSucc⟩
  · rintro ⟨H⟩
    obtain ⟨k, hk, _⟩ := H.coh arrow
    let z : Int := ((H.atObj true).h 0).toFun (1 : Int)
    have b : (0 : Int) = 0 + -z := hk (1 : Int)
    exact impossibleVal z ((H.atObj true).atSucc 0 (1 : Int)) (by omega)
  · rintro ⟨H⟩
    exact impossibleVal (((H.atObj true).h 0).toFun (1 : Int))
      ((H.atObj true).atSucc 0 (1 : Int)) (H.nat arrow 0 (1 : Int))
  · rintro ⟨β, ⟨H⟩⟩
    exact impossibleVal (((H.atObj true).s 0).toFun (1 : Int))
      ((H.atObj true).atSucc 0 (1 : Int)) (H.nat arrow 0 (1 : Int))
