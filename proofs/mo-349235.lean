import OMAStatements.S_mo_349235
import Mathlib

-- Problem: mo-349235
-- Upstream: https://mathoverflow.net/questions/349235
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_349235
namespace OMA.Aux_mo_349235
variable {I C : Cat} {G : GroupPresheaf C} {T : C.Obj}
  {F : ∀ P : C.Obj, GAction C G P → C.Hom P T → Prop}
  {P Q R : GTorsor F} {D : GDiagram I C G}

def rev (a : TorsorIso P Q) : TorsorIso Q P where
  hom := a.inv.inv
  inv := ⟨a.hom, a.inv.inv_hom, a.inv.hom_inv⟩
  «over» := by rw [← a.over, ← C.assoc, a.inv.inv_hom, C.id_comp]
  equiv := by
    intro U g x
    have e := a.equiv g (C.comp x a.inv.inv)
    rw [C.assoc, a.inv.inv_hom, C.comp_id] at e
    rw [← e, C.assoc, a.inv.hom_inv, C.comp_id]

def joinIso (a : TorsorIso P Q) (b : TorsorIso Q R) : TorsorIso P R where
  hom := C.comp a.hom b.hom
  inv := ⟨C.comp b.inv.inv a.inv.inv, by
    rw [C.assoc, ← C.assoc b.hom, b.inv.hom_inv, C.id_comp, a.inv.hom_inv], by
    rw [C.assoc, ← C.assoc a.inv.inv, a.inv.inv_hom, C.id_comp, b.inv.inv_hom]⟩
  «over» := by rw [C.assoc, b.over, a.over]
  equiv := by
    intro U g x
    rw [← C.assoc, a.equiv, b.equiv, C.assoc]

theorem cancelIso (a : TorsorIso P Q) {X : C.Obj} {f g : C.Hom Q.P X}
    (h : C.comp a.hom f = C.comp a.hom g) : f = g := by
  have e := congrArg (C.comp a.inv.inv) h
  rwa [← C.assoc, ← C.assoc, a.inv.inv_hom, C.id_comp, C.id_comp] at e

theorem trivialize (H : IsCofiltered I) (Y : TwoLimObj F D) (o : I.Obj) :
    ∃ t : ∀ i, TorsorIso (Y.obj o).torsor (Y.obj i).torsor,
      ∀ {i j} (u : I.Hom i j), C.comp (t i).hom (Y.trans u).hom = (t j).hom := by
  have par : ∀ {i j} (u v : I.Hom i j), (Y.trans u).hom = (Y.trans v).hom := by
    intro i j u v
    obtain ⟨k,w,e⟩ := H.equalize u v
    apply cancelIso (Y.trans w)
    rw [← Y.trans_comp, ← Y.trans_comp, e]
  have ex (i : I.Obj) : ∃ t : TorsorIso (Y.obj o).torsor (Y.obj i).torsor,
      ∀ {k} (a : I.Hom k o) (b : I.Hom k i),
        C.comp (Y.trans a).hom t.hom = (Y.trans b).hom := by
    obtain ⟨l,⟨p⟩,⟨q⟩⟩ := H.span o i
    let t := joinIso (rev (Y.trans p)) (Y.trans q)
    have ht : C.comp (Y.trans p).hom t.hom = (Y.trans q).hom := by
      change C.comp _ (C.comp (Y.trans p).inv.inv _) = _
      rw [← C.assoc, (Y.trans p).inv.hom_inv, C.id_comp]
    refine ⟨t, ?_⟩
    intro k a b
    obtain ⟨m,⟨r⟩,⟨s⟩⟩ := H.span k l
    apply cancelIso (Y.trans r)
    rw [← C.assoc, ← Y.trans_comp, par (I.comp r a) (I.comp s p),
      Y.trans_comp, C.assoc, ht, ← Y.trans_comp, ← Y.trans_comp]
    exact par _ _
  let t := fun i => (ex i).choose
  have ht (i : I.Obj) {k} (a : I.Hom k o) (b : I.Hom k i) : C.comp (Y.trans a).hom (t i).hom = (Y.trans b).hom := (ex i).choose_spec a b
  refine ⟨t, ?_⟩
  intro i j u
  obtain ⟨k,⟨a⟩,⟨b⟩⟩ := H.span o i
  apply cancelIso (Y.trans a)
  rw [← C.assoc, ht i a b, ← Y.trans_comp, ht j a (I.comp b u)]

def discrete (D : GDiagram boolCat C G) (A : ∀ i, QuotObj F (D.act i)) :
    TwoLimObj F D where
  obj := A
  trans := by
    intro i j u
    cases u.down
    exact ⟨C.id _, ⟨C.id _, C.id_comp _, C.id_comp _⟩, C.id_comp _,
      fun g x => by rw [C.comp_id, C.comp_id]⟩
  trans_map := by
    intro i j u
    cases u.down
    change C.comp (C.id _) _ = C.comp _ (D.map (boolCat.id i))
    rw [D.map_id, C.id_comp, C.comp_id]
  trans_id := fun _ => rfl
  trans_comp := by
    intro i j k u v
    cases u.down
    cases v.down
    exact (C.id_comp _).symm

end OMA.Aux_mo_349235
open OMA.Aux_mo_349235

theorem OMA.solution : type_of% @OMA.S_mo_349235.main := by
  constructor
  · intro I C G D L H
    let a {U : C.Obj} (g : G.val U) (x : C.Hom U L.pt) :=
      L.lift (fun i => (D.act i).act g (C.comp x (L.proj i))) (by
        intro i j u
        rw [D.map_equiv u, C.assoc, L.comm])
    have ap {U : C.Obj} (g : G.val U) (x : C.Hom U L.pt) (i : I.Obj) :
        C.comp (a g x) (L.proj i) = (D.act i).act g (C.comp x (L.proj i)) :=
      L.lift_proj _ _ _
    let X : GAction C G L.pt := {
      act := a
      act_one := by
        intro U x
        apply L.lift_unique
        intro i
        rw [ap, (D.act i).act_one]
      act_mul := by
        intro U g h x
        apply L.lift_unique
        intro i
        rw [ap, ap, ap, (D.act i).act_mul]
      act_nat := by
        intro V U u g x
        apply L.lift_unique
        intro i
        rw [C.assoc, ap, ap, (D.act i).act_nat, C.assoc] }
    have hp : ∀ i, IsEquivariant X (D.act i) (L.proj i) := fun i {_} g x => ap g x i
    refine ⟨X, hp, ?_, ?_⟩
    · intro Z hz U g x
      apply L.lift_unique
      intro i
      rw [hp, hz]
    intro T F
    obtain ⟨o⟩ := H.nonempty
    refine ⟨fun _ _ _ _ h => h o, ?_, ?_⟩
    · intro A B β
      let f : ∀ _ : I.Obj, C.Hom A.torsor.P B.torsor.P := fun i => (β.comp i).iso.hom
      have eq {i j} (u : I.Hom i j) : f i = f j := by
        have h : C.comp (f i) (C.id _) = C.comp (C.id _) (f j) := β.compat u
        rwa [C.comp_id, C.id_comp] at h
      have same (i : I.Obj) : f o = f i := by
        obtain ⟨k,⟨p⟩,⟨q⟩⟩ := H.span o i
        exact (eq p).symm.trans (eq q)
      refine ⟨⟨(β.comp o).iso, ?_⟩, same⟩
      change C.comp (f o) B.map = A.map
      apply L.lift_unique
      intro i
      rw [C.assoc, same i]
      exact (β.comp i).comm
    · intro Y
      obtain ⟨t, ht⟩ := trivialize H Y o
      let c := fun i => C.comp (t i).hom (Y.obj i).map
      have hc : ∀ {i j} (u : I.Hom i j), C.comp (c i) (D.map u) = c j := by
        intro i j u
        unfold c
        rw [C.assoc, ← Y.trans_map, ← C.assoc, ht]
      have he : IsEquivariant (Y.obj o).torsor.act X (L.lift c hc) := by
        intro U g x
        apply L.lift_unique
        intro i
        rw [C.assoc, hp, C.assoc x, L.lift_proj]
        unfold c
        rw [← C.assoc, (t i).equiv, (Y.obj i).map_equiv, C.assoc]
      refine ⟨⟨(Y.obj o).torsor, L.lift c hc, he⟩,
        ⟨⟨fun i => ⟨t i, (L.lift_proj c hc i).symm⟩, ?_⟩⟩⟩
      intro i j u
      exact (ht u).trans (C.id_comp (t j).hom).symm
  · intro C G D L X hp T F A B h
    let Z : ∀ i : Bool, QuotObj F (D.act i) := fun i => Bool.rec A B i
    refine ⟨discrete D Z, ?_⟩
    rintro W ⟨e⟩
    exact h ⟨joinIso (rev (e.comp false).iso) (e.comp true).iso⟩
