import OMAStatements.S_mo_135738
import Mathlib

-- Problem: mo-135738
-- Upstream: https://mathoverflow.net/questions/135738
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_135738
open OMA.S_mo_135738

def forward (X : MooreDSpace) (Y : MultipointedDSpace) (f : DSpaceHom (normalize X) Y) :
    MooreDSpaceHom X (denormalize Y) where
  toFun := f.toFun
  continuous_toFun := f.continuous_toFun
  map_states := f.map_states
  map_paths := by
    intro p hp
    let r := Reparam.scale zero_lt_one p.len_pos
    refine ⟨_, f.map_paths (p.toUnit r) ⟨p,hp,r,rfl⟩, Reparam.scale p.len_pos zero_lt_one, ?_⟩
    funext t
    apply congrArg f.toFun
    apply congrArg p.toFun
    apply Subtype.ext
    dsimp [r, Reparam.scale, MoorePath.postcomp]
    field_simp [p.len_pos.ne']

def backward (X : MooreDSpace) (Y : MultipointedDSpace) (f : MooreDSpaceHom X (denormalize Y)) :
    DSpaceHom (normalize X) Y where
  toFun := f.toFun
  continuous_toFun := f.continuous_toFun
  map_states := f.map_states
  map_paths := by
    rintro _ ⟨p,hp,r,rfl⟩
    obtain ⟨q,hq,s,hs⟩ := f.map_paths p hp
    have e : (p.toUnit r).postcomp f.toFun f.continuous_toFun = q.reparam (r.comp s) := by
      have ext : ∀ a b : UnitPath Y.Carrier, a.toFun = b.toFun → a = b := by
        rintro ⟨_,_⟩ ⟨_,_⟩ rfl
        rfl
      apply ext
      exact funext fun t => congrFun hs (r.toFun t)
    exact e.symm ▸ Y.reparam_closed q hq (r.comp s)

def space (T : Type) (P : Prop) : MooreDSpace where
  Carrier := T
  top := ⊤
  states := Set.univ
  paths := fun _ => P
  endpoints_mem _ _ := ⟨trivial,trivial⟩
  reparam_closed _ h _ := h
  concat_closed _ h _ _ _ := h

abbrev A := space Bool False
abbrev B := space Bool True
abbrev Q := space Unit True

def f : MooreDSpaceHom A B :=
  ⟨id, continuous_id, fun _ _ => trivial, fun _ _ => trivial⟩
def g : MooreDSpaceHom A B :=
  ⟨fun _ => false, continuous_const, fun _ _ => trivial, fun _ _ => trivial⟩
def q : MooreDSpaceHom B Q :=
  ⟨fun _ => (), continuous_const, fun _ _ => trivial, fun _ _ => trivial⟩
def i : MooreDSpaceHom Q B :=
  ⟨fun _ => false, continuous_const, fun _ _ => trivial, fun _ _ => trivial⟩

lemma extM {X Y} (a b : MooreDSpaceHom X Y) (h : ∀ x, a.toFun x = b.toFun x) : a = b := by
  cases a
  cases b
  congr 1
  exact funext h

lemma coeq : IsCoequalizerMoore f g q := by
  refine ⟨rfl, ?_⟩
  intro Z h he
  refine ⟨i.comp h, extM _ _ (fun x => congrArg (fun k : MooreDSpaceHom A Z => k.toFun x) he.symm), ?_⟩
  intro u hu
  apply extM
  rintro ⟨⟩
  exact congrArg (fun k : MooreDSpaceHom B Z => k.toFun false) hu

def target : Flow where
  States := Unit
  Path _ _ := Bool
  top _ _ := ⊤
  comp x _ := x
  continuous_comp := continuous_top
  comp_assoc _ _ _ := rfl

def mark (U : ForgetfulFlowLift) : FlowHom (U.obj B) target where
  mapState _ := ()
  mapPath {a _} _ := a.val
  continuous_mapPath := continuous_top
  map_comp _ _ := rfl

def liftEx : ForgetfulFlowLift where
  pathTop _ _ _ := ⊤
  continuous_concat _ _ _ _ := continuous_top
  continuous_map _ _ _ := continuous_top

lemma equal (U : ForgetfulFlowLift) :
    (U.map f).comp (mark U) = (U.map g).comp (mark U) := by
  have aux : ∀ a b : FlowHom (U.obj A) target, a = b := by
    rintro ⟨s,m,_,_⟩ ⟨t,n,_,_⟩
    have e : s = t := funext fun _ => @Subsingleton.elim Unit _ _ _
    subst t
    congr 1
    funext x y p
    exact False.elim p.2.1
  apply aux

def loop (b : Bool) : MoorePathBetween B ⟨b,trivial⟩ ⟨b,trivial⟩ :=
  ⟨⟨1,zero_lt_one,fun _ => b,continuous_const⟩, trivial,rfl,rfl⟩

lemma fail (U : ForgetfulFlowLift) (u : FlowHom (U.obj Q) target)
    (hu : (U.map q).comp u = mark U) : False := by
  have e (b : Bool) := congrArg (fun k : FlowHom (U.obj B) target =>
    (k.mapPath (loop b) : Bool)) hu
  exact Bool.false_ne_true ((e false).symm.trans (e true))

lemma noAdj (U : ForgetfulFlowLift) : ¬ HasRightAdjoint U := by
  rintro ⟨R,t,s,st,ts,nat⟩
  have he : f.comp (t B target (mark U)) = g.comp (t B target (mark U)) := by
    rw [← nat, ← nat, equal]
  obtain ⟨u,hu,_⟩ := coeq.2 _ he
  apply fail U (s Q target u)
  have ht : t Q target (s Q target u) = u := ts Q target u
  rw [← st B target ((U.map q).comp (s Q target u)), nat, ht, hu, st]

end OMA.Aux_mo_135738

open OMA.Aux_mo_135738

theorem OMA.solution : type_of% @OMA.S_mo_135738.main := by
  refine ⟨⟨forward, backward, fun _ _ _ => rfl, fun _ _ _ => rfl, ?_⟩, ?_, ⟨liftEx⟩⟩
  · intros
    rfl
  · intro U
    refine ⟨⟨A,B,Q,f,g,q,coeq,?_⟩, noAdj U⟩
    intro h
    obtain ⟨u,hu,_⟩ := h.2 (mark U) (equal U)
    exact fail U u hu
