import OMAStatements.S_mo_135738
import Mathlib

namespace OMA.DFlow
open OMA.S_mo_135738

theorem unit_ext {X : Type} [TopologicalSpace X] :
    ∀ {a b : UnitPath X}, a.toFun = b.toFun → a = b := by
  rintro ⟨_, _⟩ ⟨_, _⟩ rfl
  rfl

theorem dhom_ext {X Y : MultipointedDSpace} :
    ∀ {a b : DSpaceHom X Y}, a.toFun = b.toFun → a = b := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl
  rfl

theorem mhom_ext {X Y : MooreDSpace} :
    ∀ {a b : MooreDSpaceHom X Y}, a.toFun = b.toFun → a = b := by
  rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ rfl
  rfl

/-! ### the adjunction -/

noncomputable def toA (X : MooreDSpace) (Y : MultipointedDSpace) (f : DSpaceHom (normalize X) Y) :
    MooreDSpaceHom X (denormalize Y) where
  toFun := f.toFun
  continuous_toFun := f.continuous_toFun
  map_states := f.map_states
  map_paths := by
    intro p hp
    have h1 : @MoorePath.toUnit X.Carrier X.top p (Reparam.scale zero_lt_one p.len_pos) ∈
        (normalize X).paths := ⟨p, hp, _, rfl⟩
    refine ⟨_, f.map_paths _ h1, Reparam.scale p.len_pos zero_lt_one, ?_⟩
    funext t
    refine congrArg (fun s => f.toFun (p.toFun s)) (Subtype.ext ?_)
    show t.1 = p.len / 1 * (1 / p.len * t.1)
    have h2 : p.len ≠ 0 := p.len_pos.ne'
    field_simp

def fromA (X : MooreDSpace) (Y : MultipointedDSpace) (g : MooreDSpaceHom X (denormalize Y)) :
    DSpaceHom (normalize X) Y where
  toFun := g.toFun
  continuous_toFun := g.continuous_toFun
  map_states := g.map_states
  map_paths := by
    rintro q ⟨p, hp, r, rfl⟩
    obtain ⟨q', hq', r', h⟩ := g.map_paths p hp
    have h2 := Y.reparam_closed q' hq' (r.comp r')
    have e : @UnitPath.postcomp X.Carrier Y.Carrier X.top Y.top
        (@MoorePath.toUnit X.Carrier X.top p r) g.toFun g.continuous_toFun =
        q'.reparam (r.comp r') := by
      apply unit_ext
      funext t
      exact congrFun h (r.toFun t)
    exact Eq.mpr (congrArg (fun z => z ∈ Y.paths) e) h2

/-! ### spaces without paths -/

def bare (C : Type) [t : TopologicalSpace C] (S : Set C) : MooreDSpace where
  Carrier := C
  top := t
  states := S
  paths := ∅
  endpoints_mem := fun _ h => False.elim h
  reparam_closed := fun _ h => False.elim h
  concat_closed := fun _ h => False.elim h

def bareHom {C : Type} [TopologicalSpace C] {S : Set C} {Y : MooreDSpace} (φ : C → Y.Carrier)
    (hφ : @Continuous C Y.Carrier _ Y.top φ) (hs : ∀ x ∈ S, φ x ∈ Y.states) :
    MooreDSpaceHom (bare C S) Y where
  toFun := φ
  continuous_toFun := hφ
  map_states := hs
  map_paths := fun _ h => False.elim h

abbrev AA : MooreDSpace := bare Unit ∅
abbrev BB : MooreDSpace := bare Bool Set.univ
abbrev QQ : MooreDSpace := bare Unit Set.univ

def ff : MooreDSpaceHom AA BB := bareHom (fun _ => false) continuous_const (fun _ h => False.elim h)
def gg : MooreDSpaceHom AA BB := bareHom (fun _ => true) continuous_const (fun _ h => False.elim h)
def qq : MooreDSpaceHom BB QQ := bareHom (fun _ => ()) continuous_const (fun _ _ => trivial)

theorem moore_coeq : IsCoequalizerMoore ff gg qq := by
  refine ⟨mhom_ext rfl, ?_⟩
  intro Z h hh
  have e : h.toFun false = h.toFun true := congrFun (congrArg MooreDSpaceHom.toFun hh) ()
  refine ⟨bareHom (fun _ => h.toFun false) continuous_const
    (fun _ _ => h.map_states false trivial), ?_, ?_⟩
  · apply mhom_ext
    funext b
    cases b
    · rfl
    · exact e
  · intro u' hu'
    apply mhom_ext
    funext x
    exact congrFun (congrArg MooreDSpaceHom.toFun hu') false

/-- Two states, exactly one path between any two of them. -/
def ZZ : Flow where
  States := Bool
  Path := fun _ _ => Unit
  top := fun _ _ => ⊤
  comp := fun _ _ => ()
  continuous_comp := continuous_top
  comp_assoc := fun _ _ _ => rfl

noncomputable def sep (U : ForgetfulFlowLift) : FlowHom (U.obj BB) ZZ where
  mapState := fun s : (BB.states : Set BB.Carrier) => s.1
  mapPath := fun _ => ()
  continuous_mapPath := continuous_top
  map_comp := fun _ _ => rfl

theorem from_empty (U : ForgetfulFlowLift) (Z : Flow) :
    ∀ F G : FlowHom (U.obj AA) Z, F = G := by
  have hE : ∀ s : (U.obj AA).States, False := fun s => (show (AA.states : Set AA.Carrier) from s).2
  rintro ⟨s1, p1, c1, m1⟩ ⟨s2, p2, c2, m2⟩
  have hs : s1 = s2 := funext fun x => (hE x).elim
  subst hs
  have hp : @p1 = @p2 := by
    funext α
    exact (hE α).elim
  subst hp
  rfl

theorem no_factor (U : ForgetfulFlowLift) (u : FlowHom (U.obj QQ) ZZ)
    (hu : FlowHom.comp (U.map qq) u = sep U) : False := by
  have h1 := congrArg FlowHom.mapState hu
  have a : u.mapState (⟨(), trivial⟩ : (QQ.states : Set QQ.Carrier)) = false :=
    congrFun h1 (⟨false, trivial⟩ : (BB.states : Set BB.Carrier))
  have b : u.mapState (⟨(), trivial⟩ : (QQ.states : Set QQ.Carrier)) = true :=
    congrFun h1 (⟨true, trivial⟩ : (BB.states : Set BB.Carrier))
  exact Bool.false_ne_true (a.symm.trans b)

theorem not_flow_coeq (U : ForgetfulFlowLift) :
    ¬ IsCoequalizerFlow (U.map ff) (U.map gg) (U.map qq) := by
  rintro ⟨_, H⟩
  obtain ⟨u, hu, _⟩ := H (sep U) (from_empty U ZZ _ _)
  exact no_factor U u hu

theorem no_right_adjoint (U : ForgetfulFlowLift) : ¬ HasRightAdjoint U := by
  rintro ⟨R, tA, fA, h1, h2, h3⟩
  have n1 := h3 ZZ ff (sep U)
  have n2 := h3 ZZ gg (sep U)
  have e : MooreDSpaceHom.comp ff (tA BB ZZ (sep U)) = MooreDSpaceHom.comp gg (tA BB ZZ (sep U)) :=
    n1.symm.trans ((congrArg (tA AA ZZ) (from_empty U ZZ _ _)).trans n2)
  obtain ⟨k, hk, _⟩ := moore_coeq.2 (tA BB ZZ (sep U)) e
  have n3 := h3 ZZ qq (fA QQ ZZ k)
  rw [h2, hk] at n3
  have n4 := congrArg (fA BB ZZ) n3
  rw [h1, h1] at n4
  exact no_factor U _ n4

end OMA.DFlow

theorem OMA.solution : type_of% @OMA.S_mo_135738.main := by
  refine ⟨⟨OMA.DFlow.toA, OMA.DFlow.fromA, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro X Y f
    exact OMA.DFlow.dhom_ext rfl
  · intro X Y g
    exact OMA.DFlow.mhom_ext rfl
  · intro X₁ X₂ Y₁ Y₂ u v f
    exact OMA.DFlow.mhom_ext rfl
  · intro U
    exact ⟨⟨_, _, _, OMA.DFlow.ff, OMA.DFlow.gg, OMA.DFlow.qq, OMA.DFlow.moore_coeq,
      OMA.DFlow.not_flow_coeq U⟩, OMA.DFlow.no_right_adjoint U⟩
  · exact ⟨{ pathTop := fun _ _ _ => ⊤
             continuous_concat := fun _ _ _ _ => continuous_top
             continuous_map := fun _ _ _ => continuous_top }⟩
