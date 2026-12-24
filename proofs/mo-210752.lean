import OMAStatements.S_mo_210752

open OMA.S_mo_210752

namespace OMA.P_mo_210752

theorem sufficient (R : ReedyFramedCosimplicialModel) (X : R.CosimpObj)
    (h : R.IsReedyFibrant X) : R.base.IsWeakEquiv (R.totToHolim X) :=
  R.Tot_ken_brown _ h (R.fibrantRepl_isReedyFibrant X) (R.fibrantReplMap_weq X)

theorem obstruction (R : ReedyFramedCosimplicialModel) (X Y : R.CosimpObj)
    (f : R.CosimpHom X Y) (hy : R.IsReedyFibrant Y) (hf : R.IsLevelwiseWeq f) :
    R.base.IsWeakEquiv (R.TotMap f) ↔ R.base.IsWeakEquiv (R.totToHolim X) := by
  have hnat := R.fibrantRepl_nat f
  have hl : R.IsLevelwiseWeq (R.fibrantReplFun f) := by
    apply R.lweq_of_comp_right (R.fibrantReplMap_weq X)
    rw [← hnat]
    exact R.lweq_comp hf (R.fibrantReplMap_weq Y)
  have hg := R.Tot_ken_brown (R.fibrantReplFun f)
    (R.fibrantRepl_isReedyFibrant X) (R.fibrantRepl_isReedyFibrant Y) hl
  have hk := sufficient R Y hy
  have hn := congrArg (fun m => R.TotMap m) hnat
  rw [R.TotMap_comp, R.TotMap_comp] at hn
  change R.base.IsWeakEquiv (R.TotMap (R.fibrantReplMap Y)) at hk
  change R.base.IsWeakEquiv (R.TotMap f) ↔
    R.base.IsWeakEquiv (R.TotMap (R.fibrantReplMap X))
  constructor
  · intro h
    apply R.base.weq_of_comp_left hg
    rw [← hn]
    exact R.base.weq_comp h hk
  · intro h
    apply R.base.weq_of_comp_left hk
    rw [hn]
    exact R.base.weq_comp h hg

def toPt (G : ReflGraph) : ReflGraphHom G ptGraph where
  mapV _ := ()
  mapE _ := ()
  map_src _ := rfl
  map_tgt _ := rfl
  map_refl _ := rfl

theorem toPt_weq (G : ReflGraph) (v : G.V) (h : ∀ a b : pi0 G, a = b) :
    ReflGraphModel.IsWeakEquiv (toPt G) := by
  constructor
  · intro a b _
    exact h a b
  · intro b
    induction b using Quot.ind with
    | _ w =>
      cases w
      exact ⟨Quot.mk (GraphAdj G) v, rfl⟩

theorem delta_connected (a b : pi0 delta1Graph) : a = b := by
  have h : Quot.mk (GraphAdj delta1Graph) false = Quot.mk (GraphAdj delta1Graph) true :=
    Quot.sound ⟨Delta1Edge.e01, rfl, rfl⟩
  induction a using Quot.ind with
  | _ u =>
    induction b using Quot.ind with
    | _ v =>
      cases u <;> cases v
      · rfl
      · exact h
      · exact h.symm
      · rfl

theorem tree_connected (a b : pi0 treeGraph) : a = b :=
  treeZigZagCosimp.s0_weq.1 a b (delta_connected _ _)

theorem noVert (t : Tot1Vert treeZigZagCosimp) : False := by
  obtain ⟨x, e, hs, ht, hm⟩ := t
  change Bool at x
  change TreeEdge at e
  cases x <;> cases e <;> simp [treeZigZagCosimp, treeGraph, treeD0, treeD1,
    treeS0, delta1Graph] at hs ht hm

theorem notFibrant : ¬ IsReedyFibrant1 treeZigZagCosimp := by
  intro h
  obtain ⟨e, hs, ht, hm⟩ := (h false).1
  exact noVert ⟨false, e, hs, ht, hm⟩

def treeToPt : Cosimp1Hom treeZigZagCosimp constPtCosimp where
  f0 := toPt delta1Graph
  f1 := toPt treeGraph
  comm_d0 := rfl
  comm_d1 := rfl
  comm_s0 := rfl

def holimVert : (ZigZagCosimpModel.holim treeZigZagCosimp).V :=
  ⟨false, Delta1Edge.refl0, rfl, rfl, rfl⟩

end OMA.P_mo_210752

open OMA.P_mo_210752

theorem OMA.solution : type_of% @OMA.S_mo_210752.main := by
  refine ⟨sufficient, obstruction, ?_, ?_⟩
  · intro S X h
    exact S.Real_ken_brown _ (S.cofibrantRepl_isReedyCofibrant X) h (S.cofibrantReplMap_weq X)
  · have hp : ZigZagCosimpModel.IsReedyFibrant constPtCosimp :=
      ZigZagCosimpModel.fibrantRepl_isReedyFibrant constPtCosimp
    refine ⟨hp, sufficient _ _ hp, ⟨treeToPt, ?_⟩, notFibrant, noVert,
      ⟨holimVert, trivial⟩, ?_⟩
    · exact ⟨toPt_weq _ false delta_connected, toPt_weq _ TreeVert.v0L tree_connected⟩
    · intro h
      obtain ⟨a, _⟩ := h.2 (Quot.mk _ holimVert)
      induction a using Quot.ind with
      | _ t => exact noVert t
