import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
open Finset BK BK.State

private def ZeroMinimum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ [HasOreCatalog] (hG : Host G) {F : FirstFamily G} {M : MarkMatching G}
    (I : MarkIndexing F M) {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s : State G} (hAd : I.Admissible H root)
    (hGeom : I.FullSupportGeometry H root base) (hs : I.ReducedState H root base s),
    s.isolatedO5Total = 0

private def PreserveFromZero {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ [HasOreCatalog] {J : SimpleGraph V} [DecidableRel J.Adj] (h1 : DensityH1) (hG : Host G)
    {F : FirstFamily G} {M : MarkMatching G} (K : MarkIndexing F M)
    {H : Bool → Finset V} {root base s t : State G}
    (hs : K.ReducedState H root base s) (ht : K.BalancedState H root base t)
    (hzero : s.isolatedO5Total = 0)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    {x y : V} (hx : x ∈ S) (h5 : (nb J S x).card = 5)
    (hShare : ∀ u v, u ∈ s.left → v ∈ s.left →
      s.ReleasableLeft u → s.ReleasableLeft v → G.Adj u v →
      nb G s.right u = nb G s.right v)
    (hd : s.DirectReplacement t x y) (hyQ : y ∈ nb G s.right x)
    (hContact : ∃ v ∈ (ordinary G s.left).erase x, G.Adj y v),
    K.ReducedState H root base t ∧ red G t.left = red G s.left

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], ZeroMinimum G

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], PreserveFromZero G

theorem main : H1 → H2 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro zero preserve V _ _ G _ _ density host J _ F M I H ha tips root base s t had geom hs ht
    S crit sub shore x y hx h5 move hyQ contact
  exact preserve G density host I hs ht (zero G host I ha tips had geom hs)
    crit sub shore hx h5 (geom.1 s hs.1.1 false) move hyQ contact

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
