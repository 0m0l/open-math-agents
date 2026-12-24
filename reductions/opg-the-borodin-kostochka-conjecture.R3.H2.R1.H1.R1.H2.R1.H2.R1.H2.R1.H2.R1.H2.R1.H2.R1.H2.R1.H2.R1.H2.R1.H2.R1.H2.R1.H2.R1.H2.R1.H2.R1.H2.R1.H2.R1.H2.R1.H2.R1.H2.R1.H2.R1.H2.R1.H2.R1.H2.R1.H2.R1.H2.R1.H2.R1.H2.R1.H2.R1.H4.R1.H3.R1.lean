import OMAReductions.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

namespace BK
open Finset BK.State

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private noncomputable def State.fixed (s : State G) : Finset V :=
  ordinary G s.left \ s.releasables

private inductive ExclusionClosure (G : SimpleGraph V) (fixed domain : Finset V) (seed : V) : V → Prop
  | seed_mem (h : seed ∈ domain) : ExclusionClosure G fixed domain seed seed
  | fixed_step {u a : V} (hu : u ∈ domain) (hf : u ∈ fixed) (ha : G.Adj u a)
      (hPrev : ExclusionClosure G fixed domain seed a) : ExclusionClosure G fixed domain seed u
  | two_step {u a b : V} (hu : u ∈ domain) (hab : a ≠ b) (ha : G.Adj u a) (hb : G.Adj u b)
      (hPrev : ExclusionClosure G fixed domain seed a)
      (hPrev' : ExclusionClosure G fixed domain seed b) : ExclusionClosure G fixed domain seed u

end BK

namespace OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
open Finset BK BK.State BKMovePremises

private def ClosureLaw {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ [HasOreCatalog] {J : SimpleGraph V} [DecidableRel J.Adj] (h1 : DensityH1) (hG : Host G)
    {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    {H : Bool → Finset V} (ha : F.Anchors H) (hTips : F.MaximalTips H)
    {root base s t : State G} (hAd : I.Admissible H root)
    (hGeom : I.FullSupportGeometry H root base)
    {x y b u : V} (hm : I.DirectedMove H root base s t x y)
    (hxFree : s.FreeLeft x) (hyFree : t.FreeLeft y)
    {S : Finset V} (hJ : Critical4 J S) (hJG : J ≤ G) (hS : S ⊆ s.left)
    (hxS : x ∈ S) (hbS : b ∈ S.erase x) (hbR : b ∈ s.group (nb G s.right x))
    (hxu : G.Adj x u) (hyu : ¬ G.Adj y u) (huy : u ≠ y)
    (hClosure : ∀ v ∈ S.erase x, ExclusionClosure G s.fixed (S.erase x) u v),
    s.groupCarrier (nb G s.right x) ∉ I.usableGroups H root base t

private def O5NoReturn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ [HasOreCatalog] {J : SimpleGraph V} [DecidableRel J.Adj] (density : DensityH1) (host : Host G)
    {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    {H : Bool → Finset V} (ha : F.Anchors H) (tips : F.MaximalTips H)
    {root base s : State G} (had : I.Admissible H root)
    (geom : I.FullSupportGeometry H root base) (hs : I.OptimalState H root base s)
    {S : Finset V},
    J ≤ G → S ⊆ s.left → O5Copy J S →
    ∃ t x y, I.DirectedMove H root base s t x y ∧
      s.groupCarrier (nb G s.right x) ∉ I.usableGroups H root base t

private def LargeNoReturn {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ [HasOreCatalog] {J : SimpleGraph V} [DecidableRel J.Adj] (density : DensityH1) (host : Host G)
    {F : FirstFamily G} {M : MarkMatching G} (I : MarkIndexing F M)
    {H : Bool → Finset V} (ha : F.Anchors H) (tips : F.MaximalTips H)
    {root base s : State G} (had : I.Admissible H root)
    (geom : I.FullSupportGeometry H root base) (hs : I.OptimalState H root base s)
    {S : Finset V},
    J ≤ G → S ⊆ s.left → Critical4 J S → FiveOre (J.induce (S : Set V)) →
    ¬ Nonempty (O5Copy J S) →
    ∃ t x y, I.DirectedMove H root base s t x y ∧
      s.groupCarrier (nb G s.right x) ∉ I.usableGroups H root base t

def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Preservation G → DirectedPreservation G → ClosureLaw G

def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Preservation G → DirectedPreservation G → ClosureLaw G → O5NoReturn G

def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj], Preservation G → DirectedPreservation G → ClosureLaw G → LargeNoReturn G

theorem main : H1 → H2 → H3 → OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
  classical
  intro closure o5 large V _ _ G _ preserve direct catalog density host F M I H ha tips root base s had geom hs ore
  obtain ⟨J, dec, S, sub, shore, critical, oreGraph⟩ := ore
  letI : DecidableRel J.Adj := dec
  have closed : ClosureLaw G := closure G preserve direct
  by_cases small : Nonempty (O5Copy J S)
  · obtain ⟨copy⟩ := small
    exact o5 G preserve direct closed density host I ha tips had geom hs sub shore copy
  · exact large G preserve direct closed density host I ha tips had geom hs sub shore critical oreGraph small

end OMA.R_opg_the_borodin_kostochka_conjecture_R3_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
