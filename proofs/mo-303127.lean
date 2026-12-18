import OMAStatements.S_mo_303127
import Mathlib

namespace OMA.P303127
open OMA.S_mo_303127
universe u
variable {K G V : Type u} [NontriviallyNormedField K] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [NormedAddCommGroup V] [NormedSpace K V] [CompleteSpace V]

def toP (r : ClassicalRep K G V) : PointsRep K G V where
  act X _ g v := r.act.comp (g.prodMk v)
  naturality f g v := by ext y; rfl
  unit_act X _ v := by ext x; exact r.unit_act _
  mul_act X _ g h v := by ext x; exact r.mul_act _ _ _
  add_act X _ g v w := by ext x; exact r.add_act _ _ _
  scalar_act X _ g c v := by ext x; exact r.scalar_act _ _ _

lemma key (p : PointsRep K G V) (X : Type u) [TopologicalSpace X] (g : C(X, G)) (v : C(X, V))
    (x : X) : p.act X g v x =
      p.act (G × V) (ContinuousMap.fst) (ContinuousMap.snd) (g x, v x) := by
  have h := p.naturality (g.prodMk v) ContinuousMap.fst ContinuousMap.snd
  have h1 : (ContinuousMap.fst : C(G × V, G)).comp (g.prodMk v) = g := by ext; rfl
  have h2 : (ContinuousMap.snd : C(G × V, V)).comp (g.prodMk v) = v := by ext; rfl
  rw [h1, h2] at h
  rw [← h]; rfl

lemma keyc (p : PointsRep K G V) (g : G) (v : V) :
    p.act (G × V) (ContinuousMap.fst) (ContinuousMap.snd) (g, v) =
      p.act PUnit.{u+1} (ContinuousMap.const _ g) (ContinuousMap.const _ v) PUnit.unit :=
  (key p PUnit.{u+1} (ContinuousMap.const _ g) (ContinuousMap.const _ v) PUnit.unit).symm

lemma pext : ∀ p q : PointsRep K G V, p.act = q.act → p = q
  | ⟨_, _, _, _, _, _⟩, ⟨_, _, _, _, _, _⟩, rfl => rfl

def ofP (p : PointsRep K G V) : ClassicalRep K G V where
  act := p.act (G × V) (ContinuousMap.fst) (ContinuousMap.snd)
  unit_act v := by
    rw [keyc p]
    have : (ContinuousMap.const PUnit.{u+1} (1 : G)) = 1 := rfl
    rw [this, p.unit_act]; rfl
  mul_act g h v := by
    rw [keyc p]
    have : (ContinuousMap.const PUnit.{u+1} (g * h)) =
      ContinuousMap.const _ g * ContinuousMap.const _ h := rfl
    rw [this, p.mul_act, key p PUnit.{u+1} _ (p.act _ _ _) PUnit.unit, key p PUnit.{u+1}]
    rfl
  add_act g v w := by
    rw [keyc p]
    have : (ContinuousMap.const PUnit.{u+1} (v + w)) =
      ContinuousMap.const _ v + ContinuousMap.const _ w := rfl
    rw [this, p.add_act, ContinuousMap.add_apply, key p PUnit.{u+1} _ _ PUnit.unit,
      key p PUnit.{u+1} _ (ContinuousMap.const _ w) PUnit.unit]
    rfl
  scalar_act g c v := by
    rw [keyc p]
    have : (ContinuousMap.const PUnit.{u+1} (c • v)) =
      scale K V (ContinuousMap.const _ c) (ContinuousMap.const _ v) := rfl
    rw [this, p.scalar_act]
    show c • p.act PUnit.{u+1} _ _ PUnit.unit = _
    rw [key p PUnit.{u+1} _ _ PUnit.unit]
    rfl

end OMA.P303127

open OMA.P303127 in
theorem OMA.solution : type_of% @OMA.S_mo_303127.main := by
  intro K G V _ _ _ _ _ _ _
  refine ⟨⟨toP, ofP, ?_, ?_⟩, ?_⟩
  · intro r
    cases r
    rfl
  · intro p
    apply pext
    funext X inst g v
    ext x
    exact (key p X g v x).symm
  · intro r X _ g v x
    rfl
