import OMAStatements.S_mo_283322
import Mathlib

namespace OMA_H_S
open OMA.S_mo_283322 OMA.S_mo_283322.SumCycle

variable {A : Type} [CommRing A] (C : Data A) (G : Geometry C)

lemma move_twist (a : A) {x y : SumCycle C} (h : Move C G x y) :
    Move C G (twist C a x) (twist C a y) := by
  induction h with
  | add i h x y =>
    simp only [twist, mul_add]
    exact Move.add _ _ _ _
  | boundary w i j hi hj l r b x =>
    have := Move.boundary (G := G) w i j hi hj l r b (C.pull w a * x)
    simpa only [twist, map_mul, l.natural, r.natural] using this
  | modify i j hi hj p beta s x =>
    have := Move.modify (G := G) i j hi hj p beta s (C.pull i a * x)
    simpa only [twist, map_mul, p.natural, mul_assoc] using this
  | swap x y => exact Move.swap _ _
  | assoc x y z => exact Move.assoc _ _ _
  | left z _ ih => exact Move.left _ ih
  | right z _ ih => exact Move.right _ ih

def T (a : A) : Quot (Move C G) → Quot (Move C G) :=
  Quot.map (twist C a) (fun _ _ h => move_twist C G a h)

lemma twist_twist (a b : A) (x : SumCycle C) : twist C a (twist C b x) = twist C (a*b) x := by
  induction x with
  | gen i h x => simp only [twist, map_mul, mul_assoc]
  | plus s t hs ht => simp only [twist, hs, ht]

lemma twist_one (x : SumCycle C) : twist C 1 x = x := by
  induction x with
  | gen i h x => simp only [twist, map_one, one_mul]
  | plus s t hs ht => simp only [twist, hs, ht]
end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_283322.main := by
  intro A _ C G
  refine ⟨fun a x y h => congrArg (OMA_H_S.T C G a) h, fun u => ?_⟩
  refine ⟨⟨OMA_H_S.T C G u, OMA_H_S.T C G (↑u⁻¹ : A), ?_, ?_⟩, fun x => rfl, fun x => rfl⟩
  · intro q
    induction q using Quot.ind
    exact congrArg (Quot.mk _) (by rw [OMA_H_S.twist_twist, Units.inv_mul, OMA_H_S.twist_one])
  · intro q
    induction q using Quot.ind
    exact congrArg (Quot.mk _) (by rw [OMA_H_S.twist_twist, Units.mul_inv, OMA_H_S.twist_one])
