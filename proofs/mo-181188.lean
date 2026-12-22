import OMAStatements.S_mo_181188
import Mathlib

namespace OMA.Neg181188
open CategoryTheory

def Y : SSet.{0} where
  obj k := {f : Fin (k.unop.len + 1) → ℕ // ∀ i j, f i ≤ f j + 1}
  map g := TypeCat.ofHom (fun f => ⟨fun i => f.1 (g.unop.toOrderHom i), fun i j => f.2 _ _⟩)
  map_id k := by ext; rfl
  map_comp f g := by ext; rfl

def cst (k : ℕ) : Y.obj (Opposite.op (SimplexCategory.mk 0)) := ⟨fun _ => k, fun _ _ => Nat.le_succ k⟩

lemma conn (k : ℕ) : OMA.S_mo_181188.ConnectedByEdges Y (cst 0) (cst k) := by
  induction k with
  | zero => exact Relation.EqvGen.refl _
  | succ k ih =>
    refine Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ ?_)
    refine ⟨⟨fun i => k + i.val, fun i j => by have hi : i.val < 2 := i.isLt; have hj : j.val < 2 := j.isLt; show k + i.val ≤ k + j.val + 1; omega⟩, ?_, ?_⟩
    · apply Subtype.ext; funext i; fin_cases i; rfl
    · apply Subtype.ext; funext i; fin_cases i; rfl

def R (a b : (OMA.S_mo_181188.degreewiseProduct (fun _ => Y)).obj
    (Opposite.op (SimplexCategory.mk 0))) : Prop :=
  ∃ C : ℕ, ∀ n, (a n).1 0 ≤ (b n).1 0 + C ∧ (b n).1 0 ≤ (a n).1 0 + C

lemma inv (a b) (h : OMA.S_mo_181188.ConnectedByEdges
    (OMA.S_mo_181188.degreewiseProduct (fun _ => Y)) a b) : R a b := by
  induction h with
  | rel x y hxy =>
    obtain ⟨e, rfl, rfl⟩ := hxy
    exact ⟨1, fun n => ⟨(e n).2 _ _, (e n).2 _ _⟩⟩
  | refl x => exact ⟨0, fun n => ⟨by omega, by omega⟩⟩
  | symm x y _ ih =>
    obtain ⟨C, hC⟩ := ih
    exact ⟨C, fun n => ⟨(hC n).2, (hC n).1⟩⟩
  | trans x y z _ _ ih1 ih2 =>
    obtain ⟨C, hC⟩ := ih1
    obtain ⟨D, hD⟩ := ih2
    exact ⟨C + D, fun n => ⟨by have := hC n; have := hD n; omega,
      by have := hC n; have := hD n; omega⟩⟩

end OMA.Neg181188

open OMA.Neg181188 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_181188.main) := by
  intro h
  have := inv _ _ (h (fun _ => Y) (fun _ => cst 0) (fun n => cst n) (fun n => conn n))
  obtain ⟨C, hC⟩ := this
  have := (hC (C + 1)).2
  simp [cst] at this
