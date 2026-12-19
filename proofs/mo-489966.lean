import OMAStatements.S_mo_489966
import Mathlib

-- Problem: mo-489966
-- Upstream: https://mathoverflow.net/questions/489966
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open CategoryTheory


open OMA.S_mo_489966

theorem OMA.solution : type_of% @OMA.S_mo_489966.main := by
  intro G inst F
  have surj : Function.Surjective (OMA.S_mo_489966.compare G F) := by
    intro c
    let x : ∀ n, G n := fun n => (c.val n).out
    have ht (n : ℕ) : Nonempty ((F n).obj (x (n + 1)) ≅ x n) := by
      have h := c.property n
      rw [← Quotient.out_eq (c.val (n + 1)), ← Quotient.out_eq (c.val n)] at h
      exact Quotient.exact (s := isoSetoid (G n)) (a := (F n).obj (x (n + 1))) (b := x n) h
    refine ⟨Quotient.mk (twoLimSetoid G F) ⟨x, fun n => Classical.choice (ht n)⟩, ?_⟩
    exact Subtype.ext (funext fun n => Quotient.out_eq (c.val n))
  refine ⟨surj, fun full => ⟨?_, surj⟩⟩
  intro a b
  refine Quotient.inductionOn₂ a b ?_
  intro x y h
  have h0 : Quotient.mk (isoSetoid (G 0)) (x.obj 0) =
      Quotient.mk (isoSetoid (G 0)) (y.obj 0) :=
    congrArg (fun c : LimPi0 G F => c.val 0) h
  have e : Nonempty (x.obj 0 ≅ y.obj 0) := Quotient.exact h0
  let f : ∀ n, x.obj n ⟶ y.obj n :=
    Nat.rec (motive := fun n => x.obj n ⟶ y.obj n) (Classical.choice e).hom
      (fun n g => (F n).preimage ((x.trans n).hom ≫ g ≫ (y.trans n).inv))
  apply Quotient.sound
  change Nonempty (TwoLimIso x y)
  refine ⟨⟨fun (n : ℕ) => (Groupoid.isoEquivHom (X := x.obj n) (Y := y.obj n)).symm (f n), ?_⟩⟩
  intro n
  change (F n).map ((F n).preimage ((x.trans n).hom ≫ f n ≫ (y.trans n).inv)) ≫
    (y.trans n).hom = (x.trans n).hom ≫ f n
  rw [Functor.map_preimage]
  simp
