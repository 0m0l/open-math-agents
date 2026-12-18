import OMAStatements.S_mo_269464
import Mathlib

open CategoryTheory OMA.S_mo_269464

theorem OMA.solution : type_of% @OMA.S_mo_269464.main := by
  refine ⟨?_, ?_⟩
  · intro C D _ _ e
    refine ⟨⟨e.toAdjunction⟩, ?_⟩
    rintro R ⟨adj⟩
    have i : R ≅ e.inverse := adj.rightAdjointUniq e.toAdjunction
    exact ⟨⟨i⟩, ⟨Functor.isoWhiskerLeft e.functor i ≪≫ e.unitIso.symm⟩,
      ⟨Functor.isoWhiskerRight i e.functor ≪≫ e.counitIso⟩⟩
  · intro K X Y _ _ _ E f g
    show (∑ y : Y, (∑ x : X, E x y * f x) * g y) = ∑ x : X, f x * ∑ y : Y, E x y * g y
    simp only [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans
      (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring)
