import OMAStatements.S_mo_496976
import Mathlib
open OMA.S_mo_496976 Submodule

theorem OMA.solution : type_of% @OMA.S_mo_496976.main := by
  refine ⟨fun R A _ _ _ x y i j hx hy hgen => ?_, fun h => ?_, (Quotient.mk_eq_zero _).2 (add_mem_sup ?_ ?_)⟩
  · have ker f : mixed (R := R) i j f = 0 ↔ ∃ u ∈ pole R i, ∃ v ∈ pole R j, u + v = f := by
      simp only [mixed, mkQ_apply, Quotient.mk_eq_zero, mem_sup]; rfl
    have le {x : R} {i : A} (j : A) (h : algebraMap R A x * i = 1) (hx : IsUnit x) : pole R i ≤ pole R j :=
      Algebra.adjoin_le (Set.singleton_subset_iff.2 (by
        rw [show i = algebraMap R A ↑hx.unit⁻¹ by rw [← mul_one (algebraMap R A _), ← h, ← mul_assoc, ← map_mul, IsUnit.val_inv_mul, map_one, one_mul]]
        exact Subalgebra.algebraMap_mem _ _))
    refine ⟨ker, fun h f => (ker f).2 ?_⟩
    rcases h with h | h
    · exact ⟨0, zero_mem _, f, by rw [← sup_eq_right.2 (le j hx h), hgen]; trivial, zero_add f⟩
    · exact ⟨f, by rw [← sup_eq_left.2 (le i hy h), hgen]; trivial, 0, zero_mem _, add_zero f⟩
  · obtain ⟨u, hu, v, hv, he⟩ := mem_sup.1 ((Quotient.mk_eq_zero _).1 h)
    have := congrArg (· (-1, -1)) he
    simp [hu (-1, -1) (by decide), hv (-1, -1) (by decide)] at this
  all_goals exact fun i hi => Finsupp.single_eq_of_ne (by rintro rfl; exact hi (by decide))
