import OMAStatements.S_mo_496976
import Mathlib
open OMA.S_mo_496976
theorem unit_le {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {x : R} {i : A} (j : A) (h : algebraMap R A x * i = 1) (hx : IsUnit x) : pole R i ≤ pole R j := by
  obtain ⟨u, rfl⟩ := hx
  refine Algebra.adjoin_le (Set.singleton_subset_iff.2 ?_)
  rw [show i = algebraMap R A (↑u⁻¹ : R) by simpa [← mul_assoc, ← map_mul] using congrArg (algebraMap R A ↑u⁻¹ * ·) h]
  exact (pole R j).algebraMap_mem _
theorem OMA.solution : type_of% @OMA.S_mo_496976.main := by
  refine ⟨fun R A _ _ _ x y i j hx hy hg => ?_, fun h => ?_, (Submodule.Quotient.mk_eq_zero _).2 (Submodule.add_mem_sup ?_ ?_)⟩
  · have ker f : mixed (R := R) i j f = 0 ↔ ∃ u ∈ pole R i, ∃ v ∈ pole R j, u + v = f := by
      simp only [mixed, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup]; rfl
    refine ⟨ker, fun h f => (ker f).2 ?_⟩
    rcases h with h | h
    · rw [sup_eq_right.2 (unit_le j hx h)] at hg; exact ⟨0, zero_mem _, f, hg ▸ trivial, zero_add _⟩
    · rw [sup_eq_left.2 (unit_le i hy h)] at hg; exact ⟨f, hg ▸ trivial, 0, zero_mem _, add_zero _⟩
  · change Submodule.Quotient.mk _ = 0 at h
    obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.mk_eq_zero _).1 h)
    have e := congrArg (· (-1, -1)) he
    simp [hu (-1, -1) (by decide), hv (-1, -1) (by decide)] at e
  all_goals exact fun i hi => Finsupp.single_eq_of_ne fun e => hi (e ▸ by decide)
