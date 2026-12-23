import OMAStatements.S_mo_332191
import Mathlib

/-!
The sup metric case of https://mathoverflow.net/questions/332191.
Adapted from Niels J. Diepeveen's answer (https://mathoverflow.net/a/333088)
and the formalization in #79712. Instead of connecting pairs of finite-valued
sequences, approximate each sequence within the component of one constant.
-/

open scoped BoundedContinuousFunction

theorem OMA.solution : type_of% @OMA.S_mo_332191.main := by
  intro X _ _
  constructor
  · intro h
    exact Function.Surjective.connectedSpace (f := fun g : ℤ →ᵇ X => g 0)
      (fun x => ⟨BoundedContinuousFunction.const ℤ x, rfl⟩) (continuous_eval_const 0)
  · intro h
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := X)).isBounded
    refine connectedSpace_iff_connectedComponent.mpr
      ⟨BoundedContinuousFunction.const ℤ x, Set.eq_univ_of_forall fun g => ?_⟩
    rw [← isClosed_connectedComponent.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X)) (half_pos hε)
    have hs : ∀ n, ∃ s ∈ t, g n ∈ Metric.ball s (ε / 2) := by
      intro n
      simpa using hcov (Set.mem_univ (g n))
    choose s hst hball using hs
    -- Varying the finitely many chosen centers gives a connected family.
    let := ht.fintype
    let i : (t → X) → (ℤ →ᵇ X) := fun f =>
      BoundedContinuousFunction.mkOfDiscrete (fun n => f ⟨s n, hst n⟩) C
        (fun _ _ => hC (Set.mem_univ _) (Set.mem_univ _))
    have hi : LipschitzWith 1 i := by
      apply LipschitzWith.of_dist_le_mul
      intro f g
      rw [NNReal.coe_one, one_mul, BoundedContinuousFunction.dist_le dist_nonneg]
      exact fun n => dist_le_pi_dist f g ⟨s n, hst n⟩
    refine ⟨i Subtype.val, (isPreconnected_range hi.continuous).subset_connectedComponent
      ⟨fun _ => x, rfl⟩ ⟨_, rfl⟩, lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    rw [BoundedContinuousFunction.dist_le (half_pos hε).le]
    exact fun n => (Metric.mem_ball.mp (hball n)).le
