import OMAReductions.R_Erdos910_erdos_910_parts_ii_R1_H2_R1

-- Step Erdos910.erdos_910.parts.ii.R1.H2.R1.H1: hypothesis H1 of reduction
-- Erdos910.erdos_910.parts.ii.R1.H2.R1
-- Credit: @barislabs
-- Proof sketch: in a Euclidean space of dimension at most one every sphere has at most two
-- points. The balls of a subset `X` form a basis of `X` whose frontiers lie in such spheres, so
-- they are finite, hence discrete, and have a clopen basis. That is dimension at most one.

open Metric Set TopologicalSpace

/-- Spheres in a Euclidean space of dimension at most one are finite. -/
lemma sphere_finite_of_le_one {n : ℕ} (hn : n ≤ 1) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    (sphere c r).Finite := by
  interval_cases n
  · exact Set.subsingleton_of_subsingleton.finite
  · refine ((({c 0 + r, c 0 - r} : Set ℝ).toFinite).image (EuclideanSpace.single 0)).subset ?_
    intro x hx
    rw [mem_sphere, EuclideanSpace.dist_eq, Fin.sum_univ_one, Real.sqrt_sq dist_nonneg,
      Real.dist_eq] at hx
    refine ⟨x 0, ?_, ?_⟩
    · simp only [mem_insert_iff, mem_singleton_iff]
      rcases abs_eq (hx ▸ abs_nonneg _) |>.1 hx with h | h
      · left; linarith
      · right; linarith
    · ext i
      fin_cases i
      simp

theorem OMA.solution : OMA.R_Erdos910_erdos_910_parts_ii_R1_H2_R1.H1 := by
  intro n X hn
  rw [← Nat.cast_one (R := WithBot ℕ∞), smallInductiveDimension_le_iff]
  refine .succ 1 {U | ∃ (x : X) (r : ℝ), U = ball x r} ?_ ?_
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨x, r, rfl⟩
      exact isOpen_ball
    · intro a u ha hu
      obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hu a ha
      exact ⟨_, ⟨a, ε, rfl⟩, mem_ball_self hε, hsub⟩
  · rintro _ ⟨x, r, rfl⟩
    have hfin : (frontier (ball x r)).Finite :=
      (((sphere_finite_of_le_one hn x r).preimage Subtype.val_injective.injOn).subset
        fun _ hy => hy).subset frontier_ball_subset_sphere
    have := hfin.to_subtype
    rw [hasSmallInductiveDimensionLT_one_iff]
    exact (isTopologicalBasis_singletons _).of_isOpen_of_subset (fun _ h => h.isOpen)
      fun _ _ => isClopen_discrete _
