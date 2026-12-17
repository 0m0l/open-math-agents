import OMAStatements.S_mo_389304

/-!
The operator norm bounds every orbit uniformly, so the supremum inherits
the triangle inequality and homogeneity. The semigroup law makes each
later orbit a suborbit of the original one.
-/

open OMA.S_mo_389304
open scoped NNReal

theorem OMA.solution : type_of% @OMA.S_mo_389304.main := by
  intro X _ _ _ T M hZero hAdd _ hT
  have bound (x : X) (t : ℝ≥0) : ‖T t x‖ ≤ M * ‖x‖ :=
    ((T t).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hT t) (norm_nonneg x))
  have leOrbit (x : X) (t : ℝ≥0) : ‖T t x‖ ≤ orbitNorm T x := by
    exact le_ciSup (show BddAbove (Set.range (fun s : ℝ≥0 => ‖T s x‖)) from
      ⟨M * ‖x‖, fun _ ⟨s, he⟩ => he ▸ bound x s⟩) t
  refine ⟨fun x => ⟨?_, ciSup_le (bound x)⟩, ?_, ?_, ?_, ?_⟩
  · simpa [hZero] using leOrbit x 0
  · intro x y
    refine ciSup_le fun t => ?_
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (leOrbit x t) (leOrbit y t))
  · intro a x
    simp only [orbitNorm, map_smul, norm_smul, Real.mul_iSup_of_nonneg (norm_nonneg a)]
  · intro t x
    refine ciSup_le fun s => ?_
    simpa only [hAdd, ContinuousLinearMap.comp_apply] using leOrbit x (s + t)
  · intro p hp hContract x
    exact ciSup_le fun t => (hp (T t x)).trans (hContract t x)
