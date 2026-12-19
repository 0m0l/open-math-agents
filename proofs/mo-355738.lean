import OMAStatements.S_mo_355738

open Filter Set

/-- A convex equation can have a concave corner on its implicit zero graph.
The source discussion concerns generalized derivatives; here the target asks
for an ordinary derivative or a lower supporting line. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_355738.main) := by
  intro h
  let F : ℝ × ℝ → ℝ := fun p => p.1 + |p.2|
  have hc : ConvexOn ℝ univ F := by
    refine ⟨convex_univ, ?_⟩
    intro p _ q _ a b ha hb _
    change a*p.1 + b*q.1 + |a*p.2 + b*q.2| ≤ a*(p.1 + |p.2|) + b*(q.1 + |q.2|)
    have htriangle := abs_add_le (a*p.2) (b*q.2)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at htriangle
    linarith
  have hs : ∀ p, ∃ a b : ℝ, ∀ q : ℝ × ℝ,
      F p + a*(q.1-p.1) + b*(q.2-p.2) ≤ F q := by
    intro p
    by_cases hp : 0 ≤ p.2
    · refine ⟨1, 1, fun q => ?_⟩
      dsimp [F]
      rw [abs_of_nonneg hp]
      linarith [le_abs_self q.2]
    · refine ⟨1, -1, fun q => ?_⟩
      dsimp [F]
      rw [abs_of_neg (lt_of_not_ge hp)]
      linarith [neg_le_abs q.2]
  have hu : ∀ y : ℝ, ∃! x : ℝ, F (x,y) = 0 := by
    intro y
    refine ⟨-|y|, by simp [F], fun x hx => ?_⟩
    change x + |y| = 0 at hx
    linarith
  have hd : HasDerivAt (fun x => F (x,0)) 1 0 := by
    simp only [F, abs_zero, add_zero]
    exact hasDerivAt_id' (0 : ℝ)
  obtain ⟨g, hg, hreg⟩ := h F hc hs (by simp [F]) hd hu
  have heq : g =ᶠ[nhds 0] (fun y => -|y|) := by
    filter_upwards [hg] with y hy
    change g y + |y| = 0 at hy
    linarith
  rcases hreg with hdifferentiable | ⟨s, hs⟩
  · have hneg := hdifferentiable.congr_of_eventuallyEq heq.symm
    exact not_differentiableAt_abs_zero (by simpa using hneg.neg)
  · have hgzero : g 0 = 0 := by simpa using mem_of_mem_nhds heq
    have hlower : ∀ᶠ y in nhds (0 : ℝ), s*y ≤ -|y| := by
      filter_upwards [hs, heq] with y hy he
      simpa [hgzero, he] using hy
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hlower
    have hp : s * (δ/2) ≤ -|δ/2| := hball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith)
    have hn : s * (-(δ/2)) ≤ -|-(δ/2)| := hball (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
      linarith)
    rw [abs_of_pos (by positivity : 0 < δ/2)] at hp
    rw [abs_neg, abs_of_pos (by positivity : 0 < δ/2)] at hn
    linarith
