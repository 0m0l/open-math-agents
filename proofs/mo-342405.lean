import OMAStatements.S_mo_342405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_342405.main := by
  intro C _ hC hI
  obtain ⟨c, hc⟩ := hI
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hC.isBounded
  have hcC : c ∈ C := interior_subset hc
  obtain ⟨t, -, htfin, hcover⟩ :=
    (isCompact_closedBall c (2 * D)).finite_cover_balls (e := r / 2) (by positivity)
  refine ⟨t.ncard, ?_⟩
  intro ι φ hdisj i
  have hint : ∀ j : ι, Metric.ball (φ j c) r ⊆ interior (φ j '' C) := by
    intro j
    refine interior_maximal ?_ Metric.isOpen_ball
    rw [← IsometryEquiv.image_ball]
    exact Set.image_mono (hball.trans interior_subset)
  have hmem : ∀ j ∈ {j : ι | j ≠ i ∧ ((φ i '' C) ∩ (φ j '' C)).Nonempty},
      ∃ x ∈ t, (φ i).symm (φ j c) ∈ Metric.ball x (r / 2) := by
    intro j hj
    obtain ⟨-, z, ⟨a, ha, haz⟩, ⟨b, hb, hbz⟩⟩ := hj
    have h1 : (φ i).symm (φ j c) ∈ Metric.closedBall c (2 * D) := by
      rw [Metric.mem_closedBall]
      have e1 : dist ((φ i).symm (φ j c)) c = dist (φ j c) (φ i c) := by
        rw [← (φ i).dist_eq, IsometryEquiv.apply_symm_apply]
      have e2 : dist (φ j c) (φ j b) = dist c b := (φ j).dist_eq c b
      have e3 : dist (φ i a) (φ i c) = dist a c := (φ i).dist_eq a c
      have e4 : dist (φ j c) (φ i c) ≤ dist (φ j c) (φ j b) + dist (φ i a) (φ i c) := by
        have := dist_triangle (φ j c) (φ j b) (φ i c)
        rw [hbz, ← haz] at this
        rw [hbz, ← haz]
        exact this
      have e5 := hD hcC hb
      have e6 := hD ha hcC
      linarith
    have h2 := hcover h1
    simp only [Set.mem_iUnion, exists_prop] at h2
    exact h2
  choose! f hf using hmem
  refine Set.ncard_le_ncard_of_injOn f (fun j hj => (hf j hj).1) ?_ htfin
  intro j hj k hk hjk
  by_contra hne
  have d1 := (hf j hj).2
  have d2 := (hf k hk).2
  rw [hjk] at d1
  rw [Metric.mem_ball] at d1 d2
  have d3 : dist ((φ i).symm (φ j c)) ((φ i).symm (φ k c)) < r := by
    have := dist_triangle_right ((φ i).symm (φ j c)) ((φ i).symm (φ k c)) (f k)
    linarith
  rw [(φ i).symm.dist_eq] at d3
  have m1 : φ k c ∈ interior (φ j '' C) := hint j (by rw [Metric.mem_ball, dist_comm]; exact d3)
  have m2 : φ k c ∈ interior (φ k '' C) := hint k (Metric.mem_ball_self hr)
  exact Set.disjoint_left.mp (hdisj j k hne) m1 m2
