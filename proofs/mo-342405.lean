import OMAStatements.S_mo_342405

open OMA.S_mo_342405
open Set Metric

theorem OMA.solution : type_of% @OMA.S_mo_342405.main := by
  classical
  intro C hconv hC hne
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨R, hR⟩ := hC.isBounded.subset_ball x
  obtain ⟨t, ht, hcover⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_closedBall x (2 * R)).totallyBounded r hr
  refine ⟨t.ncard, ?_⟩
  intro ι φ hd i
  have hinner (j : ι) : ball (φ j x) r ⊆ interior (φ j '' C) := by
    have he := (φ j).toHomeomorph.image_interior C
    simp only [IsometryEquiv.coe_toHomeomorph] at he
    rw [← (φ j).image_ball, ← he]
    exact image_mono hb
  have houter (j : ι) : φ j '' C ⊆ ball (φ j x) R := by
    rw [← (φ j).image_ball]
    exact image_mono hR
  let s : Set ι := {j | j ≠ i ∧ ((φ i '' C) ∩ (φ j '' C)).Nonempty}
  have hex (j : ι) : ∃ y : Plane, j ∈ s →
      y ∈ t ∧ φ i y ∈ interior (φ j '' C) := by
    by_cases hj : j ∈ s
    · obtain ⟨p, hp, hp'⟩ := hj.2
      have d1 := houter i hp
      have d2 := houter j hp'
      have d : dist (φ j x) (φ i x) ≤ 2 * R := by
        rw [mem_ball] at d1 d2
        have h := dist_triangle (φ j x) p (φ i x)
        rw [dist_comm (φ j x) p] at h
        linarith
      have hm : (φ i).symm (φ j x) ∈ closedBall x (2 * R) := by
        rw [mem_closedBall, ← (φ i).dist_eq, (φ i).apply_symm_apply]
        exact d
      obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.mp (hcover hm)
      refine ⟨y, fun _ => ⟨hyt, hinner j ?_⟩⟩
      rw [mem_ball, dist_comm, ← (φ i).apply_symm_apply (φ j x), (φ i).dist_eq]
      exact hy
    · exact ⟨x, fun hj' => (hj hj').elim⟩
  choose f hf using hex
  change s.ncard ≤ t.ncard
  apply Set.ncard_le_ncard_of_injOn f (fun j hj => (hf j hj).1) _ ht
  intro j hj k hk heq
  by_contra hne
  have hj' := (hf j hj).2
  have hk' := (hf k hk).2
  rw [← heq] at hk'
  exact Set.disjoint_left.mp (hd j k hne) hj' hk'
