import OMAStatements.S_mo_119906

theorem OMA.S_mo_119906.aux (K : Type*) [MetricSpace K] [AddCommGroup K]
    (h : ∀ a b c : K, dist (a + c) (b + c) = dist a b) (x y : K) :
    OMA.S_mo_119906.SameBallTreeOrbit K x y := by
  refine ⟨Equiv.addRight (y - x), by simp, ?_, ?_⟩
  · intro c r
    ext z
    simp only [Set.mem_image, Metric.mem_closedBall, Equiv.coe_addRight]
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [h]; exact hw
    · intro hz
      refine ⟨z - (y - x), ?_, by abel⟩
      rw [← h _ _ (y - x)]
      simpa using hz
  · intro A B
    exact Set.image_subset_image_iff (Equiv.addRight (y - x)).injective

theorem OMA.solution : type_of% @OMA.S_mo_119906.main := by
  refine ⟨fun K _ x y => OMA.S_mo_119906.aux K (fun a b c => dist_add_right a b c) x y, ?_⟩
  intro p _ x y _ _
  exact OMA.S_mo_119906.aux _ (fun a b c => dist_add_right a b c) x y
