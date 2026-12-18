import OMAStatements.S_mo_95575

theorem OMA.solution : type_of% @OMA.S_mo_95575.main := by
  intro S _
  refine ⟨fun h X Y Z _ hY _ => ?_, fun ⟨s⟩ => ⟨{s}, ∅, {s}, ?_⟩⟩
  · obtain ⟨y, hy⟩ := hY
    ext w
    simp only [OMA.S_mo_95575.setMul, Set.mem_image2]
    constructor
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
      exact ⟨x, hx, z, hz, (h x y z).symm⟩
    · rintro ⟨x, hx, z, hz, rfl⟩
      exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, z, hz, h x y z⟩
  · intro he
    have : s * s ∈ OMA.S_mo_95575.setMul ({s} : Set S) {s} := ⟨s, rfl, s, rfl, rfl⟩
    rw [← he] at this
    simp [OMA.S_mo_95575.setMul] at this
