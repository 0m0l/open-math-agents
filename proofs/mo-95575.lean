import OMAStatements.S_mo_95575
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_95575.main := by
  intro S _
  constructor
  · intro h X Y Z hX hY hZ
    obtain ⟨y, hy⟩ := hY
    ext w
    simp only [OMA.S_mo_95575.setMul, Set.mem_image2]
    constructor
    · rintro ⟨_, ⟨x, hx, y', hy', rfl⟩, z, hz, rfl⟩
      exact ⟨x, hx, z, hz, (h x y' z).symm⟩
    · rintro ⟨x, hx, z, hz, rfl⟩
      exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, z, hz, h x y z⟩
  · rintro ⟨s⟩
    refine ⟨{s}, ∅, {s}, ?_⟩
    intro h
    have hmem : s * s ∈ OMA.S_mo_95575.setMul ({s} : Set S) {s} := ⟨s, rfl, s, rfl, rfl⟩
    rw [← h] at hmem
    simp [OMA.S_mo_95575.setMul] at hmem
