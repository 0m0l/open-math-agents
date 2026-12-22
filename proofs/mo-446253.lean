import OMAStatements.S_mo_446253
import Mathlib.Topology.MetricSpace.Isometry

theorem OMA.solution : type_of% @OMA.S_mo_446253.main := by
  intro G H _ _ _ π b
  refine ⟨?_, ?_, ?_⟩
  · intro g
    exact (isometry_add_right (b g)).comp (π g).isometry
  · constructor
    · rintro ⟨hact, -⟩ g h
      have h0 := hact g h 0
      simp only [map_zero, zero_add] at h0
      rw [h0, add_comm]
    · intro hcoc
      refine ⟨?_, ?_⟩
      · intro g h v
        rw [map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply, map_add, hcoc g h]
        abel
      · intro v
        have h1 : b 1 = 0 := by
          have := hcoc 1 1
          rw [mul_one, map_one, LinearIsometryEquiv.coe_one, id_eq] at this
          exact left_eq_add.mp this
        rw [map_one, LinearIsometryEquiv.coe_one, id_eq, h1, add_zero]
  · constructor
    · rintro ⟨v₀, hv₀⟩
      refine ⟨v₀, fun g => ?_⟩
      have h := hv₀ g
      exact eq_sub_of_add_eq' h
    · rintro ⟨v₀, hv₀⟩
      refine ⟨v₀, fun g => ?_⟩
      rw [hv₀ g, add_sub_cancel]
