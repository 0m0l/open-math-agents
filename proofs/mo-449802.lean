import OMAStatements.S_mo_449802

theorem OMA.solution : type_of% @OMA.S_mo_449802.main := by
  intro G _ x
  have fixed_iff (g : G) : g = x⁻¹ * g * x ↔ g * x = x * g := by
    rw [mul_assoc, eq_inv_mul_iff_mul_eq, eq_comm]
  constructor
  · intro hcentral
    constructor
    · rintro ⟨g, hg, _⟩ hx
      exact hg ((fixed_iff g).2 (Subgroup.mem_center_iff.mp hx g))
    · intro hx
      rw [Subgroup.mem_center_iff] at hx
      obtain ⟨g, hg⟩ := not_forall.mp hx
      refine ⟨g, fun h => hg ((fixed_iff g).1 h), ?_⟩
      have hc : Commute g (x⁻¹ * g * x * g⁻¹) :=
        Subgroup.mem_center_iff.mp (hcentral g) g
      simpa only [inv_mul_cancel_right] using hc.mul_right (Commute.refl g)
  · intro A hnormal habelian
    rintro ⟨a, ha⟩
    exact ⟨a, ha, habelian a ⟨_, hnormal.conj_mem' a a.property x⟩⟩
