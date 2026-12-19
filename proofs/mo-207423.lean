import OMAStatements.S_mo_207423

open OMA.S_mo_207423

namespace OMA.P_mo_207423

lemma key (u v : ℂ) : u ^ 2 + v ^ 2 = 0 ↔ v = Complex.I * u ∨ v = -Complex.I * u := by
  have h : u ^ 2 + v ^ 2 = (v - Complex.I * u) * (v - -Complex.I * u) := by
    linear_combination u ^ 2 * Complex.I_sq
  rw [h, mul_eq_zero, sub_eq_zero, sub_eq_zero]

end OMA.P_mo_207423

theorem OMA.solution : type_of% @OMA.S_mo_207423.main := by
  refine ⟨fun u v _ => OMA.P_mo_207423.key u v, fun L => ?_⟩
  constructor
  · rintro ⟨⟨p1, p2⟩, ⟨a, b⟩, hd, hsq, rfl⟩
    change a ^ 2 + b ^ 2 = 0 at hsq
    have ha : a ≠ 0 := by
      rintro rfl
      apply hd
      have hb : b = 0 := by simpa using hsq
      rw [hb]
    rcases (OMA.P_mo_207423.key a b).1 hsq with rfl | rfl
    · left
      refine ⟨p1 + Complex.I * p2, ?_⟩
      ext ⟨z1, z2⟩
      simp only [Set.mem_setOf_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨t, rfl, rfl⟩
        linear_combination (t * a) * Complex.I_sq
      · intro h
        refine ⟨(z1 - p1) * a⁻¹, ?_, ?_⟩
        · rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]; ring
        · rw [show (z1 - p1) * a⁻¹ * (Complex.I * a) = Complex.I * (z1 - p1) * (a⁻¹ * a) by ring,
            inv_mul_cancel₀ ha, mul_one]
          linear_combination (-Complex.I) * h + (z2 - p2) * Complex.I_sq
    · right
      refine ⟨p1 - Complex.I * p2, ?_⟩
      ext ⟨z1, z2⟩
      simp only [Set.mem_setOf_eq, Prod.mk.injEq]
      constructor
      · rintro ⟨t, rfl, rfl⟩
        linear_combination (t * a) * Complex.I_sq
      · intro h
        refine ⟨(z1 - p1) * a⁻¹, ?_, ?_⟩
        · rw [mul_assoc, inv_mul_cancel₀ ha, mul_one]; ring
        · rw [show (z1 - p1) * a⁻¹ * (-Complex.I * a) = -Complex.I * (z1 - p1) * (a⁻¹ * a) by ring,
            inv_mul_cancel₀ ha, mul_one]
          linear_combination Complex.I * h + (z2 - p2) * Complex.I_sq
  · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · refine ⟨(c, 0), (1, Complex.I), ?_, ?_, ?_⟩
      · simp [Prod.ext_iff]
      · simp
      · ext ⟨z1, z2⟩
        simp only [Set.mem_setOf_eq, Prod.mk.injEq]
        constructor
        · intro h
          refine ⟨-Complex.I * z2, ?_, ?_⟩
          · linear_combination h
          · linear_combination z2 * Complex.I_sq
        · rintro ⟨t, rfl, rfl⟩
          linear_combination t * Complex.I_sq
    · refine ⟨(c, 0), (1, -Complex.I), ?_, ?_, ?_⟩
      · simp [Prod.ext_iff]
      · simp
      · ext ⟨z1, z2⟩
        simp only [Set.mem_setOf_eq, Prod.mk.injEq]
        constructor
        · intro h
          refine ⟨Complex.I * z2, ?_, ?_⟩
          · linear_combination h
          · linear_combination z2 * Complex.I_sq
        · rintro ⟨t, rfl, rfl⟩
          linear_combination t * Complex.I_sq
