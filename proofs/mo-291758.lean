import OMAStatements.S_mo_291758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291758.main := by
  intro X Y CX CY pull push hpp m hm L D hLD
  constructor
  · rintro ⟨E, rfl⟩; rw [hpp]; exact E.2
  · intro h
    refine ⟨⟨push L, h⟩, ?_⟩
    have hD : (D : X →₀ ℤ) = m • push L := by
      rw [← hpp D, ← hLD]; simp
    have hE : D = m • (⟨push L, h⟩ : CX) := Subtype.ext (by simpa using hD)
    have hm' : m • pull ⟨push L, h⟩ = m • L := by rw [← map_nsmul, ← hE, hLD]
    apply Subtype.ext
    ext y
    have := congrArg (fun w : CY => (w : Y →₀ ℤ) y) hm'
    simp only [AddSubgroup.coe_nsmul, Finsupp.smul_apply, nsmul_eq_mul] at this
    exact mul_left_cancel₀ (by exact_mod_cast hm.ne') this
