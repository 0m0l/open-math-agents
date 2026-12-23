import OMAStatements.S_mo_415014
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415014.main := by
  refine ⟨fun a b u v => a*v-b*u, Polynomial.X, Polynomial.X, fun _ _ _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b t
    simp only [Polynomial.eval_X, mul_one]
    constructor <;> intro h <;> linear_combination -h
  · intro a b s
    simp only [Polynomial.eval_X, mul_one]
    constructor <;> intro h <;> linear_combination h
  · intro a b; ring
  · intro a b u v hab huv h
    have h' : a * v = b * u := by linear_combination h
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by tauto
      have hu : u = 0 := by
        rw [ha, zero_mul] at h'
        exact (mul_eq_zero.1 h'.symm).resolve_left hb
      have hv : v ≠ 0 := by tauto
      refine ⟨v / b, div_ne_zero hv hb, ?_, ?_⟩
      · rw [hu, ha, mul_zero]
      · field_simp
    · have hu : u ≠ 0 := by
        intro hu
        rw [hu, mul_zero] at h'
        have hv : v = 0 := (mul_eq_zero.1 h').resolve_left ha
        tauto
      refine ⟨u / a, div_ne_zero hu ha, ?_, ?_⟩
      · field_simp
      · field_simp
        linear_combination h'
  · intro R x t p _
    apply le_antisymm
    · rw [Ideal.span_le]
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl
      · exact Ideal.subset_span rfl
      · exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
    · exact Ideal.span_mono (by simp)
  · intro u v; ring
