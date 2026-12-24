import OMAStatements.S_mo_370425
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370425.main := by
  intro A _ _ _ _ W h f g
  rcases h with h | h
  · rw [← h]; simp [star_mul]
  · have h3 := (h f).2
    have h4 := (h g).2
    obtain ⟨_, h1⟩ := h (f + g)
    obtain ⟨_, h2⟩ := h (f + Complex.I • g)
    simp only [star_add, star_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
      map_add, map_smul, Complex.star_def, Complex.conj_I] at h1 h2
    apply Complex.ext <;> simp [Complex.ext_iff] at h1 h2 ⊢ <;> linarith
