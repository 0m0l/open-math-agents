import OMAStatements.S_mo_165165
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_165165.main := by
  intro H
  obtain ⟨h, q, hh, hlap, heval, -⟩ := H 1 1 one_pos (fun _ => 1) (fun _ => zero_le_one)
  have h1 := hh 1
  have hl := hlap 1
  have he := heval 1
  simp only [Fin.val_one, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at h1 hl he
  set p := h 1
  have hp1 : (pderiv 0 p).IsHomogeneous 1 := by
    simpa using h1.pderiv (i := 0)
  have e1 := hp1.sum_X_mul_pderiv
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hl, mul_zero,
    one_smul] at e1
  have e2 := h1.sum_X_mul_pderiv
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, ← e1, mul_zero] at e2
  have hp : p = 0 := by
    have : (2 : ℕ) • p = 0 := e2.symm
    rw [two_nsmul] at this
    have h2 : (2 : ℝ) • p = 0 := by rw [two_smul]; exact this
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  rw [hp] at he
  simp at he
