import OMAStatements.S_mo_419058
import Mathlib

open Polynomial in
/-- Disproof over ℚ: an isomorphism would make the ideal principal with generator g = φ 1; g divides the constant C X so g is constant in the outer variable, and g divides the outer X so its constant coefficient is a unit, contradicting vanishing at the origin. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_419058.main) := by
  intro h
  obtain ⟨φ⟩ := h ℚ
  obtain ⟨g, hg⟩ : ∃ g : ℚ[X][X], g = ((φ 1 : OMA.S_mo_419058.originIdeal ℚ) : ℚ[X][X]) :=
    ⟨_, rfl⟩
  have hgen : ∀ p : OMA.S_mo_419058.originIdeal ℚ, ∃ r : ℚ[X][X], (p : ℚ[X][X]) = r * g := by
    intro p
    refine ⟨φ.symm p, ?_⟩
    have h1 : φ (φ.symm p • 1) = p := by rw [smul_eq_mul, mul_one, φ.apply_symm_apply]
    rw [map_smul] at h1
    have h2 := congrArg Subtype.val h1
    rw [hg]
    exact h2.symm.trans (by simp)
  have hgm : (g.eval 0).eval 0 = 0 := by rw [hg]; exact (φ 1).2
  have hX : (X : ℚ[X][X]) ∈ OMA.S_mo_419058.originIdeal ℚ := by
    show ((X : ℚ[X][X]).eval 0).eval 0 = 0
    simp
  have hC : (C X : ℚ[X][X]) ∈ OMA.S_mo_419058.originIdeal ℚ := by
    show ((C X : ℚ[X][X]).eval 0).eval 0 = 0
    simp
  obtain ⟨q, hq⟩ := hgen ⟨X, hX⟩
  obtain ⟨q', hq'⟩ := hgen ⟨C X, hC⟩
  simp only at hq hq'
  have hg0 : g ≠ 0 := by
    rintro h0; rw [h0, mul_zero] at hq; exact X_ne_zero hq
  have hq'0 : q' ≠ 0 := by
    rintro h0; rw [h0, zero_mul] at hq'; exact (C_ne_zero.2 X_ne_zero) hq'
  have hdeg : g.natDegree = 0 := by
    have h3 := congrArg natDegree hq'
    rw [natDegree_C, natDegree_mul hq'0 hg0] at h3
    omega
  have hg0e : g = C (g.coeff 0) := eq_C_of_natDegree_eq_zero hdeg
  rw [hg0e] at hq hgm
  simp only [eval_C] at hgm
  have h1 := congrArg (fun p => (p.coeff 1).eval 0) hq
  simp [coeff_X_one, coeff_mul_C, hgm] at h1
