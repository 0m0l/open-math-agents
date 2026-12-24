import OMAStatements.S_mo_339573

open OMA.S_mo_339573
open scoped ComplexOrder

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_339573.main) := by
  intro h
  let E : Matrix (Fin 1) (Fin 1) ℂ := 1
  let A := E + Complex.I • E
  let B := -E + Complex.I • E
  have hpos : E.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos Matrix.isHermitian_one
    intro x hx
    have hx0 : x 0 ≠ 0 := by
      intro hz
      apply hx
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
      exact hz
    rw [show E = 1 from rfl, Matrix.one_mulVec, dotProduct, Fin.sum_univ_one,
      Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
    exact Complex.zero_lt_real.mpr (Complex.normSq_pos.mpr hx0)
  have hinv : A⁻¹ = B⁻¹ :=
    h 1 le_rfl (-E) E (Matrix.isHermitian_one.neg) hpos (by simp)
  have hreA : (A 0 0).re = 1 := by
    simp [A, E, Matrix.add_apply, Matrix.smul_apply, Complex.add_re]
  have hreB : (B 0 0).re = -1 := by
    simp [B, E, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.add_re]
  have huA : IsUnit A.det := by
    rw [Matrix.det_fin_one, isUnit_iff_ne_zero]
    intro hz
    rw [hz, Complex.zero_re] at hreA
    norm_num at hreA
  have huB : IsUnit B.det := by
    rw [Matrix.det_fin_one, isUnit_iff_ne_zero]
    intro hz
    rw [hz, Complex.zero_re] at hreB
    norm_num at hreB
  have heq : A = B := by
    have hh := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M⁻¹) hinv
    simpa only [Matrix.nonsing_inv_nonsing_inv A huA,
      Matrix.nonsing_inv_nonsing_inv B huB] using hh
  rw [heq, hreB] at hreA
  norm_num at hreA
