import OMAStatements.S_mo_5077

open OMA.S_mo_5077
open Matrix Multiplicative

namespace OMA.P_mo_5077

def f : Multiplicative ℚ →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := Matrix.transvection 0 1 (x.toAdd : ℂ)
  map_one' := by simp
  map_mul' x y := by
    change Matrix.transvection 0 1 ((x * y).toAdd : ℂ) =
      Matrix.transvection 0 1 (x.toAdd : ℂ) * Matrix.transvection 0 1 (y.toAdd : ℂ)
    rw [Matrix.transvection_mul_transvection_same (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide)]
    simp

theorem cf : Continuous f := by
  have hc : Continuous (fun x : Multiplicative ℚ => (x.toAdd : ℂ)) := by
    simpa only [Function.comp_def, Complex.ofReal_ratCast] using
      Complex.continuous_ofReal.comp (Rat.continuous_coe_real.comp continuous_toAdd)
  apply continuous_matrix
  intro i j
  change Continuous (fun x : Multiplicative ℚ => Matrix.transvection 0 1 (x.toAdd : ℂ) i j)
  fin_cases i <;> fin_cases j <;> simp [Matrix.transvection, Matrix.single, Matrix.one_apply] <;>
    first | exact hc | exact continuous_const

end OMA.P_mo_5077

open OMA.P_mo_5077

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_5077.main) := by
  intro h
  have hcont : Continuous f.toHomUnits := by
    apply Units.continuous_iff.mpr
    exact ⟨cf, cf.comp continuous_inv⟩
  have ho := h (Multiplicative ℚ) 2 f.toHomUnits hcont ({1} : Set (GL (Fin 2) ℂ))
  have hp : IsOpen ({0} : Set ℚ) := by
    have he : Multiplicative.ofAdd ⁻¹' (f.toHomUnits ⁻¹' ({1} : Set (GL (Fin 2) ℂ))) =
        ({0} : Set ℚ) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hq
        have hv := congrArg (fun u : GL (Fin 2) ℂ => u.val 0 1) hq
        have hh : (q : ℂ) = 0 := by
          simpa [f, Matrix.transvection, Matrix.one_apply, Matrix.single] using hv
        exact_mod_cast hh
      · rintro rfl
        change f.toHomUnits 1 = 1
        exact map_one _
    rw [← he]
    exact ho.preimage continuous_ofAdd
  obtain ⟨ε, hε, hh⟩ := Metric.isOpen_singleton_iff.mp hp
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hε
  have hqr : 0 < q := by exact_mod_cast hq
  have hd : dist q (0 : ℚ) < ε := by
    rw [Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos hq]
    exact hq'
  exact (ne_of_gt hqr) (hh q hd)
