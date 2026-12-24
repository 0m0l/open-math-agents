import OMAStatements.S_mo_95603

/-!
Source: https://mathoverflow.net/questions/95603
Credit: @Kay0k1

Rank one minuscule weight: two distinct monic inversion-invariant Laurent families with the same Macdonald limit z+1/z for fixed real parameters. Constant perturbations show nonuniqueness under the stated conditions, not identification of the geometric family.
-/

open OMA.S_mo_95603

theorem OMA.solution : type_of% @OMA.S_mo_95603.main := by
  intro q t z hz h P
  constructor
  · intro n
    dsimp [P]
    constructor
    · rw [inv_inv, add_comm z⁻¹ z]
    · exact fun e => (div_ne_zero (sub_ne_zero.mpr h) (by positivity : (n:ℝ)+1 ≠ 0)) (add_left_cancel (e.trans (add_zero _).symm))
  · have ha : Filter.Tendsto (fun n : ℕ => (n:ℝ)+1) Filter.atTop Filter.atTop :=
      by
        apply Filter.tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
        · intro n; simp
        · exact tendsto_natCast_atTop_atTop
    simpa [P, div_eq_mul_inv] using (tendsto_const_nhds (x := z + z⁻¹)).add (ha.inv_tendsto_atTop.const_mul (q-t))
