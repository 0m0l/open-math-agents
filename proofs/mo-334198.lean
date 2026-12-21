import OMAStatements.S_mo_334198

namespace OMA.Mo334198Proof

open OMA.S_mo_334198 WeierstrassCurve

private theorem chart_equiv : chartEquivalence := by
  intro a b ha hb hs hd
  dsimp only
  have hd' : (a + b) * 6 - 1 ≠ 0 := by rwa [mul_comm (a + b)]
  constructor
  · rw [Affine.equation_iff]
    norm_num [curve]
    field_simp [ha, hb, hs, hd, hd']
    constructor
    · intro h
      linear_combination 529984 * h
    · intro h
      linear_combination (1 / 529984 : ℚ) * h
  · have hden : 12 * (-28 * (a + b + 2) / (6 * (a + b) - 1)) + 56 =
        -728 / (6 * (a + b) - 1) := by
      field_simp [hd, hd']
      ring
    rw [hden]
    constructor <;> field_simp [hd, hd'] <;> ring

private theorem torsion_double : 2 • twoTorsion = 0 := by
  rw [two_nsmul]
  exact Affine.Point.add_self_of_Y_eq (by norm_num [Affine.negY, curve])

end OMA.Mo334198Proof

open OMA.S_mo_334198 OMA.Mo334198Proof WeierstrassCurve in
theorem OMA.solution : type_of% @OMA.S_mo_334198.main := by
  refine ⟨chart_equiv, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    torsion_double, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold firstPositive
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · unfold firstPositive
    decide +kernel
  · decide +kernel
  · exact Affine.Point.some_ne_zero _
  · rw [nsmul_add, torsion_double, add_zero]
  · decide +kernel
  · unfold firstPositive
    decide +kernel
  · decide +kernel
