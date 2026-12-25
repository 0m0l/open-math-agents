import OMAStatements.S_mo_150542
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_150542.main := by
  open OMA.S_mo_150542 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ r
    simp only [icoT, icoH, icoF]; ring
  · intro K _ r hF
    simp only [icoJ]
    have hF5 : icoF r ^ 5 ≠ 0 := pow_ne_zero 5 hF
    field_simp
    simp only [icoT, icoH, icoF]; ring
  · intro K _ r hr
    refine ⟨?_, ?_⟩
    · field_simp; ring
    · intro hF
      have hF' : icoF (-r⁻¹) = icoF r / r ^ 12 := by
        simp only [icoF]
        field_simp
        ring
      have hH' : icoH (-r⁻¹) = icoH r / r ^ 20 := by
        simp only [icoH]
        field_simp
        ring
      have hFne : icoF (-r⁻¹) ≠ 0 := by
        rw [hF']
        exact div_ne_zero hF (pow_ne_zero 12 hr)
      refine ⟨hFne, ?_⟩
      simp only [icoJ, hF', hH']
      have hF5 : icoF r ^ 5 ≠ 0 := pow_ne_zero 5 hF
      field_simp
  · intro R _ r
    simp only [octH, octT, octF]; ring
  · intro K _ r hF
    refine ⟨?_, ?_⟩
    · simp only [octJ]
      have hF4 : octF r ^ 4 ≠ 0 := pow_ne_zero 4 hF
      field_simp
      simp only [octH, octT, octF]; ring
    · intro hr
      have hF' : octF r⁻¹ = -octF r / r ^ 6 := by
        simp only [octF]
        field_simp
        ring
      have hH' : octH r⁻¹ = octH r / r ^ 8 := by
        simp only [octH]
        field_simp
        ring
      have hFne : octF r⁻¹ ≠ 0 := by
        rw [hF']
        exact div_ne_zero (neg_ne_zero.mpr hF) (pow_ne_zero 6 hr)
      refine ⟨hFne, ?_⟩
      simp only [octJ, hF', hH']
      have hF4 : octF r ^ 4 ≠ 0 := pow_ne_zero 4 hF
      field_simp
  · intro R _ lam
    ring
  · intro K _ lam h0 h1
    have hsub : lam - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hsub' : 1 - lam ≠ 0 := sub_ne_zero.mpr h1.symm
    refine ⟨?_, ?_, ?_⟩
    · simp only [lamJ]
      field_simp
      ring
    · simp only [lamJ]
      rw [show (1 - lam) - 1 = -lam by ring]
      field_simp
      ring
    · simp only [lamJ]
      have hinv : lam⁻¹ - 1 ≠ 0 := by
        intro h
        have : lam⁻¹ = 1 := sub_eq_zero.mp h
        exact h1 (inv_eq_one.mp this)
      field_simp
      ring
