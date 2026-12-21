import OMAStatements.S_mo_111479

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_111479.main := by
  refine ⟨[-1, 1, 0, 1, 0, 1, 1], rfl, rfl, ?_, ?_⟩
  · unfold OMA.S_mo_111479.onHumbertFour
    dsimp only [OMA.S_mo_111479.clebsch, OMA.S_mo_111479.igusaOfClebsch]
    decide +kernel
  · rintro ⟨a, b, c, d, e, hdet, -, htr, he, hf⟩
    have hd : d = -a := by linarith
    have hdet' : a ^ 2 + b * c ≠ 0 := by
      intro h0
      apply hdet
      rw [hd]
      linarith
    have h0 := hf 1 0
    have h1 := hf 0 1
    have h2 := hf 1 1
    have h3 := hf 1 (-1)
    have h4 := hf 2 1
    have h5 := hf 1 2
    have h6 := hf 2 (-1)
    simp only [OMA.S_mo_111479.binarySextic, List.getD, hd, he] at h0 h1 h2 h3 h4 h5 h6
    norm_num at h0 h1 h2 h3 h4 h5 h6
    have hkey : (29168640 : ℚ) * (a ^ 2 + b * c) ^ 3 * (a ^ 2 + b * c + c ^ 2) = 0 := by
      linear_combination
        (-442977930*a^2 + 1249794360*a*b - 1646173566*a*c + 183288915*b^2 - 828232092*b*c + 1154964249*c^2) * h0 +
        (1169797086*a^2 + 1213182414*a*b - 2656418148*a*c + 473121333*b^2 - 1385222166*b*c - 205937055*c^2) * h1 +
        (20484576*a^2 + 287682714*a*b + 447302970*a*c + 134870463*b^2 - 496936638*b*c + 104476167*c^2) * h2 +
        (-126940944*a^2 - 69735406*a*b + 8595362*a*c - 17601827*b^2 - 36450558*b*c - 27550559*c^2) * h3 +
        (7779096*a^2 - 16771876*a*b - 27499684*a*c - 4220177*b^2 + 13049586*b*c - 19139693*c^2) * h4 +
        (-9499686*a^2 - 8140264*a*b - 15799750*a*c - 9158903*b^2 + 32103324*b*c - 6949505*c^2) * h5 +
        (9157050*a^2 + 936810*a*b) * h6
    have hsum : a ^ 2 + b * c + c ^ 2 = 0 := by
      rcases mul_eq_zero.mp hkey with h | h
      · rcases mul_eq_zero.mp h with h' | h'
        · norm_num at h'
        · exfalso
          exact hdet' (eq_zero_of_pow_eq_zero h')
      · exact h
    have hec : e ^ 2 + (c ^ 3) ^ 2 = 0 := by
      have hsq : a ^ 2 + b * c = -c ^ 2 := by linarith
      rw [he, hsq]
      ring
    have hc : c = 0 := by
      have h1 : e ^ 2 ≥ 0 := sq_nonneg e
      have h2 : (c ^ 3) ^ 2 ≥ 0 := sq_nonneg (c ^ 3)
      have hc3 : c ^ 3 = 0 := by nlinarith
      exact eq_zero_of_pow_eq_zero hc3
    apply hdet'
    simpa [hc] using hsum
