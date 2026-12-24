import OMAStatements.S_mo_298494

open OMA.S_mo_298494

theorem OMA.solution : type_of% @OMA.S_mo_298494.main := by
  intro i j hij
  rintro ⟨f, hf⟩
  let z : Configuration := ⟨fun k => (k.val : ℂ), by
    intro k l h
    apply Fin.ext
    change (k.val : ℂ) = (l.val : ℂ) at h
    exact_mod_cast h⟩
  have htwo : (2 : ℂ) ≠ 0 := by norm_num
  let w : Configuration := ⟨fun k => 2 * z.val k, by
    intro k l h
    exact z.property (mul_left_cancel₀ htwo h)⟩
  have horbit : orbit z = orbit w :=
    Quot.sound ⟨2, 0, htwo, fun k => (add_zero (2 * z.val k)).symm⟩
  have hdifference := congrArg f horbit
  rw [hf z, hf w] at hdifference
  change z.val i - z.val j = 2 * z.val i - 2 * z.val j at hdifference
  apply hij
  apply z.property
  linear_combination -hdifference
