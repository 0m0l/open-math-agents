import OMAStatements.S_mo_41704

/-!
Source: https://mathoverflow.net/questions/41704
Credit: @Kay0k1

Rational field Arakelov classes in positive fractional-ideal generator and additive infinite coordinate. Principal rescaling changes the infinite coordinate by minus log. Degree classifies orbits, giving an explicit additive cocycle for the trivial action of the integers. No general number field comparison.
-/

open OMA.S_mo_41704

theorem OMA.solution : type_of% @OMA.S_mo_41704.main := by
  intro a b s t ha hb c
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · intro m n; simp [c, add_mul]
  constructor
  · intro h
    have e := congrFun h 1
    simp [c] at e
    refine ⟨b/a, div_pos hb ha, (div_mul_cancel₀ b ha.ne').symm, ?_⟩
    rw [Rat.cast_div, Real.log_div hb'.ne' ha'.ne']; linarith
  · rintro ⟨q, hq, rfl, rfl⟩
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    funext n
    unfold c
    rw [Rat.cast_mul, Real.log_mul hq'.ne' ha'.ne']; ring
