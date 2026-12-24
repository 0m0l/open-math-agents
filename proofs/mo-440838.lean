import OMAStatements.S_mo_440838

/-!
Source: https://mathoverflow.net/questions/440838
Credit: @Kay0k1

Affine completion with nilpotent defining ideal, in representative coordinates. Every compatible tower is represented by a unique ring element. Every multiplicative nonnegative real semivaluation kills the ideal. This computes the completion and support condition, not the Spa sheaf.
-/

theorem OMA.solution : type_of% @OMA.S_mo_440838.main := by
  intro R _ I N hn
  constructor
  · intro x h
    refine ⟨x N, ?_, ?_⟩
    · intro m
      rcases le_total m N with e|e
      · exact h m N e
      · have z := h N m e
        rw [hn, Ideal.mem_bot, sub_eq_zero] at z
        rw [z, sub_self]
        exact zero_mem _
    · intro a ha
      have z := ha N
      rwa [hn, Ideal.mem_bot, sub_eq_zero] at z
  · intro v a ha
    have z : a ^ N ∈ I ^ N := Ideal.pow_mem_pow ha N
    rw [hn, Ideal.mem_bot] at z
    by_contra h
    exact pow_ne_zero N h (by rw [← map_pow, z, map_zero])
