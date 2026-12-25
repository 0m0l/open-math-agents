import OMAStatements.S_mo_244535

theorem OMA.solution : type_of% @OMA.S_mo_244535.main := by
  refine ⟨fun Λ => ⟨
      { carrier := {z : ℂ | ∀ w ∈ Λ, z * w ∈ Λ}
        mul_mem' := fun hx hy w hw => by simpa [mul_assoc] using hx _ (hy w hw)
        one_mem' := fun w hw => by simpa using hw
        add_mem' := fun hx hy w hw => by simpa [add_mul] using Λ.add_mem (hx w hw) (hy w hw)
        zero_mem' := fun w _ => by simp
        neg_mem' := fun hx w hw => by simpa using Λ.neg_mem (hx w hw) }, rfl,
      fun τ a b c hτ ha hquad hΛ => ⟨fun w hw => ?_,
        fun k h => hτ (by simpa [ha] using congrArg Complex.im h)⟩⟩, ?_,
    fun z => ⟨fun hz => by simpa using hz 1 ⟨1, 0, by simp⟩, by
      rintro ⟨m, n, rfl⟩ w ⟨p, q, rfl⟩
      exact ⟨m * p - n * q, m * q + n * p, by push_cast; linear_combination (n : ℂ) * q * Complex.I_sq⟩⟩,
    fun F D V _ _ _ _ _ _ _ _ _ _ _ _ _ d g hDF hV => ⟨Module.finrank D V, by
      rw [← hV, ← hDF, mul_comm (Module.finrank F D), Module.finrank_mul_finrank,
        Module.finrank_mul_finrank]⟩⟩
  · have hm := Set.ext_iff.1 hΛ
    obtain ⟨m, n, rfl⟩ := (hm w).1 hw
    exact (hm _).2 ⟨-n * c, m * a - n * b, by push_cast; linear_combination (n : ℂ) * hquad⟩
  · intro t n f O mul
    exact ⟨dvd_zero _, fun x h1 y h2 => dvd_add h1 h2, fun x h => dvd_neg.2 h,
      fun x h1 y h2 => ((h2.mul_left _).add (h1.mul_right _)).add (h2.mul_left _), by ring⟩
