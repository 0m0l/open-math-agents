import OMAStatements.S_mo_273258

-- Adapted from the merged proof at upstream commit 4271396052279e720cd947a4f80c161c6a255cda (proofs/mo-273258.lean).

-- Biochemistry/kinetics: saturable Michaelis-Menten/Monod logistic term P/(k+P) (MathOverflow 273258)
-- Credit: @dr-jun

theorem OMA.solution : type_of% @OMA.S_mo_273258.main := fun k hk =>
  ⟨fun P hP => ⟨by positivity, (div_lt_one (by positivity)).2 (by grind)⟩,
   by dsimp; field_simp; ring,
   fun P Q hP hPQ => (div_lt_div_iff₀ (by linarith) (by linarith)).2 (by nlinarith),
   fun ε hε => ⟨k / ε, fun P hP => by
     have := div_pos hk hε
     exact (lt_div_iff₀ (by linarith)).2 (by nlinarith [(div_le_iff₀ hε).1 hP])⟩⟩
