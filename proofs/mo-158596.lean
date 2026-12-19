import OMAStatements.S_mo_158596

-- rho = 1 (trivial). Pick x with e 1 x ≠ 0 (DFunLike.ne_iff); the Weil formula at v = 0 gives
-- e 1 x = ψ t * e 1 x, so right_eq_mul₀ forces ψ t = 1 for all t, contradicting ψ ≠ 1.
theorem OMA.solution : type_of% @OMA.S_mo_158596.main := fun G _ J =>
  ⟨1, fun S _ => eq_bot_or_eq_top S, fun ψ ω _ hn h ⟨e, he⟩ =>
    let ⟨x, hx⟩ := DFunLike.ne_iff.1 (by simp : e 1 ≠ 0)
    hn (AddChar.ext _ _ fun t => (right_eq_mul₀ hx).1 (by simpa [← he] using h 0 t (e 1) x))⟩
