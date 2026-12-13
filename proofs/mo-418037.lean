import OMAStatements.S_mo_418037

open OMA.S_mo_418037

theorem OMA.solution : type_of% @OMA.S_mo_418037.main := by
  intro N hN
  dsimp only
  generalize sobolevExponent N = s
  intro γ p q hγ hs hp hp' hq hq' k hk
  let a := s / 2
  have ha : 1 - a ≠ 0 := by
    dsimp [a]
    linarith
  have hap : 0 < a := by
    dsimp [a]
    linarith
  have hc (n : ℕ) :
      (1 - a) * moserExponent s q n =
      (1 - a) * a ^ n * s + (2 - q) * a * (1 - a ^ n) := by
    induction n with
    | zero => simp [moserExponent]
    | succ n ih =>
      change (1 - a) * (a * (moserExponent s q n - q + 2)) = _
      rw [pow_succ]
      linear_combination a * ih
  have he : printedExponent s q k - moserExponent s q k = (q - 2) * a ^ k := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    change a ^ (n + 1) * s + (2 - q) * a * ((1 - a ^ n) / (1 - a)) -
      moserExponent s q (n + 1) = (q - 2) * a ^ (n + 1)
    apply mul_left_cancel₀ ha
    rw [mul_sub, hc]
    simp only [pow_succ]
    field_simp [ha] <;> ring
  refine ⟨he, ?_⟩
  have hpos : 0 < (q - 2) * a ^ k := mul_pos (by linarith) (pow_pos hap _)
  linarith
