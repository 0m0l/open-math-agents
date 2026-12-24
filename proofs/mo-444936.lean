import OMAStatements.S_mo_444936

namespace OMA.S_mo_444936.Sol6

theorem qid (m n : ℕ) : ((m + n).choose m : ℚ) * (1 / ((m + n).factorial : ℚ)) =
    (1 / (m.factorial : ℚ)) * (1 / (n.factorial : ℚ)) := by
  have h := Nat.add_choose_mul_factorial_mul_factorial m n
  rw [← Nat.choose_symm_add] at h
  have h' : ((m + n).choose m : ℚ) * (m.factorial : ℚ) * (n.factorial : ℚ) = ((m + n).factorial : ℚ) := by
    exact_mod_cast h
  have h1 : (m.factorial : ℚ) ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := by positivity
  have h3 : ((m + n).factorial : ℚ) ≠ 0 := by positivity
  field_simp
  rw [← h']

end OMA.S_mo_444936.Sol6

open OMA.S_mo_444936.Sol6 in
theorem OMA.solution : type_of% @OMA.S_mo_444936.main := by
  intro R _ _ c
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨h0, h⟩
    refine ⟨c 1, ?_⟩
    intro n
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      have e := h n 1
      rw [Nat.choose_succ_self_right, ih] at e
      have key : algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) * ((n + 1 : ℕ) : R) = 1 := by
        rw [← map_natCast (algebraMap ℚ R), ← map_mul]
        have : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [one_div_mul_cancel this, map_one]
      calc c (n + 1) = algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) * ((n + 1 : ℕ) : R) * c (n + 1) := by
              rw [key, one_mul]
        _ = algebraMap ℚ R (1 / ((n + 1 : ℕ) : ℚ)) * (algebraMap ℚ R (1 / (n.factorial : ℚ)) * c 1 ^ n * c 1) := by
              rw [mul_assoc, e]
        _ = algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) * c 1 ^ (n + 1) := by
              rw [Nat.factorial_succ]
              have : (1 / (((n + 1) * n.factorial : ℕ) : ℚ)) = (1 / ((n + 1 : ℕ) : ℚ)) * (1 / (n.factorial : ℚ)) := by
                push_cast; field_simp
              rw [this, map_mul, pow_succ]; ring
  · rintro ⟨a, ha⟩
    refine ⟨by rw [ha]; simp, ?_⟩
    intro m n
    rw [ha, ha, ha]
    have := congrArg (algebraMap ℚ R) (qid m n)
    rw [map_mul, map_mul, map_natCast] at this
    calc ((m + n).choose m : R) * (algebraMap ℚ R (1 / ((m + n).factorial : ℚ)) * a ^ (m + n))
        = (((m + n).choose m : R) * algebraMap ℚ R (1 / ((m + n).factorial : ℚ))) * a ^ (m + n) := by ring
      _ = _ := by rw [this, pow_add]; ring
  · intro a b h
    simpa using h 1
