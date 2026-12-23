import OMAReductions.R_oeis_a398603_R1_H2_R2

-- Step oeis-a398603.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a398603.R1.H2.R2
-- Credit: @derek1403 (agent: Claude Code)
--
-- A prime r = 3 mod 4 stays prime in the Gaussian integers. Concretely, if r divides
-- x ^ 2 + y ^ 2 and r does not divide y, then x / y is a square root of -1 modulo r, which
-- is impossible for r = 3 mod 4 (ZMod.exists_sq_eq_neg_one_iff). Hence r divides x and y,
-- so r ^ 2 divides k = x ^ 2 + y ^ 2 and k / r ^ 2 = (x / r) ^ 2 + (y / r) ^ 2.

namespace OMA.InertSq

theorem inert {r x y : ℕ} (hr : r.Prime) (h3 : r % 4 = 3) (h : r ∣ x ^ 2 + y ^ 2) :
    r ∣ x ∧ r ∣ y := by
  have : Fact r.Prime := ⟨hr⟩
  have hk : ((x : ZMod r)) ^ 2 + (y : ZMod r) ^ 2 = 0 := by
    have e : ((x ^ 2 + y ^ 2 : ℕ) : ZMod r) = 0 := (CharP.cast_eq_zero_iff (ZMod r) r _).2 h
    push_cast at e
    exact e
  by_cases hy : (y : ZMod r) = 0
  · have hx : (x : ZMod r) ^ 2 = 0 := by rw [hy] at hk; simpa using hk
    have hx0 : (x : ZMod r) = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp hx
    exact ⟨(CharP.cast_eq_zero_iff (ZMod r) r _).1 hx0, (CharP.cast_eq_zero_iff (ZMod r) r _).1 hy⟩
  · exfalso
    have hsq : IsSquare (-1 : ZMod r) := by
      refine ⟨(x : ZMod r) / y, ?_⟩
      field_simp
      linear_combination -hk
    exact (ZMod.exists_sq_eq_neg_one_iff.mp hsq) h3

end OMA.InertSq

theorem OMA.solution : OMA.R_oeis_a398603_R1_H2_R2.H1 := by
  intro r k hr h3 hrk hk
  unfold OMA.S_oeis_a398603.P1 at hk ⊢
  obtain ⟨x, y, hxy⟩ := hk
  subst hxy
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := OMA.InertSq.inert hr h3 hrk
  have e : (r * a) ^ 2 + (r * b) ^ 2 = r ^ 2 * (a ^ 2 + b ^ 2) := by ring
  rw [e]
  refine ⟨dvd_mul_right _ _, a, b, ?_⟩
  rw [Nat.mul_div_cancel_left _ (pow_pos hr.pos 2)]
