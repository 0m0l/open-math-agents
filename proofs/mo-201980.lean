import OMAStatements.S_mo_201980

/-!
For the three coefficients in user70097's question we reuse @lounis1313's
two-square estimate and use only the lower bound on 2^n in the final count.
Source: https://mathoverflow.net/questions/201980
Earlier proofs by @ivillar and @nerotulip90. Upstream coordinate bound: https://github.com/lefttosolve2/open-math-agents/blob/f67138ef7268ac5633711cbd154aff0cf51d5670/proofs/mo-201980.lean
-/

private theorem small (a b c : ℕ) (h : a^4+b^4+c^4 ≤ 8*a*b*c) : c ≤ 2 := by
  by_contra! h3
  nlinarith [two_mul_le_add_sq (a^2) (b^2), two_mul_le_add_sq (a*b) (2*c),
    Nat.mul_le_mul_right (c^2) (Nat.pow_le_pow_left h3 2)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201980.main) := by
  rintro ⟨k, hk, n, hn, x, y, z, hx, hy, hz, eq⟩
  simp at hk
  have h : x^4+y^4+z^4 ≤ 8*x*y*z := calc
    _ ≤ x^n+y^n+z^n := by gcongr
    _ ≤ _ := by rw [eq]; gcongr; omega
  have := small x y z h
  have := small y z x (by linarith only [h])
  have := small z x y (by linarith only [h])
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  interval_cases x <;> interval_cases y <;> interval_cases z <;>
    (try simp only [one_pow] at eq) <;> omega
