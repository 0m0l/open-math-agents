import OMAStatements.S_oeis_a058128

/-!
Davide Rotondo's conjecture on OEIS A058128, first proved in Lean in PR #26179.
Expand the odd power through degree two. At exponent d the quadratic
coefficient is itself a multiple of d, so the quotient (n^d-1)/d² is 1 mod d.
-/

open OMA.S_oeis_a058128

private lemma odd_expansion (d k : ℕ) : ∃ r : ℕ,
    (d+1)^(2*k+1) = 1 + (2*k+1)*d + k*(2*k+1)*d^2 + d^3*r := by
  induction k with
  | zero => exact ⟨0, by simp [Nat.add_comm]⟩
  | succ k ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨(2*k+1) + k*(2*k+1)*(2+d) + r*(d+1)^2, ?_⟩
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add, hr]
    ring

theorem OMA.solution : type_of% @OMA.S_oeis_a058128.main := by
  rintro (_ | d) hn he
  · omega
  obtain ⟨j, hj⟩ := he
  let k := j-1
  have odd_d : 2*k+1 = d := by dsimp [k]; omega
  obtain ⟨r, hr⟩ := odd_expansion d k
  rw [odd_d] at hr
  let c := 1 + d*(k+r)
  have power : (d+1)^d = 1 + d^2*c := by rw [hr]; dsimp [c]; ring
  have term : a (d+1) = (d+1)*c := by
    have eqn : (d+1)^(d+1) = (d+1) + d^2*((d+1)*c) := by rw [pow_succ, power]; ring
    have hd : 0 < d := by omega
    simp [a, hd.ne', eqn, Nat.mul_div_cancel_left _ (pow_pos hd 2)]
  by_cases hp : (a (d+1)).Prime
  · exact Or.inl hp
  refine Or.inr ⟨?_, hp, ?_⟩
  · rw [term]; dsimp [c]; rw [mul_add, mul_one]; omega
  · have h : (d+1)^d ≡ 1 [MOD c] := by simp [power, Nat.ModEq, Nat.add_mod]
    have expn : (d+1)*c = d*(1+(d+1)*(k+r))+1 := by dsimp [c]; ring
    rw [term]
    conv_lhs => rw [expn, pow_succ', pow_mul]
    simpa only [one_pow, mul_one] using (h.pow (1+(d+1)*(k+r))).mul_left' (d+1)
