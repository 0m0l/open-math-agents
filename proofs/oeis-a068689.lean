import OMAStatements.S_oeis_a068689

/-! Cino Hilliard's claim for Amarnath Murthy's A068689.
First proof #6786, previous shortening #31314. Using one modulus
for all four trial factors preserves the period through division by 9. -/

open OMA.S_oeis_a068689

private lemma period (d k : ℕ) : sandwich d k ≡ sandwich d (k % 6) [MOD 3003] := by
  have h : 10 ^ k ≡ 10 ^ (k % 6) [MOD 27027] := by
    have e : 10 ^ 6 ≡ 1 [MOD 27027] := by decide
    simpa only [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] using
      ((e.pow (k / 6)).mul_left (10 ^ (k % 6)))
  have hr : (10 ^ k - 1) / 9 ≡ (10 ^ (k % 6) - 1) / 9 [MOD 3003] := by
    have pos (n : ℕ) : 1 ≤ 10 ^ n := Nat.pow_pos (by decide)
    have hs := h.sub_right (pos k) (pos (k % 6))
    unfold Nat.ModEq
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self]
    exact congrArg (· / 9) hs
  have hp := (h.of_dvd (by decide : 3003 ∣ 27027)).mul_right 10
  unfold sandwich
  simp only [pow_succ]
  exact (((hp.mul_left 9).add ((hr.mul_left d).mul_left 10)).add_right 9)

theorem OMA.solution : type_of% @OMA.S_oeis_a068689.main := by
  intro d k hd _ hp
  by_contra hn
  have table : ∀ d < 10, ∀ j < 6, ¬ (d = 1 ∨ d = 2 ∨ d = 8) →
      ∃ p : Fin 14, 2 ≤ p.val ∧ p.val ∣ 3003 ∧ p.val ∣ sandwich d j := by decide
  obtain ⟨p, h₂, hprod, hj⟩ := table d hd (k % 6) (Nat.mod_lt _ (by decide)) hn
  have hdiv := ((period d k).dvd_iff hprod).mpr hj
  have hpow : 0 < 10 ^ k := by positivity
  exact (Nat.not_prime_of_dvd_of_lt hdiv h₂ (by
    have := p.isLt
    unfold sandwich
    rw [pow_succ]
    omega)) hp
