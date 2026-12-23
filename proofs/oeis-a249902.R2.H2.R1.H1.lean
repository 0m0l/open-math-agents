import OMAReductions.R_oeis_a249902_R2_H2_R1

namespace OMA.Sol_oeis_a249902_R2_H2_R1_H1

/-- Square-and-multiply modular exponentiation with explicit fuel. -/
def pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | f + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let r := pm f (b * b % m) (e / 2) m
      if e % 2 = 1 then r * b % m else r

theorem pm_spec : ∀ f b e m : ℕ, e < 2 ^ f → pm f b e m = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e m he
    have : e = 0 := by simpa using he
    subst this
    simp [pm]
  | succ f ih =>
    intro b e m he
    by_cases h0 : e = 0
    · subst h0
      simp [pm]
    · have hlt : e / 2 < 2 ^ f := by
        rw [pow_succ] at he
        omega
      have hr := ih (b * b % m) (e / 2) m hlt
      have hsq : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        rw [← Nat.pow_mod, pow_mul, sq]
      simp only [pm, h0, if_false]
      rw [hr, hsq]
      by_cases h1 : e % 2 = 1
      · rw [if_pos h1]
        have he' : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [he', pow_succ]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      · rw [if_neg h1]
        have he' : e = 2 * (e / 2) := by omega
        rw [← he']

/-- Fermat: a prime `N` not dividing `3` has `3 ^ (N - 1) % N = 1`. -/
theorem fermat3 (N : ℕ) (hN : N.Prime) (h3 : 3 % N ≠ 0) (h1 : 1 < N) :
    3 ^ (N - 1) % N = 1 := by
  have := Fact.mk hN
  have hne : (3 : ZMod N) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod N) = ((0 : ℕ) : ZMod N) := by simpa using h
    rw [ZMod.natCast_eq_natCast_iff'] at h'
    simp at h'
    exact h3 h'
  have hf := ZMod.pow_card_sub_one_eq_one hne
  have hf' : ((3 ^ (N - 1) : ℕ) : ZMod N) = ((1 : ℕ) : ZMod N) := by
    push_cast
    exact hf
  rw [ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.mpr (by omega)] at hf'
  exact hf'

set_option maxRecDepth 100000 in
theorem not_prime_2112 : ¬ (2 * 3 ^ 2112 - 1).Prime := by
  intro hp
  have hf := fermat3 (2 * 3 ^ 2112 - 1) hp (by decide) (by decide)
  rw [← pm_spec 3400 3 _ _ (by decide)] at hf
  revert hf
  decide

set_option maxRecDepth 100000 in
theorem not_prime_4812 : ¬ ((3 ^ (4812 + 1) - 1) / 2).Prime := by
  apply Nat.not_prime_of_dvd_of_lt (m := 8663401)
  · rw [Nat.dvd_iff_mod_eq_zero]
    decide
  · decide
  · decide

end OMA.Sol_oeis_a249902_R2_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a249902_R2_H2_R1.H1 := by
  intro k hk hA _hB
  rcases hk with rfl | rfl
  · exact absurd hA OMA.Sol_oeis_a249902_R2_H2_R1_H1.not_prime_2112
  · exact OMA.Sol_oeis_a249902_R2_H2_R1_H1.not_prime_4812
