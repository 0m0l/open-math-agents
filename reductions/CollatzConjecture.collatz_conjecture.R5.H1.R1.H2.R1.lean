import OMAReductions.R_CollatzConjecture_collatz_conjecture_R5_H1_R1

-- Credit: @ledester
/- Write n+1 = 2^a b with b odd. After a odd/halving pairs the
orbit reaches 3^a b - 1 = 2^d c with c odd. Removing d twos already
descends if d ≥ a and a ≥ 2. Only nondecreasing blocks remain. -/
namespace OMA.R_CollatzConjecture_collatz_conjecture_R5_H1_R1_H2_R1
open CollatzConjecture

/-- Blocks with exactly one final halving. -/
def H1 : Prop := ∀ a b c : ℕ, 2 ≤ a → Odd b → Odd c →
    3^a * b = 2*c + 1 → 2^a * b ≤ c+1 →
    ∃ t : ℕ, collatzStep^[t] c + 1 < 2^a * b

/-- Intermediate runs of final halvings. -/
def H2 : Prop := ∀ a b c d : ℕ, 2 ≤ d → d < a → Odd b → Odd c →
    3^a * b = 2^d*c + 1 → 2^a * b ≤ c+1 →
    ∃ t : ℕ, collatzStep^[t] c + 1 < 2^a * b

section Proof

private theorem climb (a n b : ℕ) (h : n+1 = 2^a*b) :
    collatzStep^[2*a] n + 1 = 3^a*b := by
  induction a generalizing n b with
  | zero => simpa using h
  | succ a ih =>
    rw [pow_succ', mul_assoc] at h
    have pair : collatzStep^[2] n + 1 = 2^a*(3*b) := by
      change collatzStep (collatzStep n) + 1 = _
      rw [show collatzStep n = 3*n+1 by rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)],
          collatzStep, if_pos (by rw [Nat.even_iff]; omega)]
      rw [mul_left_comm (2^a) 3 b]
      omega
    rw [Nat.mul_succ, Function.iterate_add_apply, ih _ _ pair, pow_succ, mul_assoc]

private theorem down (d c : ℕ) : collatzStep^[d] (2^d*c) = c := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, pow_succ', mul_assoc, collatzStep,
        if_pos (by rw [Nat.even_iff]; omega), Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact ih

private theorem margin (a : ℕ) (ha : 2 ≤ a) : 3^a + 2^a ≤ (2^a)^2 := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a _ ih =>
    rw [pow_succ 3, pow_succ 2]
    nlinarith

private theorem positive (n t : ℕ) (hn : 0 < n) : 0 < collatzStep^[t] n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [Function.iterate_succ_apply', collatzStep]; split <;> simp_all only [Nat.even_iff] <;> omega

private theorem descent (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 1 < n) :
    ∃ t : ℕ, collatzStep^[t] n < n := by
  by_cases even : n % 2 = 0
  · exact ⟨1, by change collatzStep n < n; rw [collatzStep, if_pos (Nat.even_iff.mpr even)]; omega⟩
  by_cases one : n % 4 = 1
  · refine ⟨3, ?_⟩
    change collatzStep (collatzStep (collatzStep n)) < n
    rw [show collatzStep n = 3*n+1 by rw [collatzStep, if_neg (by rw [Nat.even_iff]; omega)],
        show collatzStep (3*n+1) = (3*n+1)/2 by rw [collatzStep, if_pos (by rw [Nat.even_iff]; omega)],
        collatzStep, if_pos (by rw [Nat.even_iff]; omega)]
    omega
  obtain ⟨a,b,hb,e⟩ := Nat.exists_eq_two_pow_mul_odd (show n+1 ≠ 0 by omega)
  have ha : 2 ≤ a := by
    obtain ⟨k,hk⟩ := hb
    by_contra! small
    interval_cases a <;> norm_num at e <;> omega
  have bp : 0 < b := by obtain ⟨k,hk⟩ := hb; omega
  let y := collatzStep^[2*a] n
  have eq : y+1 = 3^a*b := climb a n b e
  obtain ⟨d,c,hc,ed⟩ := Nat.exists_eq_two_pow_mul_odd (positive n (2*a) (by omega)).ne'
  change y = 2^d*c at ed
  have dp : 0 < d := by
    by_contra! h
    have odd : Odd (3^a*b) := (show Odd (3:ℕ) by decide).pow.mul hb
    rw [show d = 0 by omega, pow_zero, one_mul] at ed
    obtain ⟨i,hi⟩ := odd
    obtain ⟨j,hj⟩ := hc
    omega
  have reach : collatzStep^[d+2*a] n = c := by
    rw [Function.iterate_add_apply]
    change collatzStep^[d] y = c
    rw [ed, down]
  by_cases small : c < n
  · exact ⟨d+2*a, reach.trans_lt small⟩
  have da : d < a := by
    by_contra! h
    have lo := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) h) (le_of_not_gt small)
    have hi := Nat.mul_le_mul_right b (margin a ha)
    have aux : 2^a ≤ 2^a*b := Nat.le_mul_of_pos_right _ bp
    rw [add_mul, sq, mul_assoc (2^a) (2^a) b, ← e, mul_add, mul_one] at hi
    omega
  have step : ∃ t : ℕ, collatzStep^[t] c + 1 < 2^a*b := by
    by_cases h : d = 1
    · rw [h, pow_one] at ed
      exact h₁ a b c ha hb hc (by omega) (by omega)
    exact h₂ a b c d (by omega) da hb hc (by omega) (by omega)
  obtain ⟨t,ht⟩ := step
  exact ⟨t+(d+2*a), by rw [Function.iterate_add_apply, reach]; omega⟩

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R5_H1_R1.H2 := by
  intro h₁ h₂ k
  suffices all : ∀ n : ℕ, 0 < n → ∃ t : ℕ, collatzStep^[t] n = 1 from all _ (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases base : n = 1
    · exact ⟨0,base⟩
    obtain ⟨t,lt⟩ := descent h₁ h₂ n (by omega)
    obtain ⟨u,hu⟩ := ih _ lt (positive n t hn)
    exact ⟨u+t, by rwa [Function.iterate_add_apply]⟩

end Proof
end OMA.R_CollatzConjecture_collatz_conjecture_R5_H1_R1_H2_R1


