import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R2

/-!
# Reduction OeisA215926.conjecture_1.R1.H1.R2.H2.R1: an odd almost perfect number is a square of a non-prime-power

Let `k` be odd with `1 + σ(k) = 2k` and the local congruences `p ∣ 1 + σ(k / p^(v_p k))`.

* **Parity.** Here `σ(k) = 2k - 1` is odd. Every divisor of `k` is odd, and the involution `d ↦ k/d`
  on the divisors pairs `d` with `k/d`, where `d + k/d ≡ 0 (mod 2)`. If `k` were not a square,
  this involution would have no fixed point, and `σ(k)` would be even. So `k = b^2` with `b` odd.
* **Prime powers.** If `b = p^e` with `e ≥ 1`, then `k / p^(v_p k) = 1`, and the local congruence
  gives `p ∣ 1 + σ(1) = 2`, which is impossible for odd `p`.

So `k = b^2` with `b > 1` odd and not a prime power. We split on whether `3 ∣ b`.
-/

-- Credit: @josephabickel

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The case `3 ∣ b`. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → 1 < b → (∀ p e : ℕ, p.Prime → b ≠ p ^ e) → 3 ∣ b →
    1 + σ 1 (b ^ 2) = 2 * b ^ 2 →
    (∀ p : ℕ, p.Prime → p ∣ b ^ 2 → p ∣ 1 + σ 1 (b ^ 2 / p ^ (b ^ 2).factorization p)) → False

/-- The case `3 ∤ b`. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → 1 < b → (∀ p e : ℕ, p.Prime → b ≠ p ^ e) → ¬ 3 ∣ b →
    1 + σ 1 (b ^ 2) = 2 * b ^ 2 →
    (∀ p : ℕ, p.Prime → p ∣ b ^ 2 → p ∣ 1 + σ 1 (b ^ 2 / p ^ (b ^ 2).factorization p)) → False

/-- For odd `k` with `σ(k)` odd, `k` is a perfect square. -/
theorem isSquare_of_odd_sigma (k : ℕ) (hk : Odd k) (hs : Odd (σ 1 k)) : IsSquare k := by
  by_contra hns
  have hk0 : k ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hk)
  have hsum : ∑ d ∈ k.divisors, (d : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun d _ => k / d) ?_ ?_ ?_ ?_
    · intro d hd
      have hdk := Nat.dvd_of_mem_divisors hd
      have h1 : Odd d := hk.of_dvd_nat hdk
      have h2 : Odd (k / d) := hk.of_dvd_nat (Nat.div_dvd_of_dvd hdk)
      rw [(ZMod.natCast_eq_one_iff_odd).2 h1, (ZMod.natCast_eq_one_iff_odd).2 h2]
      decide
    · intro d hd _ heq
      apply hns
      refine ⟨d, ?_⟩
      have hdk := Nat.dvd_of_mem_divisors hd
      have := Nat.div_mul_cancel hdk
      rw [heq] at this
      exact this.symm
    · intro d hd
      have hdk := Nat.dvd_of_mem_divisors hd
      exact Nat.mem_divisors.2 ⟨Nat.div_dvd_of_dvd hdk, hk0⟩
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hk0
  have hcast : ((σ 1 k : ℕ) : ZMod 2) = 0 := by
    rw [sigma_one_apply, Nat.cast_sum]
    exact hsum
  rw [ZMod.natCast_eq_zero_iff_even] at hcast
  exact (Nat.not_even_iff_odd.2 hs) hcast

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H1_R2.H2 := by
  intro h1 h2 k hk he hloc
  by_cases hk1 : k = 1
  · exact hk1
  exfalso
  have hs : Odd (σ 1 k) := by
    rw [Nat.odd_iff]
    omega
  obtain ⟨b, rfl⟩ := isSquare_of_odd_sigma k hk hs
  have hb2 : b * b = b ^ 2 := (sq b).symm
  rw [hb2] at hk he hloc hk1
  have hbodd : Odd b := (Nat.odd_mul.mp (by rw [← sq]; exact hk)).1
  have hb1 : 1 < b := by
    rcases Nat.lt_or_ge 1 b with h | h
    · exact h
    · interval_cases b
      · exact absurd hbodd (by decide)
      · simp at hk1
  have hnpp : ∀ p e : ℕ, p.Prime → b ≠ p ^ e := by
    intro p e hp hbe
    subst hbe
    have hp2 : p ≠ 2 := by
      rintro rfl
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0; simp at hb1
      · exact (Nat.not_even_iff_odd.2 hbodd) ((Nat.even_pow' h0.ne').2 even_two)
    have hdiv : p ∣ (p ^ e) ^ 2 := by
      rcases Nat.eq_zero_or_pos e with h0 | h0
      · subst h0; simp at hb1
      · exact dvd_pow (dvd_pow_self p h0.ne') two_ne_zero
    have := hloc p hp hdiv
    rw [← pow_mul, hp.factorization_pow, Finsupp.single_eq_same,
      Nat.div_self (pow_pos hp.pos _)] at this
    simp at this
    have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) this
    have := hp.two_le
    omega
  by_cases h3 : 3 ∣ b
  · exact h1 b hbodd hb1 hnpp h3 he hloc
  · exact h2 b hbodd hb1 hnpp h3 he hloc

end OMA.R_OeisA215926_conjecture_1_R1_H1_R2_H2_R1
