import OMAStatements.S_mse_2148523

namespace OMA.R_mse_2148523_R1

-- Credit: @bigdegenenergy.
open scoped BigOperators

/-- The block starting immediately after `n` cannot have product `n!`. -/
def H1 : Prop :=
  ∀ n k : ℕ, 2 ≤ k → (∏ i ∈ Finset.range k, (n + 1 + i)) ≠ n.factorial

/-- The open remainder: uniqueness when at least one integer is skipped. -/
def H2 : Prop :=
  ∀ n a k : ℕ, n + 2 ≤ a → 2 ≤ k →
    (∏ i ∈ Finset.range k, (a + i)) = n.factorial → n = 6

/-- Bertrand supplies a prime that occurs exactly once in `m!`. -/
private lemma factorial_ne_square (m x : ℕ) (hm : 2 ≤ m) : m.factorial ≠ x * x := by
  intro heq
  obtain ⟨p, hp, hlow, hupp⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
  have hpm : p ≤ m := by omega
  have hmp : m < 2 * p := by omega
  have hpow : m < p ^ 2 := by
    have hp2 := hp.two_le
    nlinarith
  have hlog : Nat.log p m < 2 :=
    (Nat.log_lt_iff_lt_pow hp.one_lt (by omega)).2 hpow
  have hdivlow : 1 ≤ m / p := (Nat.le_div_iff_mul_le hp.pos).2 (by simpa)
  have hdivupp : m / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).2 hmp
  have hdiv : m / p = 1 := by omega
  have hIco : Finset.Ico (1 : ℕ) 2 = {1} := by decide
  have hval : m.factorial.factorization p = 1 := by
    rw [Nat.factorization_factorial hp hlog, hIco, Finset.sum_singleton, pow_one, hdiv]
  have hx : x ≠ 0 := by
    intro hz
    exact (Nat.factorial_ne_zero m) (by simpa [hz] using heq)
  rw [heq, Nat.factorization_mul hx hx, Finsupp.add_apply] at hval
  omega

/-- Multiplying the adjacent block by `n!` would make `(n+k)!` a square. -/
theorem adjacent_case : H1 := by
  intro n k hk hprod
  have h := Nat.factorial_mul_ascFactorial n k
  rw [Nat.ascFactorial_eq_prod_range, hprod] at h
  exact factorial_ne_square (n + k) n.factorial (by omega) h.symm

/-- Split at the least possible starting point `a = n + 1`. -/
theorem main : H1 → H2 → type_of% @OMA.S_mse_2148523.main := by
  intro h1 h2 n a k ha hk hprod
  by_cases he : a = n + 1
  · subst a
    exact (h1 n k hk hprod).elim
  · exact h2 n a k (by omega) hk hprod

end OMA.R_mse_2148523_R1
