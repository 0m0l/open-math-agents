import OMAReductions.R_oeis_a144247_R1_H2_R1

/-!
# Six additional periodic compositeness obstructions for A144247

Source: https://oeis.org/A144247
Credit: @kimihiro64. The merged finite-range reduction is by @josephabickel.

The table stores (divisor, period, forbidden exponent residue). The period
need not be minimal: a power congruent to 1 and one zero residue suffice.
Both remaining branches carry all six exclusions.
-/

namespace OMA.R_oeis_a144247_R1_H2_R1_H2_R1

private def rows : Finset (ℕ × ℕ × ℕ) :=
  {(23, 22, 4), (41, 40, 36), (47, 46, 6), (59, 58, 20), (103, 102, 30), (127, 63, 57)}

private def Escapes (k : ℕ) : Prop :=
  ∀ q ∈ rows, k % q.2.1 ≠ q.2.2

private lemma checked_rows (q : ℕ × ℕ × ℕ) (hq : q ∈ rows) :
    2 ≤ q.1 ∧ q.1 ≤ 127 ∧
    Nat.ModEq q.1 (11 ^ q.2.1) 1 ∧ (11 ^ q.2.2 + 10) % q.1 = 0 := by
  simp only [rows, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with h | h | h | h | h | h <;> subst q <;> norm_num [Nat.ModEq]

private lemma period_congruence (p period k : ℕ) (h : Nat.ModEq p (11 ^ period) 1) :
    Nat.ModEq p (11 ^ k + 10) (11 ^ (k % period) + 10) := by
  have hmul := (Nat.ModEq.refl (11 ^ (k % period))).mul (h.pow (k / period))
  rw [← pow_mul, ← pow_add, Nat.mod_add_div, one_pow, mul_one] at hmul
  exact hmul.add (Nat.ModEq.refl 10)

/-- Every prime in the tail evades every listed proper-divisor class. -/
theorem new_periods_excluded (k : ℕ) (hk : 40 < k) (hp : (11 ^ k + 10).Prime) :
    Escapes k := by
  intro q hq hrem
  obtain ⟨hqlo, hqhi, hper, hres⟩ := checked_rows q hq
  have he : (11 ^ k + 10) % q.1 = (11 ^ (k % q.2.1) + 10) % q.1 :=
    period_congruence q.1 q.2.1 k hper
  rw [hrem, hres] at he
  have hdiv := Nat.dvd_of_mod_eq_zero he
  have hpow : (11 : ℕ) ^ 3 ≤ 11 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at hpow
  rcases hp.eq_one_or_self_of_dvd q.1 hdiv with h | h <;> omega

/-- The surviving exponents divisible by six. -/
def H1 : Prop :=
  ∀ k : ℕ, 40 < k → k % 6 = 0 → Escapes k → (11 ^ k + 10).Prime →
    Odd (Nat.digits 10 (11 ^ k + 10)).length →
    (Nat.digits 10 (11 ^ k + 10)).reverse ≠ Nat.digits 10 (11 ^ k + 10)

/-- The surviving exponents congruent to two modulo six. -/
def H2 : Prop :=
  ∀ k : ℕ, 40 < k → k % 6 = 2 → Escapes k → (11 ^ k + 10).Prime →
    Odd (Nat.digits 10 (11 ^ k + 10)).length →
    (Nat.digits 10 (11 ^ k + 10)).reverse ≠ Nat.digits 10 (11 ^ k + 10)

theorem main : H1 → H2 → OMA.R_oeis_a144247_R1_H2_R1.H2 := by
  intro h₁ h₂ k hk hres hp hl
  have he := new_periods_excluded k hk hp
  rcases hres with h | h
  · exact h₁ k hk h he hp hl
  · exact h₂ k hk h he hp hl

end OMA.R_oeis_a144247_R1_H2_R1_H2_R1

