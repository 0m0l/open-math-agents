import OMAStatements.S_oeis_a392775

/-!
# Reduction of OEIS A392775

Splits Sun's conjecture into primality of `leastModulus c n`, the asymptotic limit
`leastModulus c n / n → 4`, and the special case `a n` being prime for `n > 1`.
-/

namespace OMA.R_oeis_a392775_R1

open OMA.S_oeis_a392775

/-- Primality of `leastModulus c n` for `c ≡ ±3 (mod 8)` and `n ≥ |c|`. -/
def H1 : Prop :=
  ∀ c : ℤ, (c ≡ 3 [ZMOD 8] ∨ c ≡ -3 [ZMOD 8]) →
    ∀ n : ℕ, 0 < n → (c.natAbs : ℕ) ≤ n → (leastModulus c n).Prime

/-- Asymptotic limit `leastModulus c n / n → 4` for `c ≡ ±3 (mod 8)`. -/
def H2 : Prop :=
  ∀ c : ℤ, (c ≡ 3 [ZMOD 8] ∨ c ≡ -3 [ZMOD 8]) →
    Filter.Tendsto (fun n : ℕ => (leastModulus c n : ℝ) / n) Filter.atTop (nhds 4)

/-- Special case: `a n` is prime for all `n > 1`. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → (a n).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a392775.main := by
  intro h1 h2 h3
  exact ⟨fun c hc => ⟨h1 c hc, h2 c hc⟩, h3⟩

end OMA.R_oeis_a392775_R1
