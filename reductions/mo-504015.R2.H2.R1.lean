import OMAReductions.R_mo_504015_R2

/-!
# Witness for `q = 2` and mod-4 split for primitive roots modulo larger primes

Reduction of `OMA.R_mo_504015_R2.H2`:
1. Proves unconditionally the case `q = 2`, with witness `p = 3` (`orderOf (2 : ZMod 3) = 2`).
2. Splits the remaining odd primes into:
   - `H1`: `q % 4 = 1`;
   - `H2`: `q % 4 = 3 ∧ ¬ (2 * q + 1).Prime`.
-/

namespace OMA.R_mo_504015_R2_H2_R1

private lemma case_two :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ orderOf ((2 : ℕ) : ZMod p) = p - 1 := by
  refine ⟨3, by decide, by decide, ?_⟩
  have h1 : ((2 : ℕ) : ZMod 3) ^ 1 ≠ 1 := by decide
  have h2 : ((2 : ℕ) : ZMod 3) ^ 2 = 1 := by decide
  have hdvd : orderOf ((2 : ℕ) : ZMod 3) ∣ 2 := orderOf_dvd_of_pow_eq_one h2
  have hne1 : orderOf ((2 : ℕ) : ZMod 3) ≠ 1 := fun h =>
    h1 (by rw [← h]; exact pow_orderOf_eq_one ((2 : ℕ) : ZMod 3))
  have hle : orderOf ((2 : ℕ) : ZMod 3) ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hpos : 0 < orderOf ((2 : ℕ) : ZMod 3) := Nat.pos_of_dvd_of_pos hdvd (by decide)
  omega

/-- Remaining primes with `q ≡ 1 (mod 4)`. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q % 4 = 1 →
    ∃ p : ℕ, p.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1

/-- Remaining primes with `q ≡ 3 (mod 4)` that are not Sophie Germain primes. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q % 4 = 3 → ¬ (2 * q + 1).Prime →
    ∃ p : ℕ, p.Prime ∧ q < p ∧ orderOf (q : ZMod p) = p - 1

theorem main : H1 → H2 → OMA.R_mo_504015_R2.H2 := by
  intro h1 h2 q hq hcond
  rcases hq.eq_two_or_odd with rfl | hodd
  · exact case_two
  have h4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
  rcases h4 with h | h
  · exact h1 q hq h
  · rcases hcond with hne | hnp
    · omega
    · exact h2 q hq h hnp

end OMA.R_mo_504015_R2_H2_R1
