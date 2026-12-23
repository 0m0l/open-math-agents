import OMAReductions.R_mo_235576_R3

/-!
# Elimination of `q = 2` for `15 ∣ b` and prime-parity split

Reduction of `OMA.R_mo_235576_R3.H2`:
1. Proves unconditionally that if `15 ∣ b`, then `b^2 - 1 < 2 * (sigma 1 (b^2) - b^2)`,
   so `q = 2` cannot satisfy `b^2 - 1 = q * (sigma 1 (b^2) - b^2)` (using the lower bound
   `sigma 1 (d * k) >= sigma 1 d * k` for `15 ∣ b` and `sigma 1 225 = 403 > 3 * 225 / 2`).
2. Splits the remaining cases (`Odd b`, `b.primeFactors.Nontrivial`, `q.Prime`) into:
   - `H1`: `q = 2` with `¬ 15 ∣ b`;
   - `H2`: `Odd q`.
-/

namespace OMA.R_mo_235576_R3_H2_R1

open ArithmeticFunction

private lemma sigma_one_mul_ge_mul_sigma {d k : ℕ} (hk : k ≠ 0) :
    sigma 1 d * k ≤ sigma 1 (d * k) := by
  have hsub : d.divisors.image (· * k) ⊆ (d * k).divisors := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    have ha_d : a ∣ d := (Nat.mem_divisors.mp ha).1
    have hd_ne : d ≠ 0 := (Nat.mem_divisors.mp ha).2
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right ha_d k, mul_ne_zero hd_ne hk⟩
  calc sigma 1 d * k
      = (∑ a ∈ d.divisors, a) * k := by simp [ArithmeticFunction.sigma_apply]
    _ = ∑ a ∈ d.divisors, a * k := Finset.sum_mul _ _ _
    _ = ∑ x ∈ d.divisors.image (· * k), x := by
          rw [Finset.sum_image]
          intro a _ b _ h
          exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk) h
    _ ≤ ∑ x ∈ (d * k).divisors, x := Finset.sum_le_sum_of_subset hsub
    _ = sigma 1 (d * k) := by simp [ArithmeticFunction.sigma_apply]

private lemma not_q_two_of_dvd_15 {b : ℕ} (hb : b ≠ 0) (h15 : 15 ∣ b) :
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2) := by
  obtain ⟨m, rfl⟩ := h15
  have hm : m ≠ 0 := fun h => hb (by simp [h])
  have hsq : (15 * m) ^ 2 = 225 * (m ^ 2) := by ring
  have h225 : sigma 1 225 = 403 := by
    have : sigma 1 225 = ∑ a ∈ (225 : ℕ).divisors, a := by simp [ArithmeticFunction.sigma_apply]
    rw [this]; decide
  have hge : 403 * m ^ 2 ≤ sigma 1 ((15 * m) ^ 2) := by
    rw [hsq, ← h225]
    exact sigma_one_mul_ge_mul_sigma (pow_ne_zero 2 hm)
  have h225_le : 225 * m ^ 2 ≤ sigma 1 ((15 * m) ^ 2) := by omega
  intro heq
  rw [hsq] at heq hge h225_le
  have hm2 : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m (Nat.pos_of_ne_zero hm)
  omega

/-- Remaining `q = 2` case with `¬ 15 ∣ b`. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → b.primeFactors.Nontrivial → ¬ 15 ∣ b →
    b ^ 2 - 1 ≠ 2 * (sigma 1 (b ^ 2) - b ^ 2)

/-- Remaining odd-prime quotient case. -/
def H2 : Prop :=
  ∀ b q : ℕ, Odd b → b.primeFactors.Nontrivial → q.Prime → Odd q →
    b ^ 2 - 1 ≠ q * (sigma 1 (b ^ 2) - b ^ 2)

theorem main : H1 → H2 → OMA.R_mo_235576_R3.H2 := by
  intro h1 h2 b q hb hnt hq
  rcases hq.eq_two_or_odd with rfl | hodd
  · by_cases h15 : 15 ∣ b
    · have hb0 : b ≠ 0 := by rintro rfl; simp at hb
      exact not_q_two_of_dvd_15 hb0 h15
    · exact h1 b hb hnt h15
  · exact h2 b q hb hnt hq (Nat.odd_iff.mpr hodd)

end OMA.R_mo_235576_R3_H2_R1
