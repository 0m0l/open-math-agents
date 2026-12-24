import OMAReductions.R_mse_1402023_R1_H1_R1
import Mathlib

/-! Even case of the support statement. An even solution with odd divisor sum has the form
`2 ^ a * r ^ 2` with `r` odd, because an odd number with odd divisor sum is a square.
The two hypotheses split on the parity of the exponent `a`. -/

-- Credit: @bigdegenenergy

namespace OMA.R_mse_1402023_R1_H1_R1_H1_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem isSquare_of_odd_sigma : ∀ m : ℕ, Odd m → Odd (σ 1 m) → IsSquare m := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro hodd hs
    have hpo : Odd p := by
      rcases Nat.even_or_odd p with h | h
      · exact absurd hodd (Nat.not_odd_iff_even.mpr (h.pow_of_ne_zero he.ne'))
      · exact h
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at hs
    rw [Finset.odd_sum_iff_odd_card_odd] at hs
    have hfil : (Finset.range (e + 1)).filter (fun i => Odd (p ^ i)) = Finset.range (e + 1) := by
      apply Finset.filter_true_of_mem
      intro i _
      exact hpo.pow
    rw [hfil, Finset.card_range] at hs
    obtain ⟨j, hj⟩ : Even e := by
      rcases Nat.even_or_odd e with h | h
      · exact h
      · exfalso
        have : Even (e + 1) := h.add_one
        exact (Nat.not_even_iff_odd.mpr hs) this
    exact ⟨p ^ j, by rw [hj, pow_add]⟩
  | zero =>
    intro h
    exact (Nat.not_odd_iff_even.mpr ⟨0, rfl⟩ h).elim
  | one =>
    intro _ _
    exact ⟨1, rfl⟩
  | coprime a b ha hb hab iha ihb =>
    intro hodd hs
    rw [Nat.odd_mul] at hodd
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at hs
    exact (iha hodd.1 hs.1).mul (ihb hodd.2 hs.2)

/-- Odd exponent of 2: `n = 2 ^ a * r ^ 2` with `a` odd and `r` odd is never a solution. -/
def H1 : Prop :=
  ∀ n a r : ℕ, Odd a → Odd r → n = 2 ^ a * r ^ 2 →
    σ 1 ((σ 1 n) ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n) → False

/-- Even positive exponent of 2: `n = 2 ^ a * r ^ 2` with `a ≥ 2` even and `r` odd
is never a solution. -/
def H2 : Prop :=
  ∀ n a r : ℕ, 0 < a → Even a → Odd r → n = 2 ^ a * r ^ 2 →
    σ 1 ((σ 1 n) ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n) → False

theorem main : H1 → H2 → OMA.R_mse_1402023_R1_H1_R1.H1 := by
  intro h1 h2
  unfold OMA.R_mse_1402023_R1_H1_R1.H1
  intro n hn h2n hs hid
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hcop : Nat.Coprime (2 ^ a) m := by
    apply Nat.Coprime.pow_left
    rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hm
  have hm2 : ¬ 2 ∣ m := by
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hm
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exfalso
      subst h
      rw [pow_zero, one_mul] at h2n
      exact hm2 h2n
    · exact h
  have hsm : Odd (σ 1 m) := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop] at hs
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd, Nat.odd_mul] at hs
    exact hs.2
  obtain ⟨r, hr⟩ := isSquare_of_odd_sigma m hm hsm
  have hro : Odd r := by
    rw [hr] at hm
    exact (Nat.odd_mul.mp hm).1
  have hn2 : 2 ^ a * m = 2 ^ a * r ^ 2 := by rw [hr, sq]
  rcases Nat.even_or_odd a with hae | hao
  · exact h2 _ a r ha hae hro hn2 hid
  · exact h1 _ a r hao hro hn2 hid

end OMA.R_mse_1402023_R1_H1_R1_H1_R1
