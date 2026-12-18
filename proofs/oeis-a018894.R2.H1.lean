import OMAReductions.R_oeis_a018894_R2
import Mathlib

namespace OeisA018894R2H1

open ArithmeticFunction

theorem ratio_mul_coprime {x y : ℕ} (h : Nat.Coprime x y) :
    OMA.S_oeis_a018894.ratio (x * y) =
      OMA.S_oeis_a018894.ratio x * OMA.S_oeis_a018894.ratio y := by
  unfold OMA.S_oeis_a018894.ratio
  rw [isMultiplicative_sigma.map_mul_of_coprime h, Nat.totient_mul h]
  push_cast
  rw [mul_div_mul_comm]

theorem ratio_nonneg (k : ℕ) : 0 ≤ OMA.S_oeis_a018894.ratio k := by
  unfold OMA.S_oeis_a018894.ratio
  positivity

theorem sigma_pow_succ {p : ℕ} (hp : p.Prime) (b : ℕ) :
    sigma 1 (p ^ (b + 1)) = p * sigma 1 (p ^ b) + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ, mul_comm]

theorem sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow (i := 1) hp
  rw [pow_one] at h
  rw [h]
  simp [Finset.sum_range_succ, add_comm]

theorem ineq (p S : ℚ) (b : ℕ) (hp : 2 ≤ p) (hS : 1 ≤ S) :
    (p * S + 1) / (p ^ (b + 1) * (p - 1)) ≤ (p + 1) / (p - 1) * (S / (p ^ b * (p - 1))) := by
  have h1 : 0 < p - 1 := by linarith
  have hpb : 0 < p ^ b := by positivity
  rw [pow_succ, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (p * S + 1) * (p - 1) ≤ (p + 1) * S * p := by nlinarith
  calc (p * S + 1) * ((p - 1) * (p ^ b * (p - 1)))
        = ((p * S + 1) * (p - 1)) * (p ^ b * (p - 1)) := by ring
    _ ≤ ((p + 1) * S * p) * (p ^ b * (p - 1)) := by
        apply mul_le_mul_of_nonneg_right h2; positivity
    _ = (p + 1) * S * (p ^ b * p * (p - 1)) := by ring

theorem key {p : ℕ} (hp : p.Prime) (a : ℕ) :
    OMA.S_oeis_a018894.ratio (p ^ (a + 1)) ≤
      OMA.S_oeis_a018894.ratio p * OMA.S_oeis_a018894.ratio (p ^ a) := by
  rcases a with _ | b
  · simp [OMA.S_oeis_a018894.ratio]
  · unfold OMA.S_oeis_a018894.ratio
    rw [sigma_pow_succ hp (b + 1), Nat.totient_prime_pow_succ hp,
      Nat.totient_prime_pow_succ hp, Nat.totient_prime hp, sigma_prime hp]
    have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
    have hS1 : 1 ≤ sigma 1 (p ^ (b + 1)) := by
      rw [sigma_pow_succ hp b]; omega
    generalize sigma 1 (p ^ (b + 1)) = s at hS1 ⊢
    have hs : (1 : ℚ) ≤ (s : ℚ) := by exact_mod_cast hS1
    have hcast : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
      rw [Nat.cast_sub hp.one_le]; simp
    push_cast
    rw [hcast]
    exact ineq (p : ℚ) (s : ℚ) b hp2 hs

end OeisA018894R2H1

theorem OMA.solution : OMA.R_oeis_a018894_R2.H1 := by
  unfold OMA.R_oeis_a018894_R2.H1
  intro p n hp hn
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hcop : ∀ k, Nat.Coprime (p ^ k) m := fun k =>
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  rw [← mul_assoc, ← pow_succ', OeisA018894R2H1.ratio_mul_coprime (hcop _),
    OeisA018894R2H1.ratio_mul_coprime (hcop _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (OeisA018894R2H1.key hp a)
    (OeisA018894R2H1.ratio_nonneg m)
