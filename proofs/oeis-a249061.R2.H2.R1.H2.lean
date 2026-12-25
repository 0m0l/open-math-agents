import OMAReductions.R_oeis_a249061_R2_H2_R1
import Mathlib

-- Credit: @pankajarm. The local obstruction vanishes, including the prime two.
-- Continues the finite sieve observation by @hafidh561 in #162112.

/- Working modulo p² makes division by two valid also at p = 2,
where one factor of the modulus is lost. -/
private lemma triangular_mod_prime {p k r : ℕ} (hp : p.Prime)
    (hk : k ≡ r [MOD p^2]) :
    k * (k+1) / 2 ≡ r * (r+1) / 2 [MOD p] := by
  have h : 2 * (k * (k+1) / 2) ≡ 2 * (r * (r+1) / 2) [MOD p^2] := by
    rw [Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one k),
      Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one r)]
    exact hk.mul (hk.add_right 1)
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact h.cancel_left_div_gcd (by decide)
  · rw [pow_two] at h
    exact Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hodd)) (h.of_mul_right p)

theorem OMA.solution : OMA.R_oeis_a249061_R2_H2_R1.H2 := by
  intro n k p hp hk
  rw [(Nat.ModEq.add_left n (triangular_mod_prime hp hk)).dvd_iff (dvd_refl p)]
  by_cases hn : p ∣ n
  · rw [if_pos hn]
    change ¬ p ∣ n + 1
    rw [Nat.dvd_add_right hn]
    exact fun h => hp.ne_one (Nat.dvd_one.mp h)
  · rw [if_neg hn]
    exact hn
