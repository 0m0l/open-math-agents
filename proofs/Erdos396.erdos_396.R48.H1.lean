import OMAReductions.R_Erdos396_erdos_396_R48
import Mathlib

/-!
# Erdos396.erdos_396.R48.H1: central binomial bounds and descending-factorial cofactors

Vandermonde gives `∑ C(n,i)^2 = C(2n,n)`; Cauchy-Schwarz on `∑ 1 * C(n,i) = 2^n` gives
`4^n ≤ (n+1) * C(2n,n)`; the remaining facts are Mathlib lemmas, and the cofactor bound follows
from `descFactorial ≤ n^(k+1)`.
-/

namespace OMA.E396R48H1

lemma four_pow_le (n : ℕ) : 4 ^ n ≤ (n + 1) * n.centralBinom := by
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1)) (fun _ => (1 : ℕ))
    (fun i => n.choose i)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at cs
  rw [Nat.sum_range_choose, Nat.sum_range_choose_sq, ← Nat.centralBinom_eq_two_mul_choose] at cs
  calc 4 ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ _ := cs

end OMA.E396R48H1

open OMA.E396R48H1 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R48.H1 := by
  refine ⟨fun n => ⟨?_, four_pow_le n, ?_⟩, fun k n hkn => ⟨?_, Nat.descFactorial_le_pow n (k + 1), ?_⟩⟩
  · rw [Nat.sum_range_choose_sq, Nat.centralBinom_eq_two_mul_choose]
  · intro hn
    exact Nat.centralBinom_lt_four_pow (by omega)
  · have := Nat.pow_sub_le_descFactorial n (k + 1)
    rwa [show n + 1 - (k + 1) = n - k by omega] at this
  · constructor
    · rintro ⟨q, hq⟩
      refine ⟨q, hq, ?_⟩
      calc 4 ^ n ≤ (n + 1) * n.centralBinom := four_pow_le n
        _ = (n + 1) * (n.descFactorial (k + 1) * q) := by rw [hq]
        _ ≤ (n + 1) * (n ^ (k + 1) * q) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow n (k + 1)))
        _ = (n + 1) * n ^ (k + 1) * q := by ring
    · rintro ⟨q, hq, _⟩
      exact ⟨q, hq⟩
