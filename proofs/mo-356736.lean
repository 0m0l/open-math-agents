import OMAStatements.S_mo_356736

namespace Model356736
open ArithmeticFunction

def Values (n f s : ℕ) : Prop := n.totient = f ∧ sigma 1 n = s

lemma start : Values (2^9) (2^8) 1023 := by
  constructor
  · rw [Nat.totient_prime_pow Nat.prime_two (by decide : 0 < 9)]
    decide
  · rw [sigma_one_apply_prime_pow Nat.prime_two]
    decide

lemma extend {n f s p : ℕ} (v : Values n f s) (hp : Nat.Prime p) (hc : n.Coprime p) :
    Values (n*p) (f*(p-1)) (s*(1+p)) := by
  have sp := sigma_one_apply_prime_pow (i := 1) hp
  simp [Finset.sum_range_succ] at sp
  constructor
  · rw [Nat.totient_mul hc, Nat.totient_prime hp, v.1]
  · rw [isMultiplicative_sigma.map_mul_of_coprime hc, v.2, sp]

lemma finish {n f s : ℕ} (v : Values n f s) (e : s = (n+f)*2) : (n+n.totient) ∣ sigma 1 n := by
  rw [v.1, v.2, e]
  exact dvd_mul_right _ _

abbrev N : ℕ := 2^9 * 5 * 11 * 83 * 89 * 101 * 191831

set_option maxHeartbeats 4000000 in
lemma divides : (N + N.totient) ∣ sigma 1 N := by
  have v₁ := extend start (by norm_num : Nat.Prime 5) (by decide)
  have v₂ := extend v₁ (by norm_num : Nat.Prime 11) (by decide)
  have v₃ := extend v₂ (by norm_num : Nat.Prime 83) (by decide)
  have v₄ := extend v₃ (by norm_num : Nat.Prime 89) (by decide)
  have v₅ := extend v₄ (by norm_num : Nat.Prime 101) (by decide)
  have v₆ := extend v₅ (by norm_num : Nat.Prime 191831) (by decide)
  exact finish v₆ (by norm_num)

end Model356736

open Model356736

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356736.main) := by
  intro h
  exact (by decide : ¬ 6 ∣ N) (h N (by decide) (by decide) divides)
