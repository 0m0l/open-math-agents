import OMAReductions.R_Erdos396_erdos_396_R51
import Mathlib

/-! A sufficient construction that pays for the last factor of an aligned
window using two distinct primes of comparable size. -/

namespace OMA.R_Erdos396_erdos_396_R51_H2_R3

open Finset

/-- Two second-place carries and the Catalan divisibility pay for the final
factor of the window. -/
def H1 : Prop :=
  ∀ k p q : ℕ, let a := k + 1
    p.Prime → q.Prime → a < p → p < q →
    (2 * a + 1) * p ≤ 2 * a * q → a * q < (a + 1) * p →
    (2 * a - 1) * q ≤ 2 * a * p →
    a * p * q ∣ (a * p * q + k).centralBinom

/-- At each positive width select primes in the indicated range whose aligned
endpoint also pays for the preceding terms. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → let a := k + 1
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a < p ∧ p < q ∧
      (2 * a + 1) * p ≤ 2 * a * q ∧ a * q < (a + 1) * p ∧
      (2 * a - 1) * q ≤ 2 * a * p ∧
      let n := a * p * q + k
      (∏ r ∈ a.factorial.primeFactors, r ^ (a.factorial.factorization r + 1)) ∣ n + 1 ∧
      n.descFactorial k ∣ n.centralBinom

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R51.H2 := by
  intro hsemi hwitness k
  by_cases hk : k = 0
  · subst k
    refine ⟨1, by decide, ?_, fun p hp _ => ?_⟩
    · change (∏ r ∈ (1 : ℕ).primeFactors, r ^ ((1 : ℕ).factorization r + 1)) ∣ 2
      simp
    · change (1 : ℕ).factorization p ≤ _
      simp
  obtain ⟨p, q, hp, hq, hap, hpq, hlow, hmid, hhigh, hM, hprefix⟩ :=
    hwitness k (Nat.pos_of_ne_zero hk)
  let a := k + 1
  let n := a * p * q + k
  have hkn : k < n := by
    have hpos : 0 < a * p * q := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos k) hp.pos) hq.pos
    change k < a * p * q + k
    omega
  have hlast : n - k = a * p * q := by simp [n]
  have hlastdvd : n - k ∣ n.centralBinom := by
    rw [hlast]
    exact hsemi k p q hp hq hap hpq hlow hmid hhigh
  have hlastpos : 0 < n - k := by omega
  have hprefixpos : 0 < n.descFactorial k := Nat.descFactorial_pos.mpr (by omega)
  refine ⟨n, hkn, hM, fun r hr har => ?_⟩
  have hcarry :
      n.centralBinom.factorization r =
        ((Ico 1 (Nat.log r (n + n) + 1)).filter
          (fun j => r ^ j ≤ n % r ^ j + n % r ^ j)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hr (Nat.lt_succ_self (Nat.log r (n + n)))]
  rw [← hcarry, Nat.descFactorial_succ, Nat.factorization_mul hlastpos.ne' hprefixpos.ne']
  simp only [Finsupp.add_apply]
  by_cases hrd : r ∣ n - k
  · have hnot : ¬ r ∣ n.descFactorial k := by
      have remainder (j : ℕ) (hj : j ≤ k) (hd : r ∣ n - j) : n % r = j := by
        rw [show n = (n - j) + j by omega, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd]
        simp [Nat.mod_eq_of_lt (by omega : j < r)]
      rw [Nat.descFactorial_eq_prod_range]
      intro hd
      obtain ⟨j, hj, hdiv⟩ := (hr.prime.dvd_finsetProd_iff _).mp hd
      have hjk := mem_range.mp hj
      have heq := (remainder j hjk.le hdiv).symm.trans (remainder k le_rfl hrd)
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
    exact ((Nat.factorization_le_iff_dvd hlastpos.ne' (Nat.centralBinom_ne_zero n)).mpr hlastdvd) r
  · rw [Nat.factorization_eq_zero_of_not_dvd hrd, zero_add]
    exact ((Nat.factorization_le_iff_dvd hprefixpos.ne' (Nat.centralBinom_ne_zero n)).mpr hprefix) r

end OMA.R_Erdos396_erdos_396_R51_H2_R3
