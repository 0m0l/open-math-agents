import OMAReductions.R_Erdos396_erdos_396_R31

namespace OMA.R_Erdos396_erdos_396_R31_H2_R1

open Nat Finset

/- Take m = k + 1. For p ≤ m the progression forces the first m+1
digits of n to be p-1. Thus subtracting m needs no borrows, and
doubling gives at least m+1 carries, enough for the factorial. -/
def H1 : Prop :=
  ∀ m n p : ℕ, m ≤ n → p.Prime → p ≤ m → (m.factorial) ^ (m + 1) ∣ n + 1 →
    (n.descFactorial m).factorization p ≤ n.centralBinom.factorization p

/-- Above m, only compare visits of the residues to two intervals.
The left interval counts borrows in n - m, the right counts carries in n + n. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ n : ℕ, max m 4 < n ∧ m.factorial ^ (m + 1) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → m < p → p ≤ n →
      #{i ∈ Ico 1 (log p (n + n) + 1) | n % p ^ i < m} ≤
      #{i ∈ Ico 1 (log p (n + n) + 1) | p ^ i ≤ 2 * (n % p ^ i)}

lemma borrow (m n q : ℕ) (hm : m ≤ n) (hq : m < q) :
    q ≤ m % q + (n - m) % q ↔ n % q < m := by
  have he : n % q = (m % q + (n - m) % q) % q := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hm]
  rw [Nat.mod_eq_of_lt hq] at he ⊢
  have hl := Nat.mod_lt (n - m) (show 0 < q by omega)
  by_cases h : q ≤ m + (n - m) % q
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (show m + (n - m) % q - q < q by omega)] at he
    omega
  · rw [Nat.mod_eq_of_lt (lt_of_not_ge h)] at he
    omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R31.H2 := by
  intro small large k
  obtain ⟨n, hn, hd, hc⟩ := large (k + 1) (by omega)
  have hmn : k + 1 ≤ n := by omega
  have allp : ∀ p : ℕ, p.Prime → p ≤ n →
      (n.descFactorial (k + 1)).factorization p ≤ n.centralBinom.factorization p := by
    intro p hp hpn
    by_cases hs : p ≤ k + 1
    · exact small _ _ _ hmn hp hs hd
    have hlt := lt_of_not_ge hs
    have hb : log p n < log p (n + n) + 1 :=
      Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hmn).ne',
      Finsupp.add_apply, Nat.factorization_factorial_eq_zero_of_lt hlt, zero_add,
      Nat.factorization_choose hp hmn hb, Nat.centralBinom_eq_two_mul_choose, two_mul,
      Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    have he : (Ico 1 (log p (n + n) + 1)).filter
        (fun i => p ^ i ≤ (k + 1) % p ^ i + (n - (k + 1)) % p ^ i) =
        (Ico 1 (log p (n + n) + 1)).filter (fun i => n % p ^ i < k + 1) := by
      apply Finset.filter_congr
      intro i hi
      exact borrow _ _ _ hmn (hlt.trans_le (Nat.le_self_pow (by have := (mem_Ico.mp hi).1; omega) _))
    rw [he]
    simpa only [two_mul] using hc p hp hlt hpn
  refine ⟨n, by omega, fun p hp h => allp p hp (by omega), ?_⟩
  intro p hp hbig hpn hdvd
  have hv := hp.factorization_pos_of_dvd (Nat.descFactorial_pos.mpr hmn).ne' hdvd
  have hz := allp p hp hpn
  rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul (by omega) hpn hbig] at hz
  omega

end OMA.R_Erdos396_erdos_396_R31_H2_R1
