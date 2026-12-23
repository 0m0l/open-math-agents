import OMAReductions.R_Erdos396_erdos_396_R37

namespace OMA.R_Erdos396_erdos_396_R37_H2_R1

open Finset

/-- Local padding lemma. The trailing maximal digits pay for the factorial,
and subtracting k+1 from n needs no borrow. -/
def H1 : Prop :=
  ∀ k n p : ℕ, k < n → p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1 →
    (n.descFactorial (k + 1)).factorization p ≤ ((Ico 1 (Nat.log p (n + n) + 1)).filter fun i =>
    p ^ i ≤ n % p ^ i + n % p ^ i).card

/-- Find a point on the small-prime progression avoiding one initial
residue interval per remaining prime. The modulus depends on the number
of upper-half residues of n among powers of that prime. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → p ≤ n →
      k < n % (p ^ (((Ico 1 (Nat.log p (n + n) + 1)).filter fun i =>
    p ^ i ≤ n % p ^ i + n % p ^ i).card + 1))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R37.H2 := by
  intro small avoid k
  obtain ⟨n, hn, pad, gap⟩ := avoid k
  refine ⟨n, n, by omega, hn, ?_, ?_⟩
  · intro m hm _ p _ hp hmp
    have := Nat.mul_le_mul_right p hm
    rw [one_mul] at this
    omega
  intro p hp _
  let c := ((Ico 1 (Nat.log p (n + n) + 1)).filter fun i =>
    p ^ i ≤ n % p ^ i + n % p ^ i).card
  have hc : n.centralBinom.factorization p = c := by
    simpa [Nat.centralBinom, two_mul, c] using
      (Nat.factorization_choose' (n := n) (k := n) hp (Nat.lt_succ_self _))
  rw [hc]
  by_cases h : p ≤ k + 1
  · exact small k n p hn hp h (pad p hp h)
  have hg : k < n % (p ^ (c + 1)) := by
    by_cases hpn : p ≤ n
    · exact gap p hp (by omega) hpn
    rw [Nat.mod_eq_of_lt (show n < p ^ (c + 1) from
      lt_of_lt_of_le (by omega : n < p) (Nat.le_self_pow (by omega) _))]
    exact hn
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.choose_pos hn).ne',
    Finsupp.add_apply, Nat.factorization_factorial_eq_zero_of_lt (by omega : k + 1 < p),
    zero_add, Nat.factorization_choose hp hn (Nat.lt_succ_self _)]
  suffices ((Ico 1 (Nat.log p n + 1)).filter fun i =>
      p ^ i ≤ (k + 1) % p ^ i + (n - (k + 1)) % p ^ i) ⊆
      Ico 1 (c + 1) by
    simpa using card_le_card this
  intro i hi
  obtain ⟨hi, hb⟩ := mem_filter.mp hi
  refine mem_Ico.mpr ⟨(mem_Ico.mp hi).1, ?_⟩
  by_contra! hle
  have hr : k < n % p ^ i := by
    rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow p hle)] at hg
    exact lt_of_lt_of_le hg (Nat.mod_le _ _)
  have ht := Nat.mod_lt n (pow_pos hp.pos i)
  have hu := Nat.mod_lt (n - (k + 1)) (pow_pos hp.pos i)
  rw [Nat.mod_eq_of_lt (by omega : k + 1 < p ^ i)] at hb
  have eq := Nat.add_mod (k + 1) (n - (k + 1)) (p ^ i)
  rw [Nat.add_sub_of_le hn, Nat.mod_eq_of_lt (by omega : k + 1 < p ^ i),
    Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by omega :
      k + 1 + (n - (k + 1)) % p ^ i - p ^ i < p ^ i)] at eq
  omega

end OMA.R_Erdos396_erdos_396_R37_H2_R1
