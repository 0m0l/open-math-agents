import OMAReductions.R_Erdos396_erdos_396_R40

namespace OMA.R_Erdos396_erdos_396_R40_H2_R1

open Finset

/-- Local stability near -1. Each of the m factors has valuation less than m
since adding i+1 to n-i gives a multiple of p^m and 0 < i+1 ≤ m < p^m. -/
def H1 : Prop :=
  ∀ m n p : ℕ, 0 < m → m ≤ n → p.Prime → p ^ m ∣ n + 1 →
    (n.descFactorial m).factorization p ≤ m * m

/-- Seek a block ending just before a common multiple of the small prime powers.
For each large prime power dividing a block entry, ask for e distinct upper-half
digits of n in base p. Positions are numbered from one at the units digit.
This sufficient condition ignores carries propagated through middle digits. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ n : ℕ, m ≤ n ∧
    (∀ p : ℕ, p.Prime → p < 2 * m → p ^ (m * m) ∣ n + 1) ∧
    ∀ p i e : ℕ, p.Prime → 2 * m ≤ p → i < m → 0 < e → p ^ e ∣ n - i →
      ∃ s : Finset ℕ, e ≤ s.card ∧
        ∀ j ∈ s, 0 < j ∧ p ≤ 2 * ((n % p ^ j) / p ^ (j - 1))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R40.H2 := by
  intro localBound blocks k
  obtain ⟨n, hn, small, large⟩ := blocks (k + 1) (by omega)
  refine ⟨n, hn, ?_, ?_⟩
  · intro p hp hlt
    have hd := small p hp hlt
    have hpow : p ^ (k + 1) ∣ n + 1 :=
      (pow_dvd_pow p (show k + 1 ≤ (k + 1) * (k + 1) by nlinarith)).trans hd
    apply (localBound _ n p (by omega : 0 < k + 1) hn hp hpow).trans
    exact (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mp
      (hd.trans (Nat.succ_dvd_centralBinom n))
  · intro p hp hge
    let D := (Ico 1 (Nat.log p (2 * n) + 1)).filter (fun j => n % p ^ j < k + 1)
    change D.card ≤ _
    by_cases h : D.Nonempty
    · let e := D.max' h
      obtain ⟨he, hr⟩ := mem_filter.mp (show e ∈ D from max'_mem D h)
      have hepos := (mem_Ico.mp he).1
      have hcard : D.card ≤ e := by
        have hs : D ⊆ Icc 1 e := by
          intro j hj
          exact mem_Icc.mpr ⟨(mem_Ico.mp (mem_filter.mp hj).1).1, le_max' D j hj⟩
        simpa using card_le_card hs
      have hd : p ^ e ∣ n - n % p ^ e := by
        refine ⟨n / p ^ e, ?_⟩
        have := Nat.mod_add_div n (p ^ e)
        omega
      obtain ⟨s, hs, digits⟩ := large p _ e hp hge hr hepos hd
      apply (hcard.trans hs).trans
      apply card_le_card
      intro j hj
      obtain ⟨hjpos, hdigit⟩ := digits j hj
      have hc : p ^ j ≤ 2 * (n % p ^ j) := by
        calc
          p ^ j = p * p ^ (j - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hjpos]
          _ ≤ 2 * ((n % p ^ j) / p ^ (j - 1)) * p ^ (j - 1) :=
            Nat.mul_le_mul_right _ hdigit
          _ ≤ _ := by
            rw [Nat.mul_assoc]
            exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      have hjlog := Nat.le_log_of_pow_le hp.one_lt
        (hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j))))
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hjpos, Nat.lt_succ_of_le hjlog⟩, hc⟩
    · simp [not_nonempty_iff_eq_empty.mp h]

end OMA.R_Erdos396_erdos_396_R40_H2_R1
