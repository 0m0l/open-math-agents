import OMAReductions.R_Erdos396_erdos_396_R36

namespace OMA.R_Erdos396_erdos_396_R36_H2_R1

open Finset

/-- On this progression the first k+1 digits are maximal for every small prime.
The valuations of n-i there agree with those of i+1, so the cost is
the valuation of (k+1)!, covered by these carries. -/
def H1 : Prop :=
  ∀ k n : ℕ, k < n → (Nat.factorial (2*k)) ^ (k+1) ∣ n+1 →
    ∀ p : ℕ, p.Prime → p ≤ 2*k →
      (n.descFactorial (k+1)).factorization p ≤ n.centralBinom.factorization p

/-- Find a point on the progression where each prime power dividing
a single shift has enough upper-half residues strictly above its exponent.
The first a residues for p^a dividing n-i are all i, hence too small. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ (Nat.factorial (2*k)) ^ (k+1) ∣ n+1 ∧
    ∀ p : ℕ, p.Prime → 2*k < p → ∀ i : ℕ, i ≤ k → ∀ a : ℕ,
      p^a ∣ n-i →
      a ≤ ((Ico (a+1) (Nat.log p (2*n)+1)).filter
        (fun j => p^j ≤ 2*(n % p^j))).card

private lemma single (n p m : ℕ) (hp : p.Prime) (hm : m ≤ n) (hs : m ≤ p)
    (hd : p ∣ n.descFactorial m) :
    ∃ i < m, p ^ (n.descFactorial m).factorization p ∣ n-i ∧ p ∣ n-i := by
  induction m with
  | zero => simp [hp.not_dvd_one] at hd
  | succ m ih =>
    rw [Nat.descFactorial_succ] at hd ⊢
    rw [Nat.factorization_mul (by omega : n-m ≠ 0)
      (Nat.descFactorial_pos.mpr (by omega : m ≤ n)).ne', Finsupp.add_apply]
    by_cases h : p ∣ n.descFactorial m
    · obtain ⟨i, hi, ha, hb⟩ := ih (by omega) (by omega) h
      have hn : ¬ p ∣ n-m := by
        intro he
        have hdiff := Nat.dvd_sub hb he
        have := Nat.le_of_dvd (by omega : 0 < n-i-(n-m)) hdiff
        omega
      rw [Nat.factorization_eq_zero_of_not_dvd hn, zero_add]
      exact ⟨i, by omega, ha, hb⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd h, add_zero]
      exact ⟨m, by omega, (hp.pow_dvd_iff_le_factorization (by omega : n-m ≠ 0)).mpr
        le_rfl, (hp.dvd_mul.mp hd).resolve_right h⟩

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R36.H2 := by
  intro small large k
  obtain ⟨n, hn, hprog, good⟩ := large k
  refine ⟨n, hn, ?_, ?_⟩
  · intro p hp _
    by_cases h : p ≤ 2*k
    · exact small k n hn hprog p hp h
    by_cases hd : p ∣ n.descFactorial (k+1)
    · obtain ⟨i, hi, ha, _⟩ := single n p (k+1) hp hn (by omega) hd
      have hc := good p hp (by omega) i (by omega) _ ha
      refine hc.trans ?_
      unfold Nat.centralBinom
      rw [two_mul, Nat.factorization_choose' hp (Nat.lt_succ_self (Nat.log p (n+n)))]
      apply card_le_card
      intro j hj
      simp only [mem_filter, mem_Ico, two_mul] at hj ⊢
      exact ⟨⟨by omega, hj.1.2⟩, hj.2⟩
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · intro p hp hbig hc hd
    obtain ⟨i, hi, ha, hb⟩ := single n p (k+1) hp hn (by omega) hd
    have hl : Nat.log p (2*n) < 3 := Nat.log_lt_of_lt_pow (by omega) hc
    have hpos := good p hp hbig i (by omega) 1 (by simpa using hb)
    obtain ⟨j, hj⟩ := card_pos.mp hpos
    simp only [mem_filter, mem_Ico] at hj
    have he : j = 2 := by omega
    subst j
    refine ⟨?_, hj.2⟩
    intro hs
    have hv : 2 ≤ (n.descFactorial (k+1)).factorization p := (hp.pow_dvd_iff_le_factorization
      (Nat.descFactorial_pos.mpr hn).ne').mp hs
    have hz := good p hp hbig i (by omega) _ ha
    rw [Ico_eq_empty_of_le (by omega), filter_empty, card_empty] at hz
    omega

end OMA.R_Erdos396_erdos_396_R36_H2_R1
