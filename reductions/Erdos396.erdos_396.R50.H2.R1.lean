import OMAReductions.R_Erdos396_erdos_396_R50

namespace OMA.R_Erdos396_erdos_396_R50_H2_R1

open Finset

/-- The last k+1 digits of n in base p are all p-1. The resulting carries
cover the p-valuation of the block. -/
def H1 : Prop :=
  ∀ k n p : ℕ, k < n → p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1 →
    ((n - k).ascFactorial (k + 1)).factorization p ≤ k + 1 ∧
    k + 1 ≤ ((Ico 1 (Nat.log p (n + n) + 1)).filter fun i =>
      p ^ i ≤ n % p ^ i + n % p ^ i).card

/-- Find a point in the prescribed progression avoiding carry deficits
for individual multiples of primes larger than the block length. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧ (k + 1).factorial ^ (k + 1) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ j : ℕ, j ≤ k → p ∣ n - k + j →
      (n - k + j).factorization p ≤ ((Ico 1 (Nat.log p (n + n) + 1)).filter fun i =>
        p ^ i ≤ n % p ^ i + n % p ^ i).card

/-- Reflection about a multiple of p^m preserves the valuation of each
offset from 1 to m, hence that of their product. -/
lemma reflected_block (n m p : ℕ) (hp : p.Prime) (hm : m ≤ n) (hd : p ^ m ∣ n + 1) :
    (n.descFactorial m).factorization p = m.factorial.factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hn : n - m ≠ 0 := by omega
    have hm' : m + 1 ≠ 0 := Nat.succ_ne_zero _
    have hv := Nat.factorization_lt p hm'
    have hoff (i : ℕ) (hi : i ≤ m + 1) : p ^ i ∣ n - m ↔ p ^ i ∣ m + 1 := by
      rw [show n - m = n + 1 - (m + 1) by omega]
      exact Nat.dvd_sub_iff_right (by omega) (dvd_trans (pow_dvd_pow p hi) hd)
    have he : (n - m).factorization p = (m + 1).factorization p := by
      apply le_antisymm
      · by_contra! h
        exact Nat.pow_succ_factorization_not_dvd hm' hp
          ((hoff _ hv).mp ((hp.pow_dvd_iff_le_factorization hn).mpr h))
      · exact (hp.pow_dvd_iff_le_factorization hn).mp
          ((hoff _ hv.le).mpr ((hp.pow_dvd_iff_le_factorization hm').mpr le_rfl))
    rw [Nat.descFactorial_succ, Nat.factorial_succ,
      Nat.factorization_mul hn (Nat.descFactorial_pos.mpr (by omega : m ≤ n)).ne',
      Nat.factorization_mul hm' (Nat.factorial_ne_zero m), Finsupp.add_apply,
      Finsupp.add_apply, he, ih (by omega) (dvd_trans (pow_dvd_pow p (Nat.le_succ m)) hd)]

lemma small_primes : H1 := by
  intro k n p hn hp _ hd
  constructor
  · rw [← Nat.add_descFactorial_eq_ascFactorial',
      show n - k + (k + 1) - 1 = n by omega, reflected_block n (k + 1) p hp hn hd]
    exact (Nat.factorization_factorial_le_div_pred hp _).trans (Nat.div_le_self _ _)
  · have hlog := Nat.le_log_of_pow_le hp.one_lt
      ((Nat.le_of_dvd (by omega : 0 < n + 1) hd).trans (by omega : n + 1 ≤ n + n))
    have hcard : (Ico 1 (k + 2)).card = k + 1 := by rw [Nat.card_Ico]; omega
    refine hcard.ge.trans (card_le_card ?_)
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hi₁, by omega⟩, ?_⟩
    have hmod := Nat.mod_eq_zero_of_dvd (dvd_trans (pow_dvd_pow p (by omega : i ≤ k + 1)) hd)
    have hpow : 1 < p ^ i := one_lt_pow₀ hp.one_lt (by omega)
    cases hq : p ^ i with
    | zero => omega
    | succ q =>
      rw [hq] at hmod
      rw [Nat.succ_mod_succ_eq_zero_iff.mp hmod]
      omega

lemma block_pos (a m : ℕ) (ha : 0 < a) : 0 < a.ascFactorial m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.ascFactorial_succ]; exact Nat.mul_pos (by omega) ih

lemma single_hit (a m p b : ℕ) (ha : 0 < a) (hm : m < p)
    (h : ∀ j : ℕ, j < m → p ∣ a + j → (a + j).factorization p ≤ b) :
    (a.ascFactorial m).factorization p ≤ b := by
  induction m generalizing b with
  | zero => simp
  | succ m ih =>
    rw [Nat.ascFactorial_succ, Nat.factorization_mul (by omega : a + m ≠ 0) (block_pos a m ha).ne',
      Finsupp.add_apply]
    by_cases hd : p ∣ a + m
    · have hz : (a.ascFactorial m).factorization p ≤ 0 := by
        apply ih 0 (by omega)
        intro j hj hjd
        have he : p ∣ m - j := by
          simpa only [Nat.add_sub_add_left] using Nat.dvd_sub hd hjd
        have := Nat.le_of_dvd (by omega : 0 < m - j) he
        omega
      have := h m (by omega) hd
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hd, zero_add]
      exact ih b (by omega) fun j hj => h j (by omega)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R50.H2 := by
  intro small large k
  obtain ⟨n, hn, hmod, hlarge⟩ := large k
  refine ⟨n, hn, (Nat.factorization_le_iff_dvd
    (block_pos (n - k) (k + 1) (by omega)).ne' (Nat.centralBinom_pos n).ne').mp ?_⟩
  intro p
  by_cases hp : p.Prime
  · have hc : n.centralBinom.factorization p =
        ((Ico 1 (Nat.log p (n + n) + 1)).filter fun i =>
          p ^ i ≤ n % p ^ i + n % p ^ i).card := by
      unfold Nat.centralBinom
      rw [two_mul]
      exact Nat.factorization_choose' hp (Nat.lt_succ_self _)
    rw [hc]
    by_cases hs : p ≤ k + 1
    · have hd := dvd_trans (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hs) (k + 1)) hmod
      obtain ⟨hblock, hcarry⟩ := small k n p hn hp hs hd
      exact hblock.trans hcarry
    · exact single_hit _ _ _ _ (by omega) (by omega)
        fun j hj => hlarge p hp (by omega) j (by omega)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R50_H2_R1
