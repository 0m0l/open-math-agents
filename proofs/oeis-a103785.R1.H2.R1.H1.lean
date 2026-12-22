import OMAReductions.R_oeis_a103785_R1_H2_R1
import Mathlib

open OMA.S_oeis_a103785

private lemma bit_complement_sum :
    ∀ (i n k : ℕ), i < n → k < 2 ^ n →
      ((2 ^ n - 1 - k) / 2 ^ i) % 2 + (k / 2 ^ i) % 2 = 1
  | 0, n, k, hi, hk => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      simp only [pow_zero, Nat.div_one]
      omega
  | i + 1, n, k, hi, hk => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
      have hdiv_c : (2 ^ (m + 1) - 1 - k) / 2 = 2 ^ m - 1 - k / 2 := by omega
      have hk_div : k / 2 < 2 ^ m := by omega
      rw [show 2 ^ (i + 1) = 2 * 2 ^ i by rw [pow_succ'], ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_c]
      exact bit_complement_sum i m (k / 2) (by omega) hk_div

private lemma a019565_pos (x : ℕ) : 1 ≤ a019565 x := by
  unfold a019565
  exact Finset.prod_pos fun i _ =>
    (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i).pos

private lemma dvd_a019565_iff {x i : ℕ} (hi_le : i ≤ x) :
    Nat.nth Nat.Prime i ∣ a019565 x ↔ x / 2 ^ i % 2 = 1 := by
  set pi := Nat.nth Nat.Prime i
  have hpi : pi.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i
  constructor
  · intro hd
    by_contra hnot
    have hcop : Nat.Coprime pi (a019565 x) := by
      unfold a019565
      apply Nat.Coprime.prod_right
      intro j hj
      have hj_bit : x / 2 ^ j % 2 = 1 := (Finset.mem_filter.mp hj).2
      have hne_ij : i ≠ j := fun heq => hnot (heq ▸ hj_bit)
      have hpj : (Nat.nth Nat.Prime j).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime j
      have hne_p : pi ≠ Nat.nth Nat.Prime j := fun heq =>
        hne_ij (Nat.nth_injective Nat.infinite_setOf_prime heq)
      exact (Nat.coprime_primes hpi hpj).mpr hne_p
    exact hpi.not_dvd_one ((Nat.Prime.coprime_iff_not_dvd hpi).mp hcop hd).elim
  · intro hbit
    unfold a019565
    exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hbit⟩)

private lemma not_dvd_a019565_of_bit_zero {x i : ℕ} (hbit : x / 2 ^ i % 2 = 0) :
    ¬ (Nat.nth Nat.Prime i ∣ a019565 x) := by
  set pi := Nat.nth Nat.Prime i
  have hpi : pi.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i
  have hcop : Nat.Coprime pi (a019565 x) := by
    unfold a019565
    apply Nat.Coprime.prod_right
    intro j hj
    have hj_bit : x / 2 ^ j % 2 = 1 := (Finset.mem_filter.mp hj).2
    have hne_ij : i ≠ j := by intro heq; subst heq; omega
    have hpj : (Nat.nth Nat.Prime j).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOf_prime j
    have hne_p : pi ≠ Nat.nth Nat.Prime j := fun heq =>
      hne_ij (Nat.nth_injective Nat.infinite_setOf_prime heq)
    exact (Nat.coprime_primes hpi hpj).mpr hne_p
  exact (Nat.Prime.coprime_iff_not_dvd hpi).mp hcop

theorem OMA.solution : OMA.R_oeis_a103785_R1_H2_R1.H1 := by
  intro n k hn hk hsieve
  set S := a019565 (2 ^ n - 1 - k) + a019565 k
  have hS_ge2 : 2 ≤ S := by
    have h1 := a019565_pos (2 ^ n - 1 - k)
    have h2 := a019565_pos k
    dsimp [S]; omega
  by_contra hnp
  set q := S.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ S := Nat.minFac_dvd S
  have hqsq : q ^ 2 ≤ S := Nat.minFac_sq_le_self (by omega) hnp
  by_cases hq_le : q ≤ Nat.nth Nat.Prime (n - 1)
  · set i := Nat.count Nat.Prime q
    have hqi : Nat.nth Nat.Prime i = q := Nat.nth_count hq
    have hi_lt : i < n := by
      have hle_cnt : Nat.count Nat.Prime q ≤ Nat.count Nat.Prime (Nat.nth Nat.Prime (n - 1)) :=
        Nat.count_monotone Nat.Prime hq_le
      rw [Nat.count_nth_of_infinite Nat.infinite_setOf_prime] at hle_cnt
      dsimp [i]; omega
    have hsum := bit_complement_sum i n k hi_lt hk
    have h2i_pos : 1 ≤ 2 ^ i := Nat.one_le_pow i 2 (by decide)
    rcases (by omega : ((2 ^ n - 1 - k) / 2 ^ i % 2 = 1 ∧ k / 2 ^ i % 2 = 0) ∨
        ((2 ^ n - 1 - k) / 2 ^ i % 2 = 0 ∧ k / 2 ^ i % 2 = 1)) with ⟨hb1, hb0⟩ | ⟨hb0, hb1⟩
    · have hi_le_c : i ≤ 2 ^ n - 1 - k := by
        have hdiv_pos : 1 ≤ (2 ^ n - 1 - k) / 2 ^ i := by
          rcases Nat.eq_zero_or_pos ((2 ^ n - 1 - k) / 2 ^ i) with h0 | hp
          · simp [h0] at hb1
          · exact hp
        calc
          i ≤ 2 ^ i := le_of_lt Nat.lt_two_pow_self
          _ = 1 * 2 ^ i := (one_mul _).symm
          _ ≤ ((2 ^ n - 1 - k) / 2 ^ i) * 2 ^ i := Nat.mul_le_mul_right _ hdiv_pos
          _ ≤ 2 ^ n - 1 - k := Nat.div_mul_le_self _ _
      have hd1 : q ∣ a019565 (2 ^ n - 1 - k) := by
        rw [← hqi]; exact (dvd_a019565_iff hi_le_c).mpr hb1
      have hnd2 : ¬ (q ∣ a019565 k) := by
        rw [← hqi]; exact not_dvd_a019565_of_bit_zero hb0
      exact hnd2 ((Nat.dvd_add_right hd1).mp hqd)
    · have hi_le_k : i ≤ k := by
        have hdiv_pos : 1 ≤ k / 2 ^ i := by
          rcases Nat.eq_zero_or_pos (k / 2 ^ i) with h0 | hp
          · simp [h0] at hb1
          · exact hp
        calc
          i ≤ 2 ^ i := le_of_lt Nat.lt_two_pow_self
          _ = 1 * 2 ^ i := (one_mul _).symm
          _ ≤ (k / 2 ^ i) * 2 ^ i := Nat.mul_le_mul_right _ hdiv_pos
          _ ≤ k := Nat.div_mul_le_self _ _
      have hd2 : q ∣ a019565 k := by
        rw [← hqi]; exact (dvd_a019565_iff hi_le_k).mpr hb1
      have hnd1 : ¬ (q ∣ a019565 (2 ^ n - 1 - k)) := by
        rw [← hqi]; exact not_dvd_a019565_of_bit_zero hb0
      exact hnd1 ((Nat.dvd_add_left hd2).mp hqd)
  · exact hsieve q hq (by omega) hqsq hqd
