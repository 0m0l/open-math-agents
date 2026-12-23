import OMAReductions.R_oeis_a105402_R1_H2_R1
import Mathlib.NumberTheory.Multiplicity

open ArithmeticFunction

private lemma geom_length_lt {x k : ℕ} (hx : 1 < x) (hk : 1 < k) :
    k < ∑ r ∈ Finset.range k, x ^ r := by
  calc
    k = ∑ _r ∈ Finset.range k, (1 : ℕ) := by simp
    _ < ∑ r ∈ Finset.range k, x ^ r := by
      exact Finset.sum_lt_sum (fun r _ => Nat.one_le_pow r x hx.le)
        ⟨1, Finset.mem_range.mpr hk, by simpa using hx⟩

private lemma geom_dvd_sub_one {q k : ℕ} :
    q ∣ (∑ r ∈ Finset.range (k + 1), q ^ r) - 1 := by
  rw [Finset.sum_range_succ', pow_zero, Nat.add_sub_cancel]
  exact Finset.dvd_sum fun r _ => dvd_pow_self q (Nat.succ_ne_zero r)

private lemma geom_prime_pow_lt_cycle {p q n i j : ℕ}
    (hp : 1 < p) (hq : q.Prime) (ho : Odd q) (hpq : ¬ q ∣ p)
    (hn : 1 < n) (h : (∑ r ∈ Finset.range n, p ^ r) = q ^ i)
    (hj0 : 0 < j) (hj : q ∣ p ^ j - 1) : q ^ i < p ^ j := by
  have hprod : q ^ i * (p - 1) = p ^ n - 1 := by
    rw [← h]
    exact geom_sum_mul_of_one_le hp.le n
  have hi : i ≠ 0 := by
    intro hi
    have hlt := geom_length_lt hp hn
    rw [h, hi, pow_zero] at hlt
    omega
  have hnq : q ∣ p ^ n - 1 := hprod ▸ (dvd_pow_self q hi).mul_right (p - 1)
  let d := n.gcd j
  have hd : 0 < d := Nat.gcd_pos_of_pos_left j (by omega)
  have hdq : q ∣ p ^ d - 1 := by
    simpa only [d, Nat.pow_sub_one_gcd_pow_sub_one] using Nat.dvd_gcd hnq hj
  obtain ⟨k, hk⟩ := Nat.gcd_dvd_left n j
  have hk0 : k ≠ 0 := by
    intro h0
    simp [h0] at hk
    omega
  have hpd : 1 < p ^ d := by
    simpa using Nat.pow_lt_pow_right hp (show 0 < d from hd)
  let S := ∑ r ∈ Finset.range k, (p ^ d) ^ r
  let T := ∑ r ∈ Finset.range d, p ^ r
  have hfactor : S * (p ^ d - 1) = p ^ n - 1 := by
    rw [hk, pow_mul]
    exact geom_sum_mul_of_one_le hpd.le k
  have hsmall : T * (p - 1) = p ^ d - 1 := geom_sum_mul_of_one_le hp.le d
  have hST : S * T = q ^ i := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < p - 1 by omega)
    rw [Nat.mul_assoc, hsmall, hfactor, hprod]
  obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow hq).mp ⟨T, hST.symm⟩
  have hk1 : k = 1 := by
    by_contra hne
    have : Fact q.Prime := ⟨hq⟩
    have hqpd : ¬ q ∣ p ^ d := fun hqd => hpq (hq.dvd_of_dvd_pow hqd)
    have hv := padicValNat.pow_sub_pow ho hpd hdq hqpd hk0
    have hseries : S * (p ^ d - 1) = (p ^ d) ^ k - 1 :=
      geom_sum_mul_of_one_le hpd.le k
    rw [one_pow, ← hseries, hs, padicValNat.mul (pow_ne_zero _ hq.ne_zero)
      (by omega : p ^ d - 1 ≠ 0), padicValNat.prime_pow] at hv
    have he : s = padicValNat q k := by omega
    have hle : q ^ s ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0)
      ((padicValNat_dvd_iff_le hk0).mpr he.le)
    have hlt : k < S := geom_length_lt hpd (by omega)
    omega
  have hdj : n ∣ j := by
    rw [hk, hk1, Nat.mul_one]
    exact Nat.gcd_dvd_right n j
  have hlt : q ^ i < p ^ n := by
    have hle : q ^ i ≤ q ^ i * (p - 1) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hpos : 0 < p ^ n := pow_pos (by omega) _
    omega
  exact hlt.trans_le (Nat.pow_le_pow_right hp.le (Nat.le_of_dvd hj0 hdj))

theorem OMA.solution : OMA.R_oeis_a105402_R1_H2_R1.H1 := by
  intro p q a b i j hp hq hpq hop hoq ha hb hpw hqw
  rw [sigma_one_apply_prime_pow hp] at hpw
  rw [sigma_one_apply_prime_pow hq] at hqw
  have hpj : q ∣ p ^ j - 1 := by rw [← hqw]; exact geom_dvd_sub_one
  have hqi : p ∣ q ^ i - 1 := by rw [← hpw]; exact geom_dvd_sub_one
  have hqp : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have hpq' : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hi0 : 0 < i := by
    by_contra! hi
    have hlt := geom_length_lt hp.one_lt (show 1 < 2 * a + 1 by omega)
    rw [hpw, show i = 0 by omega, pow_zero] at hlt
    omega
  have hj0 : 0 < j := by
    by_contra! hj
    have hlt := geom_length_lt hq.one_lt (show 1 < 2 * b + 1 by omega)
    rw [hqw, show j = 0 by omega, pow_zero] at hlt
    omega
  exact (geom_prime_pow_lt_cycle hp.one_lt hq hoq hqp (by omega) hpw hj0 hpj).not_ge
    (geom_prime_pow_lt_cycle hq.one_lt hp hop hpq' (by omega) hqw hi0 hqi).le
