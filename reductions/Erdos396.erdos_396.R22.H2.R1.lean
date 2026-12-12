import OMAReductions.R_Erdos396_erdos_396_R22

namespace OMA.R_Erdos396_erdos_396_R22_H2_R1

open Finset
open OMA.R_Erdos396_erdos_396_R22

/-- A terminal block of maximal base-p digits pays for the factorial. -/
def H1 : Prop :=
  ∀ m n p : ℕ, p.Prime → p ^ m ∣ n + 1 →
    m.factorial.factorization p ≤ n.centralBinom.factorization p

/-- Sieve on a progression. Outside the prescribed primes, exclude square
divisors of individual shifts and primes whose powers all miss the upper half. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    ∀ i p : ℕ, i ≤ k → p.Prime → k + 1 < p → p ∣ n - i →
      ¬ p ^ 2 ∣ n - i ∧ ∃ j : ℕ, 0 < j ∧ p ^ j ≤ 2 * (n % p ^ j)

lemma carries {n p b : ℕ} (hp : p.Prime) (hb : Nat.log p (n+n) < b) :
    n.centralBinom.factorization p =
      #{j ∈ Ico 1 b | p ^ j ≤ 2 * (n % p ^ j)} := by
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]
  simp only [two_mul]

theorem small : H1 := by
  intro m n p hp hd
  let b := Nat.log p (n+n) + m + 1
  rw [carries (b := b) hp (by unfold b; omega)]
  apply (Nat.factorization_factorial_le_div_pred hp m).trans
  apply (Nat.div_le_self m (p-1)).trans
  have hc : (Ico 1 (m+1)).card = m := by simp
  apply hc ▸ (show (Ico 1 (m+1)).card ≤ _ from ?_)
  apply card_le_card
  intro j hj
  obtain ⟨hl, hu⟩ := mem_Ico.mp hj
  refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hl, by unfold b; omega⟩, ?_⟩
  have ht : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
  have hd' := (pow_dvd_pow p (show j ≤ m by omega)).trans hd
  have hh := Nat.le_mod_add_mod_of_dvd_add_of_not_dvd
    (show p ^ j ∣ 1 + n by rwa [add_comm]) (fun h => (Nat.not_le_of_lt ht) (Nat.le_of_dvd Nat.one_pos h))
  rw [Nat.mod_eq_of_lt ht] at hh
  omega

lemma residue {n i p : ℕ} (hi : i ≤ n) (hip : i < p) (hd : p ∣ n-i) :
    n % p = i := by
  calc
    n % p = (n-i+i) % p := by rw [Nat.sub_add_cancel hi]
    _ = i := by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt hip]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R22.H2 := by
  intro hs he k hprog
  obtain ⟨n, hn, hlow, hhigh⟩ := he k
  have hall : ∀ p : ℕ, p.Prime →
      (n.descFactorial (k+1)).factorization p ≤ n.centralBinom.factorization p := by
    intro p hp
    by_cases hl : p ≤ k+1
    · have hd := hlow p hp hl
      rw [hprog p n hp hn hd]
      exact hs _ _ _ hp hd
    rw [descFactorial_factorization_eq_sum (by omega)]
    by_cases hex : ∃ i : ℕ, i ≤ k ∧ p ∣ n-i
    · obtain ⟨i, hi, hd⟩ := hex
      obtain ⟨hsq, j, hj, hjc⟩ := hhigh i p hi hp (by omega) hd
      rw [sum_eq_single_of_mem i (mem_range.mpr (by omega))]
      · have hlt : (n-i).factorization p < 2 :=
          lt_of_not_ge fun h => hsq ((hp.pow_dvd_iff_le_factorization (by omega)).mpr h)
        apply (show (n-i).factorization p ≤ 1 by omega).trans
        rw [carries (b := Nat.log p (n+n) + j + 1) hp (by omega)]
        exact card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj, by omega⟩, hjc⟩⟩
      · intro a ha hai
        have ha' := mem_range.mp ha
        apply Nat.factorization_eq_zero_of_not_dvd
        intro hda
        exact hai ((residue (by omega) (by omega) hda).symm.trans
          (residue (by omega) (by omega) hd))
    · rw [sum_eq_zero]
      · exact Nat.zero_le _
      intro i hi
      exact Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hex ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), hd⟩
  refine ⟨n, hn, Nat.prod_primeFactors_dvd _ |>.trans ?_, fun p hp _ => hall p hp⟩
  apply (Nat.factorization_le_iff_dvd (descFactorial_ne_zero_of_le (by omega))
    (Nat.centralBinom_pos n).ne').mp
  intro p
  by_cases hp : p.Prime
  · exact hall p hp
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R22_H2_R1
