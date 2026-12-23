import OMAReductions.R_Erdos396_erdos_396_R44

namespace OMA.R_Erdos396_erdos_396_R44_H2_R1

open Finset

open scoped Classical

/-- For fixed small primes, carry deficits have density zero. -/
def H1 : Prop :=
  ∀ k C : ℕ, ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
    C * ((Ioc k X).filter fun n => ∃ p : ℕ, p.Prime ∧ p ≤ k+1 ∧
      ((Ico 1 (Nat.log p (2*n) + 1)).filter fun i => p^i ≤ n % p^i + n % p^i).card < n.factorization p + (k.factorial.factorization p + ((n-1).choose k).factorization p)).card < X

/-- Positive upper density for the simultaneous tests at primes larger
than the block length, where each prime hits at most one factor. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧
    X ≤ C * ((Ioc k X).filter fun n => ∀ p : ℕ, p.Prime → k+1 < p →
      n.factorization p + (k.factorial.factorization p + ((n-1).choose k).factorization p) ≤ ((Ico 1 (Nat.log p (2*n) + 1)).filter fun i => p^i ≤ n % p^i + n % p^i).card).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R44.H2 := by
  classical
  intro hs hl k
  obtain ⟨C, hC⟩ := hl k
  obtain ⟨M, hM⟩ := hs k C
  obtain ⟨X, hX, hx⟩ := hC M
  have hex : ∃ n : ℕ, k < n ∧ ∀ p : ℕ, p.Prime → n.factorization p + (k.factorial.factorization p + ((n-1).choose k).factorization p) ≤ ((Ico 1 (Nat.log p (2*n) + 1)).filter fun i => p^i ≤ n % p^i + n % p^i).card := by
    by_contra! h
    apply (not_lt_of_ge hx)
    refine lt_of_le_of_lt (Nat.mul_le_mul_left C (card_le_card ?_)) (hM X hX)
    intro n hn
    obtain ⟨hi, hg⟩ := mem_filter.mp hn
    obtain ⟨p, hp, hf⟩ := h n (mem_Ioc.mp hi).1
    exact mem_filter.mpr ⟨hi, p, hp, le_of_not_gt fun ht =>
      (not_lt_of_ge (hg p hp ht)) hf, hf⟩
  obtain ⟨n, hn, h⟩ := hex
  have hn0 : n ≠ 0 := by omega
  refine ⟨n, hn, ?_, ?_⟩
  · intro p hp _
    have hc := h p hp
    have hub : ((Ico 1 (Nat.log p (2*n) + 1)).filter fun i => p^i ≤ n % p^i + n % p^i).card ≤ Nat.log p (2*n) - n.factorization p := by
      have hs' : ((Ico 1 (Nat.log p (2*n) + 1)).filter fun i =>
          p^i ≤ n % p^i + n % p^i) ⊆
          Ico (n.factorization p + 1) (Nat.log p (2*n) + 1) := by
        intro i hi
        obtain ⟨hi, he⟩ := mem_filter.mp hi
        refine mem_Ico.mpr ⟨?_, (mem_Ico.mp hi).2⟩
        by_contra! ht
        have hd : p^i ∣ n := (pow_dvd_pow p (by omega : i ≤ n.factorization p)).trans
          (Nat.ordProj_dvd n p)
        rw [Nat.mod_eq_zero_of_dvd hd] at he
        exact (not_lt_of_ge he) (pow_pos hp.pos i)
      simpa using card_le_card hs'
    exact le_trans (Nat.pow_le_pow_right hp.pos (by omega :
      2 * n.factorization p + k.factorial.factorization p ≤ Nat.log p (2*n)))
      (Nat.pow_log_le_self p (by omega))
  · have he : n.descFactorial (k+1) = n * (k.factorial * (n-1).choose k) := by
      cases n with
      | zero => contradiction
      | succ m => rw [Nat.succ_descFactorial_succ, Nat.descFactorial_eq_factorial_mul_choose,
          Nat.succ_sub_one]
    rw [he]
    have hf := (Nat.factorial_pos k).ne'
    have hb := (Nat.choose_pos (by omega : k ≤ n-1)).ne'
    apply (Nat.factorization_le_iff_dvd (mul_ne_zero hn0 (mul_ne_zero hf hb))
      (Nat.centralBinom_pos n).ne').mp
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_mul hn0 (mul_ne_zero hf hb), Nat.factorization_mul hf hb,
        Nat.centralBinom, Nat.factorization_choose hp (by omega : n ≤ 2*n)
          (Nat.lt_succ_self _), show 2*n-n = n by omega]
      exact h p hp
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

end OMA.R_Erdos396_erdos_396_R44_H2_R1
