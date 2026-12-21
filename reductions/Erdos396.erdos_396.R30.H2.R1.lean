import OMAReductions.R_Erdos396_erdos_396_R30

namespace OMA.R_Erdos396_erdos_396_R30_H2_R1

open Finset

/-- Fixed-prime exceptions have density zero. For fixed k the valuations of
the k+1 factors have geometric tails, while typical carry counts grow. -/
def H1 : Prop :=
  ∀ k d : ℕ, ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ S : Finset ℕ, S ⊆ range X →
    (∀ n ∈ S, ∃ p : ℕ, p.Prime ∧ p ≤ k ∧
      #{i ∈ Ico 1 (Nat.log p (n + n) + 1) | p ^ i ≤ n % p ^ i + n % p ^ i} < (n.descFactorial (k + 1)).factorization p) →
    d * S.card < X

/-- Positive upper density of smooth blocks with sufficient intermediate
prime carries. The smoothness cutoff leaves room for rounding n/p down.
No carry conditions are imposed for the fixed primes up to k. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ d : ℕ, ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    ∃ S : Finset ℕ, S ⊆ range X ∧ X ≤ d * S.card ∧
      ∀ n ∈ S, k < n ∧
        (∀ p : ℕ, p.Prime → k < p → p ≤ Nat.sqrt n →
          (n.descFactorial (k + 1)).factorization p ≤ #{i ∈ Ico 1 (Nat.log p (n + n) + 1) | p ^ i ≤ n % p ^ i + n % p ^ i}) ∧
        ∀ p : ℕ, p.Prime → k < p → p ∣ n.descFactorial (k + 1) →
          p * p + p ≤ 2 * n

lemma carry_eq (n p : ℕ) (hp : p.Prime) :
    n.centralBinom.factorization p = #{i ∈ Ico 1 (Nat.log p (n + n) + 1) | p ^ i ≤ n % p ^ i + n % p ^ i} := by
  unfold Nat.centralBinom
  rw [two_mul]
  exact Nat.factorization_choose' hp (Nat.lt_succ_self _)

lemma second_digit (n p : ℕ) (hp : p.Prime) (hs : Nat.sqrt n < p)
    (hb : p * p + p ≤ 2 * n) :
    ∃ i ∈ range (Nat.log p (2 * n) + 1), p ≤ 2 * ((n / p ^ i) % p) := by
  have hq : n / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (Nat.sqrt_lt.mp hs)
  refine ⟨1, mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
  · apply Nat.le_log_of_pow_le hp.one_lt
    rw [pow_one]
    omega
  · rw [pow_one, Nat.mod_eq_of_lt hq]
    have hr := Nat.mod_lt n hp.pos
    have he := Nat.mod_add_div n p
    by_contra! h
    have hm := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
    nlinarith

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R30.H2 := by
  intro sparse dense k
  obtain ⟨d, hd⟩ := dense k
  obtain ⟨N, hN⟩ := sparse k d
  obtain ⟨X, hx, S, hs, hsize, good⟩ := hd N
  by_contra fail
  apply (Nat.not_lt_of_ge hsize)
  apply hN X hx S hs
  intro n hn
  obtain ⟨hkn, mid, smooth⟩ := good n hn
  by_contra! small
  apply fail
  refine ⟨n, hkn, ?_, ?_⟩
  · intro p hp hbound
    rw [carry_eq n p hp]
    rcases le_or_gt p k with h | h
    · exact small p hp h
    · exact mid p hp h ((le_max_iff.mp hbound).resolve_left (by omega))
  · intro p hp hlarge hdvd
    obtain ⟨hk, ht⟩ := max_lt_iff.mp hlarge
    exact second_digit n p hp ht (smooth p hp hk hdvd)

end OMA.R_Erdos396_erdos_396_R30_H2_R1
