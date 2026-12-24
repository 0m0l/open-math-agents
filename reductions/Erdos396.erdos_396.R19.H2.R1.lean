import OMAReductions.R_Erdos396_erdos_396_R19

namespace OMA.R_Erdos396_erdos_396_R19_H2_R1

open Finset

/-- An interval shorter than p contains at most one multiple of p.
If its endpoint modulo p² is at least the length, that multiple is squarefree at p. -/
def H1 : Prop :=
  ∀ m n p : ℕ, m ≤ n → p.Prime → m < p → p ∣ n.descFactorial m →
    n % p < m ∧ (m ≤ n % (p ^ 2) → (n.descFactorial m).factorization p ≤ 1)

/-- A residue avoidance problem on a fixed progression. For large primes whose
multiples occur in the interval, exclude square multiples and require one
upper-half residue of the shifted endpoint at some higher power. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ n : ℕ, m ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ 2 * m → p ^ m ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → 2 * m < p → n % p < m →
      m ≤ n % (p ^ 2) ∧ ∃ j : ℕ, 2 ≤ j ∧ p ^ j ≤ 2 * ((n - m) % (p ^ j)))

lemma two_carries (x p j : ℕ) (hp : p.Prime) (hj : 2 ≤ j)
    (h : p ≤ 2 * (x % p)) (hh : p ^ j ≤ 2 * (x % (p ^ j))) :
    2 ≤ x.centralBinom.factorization p := by
  let b := Nat.log p (x + x) + j + 1
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp (b := b) (by unfold b; omega)]
  have hs : ({1, j} : Finset ℕ) ⊆
      {i ∈ Ico 1 b | p ^ i ≤ x % p ^ i + x % p ^ i} := by
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp only [mem_filter, mem_Ico, pow_one]
      unfold b
      omega
    · simp only [mem_filter, mem_Ico]
      unfold b
      omega
  have hc := card_le_card hs
  simpa [show 1 ≠ j by omega] using hc

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R19.H2 := by
  intro interval sieve k matching
  obtain ⟨n, hn, prog, avoid⟩ := sieve (k + 1) (by omega)
  refine ⟨n, hn, ?_, ?_⟩
  · intro p hp hsmall
    have hd := prog p hp (by omega)
    rw [matching p n hp hn hd]
    exact (Nat.factorization_factorial_le_div_pred hp _).trans
      ((Nat.div_le_self _ _).trans
        ((hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mp
          (hd.trans (Nat.succ_dvd_centralBinom n))))
  · intro p hp hlarge hd
    obtain ⟨hr, bound⟩ := interval (k + 1) n p hn hp (by omega) hd
    obtain ⟨hs, j, hj, high⟩ := avoid p hp (by omega) hr
    have low : p ≤ 2 * ((n - (k + 1)) % p) := by
      have he : n % p = (((n - (k + 1)) % p) + (k + 1)) % p := by
        rw [Nat.mod_add_mod, Nat.sub_add_cancel hn]
      by_contra! h
      rw [Nat.mod_eq_of_lt (show (n - (k + 1)) % p + (k + 1) < p by omega)] at he
      omega
    apply (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_pos _).ne').mpr
    exact (show 2 * (n.descFactorial (k + 1)).factorization p ≤ 2 by
      have := bound hs
      omega).trans (two_carries _ p j hp hj low high)

end OMA.R_Erdos396_erdos_396_R19_H2_R1
