import OMAReductions.R_Erdos396_erdos_396_R28

namespace OMA.R_Erdos396_erdos_396_R28_H2_R1

open Finset

private theorem restore (n m : ℕ) (h : 2 * m ≤ n) :
    n.descFactorial m *
      (2 ^ m * (n + 1).ascFactorial (n - 2 * m) *
        ∏ i ∈ range m, (2 * (n - i) - 1)) = (n + 1).ascFactorial n := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine Eq.trans ?_ (ih (by omega))
    have e : n - 2 * m = n - 2 * (m + 1) + 1 + 1 := by omega
    rw [Nat.descFactorial_succ, pow_succ, prod_range_succ, e,
      Nat.ascFactorial_succ, Nat.ascFactorial_succ,
      show n + 1 + (n - 2 * (m + 1) + 1) = 2 * (n - m) by omega,
      show n + 1 + (n - 2 * (m + 1)) = 2 * (n - m) - 1 by omega]
    ring

/-- Since p^m > m, the factors n-i have the same valuations as i+1
on this residue class. Their total is bounded by Legendre's formula. -/
def H1 : Prop :=
  ∀ m n p : ℕ, 0 < m → 2 * m ≤ n → p.Prime → p ≤ m →
    p ^ m ∣ n + 1 → (n.descFactorial m).factorization p ≤ m

/-- A prime larger than the block length can occur in only one term. -/
def H2 : Prop :=
  ∀ m n p : ℕ, 0 < m → 2 * m ≤ n → p.Prime → m < p →
    ∃ i : ℕ, i < m ∧
      (n.descFactorial m).factorization p = (n - i).factorization p

/-- Search in a fixed progression for enough base-p carries in doubling n
for each individual term and each large prime dividing it. -/
def H3 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ n : ℕ, 2 * m ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ m → p ^ m ∣ n + 1) ∧
    ∀ i p : ℕ, i < m → p.Prime → m < p → p ∣ n - i →
      (n - i).factorization p ≤
        #{j ∈ Ico 1 (Nat.log p (n + n) + 1) |
          p ^ j ≤ n % p ^ j + n % p ^ j}

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R28.H2 := by
  intro small single search k
  obtain ⟨n, hn, hs, hc⟩ := search (k + 1) (by omega)
  refine ⟨n, hn, ?_⟩
  have hd : 0 < n.descFactorial (k + 1) := Nat.descFactorial_pos.mpr (by omega)
  have dv : n.descFactorial (k + 1) ∣ n.centralBinom := by
    apply (Nat.factorization_le_iff_dvd hd.ne' n.centralBinom_ne_zero).mp
    intro p
    by_cases hp : p.Prime
    swap
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    rcases le_or_gt p (k + 1) with hl | hl
    · exact (small _ _ _ (by omega) hn hp hl (hs p hp hl)).trans
        ((hp.pow_dvd_iff_le_factorization n.centralBinom_ne_zero).mp
          (dvd_trans (hs p hp hl) (Nat.succ_dvd_centralBinom n)))
    obtain ⟨i, hi, he⟩ := single (k + 1) n p (by omega) hn hp hl
    rw [he]
    by_cases hit : p ∣ n - i
    · rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp
        (Nat.lt_succ_self (Nat.log p (n + n)))]
      exact hc i p hi hp hl hit
    · rw [Nat.factorization_eq_zero_of_not_dvd hit]
      exact Nat.zero_le _
  obtain ⟨a, ha⟩ := dv
  use a
  apply Nat.eq_of_mul_eq_mul_left hd
  rw [restore n (k + 1) hn, Nat.ascFactorial_eq_factorial_mul_choose,
    ← two_mul, ← Nat.centralBinom, ha]
  ring

end OMA.R_Erdos396_erdos_396_R28_H2_R1
