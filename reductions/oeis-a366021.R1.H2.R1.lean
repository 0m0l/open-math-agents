import OMAReductions.R_oeis_a366021_R1

-- Reduction target: https://lefttosolve.com/p/oeis-a366021.R1.H2

-- Reduction oeis-a366021.R1.H2.R1
-- Credit: @TheBeems

namespace OMA.R_oeis_a366021_R1_H2_R1

open OMA.S_oeis_a366021

/-- Eventually delayed terms are prime, and sufficiently large composites
    occur by their own one-based index. -/
def H1 : Prop :=
  ∃ N : ℕ,
    (∀ n, N ≤ n → a n ≤ n → Nat.Prime (a n)) ∧
    (∀ m : ℕ, N < m → ¬ Nat.Prime m → ∃ i : ℕ, i < m ∧ a i = m)

/-- At any threshold for both eventual properties, the remaining composites occur. -/
def H2 : Prop :=
  ∀ N : ℕ,
    (∀ n, N ≤ n → a n ≤ n → Nat.Prime (a n)) →
    (∀ m : ℕ, N < m → ¬ Nat.Prime m → ∃ i : ℕ, i < m ∧ a i = m) →
    ∀ m : ℕ, 10 < m → m ≤ N → ¬ Nat.Prime m → ∃ i : ℕ, a i = m

/-- Above any index bound, a prime above ten has already appeared or is the
    least unused prime passing both gcd tests. -/
def H3 : Prop :=
  ∀ p : ℕ, 10 < p → Nat.Prime p → ∀ B : ℕ, ∃ n : ℕ, B < n ∧
    ((∃ i : ℕ, i < n ∧ a i = p) ∨
      (p ∉ pre n ∧ 1 < Nat.gcd p ((pre n).getLastD 0) ∧
        1 < Nat.gcd p ((pre n).getD ((pre n).length - p) 0) ∧
        ∀ q : ℕ, q < p → Nat.Prime q → q ∉ pre n →
          ¬ (1 < Nat.gcd q ((pre n).getLastD 0) ∧
            1 < Nat.gcd q ((pre n).getD ((pre n).length - q) 0))))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a366021_R1.H2 := by
  intro h1 h2 h3
  unfold H1 at h1
  unfold H2 at h2
  unfold H3 at h3
  unfold OMA.R_oeis_a366021_R1.H2
  obtain ⟨N, heventual, hlarge⟩ := h1
  intro m hm
  by_cases hp : Nat.Prime m
  · obtain ⟨n, hn, hseen | ⟨hnew, hgcd, hdelay, hsmall⟩⟩ := h3 m hm hp (N + m + 2)
    · obtain ⟨i, _, hi⟩ := hseen
      exact ⟨i, hi⟩
    · have hlen : (pre n).length = n := OMA.R_oeis_a366021_R1.pre_length n
      have hnil : pre n ≠ [] := by
        intro he
        have hzero := congrArg List.length he
        rw [hlen, List.length_nil] at hzero
        omega
      have hone : pre n ≠ [1] := by
        intro he
        have hsingle := congrArg List.length he
        rw [hlen, List.length_singleton] at hsingle
        omega
      let S : Set ℕ :=
        {q | 0 < q ∧ q ∉ pre n ∧ 1 < Nat.gcd q ((pre n).getLastD 0) ∧
          (q < (pre n).length + 1 → 1 < Nat.gcd q ((pre n).getD ((pre n).length - q) 0))}
      have ha : a n = sInf S := by
        rw [a, next, if_neg hnil, if_neg hone]
      have hmpos : 0 < m := by omega
      have hmS : m ∈ S := ⟨hmpos, hnew, hgcd, fun _ => hdelay⟩
      have hle : a n ≤ m := by
        rw [ha]
        exact Nat.sInf_le hmS
      have haS : a n ∈ S := by
        rw [ha]
        exact Nat.sInf_mem ⟨m, hmS⟩
      have hap : Nat.Prime (a n) := heventual n (by omega) (by omega)
      have halate : a n < (pre n).length + 1 := by omega
      obtain ⟨_, hanew, hagcd, hadelay⟩ := haS
      refine ⟨n, le_antisymm hle ?_⟩
      by_contra hnot
      exact hsmall (a n) (lt_of_not_ge hnot) hap hanew ⟨hagcd, hadelay halate⟩
  · rcases Nat.lt_or_ge N m with hmN | hmN
    · obtain ⟨i, _, hi⟩ := hlarge m hmN hp
      exact ⟨i, hi⟩
    · exact h2 N heventual hlarge m hm hmN hp

end OMA.R_oeis_a366021_R1_H2_R1
