import OMAStatements.S_oeis_a090786

-- Reduction oeis-a090786.R1 of A090786
-- Credit: @TheBeems
-- Uses: #462921 (@bepolabs), the small-factor obstruction.
-- See also Cejchan, Krizek and Somer, JIS 25 (2022), 22.1.4, Theorem 3.
-- The cutoff here uses n + 1 in place of the next prime after n.

namespace OMA.R_oeis_a090786_R1

open Filter Asymptotics
open OMA.S_oeis_a090786 (a)
open scoped Classical

-- Each row contains a prime at some index from 0 through n^2.
def H1 : Prop :=
  ∀ n : ℕ, ∃ k ≤ n ^ 2, (n.factorial + n + k + 1).Prime

-- Count prime-free prefixes of lengths 1 through k^2 in each row.
-- This finite count is meaningful even if the whole row misses the cutoff.
def H2 : Prop :=
  (fun n : ℕ =>
    ∑ k ∈ Finset.range (n + 1),
      (((Finset.range (k ^ 2)).filter (fun i =>
        ∀ t ∈ Finset.range (i + 1), ¬ (k.factorial + k + t + 1).Prime)).card : ℝ))
    =O[atTop] fun n => (n : ℝ) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090786.main := by
  intro h1 h2
  unfold H1 at h1
  have ha (n : ℕ) :
      a n ≤ n ^ 2 ∧ (n.factorial + n + a n + 1).Prime ∧
        (∀ j : ℕ, (n.factorial + n + j + 1).Prime → a n ≤ j) := by
    obtain ⟨k, hk, hprime⟩ := h1 n
    let s : Set ℕ := {j : ℕ | (n.factorial + n + j + 1).Prime}
    have hks : k ∈ s := hprime
    have hInf : a n = sInf s := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hInf]
      exact (Nat.sInf_le hks).trans hk
    · change a n ∈ s
      rw [hInf]
      exact Nat.sInf_mem ⟨k, hks⟩
    · intro j hj
      rw [hInf]
      exact Nat.sInf_le (show j ∈ s from hj)
  constructor
  · intro n hn
    obtain ⟨hcap, hprime, _⟩ := ha n
    let x := a n + n + 1
    change x.Prime
    have hnx : n < x := by
      dsimp [x]
      omega
    have hxcap : x < (n + 1) ^ 2 := by
      calc
        x < n ^ 2 + 2 * n + 1 := by
          dsimp [x]
          omega
        _ = (n + 1) ^ 2 := by ring
    by_contra hnot
    let p := x.minFac
    have hsq : p ^ 2 ≤ x := Nat.minFac_sq_le_self (by omega : 0 < x) hnot
    have hpn : p ≤ n := by
      by_contra h
      have hpow := Nat.pow_le_pow_left (by omega : n + 1 ≤ p) 2
      exact (not_lt_of_ge (hpow.trans hsq)) hxcap
    have hpTwo : 2 ≤ p := (Nat.minFac_prime (by omega : x ≠ 1)).two_le
    have hpf : p ∣ n.factorial := Nat.dvd_factorial (Nat.minFac_pos x) hpn
    have hdiv : p ∣ n.factorial + x := Nat.dvd_add hpf (Nat.minFac_dvd x)
    have hshift : (n.factorial + x).Prime := by
      have heq : n.factorial + x = n.factorial + n + a n + 1 := by
        dsimp [x]
        omega
      rw [heq]
      exact hprime
    rcases hshift.eq_one_or_self_of_dvd p hdiv with h | h <;> omega
  · have hfilter (k : ℕ) :
        (Finset.range (k ^ 2)).filter (fun i =>
          ∀ t ∈ Finset.range (i + 1), ¬ (k.factorial + k + t + 1).Prime) =
          Finset.range (a k) := by
      obtain ⟨hcap, hprime, hmin⟩ := ha k
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨_, hnone⟩
        by_contra hia
        exact hnone (a k) (by omega) hprime
      · intro hia
        refine ⟨lt_of_lt_of_le hia hcap, ?_⟩
        intro t ht htprime
        have hmin' := hmin t htprime
        omega
    unfold H2 at h2
    simpa only [hfilter, Finset.card_range] using h2

end OMA.R_oeis_a090786_R1
