import OMAReductions.R_Erdos396_erdos_396_R42

namespace OMA.R_Erdos396_erdos_396_R42_H2_R1

open Finset

/-- For primes above the block width, at most one term is a multiple of p.
Thus the full prime power in the product occurs in a single term. -/
def H1 : Prop :=
  ∀ k n p : ℕ, k < n → k < p → p.Prime → p ∣ n.descFactorial (k + 1) →
    n % (p ^ ((n.descFactorial (k + 1)).factorization p)) ≤ k

/-- Find a point in the small-prime progressions avoiding the following forbidden
intervals. For each large prime power p^e, exclude the k+1 integers starting at
a multiple whose quotient has fewer than e upper-half residues.
Only a finite prefix of the quotient's base-p expansion needs to be tested. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k →
      ∃ a : ℕ, k + 1 < p ^ a ∧
        n % p ^ (a + ((k + 1).factorial).factorization p) =
          (p ^ ((k + 1).factorial).factorization p - 1) * p ^ a + (k + 1)) ∧
    ∀ p e : ℕ, p.Prime → k < p → 0 < e → p ^ e ≤ n → n % p ^ e ≤ k →
      ∃ b : ℕ, e ≤ ((Ico 1 b).filter fun j : ℕ =>
        p ^ j ≤ 2 * ((n / p ^ e) % p ^ j)).card

/-- Upper-half residues of the quotient lift to carries at shifted scales. -/
lemma lift_carries (n p e b : ℕ) (hp : p.Prime)
    (h : e ≤ ((Ico 1 b).filter fun j : ℕ =>
      p ^ j ≤ 2 * ((n / p ^ e) % p ^ j)).card) :
    e ≤ n.centralBinom.factorization p := by
  let B := Nat.log p (n + n) + e + b + 1
  have hb : Nat.log p (n + n) < B := by unfold B; omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hb]
  apply h.trans
  apply Finset.card_le_card_of_injOn (fun j : ℕ => e + j)
  · intro j hj
    obtain ⟨hj', hc⟩ := mem_filter.mp hj
    obtain ⟨hl, hu⟩ := mem_Ico.mp hj'
    apply mem_filter.mpr
    dsimp only
    refine ⟨mem_Ico.mpr ⟨by omega, by unfold B; omega⟩, ?_⟩
    rw [pow_add, Nat.mod_mul]
    have hm := Nat.mul_le_mul_left (p ^ e) hc
    rw [two_mul, Nat.mul_add] at hm
    exact hm.trans (Nat.add_le_add (Nat.le_add_left _ _) (Nat.le_add_left _ _))
  · intro i _ j _ hij
    exact Nat.add_left_cancel hij

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R42.H2 := by
  intro hblock havoid k
  obtain ⟨n, hn, hs, hl⟩ := havoid k
  refine ⟨n, hn, ?_⟩
  intro p hp hd
  rcases le_or_gt p k with hpk | hpk
  · exact Or.inl (hs p hp hpk)
  right
  let e := (n.descFactorial (k + 1)).factorization p
  change e ≤ _
  by_cases he : e = 0
  · exact he ▸ Nat.zero_le _
  have hr : n % p ^ e ≤ k := hblock k n p hn hpk hp hd
  have hpn : p ^ e ≤ n := by
    by_contra! hlt
    rw [Nat.mod_eq_of_lt hlt] at hr
    omega
  obtain ⟨b, hb⟩ := hl p e hp hpk (Nat.pos_of_ne_zero he) hpn hr
  exact lift_carries n p e b hp hb

end OMA.R_Erdos396_erdos_396_R42_H2_R1
