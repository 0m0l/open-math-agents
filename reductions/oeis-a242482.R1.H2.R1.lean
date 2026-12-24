import OMAReductions.R_oeis_a242482_R1

-- Reduction oeis-a242482.R1.H2.R1 of step oeis-a242482.R1.H2
-- Credit: @theopavlove

namespace OMA.R_oeis_a242482_R1_H2_R1

open Finset ArithmeticFunction

-- The three cases are distinguished by the squarefree kernel.  Every prime
-- occurring to odd order contributes a simultaneous factor p+1 to sigma.
def H1 : Prop := ∀ n k : ℕ, Odd n → 3 ≤ n.primeFactors.card → 3 ≤ k →
  IsSquare n → sigma 1 n ≠ k * n

def H2 : Prop := ∀ n k p m : ℕ, Odd n → 3 ≤ n.primeFactors.card → 3 ≤ k →
  p.Prime → n = p * m ^ 2 → 2 ∣ k → p + 1 ∣ k * m ^ 2 → sigma 1 n ≠ k * n

def H3 : Prop := ∀ (n k m : ℕ) (S : Finset ℕ), Odd n → 3 ≤ n.primeFactors.card → 3 ≤ k →
  S ⊆ n.primeFactors → 2 ≤ S.card → n = (∏ p ∈ S, p) * m ^ 2 →
  2 ^ S.card ∣ k → (∏ p ∈ S, (p + 1)) ∣ k * n → sigma 1 n ≠ k * n

lemma pair_sum (p a : ℕ) : p + 1 ∣ ∑ i ∈ range (2 * a), p ^ i := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, add_assoc, pow_succ p (2 * a)]
    apply dvd_add ih
    exact ⟨p ^ (2 * a), by ring⟩

lemma kernel_split (n : ℕ) (hn : n ≠ 0) :
    ∃ m : ℕ, n = (∏ p ∈ n.primeFactors.filter (fun p => Odd (n.factorization p)), p) * m ^ 2 := by
  refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
  rw [prod_filter, ← prod_pow, ← prod_mul_distrib]
  have h := Nat.prod_factorization_pow_eq_self hn
  simp only [Finsupp.prod, Nat.support_factorization] at h
  refine h.symm.trans (prod_congr rfl ?_)
  intro p _
  rw [← pow_mul]
  split
  · next ho =>
      rw [← pow_succ']
      congr 1
      obtain ⟨a,ha⟩ := ho
      omega
  · next he =>
      rw [one_mul]
      congr 1
      rw [Nat.odd_iff] at he
      omega

lemma budget (n k : ℕ) (ho : Odd n) (e : sigma 1 n = k * n)
    (S : Finset ℕ) (sub : S ⊆ n.primeFactors) (odd : ∀ p ∈ S, Odd (n.factorization p)) :
    2 ^ S.card ∣ k ∧ (∏ p ∈ S, (p + 1)) ∣ k * n := by
  have hf := IsMultiplicative.multiplicative_factorization (sigma 1)
    isMultiplicative_sigma (show n ≠ 0 by obtain ⟨a,ha⟩ := ho; omega)
  simp only [Finsupp.prod, Nat.support_factorization] at hf
  have hd : (∏ p ∈ S, (p + 1)) ∣ k * n := by
    rw [← e, hf]
    refine dvd_trans ?_ (prod_dvd_prod_of_subset S n.primeFactors _ sub)
    apply prod_dvd_prod_of_dvd
    intro p hp
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors (sub hp))]
    obtain ⟨a,ha⟩ := odd p hp
    rw [ha, show 2 * a + 1 + 1 = 2 * (a + 1) by omega]
    exact pair_sum p _
  refine ⟨(ho.coprime_two_left.pow_left _).dvd_of_dvd_mul_right (dvd_trans ?_ hd), hd⟩
  rw [← prod_const]
  apply prod_dvd_prod_of_dvd
  intro p hp
  have := OMA.R_oeis_a242482_R1.odd_prime_of_mem n p ho (sub hp)
  have h := (Nat.prime_of_mem_primeFactors (sub hp)).eq_two_or_odd
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a242482_R1.H2 := by
  intro h1 h2 h3 n k ho hc hk e
  let S := n.primeFactors.filter fun p => Odd (n.factorization p)
  have sub : S ⊆ n.primeFactors := filter_subset _ _
  obtain ⟨m, hm⟩ := kernel_split n (by obtain ⟨a,ha⟩ := ho; omega)
  change n = (∏ p ∈ S, p) * m ^ 2 at hm
  obtain ⟨hpow,hprod⟩ := budget n k ho e S sub (fun _ hp => (mem_filter.mp hp).2)
  rcases Nat.lt_or_ge S.card 2 with h | h
  · by_cases h0 : S.card = 0
    · rw [card_eq_zero.mp h0, prod_empty, one_mul] at hm
      exact h1 n k ho hc hk ⟨m, by simpa [pow_two] using hm⟩ e
    obtain ⟨p,hp⟩ := card_eq_one.mp (show S.card = 1 by omega)
    have prime := Nat.prime_of_mem_primeFactors (sub (show p ∈ S by rw [hp]; exact mem_singleton_self p))
    rw [hp, prod_singleton] at hm hprod
    rw [hp, card_singleton, pow_one] at hpow
    refine h2 n k p m ho hc hk prime hm hpow ?_ e
    apply (show Nat.Coprime (p + 1) p by simp [Nat.coprime_self_add_left]).dvd_of_dvd_mul_right
    rw [hm, show k * (p * m ^ 2) = k * m ^ 2 * p by ring] at hprod
    exact hprod
  · exact h3 n k m S ho hc hk sub h hm hpow hprod e

end OMA.R_oeis_a242482_R1_H2_R1
