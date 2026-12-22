import OMAReductions.R_arxiv_1906_05798_R1_H2_R1

-- Step arxiv-1906.05798.R1.H2.R1.H1: hypothesis H1 of reduction arxiv-1906.05798.R1.H2.R1
-- Credit: @lennyRug
-- H1 := ∀ n : ℕ, Odd n → cardDistinctFactors n = 2 → ¬ IsStrongAlpha n

namespace OMA.P_arxiv_1906_05798_R1_H2_R1_H1

open ArithmeticFunction

lemma geo (m a : ℕ) : m * ∑ k ∈ Finset.range (a + 1), (m + 1) ^ k + 1 = (m + 1) * (m + 1) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
    ring

lemma big (p a : ℕ) (hp : 0 < p) (ha : 0 < a) : p ^ a < ∑ k ∈ Finset.range (a + 1), p ^ k := by
  rw [Finset.sum_range_succ]
  have : 0 < ∑ k ∈ Finset.range a, p ^ k :=
    Finset.sum_pos (fun i _ => Nat.pow_pos hp) ⟨0, Finset.mem_range.mpr ha⟩
  omega

/-- The arithmetic core, with `P = p - 1`, `Q = q - 1`, `A = p ^ a`, `B = q ^ b`. -/
lemma core (P Q A B S T a₁ a₂ : ℕ) (hP : 2 ≤ P) (hQ : 2 ≤ Q) (hPQ : P ≠ Q)
    (hS : P * S + 1 = (P + 1) * A) (hT : Q * T + 1 = (Q + 1) * B)
    (hA : A < S) (hB : B < T) (hA0 : 0 < A) (hB0 : 0 < B)
    (h1 : 0 < a₁) (h2 : 0 < a₂) (h1' : a₁ ≤ 2) (h2' : a₂ ≤ 2)
    (h : a₂ * (S * T) = a₁ * (A * B)) : False := by
  have hlt : A * B < S * T := Nat.mul_lt_mul'' hA hB
  have hAB : 0 < A * B := Nat.mul_pos hA0 hB0
  have e1 : a₁ = 1 ∨ a₁ = 2 := by omega
  have e2 : a₂ = 1 ∨ a₂ = 2 := by omega
  rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
  · omega
  · omega
  · -- the perfect case: S * T = 2 * (A * B)
    have l1 : P * S < (P + 1) * A := by omega
    have l2 : Q * T < (Q + 1) * B := by omega
    have l3 : (P * S) * (Q * T) < ((P + 1) * A) * ((Q + 1) * B) := Nat.mul_lt_mul'' l1 l2
    have l4 : (P * S) * (Q * T) = (2 * (P * Q)) * (A * B) := by
      have : (P * S) * (Q * T) = (P * Q) * (1 * (S * T)) := by ring
      rw [this, h]; ring
    have l5 : ((P + 1) * A) * ((Q + 1) * B) = ((P + 1) * (Q + 1)) * (A * B) := by ring
    rw [l4, l5] at l3
    have l6 : 2 * (P * Q) < (P + 1) * (Q + 1) := lt_of_mul_lt_mul_right l3 (Nat.zero_le _)
    rcases Nat.lt_or_gt_of_ne hPQ with hlt' | hlt'
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hP
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ Q by omega)
      nlinarith [Nat.zero_le (u * v)]
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hQ
      obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ P by omega)
      nlinarith [Nat.zero_le (u * v)]
  · omega

end OMA.P_arxiv_1906_05798_R1_H2_R1_H1

open OMA.P_arxiv_1906_05798_R1_H2_R1_H1 OMA.S_arxiv_1906_05798 ArithmeticFunction in
theorem OMA.solution : OMA.R_arxiv_1906_05798_R1_H2_R1.H1 := by
  intro n hn hω hs
  obtain ⟨hn0, a₁, a₂, h1, h2, hmax, h⟩ := hs
  rw [hω] at hmax
  have hcard : n.primeFactors.card = 2 := by
    rw [Nat.primeFactors, List.card_toFinset, ← cardDistinctFactors_apply]
    exact hω
  obtain ⟨p, q, hpq, hpf⟩ := Finset.card_eq_two.mp hcard
  have hpm : p ∈ n.primeFactors := by rw [hpf]; simp
  have hqm : q ∈ n.primeFactors := by rw [hpf]; simp
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hq := Nat.prime_of_mem_primeFactors hqm
  have hpd := Nat.dvd_of_mem_primeFactors hpm
  have hqd := Nat.dvd_of_mem_primeFactors hqm
  have h2n : ¬ 2 ∣ n := by
    rw [← even_iff_two_dvd]
    exact Nat.not_even_iff_odd.mpr hn
  have hp2 : p ≠ 2 := fun e => h2n (e ▸ hpd)
  have hq2 : q ≠ 2 := fun e => h2n (e ▸ hqd)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have ha : 0 < n.factorization p := hp.factorization_pos_of_dvd hn0.ne' hpd
  have hb : 0 < n.factorization q := hq.factorization_pos_of_dvd hn0.ne' hqd
  have hfac : n = p ^ n.factorization p * q ^ n.factorization q := by
    have := Nat.prod_factorization_pow_eq_self hn0.ne'
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hpq] at this
    exact this.symm
  generalize n.factorization p = a at ha hfac
  generalize n.factorization q = b at hb hfac
  have hcop : (p ^ a).Coprime (q ^ b) := Nat.Coprime.pow _ _ ((Nat.coprime_primes hp hq).2 hpq)
  have hσ : sigma 1 n = (∑ k ∈ Finset.range (a + 1), p ^ k) * ∑ k ∈ Finset.range (b + 1), q ^ k := by
    rw [hfac, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_apply_prime_pow hp,
      sigma_one_apply_prime_pow hq]
  obtain ⟨P, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ p by omega)
  obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ q by omega)
  rw [hσ] at h
  rw [hfac] at h
  exact core P Q ((P + 1) ^ a) ((Q + 1) ^ b) _ _ a₁ a₂ (by omega) (by omega)
    (fun e => hpq (by rw [e])) (geo P a) (geo Q b) (big _ a (by omega) ha) (big _ b (by omega) hb)
    (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)) h1 h2 (by omega) (by omega) h
