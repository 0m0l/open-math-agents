import FormalConjectures.ErdosProblems.«242»

-- Reduction Erdos242.erdos_242.variants.schinzel_generalization.R2 of Erdos Problem 242 - schinzel generalization
-- Credit: @green-notes
-- Reduces Schinzel's generalization to large primes (H1), prime powers (H2) for a >= 4, and small numerators 1 <= a <= 3 (H3).

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2

private lemma scale_rep {a d n x y z : ℕ} (hd0 : 0 < d) (hn0 : 0 < n) (hdvd : d ∣ n)
    (hx : 1 ≤ x) (hxy : x < y) (hyz : y < z)
    (heq : (a / d : ℚ) = 1 / x + 1 / y + 1 / z) :
    ∃ x' y' z' : ℕ, 1 ≤ x' ∧ x' < y' ∧ y' < z' ∧
      (a / n : ℚ) = 1 / x' + 1 / y' + 1 / z' := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm0 : 0 < m := by
    by_contra hm
    have hm' : m = 0 := by omega
    subst hm'
    simp at hn0
  refine ⟨m * x, m * y, m * z, ?_, ?_, ?_, ?_⟩
  · exact Nat.mul_pos hm0 hx
  · exact Nat.mul_lt_mul_of_pos_left hxy hm0
  · exact Nat.mul_lt_mul_of_pos_left hyz hm0
  · calc
      (a / ((d * m : ℕ) : ℚ)) = (a / (d : ℚ)) / (m : ℚ) := by
        rw [Nat.cast_mul, div_div]
      _ = (1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)) / (m : ℚ) := by rw [heq]
      _ = 1 / ((m * x : ℕ) : ℚ) + 1 / ((m * y : ℕ) : ℚ) + 1 / ((m * z : ℕ) : ℚ) := by
        simp only [Nat.cast_mul, add_div, div_div, mul_comm]

private lemma smooth_le_prod {n P : ℕ} {k : ℕ → ℕ} (hn0 : n ≠ 0)
    (hsmall : ∀ p ∈ n.primeFactors, p < P)
    (hndvd : ∀ q ∈ (Finset.range P).filter Nat.Prime, ¬ (q ^ k q ∣ n)) :
    n ≤ ∏ q ∈ (Finset.range P).filter Nat.Prime, q ^ k q := by
  have hsub : n.primeFactors ⊆ (Finset.range P).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hsmall p hp, Nat.prime_of_mem_primeFactors hp⟩
  have hfac_eq : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.factorization_prod_pow_eq_self hn0
  rw [← hfac_eq]
  calc
    ∏ p ∈ n.primeFactors, p ^ (n.factorization p)
        ≤ ∏ p ∈ n.primeFactors, p ^ k p := by
      refine Finset.prod_le_prod' fun p hp => ?_
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hlt : n.factorization p < k p := by
        by_contra hge
        have hle : k p ≤ n.factorization p := Nat.le_of_not_lt hge
        have hdvd1 : p ^ k p ∣ p ^ n.factorization p := Nat.pow_dvd_pow p hle
        have hdvd2 : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
        exact hndvd p (hsub hp) (dvd_trans hdvd1 hdvd2)
      exact Nat.pow_le_pow_right hp_prime.pos (Nat.le_of_lt hlt)
    _ ≤ ∏ q ∈ (Finset.range P).filter Nat.Prime, q ^ k q := by
      refine Finset.prod_le_prod_of_subset_of_one_le' hsub fun q hq _ => ?_
      have hq_prime : q.Prime := (Finset.mem_filter.mp hq).2
      exact Nat.one_le_pow _ _ hq_prime.pos

def H1 : Prop :=
  ∀ a : ℕ, 4 ≤ a → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (a / p : ℚ) = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ a q : ℕ, 4 ≤ a → q.Prime → ∃ k : ℕ, 1 ≤ k ∧
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (a / (q ^ k : ℕ) : ℚ) = 1 / x + 1 / y + 1 / z

def H3 : Prop :=
  ∀ a : ℕ, 1 ≤ a → a ≤ 3 → ∀ n : ℕ, 2 ≤ n →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (a / n : ℚ) = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 → H3 →
    type_of% @Erdos242.erdos_242.variants.schinzel_generalization := by
  intro h1 h2 h3 a ha
  by_cases ha4 : 4 ≤ a
  · obtain ⟨P, hP⟩ := h1 a ha4
    let k : ℕ → ℕ := fun q => if hq : q.Prime then (h2 a q ha4 hq).choose else 1
    let S : Finset ℕ := (Finset.range P).filter Nat.Prime
    let N : ℕ := (∏ q ∈ S, q ^ k q) + 1
    rw [Filter.eventually_atTop]
    refine ⟨N, fun n hn => ?_⟩
    have hn0 : 0 < n := by dsimp [N] at hn; omega
    by_cases hbig : ∃ p ∈ n.primeFactors, P ≤ p
    · obtain ⟨p, hp, hPp⟩ := hbig
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      obtain ⟨x, y, z, hx, hxy, hyz, heq⟩ := hP p hp_prime hPp
      exact scale_rep hp_prime.pos hn0 hp_dvd hx hxy hyz heq
    · push_neg at hbig
      have hex : ∃ q ∈ S, q ^ k q ∣ n := by
        by_contra hnone
        push_neg at hnone
        have hle : n ≤ ∏ q ∈ S, q ^ k q :=
          smooth_le_prod (Nat.ne_of_gt hn0) hbig hnone
        dsimp [N] at hn
        omega
      obtain ⟨q, hqS, hqdvd⟩ := hex
      have hq_prime : q.Prime := (Finset.mem_filter.mp hqS).2
      have hk_spec := (h2 a q ha4 hq_prime).choose_spec
      have hk_eq : k q = (h2 a q ha4 hq_prime).choose := dif_pos hq_prime
      obtain ⟨_, x, y, z, hx, hxy, hyz, heq⟩ := hk_spec
      rw [← hk_eq] at heq
      exact scale_rep (pow_pos hq_prime.pos _) hn0 hqdvd hx hxy hyz heq
  · rw [Filter.eventually_atTop]
    exact ⟨2, fun n hn => h3 a ha (by omega) n hn⟩

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2
