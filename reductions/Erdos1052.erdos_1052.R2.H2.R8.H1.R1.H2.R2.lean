import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R8.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R8.H1.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H2_R2

/-- Ascending along shifted divisibility reaches an edge ending at a divisor of u. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (u v : ℕ), (∀ r ∈ S, r.Prime ∧ 3 ≤ r) →
    u*(∏ r ∈ S, (1+r)) = v*(∏ r ∈ S, r) →
    ∀ p ∈ S, ∀ q ∈ S, p ∣ 1+q →
      ∃ r ∈ S, ∃ t ∈ S, p ≤ r ∧ r ∣ 1+t ∧ t ∣ u

/-- Bound the predecessors of support primes dividing the power-of-two seed. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ p ∈ S, ∀ q ∈ S, p ∣ 1+q → q ∣ 2^a+1 → p ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1.H2 := by
  intro ascend terminal c hc hpow hex
  obtain ⟨K,hK⟩ := terminal c hc hpow hex
  let C := ∏ r ∈ c.primeFactors, (1+r^c.factorization r)
  have hC : 0 < C := Finset.prod_pos fun r _ => by positivity
  refine ⟨max K (1+C), ?_⟩
  intro a S b u ha hs hsub hpr E p hp q hq hd
  obtain ⟨r,hr,t,ht,hprle,hrt,htu⟩ := ascend S u (2*b) (fun z hz =>
    ⟨(hpr z hz).1, (Finset.mem_Icc.mp (hsub hz)).1⟩) E p hp q hq hd
  dsimp only [u, b] at htu
  rw [Core42255027.sigma_power_two_times (by omega : 0 < a) hc hc.pos.ne'] at htu
  rcases (hpr t ht).1.dvd_mul.mp htu with seed | core
  · exact hprle.trans ((hK a S ha hs hsub hpr E r hr t ht hrt seed).trans (le_max_left _ _))
  · have htC := Nat.le_of_dvd hC core
    have hrle := Nat.le_of_dvd (by omega : 0 < 1+t) hrt
    exact hprle.trans (hrle.trans ((Nat.add_le_add_left htC 1).trans (le_max_right _ _)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H2_R2
