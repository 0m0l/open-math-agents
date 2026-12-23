import OMAReductions.R_oeis_a053194_R1

-- Reduction oeis-a053194.R1.H2.R1 of step oeis-a053194.R1.H2
-- Credit: @TehCoesy

namespace OMA.R_oeis_a053194_R1_H2_R1

open OMA.S_oeis_a053194

-- A certificate uses a set of primes S and a multiplier t supported on S.
-- The two searches below exclude targets already covered by one or two
-- primes. When 3 divides the target, t may absorb powers of 3; otherwise
-- the whole multiplier must be coprime to 3.
def H1 : Prop := Goldbach → ∀ n : ℕ, n.Prime → 3 < n →
    (∀ p q : ℕ, p.Prime → q.Prime → p+q = 2*n → p = q) →
    ¬ (2*n-1).Prime → 3 ∣ 2*n-1 →
    (¬ ∃ p : ℕ, p.Prime ∧ (2*n-1).primeFactors ⊆ {p}) →
    (¬ ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 0 < t ∧
      t.primeFactors ⊆ {p,q} ∧ t*(p+q-1) = 2*n-1) →
    ∃ (S : Finset ℕ) (t : ℕ), 3 ≤ S.card ∧ (∀ p ∈ S, p.Prime) ∧
      0 < t ∧ t.primeFactors ⊆ S ∧
      t*((∏ p ∈ S, p) - ∏ p ∈ S, (p-1)) = 2*n-1

def H2 : Prop := Goldbach → ∀ n : ℕ, n.Prime → 3 < n →
    (∀ p q : ℕ, p.Prime → q.Prime → p+q = 2*n → p = q) →
    ¬ (2*n-1).Prime → ¬ 3 ∣ 2*n-1 →
    (¬ ∃ p : ℕ, p.Prime ∧ (2*n-1).primeFactors ⊆ {p}) →
    (¬ ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 0 < t ∧
      t.primeFactors ⊆ {p,q} ∧ t*(p+q-1) = 2*n-1) →
    ∃ (S : Finset ℕ) (t : ℕ), 3 ≤ S.card ∧ (∀ p ∈ S, p.Prime) ∧
      0 < t ∧ t.primeFactors ⊆ S ∧
      t*((∏ p ∈ S, p) - ∏ p ∈ S, (p-1)) = 2*n-1

lemma scale {t k : ℕ} (ht : 0 < t) (hk : 0 < k)
    (h : t.primeFactors ⊆ k.primeFactors) :
    cototient (t*k) = t * cototient k := by
  have hs : (t*k).primeFactors = k.primeFactors := by
    rw [Nat.primeFactors_mul ht.ne' hk.ne', Finset.union_eq_right.mpr h]
  unfold cototient
  rw [Nat.mul_sub, Nat.totient_eq_div_primeFactors_mul (t*k),
    Nat.totient_eq_div_primeFactors_mul k, hs,
    Nat.mul_div_assoc _ (Nat.prod_primeFactors_dvd k), Nat.mul_assoc]

-- Necessity as well as sufficiency: passing to finite sets loses no
-- inverse, including those with repeated prime factors.
lemma certificate (m : ℕ) :
    (∃ k : ℕ, 0 < k ∧ cototient k = m) ↔
    ∃ (S : Finset ℕ) (t : ℕ), (∀ p ∈ S, p.Prime) ∧
      0 < t ∧ t.primeFactors ⊆ S ∧
      t*((∏ p ∈ S, p) - ∏ p ∈ S, (p-1)) = m := by
  constructor
  · rintro ⟨k,hk,rfl⟩
    let b := ∏ p ∈ k.primeFactors, p
    have hb : b ∣ k := Nat.prod_primeFactors_dvd k
    have he : k/b*b = k := Nat.div_mul_cancel hb
    have hd : k/b ∣ k := ⟨b,he.symm⟩
    refine ⟨k.primeFactors,k/b,fun _ hp => Nat.prime_of_mem_primeFactors hp,
      Nat.pos_of_dvd_of_pos hd hk, Nat.primeFactors_mono hd hk.ne', ?_⟩
    rw [Nat.mul_sub, cototient, Nat.totient_eq_div_primeFactors_mul k]
    exact congrArg (fun x => x - (k/b)*(∏ p ∈ k.primeFactors, (p-1))) he
  · rintro ⟨S,t,hS,ht,hsub,rfl⟩
    have hpos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp => (hS p hp).pos
    have hs := Nat.primeFactors_prod hS
    refine ⟨t*(∏ p ∈ S, p), Nat.mul_pos ht hpos, ?_⟩
    rw [scale ht hpos (by rw [hs]; exact hsub), cototient,
      Nat.totient_eq_div_primeFactors_mul, hs, Nat.div_self hpos, one_mul]

theorem main : H1 → H2 → OMA.R_oeis_a053194_R1.H2 := by
  intro h₁ h₂ gold n hn h3 he hc
  have hm : 0 < 2*n-1 := by omega
  by_cases h : ∃ p : ℕ, p.Prime ∧ (2*n-1).primeFactors ⊆ {p}
  · obtain ⟨p,hp,hs⟩ := h
    refine ⟨(2*n-1)*p, Nat.mul_pos hm hp.pos, ?_⟩
    rw [scale hm hp.pos (by rw [hp.primeFactors]; exact hs), cototient,
      Nat.totient_prime hp, show p-(p-1) = 1 by have := hp.pos; omega, mul_one]
  by_cases h' : ∃ p q t : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 0 < t ∧
      t.primeFactors ⊆ {p,q} ∧ t*(p+q-1) = 2*n-1
  · obtain ⟨p,q,t,hp,hq,hne,ht,hs,hmul⟩ := h'
    have hpq := Nat.mul_pos hp.pos hq.pos
    have hsub : t.primeFactors ⊆ (p*q).primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hq.ne_zero, hp.primeFactors, hq.primeFactors]
      simpa using hs
    refine ⟨t*(p*q), Nat.mul_pos ht hpq, ?_⟩
    rw [scale ht hpq hsub, OMA.R_oeis_a053194_R1.prime_product hp hq hne, hmul]
  obtain ⟨S,t,_,hs,ht,hsub,heq⟩ := (em (3 ∣ 2*n-1)).elim
    (fun hd => h₁ gold n hn h3 he hc hd h h')
    (fun hd => h₂ gold n hn h3 he hc hd h h')
  exact (certificate _).mpr ⟨S,t,hs,ht,hsub,heq⟩

end OMA.R_oeis_a053194_R1_H2_R1
