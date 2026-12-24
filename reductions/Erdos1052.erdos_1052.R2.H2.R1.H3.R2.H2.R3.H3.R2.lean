import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3

/-!
# Reducing uniform orbit escape by the odd core and the seed

Every finite collection of forced primes above the core must occur in the
support. Their combined successor factors, together with the core numerator,
cannot contain an external prime square. This eliminates whole cores before
any exponent is chosen, including the 109 → {5,11} → 3 collision.

For a surviving core, a seed with no prime in the simple support divides c.
Strict descent therefore gives a bound independent of a in that case. A seed
with one supported prime q must divide c*q; the other remaining case has at
least two distinct supported seed primes.

The core factorization identity is from the ancestor R2 reduction. The two
descent helpers are from @proxical's R1 reduction of this same step.
-/
-- Credit: @rara-error

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3_H3_R2

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2

private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) = (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

private lemma oddPartStep_lt {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    ordCompl[2] (1 + p) < p := by
  have heven : 2 ∣ 1 + p := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  have htwo : 2 ≤ ordProj[2] (1 + p) :=
    Nat.le_of_dvd (Nat.ordProj_pos _ _)
      (Nat.dvd_ordProj_of_dvd (by omega) Nat.prime_two heven)
  have hmul := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  have hbound := Nat.mul_le_mul_right (ordCompl[2] (1 + p)) htwo
  omega

private lemma escape_by_value (S : Finset ℕ) (f : ℕ → ℕ)
    (hstep : ∀ q ∈ S, f q < q) (p : ℕ) :
    ∃ n ≤ p, f^[n] p ∉ S := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hp : p ∈ S
    · have hpstep := hstep p hp
      obtain ⟨n, hn, hout⟩ := ih (f p) hpstep
      exact ⟨n + 1, by omega, by simpa only [Function.iterate_succ_apply] using hout⟩
    · exact ⟨0, Nat.zero_le _, by simpa only [Function.iterate_zero_apply] using hp⟩


theorem forced_set {a c K z : ℕ} {S U : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime)
    (hu : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c)
    (sources : ∀ p ∈ U, p ∣ K ∨ ∃ q ∈ U, p < q ∧ p ∣ 1+q)
    (balance : z*K*(∏ p ∈ S, (1+p)) = 2^(a+1)*c*∏ p ∈ S, p) :
    U ⊆ S := by
  classical
  by_contra! h
  obtain ⟨v,hvU,hvS⟩ := Finset.not_subset.mp h
  let B := U \ S
  have hB : B.Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hvU,hvS⟩⟩
  let p := B.max' hB
  have hpB := B.max'_mem hB
  obtain ⟨hpU,hpS⟩ := Finset.mem_sdiff.mp hpB
  obtain ⟨hp,hp2,hpc⟩ := hu p hpU
  apply hpS
  apply demanded_mem hp hp2 hpc hs _ balance
  rcases sources p hpU with hK | ⟨q,hq,hpq,hd⟩
  · exact (hK.mul_left _).mul_right _
  · have hqS : q ∈ S := by
      by_contra hn
      have := B.le_max' q (Finset.mem_sdiff.mpr ⟨hq, hn⟩)
      omega
    exact (hd.trans (Finset.dvd_prod_of_mem (fun t => 1+t) hqS)).mul_left _

theorem core_collision {a c K z t : ℕ} {S U : Finset ℕ}
    (hs : ∀ p ∈ S, p.Prime)
    (hu : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c)
    (sources : ∀ p ∈ U, p ∣ K ∨ ∃ q ∈ U, p < q ∧ p ∣ 1+q)
    (ht : t.Prime) (ht2 : t ≠ 2) (htc : ¬t ∣ c)
    (collision : t*t ∣ K * ∏ p ∈ U, (1+p)) :
    z*K*(∏ p ∈ S, (1+p)) ≠ 2^(a+1)*c*∏ p ∈ S, p := by
  intro balance
  have hsub := forced_set hs hu sources balance
  have hprod := Finset.prod_dvd_prod_of_subset U S (fun p : ℕ => 1+p) hsub
  have hd := (Nat.mul_dvd_mul_left K hprod).trans (dvd_mul_left _ z)
  rw [← mul_assoc] at hd
  exact no_external_square ht ht2 htc hs balance (collision.trans (by simpa [mul_comm,mul_assoc,mul_left_comm] using hd))


def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬ 7 ∣ c ∧ ¬ 13 ∣ c ∧ 91 ∣ ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) →
    (∀ U : Finset ℕ, (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c) →
      (∀ p ∈ U, p ∣ (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) ∨
        ∃ q ∈ U, p < q ∧ p ∣ 1+q) →
      ∀ t : ℕ, t.Prime → t ≠ 2 → ¬t ∣ c →
        ¬t*t ∣ (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) *
          ∏ p ∈ U, (1+p)) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let MF := S.filter (fun t => ordCompl[2] (1 + t) = 1)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      MF.card * (MF.card + 3) ≤ 2 * (a + 1) →
      (∀ t ∈ S, c + 1 < t → t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y) →
      (∃ q ∈ S, q ∣ 2^a+1 ∧ 2^a+1 ∣ c*q) →
      ∀ p ∈ S, ∃ n ≤ L, (fun q : ℕ => ordCompl[2] (1 + q))^[n] p ∉ S

def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    2 ≤ c.primeFactors.card →
    (¬ (¬ 7 ∣ c ∧ ¬ 13 ∣ c ∧ 91 ∣ ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p))) →
    (∀ U : Finset ℕ, (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c) →
      (∀ p ∈ U, p ∣ (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) ∨
        ∃ q ∈ U, p < q ∧ p ∣ 1+q) →
      ∀ t : ℕ, t.Prime → t ≠ 2 → ¬t ∣ c →
        ¬t*t ∣ (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) *
          ∏ p ∈ U, (1+p)) →
    ∃ L : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let MF := S.filter (fun t => ordCompl[2] (1 + t) = 1)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      MF.card * (MF.card + 3) ≤ 2 * (a + 1) →
      (∀ t ∈ S, c + 1 < t → t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y) →
      (∃ q ∈ S, ∃ t ∈ S, q ≠ t ∧ q ∣ 2^a+1 ∧ t ∣ 2^a+1) →
      ∀ p ∈ S, ∃ n ≤ L, (fun q : ℕ => ordCompl[2] (1 + q))^[n] p ∉ S

private lemma seed_divides {a c K z : ℕ} {S T : Finset ℕ} (hz : Odd z)
    (hs : ∀ q ∈ S, q.Prime) (sub : T ⊆ S) (avoid : ∀ q ∈ S \ T, ¬ q ∣ z)
    (bal : z*K*(∏ q ∈ S, (1+q)) = 2^(a+1)*c*∏ q ∈ S, q) :
    z ∣ c * ∏ q ∈ T, q := by
  have hd : z ∣ 2^(a+1)*c*∏ q ∈ S, q := bal ▸ (dvd_mul_right z K).mul_right _
  have hprod : (∏ q ∈ S \ T, q) * (∏ q ∈ T, q) = ∏ q ∈ S, q :=
    Finset.prod_sdiff sub
  have hcop : z.Coprime (∏ q ∈ S \ T, q) := Nat.coprime_prod_right_iff.mpr (by
    intro q hq
    exact ((hs q (Finset.mem_sdiff.mp hq).1).coprime_iff_not_dvd.mpr (avoid q hq)).symm)
  apply ((hz.coprime_two_right.pow_right (a+1)).mul_right hcop).dvd_of_dvd_mul_left
  rwa [show (2^(a+1)*(∏ q ∈ S \ T,q))*(c*∏ q ∈ T,q) =
    2^(a+1)*c*((∏ q ∈ S \ T,q)*(∏ q ∈ T,q)) by ac_rfl, hprod]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3.H3 := by
  classical
  intro h₁ h₂ c hc hpow hcard h91
  let K := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  by_cases survives : (∀ U : Finset ℕ, (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ ¬p ∣ c) →
      (∀ p ∈ U, p ∣ (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) ∨
        ∃ q ∈ U, p < q ∧ p ∣ 1+q) →
      ∀ t : ℕ, t.Prime → t ≠ 2 → ¬t ∣ c →
        ¬t*t ∣ (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) *
          ∏ p ∈ U, (1+p))

  · obtain ⟨L₁,bound₁⟩ := h₁ c hc hpow hcard h91 survives
    obtain ⟨L₂,bound₂⟩ := h₂ c hc hpow hcard h91 survives
    refine ⟨max (c*K) (max L₁ L₂), ?_⟩
    intro a S b u MF ha hfour hsub hs bal hmf hsup p hp
    let z := 2^a+1
    have hu : u = z*K := sigma_power_two_times (by omega) hc hc.pos.ne'
    have hbal : z*K*(∏ q ∈ S,(1+q)) = 2^(a+1)*c*∏ q ∈ S,q := by
      rw [← hu, bal]
      dsimp [b]
      rw [pow_succ]
      ac_rfl
    have hz : Odd z := by
      obtain ⟨a', rfl⟩ : ∃ a', a = a'+1 := ⟨a-1,by omega⟩
      exact ⟨2^a', by simp [z,pow_succ]; omega⟩
    have primes := fun q hq => (hs q hq).1
    by_cases hq : ∃ q ∈ S, q ∣ z
    · obtain ⟨q,hq,hqz⟩ := hq
      by_cases ht : ∃ t ∈ S, q ≠ t ∧ t ∣ z
      · obtain ⟨t,ht,hne,htz⟩ := ht
        obtain ⟨n,hn,hout⟩ := bound₂ a S ha hfour hsub hs bal hmf hsup
          ⟨q,hq,t,ht,hne,hqz,htz⟩ p hp
        exact ⟨n,by omega,hout⟩
      · have avoid : ∀ t ∈ S \ {q}, ¬t ∣ z := by
          intro t hmem ht'
          obtain ⟨htS,htq⟩ := Finset.mem_sdiff.mp hmem
          exact ht ⟨t,htS,fun he => htq (by simp [he]),ht'⟩
        have hd := seed_divides hz primes (Finset.singleton_subset_iff.mpr hq) avoid hbal
        obtain ⟨n,hn,hout⟩ := bound₁ a S ha hfour hsub hs bal hmf hsup
          ⟨q,hq,hqz,by simpa using hd⟩ p hp
        exact ⟨n,by omega,hout⟩
    · have avoid : ∀ t ∈ S \ ∅, ¬t ∣ z := by
        intro t ht hd
        exact hq ⟨t,(Finset.mem_sdiff.mp ht).1,hd⟩
      have hd : z ∣ c := by
        simpa using seed_divides hz primes (Finset.empty_subset S) avoid hbal
      have hzc := Nat.le_of_dvd hc.pos hd
      have hbound : p ≤ c*K := (Finset.mem_Icc.mp (hsub hp)).2.trans
        (hu ▸ Nat.mul_le_mul_right K hzc)
      obtain ⟨n,hn,hout⟩ := escape_by_value S _ (fun q h =>
        oddPartStep_lt (hs q h).1 (Finset.mem_Icc.mp (hsub h)).1) p
      exact ⟨n,by omega,hout⟩
  · refine ⟨0, ?_⟩
    intro a S b u MF ha hfour hsub hs bal hmf hsup p hp
    exfalso
    apply survives
    intro U hU sources t ht ht2 htc hcoll
    apply core_collision (z := 2^a+1) (a := a) (K := K)
      (fun q hq => (hs q hq).1) hU sources ht ht2 htc hcoll
    rw [← sigma_power_two_times (by omega) hc hc.pos.ne']
    convert bal using 1
    dsimp [b]
    rw [pow_succ]
    ac_rfl
end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R3_H3_R2
