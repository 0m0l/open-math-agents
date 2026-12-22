import OMAReductions.R_oeis_a067843_R1_H2_R1_H3_R1

/-!
# A prime-factor and 2-adic sieve for the residual A067843 totient equation

For N = 2x² − 3, with 3 ∤ x, a prime factor p below 300 must be one of
27 explicitly certified primes: 2x² ≡ 3 mod p. Euler's product then gives
φ(N) > N/2 whenever N has at most 67 distinct prime factors. A putative
totient equality has φ(N) < N/2 and hence needs at least 68 factors.

For odd q and positive even b, the integer q^(b-1)(q-1) − 2 is q+1 times
an odd integer. The parent reduction's divisibility 2^ω(N) ∣ φ(N) now forces
2^68 ∣ q+1, independently of b. At least 41 prime factors of N are at least
300, so N is at least 300^41 as well.
Parent reduction and the 2^ω(N) lemma: @MBimrose. Sieve: @accorneroluca.
-/

namespace OMA.R_oeis_a067843_R1_H2_R1_H3_R1_H1_R1

open Finset
open scoped BigOperators

/-- A standalone bound on the totient ratio using the small prime factors of 2x²−3. -/
def H1 : Prop := ∀ x : ℕ, 2 ≤ x → ¬ 3 ∣ x →
    (2*x^2-3).primeFactors.card ≤ 67 → 2*x^2-3 < 2 * Nat.totient (2*x^2-3)

/-- A counterexample now requires both a large power of two in q+1 and many
distinct prime factors of the companion integer. -/
def H2 : Prop := ∀ q b : ℕ, q.Prime → q % 4 = 3 → q % 3 = 2 → 7 ≤ q → Even b → 2 ≤ b →
    2^68 ∣ q+1 → 68 ≤ (2*q^b-3).primeFactors.card → 300^41 ≤ 2*q^b-3 →
    Nat.totient (2*q^b-3) + 2 ≠ Nat.totient (q^b)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
private theorem residue_table : ∀ p : Fin 300, p.val.Prime → p.val ≠ 3 →
    p.val ∉ ({5,19,23,29,43,47,53,67,71,73,97,101,139,149,163,167,173,191,193,197,211,239,241,263,269,283,293} : Finset ℕ) →
    ∀ a : Fin p.val, (2*a.val^2) % p.val ≠ 3 % p.val := by
  decide +kernel

private theorem small_prime {x p : ℕ} (hx : 2 ≤ x) (h3 : ¬ 3 ∣ x)
    (hp : p ∈ (2*x^2-3).primeFactors) (hlt : p < 300) :
    p ∈ ({5,19,23,29,43,47,53,67,71,73,97,101,139,149,163,167,173,191,193,197,211,239,241,263,269,283,293} : Finset ℕ) := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨v,hv⟩ := Nat.dvd_of_mem_primeFactors hp
  have hlarge : 3 ≤ 2*x^2 := by nlinarith
  have he : 2*x^2 = 3+p*v := by omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    have hd : 3 ∣ 2*x^2 := ⟨v+1,by omega⟩
    exact h3 (Nat.prime_three.dvd_of_dvd_pow
      ((Nat.prime_three.dvd_mul.mp hd).resolve_left (by decide)))
  by_contra hn
  apply residue_table ⟨p,hlt⟩ hprime hp3 hn ⟨x%p,Nat.mod_lt _ hprime.pos⟩
  change (2*(x%p)^2)%p = 3%p
  calc _ = (2*x^2)%p := (Nat.ModEq.mul_left 2 ((Nat.mod_modEq x p).pow 2))
       _ = 3%p := by rw [he,Nat.add_mul_mod_self_left]

set_option maxRecDepth 20000 in
theorem ratio_bound : H1 := by
  intro x hx h3 hcard
  let N := 2*x^2-3
  let smallPrimes : Finset ℕ := {5,19,23,29,43,47,53,67,71,73,97,101,139,149,163,167,173,191,193,197,211,239,241,263,269,283,293}
  let r : ℚ := 299/300
  let f (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹
  let g (p : ℕ) : ℚ := if p ∈ smallPrimes then f p/r else 1
  have hr : 0 < r := by norm_num [r]
  have hr1 : r ≤ 1 := by norm_num [r]
  have bounds (p : ℕ) (hp : p ∈ smallPrimes) : 2 ≤ p ∧ p ≤ 300 := by
    simp only [smallPrimes,Finset.mem_insert,Finset.mem_singleton] at hp
    omega
  have g_range (p : ℕ) : 0 ≤ g p ∧ g p ≤ 1 := by
    by_cases hp : p ∈ smallPrimes
    · obtain ⟨lo,hi⟩ := bounds p hp
      have oneP : (1:ℚ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      have posP : (0:ℚ) < p := by linarith
      have p300 : (p:ℚ) ≤ 300 := by exact_mod_cast hi
      have lo_inv := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1) oneP
      have hi_inv := one_div_le_one_div_of_le posP p300
      rw [show g p=f p/r by simp only [g,if_pos hp]]
      constructor
      · apply div_nonneg _ hr.le
        dsimp [f]; rw [← one_div]; linarith
      · apply (div_le_one hr).mpr
        dsimp [f,r]; rw [← one_div]; linarith
    · simp only [g,if_neg hp]
      exact ⟨zero_le_one,le_rfl⟩
  have point (p : ℕ) (hp : p ∈ N.primeFactors) : r*g p ≤ f p := by
    by_cases hs : p ∈ smallPrimes
    · simp only [g,if_pos hs]
      rw [mul_comm r,div_mul_cancel₀ _ hr.ne']
    · have hsize : 300 ≤ p := by
        by_contra! h
        exact hs (small_prime hx h3 hp h)
      have hi : (300:ℚ) ≤ p := by exact_mod_cast hsize
      have := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<300) hi
      simp only [g,if_neg hs,mul_one,f,r]
      rw [← one_div]; linarith
  have subset_prod : (∏ p ∈ smallPrimes, g p) ≤ ∏ p ∈ N.primeFactors, g p := by
    have eqp : (∏ p ∈ smallPrimes, g p) = ∏ p ∈ N.primeFactors ∪ smallPrimes, g p :=
      Finset.prod_subset Finset.subset_union_right (fun p _ hp => by simp only [g,if_neg hp])
    rw [eqp]
    exact Finset.prod_le_prod_of_subset_of_le_one Finset.subset_union_left
      (fun p _ => (g_range p).1) (fun p _ _ => (g_range p).2)
  have cert : (1/2:ℚ) < r^67 * ∏ p ∈ smallPrimes, g p := by
    decide +kernel
  have prod_lo : (1/2:ℚ) < ∏ p ∈ N.primeFactors, f p := by
    calc (1/2:ℚ) < r^67 * ∏ p ∈ smallPrimes, g p := cert
      _ ≤ r^N.primeFactors.card * ∏ p ∈ N.primeFactors, g p :=
        mul_le_mul (pow_le_pow_of_le_one hr.le hr1 hcard) subset_prod
          (Finset.prod_nonneg (fun p _ => (g_range p).1)) (pow_nonneg hr.le _)
      _ = ∏ p ∈ N.primeFactors, r*g p := by simp [Finset.prod_mul_distrib]
      _ ≤ _ := Finset.prod_le_prod (fun p _ => mul_nonneg hr.le (g_range p).1) point
  have hn : 0 < N := by
    dsimp [N]
    have : 4 ≤ x^2 := by nlinarith
    omega
  have hq : (0:ℚ) < N := by exact_mod_cast hn
  have hφ : (Nat.totient N:ℚ) = N * ∏ p ∈ N.primeFactors, f p := Nat.totient_eq_mul_prod_factors N
  have claim : (N:ℚ) < 2 * (Nat.totient N:ℚ) := by
    rw [hφ]
    nlinarith [mul_pos hq (sub_pos.mpr prod_lo)]
  exact_mod_cast claim

private theorem odd_multiplier (q m : ℕ) (hq : Odd q) (h3 : 3 ≤ q) :
    ∃ k : ℕ, Odd k ∧ q^(2*m+1)*(q-1) = (q+1)*k+2 := by
  induction m with
  | zero =>
    refine ⟨q-2,?_,?_⟩
    · obtain ⟨w,hw⟩ := hq
      exact ⟨w-1,by omega⟩
    · simp only [Nat.mul_zero,Nat.zero_add,pow_one]
      have h1 : q-1+1=q := by omega
      have h2 : q-2+2=q := by omega
      nlinarith [congrArg (q * ·) h1,congrArg (q * ·) h2]
  | succ m ih =>
    obtain ⟨k,hk,he⟩ := ih
    refine ⟨q^2*k+2*(q-1),(hq.pow.mul hk).add_even (even_two_mul _),?_⟩
    rw [show 2*(m+1)+1=(2*m+1)+2 by omega,pow_add]
    have hm : q-1+1=q := by omega
    nlinarith [congrArg (q^2 * ·) he,congrArg ((q+1) * ·) hm]

theorem main : H1 → H2 → OMA.R_oeis_a067843_R1_H2_R1_H3_R1.H1 := by
  intro small tail q b hq h4 h3 h7 he hb _ eqn
  let N := 2*q^b-3
  have powpos : 3 ≤ q^b := (show 3 ≤ q by omega).trans (Nat.le_self_pow (by omega) _)
  have hNodd : Odd N := ⟨q^b-2, by dsimp [N]; omega⟩
  have hN : 1<N := by dsimp [N]; omega
  have qodd : Odd q := hq.odd_of_ne_two (by omega)
  have eq' : Nat.totient N+2=q^(b-1)*(q-1) :=
    eqn.trans (Nat.totient_prime_pow hq (by omega))
  have poweq : q^(b-1)*q=q^b := by rw [← pow_succ]; congr 1; omega
  have smaller : 2*Nat.totient N < N := by
    have hle : q^(b-1)*(q-1) ≤ q^b := poweq ▸ Nat.mul_le_mul_left _ (Nat.sub_le q 1)
    dsimp [N] at *
    omega
  obtain ⟨k,hk⟩ := he
  have hex : q^b=(q^k)^2 := by rw [hk,pow_add,pow_two]
  have pk : 2 ≤ q^k := (show 2 ≤ q by omega).trans (Nat.le_self_pow (by omega) _)
  have p3 : ¬ 3 ∣ q^k := fun h => (by omega : ¬ 3 ∣ q) (Nat.prime_three.dvd_of_dvd_pow h)
  have big : 68 ≤ N.primeFactors.card := by
    by_contra! h
    have lr := small (q^k) pk p3
    rw [← hex] at lr
    change N.primeFactors.card ≤ 67 → N < 2 * Nat.totient N at lr
    exact (not_lt_of_ge smaller.le) (lr (by omega))
  have size_bound : 300^41 ≤ N := by
    let smallPrimes : Finset ℕ := {5,19,23,29,43,47,53,67,71,73,97,101,139,149,163,167,173,191,193,197,211,239,241,263,269,283,293}
    let large := N.primeFactors.filter (fun p => 300 ≤ p)
    have covered : N.primeFactors ⊆ smallPrimes ∪ large := by
      intro p hp
      by_cases h : 300 ≤ p
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,h⟩)
      · apply Finset.mem_union_left
        apply small_prime pk p3 _ (by omega)
        simpa only [← hex] using hp
    have cnt := (Finset.card_le_card covered).trans (Finset.card_union_le ..)
    have tab : smallPrimes.card = 27 := by decide
    have many : 41 ≤ large.card := by omega
    have hdiv := Finset.prod_dvd_prod_of_subset large N.primeFactors id
      (Finset.filter_subset _ _)
    calc 300^41 ≤ 300^large.card := Nat.pow_le_pow_right (by decide) many
      _ = ∏ p ∈ large, 300 := by simp
      _ ≤ ∏ p ∈ large, p := Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
      _ ≤ N := Nat.le_of_dvd (by omega) (hdiv.trans (Nat.prod_primeFactors_dvd N))
  have dv := OMA.R_oeis_a067843_R1_H2_R1_H3_R1.two_pow_card_dvd_totient hNodd hN
  have dv68 : 2^68 ∣ Nat.totient N := (pow_dvd_pow 2 big).trans dv
  obtain ⟨m,hm⟩ : ∃ m : ℕ, b-1=2*m+1 := ⟨k-1,by omega⟩
  obtain ⟨u,hu,huv⟩ := odd_multiplier q m qodd (by omega)
  rw [← hm] at huv
  have ph : Nat.totient N=(q+1)*u := by omega
  rw [ph] at dv68
  have cop : Nat.Coprime (2^68) u := hu.coprime_two_left.pow_left _
  exact tail q b hq h4 h3 h7 ⟨k,hk⟩ hb (cop.dvd_of_dvd_mul_right dv68) big size_bound eqn

end OMA.R_oeis_a067843_R1_H2_R1_H3_R1_H1_R1
