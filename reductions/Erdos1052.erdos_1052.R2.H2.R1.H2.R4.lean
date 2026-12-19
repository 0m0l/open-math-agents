import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1

/-!
# T-preserving forced closure stripping, refined T-forbidden Graham ceiling, and bottom-up certificates

Reduction `Erdos1052.erdos_1052.R2.H2.R1.H2.R4` of `Erdos1052.erdos_1052.R2.H2.R1.H2`
(finiteness of binary exponents `a ≥ 5` for every single odd prime-power core `c = q^k ≠ 9`).
Credit: @lettucrisp (retains stripped closure set `T`, adds mod-3 `q`-leaf refinement and sound
bottom-up search certificates), reusing helper proofs from @saientropy (`R2.H2.R1.H2.R3` and
`R2.H2.R1.H2.R3.H2.R3`), @adammcarter, and @Dugongue (`R2.H2.R1` / `Graham1052`).

Summary of reductions discharged unconditionally before branching to `H1` (`¬ q ∣ 2^a + 1`) and
`H2` (`q ∣ 2^a + 1`):
1. Concrete bottom-up residual-search certificates close `3^3 = 27`, `3^4 = 81`, `139^2 = 19321`, and `199^2 = 39601` (`closedCores`), so they are excluded from `H1` and `H2`.
2. Arbitrary-depth forced-closure stripping keeps the exact stripped set `T` (`Disjoint S' T`,
   `∀ r ∈ T, ¬ r ∣ 2^a + 1`, and the exact closure factor identity), eliminating square-collision
   cores and `α ≤ 1`.
3. The universal `T`-forbidden Graham weight ceiling `W_M(q, T) * W_q_alg(q, j_rem)` (with
   mod-3 `q`-leaf bounds for `q % 3 = 2` and `q % 3 = 1`) closes `7^3`, `7^4`, `11^4` and all
   higher cores outside the narrow weight window, while order-parity, LTE, and `D₀`-`T`
   disjointness eliminate further Case-2 cores cleanly.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4

/-- Case 1 (`¬ q ∣ 2^a + 1`): T-preserving stripped equation within the refined T-forbidden Graham window, outside `closedCores`. -/
def H1 : Prop :=
  ∀ q k k₀ j : ℕ, ∀ T : Finset ℕ, q.Prime → q ≠ 2 → 2 ≤ k → q ^ k ≠ 9 →
    q ^ k ∉ ({27, 81, 19321, 39601} : Finset ℕ) →
    T.Nonempty → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
    (ordCompl[2] (1 + q ^ k)).primeFactors.erase q ⊆ T →
    (∀ p ∈ T, (ordCompl[2] (1 + p)).primeFactors.erase q ⊆ T) →
    2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    q ^ j * ((1 + q ^ k) * ∏ p ∈ T, (1 + p)) = 2 ^ k₀ * q ^ k * ∏ p ∈ T, p →
    (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      ((2048 : ℚ) / 2047) *
        (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => m ≠ q ∧ m ∉ T),
          (((m : ℚ) + 1) / ((m : ℚ) - 1))) *
        min (((q : ℚ) / ((q : ℚ) - 1)) ^ j)
          (if q % 3 = 2 ∧ 5 ≤ q then (((2 * (q : ℚ)) / (2 * (q : ℚ) - 1)) ^ j)
           else if q % 3 = 1 ∧ 7 ≤ q ∧ 2 ≤ j then
             ((q : ℚ) / ((q : ℚ) - 1)) * ((4 * (q : ℚ)) / (4 * (q : ℚ) - 1)) *
               ((((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) + 1) /
                 (((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) - 1)) ^ (j - 2)
           else ∏ t ∈ Finset.Icc 1 j, ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) →
    {a : ℕ | 5 ≤ a ∧ k₀ ≤ a ∧ ¬ q ∣ 2 ^ a + 1 ∧ Squarefree (2 ^ a + 1) ∧
      (∀ r ∈ T, ¬ r ∣ 2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
        2 ^ a + 1 ∣ ∏ p ∈ S', p ∧ q ^ j ∣ ∏ p ∈ S', (1 + p) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}.Finite

/-- Case 2 (`q ∣ 2^a + 1`): T-preserving stripped equation with even `ord_q(2)`, squarefree `T`-disjoint `D₀`, and refined T-forbidden Graham window, outside `closedCores`. -/
def H2 : Prop :=
  ∀ q k k₀ j : ℕ, ∀ T : Finset ℕ, q.Prime → q ≠ 2 → 2 ≤ k → q ^ k ≠ 9 →
    q ^ k ∉ ({27, 81, 19321, 39601} : Finset ℕ) →
    T.Nonempty → (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
    (ordCompl[2] (1 + q ^ k)).primeFactors.erase q ⊆ T →
    (∀ p ∈ T, (ordCompl[2] (1 + p)).primeFactors.erase q ⊆ T) →
    2 ≤ k₀ → 1 ≤ j → 2 ^ (k₀ - 1) < q ^ j →
    q ^ j * ((1 + q ^ k) * ∏ p ∈ T, (1 + p)) = 2 ^ k₀ * q ^ k * ∏ p ∈ T, p →
    Even (orderOf (2 : ZMod q)) →
    let d := orderOf (2 : ZMod q) / 2
    let v₀ := (2 ^ d + 1).factorization q
    let D₀ := ordCompl[q] (2 ^ d + 1)
    v₀ ≤ j → Squarefree D₀ → (∀ r ∈ T, ¬ r ∣ D₀) →
    (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      ((2048 : ℚ) / 2047) *
        (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => m ≠ q ∧ m ∉ T),
          (((m : ℚ) + 1) / ((m : ℚ) - 1))) *
        min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
          (if q % 3 = 2 ∧ 5 ≤ q then (((2 * (q : ℚ)) / (2 * (q : ℚ) - 1)) ^ (j - v₀))
           else if q % 3 = 1 ∧ 7 ≤ q ∧ 2 ≤ j - v₀ then
             ((q : ℚ) / ((q : ℚ) - 1)) * ((4 * (q : ℚ)) / (4 * (q : ℚ) - 1)) *
               ((((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) + 1) /
                 (((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) - 1)) ^ (j - v₀ - 2)
           else ∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) →
    {a : ℕ | 5 ≤ a ∧ k₀ ≤ a ∧ q ∣ 2 ^ a + 1 ∧ (2 ^ a + 1).factorization q ≤ j ∧
      Squarefree (ordCompl[q] (2 ^ a + 1)) ∧ (∀ r ∈ T, ¬ r ∣ 2 ^ a + 1) ∧
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p}.Finite

section Helpers

open Finset
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052

/- ### Part A: Stripping forced closures while retaining `T` -/

private lemma exists_odd_cofactor_one_add_odd_pow {q : ℕ} (hq : Odd q) (m : ℕ) :
    ∃ t : ℕ, Odd t ∧ (1 + q) * t = 1 + q ^ (2 * m + 1) := by
  induction m with
  | zero => exact ⟨1, odd_one, by ring⟩
  | succ m ih =>
    obtain ⟨t, ht, hmul⟩ := ih
    have hq1 : 1 ≤ q := hq.pos
    have ht1 : 1 ≤ t := ht.pos
    have hge : q - 1 ≤ q ^ 2 * t := calc
      q - 1 ≤ q := Nat.sub_le q 1
      _ ≤ q * q := Nat.le_mul_self q
      _ = q ^ 2 := (sq q).symm
      _ ≤ q ^ 2 * t := Nat.le_mul_of_pos_right _ ht1
    refine ⟨q ^ 2 * t - (q - 1), ?_, ?_⟩
    · obtain ⟨u, hu⟩ := (hq.pow (n := 2)).mul ht
      obtain ⟨v, hv⟩ : Even (q - 1) := by obtain ⟨a, rfl⟩ := hq; exact ⟨a, by omega⟩
      exact ⟨u - v, by omega⟩
    · zify [hq1, hge]
      have hmulZ : (1 + (q : ℤ)) * (t : ℤ) = 1 + (q : ℤ) ^ (2 * m + 1) := by exact_mod_cast hmul
      calc
        (1 + (q : ℤ)) * ((q : ℤ) ^ 2 * (t : ℤ) - ((q : ℤ) - 1))
            = (q : ℤ) ^ 2 * ((1 + (q : ℤ)) * (t : ℤ)) - ((q : ℤ) ^ 2 - 1) := by ring
        _ = (q : ℤ) ^ 2 * (1 + (q : ℤ) ^ (2 * m + 1)) - ((q : ℤ) ^ 2 - 1) := by rw [hmulZ]
        _ = 1 + (q : ℤ) ^ (2 * (m + 1) + 1) := by ring

private lemma one_lt_ordCompl_two_one_add_prime_pow {q k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hk : 2 ≤ k) :
    1 < ordCompl[2] (1 + q ^ k) := by
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hq2mod : q ^ 2 % 4 = 1 := by
      obtain ⟨r, rfl⟩ := hqodd
      have : (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 1 := by ring
      omega
    have hmod4 : ∀ n : ℕ, (q ^ 2) ^ n % 4 = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Nat.mul_mod, ih, hq2mod]
    have hqk_mod : q ^ k % 4 = 1 := by rw [hm, ← two_mul, pow_mul]; exact hmod4 m
    have hnot4 : ¬ 4 ∣ 1 + q ^ k := by omega
    have hv_le : (1 + q ^ k).factorization 2 ≤ 1 := by
      by_contra! hv2
      exact hnot4 ((Nat.pow_dvd_pow 2 hv2).trans (Nat.ordProj_dvd (1 + q ^ k) 2))
    have hsplit : 2 ^ (1 + q ^ k).factorization 2 * ordCompl[2] (1 + q ^ k) = 1 + q ^ k :=
      Nat.ordProj_mul_ordCompl_eq_self (1 + q ^ k) 2
    have hpow2_le : 2 ^ (1 + q ^ k).factorization 2 ≤ 2 :=
      (Nat.pow_le_pow_right (by decide) hv_le).trans (by decide)
    have hqk_ge : 9 ≤ q ^ k := calc
      9 = 3 ^ 2 := by decide
      _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
      _ ≤ q ^ k := Nat.pow_le_pow_right hq.one_lt.le hk
    have hpos : 0 < ordCompl[2] (1 + q ^ k) := Nat.ordCompl_pos 2 (by omega)
    nlinarith
  · have hm1 : 1 ≤ m := by omega
    obtain ⟨t, ht_odd, hmul⟩ := exists_odd_cofactor_one_add_odd_pow hqodd m
    have h1qt : (1 + q) * t = 1 + q ^ k := by rw [hm]; exact hmul
    have ht_ge : 3 ≤ t := by
      have h3 : 1 + q < 1 + q ^ k := by
        have hlt : q < q ^ k := calc
          q = q ^ 1 := (pow_one q).symm
          _ < q ^ k := Nat.pow_lt_pow_right hq.one_lt (by omega)
        omega
      have ht_gt1 : 1 < t := by nlinarith
      obtain ⟨r, hr⟩ := ht_odd
      omega
    have ht_dvd_val : t ∣ 1 + q ^ k := ⟨1 + q, by rw [mul_comm, h1qt]⟩
    have hcop : Nat.Coprime t (2 ^ (1 + q ^ k).factorization 2) :=
      (Nat.coprime_two_right.mpr ht_odd).pow_right _
    have ht_dvd_ord : t ∣ ordCompl[2] (1 + q ^ k) := by
      have ht_dvd : t ∣ 2 ^ (1 + q ^ k).factorization 2 * ordCompl[2] (1 + q ^ k) := by
        rw [Nat.ordProj_mul_ordCompl_eq_self]; exact ht_dvd_val
      exact hcop.dvd_of_dvd_mul_left ht_dvd
    have hle : t ≤ ordCompl[2] (1 + q ^ k) :=
      Nat.le_of_dvd (Nat.ordCompl_pos 2 (by omega)) ht_dvd_ord
    omega

private lemma squarefree_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    Squarefree (∏ p ∈ T, p) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs]
    have hx : x.Prime := hT x (Finset.mem_insert_self x s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp => hT p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime x (∏ p ∈ s, p) :=
      Nat.coprime_prod_right_iff.mpr fun p hp =>
        hx.coprime_iff_not_dvd.mpr fun hd =>
          hxs (((hs p hp).dvd_iff_eq hx.ne_one).mp hd ▸ hp)
    exact (Nat.squarefree_mul hcop).mpr ⟨hx.squarefree, ih hs⟩

private lemma factorization_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (r : ℕ) :
    (∏ p ∈ T, p).factorization r = if r ∈ T then 1 else 0 := by
  classical
  have hne : ∀ p ∈ T, p ≠ 0 := fun p hp => (hT p hp).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hcongr : ∑ p ∈ T, p.factorization r = ∑ p ∈ T, if r = p then 1 else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(hT p hp).factorization, Finsupp.single_apply]
    by_cases h : p = r
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hcongr, Finset.sum_ite_eq T r (fun _ => (1 : ℕ))]

private lemma u_eq_of_single_prime_power {a q k : ℕ} (ha : 1 ≤ a) (hq : q.Prime) (hq2 : q ≠ 2) (hk : 1 ≤ k) :
    let b := 2 ^ a * q ^ k
    (∏ r ∈ b.primeFactors, (1 + r ^ b.factorization r)) = (2 ^ a + 1) * (1 + q ^ k) := by
  intro b
  have h2a0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero a (by decide)
  have hqk0 : q ^ k ≠ 0 := pow_ne_zero k hq.ne_zero
  have hpf : b.primeFactors = {2, q} := by
    dsimp only [b]
    rw [Nat.primeFactors_mul h2a0 hqk0, Nat.primeFactors_pow 2 (by omega),
      Nat.primeFactors_pow q (by omega), Nat.prime_two.primeFactors, hq.primeFactors]
    ext x; simp
  have hf2 : b.factorization 2 = a := by
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hqk0, Finsupp.add_apply, Nat.prime_two.factorization_pow,
      hq.factorization_pow, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hq2.symm, add_zero]
  have hfq : b.factorization q = k := by
    dsimp only [b]
    rw [Nat.factorization_mul h2a0 hqk0, Finsupp.add_apply, Nat.prime_two.factorization_pow,
      hq.factorization_pow, Finsupp.single_eq_of_ne hq2, Finsupp.single_eq_same, zero_add]
  rw [hpf, Finset.prod_pair hq2.symm, hf2, hfq, add_comm 1 (2 ^ a)]

private lemma exists_fixed_point_iter {S₀ : Finset ℕ} (step : Finset ℕ → Finset ℕ)
    (hmono : ∀ X, X ⊆ step X) (P₀ : Finset ℕ)
    (hbound : ∀ n, Nat.iterate step n P₀ ⊆ S₀) :
    ∃ n ≤ S₀.card, step (Nat.iterate step n P₀) = Nat.iterate step n P₀ := by
  by_contra hno
  push Not at hno
  have hstrict : ∀ n ≤ S₀.card, (Nat.iterate step n P₀).card < (Nat.iterate step (n + 1) P₀).card := by
    intro n hn
    rw [Function.iterate_succ_apply']
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono _, (hno n hn).symm⟩)
  have hgrow : ∀ n ≤ S₀.card + 1, n ≤ (Nat.iterate step n P₀).card := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hstrict n (by omega)
      omega
  have hbig := hgrow (S₀.card + 1) le_rfl
  have hle := Finset.card_le_card (hbound (S₀.card + 1))
  omega

private lemma mem_S_of_dvd_lhs {a q k r : ℕ} {S : Finset ℕ}
    (hq : q.Prime)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * q ^ k)
    (heq : (2 ^ a + 1) * (1 + q ^ k) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
    (hdvd : r ∣ (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (1 + p)) :
    r ∈ S := by
  rw [heq] at hdvd
  have hcop2 : Nat.Coprime r (2 ^ (a + 1)) :=
    (hr.coprime_iff_not_dvd.mpr fun h => hr2 ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp h).symm).pow_right _
  have hcopq : Nat.Coprime r (q ^ k) :=
    (hr.coprime_iff_not_dvd.mpr fun h => hrq ((hq.dvd_iff_eq hr.ne_one).mp h).symm).pow_right _
  have hr_prod : r ∣ ∏ p ∈ S, p := (hcop2.mul_right hcopq).dvd_of_dvd_mul_left hdvd
  obtain ⟨p, hpS, hrp⟩ := (hr.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hr_prod
  have hreq : r = p := ((hS p hpS).1.dvd_iff_eq hr.ne_one).mp hrp |>.symm
  exact hreq ▸ hpS

private lemma mem_S'_of_dvd {q k₀ j a c : ℕ} {S' : Finset ℕ} (hq : q.Prime)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcq : c ≠ q)
    (hd : c ∣ (2 ^ a + 1) * ∏ p ∈ S', (1 + p)) : c ∈ S' := by
  rw [hbal] at hd
  rcases hc.dvd_mul.mp hd with h2q | hprod
  · rcases hc.dvd_mul.mp h2q with h2 | hqpow
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)) hc2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc hq).mp (hc.dvd_of_dvd_pow hqpow)) hcq
  · obtain ⟨p, hpS, hcp⟩ := (hc.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hprod
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hS' p hpS).1).mp hcp]

private lemma forced_closure_strip_with_T {q k : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hk2 : 2 ≤ k) :
    let A_sol := {a : ℕ | let b := 2 ^ a * q ^ k
                          let u := ∏ r ∈ b.primeFactors, (1 + r ^ b.factorization r)
                          5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                            (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                            u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}
    A_sol.Nonempty →
    ∃ T : Finset ℕ, ∃ k₀ j : ℕ,
      T.Nonempty ∧
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
      (ordCompl[2] (1 + q ^ k)).primeFactors.erase q ⊆ T ∧
      (∀ p ∈ T, (ordCompl[2] (1 + p)).primeFactors.erase q ⊆ T) ∧
      2 ≤ k₀ ∧
      q ^ j * ((1 + q ^ k) * ∏ p ∈ T, (1 + p)) = 2 ^ k₀ * q ^ k * ∏ p ∈ T, p ∧
      (∀ a ∈ A_sol, k₀ ≤ a →
        ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
          (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
          (∀ r ∈ T, ¬ r ∣ 2 ^ a + 1) ∧
          ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
          Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
          (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) ∧
      ({a ∈ A_sol | k₀ ≤ a}.Nonempty → 2 ^ (k₀ - 1) < q ^ j ∧ 1 ≤ j) := by
  intro A_sol hne
  classical
  have hsol_simp : ∀ a ∈ A_sol, ∃ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ p ∣ 2 ^ a * q ^ k) ∧
      (2 ^ a + 1) * (1 + q ^ k) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p := by
    intro a ha
    obtain ⟨ha5, S, _, _, hS, heq⟩ := ha
    refine ⟨S, ?_, ?_⟩
    · intro p hp
      obtain ⟨hpp, hpnd⟩ := hS p hp
      have hp2 : p ≠ 2 := by intro h; rw [h] at hpnd; exact hpnd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
      have hpq : p ≠ q := by intro h; rw [h] at hpnd; exact hpnd (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)
      exact ⟨hpp, hp2, hpq, hpnd⟩
    · have hu := u_eq_of_single_prime_power (show 1 ≤ a by omega) hq hq2 (by omega : 1 ≤ k)
      rw [hu] at heq
      calc (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (1 + p) = 2 * (2 ^ a * q ^ k) * ∏ p ∈ S, p := heq
        _ = 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p := by rw [pow_succ]; ring
  obtain ⟨a₀, ha₀⟩ := hne
  obtain ⟨S₀, hS₀, heq₀⟩ := hsol_simp a₀ ha₀
  let P₀ : Finset ℕ := (ordCompl[2] (1 + q ^ k)).primeFactors
  let step : Finset ℕ → Finset ℕ := fun X =>
    X ∪ X.biUnion (fun p => (ordCompl[2] (1 + p)).primeFactors.erase q)
  have hstep_mono : ∀ X, X ⊆ step X := fun X => Finset.subset_union_left
  have hiter_sub : ∀ (a : ℕ) (S : Finset ℕ),
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ p ∣ 2 ^ a * q ^ k) →
      (2 ^ a + 1) * (1 + q ^ k) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p →
      ∀ n : ℕ, Nat.iterate step n P₀ ⊆ S := by
    intro a S hS heq n
    induction n with
    | zero =>
      intro r hr
      simp only [Function.iterate_zero_apply, P₀, Nat.mem_primeFactors] at hr
      obtain ⟨hrp, hrdvd, _⟩ := hr
      have hr2 : r ≠ 2 := fun h =>
        Nat.not_dvd_ordCompl Nat.prime_two (by positivity : 1 + q ^ k ≠ 0) (h ▸ hrdvd)
      have hr_1c : r ∣ 1 + q ^ k := hrdvd.trans (Nat.ordCompl_dvd (1 + q ^ k) 2)
      have hrq : r ≠ q := by
        intro h; subst h
        have hq1 : r ∣ 1 := (Nat.dvd_add_left (dvd_pow_self r (by omega))).mp hr_1c
        exact hrp.not_dvd_one hq1
      exact mem_S_of_dvd_lhs hq (fun p hp => ⟨(hS p hp).1, (hS p hp).2.2.2⟩) heq hrp hr2 hrq
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hr_1c _) _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro r hr
      rcases Finset.mem_union.mp hr with hrprev | hrb
      · exact ih hrprev
      · obtain ⟨p, hp, hrp⟩ := Finset.mem_biUnion.mp hrb
        obtain ⟨hrq, hrpf⟩ := Finset.mem_erase.mp hrp
        obtain ⟨hrp', hrdvd, _⟩ := Nat.mem_primeFactors.mp hrpf
        have hr2 : r ≠ 2 := fun h =>
          Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) (h ▸ hrdvd)
        have hr_1p : r ∣ 1 + p := hrdvd.trans (Nat.ordCompl_dvd (1 + p) 2)
        have hr_prod : r ∣ ∏ x ∈ S, (1 + x) :=
          hr_1p.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) (ih hp))
        exact mem_S_of_dvd_lhs hq (fun p hp => ⟨(hS p hp).1, (hS p hp).2.2.2⟩) heq hrp' hr2 hrq
          (dvd_mul_of_dvd_right hr_prod _)
  obtain ⟨n_fix, _, hT_fix⟩ :=
    exists_fixed_point_iter step hstep_mono P₀ (hiter_sub a₀ S₀ hS₀ heq₀)
  let T : Finset ℕ := Nat.iterate step n_fix P₀
  have hT_sub_all : ∀ (a : ℕ) (S : Finset ℕ),
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ p ∣ 2 ^ a * q ^ k) →
      (2 ^ a + 1) * (1 + q ^ k) * (∏ p ∈ S, (1 + p)) = 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p →
      T ⊆ S := fun a S hS heq => hiter_sub a S hS heq n_fix
  have hT_primes : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q := fun p hp =>
    let h := hS₀ p (hT_sub_all a₀ S₀ hS₀ heq₀ hp); ⟨h.1, h.2.1, h.2.2.1⟩
  have hP0_sub_T : P₀ ⊆ T := by
    have hinc : ∀ n, P₀ ⊆ Nat.iterate step n P₀ := by
      intro n
      induction n with
      | zero => exact Subset.rfl
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hstep_mono _)
    exact hinc n_fix
  have hT_nonempty : T.Nonempty := by
    have hgt1 : 1 < ordCompl[2] (1 + q ^ k) := one_lt_ordCompl_two_one_add_prime_pow hq hq2 hk2
    obtain ⟨r, hr⟩ := Nat.exists_prime_and_dvd hgt1.ne'
    exact ⟨r, hP0_sub_T (Nat.mem_primeFactors.mpr ⟨hr.1, hr.2, (Nat.ordCompl_pos 2 (by positivity)).ne'⟩)⟩
  let F₀ : ℕ := (1 + q ^ k) * ∏ p ∈ T, (1 + p)
  have hF0_pos : 0 < F₀ :=
    mul_pos (by positivity) (Finset.prod_pos fun p _ => by omega)
  have hT_dvd_F0 : ∀ r ∈ T, r ∣ F₀ := by
    have haux : ∀ n, ∀ r ∈ Nat.iterate step n P₀,
        r ∣ (1 + q ^ k) * ∏ p ∈ Nat.iterate step n P₀, (1 + p) := by
      intro n
      induction n with
      | zero =>
        intro r hr
        have hd : r ∣ 1 + q ^ k :=
          (Nat.dvd_of_mem_primeFactors hr).trans (Nat.ordCompl_dvd (1 + q ^ k) 2)
        exact dvd_mul_of_dvd_left hd _
      | succ n ih =>
        intro r hr
        rw [Function.iterate_succ_apply'] at hr ⊢
        set X := Nat.iterate step n P₀
        have hsub : X ⊆ step X := hstep_mono X
        have hprod_dvd : ∏ p ∈ X, (1 + p) ∣ ∏ p ∈ step X, (1 + p) :=
          Finset.prod_dvd_prod_of_subset X (step X) (fun p => 1 + p) hsub
        rcases Finset.mem_union.mp hr with hrX | hrb
        · exact (ih r hrX).trans (Nat.mul_dvd_mul_left _ hprod_dvd)
        · obtain ⟨p, hpX, hrp⟩ := Finset.mem_biUnion.mp hrb
          have hd : r ∣ 1 + p :=
            (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp hrp).2).trans (Nat.ordCompl_dvd (1 + p) 2)
          exact dvd_mul_of_dvd_right (hd.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) (hsub hpX))) _
    exact haux n_fix
  have hdvd_F0_mem_T : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ F₀ → r ∈ T := by
    intro r hr hr2 hrq hrdvd
    rcases hr.dvd_mul.mp hrdvd with h1c | hprod
    · have hcop : Nat.Coprime r (2 ^ (1 + q ^ k).factorization 2) :=
        (hr.coprime_iff_not_dvd.mpr fun h => hr2 ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp h).symm).pow_right _
      have hrord : r ∣ ordCompl[2] (1 + q ^ k) := by
        rw [← Nat.ordProj_mul_ordCompl_eq_self (1 + q ^ k) 2] at h1c
        exact hcop.dvd_of_dvd_mul_left h1c
      exact hP0_sub_T (Nat.mem_primeFactors.mpr ⟨hr, hrord, (Nat.ordCompl_pos 2 (by positivity)).ne'⟩)
    · obtain ⟨p, hpT, hr1p⟩ := (hr.prime.dvd_finsetProd_iff (fun x => 1 + x)).mp hprod
      have hcop : Nat.Coprime r (2 ^ (1 + p).factorization 2) :=
        (hr.coprime_iff_not_dvd.mpr fun h => hr2 ((Nat.prime_two.dvd_iff_eq hr.ne_one).mp h).symm).pow_right _
      have hrord : r ∣ ordCompl[2] (1 + p) := by
        rw [← Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2] at hr1p
        exact hcop.dvd_of_dvd_mul_left hr1p
      have hmem : r ∈ step T := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hpT,
        Finset.mem_erase.mpr ⟨hrq, Nat.mem_primeFactors.mpr ⟨hr, hrord, (Nat.ordCompl_pos 2 (by omega)).ne'⟩⟩⟩)
      change r ∈ Nat.iterate step n_fix P₀
      rw [← hT_fix]
      exact hmem
  let k₀ : ℕ := F₀.factorization 2
  let vq : ℕ := F₀.factorization q
  have hk0_ge2 : 2 ≤ k₀ := by
    obtain ⟨p₀, hp₀T⟩ := hT_nonempty
    have h2_1c : 2 ∣ 1 + q ^ k := by
      obtain ⟨m, hm⟩ := (hq.odd_of_ne_two hq2).pow (n := k)
      omega
    have h2_1p : 2 ∣ 1 + p₀ := by
      obtain ⟨m, hm⟩ := (hT_primes p₀ hp₀T).1.odd_of_ne_two (hT_primes p₀ hp₀T).2.1
      omega
    have h4 : 2 ^ 2 ∣ F₀ := by
      have h2prod : 2 ∣ ∏ p ∈ T, (1 + p) := h2_1p.trans (Finset.dvd_prod_of_mem (fun x => 1 + x) hp₀T)
      have := Nat.mul_dvd_mul h2_1c h2prod
      simpa [sq, F₀] using this
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hF0_pos.ne').mp h4
  have hF0_dvd_rhs0 : F₀ ∣ 2 ^ (a₀ + 1) * q ^ k * ∏ p ∈ S₀, p := by
    have hT0 : T ⊆ S₀ := hT_sub_all a₀ S₀ hS₀ heq₀
    have hpd : ∏ p ∈ T, (1 + p) ∣ ∏ p ∈ S₀, (1 + p) :=
      Finset.prod_dvd_prod_of_subset T S₀ (fun p => 1 + p) hT0
    have h1 : F₀ ∣ (2 ^ a₀ + 1) * (1 + q ^ k) * ∏ p ∈ S₀, (1 + p) := by
      rw [mul_assoc]
      exact dvd_mul_of_dvd_right (Nat.mul_dvd_mul_left (1 + q ^ k) hpd) _
    exact heq₀ ▸ h1
  have hrhs0_ne : 2 ^ (a₀ + 1) * q ^ k * ∏ p ∈ S₀, p ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero k hq.ne_zero)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (hS₀ p hp).1.ne_zero
  have hvq_le_k : vq ≤ k := by
    have hle := (Nat.factorization_le_iff_dvd hF0_pos.ne' hrhs0_ne).mpr hF0_dvd_rhs0 q
    have hrhs_q : (2 ^ (a₀ + 1) * q ^ k * ∏ p ∈ S₀, p).factorization q = k := by
      rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero k hq.ne_zero))
            (Finset.prod_ne_zero_iff.mpr fun p hp => (hS₀ p hp).1.ne_zero),
          Nat.factorization_mul (by positivity) (pow_ne_zero k hq.ne_zero),
          Finsupp.add_apply, Finsupp.add_apply,
          Nat.prime_two.factorization_pow, hq.factorization_pow,
          Finsupp.single_eq_of_ne hq2, Finsupp.single_eq_same,
          factorization_prod_primes (fun p hp => (hS₀ p hp).1) q]
      have hqnS0 : q ∉ S₀ := fun h => (hS₀ q h).2.2.1 rfl
      simp [hqnS0]
    exact hrhs_q ▸ hle
  have hF0_eq : F₀ = 2 ^ k₀ * q ^ vq * ∏ p ∈ T, p := by
    have hprodT_ne : ∏ p ∈ T, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hT_primes p hp).1.ne_zero
    have hrhs_ne : 2 ^ k₀ * q ^ vq * ∏ p ∈ T, p ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by positivity) (pow_ne_zero vq hq.ne_zero)) hprodT_ne
    refine Nat.eq_of_factorization_eq hF0_pos.ne' hrhs_ne fun r => ?_
    rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero vq hq.ne_zero)) hprodT_ne,
        Nat.factorization_mul (by positivity) (pow_ne_zero vq hq.ne_zero),
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.prime_two.factorization_pow, hq.factorization_pow,
        factorization_prod_primes (fun p hp => (hT_primes p hp).1) r]
    by_cases hr2 : r = 2
    · subst hr2
      have h2nT : 2 ∉ T := fun h => (hT_primes 2 h).2.1 rfl
      simp [k₀, hq2.symm, h2nT]
    by_cases hrq : r = q
    · rw [hrq]
      have hqnT : q ∉ T := fun h => (hT_primes q h).2.2 rfl
      simp [vq, hq2, hqnT]
    simp only [Finsupp.single_eq_of_ne hr2, Finsupp.single_eq_of_ne hrq, zero_add]
    by_cases hrT : r ∈ T
    · simp only [if_pos hrT]
      have hrp : r.Prime := (hT_primes r hrT).1
      have hge1 : 1 ≤ F₀.factorization r := (hrp.dvd_iff_one_le_factorization hF0_pos.ne').mp (hT_dvd_F0 r hrT)
      have hle1 : F₀.factorization r ≤ 1 := by
        have hle := (Nat.factorization_le_iff_dvd hF0_pos.ne' hrhs0_ne).mpr hF0_dvd_rhs0 r
        have hrhs_r : (2 ^ (a₀ + 1) * q ^ k * ∏ p ∈ S₀, p).factorization r = 1 := by
          rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero k hq.ne_zero))
                (Finset.prod_ne_zero_iff.mpr fun p hp => (hS₀ p hp).1.ne_zero),
              Nat.factorization_mul (by positivity) (pow_ne_zero k hq.ne_zero),
              Finsupp.add_apply, Finsupp.add_apply,
              Nat.prime_two.factorization_pow, hq.factorization_pow,
              Finsupp.single_eq_of_ne hr2, Finsupp.single_eq_of_ne hrq,
              factorization_prod_primes (fun p hp => (hS₀ p hp).1) r]
          simp [hT_sub_all a₀ S₀ hS₀ heq₀ hrT]
        exact hrhs_r ▸ hle
      omega
    · simp only [if_neg hrT]
      by_contra hne0
      have hmem : r ∈ F₀.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact hne0
      exact hrT (hdvd_F0_mem_T r (Nat.prime_of_mem_primeFactors hmem) hr2 hrq
        (Nat.dvd_of_mem_primeFactors hmem))
  set j : ℕ := k - vq
  have hT_id : q ^ j * F₀ = 2 ^ k₀ * q ^ k * ∏ p ∈ T, p := by
    rw [hF0_eq]
    have hk_eq : k = j + vq := by omega
    calc q ^ j * (2 ^ k₀ * q ^ vq * ∏ p ∈ T, p)
        = 2 ^ k₀ * (q ^ j * q ^ vq) * ∏ p ∈ T, p := by ring
      _ = 2 ^ k₀ * q ^ k * ∏ p ∈ T, p := by rw [← pow_add, ← hk_eq]
  have hT_closed : ∀ p ∈ T, (ordCompl[2] (1 + p)).primeFactors.erase q ⊆ T := by
    intro p hpT r hr
    have hr_union : r ∈ step T :=
      Finset.mem_union_right T (Finset.mem_biUnion.mpr ⟨p, hpT, hr⟩)
    change r ∈ Nat.iterate step n_fix P₀
    rw [← hT_fix]
    exact hr_union
  have hstrip_big : ∀ a ∈ A_sol, k₀ ≤ a →
      ∃ S' : Finset ℕ, 1 ≤ S'.card ∧ S'.card ≤ a + 1 - k₀ ∧
        (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T) ∧
        (∀ r ∈ T, ¬ r ∣ 2 ^ a + 1) ∧
        ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p ∧
        Squarefree (ordCompl[q] (2 ^ a + 1)) ∧
        (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p := by
    intro a ha_sol ha_ge
    obtain ⟨S, hS, heq⟩ := hsol_simp a ha_sol
    have hTS : T ⊆ S := hT_sub_all a S hS heq
    set S' := S \ T
    have hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T := fun p hp =>
      let ⟨h1, h2⟩ := Finset.mem_sdiff.mp hp
      let h := hS p h1
      ⟨h.1, h.2.1, h.2.2.1, h2⟩
    have hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p := by
      have hprod1 : ∏ p ∈ S, (1 + p) = (∏ p ∈ T, (1 + p)) * ∏ p ∈ S', (1 + p) := by
        rw [← Finset.prod_sdiff hTS, mul_comm]
      have hprod2 : ∏ p ∈ S, p = (∏ p ∈ T, p) * ∏ p ∈ S', p := by
        rw [← Finset.prod_sdiff hTS, mul_comm]
      have hpow2 : 2 ^ (a + 1) = 2 ^ k₀ * 2 ^ (a + 1 - k₀) := by rw [← pow_add]; congr 1; omega
      have hpowq : q ^ k = q ^ vq * q ^ j := by rw [← pow_add]; congr 1; omega
      have hcancel : (2 ^ k₀ * q ^ vq * ∏ p ∈ T, p) * ((2 ^ a + 1) * ∏ p ∈ S', (1 + p)) =
          (2 ^ k₀ * q ^ vq * ∏ p ∈ T, p) * (2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) := by
        calc (2 ^ k₀ * q ^ vq * ∏ p ∈ T, p) * ((2 ^ a + 1) * ∏ p ∈ S', (1 + p))
            = F₀ * ((2 ^ a + 1) * ∏ p ∈ S', (1 + p)) := by rw [← hF0_eq]
          _ = (2 ^ a + 1) * (1 + q ^ k) * ((∏ p ∈ T, (1 + p)) * ∏ p ∈ S', (1 + p)) := by dsimp only [F₀]; ring
          _ = (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (1 + p) := by rw [← hprod1]
          _ = 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p := heq
          _ = (2 ^ k₀ * 2 ^ (a + 1 - k₀)) * (q ^ vq * q ^ j) * ((∏ p ∈ T, p) * ∏ p ∈ S', p) := by
              rw [hpow2, hpowq, hprod2]
          _ = (2 ^ k₀ * q ^ vq * ∏ p ∈ T, p) * (2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) := by ring
      exact Nat.eq_of_mul_eq_mul_left (hF0_eq ▸ hF0_pos) hcancel
    have hS'_ne : 1 ≤ S'.card := by
      by_contra! h0
      have hsemp : S' = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hsemp, Finset.prod_empty, Finset.prod_empty, mul_one, mul_one] at hbal
      have h2even : 2 ∣ 2 ^ (a + 1 - k₀) * q ^ j :=
        dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
      have hodd : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero (by omega)).add_odd odd_one
      rw [hbal] at hodd
      obtain ⟨m, hm⟩ := hodd; obtain ⟨t, ht⟩ := h2even; omega
    have hS'_card : S'.card ≤ a + 1 - k₀ := by
      have h2S : 2 ^ S'.card ∣ ∏ p ∈ S', (1 + p) := by
        have : ∏ _p ∈ S', (2 : ℕ) ∣ ∏ p ∈ S', (1 + p) :=
          Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
            obtain ⟨m, hm⟩ := (hS' p hp).1.odd_of_ne_two (hS' p hp).2.1
            exact ⟨m + 1, by omega⟩
        simpa using this
      have h2rhs : 2 ^ S'.card ∣ 2 ^ (a + 1 - k₀) * (q ^ j * ∏ p ∈ S', p) := by
        rw [← mul_assoc, ← hbal]; exact dvd_mul_of_dvd_right h2S _
      have hodd_rhs : Odd (q ^ j * ∏ p ∈ S', p) :=
        (hq.odd_of_ne_two hq2).pow.mul
          (Finset.prod_induction _ (fun x => Odd x) (fun _ _ hx hy => hx.mul hy) odd_one
            fun p hp => (hS' p hp).1.odd_of_ne_two (hS' p hp).2.1)
      have hcop : Nat.Coprime (2 ^ S'.card) (q ^ j * ∏ p ∈ S', p) :=
        (Nat.coprime_two_left.mpr hodd_rhs).pow_left _
      exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right h2rhs)
    have hsq_S' : Squarefree (∏ p ∈ S', p) := squarefree_prod_primes fun p hp => (hS' p hp).1
    have hord_dvd_S' : ordCompl[q] (2 ^ a + 1) ∣ ∏ p ∈ S', p := by
      have h1 : ordCompl[q] (2 ^ a + 1) ∣ 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p := by
        rw [← hbal]; exact dvd_mul_of_dvd_left (Nat.ordCompl_dvd (2 ^ a + 1) q) _
      have hodd_ord : Odd (ordCompl[q] (2 ^ a + 1)) :=
        ((even_two.pow_of_ne_zero (by omega)).add_odd odd_one).of_dvd_nat (Nat.ordCompl_dvd _ q)
      have hcop2 : Nat.Coprime (ordCompl[q] (2 ^ a + 1)) (2 ^ (a + 1 - k₀)) :=
        (Nat.coprime_two_right.mpr hodd_ord).pow_right _
      have hcopq : Nat.Coprime (ordCompl[q] (2 ^ a + 1)) (q ^ j) :=
        ((hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq (by positivity))).symm).pow_right _
      exact (hcop2.mul_right hcopq).dvd_of_dvd_mul_left h1
    have hnot_T : ∀ r ∈ T, ¬ r ∣ 2 ^ a + 1 := by
      intro r hrT hrdvd
      have hrp := (hT_primes r hrT).1
      have hrq := (hT_primes r hrT).2.2
      have hcopq : Nat.Coprime r (q ^ (2 ^ a + 1).factorization q) :=
        (hrp.coprime_iff_not_dvd.mpr fun h => hrq ((hq.dvd_iff_eq hrp.ne_one).mp h).symm).pow_right _
      have hr_ord : r ∣ ordCompl[q] (2 ^ a + 1) := by
        rw [← Nat.ordProj_mul_ordCompl_eq_self (2 ^ a + 1) q] at hrdvd
        exact hcopq.dvd_of_dvd_mul_left hrdvd
      obtain ⟨p, hpS', hrp_dvd⟩ := (hrp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp (hr_ord.trans hord_dvd_S')
      have hreq : r = p := ((hS' p hpS').1.dvd_iff_eq hrp.ne_one).mp hrp_dvd |>.symm
      exact (hS' p hpS').2.2.2 (hreq ▸ hrT)
    exact ⟨S', hS'_ne, hS'_card, hS', hnot_T, hord_dvd_S', hsq_S'.squarefree_of_dvd hord_dvd_S', hbal⟩
  refine ⟨T, k₀, j, hT_nonempty, hT_primes, (Finset.erase_subset q P₀).trans hP0_sub_T, hT_closed,
    hk0_ge2, hT_id, hstrip_big, ?_⟩
  rintro ⟨a₁, ha₁_sol, ha₁_ge⟩
  obtain ⟨S₁, _, _, hS₁, _, _, _, hst₁⟩ := hstrip_big a₁ ha₁_sol ha₁_ge
  have hwindow : 2 ^ (k₀ - 1) < q ^ j := by
    have hprod_pos : 0 < ∏ p ∈ S₁, p := Finset.prod_pos fun p hp => (hS₁ p hp).1.pos
    have hprod_le : ∏ p ∈ S₁, p ≤ ∏ p ∈ S₁, (1 + p) := Finset.prod_le_prod' fun p _ => by omega
    have hineq : (2 ^ a₁ + 1) * ∏ p ∈ S₁, p ≤ (2 ^ (a₁ + 1 - k₀) * q ^ j) * ∏ p ∈ S₁, p := by
      rw [← hst₁]; exact Nat.mul_le_mul_left _ hprod_le
    have hle : 2 ^ a₁ + 1 ≤ 2 ^ (a₁ + 1 - k₀) * q ^ j := Nat.le_of_mul_le_mul_right hineq hprod_pos
    have h2split : 2 ^ a₁ = 2 ^ (a₁ + 1 - k₀) * 2 ^ (k₀ - 1) := by rw [← pow_add]; congr 1; omega
    have hlt : 2 ^ (a₁ + 1 - k₀) * 2 ^ (k₀ - 1) < 2 ^ (a₁ + 1 - k₀) * q ^ j := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hj1 : 1 ≤ j := by
    by_contra! hj0
    have hjeq : j = 0 := by omega
    rw [hjeq, pow_zero] at hwindow
    have : 2 ≤ 2 ^ (k₀ - 1) := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨hwindow, hj1⟩

/- ### Part B: Order parity, LTE, `D₀`, and refined `T`-forbidden Graham weight ceiling -/

private lemma two_ne_zero_zmod {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro h
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h)
  exact hq2 ((Nat.prime_two.dvd_iff_eq hq.ne_one).mp hdvd).symm

private lemma two_le_orderOf_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    2 ≤ orderOf (2 : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne0 : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod hq hq2
  have hpow : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hq1 : 0 < q - 1 := by have := hq.two_le; omega
  have hfin : IsOfFinOrder (2 : ZMod q) := isOfFinOrder_iff_pow_eq_one.mpr ⟨q - 1, hq1, hpow⟩
  have hpos : 0 < orderOf (2 : ZMod q) := hfin.orderOf_pos
  have hne1 : orderOf (2 : ZMod q) ≠ 1 := by
    intro h1
    have h21 : (2 : ZMod q) = 1 := by simpa [h1] using pow_orderOf_eq_one (2 : ZMod q)
    have hd : q ∣ 1 := by
      have : ((1 : ℕ) : ZMod q) = 0 := by
        calc ((1 : ℕ) : ZMod q) = 2 - 1 := by norm_num
          _ = 0 := sub_eq_zero.mpr h21
      exact (ZMod.natCast_eq_zero_iff 1 q).mp this
    exact hq.not_dvd_one hd
  omega

private lemma dvd_two_pow_add_one_iff_zmod {q a : ℕ} :
    q ∣ 2 ^ a + 1 ↔ (2 : ZMod q) ^ a = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]; push_cast
  exact ⟨fun h => eq_neg_of_add_eq_zero_left h, fun h => by rw [h, neg_add_cancel]⟩

private lemma orderOf_dvd_two_mul_and_not_dvd {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 2 ^ a + 1) :
    orderOf (2 : ZMod q) ∣ 2 * a ∧ ¬ orderOf (2 : ZMod q) ∣ a := by
  have hza : (2 : ZMod q) ^ a = -1 := dvd_two_pow_add_one_iff_zmod.mp hd
  refine ⟨?_, ?_⟩
  · apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hza]; norm_num
  · intro hdvd
    have h1 : (2 : ZMod q) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd
    have h20 : (2 : ZMod q) = 0 := by
      calc (2 : ZMod q) = 1 + 1 := by norm_num
        _ = 1 + (-1) := by nth_rw 2 [h1.symm.trans hza]
        _ = 0 := add_neg_cancel 1
    exact two_ne_zero_zmod hq hq2 h20

private lemma not_dvd_two_pow_add_one_of_odd_orderOf {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hodd : Odd (orderOf (2 : ZMod q))) : ¬ q ∣ 2 ^ a + 1 := by
  intro hd
  obtain ⟨h2a, hna⟩ := orderOf_dvd_two_mul_and_not_dvd hq hq2 hd
  exact hna ((Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left h2a)

private lemma dvd_two_pow_half_orderOf_add_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (heven : Even (orderOf (2 : ZMod q))) :
    q ∣ 2 ^ (orderOf (2 : ZMod q) / 2) + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  set d := orderOf (2 : ZMod q) / 2
  have ho2 : 2 ≤ orderOf (2 : ZMod q) := two_le_orderOf_two hq hq2
  have hd2 : 2 * d = orderOf (2 : ZMod q) := by obtain ⟨r, hr⟩ := heven; omega
  have hsq : ((2 : ZMod q) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, hd2]; exact pow_orderOf_eq_one (2 : ZMod q)
  rcases sq_eq_one_iff.mp hsq with h1 | hneg
  · have hle : orderOf (2 : ZMod q) ≤ d := Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one h1)
    omega
  · exact dvd_two_pow_add_one_iff_zmod.mpr hneg

private lemma odd_pow_add_one_factor {x n : ℕ} (hn : Odd n) :
    ∃ Q : ℕ, (x + 1) * Q = x ^ n + 1 ∧ (Q : ℤ) = ∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i := by
  let QZ : ℤ := ∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i
  have hgeom : QZ * (-(x : ℤ) - 1) = (-(x : ℤ)) ^ n - 1 := geom_sum_mul (-(x : ℤ)) n
  rw [hn.neg_pow] at hgeom
  have hmulZ : ((x : ℤ) + 1) * QZ = (x : ℤ) ^ n + 1 := by linarith
  have hQZ_nonneg : 0 ≤ QZ := by
    have hx1 : (0 : ℤ) < (x : ℤ) + 1 := by positivity
    have hxn : (0 : ℤ) < (x : ℤ) ^ n + 1 := by positivity
    nlinarith
  refine ⟨QZ.toNat, ?_, Int.toNat_of_nonneg hQZ_nonneg⟩
  have hcast : (QZ.toNat : ℤ) = QZ := Int.toNat_of_nonneg hQZ_nonneg
  have heqZ : (((x + 1) * QZ.toNat : ℕ) : ℤ) = ((x ^ n + 1 : ℕ) : ℤ) := by
    push_cast; rw [hcast]; exact hmulZ
  exact Int.ofNat.inj heqZ

private lemma dvd_two_pow_add_one_iff_exists_odd_mul {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (heven : Even (orderOf (2 : ZMod q))) :
    q ∣ 2 ^ a + 1 ↔ ∃ m : ℕ, Odd m ∧ a = (orderOf (2 : ZMod q) / 2) * m := by
  set d := orderOf (2 : ZMod q) / 2
  have hd2 : 2 * d = orderOf (2 : ZMod q) := by obtain ⟨r, hr⟩ := heven; omega
  constructor
  · intro hdvd
    obtain ⟨h2a, hna⟩ := orderOf_dvd_two_mul_and_not_dvd hq hq2 hdvd
    rw [← hd2] at h2a hna
    have hda : d ∣ a := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h2a
    obtain ⟨m, rfl⟩ := hda
    refine ⟨m, ?_, rfl⟩
    rcases Nat.even_or_odd m with ⟨t, ht⟩ | hodd
    · exfalso; exact hna ⟨t, by rw [ht]; ring⟩
    · exact hodd
  · rintro ⟨m, hm, rfl⟩
    have hzd : (2 : ZMod q) ^ d = -1 :=
      dvd_two_pow_add_one_iff_zmod.mp (dvd_two_pow_half_orderOf_add_one hq hq2 heven)
    apply dvd_two_pow_add_one_iff_zmod.mpr
    rw [pow_mul, hzd, hm.neg_one_pow]

private lemma ordCompl_dvd_of_odd_mul {q d m : ℕ} (hq : q.Prime) (hm : Odd m) :
    ordCompl[q] (2 ^ d + 1) ∣ ordCompl[q] (2 ^ (d * m) + 1) := by
  obtain ⟨Q, hQmul, _⟩ := odd_pow_add_one_factor (x := 2 ^ d) hm
  have hdvd : 2 ^ d + 1 ∣ 2 ^ (d * m) + 1 := ⟨Q, by rw [pow_mul, hQmul]⟩
  have h1 : ordCompl[q] (2 ^ d + 1) ∣
      q ^ (2 ^ (d * m) + 1).factorization q * ordCompl[q] (2 ^ (d * m) + 1) := by
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact (Nat.ordCompl_dvd (2 ^ d + 1) q).trans hdvd
  have hcop : Nat.Coprime (ordCompl[q] (2 ^ d + 1)) (q ^ (2 ^ (d * m) + 1).factorization q) :=
    ((hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq (by positivity))).symm).pow_right _
  exact hcop.dvd_of_dvd_mul_left h1

private lemma lte_coprime_odd {q x n : ℕ} (hx : q ∣ x + 1) (hn : Odd n) (hnd : ¬ q ∣ n) :
    (x ^ n + 1).factorization q = (x + 1).factorization q := by
  obtain ⟨Q, hQmul, hQZ⟩ := odd_pow_add_one_factor (x := x) hn
  have hQpos : 0 < Q := by
    by_contra! h0; have : Q = 0 := by omega
    rw [this, mul_zero] at hQmul; omega
  have hxz : (x : ZMod q) = -1 := by
    have h0 : ((x + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (x + 1) q).mpr hx
    push_cast at h0; exact eq_neg_of_add_eq_zero_left h0
  have hQzmod : (Q : ZMod q) = (n : ZMod q) := by
    have hz1 : ((Q : ℤ) : ZMod q) = ∑ i ∈ Finset.range n, (-(x : ℤ) : ZMod q) ^ i := by
      rw [hQZ]; push_cast; rfl
    have hnegx : (-(x : ℤ) : ZMod q) = 1 := by
      have : (x : ZMod q) = -1 := hxz
      calc (-(x : ℤ) : ZMod q) = -((x : ℕ) : ZMod q) := by push_cast; rfl
        _ = -(-1 : ZMod q) := by rw [this]
        _ = 1 := neg_neg 1
    simp only [hnegx, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hz1
    simpa using hz1
  have hndQ : ¬ q ∣ Q := by
    intro hqQ
    have h0 : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff Q q).mpr hqQ
    rw [hQzmod] at h0
    exact hnd ((ZMod.natCast_eq_zero_iff n q).mp h0)
  have heq : x ^ n + 1 = (x + 1) * Q := hQmul.symm
  rw [heq, Nat.factorization_mul (by positivity) hQpos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hndQ, add_zero]

private lemma lte_ge_of_odd_mul {q d m : ℕ} (_hq : q.Prime) (hm : Odd m) :
    (2 ^ d + 1).factorization q ≤ (2 ^ (d * m) + 1).factorization q := by
  obtain ⟨Q, hQmul, _⟩ := odd_pow_add_one_factor (x := 2 ^ d) hm
  have hdvd : 2 ^ d + 1 ∣ 2 ^ (d * m) + 1 := ⟨Q, by rw [pow_mul, hQmul]⟩
  exact (Nat.factorization_le_iff_dvd (by positivity) (by positivity)).mpr hdvd q

private lemma not_sq_dvd_lhs {q k₀ j a c : ℕ} {S' : Finset ℕ} (hq : q.Prime)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcq : c ≠ q) :
    ¬ c * c ∣ (2 ^ a + 1) * ∏ p ∈ S', (1 + p) := by
  intro hd
  have hcS : c ∈ S' := mem_S'_of_dvd hq hS' hbal hc hc2 hcq ((dvd_mul_right c c).trans hd)
  rw [hbal, ← Finset.mul_prod_erase S' (fun p => p) hcS, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S'.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases hc.dvd_mul.mp h1 with h2q | hprod
  · rcases hc.dvd_mul.mp h2q with h2 | hqpow
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)) hc2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc hq).mp (hc.dvd_of_dvd_pow hqpow)) hcq
  · obtain ⟨p, hpS, hcp⟩ := (hc.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hprod
    have heq := (Nat.prime_dvd_prime_iff_eq hc (hS' p (Finset.mem_of_mem_erase hpS)).1).mp hcp
    exact (Finset.ne_of_mem_erase hpS) heq.symm

private lemma shift_dvd_inj {q k₀ j a c p p' : ℕ} {S' : Finset ℕ} (hq : q.Prime)
    (hS' : ∀ x ∈ S', x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (∏ x ∈ S', (1 + x)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ x ∈ S', x)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcq : c ≠ q)
    (hp : p ∈ S') (hp' : p' ∈ S') (hd : c ∣ 1 + p) (hd' : c ∣ 1 + p') : p = p' := by
  by_contra hne
  apply not_sq_dvd_lhs hq hS' hbal hc hc2 hcq
  have hsub : ({p, p'} : Finset ℕ) ⊆ S' := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rw [Finset.mem_singleton.mp hx]; exact hp'
  have h1 : (1 + p) * (1 + p') ∣ ∏ x ∈ S', (1 + x) := by
    have := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x) hsub
    rwa [Finset.prod_pair hne] at this
  exact dvd_mul_of_dvd_right ((mul_dvd_mul hd hd').trans h1) _

private lemma factorization_q_balance {q k₀ j a : ℕ} {S' : Finset ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    (2 ^ a + 1).factorization q + ∑ p ∈ S', (1 + p).factorization q = j := by
  have h1p_ne : ∀ p ∈ S', 1 + p ≠ 0 := fun _ _ => by omega
  have hp_ne : ∀ p ∈ S', p ≠ 0 := fun p hp => (hS' p hp).1.ne_zero
  have hprod1_ne : ∏ p ∈ S', (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr h1p_ne
  have hprod_ne : ∏ p ∈ S', p ≠ 0 := Finset.prod_ne_zero_iff.mpr hp_ne
  have hfac := congrArg (fun n : ℕ => n.factorization q) hbal
  try dsimp only at hfac
  rw [Nat.factorization_mul (by positivity) hprod1_ne, Finsupp.add_apply,
    Nat.factorization_prod h1p_ne, Finsupp.finsetSum_apply] at hfac
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero j hq.ne_zero)) hprod_ne,
    Nat.factorization_mul (by positivity) (pow_ne_zero j hq.ne_zero),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, hq.factorization_pow,
    Finsupp.single_eq_of_ne hq2, Finsupp.single_eq_same,
    factorization_prod_primes (fun p hp => (hS' p hp).1) q] at hfac
  have hqnS : q ∉ S' := fun h => (hS' q h).2.2 rfl
  simpa [hqnS] using hfac

private lemma rat_balance_eq {q k₀ j a : ℕ} {S' : Finset ℕ} (ha : k₀ ≤ a) (hk₀ : 2 ≤ k₀)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    (1 + 1 / (2 : ℚ) ^ a) * ∏ p ∈ S', (1 + 1 / (p : ℚ)) = (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) := by
  have hpos : ∀ p ∈ S', (0 : ℚ) < (p : ℚ) := fun p hp => by exact_mod_cast (hS' p hp).1.pos
  have hprod_pos : (0 : ℚ) < ∏ p ∈ S', (p : ℚ) := Finset.prod_pos hpos
  have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ (k₀ - 1) := by positivity
  have h2split : (2 : ℚ) ^ a = (2 : ℚ) ^ (a + 1 - k₀) * (2 : ℚ) ^ (k₀ - 1) := by
    rw [← pow_add]; congr 1; omega
  have hcast : ((2 : ℚ) ^ a + 1) * ∏ p ∈ S', (1 + (p : ℚ)) =
      (2 : ℚ) ^ (a + 1 - k₀) * (q : ℚ) ^ j * ∏ p ∈ S', (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hbal; push_cast at h; exact h
  have hprod_eq : ∏ p ∈ S', (1 + 1 / (p : ℚ)) =
      (∏ p ∈ S', (1 + (p : ℚ))) / ∏ p ∈ S', (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := (hpos p hp).ne'
    field_simp; ring
  rw [hprod_eq]
  have h1 : (1 + 1 / (2 : ℚ) ^ a) = ((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a := by field_simp
  rw [h1, div_mul_div_comm, div_eq_div_iff (mul_pos h2a_pos hprod_pos).ne' h2k_pos.ne']
  calc
    ((2 : ℚ) ^ a + 1) * (∏ p ∈ S', (1 + (p : ℚ))) * (2 : ℚ) ^ (k₀ - 1)
        = (2 : ℚ) ^ (a + 1 - k₀) * (q : ℚ) ^ j * (∏ p ∈ S', (p : ℚ)) * (2 : ℚ) ^ (k₀ - 1) := by rw [hcast]
    _ = (q : ℚ) ^ j * (((2 : ℚ) ^ (a + 1 - k₀) * (2 : ℚ) ^ (k₀ - 1)) * ∏ p ∈ S', (p : ℚ)) := by ring
    _ = (q : ℚ) ^ j * ((2 : ℚ) ^ a * ∏ p ∈ S', (p : ℚ)) := by rw [← h2split]

private lemma B_ge_one {x : ℕ} (hx : 2 ≤ x) : (1 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  rw [le_div_iff₀ (by linarith)]; linarith

private lemma prod_split_bound_le {P S₀ : Finset ℕ} {Mcap J : ℕ}
    (hJ : S₀.card ≤ J) (hP_card : P.card ≤ J)
    (hS0_le : ∀ s ∈ S₀, 2 ≤ s ∧ s ≤ Mcap)
    (hM : 2 ≤ Mcap)
    (hC : ∀ p ∈ P, p ∉ S₀ → Mcap ≤ p)
    (hP2 : ∀ p ∈ P, 2 ≤ p) :
    ∏ p ∈ P, (((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (∏ s ∈ S₀, (((s : ℚ) + 1) / ((s : ℚ) - 1))) *
        ((((Mcap : ℚ) + 1) / ((Mcap : ℚ) - 1)) ^ (J - S₀.card)) := by
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hB0 : ∀ x, 2 ≤ x → 0 ≤ B x := fun x hx => by linarith [B_ge_one hx]
  have hBM1 : 1 ≤ B Mcap := B_ge_one hM
  have hBM0 : 0 ≤ B Mcap := by linarith
  let A := P.filter (fun p => p ∈ S₀)
  let C := P.filter (fun p => ¬ p ∈ S₀)
  have hsplitP : ∏ p ∈ P, B p = (∏ a ∈ A, B a) * (∏ c ∈ C, B c) :=
    (Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ S₀) B).symm
  have hAS0 : A ⊆ S₀ := fun x hx => (Finset.mem_filter.mp hx).2
  have hsplitS0 : ∏ s ∈ S₀, B s = (∏ a ∈ A, B a) * (∏ s ∈ S₀ \ A, B s) := by
    rw [← Finset.prod_sdiff hAS0, mul_comm]
  have hcardP : A.card + C.card = P.card := by
    have hdisj : Disjoint A C := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    have hun : A ∪ C = P := by
      ext x; simp only [A, C, Finset.mem_union, Finset.mem_filter]; tauto
    rw [← hun, Finset.card_union_of_disjoint hdisj]
  have hcardS0 : (S₀ \ A).card + A.card = S₀.card := Finset.card_sdiff_add_card_eq_card hAS0
  have hC_card_le : C.card ≤ (S₀ \ A).card + (J - S₀.card) := by omega
  have hC_le : ∏ c ∈ C, B c ≤ B Mcap ^ C.card := by
    calc ∏ c ∈ C, B c
        ≤ ∏ _c ∈ C, B Mcap := by
          refine Finset.prod_le_prod (fun c hc => hB0 c (hP2 c (Finset.mem_filter.mp hc).1)) fun c hc => ?_
          have hcP := Finset.mem_filter.mp hc
          exact B_anti hM (hC c hcP.1 hcP.2)
      _ = B Mcap ^ C.card := Finset.prod_const _
  have hpow_le : B Mcap ^ C.card ≤ B Mcap ^ ((S₀ \ A).card + (J - S₀.card)) :=
    pow_le_pow_right₀ hBM1 hC_card_le
  have hS0A_le : B Mcap ^ (S₀ \ A).card ≤ ∏ s ∈ S₀ \ A, B s := by
    calc B Mcap ^ (S₀ \ A).card
        = ∏ _s ∈ S₀ \ A, B Mcap := (Finset.prod_const _).symm
      _ ≤ ∏ s ∈ S₀ \ A, B s := by
          refine Finset.prod_le_prod (fun _ _ => hBM0) fun s hs => ?_
          have hs0 := hS0_le s (Finset.mem_sdiff.mp hs).1
          exact B_anti hs0.1 hs0.2
  have hA0 : 0 ≤ ∏ a ∈ A, B a := Finset.prod_nonneg fun a ha => hB0 a (hP2 a (Finset.mem_filter.mp ha).1)
  have hBMJ0 : 0 ≤ B Mcap ^ (J - S₀.card) := pow_nonneg hBM0 _
  rw [hsplitP, hsplitS0]
  calc (∏ a ∈ A, B a) * (∏ c ∈ C, B c)
      ≤ (∏ a ∈ A, B a) * B Mcap ^ ((S₀ \ A).card + (J - S₀.card)) :=
        mul_le_mul_of_nonneg_left (hC_le.trans hpow_le) hA0
    _ = (∏ a ∈ A, B a) * (B Mcap ^ (S₀ \ A).card * B Mcap ^ (J - S₀.card)) := by rw [pow_add]
    _ ≤ (∏ a ∈ A, B a) * ((∏ s ∈ S₀ \ A, B s) * B Mcap ^ (J - S₀.card)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS0A_le hBMJ0) hA0
    _ = (∏ a ∈ A, B a) * (∏ s ∈ S₀ \ A, B s) * B Mcap ^ (J - S₀.card) := by ring

private lemma prod_mersenne_leaves_T_le {forb : Finset ℕ} {M_min : ℕ} (_hM3 : 3 ≤ M_min)
    {L₀ : Finset ℕ} (hL₀ : ∀ l ∈ L₀, l.Prime ∧ M_min ≤ l ∧ l ∉ forb ∧ ∃ e, l + 1 = 2 ^ e) :
    ∏ l ∈ L₀, (((l : ℚ) + 1) / ((l : ℚ) - 1)) ≤
      ((((max 8191 M_min : ℕ) : ℚ) + 1) / (((max 8191 M_min : ℕ) : ℚ) - 3)) *
        (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => M_min ≤ m ∧ m ∉ forb),
          (((m : ℚ) + 1) / ((m : ℚ) - 1))) := by
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hB0 : ∀ l ∈ L₀, 0 ≤ B l := fun l hl => by linarith [B_ge_one (hL₀ l hl).1.two_le]
  have hsplit := Finset.prod_filter_mul_prod_filter_not L₀ (fun l => l < 8191) B
  set a_m := max 8191 M_min
  have htail : ∏ l ∈ L₀.filter (fun l => ¬ l < 8191), B l ≤ ((a_m : ℚ) + 1) / ((a_m : ℚ) - 3) := by
    exact tail_bound _ (L₀.filter (fun l => ¬ l < 8191)) a_m rfl (by omega)
      (fun l hl => by
        obtain ⟨hl0, hge⟩ := Finset.mem_filter.mp hl
        have := (hL₀ l hl0).2.1
        omega)
      (fun l hl l' hl' hlt => by
        obtain ⟨e, he⟩ := (hL₀ l (Finset.mem_filter.mp hl).1).2.2.2
        obtain ⟨e', he'⟩ := (hL₀ l' (Finset.mem_filter.mp hl').1).2.2.2
        have hee : e < e' := by
          by_contra hcon
          have : 2 ^ e' ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (e + 1) ≤ 2 ^ e' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
  have hsub : L₀.filter (fun l => l < 8191) ⊆
      ({3, 7, 31, 127} : Finset ℕ).filter (fun m => M_min ≤ m ∧ m ∉ forb) := by
    intro l hl
    obtain ⟨hl0, hlt⟩ := Finset.mem_filter.mp hl
    obtain ⟨hlp, hMl, hnf, e, he⟩ := hL₀ l hl0
    refine Finset.mem_filter.mpr ⟨?_, hMl, hnf⟩
    simpa [Finset.mem_insert, Finset.mem_singleton] using mersenne_small hlp he hlt
  have hsmall : ∏ l ∈ L₀.filter (fun l => l < 8191), B l ≤
      ∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => M_min ≤ m ∧ m ∉ forb), B m :=
    Finset.prod_le_prod_of_subset_of_one_le (f := B) hsub
      (fun i hi => hB0 i (Finset.mem_filter.mp hi).1)
      (fun i hi _ => B_ge_one (by
        have hi0 := (Finset.mem_filter.mp hi).1
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi0
        rcases hi0 with rfl | rfl | rfl | rfl <;> omega))
  have htail0 : 0 ≤ ∏ l ∈ L₀.filter (fun l => ¬ l < 8191), B l :=
    Finset.prod_nonneg fun l hl => hB0 l (Finset.mem_filter.mp hl).1
  have hsmall0 : 0 ≤ ∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => M_min ≤ m ∧ m ∉ forb), B m :=
    Finset.prod_nonneg fun i hi => le_trans (by positivity) (B_ge_one (by
      have hi0 := (Finset.mem_filter.mp hi).1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi0
      rcases hi0 with rfl | rfl | rfl | rfl <;> omega))
  rw [← hsplit, mul_comm (((a_m : ℚ) + 1) / ((a_m : ℚ) - 3))]
  exact mul_le_mul hsmall htail htail0 hsmall0

private lemma prod_q_leaves_base_le {q jrem : ℕ} {Lq : Finset ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hLq : ∀ l ∈ Lq, l.Prime ∧ l ≠ 2 ∧ l ≠ q ∧ q ∣ l + 1 ∧ ∃ e, l + 1 = 2 ^ e * q ^ ((l + 1).factorization q))
    (hsum : ∑ l ∈ Lq, (l + 1).factorization q ≤ jrem) :
    ∏ l ∈ Lq, (((l : ℚ) + 1) / ((l : ℚ) - 1)) ≤
      min (((q : ℚ) / ((q : ℚ) - 1)) ^ jrem)
        (∏ t ∈ Finset.Icc 1 jrem, ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hq' : (3 : ℚ) ≤ q := by exact_mod_cast hq3
  have hB0 : ∀ l ∈ Lq, 0 ≤ B l := fun l hl => by linarith [B_ge_one (hLq l hl).1.two_le]
  refine le_min ?_ ?_
  · have hbound : ∀ l ∈ Lq, B l ≤ (q : ℚ) / ((q : ℚ) - 1) := by
      intro l hl
      have hl2 : l ≠ 2 := (hLq l hl).2.1
      have h2q : 2 * q ≤ l + 1 := two_mul_le hq hq2 (hLq l hl).1 hl2 (hLq l hl).2.2.2.1
      have hba : B l ≤ B (2 * q - 1) := B_anti (by omega) (by omega)
      have heq : B (2 * q - 1) = (q : ℚ) / ((q : ℚ) - 1) := by
        dsimp only [B]
        have hcast : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [hcast, div_eq_div_iff (by linarith) (by linarith)]; ring
      exact heq ▸ hba
    have hcard_le : Lq.card ≤ jrem := by
      have h1 : Lq.card = ∑ _l ∈ Lq, (1 : ℕ) := by simp
      have h2 : ∑ _l ∈ Lq, (1 : ℕ) ≤ ∑ l ∈ Lq, (l + 1).factorization q :=
        Finset.sum_le_sum fun l hl => (hq.dvd_iff_one_le_factorization (by omega)).mp (hLq l hl).2.2.2.1
      omega
    have hbase_ge1 : (1 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
    calc ∏ l ∈ Lq, B l ≤ ∏ _l ∈ Lq, ((q : ℚ) / ((q : ℚ) - 1)) := Finset.prod_le_prod hB0 hbound
      _ = ((q : ℚ) / ((q : ℚ) - 1)) ^ Lq.card := Finset.prod_const _
      _ ≤ ((q : ℚ) / ((q : ℚ) - 1)) ^ jrem := pow_le_pow_right₀ hbase_ge1 hcard_le
  · have hmaps : ∀ l ∈ Lq, (l + 1).factorization q ∈ Finset.Icc 1 jrem := fun l hl =>
      Finset.mem_Icc.mpr ⟨(hq.dvd_iff_one_le_factorization (by omega)).mp (hLq l hl).2.2.2.1,
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl).trans hsum⟩
    rw [← Finset.prod_fiberwise_of_maps_to hmaps B]
    refine Finset.prod_le_prod
      (fun t _ => Finset.prod_nonneg fun l hl => hB0 l (Finset.mem_filter.mp hl).1)
      fun t ht => ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hqt3 : 3 ≤ q ^ t := calc
      3 ≤ q := hq3
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ t := Nat.pow_le_pow_right (by omega) ht1
    have htb := tail_bound _ (Lq.filter (fun l => (l + 1).factorization q = t))
      (2 * q ^ t - 1) rfl (by omega)
      (fun l hl => by
        obtain ⟨hlL, hteq⟩ := Finset.mem_filter.mp hl
        obtain ⟨e, he⟩ := (hLq l hlL).2.2.2.2
        rw [hteq] at he
        have hl2 : l ≠ 2 := (hLq l hlL).2.1
        have he1 : 1 ≤ e := by
          by_contra! he0
          have h0 : e = 0 := by omega
          rw [h0, pow_zero, one_mul] at he
          have hodd_qt : Odd (q ^ t) := (hq.odd_of_ne_two hq2).pow
          have hev_l1 : Even (l + 1) := ((hLq l hlL).1.odd_of_ne_two hl2).add_one
          rw [he] at hev_l1
          obtain ⟨u, hu⟩ := hodd_qt; obtain ⟨v, hv⟩ := hev_l1; omega
        have h2e : 2 ≤ 2 ^ e := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) he1
        have hmul : 2 * q ^ t ≤ 2 ^ e * q ^ t := Nat.mul_le_mul_right (q ^ t) h2e
        omega)
      (fun l hl l' hl' hlt => by
        obtain ⟨hlL, hteq⟩ := Finset.mem_filter.mp hl
        obtain ⟨hlL', hteq'⟩ := Finset.mem_filter.mp hl'
        obtain ⟨e, he⟩ := (hLq l hlL).2.2.2.2
        obtain ⟨e', he'⟩ := (hLq l' hlL').2.2.2.2
        rw [hteq] at he; rw [hteq'] at he'
        have hee : e < e' := by
          by_contra hcon
          have hpow : 2 ^ e' ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
          have hmul : 2 ^ e' * q ^ t ≤ 2 ^ e * q ^ t := Nat.mul_le_mul_right (q ^ t) hpow
          omega
        have hpow : 2 ^ (e + 1) ≤ 2 ^ e' := Nat.pow_le_pow_right (by decide) (by omega)
        have hmul : 2 ^ (e + 1) * q ^ t ≤ 2 ^ e' * q ^ t := Nat.mul_le_mul_right (q ^ t) hpow
        have hmul2 : 2 * (2 ^ e * q ^ t) ≤ 2 ^ e' * q ^ t := le_trans (le_of_eq (by ring)) hmul
        omega)
    have heq : (((2 * q ^ t - 1 : ℕ) : ℚ) + 1) / (((2 * q ^ t - 1 : ℕ) : ℚ) - 3) =
        (q : ℚ) ^ t / ((q : ℚ) ^ t - 2) := by
      have hcast : ((2 * q ^ t - 1 : ℕ) : ℚ) = 2 * (q : ℚ) ^ t - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hqt' : (3 : ℚ) ≤ (q : ℚ) ^ t := by exact_mod_cast hqt3
      rw [hcast, div_eq_div_iff (by linarith) (by linarith)]; ring
    exact heq ▸ htb

private lemma prod_q_leaves_alg_le {q jrem : ℕ} {Lq : Finset ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hLq : ∀ l ∈ Lq, l.Prime ∧ l ≠ 2 ∧ l ≠ q ∧ q ∣ l + 1 ∧ ∃ e, l + 1 = 2 ^ e * q ^ ((l + 1).factorization q))
    (hsum : ∑ l ∈ Lq, (l + 1).factorization q ≤ jrem) :
    ∏ l ∈ Lq, (((l : ℚ) + 1) / ((l : ℚ) - 1)) ≤
      min (((q : ℚ) / ((q : ℚ) - 1)) ^ jrem)
        (if q % 3 = 2 ∧ 5 ≤ q then (((2 * (q : ℚ)) / (2 * (q : ℚ) - 1)) ^ jrem)
         else if q % 3 = 1 ∧ 7 ≤ q ∧ 2 ≤ jrem then
           ((q : ℚ) / ((q : ℚ) - 1)) * ((4 * (q : ℚ)) / (4 * (q : ℚ) - 1)) *
             ((((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) + 1) /
               (((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) - 1)) ^ (jrem - 2)
         else ∏ t ∈ Finset.Icc 1 jrem, ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by
  have hbase := prod_q_leaves_base_le hq hq2 hLq hsum
  have h1st := hbase.trans (min_le_left _ _)
  have h2nd := hbase.trans (min_le_right _ _)
  refine le_min h1st ?_
  have hcard_le : Lq.card ≤ jrem := by
    have h1 : Lq.card = ∑ _l ∈ Lq, (1 : ℕ) := by simp
    have h2 : ∑ _l ∈ Lq, (1 : ℕ) ≤ ∑ l ∈ Lq, (l + 1).factorization q :=
      Finset.sum_le_sum fun l hl => (hq.dvd_iff_one_le_factorization (by omega)).mp (hLq l hl).2.2.2.1
    omega
  split_ifs with hmod2 hmod1
  · obtain ⟨hmod, hq5⟩ := hmod2
    let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hB0 : ∀ l ∈ Lq, 0 ≤ B l := fun l hl => by linarith [B_ge_one (hLq l hl).1.two_le]
    have hbound : ∀ l ∈ Lq, 4 * q - 1 ≤ l := by
      intro l hl
      obtain ⟨hlp, hl2, _, _, e, he⟩ := hLq l hl
      set t := (l + 1).factorization q
      have ht1 : 1 ≤ t := (hq.dvd_iff_one_le_factorization (by omega)).mp (hLq l hl).2.2.2.1
      have he1 : 1 ≤ e := by
        by_contra! he0
        have : e = 0 := by omega
        rw [this, pow_zero, one_mul] at he
        have hodd_qt : Odd (q ^ t) := (hq.odd_of_ne_two hq2).pow
        have hev : Even (l + 1) := (hlp.odd_of_ne_two hl2).add_one
        rw [he] at hev; obtain ⟨u, _⟩ := hodd_qt; obtain ⟨v, _⟩ := hev; omega
      rcases (show t = 1 ∨ 2 ≤ t by omega) with ht1_eq | ht2
      · rcases (show e = 1 ∨ 2 ≤ e by omega) with rfl | he2
        · rw [ht1_eq, pow_one, pow_one] at he
          have hlmod : l % 3 = 0 := by omega
          have h3dvd : 3 ∣ l := Nat.dvd_of_mod_eq_zero hlmod
          have hl_gt : 3 < l := by omega
          have := (hlp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h3dvd
          omega
        · rw [ht1_eq, pow_one] at he
          have h4 : 4 ≤ 2 ^ e := (by decide : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by decide) he2
          have hmul : 4 * q ≤ 2 ^ e * q := by simpa using Nat.mul_le_mul_right q h4
          omega
      · have hq2le : q ^ 2 ≤ q ^ t := Nat.pow_le_pow_right hq.one_lt.le ht2
        have h2e : 2 ≤ 2 ^ e := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) he1
        have hmul : 2 * q ^ 2 ≤ 2 ^ e * q ^ t := Nat.mul_le_mul h2e hq2le
        have h5q : 5 * q ≤ q * q := Nat.mul_le_mul_right q hq5
        have hqq : q ^ 2 = q * q := sq q
        omega
    have hbase_ge1 : (1 : ℚ) ≤ (2 * (q : ℚ)) / (2 * (q : ℚ) - 1) := by
      have : (5 : ℚ) ≤ q := by exact_mod_cast hq5
      rw [le_div_iff₀ (by linarith)]; linarith
    have heq4 : B (4 * q - 1) = (2 * (q : ℚ)) / (2 * (q : ℚ) - 1) := by
      dsimp only [B]
      have hq' : (5 : ℚ) ≤ q := by exact_mod_cast hq5
      have hcast : ((4 * q - 1 : ℕ) : ℚ) = 4 * (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast, div_eq_div_iff (by linarith) (by linarith)]; ring
    calc ∏ l ∈ Lq, B l
        ≤ ∏ _l ∈ Lq, B (4 * q - 1) := Finset.prod_le_prod hB0 fun l hl => B_anti (by omega) (hbound l hl)
      _ = B (4 * q - 1) ^ Lq.card := Finset.prod_const _
      _ ≤ B (4 * q - 1) ^ jrem := pow_le_pow_right₀ (heq4 ▸ hbase_ge1) hcard_le
      _ = ((2 * (q : ℚ)) / (2 * (q : ℚ) - 1)) ^ jrem := by rw [heq4]
  · obtain ⟨hmod, hq7, hj2⟩ := hmod1
    let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
    let M := min (32 * q - 1) (2 * q ^ 2 - 1)
    let S₀ : Finset ℕ := {2 * q - 1, 8 * q - 1}
    have hne_pair : 2 * q - 1 ≠ 8 * q - 1 := by omega
    have hS0_card : S₀.card = 2 := Finset.card_pair hne_pair
    have hq_sq : 7 * q ≤ q * q := Nat.mul_le_mul_right q hq7
    have hM2 : 2 ≤ M := by
      have : q ^ 2 = q * q := sq q
      omega
    have hS0_le : ∀ s ∈ S₀, 2 ≤ s ∧ s ≤ M := by
      intro s hs
      have hqq : q ^ 2 = q * q := sq q
      simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl <;> omega
    have hC : ∀ l ∈ Lq, l ∉ S₀ → M ≤ l := by
      intro l hl hnS
      obtain ⟨hlp, hl2, _, _, e, he⟩ := hLq l hl
      set t := (l + 1).factorization q
      have ht1 : 1 ≤ t := (hq.dvd_iff_one_le_factorization (by omega)).mp (hLq l hl).2.2.2.1
      have he1 : 1 ≤ e := by
        by_contra! he0
        have : e = 0 := by omega
        rw [this, pow_zero, one_mul] at he
        have hodd_qt : Odd (q ^ t) := (hq.odd_of_ne_two hq2).pow
        have hev : Even (l + 1) := (hlp.odd_of_ne_two hl2).add_one
        rw [he] at hev; obtain ⟨u, _⟩ := hodd_qt; obtain ⟨v, _⟩ := hev; omega
      rcases (show t = 1 ∨ 2 ≤ t by omega) with ht1_eq | ht2
      · rw [ht1_eq, pow_one] at he
        have hl_ge13 : 13 ≤ l := by
          have h2q : 2 * q ≤ 2 ^ e * q := Nat.mul_le_mul_right q ((by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) he1)
          omega
        have he_odd : Odd e := by
          by_contra he_not_odd
          obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp he_not_odd
          have he2m : 2 ^ e % 3 = 1 := by
            rw [hm, ← two_mul, pow_mul]
            have h4m : ∀ u, (2 ^ 2) ^ u % 3 = 1 := fun u => by
              induction u with
              | zero => simp
              | succ u ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
            exact h4m m
          have hlmod : l % 3 = 0 := by
            have hmm := Nat.mul_mod (2 ^ e) q 3
            rw [he2m, hmod] at hmm
            omega
          have h3l : 3 ∣ l := Nat.dvd_of_mod_eq_zero hlmod
          have := (hlp.dvd_iff_eq (by decide : 3 ≠ 1)).mp h3l
          omega
        have he_cases : e = 1 ∨ e = 3 ∨ 5 ≤ e := by obtain ⟨m, hm⟩ := he_odd; omega
        rcases he_cases with rfl | rfl | he5
        · exact absurd (by simp [S₀]; left; omega) hnS
        · exact absurd (by simp [S₀]; right; omega) hnS
        · have h32 : 32 ≤ 2 ^ e := (by decide : 32 = 2 ^ 5) ▸ Nat.pow_le_pow_right (by decide) he5
          have hmul : 32 * q ≤ 2 ^ e * q := Nat.mul_le_mul_right q h32
          exact (Nat.min_le_left _ _).trans (by omega)
      · have hq2le : q ^ 2 ≤ q ^ t := Nat.pow_le_pow_right hq.one_lt.le ht2
        have h2e : 2 ≤ 2 ^ e := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) he1
        have hmul : 2 * q ^ 2 ≤ 2 ^ e * q ^ t := Nat.mul_le_mul h2e hq2le
        exact (Nat.min_le_right _ _).trans (by omega)
    have hres := prod_split_bound_le (hS0_card.symm ▸ hj2) hcard_le hS0_le hM2 hC
      (fun l hl => (hLq l hl).1.two_le)
    rw [hS0_card] at hres
    have hprod_S0 : ∏ s ∈ S₀, B s = ((q : ℚ) / ((q : ℚ) - 1)) * ((4 * (q : ℚ)) / (4 * (q : ℚ) - 1)) := by
      dsimp only [S₀]
      rw [Finset.prod_pair hne_pair]
      dsimp only [B]
      have hq' : (7 : ℚ) ≤ q := by exact_mod_cast hq7
      have hc1 : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hc2 : ((8 * q - 1 : ℕ) : ℚ) = 8 * (q : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hc1, hc2, div_mul_div_comm, div_mul_div_comm, div_eq_div_iff] <;> nlinarith
    rw [hprod_S0] at hres
    exact hres
  · exact h2nd

private lemma graham_T_weight_ceiling {q k₀ j a v₀ : ℕ} {T S' : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hv₀ : v₀ ≤ (2 ^ a + 1).factorization q)
    (hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T)
    (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p) :
    ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤
      ((2048 : ℚ) / 2047) *
        (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => m ≠ q ∧ m ∉ T),
          (((m : ℚ) + 1) / ((m : ℚ) - 1))) *
        min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
          (if q % 3 = 2 ∧ 5 ≤ q then (((2 * (q : ℚ)) / (2 * (q : ℚ) - 1)) ^ (j - v₀))
           else if q % 3 = 1 ∧ 7 ≤ q ∧ 2 ≤ j - v₀ then
             ((q : ℚ) / ((q : ℚ) - 1)) * ((4 * (q : ℚ)) / (4 * (q : ℚ) - 1)) *
               ((((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) + 1) /
                 (((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) - 1)) ^ (j - v₀ - 2)
           else ∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by
  let g : ℕ → ℕ := fun p => Nat.minFac (ordCompl[q] (ordCompl[2] (p + 1)))
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hS'base : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q := fun p hp =>
    let h := hS' p hp; ⟨h.1, h.2.1, h.2.2.1⟩
  have hg_dvd : ∀ p : ℕ, g p ∣ p + 1 := fun p =>
    (Nat.minFac_dvd _).trans ((Nat.ordCompl_dvd _ q).trans (Nat.ordCompl_dvd _ 2))
  have hg_eq_one : ∀ p : ℕ, g p = 1 → ∃ e, p + 1 = 2 ^ e * q ^ ((p + 1).factorization q) := by
    intro p h1
    set m := ordCompl[2] (p + 1)
    have hcomp1 : ordCompl[q] m = 1 := Nat.minFac_eq_one_iff.mp h1
    have hsplit2 : 2 ^ (p + 1).factorization 2 * m = p + 1 := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    have hsplitq : q ^ m.factorization q * ordCompl[q] m = m := Nat.ordProj_mul_ordCompl_eq_self m q
    rw [hcomp1, mul_one] at hsplitq
    have hm_pos : m ≠ 0 := (Nat.ordCompl_pos 2 (by omega)).ne'
    have hfacq : m.factorization q = (p + 1).factorization q := by
      have hf := congrArg (fun n : ℕ => n.factorization q) hsplit2
      try dsimp only at hf
      rw [Nat.factorization_mul (by positivity) hm_pos, Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, zero_add] at hf
      exact hf
    refine ⟨(p + 1).factorization 2, ?_⟩
    have hqm : q ^ (p + 1).factorization q = m := by rw [← hfacq]; exact hsplitq
    rw [hqm]; exact hsplit2.symm
  have hg_ne_one : ∀ p : ℕ, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ q := by
    intro p hne
    have ho1 : ordCompl[q] (ordCompl[2] (p + 1)) ≠ 1 := fun h => hne (Nat.minFac_eq_one_iff.mpr h)
    refine ⟨Nat.minFac_prime ho1, ?_, ?_⟩
    · intro h2
      have h3 : g p ∣ ordCompl[q] (ordCompl[2] (p + 1)) := Nat.minFac_dvd _
      rw [h2] at h3
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) (h3.trans (Nat.ordCompl_dvd _ q))
    · intro hqeq
      have h3 : g p ∣ ordCompl[q] (ordCompl[2] (p + 1)) := Nat.minFac_dvd _
      rw [hqeq] at h3
      exact Nat.not_dvd_ordCompl hq (Nat.ordCompl_pos 2 (by omega)).ne' h3
  have hg_mem_of_ne_one : ∀ p ∈ S', g p ≠ 1 → g p ∈ S' := by
    intro p hp hne
    obtain ⟨hgp, hg2, hgq⟩ := hg_ne_one p hne
    have hd1 : g p ∣ 1 + p := by rw [add_comm]; exact hg_dvd p
    exact mem_S'_of_dvd hq hS'base hbal hgp hg2 hgq
      (dvd_mul_of_dvd_right (hd1.trans (Finset.dvd_prod_of_mem _ hp)) _)
  have hg_ne_one_of_mem : ∀ p ∈ S', g p ∈ S' → g p ≠ 1 := by
    intro p _ hmem h1
    have hprime := (hS'base (g p) hmem).1
    rw [h1] at hprime; exact Nat.not_prime_one hprime
  have hpath : ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ ∏ l ∈ S'.filter (fun l => g l ∉ S'), B l := by
    refine path_bound g B S'.card S' rfl
      (fun p hp => (hS' p hp).1.pos)
      (fun p hp hgmem => by
        obtain ⟨hgp, hg2, _⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        have h2m := two_mul_le hgp hg2 (hS' p hp).1 (hS' p hp).2.1 (hg_dvd p)
        have := hgp.two_le; omega)
      (fun p hp p' hp' hgmem heq => by
        obtain ⟨hgp, hg2, hgq⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        have hd1 : g p ∣ 1 + p := by rw [add_comm]; exact hg_dvd p
        have hd2 : g p ∣ 1 + p' := by rw [heq, add_comm]; exact hg_dvd p'
        exact shift_dvd_inj hq hS'base hbal hgp hg2 hgq hp hp' hd1 hd2)
      (fun p hp => one_add_le_B (hS' p hp).1.two_le)
      (fun p hp hgmem => by
        obtain ⟨hgp, hg2, _⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        exact B_step hgp.two_le (two_mul_le hgp hg2 (hS' p hp).1 (hS' p hp).2.1 (hg_dvd p)))
  set L := S'.filter (fun l => g l ∉ S')
  have hleaf_form : ∀ l ∈ L, ∃ e, l + 1 = 2 ^ e * q ^ ((l + 1).factorization q) := by
    intro l hl
    obtain ⟨hlS, hgl⟩ := Finset.mem_filter.mp hl
    by_cases h1 : g l = 1
    · exact hg_eq_one l h1
    · exact absurd (hg_mem_of_ne_one l hlS h1) hgl
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun l => q ∣ l + 1) B
  set Lq := L.filter (fun l => q ∣ l + 1)
  set L₀ := L.filter (fun l => ¬ q ∣ l + 1)
  have hL0_le : ∏ l ∈ L₀, B l ≤
      ((2048 : ℚ) / 2047) *
        (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => m ≠ q ∧ m ∉ T), B m) := by
    have hpm := prod_mersenne_leaves_T_le (forb := insert q T) (M_min := 3) (by decide) (L₀ := L₀) fun l hl => by
      obtain ⟨hlL, hnq⟩ := Finset.mem_filter.mp hl
      have hlS : l ∈ S' := (Finset.mem_filter.mp hlL).1
      obtain ⟨hlp, hl2, hlq, hlnT⟩ := hS' l hlS
      obtain ⟨e, he⟩ := hleaf_form l hlL
      rw [Nat.factorization_eq_zero_of_not_dvd hnq, pow_zero, mul_one] at he
      have hl3 : 3 ≤ l := by have := hlp.two_le; omega
      exact ⟨hlp, hl3, fun h => by rcases Finset.mem_insert.mp h with rfl | h' <;> [exact hlq rfl; exact hlnT h'], e, he⟩
    have hfilt : (({3, 7, 31, 127} : Finset ℕ).filter fun m => 3 ≤ m ∧ m ∉ insert q T) =
        (({3, 7, 31, 127} : Finset ℕ).filter fun m => m ≠ q ∧ m ∉ T) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hm, _, h1, h2⟩; exact ⟨hm, h1, h2⟩
      · rintro ⟨hm, h1, h2⟩
        refine ⟨hm, ?_, h1, h2⟩
        rcases hm with rfl | rfl | rfl | rfl <;> omega
    have h8191 : (((max 8191 3 : ℕ) : ℚ) + 1) / (((max 8191 3 : ℕ) : ℚ) - 3) = (2048 : ℚ) / 2047 := by norm_num
    rw [hfilt, h8191] at hpm
    exact hpm
  have hsum_q : ∑ l ∈ Lq, (l + 1).factorization q ≤ j - v₀ := by
    have hbal_q : (2 ^ a + 1).factorization q + ∑ p ∈ S', (1 + p).factorization q = j :=
      factorization_q_balance hq hq2 hS'base hbal
    have hLq_sub : Lq ⊆ S' := fun l hl => (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
    have hsum_sub : ∑ l ∈ Lq, (l + 1).factorization q ≤ ∑ p ∈ S', (1 + p).factorization q := by
      calc ∑ l ∈ Lq, (l + 1).factorization q = ∑ l ∈ Lq, (1 + l).factorization q := by
            refine Finset.sum_congr rfl fun l _ => by rw [add_comm]
        _ ≤ ∑ p ∈ S', (1 + p).factorization q := Finset.sum_le_sum_of_subset hLq_sub
    omega
  have hLq_le := prod_q_leaves_alg_le hq hq2 (fun l hl => by
    obtain ⟨hlL, hqdvd⟩ := Finset.mem_filter.mp hl
    have hlS : l ∈ S' := (Finset.mem_filter.mp hlL).1
    have hl := hS'base l hlS
    exact ⟨hl.1, hl.2.1, hl.2.2, hqdvd, hleaf_form l hlL⟩) hsum_q
  have hL0_pos : 0 ≤ ∏ l ∈ L₀, B l :=
    Finset.prod_nonneg fun l hl => by
      linarith [B_ge_one (hS'base l (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1).1.two_le]
  have hLq_pos : 0 ≤ ∏ l ∈ Lq, B l :=
    Finset.prod_nonneg fun l hl => by
      linarith [B_ge_one (hS'base l (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1).1.two_le]
  have hM_nonneg : 0 ≤ ((2048 : ℚ) / 2047) *
      (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => m ≠ q ∧ m ∉ T), B m) := by
    refine mul_nonneg (by norm_num) (Finset.prod_nonneg fun m hm => ?_)
    have hm0 := (Finset.mem_filter.mp hm).1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0
    exact le_trans (by norm_num) (B_ge_one (by rcases hm0 with rfl | rfl | rfl | rfl <;> omega))
  calc ∏ p ∈ S', (1 + 1 / (p : ℚ))
      ≤ ∏ l ∈ L, B l := hpath
    _ = (∏ l ∈ Lq, B l) * ∏ l ∈ L₀, B l := hsplit.symm
    _ = (∏ l ∈ L₀, B l) * ∏ l ∈ Lq, B l := mul_comm _ _
    _ ≤ _ := mul_le_mul hL0_le hLq_le hLq_pos hM_nonneg

private lemma nat_lt_two_pow : ∀ n : ℕ, n < 2 ^ n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private lemma finite_of_weight_lt {q k₀ j : ℕ} {A : Set ℕ} {W : ℚ}
    (hk₀ : 2 ≤ k₀) (hW_lt : W < (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1))
    (hA : ∀ a ∈ A, k₀ ≤ a ∧ ∃ S' : Finset ℕ,
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * q ^ j * ∏ p ∈ S', p ∧
      ∏ p ∈ S', (1 + 1 / (p : ℚ)) ≤ W) :
    A.Finite := by
  set R : ℚ := (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)
  set N : ℕ := Nat.ceil (W / (R - W)) + 1
  refine (Finset.range N).finite_toSet.subset ?_
  intro a ha
  obtain ⟨hka, S', hS', hbal, hprod_le⟩ := hA a ha
  have hrat : (1 + 1 / (2 : ℚ) ^ a) * ∏ p ∈ S', (1 + 1 / (p : ℚ)) = R :=
    rat_balance_eq hka hk₀ hS' hbal
  have hR_le : R ≤ (1 + 1 / (2 : ℚ) ^ a) * W := by
    rw [← hrat]; exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
  have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have hRW_pos : (0 : ℚ) < R - W := by linarith
  have h2a_le : (2 : ℚ) ^ a ≤ W / (R - W) := by
    have h1 : R - W ≤ W / (2 : ℚ) ^ a := by
      linarith [show (1 + 1 / (2 : ℚ) ^ a) * W = W + W / (2 : ℚ) ^ a by ring]
    have h2 : (R - W) * (2 : ℚ) ^ a ≤ W := (le_div_iff₀ h2a_pos).mp h1
    rw [le_div_iff₀ hRW_pos]; linarith
  have ha_lt : (a : ℚ) < (2 : ℚ) ^ a := by exact_mod_cast nat_lt_two_pow a
  have hceil : W / (R - W) ≤ (Nat.ceil (W / (R - W)) : ℚ) := Nat.le_ceil _
  have ha_lt_N : (a : ℚ) < (N : ℚ) := by dsimp only [N]; push_cast; linarith
  exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by exact_mod_cast ha_lt_N))

/- ### Part C: Residual-search certificate verifier and soundness -/

private def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private def isNotPrime (wits : List ℕ) (x : ℕ) : Bool :=
  decide (x < 2) ||
  smallPrimes.any (fun d => decide (1 < d ∧ d < x ∧ x % d = 0)) ||
  wits.any (fun d => decide (1 < d ∧ d < x ∧ x % d = 0))

private def sublistsLe (limit : ℕ) : ℕ → List ℕ → List (List ℕ)
  | _, [] => [[]]
  | acc, a :: l =>
      let without := sublistsLe limit acc l
      if acc * a ≤ limit then without ++ (sublistsLe limit (acc * a) l).map (a :: ·)
      else without

private def isOnly3 (q : ℕ) (U O : List ℕ) (N : ℕ) : Bool :=
  decide (q ≠ 3) && ((decide (3 < N) && !U.contains 3) || (U.contains 3 && !O.contains 3))

private def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => decide (a < b) && isStrictInc (b :: l)

private inductive Cert : Type
  | pruneDelta : Cert
  | pruneGraham (lqSmall : List ℕ) (lqLb : ℕ) (loLbs : List ℕ) (wits : List ℕ) : Cert
  | branch (M : ℕ) (lqSmall : List ℕ) (lqLb : ℕ) (loLbs : List ℕ) (wits : List ℕ)
      (children : List (ℕ × List ℕ × ℕ × ℕ × Cert)) : Cert

private def qFactorCheck (q j_rem M_min : ℕ) (forb lqSmall : List ℕ) (lqLb : ℕ)
    (only3 : Bool) (wits : List ℕ) : Bool × ℕ × ℕ :=
  if j_rem = 0 then (lqSmall.isEmpty, 1, 1)
  else
    let eMax := Nat.log2 lqLb + 1
    let ok0 := decide (lqSmall.length ≤ j_rem) && isStrictInc lqSmall &&
      lqSmall.all (fun p => decide (M_min ≤ p ∧ p ≤ lqLb))
    let okRange :=
      if M_min < lqLb then
        decide (lqLb < 2 ^ eMax) &&
        ((List.range j_rem).map (· + 1)).all (fun t =>
          let qt := q ^ t
          ((List.range eMax).map (· + 1)).all (fun e =>
            let v := 2 ^ e * qt
            if M_min + 1 ≤ v ∧ v ≤ lqLb then
              let x := v - 1
              if !forb.contains x && (!only3 || x % 3 == 1) && !lqSmall.contains x then
                isNotPrime wits x
              else true
            else true))
      else true
    let q_num := (lqSmall.map (· + 1)).prod * (lqLb + 1) ^ (j_rem - lqSmall.length)
    let q_den := (lqSmall.map (· - 1)).prod * (lqLb - 1) ^ (j_rem - lqSmall.length)
    (ok0 && okRange, q_num, q_den)

private def oFactorCheck (M_min : ℕ) (forb O loLbs : List ℕ)
    (only3 : Bool) (wits : List ℕ) : Bool × ℕ × ℕ :=
  let okLen := loLbs.length == O.length
  let okPairs := (O.zip loLbs).all (fun (o, lb) =>
    decide (M_min ≤ lb ∧ 0 < o) &&
    if M_min < lb then
      let step := 2 * o
      let kStart := max 1 ((M_min + step) / step)
      let kEnd := lb / step
      decide (1 ≤ kStart ∧ step * (kStart - 1) ≤ M_min ∧ lb < step * (kEnd + 1)) &&
      ((List.range (kEnd + 1 - kStart)).map (· + kStart)).all (fun k =>
        let x := step * k - 1
        if M_min ≤ x ∧ x < lb ∧ !forb.contains x && (!only3 || x % 3 == 1) then
          isNotPrime wits x
        else true)
    else true)
  (okLen && okPairs, (loLbs.map (· + 1)).prod, (loLbs.map (· - 1)).prod)

private def checkUb (q : ℕ) (forb O : List ℕ) (K j_rem M_min : ℕ) (only3 : Bool)
    (lqSmall : List ℕ) (lqLb : ℕ) (loLbs wits : List ℕ) : Bool :=
  decide (3 ≤ M_min ∧ M_min ≤ lqLb) &&
  let (okQ, q_num, q_den) := qFactorCheck q j_rem M_min forb lqSmall lqLb only3 wits
  let (okO, o_num, o_den) := oFactorCheck M_min forb O loLbs only3 wits
  let a_m := max 8191 M_min
  let ms := [3, 7, 31, 127].filter (fun m => decide (M_min ≤ m) && !forb.contains m)
  let m_num := (a_m + 1) * (ms.map (· + 1)).prod
  let m_den := (a_m - 3) * (ms.map (· - 1)).prod
  okQ && okO &&
  decide (1099511627777 * (m_num * q_num * o_num) * 2 ^ K < 1099511627776 * (m_den * q_den * o_den) * (q ^ j_rem * O.prod))

mutual
private def verify (q : ℕ) (T U O : List ℕ) (K j_rem N : ℕ) : Cert → Bool
  | .pruneDelta => decide (q ^ j_rem * O.prod ≤ 2 ^ K)
  | .pruneGraham lqSmall lqLb loLbs wits =>
      decide (K < 5 ∨ q ^ j_rem * O.prod ≠ 2 ^ K + 1) &&
      checkUb q (q :: T ++ U) O K j_rem N (isOnly3 q U O N) lqSmall lqLb loLbs wits
  | .branch M lqSmall lqLb loLbs wits children =>
      let forb := q :: T ++ U
      let only3N := isOnly3 q U O N
      let eMax := Nat.log2 (M + 1) + 2
      decide (N ≤ M) &&
      decide (K < 5 ∨ q ^ j_rem * O.prod ≠ 2 ^ K + 1) &&
      checkUb q forb O K j_rem (M + 1) (isOnly3 q U O (M + 1)) lqSmall lqLb loLbs wits &&
      decide (M + 1 < 2 ^ eMax) &&
      ((sublistsLe ((M + 1) / 2) 1 O).all (fun O_sub =>
        (List.range (j_rem + 1)).all (fun t =>
          let base := q ^ t * O_sub.prod
          if M + 1 < 2 * base then true
          else
            ((List.range eMax).map (· + 1)).all (fun e =>
              let val := 2 ^ e * base
              if val < N + 1 ∨ M + 1 < val then true
              else
                let x := val - 1
                if forb.contains x || (only3N && x % 3 != 1) then true
                else
                  isNotPrime wits x ||
                  children.any (fun (p, usedO, vp2, vpq, _) =>
                    p == x && usedO == O_sub && vp2 == e && vpq == t))))) &&
      verifyList q T U O K j_rem N children

private def verifyList (q : ℕ) (T U O : List ℕ) (K j_rem N : ℕ) :
    List (ℕ × List ℕ × ℕ × ℕ × Cert) → Bool
  | [] => true
  | (p, usedO, vp2, vpq, ch) :: rest =>
      decide (N ≤ p ∧ 1 ≤ vp2 ∧ vpq ≤ j_rem) &&
      verify q T (p :: U) (p :: O.filter (fun o => !usedO.contains o)) (K + vp2) (j_rem - vpq) (p + 1) ch &&
      verifyList q T U O K j_rem N rest
end

private lemma not_prime_of_isNotPrime {wits : List ℕ} {x : ℕ}
    (hx : isNotPrime wits x = true) (hp : x.Prime) : False := by
  simp only [isNotPrime, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hx
  rcases hx with (h2 | ⟨d, _, hd⟩) | ⟨d, _, hd⟩
  · have := hp.two_le; omega
  · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd.2.2) with rfl | rfl <;> omega
  · rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd.2.2) with rfl | rfl <;> omega

private lemma filter_mem_sublistsLe (limit : ℕ) (P : ℕ → Bool) :
    ∀ (l : List ℕ) (acc : ℕ), (∀ a ∈ l, 0 < a) → acc * (l.filter P).prod ≤ limit →
      l.filter P ∈ sublistsLe limit acc l := by
  intro l
  induction l with
  | nil => intro acc _ _; simp [sublistsLe]
  | @cons a l ih =>
    intro acc hpos hle
    have hpos_l : ∀ x ∈ l, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem a hx)
    have hprod_pos : 0 < (l.filter P).prod := by
      refine List.prod_pos fun x hx => hpos_l x (List.mem_filter.mp hx).1
    by_cases hpa : P a = true
    · simp only [List.filter_cons_of_pos hpa, List.prod_cons] at hle ⊢
      have ha1 : acc * a ≤ limit := by nlinarith
      simp only [sublistsLe, ha1, ↓reduceIte, List.mem_append, List.mem_map]
      right
      exact ⟨l.filter P, ih (acc * a) hpos_l (by nlinarith), rfl⟩
    · have hpaf : P a = false := Bool.eq_false_iff.mpr hpa
      simp only [List.filter_cons_of_neg (Bool.eq_false_iff.mp hpaf)] at hle ⊢
      simp only [sublistsLe]
      split_ifs
      · exact List.mem_append_left _ (ih acc hpos_l hle)
      · exact ih acc hpos_l hle

private lemma nodup_of_isStrictInc : ∀ {l : List ℕ}, isStrictInc l = true → l.Nodup ∧ ∀ a b, a ∈ l → b ∈ l → a ≠ b → True := by
  intro l hl
  have hpw : l.Pairwise (· < ·) := by
    induction l with
    | nil => exact List.Pairwise.nil
    | @cons a t ih =>
      cases t with
      | nil => simp
      | @cons b t' =>
        simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at hl
        have ihb := ih hl.2
        rw [List.pairwise_cons]
        refine ⟨fun x hx => ?_, ihb⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hl.1
        · exact hl.1.trans ((List.pairwise_cons.mp ihb).1 x hx')
  exact ⟨hpw.nodup, fun _ _ _ _ _ => trivial⟩

private lemma list_prod_B_eq (l : List ℕ) (hl : ∀ x ∈ l, 2 ≤ x) :
    (((l.map (· + 1)).prod : ℕ) : ℚ) / (((l.map (· - 1)).prod : ℕ) : ℚ) =
      (l.map (fun x : ℕ => ((x : ℚ) + 1) / ((x : ℚ) - 1))).prod := by
  induction l with
  | nil => simp
  | @cons a t ih =>
    have ha2 : 2 ≤ a := hl a List.mem_cons_self
    have ht2 : ∀ x ∈ t, 2 ≤ x := fun x hx => hl x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hsub : ((a - 1 : ℕ) : ℚ) = (a : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hsub, ← ih ht2, div_mul_div_comm]

private lemma list_prod_filter_mul_not {α : Type} (l : List α) (P : α → Bool) (f : α → ℕ) :
    (l.filter P |>.map f).prod * (l.filter (fun x => !P x) |>.map f).prod = (l.map f).prod := by
  induction l with
  | nil => simp
  | @cons a t ih =>
    cases hpa : P a
    · simp only [List.filter_cons, hpa, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.map_cons, List.prod_cons]
      rw [mul_left_comm, ih]
    · simp only [List.filter_cons, hpa, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
        List.map_cons, List.prod_cons, mul_assoc, ih]

private lemma list_prod_eq_toFinset_prod {l : List ℕ} (h : l.Nodup) :
    l.prod = ∏ x ∈ l.toFinset, x := by
  simpa [List.map_id] using (List.prod_toFinset id h).symm

private lemma list_map_prod_eq_toFinset_prod {β : Type*} [CommMonoid β] {l : List ℕ}
    (f : ℕ → β) (h : l.Nodup) :
    (l.map f).prod = ∏ x ∈ l.toFinset, f x :=
  (List.prod_toFinset f h).symm

private structure ResInv (q : ℕ) (T U O : List ℕ) (K j_rem N a : ℕ) (S' : Finset ℕ) : Prop where
  ha40 : 40 ≤ a
  hq : q.Prime
  hq2 : q ≠ 2
  hS' : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ p ∉ T
  hU_sub : U.toFinset ⊆ S'
  hR_ge : ∀ p ∈ S' \ U.toFinset, N ≤ p
  hO_nodup : O.Nodup
  hO_sub : O.toFinset ⊆ U.toFinset
  hbal : (2 ^ a + 1) * (∏ p ∈ S' \ U.toFinset, (1 + p)) * 2 ^ K =
    2 ^ a * q ^ j_rem * O.prod * (∏ p ∈ S' \ U.toFinset, p)

private lemma res_O_primes {q : ℕ} {T U O : List ℕ} {K j_rem N a : ℕ} {S' : Finset ℕ}
    (inv : ResInv q T U O K j_rem N a S') :
    ∀ o ∈ O, o.Prime ∧ o ≠ 2 ∧ o ≠ q ∧ o ∈ S' := by
  intro o ho
  have hoS : o ∈ S' := inv.hU_sub (inv.hO_sub (List.mem_toFinset.mpr ho))
  have hs := inv.hS' o hoS
  exact ⟨hs.1, hs.2.1, hs.2.2.1, hoS⟩

private lemma res_squarefree {q : ℕ} {T U O : List ℕ} {K j_rem N a : ℕ} {S' : Finset ℕ}
    (inv : ResInv q T U O K j_rem N a S') :
    Squarefree (O.prod * ∏ p ∈ S' \ U.toFinset, p) := by
  have hOeq : O.prod = ∏ o ∈ O.toFinset, o := list_prod_eq_toFinset_prod inv.hO_nodup
  have hdisj : Disjoint O.toFinset (S' \ U.toFinset) :=
    Finset.disjoint_left.mpr fun x hx hR => (Finset.mem_sdiff.mp hR).2 (inv.hO_sub hx)
  rw [hOeq, ← Finset.prod_union hdisj]
  refine squarefree_prod_primes fun p hp => ?_
  rcases Finset.mem_union.mp hp with hpO | hpR
  · exact (res_O_primes inv p (List.mem_toFinset.mp hpO)).1
  · exact (inv.hS' p (Finset.mem_sdiff.mp hpR).1).1

private lemma only3_sound {q : ℕ} {T U O : List ℕ} {K j_rem N M_min a : ℕ} {S' : Finset ℕ}
    (inv : ResInv q T U O K j_rem N a S')
    (hRM : ∀ r ∈ S' \ U.toFinset, M_min ≤ r)
    (h3 : isOnly3 q U O M_min = true) :
    ∀ p ∈ S' \ U.toFinset, p % 3 = 1 := by
  intro p hpR
  simp only [isOnly3, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h3
  obtain ⟨hq3, hcase⟩ := h3
  obtain ⟨hpS, hpnU⟩ := Finset.mem_sdiff.mp hpR
  obtain ⟨hpp, hp2, _, _⟩ := inv.hS' p hpS
  have hp3 : p ≠ 3 := by
    intro hpeq
    subst hpeq
    rcases hcase with ⟨hN3, _⟩ | ⟨h3U, _⟩
    · have := hRM 3 hpR; omega
    · exact hpnU (List.mem_toFinset.mpr (by simpa using h3U))
  have hpm : p % 3 = 1 ∨ p % 3 = 2 := by
    have h0' : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases h0' with h0 | h1 | h2
    · have := (hpp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_of_mod_eq_zero h0)
      omega
    · exact Or.inl h1
    · exact Or.inr h2
  rcases hpm with h1 | h2
  · exact h1
  · exfalso
    have h3dvd : 3 ∣ 1 + p := by omega
    have h3lhs : 3 ∣ 2 ^ a * q ^ j_rem * O.prod * (∏ r ∈ S' \ U.toFinset, r) := by
      rw [← inv.hbal]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h3dvd.trans (Finset.dvd_prod_of_mem _ hpR)) _) _
    have hcop2q : Nat.Coprime 3 (2 ^ a * q ^ j_rem) := by
      refine Nat.Coprime.mul_right ?_ ?_
      · exact ((Nat.prime_three.coprime_iff_not_dvd.mpr (by decide)).pow_right a)
      · exact ((Nat.prime_three.coprime_iff_not_dvd.mpr fun h =>
          hq3 ((inv.hq.dvd_iff_eq (by decide : 3 ≠ 1)).mp h)).pow_right j_rem)
    have h3OR : 3 ∣ O.prod * (∏ r ∈ S' \ U.toFinset, r) := by
      rw [mul_assoc (2 ^ a * q ^ j_rem)] at h3lhs
      exact hcop2q.dvd_of_dvd_mul_left h3lhs
    rcases Nat.prime_three.dvd_mul.mp h3OR with h3O | h3R
    · have h3mem : 3 ∈ O := by
        obtain ⟨o, hoO, h3o⟩ := Nat.prime_three.prime.dvd_prod_iff.mp h3O
        have heq := ((res_O_primes inv o hoO).1.dvd_iff_eq (by decide : 3 ≠ 1)).mp h3o
        exact heq ▸ hoO
      rcases hcase with ⟨_, hn3U⟩ | ⟨_, hn3O⟩
      · exact absurd (List.mem_toFinset.mp (inv.hO_sub (List.mem_toFinset.mpr h3mem))) (by simpa using hn3U)
      · exact absurd h3mem (by simpa using hn3O)
    · obtain ⟨r, hrR, h3r⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp h3R
      have heq := ((inv.hS' r (Finset.mem_sdiff.mp hrR).1).1.dvd_iff_eq (by decide : 3 ≠ 1)).mp h3r
      have h3inR : 3 ∈ S' \ U.toFinset := heq ▸ hrR
      rcases hcase with ⟨hN3, _⟩ | ⟨h3U, _⟩
      · have := hRM 3 h3inR; omega
      · exact (Finset.mem_sdiff.mp h3inR).2 (List.mem_toFinset.mpr (by simpa using h3U))

private lemma checkUb_sound {q : ℕ} {T U O : List ℕ} {K j_rem N M_min : ℕ}
    {lqSmall loLbs wits : List ℕ} {lqLb a : ℕ} {S' : Finset ℕ}
    (inv : ResInv q T U O K j_rem N a S')
    (_hR_ne : (S' \ U.toFinset).Nonempty)
    (hRM : ∀ r ∈ S' \ U.toFinset, M_min ≤ r)
    (hchk : checkUb q (q :: T ++ U) O K j_rem M_min (isOnly3 q U O M_min) lqSmall lqLb loLbs wits = true) :
    False := by
  set R := S' \ U.toFinset
  set forb := q :: T ++ U
  have hforb : ∀ r ∈ R, r ∉ forb := by
    intro r hr hmem
    obtain ⟨hrS, hrnU⟩ := Finset.mem_sdiff.mp hr
    have hs := inv.hS' r hrS
    simp only [forb, List.mem_cons, List.mem_append] at hmem
    rcases hmem with (rfl | hT) | hU
    · exact hs.2.2.1 rfl
    · exact hs.2.2.2 hT
    · exact hrnU (List.mem_toFinset.mpr hU)
  simp only [checkUb, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hM3, hMlq⟩, ⟨hokQ, hokO⟩, hlt⟩
  have hOpr := res_O_primes inv
  have hR_primes : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ≠ q := fun p hp =>
    let h := inv.hS' p (Finset.mem_sdiff.mp hp).1; ⟨h.1, h.2.1, h.2.2.1⟩
  have hOR_cop2q : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ q →
      c ∣ (2 ^ a + 1) * (∏ p ∈ R, (1 + p)) → c ∈ O.toFinset ∨ c ∈ R := by
    intro c hc hc2 hcq hc_dvd
    have h1 : c ∣ 2 ^ a * q ^ j_rem * O.prod * ∏ p ∈ R, p := by
      have : (2 ^ a + 1) * (∏ p ∈ R, (1 + p)) * 2 ^ K =
          2 ^ a * q ^ j_rem * O.prod * ∏ p ∈ R, p := inv.hbal
      rw [← this]; exact dvd_mul_of_dvd_left hc_dvd _
    have hcop2 : Nat.Coprime c (2 ^ a) :=
      (hc.coprime_iff_not_dvd.mpr fun h => hc2 ((Nat.prime_two.dvd_iff_eq hc.ne_one).mp h).symm).pow_right _
    have hcopq : Nat.Coprime c (q ^ j_rem) :=
      (hc.coprime_iff_not_dvd.mpr fun h => hcq ((inv.hq.dvd_iff_eq hc.ne_one).mp h).symm).pow_right _
    rw [mul_assoc (2 ^ a * q ^ j_rem)] at h1
    have h2 : c ∣ O.prod * ∏ p ∈ R, p := (hcop2.mul_right hcopq).dvd_of_dvd_mul_left h1
    rcases hc.dvd_mul.mp h2 with hO | hR
    · obtain ⟨o, hoO, hco⟩ := hc.prime.dvd_prod_iff.mp hO
      left; exact List.mem_toFinset.mpr (((hOpr o hoO).1.dvd_iff_eq hc.ne_one).mp hco ▸ hoO)
    · obtain ⟨p, hpR, hcp⟩ := (hc.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hR
      right; exact ((hR_primes p hpR).1.dvd_iff_eq hc.ne_one).mp hcp ▸ hpR
  let g : ℕ → ℕ := fun p => Nat.minFac (ordCompl[q] (ordCompl[2] (p + 1)))
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hg_dvd : ∀ p : ℕ, g p ∣ p + 1 := fun p =>
    (Nat.minFac_dvd _).trans ((Nat.ordCompl_dvd _ q).trans (Nat.ordCompl_dvd _ 2))
  have hg_eq_one : ∀ p : ℕ, g p = 1 → ∃ e, p + 1 = 2 ^ e * q ^ ((p + 1).factorization q) := by
    intro p h1
    set m := ordCompl[2] (p + 1)
    have hcomp1 : ordCompl[q] m = 1 := Nat.minFac_eq_one_iff.mp h1
    have hsplit2 : 2 ^ (p + 1).factorization 2 * m = p + 1 := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    have hsplitq : q ^ m.factorization q * ordCompl[q] m = m := Nat.ordProj_mul_ordCompl_eq_self m q
    rw [hcomp1, mul_one] at hsplitq
    have hm_pos : m ≠ 0 := (Nat.ordCompl_pos 2 (by omega)).ne'
    have hfacq : m.factorization q = (p + 1).factorization q := by
      have hf := congrArg (fun n : ℕ => n.factorization q) hsplit2
      try dsimp only at hf
      rw [Nat.factorization_mul (by positivity) hm_pos, Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne inv.hq2, zero_add] at hf
      exact hf
    refine ⟨(p + 1).factorization 2, ?_⟩
    have hqm : q ^ (p + 1).factorization q = m := by rw [← hfacq]; exact hsplitq
    rw [hqm]; exact hsplit2.symm
  have hg_ne_one : ∀ p : ℕ, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ q := by
    intro p hne
    have ho1 : ordCompl[q] (ordCompl[2] (p + 1)) ≠ 1 := fun h => hne (Nat.minFac_eq_one_iff.mpr h)
    refine ⟨Nat.minFac_prime ho1, ?_, ?_⟩
    · intro h2; have h3 := Nat.minFac_dvd (ordCompl[q] (ordCompl[2] (p + 1))); change g p ∣ _ at h3; rw [h2] at h3
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) (h3.trans (Nat.ordCompl_dvd _ q))
    · intro hqeq; have h3 := Nat.minFac_dvd (ordCompl[q] (ordCompl[2] (p + 1))); change g p ∣ _ at h3; rw [hqeq] at h3
      exact Nat.not_dvd_ordCompl inv.hq (Nat.ordCompl_pos 2 (by omega)).ne' h3
  have hg_inj_R : ∀ p ∈ R, ∀ p' ∈ R, g p ≠ 1 → g p = g p' → p = p' := by
    intro p hpR p' hp'R hne heq
    by_contra hpne
    obtain ⟨hgp, hg2, hgq⟩ := hg_ne_one p hne
    have hd1 : g p ∣ 1 + p := by rw [add_comm]; exact hg_dvd p
    have hd2 : g p ∣ 1 + p' := by rw [heq, add_comm]; exact hg_dvd p'
    have hsub : ({p, p'} : Finset ℕ) ⊆ R := fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hpR
      · exact (Finset.mem_singleton.mp hx) ▸ hp'R
    have hsq : g p * g p ∣ O.prod * ∏ r ∈ R, r := by
      have hp1 : (1 + p) * (1 + p') ∣ ∏ r ∈ R, (1 + r) := by
        have := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x) hsub
        rwa [Finset.prod_pair hpne] at this
      have hsq_lhs : g p * g p ∣ (2 ^ a + 1) * (∏ r ∈ R, (1 + r)) * 2 ^ K :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right ((mul_dvd_mul hd1 hd2).trans hp1) _) _
      rw [inv.hbal, mul_assoc (2 ^ a * q ^ j_rem)] at hsq_lhs
      have hcop2 : Nat.Coprime (g p * g p) (2 ^ a) := by
        have h := hgp.coprime_iff_not_dvd.mpr fun h => hg2 ((Nat.prime_two.dvd_iff_eq hgp.ne_one).mp h).symm
        exact (h.mul_left h).pow_right _
      have hcopq : Nat.Coprime (g p * g p) (q ^ j_rem) := by
        have h := hgp.coprime_iff_not_dvd.mpr fun h => hgq ((inv.hq.dvd_iff_eq hgp.ne_one).mp h).symm
        exact (h.mul_left h).pow_right _
      exact (hcop2.mul_right hcopq).dvd_of_dvd_mul_left hsq_lhs
    exact hgp.ne_one (Nat.isUnit_iff.mp ((res_squarefree inv) (g p) hsq))
  have hpath : ∏ p ∈ R, (1 + 1 / (p : ℚ)) ≤ ∏ l ∈ R.filter (fun l => g l ∉ R), B l := by
    refine path_bound g B R.card R rfl
      (fun p hp => (hR_primes p hp).1.pos)
      (fun p hp hgmem => by
        have hne : g p ≠ 1 := fun h1 => (hR_primes (g p) hgmem).1.ne_one h1
        obtain ⟨hgp, hg2, _⟩ := hg_ne_one p hne
        have h2m := two_mul_le hgp hg2 (hR_primes p hp).1 (hR_primes p hp).2.1 (hg_dvd p)
        have := hgp.two_le; omega)
      (fun p hp p' hp' hgmem heq => hg_inj_R p hp p' hp' (fun h1 => (hR_primes (g p) hgmem).1.ne_one h1) heq)
      (fun p hp => one_add_le_B (hR_primes p hp).1.two_le)
      (fun p hp hgmem => by
        obtain ⟨hgp, hg2, _⟩ := hg_ne_one p (fun h1 => (hR_primes (g p) hgmem).1.ne_one h1)
        exact B_step hgp.two_le (two_mul_le hgp hg2 (hR_primes p hp).1 (hR_primes p hp).2.1 (hg_dvd p)))
  set L := R.filter (fun l => g l ∉ R)
  set LO := L.filter (fun l => g l ≠ 1)
  set L1 := L.filter (fun l => ¬ g l ≠ 1)
  set Lq := L1.filter (fun l => q ∣ l + 1)
  set L₀ := L1.filter (fun l => ¬ q ∣ l + 1)
  have hsplit1 : ∏ l ∈ L, B l = (∏ l ∈ L1, B l) * (∏ l ∈ LO, B l) := by
    rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not L (fun l => g l ≠ 1) B).symm
  have hsplit0 : ∏ l ∈ L1, B l = (∏ l ∈ L₀, B l) * (∏ l ∈ Lq, B l) := by
    rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not L1 (fun l => q ∣ l + 1) B).symm
  have hleaf_form : ∀ l ∈ L1, ∃ e, l + 1 = 2 ^ e * q ^ ((l + 1).factorization q) := fun l hl =>
    hg_eq_one l (not_not.mp (Finset.mem_filter.mp hl).2)
  have honly3 : isOnly3 q U O M_min = true → ∀ r ∈ R, r % 3 = 1 := fun h => only3_sound inv hRM h
  -- 1. Mersenne bound
  let ms := [3, 7, 31, 127].filter (fun m => decide (M_min ≤ m) && !forb.contains m)
  have hL0_le : ∏ l ∈ L₀, B l ≤
      (((((max 8191 M_min : ℕ) + 1) * (ms.map (· + 1)).prod : ℕ) : ℚ) /
        (((max 8191 M_min : ℕ) - 3) * (ms.map (· - 1)).prod : ℕ)) := by
    have hpm := prod_mersenne_leaves_T_le (forb := forb.toFinset) (M_min := M_min) hM3 (L₀ := L₀) fun l hl => by
      obtain ⟨hl1, hnq⟩ := Finset.mem_filter.mp hl
      have hlL := (Finset.mem_filter.mp hl1).1
      have hlR := (Finset.mem_filter.mp hlL).1
      obtain ⟨e, he⟩ := hleaf_form l hl1
      rw [Nat.factorization_eq_zero_of_not_dvd hnq, pow_zero, mul_one] at he
      exact ⟨(hR_primes l hlR).1, hRM l hlR, fun hm => hforb l hlR (List.mem_toFinset.mp hm), e, he⟩
    have hms_nodup : ms.Nodup := by
      refine List.Nodup.filter _ (by decide)
    have hms2 : ∀ m ∈ ms, 2 ≤ m := fun m hm => by
      have hm0 := (List.mem_filter.mp hm).1
      rcases List.mem_cons.mp hm0 with rfl | hm0
      · decide
      rcases List.mem_cons.mp hm0 with rfl | hm0
      · decide
      rcases List.mem_cons.mp hm0 with rfl | hm0
      · decide
      rcases List.mem_cons.mp hm0 with rfl | hm0
      · decide
      · cases hm0
    have hfilt_eq : (({3, 7, 31, 127} : Finset ℕ).filter fun m => M_min ≤ m ∧ m ∉ forb.toFinset) = ms.toFinset := by
      ext m
      simp only [ms, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
        Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, List.mem_cons,
        List.not_mem_nil, or_false]
    have hB_prod : ∏ m ∈ ms.toFinset, B m = (((ms.map (· + 1)).prod : ℕ) : ℚ) / (((ms.map (· - 1)).prod : ℕ) : ℚ) := by
      rw [← list_map_prod_eq_toFinset_prod B hms_nodup, list_prod_B_eq ms hms2]
    have hc_sub : ((max 8191 M_min - 3 : ℕ) : ℚ) = ((max 8191 M_min : ℕ) : ℚ) - 3 := by
      have ham : 8191 ≤ max 8191 M_min := le_max_left _ _
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hfilt_eq, hB_prod] at hpm
    refine hpm.trans_eq ?_
    push_cast [hc_sub]
    rw [div_mul_div_comm]
  -- 2. q-leaf bound
  let qf := qFactorCheck q j_rem M_min forb lqSmall lqLb (isOnly3 q U O M_min) wits
  have hLq_le : ∏ l ∈ Lq, B l ≤ (qf.2.1 : ℚ) / (qf.2.2 : ℚ) := by
    have hLq_sub_R : Lq ⊆ R := fun l hl =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1).1
    have hsum_q : ∑ l ∈ Lq, (1 + l).factorization q ≤ j_rem := by
      have hbal_ne_lhs : 0 < (2 ^ a + 1) * (∏ p ∈ R, (1 + p)) * 2 ^ K :=
        mul_pos (mul_pos (by positivity) (Finset.prod_pos fun _ _ => by omega)) (by positivity)
      have hbal_ne_rhs : 0 < 2 ^ a * q ^ j_rem * O.prod * ∏ p ∈ R, p :=
        mul_pos (mul_pos (mul_pos (by positivity) (pow_pos inv.hq.pos _))
          (List.prod_pos fun o ho => (hOpr o ho).1.pos))
          (Finset.prod_pos fun p hp => (hR_primes p hp).1.pos)
      have hfac := congrArg (fun n : ℕ => n.factorization q) inv.hbal
      try dsimp only at hfac
      rw [Nat.factorization_mul (mul_pos (by positivity) (Finset.prod_pos fun _ _ => by omega)).ne' (by positivity),
        Nat.factorization_mul (by positivity) (Finset.prod_pos fun _ _ => by omega).ne',
        Finsupp.add_apply, Finsupp.add_apply,
        Nat.factorization_prod (fun _ _ => by omega), Finsupp.finsetSum_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne inv.hq2] at hfac
      have hO_nq : O.prod.factorization q = 0 := by
        rw [list_prod_eq_toFinset_prod inv.hO_nodup]
        have hOt := factorization_prod_primes (fun o ho => (hOpr o (List.mem_toFinset.mp ho)).1) q
        have hqnO : q ∉ O.toFinset := fun h => (hOpr q (List.mem_toFinset.mp h)).2.2.1 rfl
        simp [hqnO] at hOt
        exact hOt
      have hR_nq : (∏ p ∈ R, p).factorization q = 0 := by
        have hRt := factorization_prod_primes (fun p hp => (hR_primes p hp).1) q
        have hqnR : q ∉ R := fun h => (hR_primes q h).2.2 rfl
        simp [hqnR] at hRt; exact hRt
      rw [Nat.factorization_mul (mul_pos (mul_pos (by positivity) (pow_pos inv.hq.pos _))
            (List.prod_pos fun o ho => (hOpr o ho).1.pos)).ne'
            (Finset.prod_pos fun p hp => (hR_primes p hp).1.pos).ne',
          Nat.factorization_mul (mul_pos (by positivity) (pow_pos inv.hq.pos _)).ne'
            (List.prod_pos fun o ho => (hOpr o ho).1.pos).ne',
          Nat.factorization_mul (by positivity) (pow_pos inv.hq.pos _).ne',
          Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
          Nat.prime_two.factorization_pow, inv.hq.factorization_pow,
          Finsupp.single_eq_of_ne inv.hq2, Finsupp.single_eq_same, hO_nq, hR_nq] at hfac
      have hsum_R : ∑ l ∈ Lq, (1 + l).factorization q ≤ ∑ p ∈ R, (1 + p).factorization q :=
        Finset.sum_le_sum_of_subset hLq_sub_R
      dsimp only [R] at hsum_R
      omega
    by_cases hj0 : j_rem = 0
    · have hLq_emp : Lq = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro l hl
        have hl1 := Finset.mem_filter.mp hl
        have hlR := hLq_sub_R hl
        have hfac1 : 1 ≤ (1 + l).factorization q := by
          rw [add_comm]
          exact (inv.hq.dvd_iff_one_le_factorization (by omega)).mp hl1.2
        have h1sum : (1 + l).factorization q ≤ ∑ x ∈ Lq, (1 + x).factorization q :=
          Finset.single_le_sum (f := fun x => (1 + x).factorization q) (fun _ _ => Nat.zero_le _) hl
        omega
      rw [hLq_emp, Finset.prod_empty]
      simp only [qf, qFactorCheck, hj0, ↓reduceIte]
      norm_num
    · have hj_pos : 0 < j_rem := Nat.pos_of_ne_zero hj0
      have hLq_card : Lq.card ≤ j_rem := by
        have h1 : Lq.card = ∑ _l ∈ Lq, (1 : ℕ) := by simp
        have h2 : ∑ _l ∈ Lq, (1 : ℕ) ≤ ∑ l ∈ Lq, (1 + l).factorization q :=
          Finset.sum_le_sum fun l hl => by
            rw [add_comm]
            exact (inv.hq.dvd_iff_one_le_factorization (by omega)).mp (Finset.mem_filter.mp hl).2
        omega
      simp only [qFactorCheck, hj0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hokQ
      obtain ⟨⟨⟨hlen, hinc⟩, hmem_bounds⟩, hrange⟩ := hokQ
      have hnodup_lq := (nodup_of_isStrictInc hinc).1
      have hS0_le : ∀ s ∈ lqSmall.toFinset, 2 ≤ s ∧ s ≤ lqLb := by
        intro s hs
        have hms := List.all_eq_true.mp hmem_bounds s (List.mem_toFinset.mp hs)
        simp only [decide_eq_true_eq] at hms
        omega
      have hC_lq : ∀ l ∈ Lq, l ∉ lqSmall.toFinset → lqLb ≤ l := by
        intro l hl hnlq
        by_contra! hlt_lb
        have hlR := hLq_sub_R hl
        have hMl : M_min ≤ l := hRM l hlR
        have hMlt : M_min < lqLb := by omega
        simp only [hMlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_map, List.mem_range, forall_exists_index, and_imp] at hrange
        obtain ⟨hemax, hrange'⟩ := hrange
        have hl1 := Finset.mem_filter.mp hl
        obtain ⟨e, he⟩ := hleaf_form l hl1.1
        set t := (l + 1).factorization q
        have ht1 : 1 ≤ t := (inv.hq.dvd_iff_one_le_factorization (by omega)).mp hl1.2
        have ht_le : t ≤ j_rem := by
          have : (1 + l).factorization q ≤ ∑ x ∈ Lq, (1 + x).factorization q :=
            Finset.single_le_sum (f := fun x => (1 + x).factorization q) (fun _ _ => Nat.zero_le _) hl
          rw [add_comm] at this; omega
        have he1 : 1 ≤ e := by
          by_contra! he0
          have : e = 0 := by omega
          rw [this, pow_zero, one_mul] at he
          have hodd_qt : Odd (q ^ t) := (inv.hq.odd_of_ne_two inv.hq2).pow
          have hev : Even (l + 1) := ((hR_primes l hlR).1.odd_of_ne_two (hR_primes l hlR).2.1).add_one
          rw [he] at hev; obtain ⟨u, _⟩ := hodd_qt; obtain ⟨v, _⟩ := hev; omega
        have h2e_le : 2 ^ e ≤ lqLb := by
          have hqt1 : 1 ≤ q ^ t := Nat.one_le_pow _ _ inv.hq.pos
          have : 2 ^ e ≤ 2 ^ e * q ^ t := Nat.le_mul_of_pos_right _ hqt1
          omega
        have he_lt : e < Nat.log2 lqLb + 1 := by
          by_contra! hge
          have : 2 ^ (Nat.log2 lqLb + 1) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hge
          omega
        have ht_mem : t ∈ (List.range j_rem).map (· + 1) :=
          List.mem_map.mpr ⟨t - 1, List.mem_range.mpr (by omega), by omega⟩
        have he_mem : e ∈ (List.range (Nat.log2 lqLb + 1)).map (· + 1) :=
          List.mem_map.mpr ⟨e - 1, List.mem_range.mpr (by omega), by omega⟩
        have hstep := hrange' t (t - 1) (by omega) (by omega) e (e - 1) (by omega) (by omega)
        have hv_eq : 2 ^ e * q ^ t = l + 1 := he.symm
        rw [hv_eq] at hstep
        have hv_cond : M_min + 1 ≤ l + 1 ∧ l + 1 ≤ lqLb := ⟨by omega, by omega⟩
        simp only [hv_cond, and_self, ↓reduceIte, Nat.add_sub_cancel] at hstep
        have hnf : (!forb.contains l) = true := by simp [hforb l hlR]
        have hnlqs : (!lqSmall.contains l) = true := by
          simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
          exact fun hm => hnlq (List.mem_toFinset.mpr hm)
        have hmod3_ok : (!isOnly3 q U O M_min || l % 3 == 1) = true := by
          by_cases h3 : isOnly3 q U O M_min = true
          · simp [h3, honly3 h3 l hlR]
          · simp [Bool.eq_false_iff.mpr h3]
        simp only [hnf, hmod3_ok, hnlqs] at hstep
        exact not_prime_of_isNotPrime hstep (hR_primes l hlR).1
      have hcardS0 : lqSmall.toFinset.card = lqSmall.length := List.toFinset_card_of_nodup hnodup_lq
      have hres := prod_split_bound_le (hcardS0.symm ▸ hlen) hLq_card hS0_le (by omega) hC_lq
        (fun l hl => (hR_primes l (hLq_sub_R hl)).1.two_le)
      rw [hcardS0] at hres
      refine hres.trans_eq ?_
      have hS0_eq : ∏ s ∈ lqSmall.toFinset, B s =
          (((lqSmall.map (· + 1)).prod : ℕ) : ℚ) / (((lqSmall.map (· - 1)).prod : ℕ) : ℚ) := by
        rw [← list_map_prod_eq_toFinset_prod B hnodup_lq, list_prod_B_eq lqSmall fun s hs =>
          (hS0_le s (List.mem_toFinset.mpr hs)).1]
      have hcast_lb : ((lqLb - 1 : ℕ) : ℚ) = (lqLb : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      dsimp only [qf]
      simp only [qFactorCheck, hj0, ↓reduceIte]
      rw [hS0_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, Nat.cast_one, hcast_lb,
        div_pow, div_mul_div_comm]
  -- 3. O-leaf bound
  let ofa := oFactorCheck M_min forb O loLbs (isOnly3 q U O M_min) wits
  have hLO_le : ∏ l ∈ LO, B l ≤ (ofa.2.1 : ℚ) / (ofa.2.2 : ℚ) := by
    simp only [oFactorCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hokO
    obtain ⟨hO_len, hO_pairs⟩ := hokO
    have hLO_sub_R : LO ⊆ R := fun l hl =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
    have hg_mem_O : ∀ l ∈ LO, g l ∈ O.toFinset := by
      intro l hl
      have hl1 := Finset.mem_filter.mp hl
      have hlL := Finset.mem_filter.mp hl1.1
      obtain ⟨hgp, hg2, hgq⟩ := hg_ne_one l hl1.2
      have hgl : g l ∣ 1 + l := by rw [add_comm]; exact hg_dvd l
      have hd1 : g l ∣ (2 ^ a + 1) * ∏ p ∈ R, (1 + p) :=
        dvd_mul_of_dvd_right (hgl.trans (Finset.dvd_prod_of_mem _ hlL.1)) _
      rcases hOR_cop2q (g l) hgp hg2 hgq hd1 with hO | hR
      · exact hO
      · exact absurd hR hlL.2
    have hpair_lb : ∀ (o lb : ℕ), (o, lb) ∈ O.zip loLbs →
        (M_min ≤ lb ∧ 0 < o) ∧
        (∀ l ∈ LO, g l = o → lb ≤ l) := by
      intro o lb hmem
      have hstep := hO_pairs (o, lb) hmem
      simp only [decide_eq_true_eq] at hstep
      obtain ⟨⟨hMlb, ho0⟩, hcheck⟩ := hstep
      refine ⟨⟨hMlb, ho0⟩, fun l hl hgo => ?_⟩
      by_contra! hl_lt
      have hlR := hLO_sub_R hl
      have hMl : M_min ≤ l := hRM l hlR
      have hMlt : M_min < lb := by omega
      simp only [hMlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_map, List.mem_range, forall_exists_index, and_imp] at hcheck
      obtain ⟨⟨hkS1, hkS_le, hlb_lt⟩, hcheck'⟩ := hcheck
      have ho_odd : Odd o :=
        have ho_p := hOpr o (List.of_mem_zip hmem).1
        ho_p.1.odd_of_ne_two ho_p.2.1
      have h2_dvd : 2 ∣ l + 1 := by
        obtain ⟨u, _⟩ := (hR_primes l hlR).1.odd_of_ne_two (hR_primes l hlR).2.1
        omega
      have ho_dvd : o ∣ l + 1 := hgo ▸ hg_dvd l
      have h2o_dvd : 2 * o ∣ l + 1 :=
        (Nat.coprime_two_left.mpr ho_odd).mul_dvd_of_dvd_of_dvd h2_dvd ho_dvd
      obtain ⟨k, hk_eq⟩ := h2o_dvd
      set step := 2 * o
      set kStart := max 1 ((M_min + step) / step)
      set kEnd := lb / step
      have hk_ge_1 : 1 ≤ k := by
        by_contra! hk0; have : k = 0 := by omega
        rw [this, mul_zero] at hk_eq; omega
      have hk_ge_kS : kStart ≤ k := by
        by_contra! hlt
        have hle1 : k ≤ kStart - 1 := by omega
        have : step * k ≤ step * (kStart - 1) := Nat.mul_le_mul_left step hle1
        omega
      have hk_le_kE : k ≤ kEnd := by
        by_contra! hlt
        have hge1 : kEnd + 1 ≤ k := by omega
        have : step * (kEnd + 1) ≤ step * k := Nat.mul_le_mul_left step hge1
        omega
      have hloop := hcheck' k (k - kStart) (by omega) (by omega)
      have hx_eq : step * k - 1 = l := by omega
      rw [hx_eq] at hloop
      have hx_cond : M_min ≤ l ∧ l < lb ∧ (!forb.contains l) = true := ⟨hMl, hl_lt, by simp [hforb l hlR]⟩
      have hmod3_ok : (!isOnly3 q U O M_min || l % 3 == 1) = true := by
        by_cases h3 : isOnly3 q U O M_min = true
        · simp [h3, honly3 h3 l hlR]
        · simp [Bool.eq_false_iff.mpr h3]
      simp only [hx_cond, hmod3_ok] at hloop
      exact not_prime_of_isNotPrime hloop (hR_primes l hlR).1
    -- Define fO on O.toFinset
    classical
    let fO : ℕ → ℚ := fun o => if h : ∃ l ∈ LO, g l = o then B h.choose else 1
    have hfO_eq : ∀ l ∈ LO, fO (g l) = B l := by
      intro l hl
      have hex : ∃ l' ∈ LO, g l' = g l := ⟨l, hl, rfl⟩
      dsimp only [fO]
      rw [dif_pos hex]
      have hch := hex.choose_spec
      have heq : hex.choose = l :=
        hg_inj_R hex.choose (hLO_sub_R hch.1) l (hLO_sub_R hl) (Finset.mem_filter.mp hch.1).2 hch.2
      rw [heq]
    have hprod_LO : ∏ l ∈ LO, B l = ∏ o ∈ O.toFinset, fO o := by
      have hinj_on : ∀ l ∈ LO, ∀ l' ∈ LO, g l = g l' → l = l' := fun l hl l' hl' h =>
        hg_inj_R l (hLO_sub_R hl) l' (hLO_sub_R hl') (Finset.mem_filter.mp hl).2 h
      have h1 : ∏ l ∈ LO, B l = ∏ l ∈ LO, fO (g l) :=
        Finset.prod_congr rfl fun l hl => (hfO_eq l hl).symm
      rw [h1, ← Finset.prod_image hinj_on]
      have him_sub : LO.image g ⊆ O.toFinset := by
        intro o ho
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp ho
        exact hg_mem_O l hl
      rw [← Finset.prod_sdiff him_sub, mul_comm (∏ x ∈ O.toFinset \ LO.image g, fO x)]
      have hrest1 : ∏ x ∈ O.toFinset \ LO.image g, fO x = 1 := by
        refine Finset.prod_eq_one fun o ho => ?_
        have hnin : ¬ ∃ l ∈ LO, g l = o := fun ⟨l, hl, heq⟩ =>
          (Finset.mem_sdiff.mp ho).2 (Finset.mem_image.mpr ⟨l, hl, heq⟩)
        dsimp only [fO]
        rw [dif_neg hnin]
      rw [hrest1, mul_one]
    have hprod_zip : (∏ o ∈ O.toFinset, fO o) ≤ (((loLbs.map (· + 1)).prod : ℕ) : ℚ) / (((loLbs.map (· - 1)).prod : ℕ) : ℚ) := by
      rw [← list_map_prod_eq_toFinset_prod fO inv.hO_nodup]
      have hO_map : (O.map fO).prod = ((O.zip loLbs).map (fun p => fO p.1)).prod := by
        congr 1
        have hfst : (O.zip loLbs).map Prod.fst = O := List.map_fst_zip hO_len.symm.le
        conv_lhs => rw [← hfst, List.map_map]
        rfl
      have hlb_map : (((loLbs.map (· + 1)).prod : ℕ) : ℚ) / (((loLbs.map (· - 1)).prod : ℕ) : ℚ) =
          ((O.zip loLbs).map (fun p => B p.2)).prod := by
        have h2 : ∀ lb ∈ loLbs, 2 ≤ lb := fun lb hlb => by
          have hm1 : lb ∈ (O.zip loLbs).map Prod.snd := by rw [List.map_snd_zip hO_len.le]; exact hlb
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm1
          have := (hpair_lb p.1 p.2 hp).1.1; omega
        rw [list_prod_B_eq loLbs h2]
        congr 1
        have hsnd : (O.zip loLbs).map Prod.snd = loLbs := List.map_snd_zip hO_len.le
        conv_lhs => rw [← hsnd, List.map_map]
        rfl
      rw [hO_map, hlb_map]
      have hfO_le_zip : ∀ p ∈ O.zip loLbs, 0 ≤ fO p.1 ∧ fO p.1 ≤ B p.2 := by
        intro p hp
        have hMlb := (hpair_lb p.1 p.2 hp).1.1
        have hlb3 : 3 ≤ p.2 := by omega
        by_cases hex : ∃ l ∈ LO, g l = p.1
        · dsimp only [fO]; rw [dif_pos hex]
          have hch := hex.choose_spec
          have hlb_l := (hpair_lb p.1 p.2 hp).2 hex.choose hch.1 hch.2
          have hl2 : 2 ≤ hex.choose := (hR_primes hex.choose (hLO_sub_R hch.1)).1.two_le
          refine ⟨by linarith [B_ge_one hl2], B_anti (by omega) hlb_l⟩
        · dsimp only [fO]; rw [dif_neg hex]
          exact ⟨by norm_num, B_ge_one (by omega)⟩
      have hzip_le : ∀ z : List (ℕ × ℕ), (∀ p ∈ z, 0 ≤ fO p.1 ∧ fO p.1 ≤ B p.2) →
          (z.map (fun p => fO p.1)).prod ≤ (z.map (fun p => B p.2)).prod := by
        intro z
        induction z with
        | nil => intro _; simp
        | @cons x t ih =>
          intro hz
          simp only [List.map_cons, List.prod_cons]
          have hx := hz x List.mem_cons_self
          have ht := ih fun p hp => hz p (List.mem_cons_of_mem x hp)
          have ht0 : 0 ≤ (t.map (fun p => fO p.1)).prod :=
            List.prod_nonneg fun y hy => by
              obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
              exact (hz p (List.mem_cons_of_mem x hp)).1
          exact mul_le_mul hx.2 ht ht0 (hx.1.trans hx.2)
      exact hzip_le (O.zip loLbs) hfO_le_zip
    exact hprod_LO.trans_le hprod_zip
  -- 4. Combine bounds & contradict cross-multiplication
  have h_prod_pos : 0 < ∏ p ∈ R, (1 + 1 / (p : ℚ)) :=
    Finset.prod_pos fun p _ => by positivity
  have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have h2K_pos : (0 : ℚ) < (2 : ℚ) ^ K := by positivity
  have hR_prod_pos : (0 : ℚ) < ∏ p ∈ R, (p : ℚ) :=
    Finset.prod_pos fun p hp => by exact_mod_cast (hR_primes p hp).1.pos
  have hbal_rat : (1 + 1 / (2 : ℚ) ^ a) * ∏ p ∈ R, (1 + 1 / (p : ℚ)) =
      ((q ^ j_rem * O.prod : ℕ) : ℚ) / (2 : ℚ) ^ K := by
    have hcast : ((2 : ℚ) ^ a + 1) * (∏ p ∈ R, (1 + (p : ℚ))) * (2 : ℚ) ^ K =
        (2 : ℚ) ^ a * ((q ^ j_rem * O.prod : ℕ) : ℚ) * (∏ p ∈ R, (p : ℚ)) := by
      set M_rhs := q ^ j_rem * O.prod
      have hbal' : (2 ^ a + 1) * (∏ p ∈ R, (1 + p)) * 2 ^ K =
          2 ^ a * M_rhs * (∏ p ∈ R, p) := by
        simpa [R, M_rhs, mul_assoc] using inv.hbal
      have := congrArg (Nat.cast : ℕ → ℚ) hbal'
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_prod] using this
    have hpe : ∏ p ∈ R, (1 + 1 / (p : ℚ)) = (∏ p ∈ R, (1 + (p : ℚ))) / (∏ p ∈ R, (p : ℚ)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hR_primes p hp).1.ne_zero
      field_simp; ring
    rw [hpe]
    have h1 : (1 + 1 / (2 : ℚ) ^ a) = ((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a := by field_simp
    rw [h1, div_mul_div_comm, div_eq_div_iff (mul_pos h2a_pos hR_prod_pos).ne' h2K_pos.ne']
    linarith
  have hL0_pos : 0 ≤ ∏ l ∈ L₀, B l :=
    Finset.prod_nonneg fun l hl => by
      have hlR := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1).1
      linarith [B_ge_one (hR_primes l hlR).1.two_le]
  have hLq_pos : 0 ≤ ∏ l ∈ Lq, B l :=
    Finset.prod_nonneg fun l hl => by
      have hlR := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1).1
      linarith [B_ge_one (hR_primes l hlR).1.two_le]
  have hLO_pos : 0 ≤ ∏ l ∈ LO, B l :=
    Finset.prod_nonneg fun l hl => by
      have hlR := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
      linarith [B_ge_one (hR_primes l hlR).1.two_le]
  set m_num := (max 8191 M_min + 1) * (ms.map (· + 1)).prod
  set m_den := (max 8191 M_min - 3) * (ms.map (· - 1)).prod
  have hm_den_pos : 0 < m_den := by
    refine mul_pos (by omega) (List.prod_pos fun y hy => ?_)
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hy
    have hm0 := (List.mem_filter.mp hm).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm0
    rcases hm0 with rfl | rfl | rfl | rfl <;> decide
  have hq_den_pos : 0 < qf.2.2 := by
    by_cases hj0 : j_rem = 0
    · dsimp only [qf]; simp only [qFactorCheck, hj0, ↓reduceIte]; decide
    · dsimp only [qf]; simp only [qFactorCheck, hj0, ↓reduceIte]
      have hokQ' := hokQ
      simp only [qFactorCheck, hj0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hokQ'
      refine mul_pos (List.prod_pos fun y hy => ?_) (pow_pos (by omega) _)
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
      have := List.all_eq_true.mp hokQ'.1.2 s hs
      simp only [decide_eq_true_eq] at this; omega
  have ho_den_pos : 0 < ofa.2.2 := by
    dsimp only [ofa, oFactorCheck]
    simp only [oFactorCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hokO
    refine List.prod_pos fun y hy => ?_
    obtain ⟨lb, hlb, rfl⟩ := List.mem_map.mp hy
    have hm1 : lb ∈ (O.zip loLbs).map Prod.snd := by rw [List.map_snd_zip hokO.1.le]; exact hlb
    obtain ⟨⟨o, lb'⟩, hp, hpeq⟩ := List.mem_map.mp hm1
    dsimp only at hpeq
    have hstep := hokO.2 (o, lb') hp
    rw [hpeq] at hstep
    simp only [decide_eq_true_eq] at hstep; omega
  have hub_prod : ∏ p ∈ R, (1 + 1 / (p : ℚ)) ≤
      ((m_num : ℚ) / m_den) * ((qf.2.1 : ℚ) / qf.2.2) * ((ofa.2.1 : ℚ) / ofa.2.2) := by
    have hm_rhs_pos : 0 ≤ (m_num : ℚ) / m_den := by positivity
    have hq_rhs_pos : 0 ≤ (qf.2.1 : ℚ) / qf.2.2 := by positivity
    have h12 : (∏ l ∈ L₀, B l) * (∏ l ∈ Lq, B l) ≤ ((m_num : ℚ) / m_den) * ((qf.2.1 : ℚ) / qf.2.2) :=
      mul_le_mul hL0_le hLq_le hLq_pos hm_rhs_pos
    calc ∏ p ∈ R, (1 + 1 / (p : ℚ))
        ≤ ∏ l ∈ L, B l := hpath
      _ = (∏ l ∈ L₀, B l) * (∏ l ∈ Lq, B l) * (∏ l ∈ LO, B l) := by rw [hsplit1, hsplit0]
      _ ≤ ((m_num : ℚ) / m_den) * ((qf.2.1 : ℚ) / qf.2.2) * ((ofa.2.1 : ℚ) / ofa.2.2) :=
          mul_le_mul h12 hLO_le hLO_pos (mul_nonneg hm_rhs_pos hq_rhs_pos)
  have h1a_le : 1 + 1 / (2 : ℚ) ^ a ≤ (1099511627777 : ℚ) / 1099511627776 := by
    have hpow : (2 : ℚ) ^ 40 ≤ (2 : ℚ) ^ a := by exact_mod_cast Nat.pow_le_pow_right (by decide) inv.ha40
    have hdiv : 1 / (2 : ℚ) ^ a ≤ 1 / (2 : ℚ) ^ 40 := one_div_le_one_div_of_le (by positivity) hpow
    have h40 : (1 : ℚ) + 1 / (2 : ℚ) ^ 40 = (1099511627777 : ℚ) / 1099511627776 := by norm_num
    linarith
  have hstrict_q : ((1099511627777 * (m_num * qf.2.1 * ofa.2.1) : ℕ) : ℚ) * (2 : ℚ) ^ K <
      ((1099511627776 * (m_den * qf.2.2 * ofa.2.2) : ℕ) : ℚ) * ((q ^ j_rem * O.prod : ℕ) : ℚ) := by
    change 1099511627777 * (m_num * qf.2.1 * ofa.2.1) * 2 ^ K <
      1099511627776 * (m_den * qf.2.2 * ofa.2.2) * (q ^ j_rem * O.prod) at hlt
    exact_mod_cast hlt
  have hub_eq : ((m_num : ℚ) / m_den) * ((qf.2.1 : ℚ) / qf.2.2) * ((ofa.2.1 : ℚ) / ofa.2.2) =
      ((m_num * qf.2.1 * ofa.2.1 : ℕ) : ℚ) / ((m_den * qf.2.2 * ofa.2.2 : ℕ) : ℚ) := by
    push_cast; rw [div_mul_div_comm, div_mul_div_comm]
  have htot_le : ((q ^ j_rem * O.prod : ℕ) : ℚ) / (2 : ℚ) ^ K ≤
      ((1099511627777 * (m_num * qf.2.1 * ofa.2.1) : ℕ) : ℚ) /
        ((1099511627776 * (m_den * qf.2.2 * ofa.2.2) : ℕ) : ℚ) := by
    rw [← hbal_rat]
    have hprod_ub : ∏ p ∈ R, (1 + 1 / (p : ℚ)) ≤
        ((m_num * qf.2.1 * ofa.2.1 : ℕ) : ℚ) / ((m_den * qf.2.2 * ofa.2.2 : ℕ) : ℚ) :=
      hub_eq ▸ hub_prod
    have hmul := mul_le_mul h1a_le hprod_ub h_prod_pos.le (by positivity)
    refine hmul.trans_eq ?_
    push_cast; rw [div_mul_div_comm]
  have hden_pos : (0 : ℚ) < ((1099511627776 * (m_den * qf.2.2 * ofa.2.2) : ℕ) : ℚ) := by
    exact_mod_cast mul_pos (by norm_num : 0 < 1099511627776) (mul_pos (mul_pos hm_den_pos hq_den_pos) ho_den_pos)
  have hlt2 : ((1099511627777 * (m_num * qf.2.1 * ofa.2.1) : ℕ) : ℚ) /
        ((1099511627776 * (m_den * qf.2.2 * ofa.2.2) : ℕ) : ℚ) <
      ((q ^ j_rem * O.prod : ℕ) : ℚ) / (2 : ℚ) ^ K := by
    rw [div_lt_div_iff₀ hden_pos h2K_pos, mul_comm ((q ^ j_rem * O.prod : ℕ) : ℚ)]
    exact hstrict_q
  exact absurd (htot_le.trans_lt hlt2) (lt_irrefl _)

private lemma empty_impossible {q : ℕ} {T U O : List ℕ} {K j_rem N a : ℕ} {S' : Finset ℕ}
    (inv : ResInv q T U O K j_rem N a S')
    (hRE : S' \ U.toFinset = ∅)
    (hchk : decide (K < 5 ∨ q ^ j_rem * O.prod ≠ 2 ^ K + 1) = true) : False := by
  have hbal := inv.hbal
  rw [hRE, Finset.prod_empty, Finset.prod_empty, mul_one, mul_one] at hbal
  have hodd1 : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero (by have := inv.ha40; omega)).add_odd odd_one
  have hO_odd : ∀ l : List ℕ, (∀ o ∈ l, Odd o) → Odd l.prod := by
    intro l
    induction l with
    | nil => intro _; exact odd_one
    | @cons x xs ih =>
      intro hx
      rw [List.prod_cons]
      exact (hx x List.mem_cons_self).mul (ih fun o ho => hx o (List.mem_cons_of_mem x ho))
  have hodd2 : Odd (q ^ j_rem * O.prod) := by
    refine (inv.hq.odd_of_ne_two inv.hq2).pow.mul ?_
    exact hO_odd O fun o ho => (res_O_primes inv o ho).1.odd_of_ne_two (res_O_primes inv o ho).2.1
  have hcop1 : Nat.Coprime (2 ^ a + 1) (2 ^ a) := (Nat.coprime_two_right.mpr hodd1).pow_right _
  have hcop2 : Nat.Coprime (q ^ j_rem * O.prod) (2 ^ K) := (Nat.coprime_two_right.mpr hodd2).pow_right _
  have hdvd1 : 2 ^ a ∣ 2 ^ K :=
    hcop1.symm.dvd_of_dvd_mul_left (by rw [hbal]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have hdvd2 : 2 ^ K ∣ 2 ^ a :=
    hcop2.symm.dvd_of_dvd_mul_left (by
      rw [show q ^ j_rem * O.prod * 2 ^ a = 2 ^ a * q ^ j_rem * O.prod by ring, ← hbal]
      exact dvd_mul_left _ _)
  have h2eq : 2 ^ a = 2 ^ K := Nat.dvd_antisymm hdvd1 hdvd2
  have haK : a = K := (Nat.pow_right_injective (by decide : 1 < 2)) h2eq
  rw [← haK] at hbal
  have hprod_eq : q ^ j_rem * O.prod = 2 ^ a + 1 := by nlinarith [pow_pos (by decide : 0 < 2) a]
  simp only [decide_eq_true_eq] at hchk
  rcases hchk with hK5 | hne
  · have := inv.ha40; omega
  · exact hne (by rw [← haK, hprod_eq])


private lemma verifyList_mem {q : ℕ} {T U O : List ℕ} {K j_rem N : ℕ} :
    ∀ {children : List (ℕ × List ℕ × ℕ × ℕ × Cert)},
      verifyList q T U O K j_rem N children = true →
      ∀ {p : ℕ} {usedO : List ℕ} {vp2 vpq : ℕ} {ch : Cert},
        (p, usedO, vp2, vpq, ch) ∈ children →
        decide (N ≤ p ∧ 1 ≤ vp2 ∧ vpq ≤ j_rem) = true ∧
        verify q T (p :: U) (p :: O.filter (fun o => !usedO.contains o)) (K + vp2) (j_rem - vpq) (p + 1) ch = true
  | [], _, _, _, _, _, _, hmem => by cases hmem
  | (p', u', v2', vq', ch') :: rest, hvl, p, usedO, vp2, vpq, ch, hmem => by
    simp only [verifyList, Bool.and_eq_true] at hvl
    rcases List.mem_cons.mp hmem with hhead | htail
    · cases hhead
      exact ⟨hvl.1.1, hvl.1.2⟩
    · exact verifyList_mem hvl.2 htail

private lemma sizeOf_cert_lt_list {p : ℕ} {usedO : List ℕ} {vp2 vpq : ℕ} {ch : Cert}
    {children : List (ℕ × List ℕ × ℕ × ℕ × Cert)}
    (hmem : (p, usedO, vp2, vpq, ch) ∈ children) :
    sizeOf ch < sizeOf children := by
  have h1 := List.sizeOf_lt_of_mem hmem
  simp only [Prod.mk.sizeOf_spec] at h1
  omega

private lemma verify_sound {q : ℕ} {T U O : List ℕ} {K j_rem N a : ℕ} {S' : Finset ℕ} :
    ∀ (c : Cert), verify q T U O K j_rem N c = true → ResInv q T U O K j_rem N a S' → False
  | .pruneDelta, hver, inv => by
    simp only [verify, decide_eq_true_eq] at hver
    set R := S' \ U.toFinset
    have h2a_lt : 2 ^ a < 2 ^ a + 1 := by omega
    have hprod_le : ∏ p ∈ R, p ≤ ∏ p ∈ R, (1 + p) := Finset.prod_le_prod' fun _ _ => by omega
    have hprod_pos : 0 < ∏ p ∈ R, p := Finset.prod_pos fun p hp =>
      (inv.hS' p (Finset.mem_sdiff.mp hp).1).1.pos
    have hlt : 2 ^ a * ∏ p ∈ R, p < (2 ^ a + 1) * ∏ p ∈ R, (1 + p) :=
      calc 2 ^ a * ∏ p ∈ R, p
          < (2 ^ a + 1) * ∏ p ∈ R, p := Nat.mul_lt_mul_of_pos_right h2a_lt hprod_pos
        _ ≤ (2 ^ a + 1) * ∏ p ∈ R, (1 + p) := Nat.mul_le_mul_left _ hprod_le
    have hlt2 : (2 ^ a * 2 ^ K) * ∏ p ∈ R, p < (2 ^ a * (q ^ j_rem * O.prod)) * ∏ p ∈ R, p := by
      have := Nat.mul_lt_mul_of_pos_right hlt (pow_pos (by decide : 0 < 2) K)
      linarith [inv.hbal]
    have hpos_m : 0 < 2 ^ a * ∏ p ∈ R, p := mul_pos (by positivity) hprod_pos
    have hK_lt : 2 ^ K < q ^ j_rem * O.prod := by nlinarith
    omega
  | .pruneGraham lqSmall lqLb loLbs wits, hver, inv => by
    simp only [verify, Bool.and_eq_true] at hver
    rcases (S' \ U.toFinset).eq_empty_or_nonempty with hRE | hRne
    · exact empty_impossible inv hRE hver.1
    · exact checkUb_sound inv hRne inv.hR_ge hver.2
  | .branch M lqSmall lqLb loLbs wits children, hver, inv => by
    simp only [verify, Bool.and_eq_true] at hver
    rcases hver with ⟨⟨⟨⟨⟨hNM, hEmp⟩, hUb⟩, heMax⟩, hAll⟩, hCh⟩
    simp only [decide_eq_true_eq] at hNM heMax
    rcases (S' \ U.toFinset).eq_empty_or_nonempty with hRE | hRne
    · exact empty_impossible inv hRE hEmp
    · set R := S' \ U.toFinset
      by_cases hM1 : ∀ r ∈ R, M + 1 ≤ r
      · exact checkUb_sound inv hRne hM1 hUb
      · push Not at hM1
        set p := R.min' hRne
        have hpR : p ∈ R := Finset.min'_mem R hRne
        have hp_le_M : p ≤ M := by
          obtain ⟨r, hrR, hrt⟩ := hM1
          have := Finset.min'_le R r hrR; omega
        have hp_ge_N : N ≤ p := inv.hR_ge p hpR
        obtain ⟨hpS, hpnU⟩ := Finset.mem_sdiff.mp hpR
        obtain ⟨hpp, hp2, hpq, hpnT⟩ := inv.hS' p hpS
        have hOpr := res_O_primes inv
        set e := (1 + p).factorization 2
        set t := (1 + p).factorization q
        set O_sub := O.filter (fun o => decide (o ∣ 1 + p))
        set m := ordCompl[q] (ordCompl[2] (1 + p))
        have he1 : 1 ≤ e := by
          have h2p : 2 ∣ 1 + p := by obtain ⟨u, _⟩ := hpp.odd_of_ne_two hp2; omega
          exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2p
        have hm_eq_1p : 2 ^ e * q ^ t * m = 1 + p := by
          have hs2 := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
          have hsq := Nat.ordProj_mul_ordCompl_eq_self (ordCompl[2] (1 + p)) q
          have hm_pos : ordCompl[2] (1 + p) ≠ 0 := (Nat.ordCompl_pos 2 (by omega)).ne'
          have hft : (ordCompl[2] (1 + p)).factorization q = t := by
            have hf := congrArg (fun n : ℕ => n.factorization q) hs2
            try dsimp only at hf
            rw [Nat.factorization_mul (by positivity) hm_pos, Finsupp.add_apply,
              Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne inv.hq2, zero_add] at hf
            exact hf
          calc 2 ^ e * q ^ t * m = 2 ^ e * (q ^ t * m) := by ring
            _ = 2 ^ e * ordCompl[2] (1 + p) := by rw [← hft]; exact congrArg (2 ^ e * ·) hsq
            _ = 1 + p := hs2
        have h1p_dvd_rhs : 1 + p ∣ 2 ^ a * q ^ j_rem * O.prod * ∏ r ∈ R, r := by
          rw [← inv.hbal]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpR) _) _
        have hm_dvd_O : m ∣ O.prod := by
          have hm_dvd_1p : m ∣ 1 + p := ⟨2 ^ e * q ^ t, by rw [← hm_eq_1p]; ring⟩
          have hm_dvd_rhs : m ∣ 2 ^ a * q ^ j_rem * O.prod * ∏ r ∈ R, r := hm_dvd_1p.trans h1p_dvd_rhs
          have hm_odd : Odd m := Nat.not_even_iff_odd.mp fun he =>
            Nat.not_dvd_ordCompl Nat.prime_two (by omega)
              ((even_iff_two_dvd.mp he).trans (Nat.ordCompl_dvd _ q))
          have hcop2 : Nat.Coprime m (2 ^ a) := (Nat.coprime_two_right.mpr hm_odd).pow_right _
          have hcopq : Nat.Coprime m (q ^ j_rem) :=
            ((inv.hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl inv.hq (Nat.ordCompl_pos 2 (by omega)).ne')).symm).pow_right _
          have hcopR : Nat.Coprime m (∏ r ∈ R, r) := by
            refine Nat.coprime_prod_right_iff.mpr fun r hrR => ?_
            have hrp := (inv.hS' r (Finset.mem_sdiff.mp hrR).1).1
            refine (hrp.coprime_iff_not_dvd.mpr fun hdr => ?_).symm
            have hrd_1p : r ∣ 1 + p := hdr.trans hm_dvd_1p
            have h2r : 2 * r ≤ p + 1 := two_mul_le hrp (inv.hS' r (Finset.mem_sdiff.mp hrR).1).2.1 hpp hp2 (by rw [add_comm]; exact hrd_1p)
            have hr_ge_p : p ≤ r := Finset.min'_le R r hrR
            have := hrp.two_le
            omega
          have hrhs_re : 2 ^ a * q ^ j_rem * O.prod * ∏ r ∈ R, r = (2 ^ a * q ^ j_rem * ∏ r ∈ R, r) * O.prod := by ring
          rw [hrhs_re] at hm_dvd_rhs
          exact ((hcop2.mul_right hcopq).mul_right hcopR).dvd_of_dvd_mul_left hm_dvd_rhs
        have hm_eq_Osub : m = O_sub.prod := by
          have hO_prod_eq : O.prod = ∏ o ∈ O.toFinset, o := list_prod_eq_toFinset_prod inv.hO_nodup
          have hO_sqf : Squarefree O.prod := by
            rw [hO_prod_eq]; exact squarefree_prod_primes fun o ho => (hOpr o (List.mem_toFinset.mp ho)).1
          have hOsub_nodup : O_sub.Nodup := inv.hO_nodup.filter _
          have hOsub_prod_eq : O_sub.prod = ∏ o ∈ O_sub.toFinset, o := list_prod_eq_toFinset_prod hOsub_nodup
          have hm_pos : 0 < m := (Nat.ordCompl_pos q (Nat.ordCompl_pos 2 (by omega)).ne')
          have hOsub_pos : 0 < O_sub.prod := List.prod_pos fun o ho => (hOpr o (List.mem_filter.mp ho).1).1.pos
          refine Nat.eq_of_factorization_eq hm_pos.ne' hOsub_pos.ne' fun r => ?_
          rw [hOsub_prod_eq, factorization_prod_primes (fun o ho => (hOpr o (List.mem_filter.mp (List.mem_toFinset.mp ho)).1).1) r]
          split_ifs with hrOsub
          ·
            have hrO : r ∈ O := (List.mem_filter.mp (List.mem_toFinset.mp hrOsub)).1
            have hr_dvd_1p : r ∣ 1 + p := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hrOsub)).2
            have hrp := (hOpr r hrO).1
            have hr2 := (hOpr r hrO).2.1
            have hrq := (hOpr r hrO).2.2.1
            have hr_dvd_m : r ∣ m := by
              rw [← hm_eq_1p] at hr_dvd_1p
              have hcop : Nat.Coprime r (2 ^ e * q ^ t) :=
                ((hrp.coprime_iff_not_dvd.mpr fun h => hr2 ((Nat.prime_two.dvd_iff_eq hrp.ne_one).mp h).symm).pow_right e).mul_right
                  ((hrp.coprime_iff_not_dvd.mpr fun h => hrq ((inv.hq.dvd_iff_eq hrp.ne_one).mp h).symm).pow_right t)
              exact hcop.dvd_of_dvd_mul_left hr_dvd_1p
            have hge1 : 1 ≤ m.factorization r := (hrp.dvd_iff_one_le_factorization hm_pos.ne').mp hr_dvd_m
            have hle1 : m.factorization r ≤ 1 := by
              have := (Nat.factorization_le_iff_dvd hm_pos.ne' (List.prod_pos fun o ho => (hOpr o ho).1.pos).ne').mpr hm_dvd_O r
              rw [hO_prod_eq, factorization_prod_primes (fun o ho => (hOpr o (List.mem_toFinset.mp ho)).1) r] at this
              simpa [List.mem_toFinset.mpr hrO] using this
            omega
          · by_contra hne0
            have hrm : r ∈ m.primeFactors := by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne0
            have hrp := Nat.prime_of_mem_primeFactors hrm
            have hrd_m : r ∣ m := Nat.dvd_of_mem_primeFactors hrm
            have hrd_O : r ∣ O.prod := hrd_m.trans hm_dvd_O
            obtain ⟨o, hoO, hro⟩ := hrp.prime.dvd_prod_iff.mp hrd_O
            have hreq : r = o := ((hOpr o hoO).1.dvd_iff_eq hrp.ne_one).mp hro |>.symm
            have hrd_1p : r ∣ 1 + p := hrd_m.trans ⟨2 ^ e * q ^ t, by rw [← hm_eq_1p]; ring⟩
            exact hrOsub (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hreq ▸ hoO, decide_eq_true hrd_1p⟩))
        have ht_le : t ≤ j_rem := by
          have hqt : q ^ t ∣ 1 + p := ⟨2 ^ e * m, by rw [← hm_eq_1p]; ring⟩
          have hqt_rhs : q ^ t ∣ 2 ^ a * q ^ j_rem * O.prod * ∏ r ∈ R, r := hqt.trans h1p_dvd_rhs
          have hcop2 : Nat.Coprime (q ^ t) (2 ^ a) :=
            ((inv.hq.coprime_iff_not_dvd.mpr fun h => inv.hq2 ((Nat.prime_two.dvd_iff_eq inv.hq.ne_one).mp h).symm).pow_left t).pow_right a
          have hcopO : Nat.Coprime (q ^ t) O.prod := by
            rw [list_prod_eq_toFinset_prod inv.hO_nodup]
            exact (Nat.coprime_prod_right_iff.mpr fun o ho =>
              inv.hq.coprime_iff_not_dvd.mpr fun h =>
                (hOpr o (List.mem_toFinset.mp ho)).2.2.1
                  (((hOpr o (List.mem_toFinset.mp ho)).1.dvd_iff_eq inv.hq.ne_one).mp h)).pow_left t
          have hcopR : Nat.Coprime (q ^ t) (∏ r ∈ R, r) :=
            (Nat.coprime_prod_right_iff.mpr fun r hr =>
              inv.hq.coprime_iff_not_dvd.mpr fun h => (inv.hS' r (Finset.mem_sdiff.mp hr).1).2.2.1 (((inv.hS' r (Finset.mem_sdiff.mp hr).1).1.dvd_iff_eq inv.hq.ne_one).mp h)).pow_left t
          have hrhs_re : 2 ^ a * q ^ j_rem * O.prod * ∏ r ∈ R, r = (2 ^ a * O.prod * ∏ r ∈ R, r) * q ^ j_rem := by ring
          rw [hrhs_re] at hqt_rhs
          have hqt_qj := ((hcop2.mul_right hcopO).mul_right hcopR).dvd_of_dvd_mul_left hqt_rhs
          exact (Nat.pow_dvd_pow_iff_le_right inv.hq.one_lt).mp hqt_qj
        have hOsub_mem : O_sub ∈ sublistsLe ((M + 1) / 2) 1 O := by
          refine filter_mem_sublistsLe ((M + 1) / 2) (fun o => decide (o ∣ 1 + p)) O 1
            (fun o ho => (hOpr o ho).1.pos) ?_
          have hm1 : 2 ^ e ≥ 2 := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) he1
          have hqt1 : q ^ t ≥ 1 := Nat.one_le_pow t q inv.hq.pos
          have h2O : 2 * O_sub.prod ≤ 2 ^ e * q ^ t * O_sub.prod :=
            Nat.mul_le_mul_right _ (by nlinarith)
          rw [hm_eq_Osub] at hm_eq_1p
          change 1 * O_sub.prod ≤ (M + 1) / 2
          omega
        have he_lt : e < Nat.log2 (M + 1) + 2 := by
          by_contra! hge
          have : 2 ^ (Nat.log2 (M + 1) + 2) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hge
          have hm1 : q ^ t * m ≥ 1 := mul_pos (pow_pos inv.hq.pos _) (Nat.ordCompl_pos q (Nat.ordCompl_pos 2 (by omega)).ne')
          have : 2 ^ e ≤ 2 ^ e * (q ^ t * m) := Nat.le_mul_of_pos_right _ hm1
          rw [mul_assoc] at hm_eq_1p
          omega
        simp only [List.all_eq_true, List.mem_range] at hAll
        have h_item := hAll O_sub hOsub_mem t (by omega)
        have hbase_le : 2 * (q ^ t * O_sub.prod) ≤ M + 1 := by
          have hm1 : 2 ^ e ≥ 2 := (by decide : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by decide) he1
          have h2b : 2 * (q ^ t * O_sub.prod) ≤ 2 ^ e * (q ^ t * O_sub.prod) := Nat.mul_le_mul_right _ hm1
          rw [hm_eq_Osub, mul_assoc] at hm_eq_1p
          omega
        simp only [show ¬ M + 1 < 2 * (q ^ t * O_sub.prod) by omega, ↓reduceIte,
          List.all_eq_true, List.mem_map, List.mem_range, forall_exists_index, and_imp] at h_item
        have he_step := h_item e (e - 1) (by omega) (by omega)
        have hval_eq : 2 ^ e * (q ^ t * O_sub.prod) = 1 + p := by
          rw [← hm_eq_Osub]; linarith [hm_eq_1p]
        rw [hval_eq] at he_step
        have hval_range : ¬ (1 + p < N + 1 ∨ M + 1 < 1 + p) := by omega
        simp only [hval_range, ↓reduceIte, Nat.add_sub_cancel_left] at he_step
        have hpnforb : ((q :: T ++ U).contains p) = false := by
          simp only [List.contains_eq_mem, decide_eq_false_iff_not, List.mem_cons, List.mem_append, not_or]
          exact ⟨⟨hpq, hpnT⟩, fun hu => hpnU (List.mem_toFinset.mpr hu)⟩
        have hmod3_ok : (isOnly3 q U O N && p % 3 != 1) = false := by
          by_cases h3 : isOnly3 q U O N = true
          · simp [h3, only3_sound inv inv.hR_ge h3 p hpR]
          · simp [Bool.eq_false_iff.mpr h3]
        simp only [hpnforb, hmod3_ok, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at he_step
        rcases he_step with hnp | hany
        · exact not_prime_of_isNotPrime hnp hpp
        · obtain ⟨ch_tuple, hch_mem, hmatch⟩ := List.any_eq_true.mp hany
          rcases ch_tuple with ⟨p', usedO, vp2, vpq, ch⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
          obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := hmatch
          have ⟨_, hch_ver⟩ := verifyList_mem hCh hch_mem
          have hsz := sizeOf_cert_lt_list hch_mem
          -- Construct child ResInv
          have hp_nO : p ∉ O := fun h => hpnU (inv.hO_sub (List.mem_toFinset.mpr h))
          have hO_rem_nodup : (O.filter (fun o => !O_sub.contains o)).Nodup := inv.hO_nodup.filter _
          have hpnOrem : p ∉ O.filter (fun o => !O_sub.contains o) := fun h => hp_nO (List.mem_filter.mp h).1
          have hR_erase : S' \ (p :: U).toFinset = R.erase p := by
            ext x; simp only [R, Finset.mem_sdiff, Finset.mem_erase, List.toFinset_cons, Finset.mem_insert, not_or]
            tauto
          have hO_split : O.prod = O_sub.prod * (O.filter (fun o => !O_sub.contains o)).prod := by
            have hcongr : O.filter (fun o => !O_sub.contains o) = O.filter (fun o => !decide (o ∣ 1 + p)) := by
              refine List.filter_congr fun o ho => ?_
              simp [O_sub, ho]
            rw [hcongr]
            have := list_prod_filter_mul_not O (fun o => decide (o ∣ 1 + p)) id
            simpa [O_sub, List.map_id] using this.symm
          have hbal_child : (2 ^ a + 1) * (∏ x ∈ S' \ (p :: U).toFinset, (1 + x)) * 2 ^ (K + e) =
              2 ^ a * q ^ (j_rem - t) * (p :: O.filter (fun o => !O_sub.contains o)).prod * (∏ x ∈ S' \ (p :: U).toFinset, x) := by
            rw [hR_erase]
            have hpos_cancel : 0 < q ^ t * O_sub.prod :=
              mul_pos (pow_pos inv.hq.pos _) (List.prod_pos fun o ho => (hOpr o (List.mem_filter.mp ho).1).1.pos)
            refine Nat.eq_of_mul_eq_mul_left hpos_cancel ?_
            have h1p_prod : ∏ x ∈ R, (1 + x) = (1 + p) * ∏ x ∈ R.erase p, (1 + x) :=
              (Finset.mul_prod_erase R (fun x => 1 + x) hpR).symm
            have hp_prod : ∏ x ∈ R, x = p * ∏ x ∈ R.erase p, x :=
              (Finset.mul_prod_erase R (fun x => x) hpR).symm
            have hqpow : q ^ j_rem = q ^ t * q ^ (j_rem - t) := by rw [← pow_add]; congr 1; omega
            calc (q ^ t * O_sub.prod) * ((2 ^ a + 1) * (∏ x ∈ R.erase p, (1 + x)) * 2 ^ (K + e))
                = (2 ^ a + 1) * ((2 ^ e * q ^ t * O_sub.prod) * ∏ x ∈ R.erase p, (1 + x)) * 2 ^ K := by
                    rw [pow_add]; ring
              _ = (2 ^ a + 1) * ((1 + p) * ∏ x ∈ R.erase p, (1 + x)) * 2 ^ K := by rw [mul_assoc (2 ^ e), hval_eq]
              _ = (2 ^ a + 1) * (∏ x ∈ R, (1 + x)) * 2 ^ K := by rw [h1p_prod]
              _ = 2 ^ a * q ^ j_rem * O.prod * (∏ x ∈ R, x) := inv.hbal
              _ = 2 ^ a * (q ^ t * q ^ (j_rem - t)) * (O_sub.prod * (O.filter (fun o => !O_sub.contains o)).prod) *
                    (p * ∏ x ∈ R.erase p, x) := by rw [hqpow, hO_split, hp_prod]
              _ = (q ^ t * O_sub.prod) * (2 ^ a * q ^ (j_rem - t) * (p :: O.filter (fun o => !O_sub.contains o)).prod *
                    (∏ x ∈ R.erase p, x)) := by simp only [List.prod_cons]; ring
          have inv_child : ResInv q T (p :: U) (p :: O.filter (fun o => !O_sub.contains o)) (K + e) (j_rem - t) (p + 1) a S' :=
            { ha40 := inv.ha40
              hq := inv.hq
              hq2 := inv.hq2
              hS' := inv.hS'
              hU_sub := by
                intro x hx
                simp only [List.toFinset_cons, Finset.mem_insert] at hx
                rcases hx with rfl | hxU
                · exact hpS
                · exact inv.hU_sub hxU
              hR_ge := by
                intro x hx
                rw [hR_erase] at hx
                have hxp := Finset.ne_of_mem_erase hx
                have hxle := Finset.min'_le R x (Finset.mem_of_mem_erase hx)
                omega
              hO_nodup := List.nodup_cons.mpr ⟨hpnOrem, hO_rem_nodup⟩
              hO_sub := by
                intro x hx
                simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_filter] at hx ⊢
                rcases hx with rfl | ⟨hxO, _⟩
                · exact Or.inl rfl
                · exact Or.inr (List.mem_toFinset.mp (inv.hO_sub (List.mem_toFinset.mpr hxO)))
              hbal := hbal_child }
          exact verify_sound ch hch_ver inv_child
termination_by c => sizeOf c
decreasing_by
  exact Nat.lt_of_lt_of_le hsz (by simp [Cert.branch.sizeOf_spec])

/- ### Part D: Concrete core stripping & Tier 1 certificates -/

private lemma prime_pow_eq_iff {q k q₀ k₀ : ℕ} (hq : q.Prime) (hq₀ : q₀.Prime)
    (hk : 2 ≤ k) (_hk₀ : 2 ≤ k₀) (heq : q ^ k = q₀ ^ k₀) : q = q₀ ∧ k = k₀ := by
  have hd : q ∣ q₀ ^ k₀ := by rw [← heq]; exact dvd_pow_self q (by omega)
  have hqq0 : q = q₀ := ((hq₀.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hd)).symm
  subst hqq0
  exact ⟨rfl, Nat.pow_right_injective hq.one_lt heq⟩

private def checkChainRec (sources : List ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest => sources.any (fun s => decide (p ∣ s)) && checkChainRec ((1 + p) :: sources) rest

private def allDistinct : List ℕ → Bool
  | [] => true
  | a :: t => !t.contains a && allDistinct t

private def checkStrip (q k k₀ j : ℕ) (T : List ℕ) : Bool :=
  allDistinct T &&
  decide (1 ≤ k₀) &&
  T.all (fun p => decide (3 ≤ p ∧ p ≠ q)) &&
  checkChainRec [1 + q ^ k] T &&
  decide (q ^ j * ((1 + q ^ k) * (T.map (· + 1)).prod) = 2 ^ k₀ * q ^ k * T.prod)

private lemma nodup_of_allDistinct : ∀ {l : List ℕ}, allDistinct l = true → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp only [allDistinct, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_allDistinct h.2⟩

private lemma chain_sub_S {q k a : ℕ} {S : Finset ℕ} (hq : q.Prime)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ p ∣ 2 ^ a * q ^ k)
    (heq : (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p) :
    ∀ (T sources : List ℕ),
      (∀ s ∈ sources, s ∣ (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (1 + p)) →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      checkChainRec sources T = true →
      ∀ p ∈ T, p ∈ S := by
  intro T
  induction T with
  | nil => intro _ _ _ _ p hp; cases hp
  | @cons p rest ih =>
    intro sources hsrc hTp hrec x hx
    simp only [checkChainRec, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at hrec
    obtain ⟨⟨s, hs, hps⟩, hrest⟩ := hrec
    have hp_info := hTp p List.mem_cons_self
    have hpS : p ∈ S :=
      mem_S_of_dvd_lhs hq (fun u hu => ⟨(hS u hu).1, (hS u hu).2.2.2⟩) heq
        hp_info.1 hp_info.2.1 hp_info.2.2 (hps.trans (hsrc s hs))
    rcases List.mem_cons.mp hx with rfl | hxrest
    · exact hpS
    · refine ih ((1 + p) :: sources) ?_ (fun r hr => hTp r (List.mem_cons_of_mem p hr)) hrest x hxrest
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hus
      · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun v => 1 + v) hpS) _
      · exact hsrc u hus

private lemma finite_of_concrete_cert {q k : ℕ} (k₀ j : ℕ) (T_strip T_cert : List ℕ) (cert : Cert)
    (hq : q.Prime) (hq2 : q ≠ 2) (hk2 : 2 ≤ k)
    (hT_prime : ∀ p ∈ T_strip, p.Prime)
    (hstrip : checkStrip q k k₀ j T_strip = true)
    (hsub : ∀ p ∈ T_cert, p ∈ T_strip)
    (hcert : verify q T_cert [] [] (k₀ - 1) j 3 cert = true) :
    {a : ℕ | let b := 2 ^ a * q ^ k
             let u := ∏ r ∈ b.primeFactors, (1 + r ^ b.factorization r)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite := by
  classical
  simp only [checkStrip, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hstrip
  obtain ⟨⟨⟨⟨hdist, hk₀1⟩, hTb⟩, hchain⟩, hid⟩ := hstrip
  have hT_nodup := nodup_of_allDistinct hdist
  have hT_info : ∀ p ∈ T_strip, p.Prime ∧ p ≠ 2 ∧ p ≠ q := fun p hp => by
    have hb := hTb p hp
    exact ⟨hT_prime p hp, by omega, hb.2⟩
  refine (Finset.range 40).finite_toSet.subset fun a ha => ?_
  by_cases hlt : a < 40
  · exact Finset.mem_coe.mpr (Finset.mem_range.mpr hlt)
  · exfalso
    have ha40 : 40 ≤ a := by omega
    obtain ⟨ha5, S, _, _, hS, heq⟩ := ha
    have hS' : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ ¬ p ∣ 2 ^ a * q ^ k := fun p hp => by
      obtain ⟨hpp, hpnd⟩ := hS p hp
      have hp2 : p ≠ 2 := by intro h; rw [h] at hpnd; exact hpnd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
      have hpq : p ≠ q := by intro h; rw [h] at hpnd; exact hpnd (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)
      exact ⟨hpp, hp2, hpq, hpnd⟩
    have heq' : (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p := by
      rw [u_eq_of_single_prime_power (by omega) hq hq2 (by omega)] at heq
      calc (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (1 + p) = 2 * (2 ^ a * q ^ k) * ∏ p ∈ S, p := heq
        _ = 2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p := by rw [pow_succ]; ring
    have hTS : T_strip.toFinset ⊆ S := by
      intro p hp
      exact chain_sub_S hq hS' heq' T_strip [1 + q ^ k]
        (fun s hs => by
          rcases List.mem_singleton.mp hs with rfl
          exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
        hT_info hchain p (List.mem_toFinset.mp hp)
    set S' := S \ T_strip.toFinset
    have hbal_S' : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) * 2 ^ (k₀ - 1) =
        2 ^ a * q ^ j * ([] : List ℕ).prod * (∏ p ∈ S', p) := by
      have hprod1 : ∏ p ∈ S, (1 + p) = (T_strip.map (· + 1)).prod * ∏ p ∈ S', (1 + p) := by
        rw [← Finset.prod_sdiff hTS, mul_comm, ← list_map_prod_eq_toFinset_prod (fun p => 1 + p) hT_nodup]
        congr 1; exact congrArg List.prod (List.map_congr_left fun p _ => add_comm 1 p)
      have hprod2 : ∏ p ∈ S, p = T_strip.prod * ∏ p ∈ S', p := by
        rw [← Finset.prod_sdiff hTS, mul_comm, ← list_prod_eq_toFinset_prod hT_nodup]
      have hcancel_pos : 0 < 2 * q ^ k * T_strip.prod :=
        mul_pos (mul_pos (by decide) (pow_pos hq.pos _))
          (List.prod_pos fun p hp => (hT_prime p hp).pos)
      refine Nat.eq_of_mul_eq_mul_left hcancel_pos ?_
      have hk0_eq : 2 ^ k₀ = 2 * 2 ^ (k₀ - 1) := by
        have := pow_succ' (2 : ℕ) (k₀ - 1); rwa [show k₀ - 1 + 1 = k₀ by omega] at this
      have ha1_eq : 2 ^ (a + 1) = 2 * 2 ^ a := pow_succ' 2 a
      calc (2 * q ^ k * T_strip.prod) * ((2 ^ a + 1) * (∏ p ∈ S', (1 + p)) * 2 ^ (k₀ - 1))
          = (q ^ k * T_strip.prod) * (2 ^ k₀ * ((2 ^ a + 1) * ∏ p ∈ S', (1 + p))) := by rw [hk0_eq]; ring
        _ = (2 ^ k₀ * q ^ k * T_strip.prod) * ((2 ^ a + 1) * ∏ p ∈ S', (1 + p)) := by ring
        _ = q ^ j * ((1 + q ^ k) * (T_strip.map (· + 1)).prod) * ((2 ^ a + 1) * ∏ p ∈ S', (1 + p)) := by rw [← hid]
        _ = q ^ j * ((2 ^ a + 1) * (1 + q ^ k) * ((T_strip.map (· + 1)).prod * ∏ p ∈ S', (1 + p))) := by ring
        _ = q ^ j * ((2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (1 + p)) := by rw [← hprod1]
        _ = q ^ j * (2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p) := by rw [heq']
        _ = q ^ j * (2 * 2 ^ a * q ^ k * (T_strip.prod * ∏ p ∈ S', p)) := by rw [ha1_eq, hprod2]
        _ = (2 * q ^ k * T_strip.prod) * (2 ^ a * q ^ j * ([] : List ℕ).prod * ∏ p ∈ S', p) := by
            simp only [List.prod_nil]; ring
    have inv0 : ResInv q T_cert [] [] (k₀ - 1) j 3 a S' :=
      { ha40 := ha40
        hq := hq
        hq2 := hq2
        hS' := fun p hp => by
          obtain ⟨hpS, hpnT⟩ := Finset.mem_sdiff.mp hp
          have hs := hS' p hpS
          exact ⟨hs.1, hs.2.1, hs.2.2.1, fun hcertT => hpnT (List.mem_toFinset.mpr (hsub p hcertT))⟩
        hU_sub := fun x hx => by simp at hx
        hR_ge := fun p hp => by
          have hpS := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
          have := (hS' p hpS).1.two_le; have := (hS' p hpS).2.1; omega
        hO_nodup := List.nodup_nil
        hO_sub := fun x hx => by simp at hx
        hbal := by simpa using hbal_S' }
    exact verify_sound cert hcert inv0


private def cert_199_2 : Cert :=
.branch 7 [397,6367] 6367 [] [] [(7,[],3,0,.branch 13 [397,6367] 6367 [97] [] [(13,[7],1,0,.pruneDelta)])]

private def cert_139_2 : Cert :=
.branch 7 [277,4447] 4447 [] [] [(7,[],3,0,.branch 127 [277,4447] 4447 [181] [] [(13,[7],1,0,.pruneDelta),(31,[],5,0,.pruneDelta),(127,[],7,0,.pruneGraham [277,4447] 4447 [1777,
181] [])])]

private def cert_3_3 : Cert :=
.branch 5 [11,17,23] 23 [] [] [(5,[],1,1,.branch 17 [23,47] 47 [19] [] [(11,[],2,1,.branch 23 [47] 47 [43,29] [] [(19,[5],2,0,.branch 31 [47] 47 [37,43] [] [(23,[],3,1,.branch 31 
[] 32 [137,37,43] [] [(31,[],5,0,.branch 37 [] 38 [61,137,113,43] [] [(37,[19],1,0,.branch 61 [] 62 [73,433,137,109] [] [(43,[11],2,0,.branch 61 [] 62 [257,73,433,137] [] [(61,
[31],1,0,.branch 73 [] 74 [487,257,443,137] [] [(73,[37],1,0,.pruneGraham [] 74 [1021,487,257,137] [])])]),(61,[31],1,0,.pruneGraham [] 62 [487,73,137,109] [])])])]),(31,[],5,0,
.branch 37 [47] 47 [61,113,43] [] [(37,[19],1,0,.branch 43 [47] 47 [73,61,109] [] [(43,[11],2,0,.branch 47 [191] 191 [257,73,61] [] [(47,[],4,1,.pruneGraham [] 48 [281,257,73,61] 
[])])])])]),(23,[],3,1,.pruneGraham [] 24 [137,43,29] [])]),(17,[],1,2,.pruneGraham [] 18 [67,19] [])])]

private lemma finite_199_2 :
    {a : ℕ | let b := 2 ^ a * 199 ^ 2
             let u := ∏ r ∈ b.primeFactors, (1 + r ^ b.factorization r)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite := by
  refine finite_of_concrete_cert 16 2 [19801, 9901, 4951, 619, 5, 31, 3] [19801, 9901, 4951, 619, 5, 31, 3]
    cert_199_2 (by norm_num) (by decide) (by decide) ?_ (by decide +kernel) (fun _ h => h) (by decide +kernel)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma finite_139_2 :
    {a : ℕ | let b := 2 ^ a * 139 ^ 2
             let u := ∏ r ∈ b.primeFactors, (1 + r ^ b.factorization r)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite := by
  refine finite_of_concrete_cert 15 2 [9661, 4831, 151, 19, 5, 3] [9661, 4831, 151, 19, 5, 3]
    cert_139_2 (by norm_num) (by decide) (by decide) ?_ (by decide +kernel) (fun _ h => h) (by decide +kernel)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

private lemma finite_3_3 :
    {a : ℕ | let b := 2 ^ a * 3 ^ 3
             let u := ∏ r ∈ b.primeFactors, (1 + r ^ b.factorization r)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite := by
  refine finite_of_concrete_cert 5 3 [7] [7]
    cert_3_3 (by norm_num) (by decide) (by decide) ?_ (by decide +kernel) (fun _ h => h) (by decide +kernel)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl; norm_num

private lemma finite_3_4 :
    {a : ℕ | let b := 2 ^ a * 3 ^ 4
             let u := ∏ r ∈ b.primeFactors, (1 + r ^ b.factorization r)
             5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
               (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
               u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}.Finite := by
  refine finite_of_concrete_cert 5 3 [41, 7] [7]
    cert_3_3 (by norm_num) (by decide) (by decide) ?_ (by decide +kernel) ?_ (by decide +kernel)
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp ⊢
    right; exact hp

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1.H2 := by
  intro h1 h2 c hc_odd hc_pow hc_card hc_ne9
  classical
  have hc0 : c ≠ 0 := hc_odd.pos.ne'
  obtain ⟨q, hq_pf⟩ := Finset.card_eq_one.mp hc_card
  have hq_mem : q ∈ c.primeFactors := by rw [hq_pf]; exact Finset.mem_singleton_self q
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq2 : q ≠ 2 := by
    intro h2q
    have h2c : 2 ∣ c := h2q ▸ Nat.dvd_of_mem_primeFactors hq_mem
    obtain ⟨m, hm⟩ := hc_odd
    omega
  set k := c.factorization q
  have hk2 : 2 ≤ k := hc_pow q hq_mem
  have hc_eq : c = q ^ k := by
    have hprod := Nat.prod_factorization_pow_eq_self hc0
    rw [Finsupp.prod, Nat.support_factorization, hq_pf, Finset.prod_singleton] at hprod
    exact hprod.symm
  rw [hc_eq]
  by_cases hclosed : q ^ k ∈ ({27, 81, 19321, 39601} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hclosed
    rcases hclosed with heq27 | heq81 | heq19321 | heq39601
    · obtain ⟨hq_eq, hk_eq⟩ := prime_pow_eq_iff hq (by norm_num) hk2 (by decide : 2 ≤ 3) (heq27.trans (by norm_num : 27 = 3 ^ 3))
      rw [hq_eq, hk_eq]; exact finite_3_3
    · obtain ⟨hq_eq, hk_eq⟩ := prime_pow_eq_iff hq (by norm_num) hk2 (by decide : 2 ≤ 4) (heq81.trans (by norm_num : 81 = 3 ^ 4))
      rw [hq_eq, hk_eq]; exact finite_3_4
    · obtain ⟨hq_eq, hk_eq⟩ := prime_pow_eq_iff hq (by norm_num) hk2 (by decide : 2 ≤ 2) (heq19321.trans (by norm_num : 19321 = 139 ^ 2))
      rw [hq_eq, hk_eq]; exact finite_139_2
    · obtain ⟨hq_eq, hk_eq⟩ := prime_pow_eq_iff hq (by norm_num) hk2 (by decide : 2 ≤ 2) (heq39601.trans (by norm_num : 39601 = 199 ^ 2))
      rw [hq_eq, hk_eq]; exact finite_199_2
  · have hqkn9 : q ^ k ≠ 9 := hc_eq ▸ hc_ne9
    set A_sol := {a : ℕ | let b := 2 ^ a * q ^ k
                          let u := ∏ r ∈ b.primeFactors, (1 + r ^ b.factorization r)
                          5 ≤ a ∧ ∃ S : Finset ℕ, 4 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
                            (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
                            u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p}
    by_cases hempty : A_sol = ∅
    · rw [hempty]; exact Set.finite_empty
    obtain ⟨T, k₀, j, hT_ne, hT_pr, hP0_T, hT_cl, hk0_ge2, hT_id, hstrip_big, hbig_props⟩ :=
      forced_closure_strip_with_T hq hq2 hk2 (Set.nonempty_iff_ne_empty.mpr hempty)
    set A_big : Set ℕ := {a ∈ A_sol | k₀ ≤ a}
    have hsub_union : A_sol ⊆ (Finset.range k₀ : Set ℕ) ∪ A_big := fun a ha =>
      if hlt : a < k₀ then Or.inl (Finset.mem_coe.mpr (Finset.mem_range.mpr hlt)) else Or.inr ⟨ha, by omega⟩
    refine ((Finset.range k₀).finite_toSet.union ?_).subset hsub_union
    by_cases hbig_empty : A_big = ∅
    · rw [hbig_empty]; exact Set.finite_empty
    obtain ⟨hwindow, hj1⟩ := hbig_props (Set.nonempty_iff_ne_empty.mpr hbig_empty)
    set A₁ : Set ℕ := {a ∈ A_big | ¬ q ∣ 2 ^ a + 1}
    set A₂ : Set ℕ := {a ∈ A_big | q ∣ 2 ^ a + 1}
    have hbig_split : A_big ⊆ A₁ ∪ A₂ := fun a ha =>
      if hq_dvd : q ∣ 2 ^ a + 1 then Or.inr ⟨ha, hq_dvd⟩ else Or.inl ⟨ha, hq_dvd⟩
    refine Set.Finite.subset (Set.Finite.union ?_ ?_) hbig_split
    · -- Case 1: ¬ q ∣ 2 ^ a + 1
      let W₁ : ℚ :=
        ((2048 : ℚ) / 2047) *
          (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => m ≠ q ∧ m ∉ T),
            (((m : ℚ) + 1) / ((m : ℚ) - 1))) *
          min (((q : ℚ) / ((q : ℚ) - 1)) ^ j)
            (if q % 3 = 2 ∧ 5 ≤ q then (((2 * (q : ℚ)) / (2 * (q : ℚ) - 1)) ^ j)
             else if q % 3 = 1 ∧ 7 ≤ q ∧ 2 ≤ j then
               ((q : ℚ) / ((q : ℚ) - 1)) * ((4 * (q : ℚ)) / (4 * (q : ℚ) - 1)) *
                 ((((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) + 1) /
                   (((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) - 1)) ^ (j - 2)
             else ∏ t ∈ Finset.Icc 1 j, ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2)))
      by_cases hW1 : W₁ < (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)
      · refine finite_of_weight_lt hk0_ge2 hW1 fun a ha => ?_
        obtain ⟨⟨ha_sol, ha_ge⟩, hnq⟩ := ha
        obtain ⟨S', _, _, hS', _, _, _, hbal⟩ := hstrip_big a ha_sol ha_ge
        refine ⟨ha_ge, S', fun p hp => let h := hS' p hp; ⟨h.1, h.2.1, h.2.2.1⟩, hbal, ?_⟩
        simpa [W₁] using graham_T_weight_ceiling hq hq2 (Nat.zero_le _) hS' hbal
      · have hW1_ge : (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤ W₁ := not_lt.mp hW1
        refine (h1 q k k₀ j T hq hq2 hk2 hqkn9 hclosed hT_ne hT_pr hP0_T hT_cl hk0_ge2 hj1 hwindow hT_id hW1_ge).subset ?_
        intro a ⟨⟨ha_sol, ha_ge⟩, hnq⟩
        obtain ⟨S', hS'_card1, hS'_card2, hS', hnot_T, hord_dvd, hsq_ord, hbal⟩ := hstrip_big a ha_sol ha_ge
        have ha5 : 5 ≤ a := ha_sol.1
        have hord_eq : ordCompl[q] (2 ^ a + 1) = 2 ^ a + 1 := by
          have h0 : (2 ^ a + 1).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hnq
          show (2 ^ a + 1) / q ^ (2 ^ a + 1).factorization q = 2 ^ a + 1
          rw [h0, pow_zero, Nat.div_one]
        have hqj_dvd : q ^ j ∣ ∏ p ∈ S', (1 + p) := by
          have h1 : q ^ j ∣ (2 ^ a + 1) * ∏ p ∈ S', (1 + p) := by rw [hbal]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
          exact ((hq.coprime_iff_not_dvd.mpr hnq).pow_left _).dvd_of_dvd_mul_left h1
        exact ⟨ha5, ha_ge, hnq, hord_eq ▸ hsq_ord, hnot_T, S', hS'_card1, hS'_card2, hS',
          hord_eq ▸ hord_dvd, hqj_dvd, hbal⟩
    · -- Case 2: q ∣ 2 ^ a + 1
      by_cases heven_ord : Even (orderOf (2 : ZMod q))
      · set d := orderOf (2 : ZMod q) / 2
        set v₀ := (2 ^ d + 1).factorization q
        set D₀ := ordCompl[q] (2 ^ d + 1)
        by_cases hcond : v₀ ≤ j ∧ Squarefree D₀ ∧ (∀ r ∈ T, ¬ r ∣ D₀)
        · obtain ⟨hv0_le, hD0_sqf, hD0_T⟩ := hcond
          let W₂ : ℚ :=
            ((2048 : ℚ) / 2047) *
              (∏ m ∈ (({3, 7, 31, 127} : Finset ℕ).filter fun m => m ≠ q ∧ m ∉ T),
                (((m : ℚ) + 1) / ((m : ℚ) - 1))) *
              min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
                (if q % 3 = 2 ∧ 5 ≤ q then (((2 * (q : ℚ)) / (2 * (q : ℚ) - 1)) ^ (j - v₀))
                 else if q % 3 = 1 ∧ 7 ≤ q ∧ 2 ≤ j - v₀ then
                   ((q : ℚ) / ((q : ℚ) - 1)) * ((4 * (q : ℚ)) / (4 * (q : ℚ) - 1)) *
                     ((((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) + 1) /
                       (((min (32 * q - 1) (2 * q ^ 2 - 1) : ℕ) : ℚ) - 1)) ^ (j - v₀ - 2)
                 else ∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2)))
          by_cases hW2 : W₂ < (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1)
          · refine finite_of_weight_lt hk0_ge2 hW2 fun a ha => ?_
            obtain ⟨⟨ha_sol, ha_ge⟩, hq_dvd⟩ := ha
            obtain ⟨S', _, _, hS', _, _, _, hbal⟩ := hstrip_big a ha_sol ha_ge
            obtain ⟨m, hm, rfl⟩ := (dvd_two_pow_add_one_iff_exists_odd_mul hq hq2 heven_ord).mp hq_dvd
            have hv0_a : v₀ ≤ (2 ^ (d * m) + 1).factorization q := lte_ge_of_odd_mul hq hm
            refine ⟨ha_ge, S', fun p hp => let h := hS' p hp; ⟨h.1, h.2.1, h.2.2.1⟩, hbal, ?_⟩
            exact graham_T_weight_ceiling hq hq2 hv0_a hS' hbal
          · have hW2_ge : (q : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤ W₂ := not_lt.mp hW2
            refine (h2 q k k₀ j T hq hq2 hk2 hqkn9 hclosed hT_ne hT_pr hP0_T hT_cl hk0_ge2 hj1 hwindow hT_id
              heven_ord hv0_le hD0_sqf hD0_T hW2_ge).subset ?_
            intro a ⟨⟨ha_sol, ha_ge⟩, hq_dvd⟩
            obtain ⟨S', hS'_card1, hS'_card2, hS', hnot_T, hord_dvd, hsq_ord, hbal⟩ := hstrip_big a ha_sol ha_ge
            have hfac_q : (2 ^ a + 1).factorization q ≤ j := by
              have hfb := factorization_q_balance hq hq2 (fun p hp => let h := hS' p hp; ⟨h.1, h.2.1, h.2.2.1⟩) hbal
              omega
            exact ⟨ha_sol.1, ha_ge, hq_dvd, hfac_q, hsq_ord, hnot_T, S', hS'_card1, hS'_card2, hS', hord_dvd, hbal⟩
        · rw [show A₂ = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun a ha => by
            obtain ⟨⟨ha_sol, ha_ge⟩, hq_dvd⟩ := ha
            obtain ⟨S', _, _, hS', hnot_T, hord_dvd, hsq_ord, hbal⟩ := hstrip_big a ha_sol ha_ge
            obtain ⟨m, hm, rfl⟩ := (dvd_two_pow_add_one_iff_exists_odd_mul hq hq2 heven_ord).mp hq_dvd
            have hv0_a : v₀ ≤ (2 ^ (d * m) + 1).factorization q := lte_ge_of_odd_mul hq hm
            have hfb : (2 ^ (d * m) + 1).factorization q ≤ j := by
              have hb := factorization_q_balance hq hq2 (fun p hp => let h := hS' p hp; ⟨h.1, h.2.1, h.2.2.1⟩) hbal
              change (2 ^ (d * m) + 1).factorization q + ∑ p ∈ S', (1 + p).factorization q = j at hb
              omega
            have hD0_dvd_ord : D₀ ∣ ordCompl[q] (2 ^ (d * m) + 1) := ordCompl_dvd_of_odd_mul hq hm
            have hD0_sq : Squarefree D₀ := hsq_ord.squarefree_of_dvd hD0_dvd_ord
            have hD0_not_T : ∀ r ∈ T, ¬ r ∣ D₀ := fun r hrT hrd =>
              hnot_T r hrT (hrd.trans (hD0_dvd_ord.trans (Nat.ordCompl_dvd _ q)))
            exact hcond ⟨hv0_a.trans hfb, hD0_sq, hD0_not_T⟩]
          exact Set.finite_empty
      · have hodd_ord : Odd (orderOf (2 : ZMod q)) := Nat.not_even_iff_odd.mp heven_ord
        rw [show A₂ = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun a ha =>
          not_dvd_two_pow_add_one_of_odd_orderOf hq hq2 hodd_ord ha.2]
        exact Set.finite_empty

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R4
