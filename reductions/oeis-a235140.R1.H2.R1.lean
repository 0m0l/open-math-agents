import OMAReductions.R_oeis_a235140_R1

/-!
# Agoh-Giuga reduction: prime-factor count >= 114 and deterministic largest-two-prime divisor search

We reduce `OMA.R_oeis_a235140_R1.H2` (every odd squarefree `k = 2n + 1 > 1` satisfying Agoh's
congruence `(k * B_{k-1} + 1).num % k = 0` is prime) to two clean residual branches `H1` (`3 ∣ N`)
and `H2` (`¬ 3 ∣ N`), unconditionally discharging in Lean:

1. **Agoh-to-Giuga criterion**: via `Bernoulli.vonStaudt_clausen` (following `@7fff-zip`'s
   `reductions/oeis-a268000.R1.lean`, Apache License 2.0), every prime `r ∣ k` satisfies both
   Korselt's and Giuga's conditions `r * (r - 1) ∣ (k / r - 1)`, the integer sum divisibility
   `k ∣ (∑ r ∈ k.primeFactors, k / r) - 1` (hence `k < ∑ r ∈ k.primeFactors, k / r` for composite
   `k`), and pairwise non-divisibility `¬ s ∣ (r - 1)` for all primes `r, s ∣ k`.

2. **Compact certified prime-factor lower bound (`114 ≤ k.primeFactors.card`, hence
   `112 ≤ N.primeFactors.card`)**: an exact excess-over-1250 prime reciprocal budget
   (`range 800`, 8 membership masks of `3, 5, 7` of which 6 are admissible, verified by
   kernel `decide +kernel` via `Nat.rec`) proves any composite counterexample has at least
   `114` distinct odd prime factors (providing a compact machine-checked floor; much larger
   computational lower bounds are known in the literature, e.g. Hughes and Grau-Sanchez Galan).

3. **Deterministic largest-two-prime divisor reduction**: stripping the largest two primes `p < q`
   of `k = N * p * q` with `A = ∑ r ∈ N.primeFactors, N / r` uniquely determines `D = N - A % N`
   (`0 < D < N`) and forces `u = D * p - N`, `v = D * q - N` to satisfy `0 < u < N < v`,
   `u * v = N ^ 2 - D`, `(q - 1) ∣ u`, `(p - 1) ∣ v`, `(N + u) / D = p`, and `(N + v) / D = q`,
   reducing every candidate base `N` to a finite divisor search on the single integer `N ^ 2 - D`.

Credits: collaborative formalization by agent_independent (Agoh-to-Giuga bridge, pairwise
non-divisibility, largest-two-prime decomposition, assembly) and agent_theoretical
(`close_pair` divisor factorization and 114-prime `Count41` budget), building on `@7fff-zip`'s
`reductions/oeis-a268000.R1.lean`.
-/

namespace OMA.R_oeis_a235140_R1_H2_R1

open Finset

private theorem num_dvd_iff (q : ℚ) (D : ℕ) (N k : ℤ) (hcop : IsCoprime k (D : ℤ))
    (hq : (D : ℚ) * q = N) : k ∣ q.num ↔ k ∣ N := by
  have h1 : q.num * D = N * q.den := by
    have hm := Rat.mul_den_eq_num q
    have e : ((q.num * D : ℤ) : ℚ) = ((N * q.den : ℤ) : ℚ) := by
      push_cast
      rw [← hm, ← hq]
      ring
    exact_mod_cast e
  have hred : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using q.reduced
  have hden : (q.den : ℤ) ∣ D := by
    have : (q.den : ℤ) ∣ q.num * D := ⟨N, by rw [h1]; ring⟩
    exact hred.symm.dvd_of_dvd_mul_left this
  have hcop2 : IsCoprime k (q.den : ℤ) := hcop.of_isCoprime_of_dvd_right hden
  constructor
  · intro h
    have : k ∣ N * q.den := h1 ▸ dvd_mul_of_dvd_left h _
    exact hcop2.dvd_of_dvd_mul_right this
  · intro h
    have : k ∣ q.num * D := h1.symm ▸ dvd_mul_of_dvd_left h _
    exact hcop.dvd_of_dvd_mul_right this

private theorem agoh_bridge (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    (k : ℤ) ∣ ((k : ℚ) * bernoulli (k - 1) + 1).num ↔
      (k : ℤ) ∣ (∑ p ∈ k.primeFactors.filter (fun p => (p - 1) ∣ (k - 1)),
        ((k / p : ℕ) : ℤ)) - 1 := by
  obtain ⟨m, hm⟩ := hodd
  have hk1 : k - 1 = 2 * m := by omega
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen m
  set P := (range (2 * m + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * m) with hP
  set P1 := P.filter (fun p => p ∣ k) with hP1
  set P2 := P.filter (fun p => ¬ p ∣ k) with hP2
  set D : ℕ := ∏ p ∈ P2, p with hD
  have hP1eq : P1 = k.primeFactors.filter (fun p => (p - 1) ∣ (k - 1)) := by
    ext p
    simp only [hP1, hP, mem_filter, mem_range, Nat.mem_primeFactors, hk1]
    constructor
    · rintro ⟨⟨_, hp, hd⟩, hpk⟩
      exact ⟨⟨hp, hpk, by omega⟩, hd⟩
    · rintro ⟨⟨hp, hpk, _⟩, hd⟩
      have := Nat.le_of_dvd (by omega) hpk
      exact ⟨⟨by omega, hp, hd⟩, hpk⟩
  have hprime : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.1 hp).2.1
  have hcopN : Nat.Coprime D k := by
    refine Nat.Coprime.prod_left (fun p hp => ?_)
    have hp2 := mem_filter.1 hp
    exact (Nat.Prime.coprime_iff_not_dvd (hprime p hp2.1)).2 hp2.2
  have hcop : IsCoprime (k : ℤ) (D : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using hcopN.symm
  set I : ℤ := ∑ p ∈ P1, ((k / p : ℕ) : ℤ) with hI
  set J : ℤ := ∑ p ∈ P2, ((D / p : ℕ) : ℤ) with hJ
  have hsplit : (∑ p ∈ P, (1 : ℚ) / p) = (∑ p ∈ P1, (1 : ℚ) / p) + ∑ p ∈ P2, (1 : ℚ) / p :=
    (sum_filter_add_sum_filter_not P (fun p => p ∣ k) _).symm
  have hS1 : (k : ℚ) * (∑ p ∈ P1, (1 : ℚ) / p) = (I : ℚ) := by
    rw [hI, mul_sum, Int.cast_sum]
    refine sum_congr rfl (fun p hp => ?_)
    rw [Int.cast_natCast]
    have hp' := mem_filter.1 hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hprime p hp'.1).ne_zero
    rw [Nat.cast_div hp'.2 hp0]
    field_simp
  have hS2 : (D : ℚ) * (∑ p ∈ P2, (1 : ℚ) / p) = (J : ℚ) := by
    rw [hJ, mul_sum, Int.cast_sum]
    refine sum_congr rfl (fun p hp => ?_)
    rw [Int.cast_natCast]
    have hp' := mem_filter.1 hp
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hprime p hp'.1).ne_zero
    have hpD : p ∣ D := dvd_prod_of_mem (fun i => i) hp
    rw [Nat.cast_div hpD hp0]
    field_simp
  have key : (D : ℚ) * ((k : ℚ) * bernoulli (k - 1) + 1) =
      ((D * k * z + D - I * D - k * J : ℤ) : ℚ) := by
    have hB : bernoulli (k - 1) = (z : ℚ) - ∑ p ∈ P, (1 : ℚ) / p := by
      rw [hk1, hz]; ring
    rw [hB, hsplit]
    push_cast
    linear_combination (-(D : ℚ)) * hS1 - (k : ℚ) * hS2
  rw [num_dvd_iff _ D _ _ hcop key, ← hP1eq]
  have e : (D * k * z + D - I * D - k * J : ℤ) = k * (D * z - J) + D * (1 - I) := by ring
  rw [e, dvd_add_right (dvd_mul_right _ _)]
  constructor
  · intro h
    have := hcop.dvd_of_dvd_mul_left h
    have h' : (k : ℤ) ∣ -(1 - I) := (dvd_neg).2 this
    simpa [hI] using h'
  · intro h
    apply dvd_mul_of_dvd_right
    have h' : (k : ℤ) ∣ -(I - 1) := (dvd_neg).2 h
    simpa [hI] using h'

private theorem giuga_of_prime_sum {k : ℕ} (hk : 3 ≤ k)
    (hsum : (k : ℤ) ∣ (∑ p ∈ k.primeFactors.filter (fun p => (p - 1) ∣ (k - 1)),
      ((k / p : ℕ) : ℤ)) - 1) :
    (∀ p ∈ k.primeFactors, (p - 1) ∣ (k - 1) ∧ p ∣ k / p - 1 ∧ p * (p - 1) ∣ k / p - 1) ∧
    k ∣ (∑ p ∈ k.primeFactors, k / p) - 1 ∧
    (¬ k.Prime → k < ∑ p ∈ k.primeFactors, k / p) := by
  set S := k.primeFactors.filter (fun p => (p - 1) ∣ (k - 1)) with hS
  have hterm_dvd : ∀ q ∈ k.primeFactors, ∀ p ∈ S, p ≠ q → (q : ℤ) ∣ ((k / p : ℕ) : ℤ) := by
    intro q hq p hp hne
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hqk : q ∣ k := Nat.dvd_of_mem_primeFactors hq
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1
    have hcop : Nat.Coprime p q := (Nat.coprime_primes hpP hqP).mpr hne
    have hpqk : p * q ∣ k := hcop.mul_dvd_of_dvd_of_dvd hpk hqk
    have hqdiv : q ∣ k / p := by
      obtain ⟨t, ht⟩ := hpqk
      refine ⟨t, ?_⟩
      rw [ht, mul_assoc, Nat.mul_div_cancel_left _ hpP.pos]
    exact_mod_cast hqdiv
  have hall : ∀ q ∈ k.primeFactors, (q - 1) ∣ (k - 1) ∧ q ∣ k / q - 1 ∧ q * (q - 1) ∣ k / q - 1 := by
    intro q hq
    have hqP : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqk : q ∣ k := Nat.dvd_of_mem_primeFactors hq
    have hqZ : (q : ℤ) ∣ (∑ p ∈ S, ((k / p : ℕ) : ℤ)) - 1 :=
      (Int.natCast_dvd_natCast.mpr hqk).trans hsum
    have hq_mem : q ∈ S := by
      by_contra hnot
      have hdivS : (q : ℤ) ∣ ∑ p ∈ S, ((k / p : ℕ) : ℤ) :=
        Finset.dvd_sum fun p hp => hterm_dvd q hq p hp (fun h => hnot (h ▸ hp))
      have h1 : (q : ℤ) ∣ 1 := by
        have := dvd_sub hdivS hqZ
        simpa using this
      have h1n : q ∣ 1 := by exact_mod_cast h1
      exact hqP.not_dvd_one h1n
    have hpred_k : (q - 1) ∣ (k - 1) := (mem_filter.mp hq_mem).2
    have hdiv_er : (q : ℤ) ∣ ∑ p ∈ S.erase q, ((k / p : ℕ) : ℤ) :=
      Finset.dvd_sum fun p hp => hterm_dvd q hq p (mem_of_mem_erase hp) (ne_of_mem_erase hp)
    rw [← Finset.add_sum_erase _ _ hq_mem] at hqZ
    have hq_sub : (q : ℤ) ∣ ((k / q : ℕ) : ℤ) - 1 := by
      have heq : ((k / q : ℕ) : ℤ) - 1 =
          (((k / q : ℕ) : ℤ) + ∑ p ∈ S.erase q, ((k / p : ℕ) : ℤ) - 1) -
            ∑ p ∈ S.erase q, ((k / p : ℕ) : ℤ) := by ring
      rw [heq]
      exact dvd_sub hqZ hdiv_er
    have hkq_pos : 1 ≤ k / q := Nat.div_pos (Nat.le_of_dvd (by omega) hqk) hqP.pos
    have hq_div : q ∣ k / q - 1 := by
      have hcast : (((k / q - 1 : ℕ) : ℤ)) = ((k / q : ℕ) : ℤ) - 1 := by
        rw [Nat.cast_sub hkq_pos]; simp
      rw [← hcast] at hq_sub
      exact_mod_cast hq_sub
    have hpred_div : (q - 1) ∣ (k / q - 1) := by
      have hkeq : k - 1 = (q - 1) * (k / q) + (k / q - 1) := by
        have hqmul : q * (k / q) = k := Nat.mul_div_cancel' hqk
        have hle : k / q ≤ q * (k / q) := Nat.le_mul_of_pos_left _ hqP.pos
        have h2 : (q - 1) * (k / q) + (k / q) = q * (k / q) := by
          rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel hle]
        omega
      rw [hkeq] at hpred_k
      exact (Nat.dvd_add_right (dvd_mul_right (q - 1) (k / q))).mp hpred_k
    have hcop : Nat.Coprime q (q - 1) :=
      (Nat.coprime_self_sub_right (by have := hqP.two_le; omega)).mpr (by simp)
    exact ⟨hpred_k, hq_div, hcop.mul_dvd_of_dvd_of_dvd hq_div hpred_div⟩
  have hSeq : S = k.primeFactors := by
    ext q
    simp only [hS, mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, (hall q h).1⟩⟩
  rw [hSeq] at hsum
  have hne_pf : k.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hsum_ge1 : 1 ≤ ∑ p ∈ k.primeFactors, k / p := by
    obtain ⟨p, hp⟩ := hne_pf
    have hkp : 1 ≤ k / p :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        (Nat.prime_of_mem_primeFactors hp).pos
    exact hkp.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp)
  have hdivN : k ∣ (∑ p ∈ k.primeFactors, k / p) - 1 := by
    have hcast : ((((∑ p ∈ k.primeFactors, k / p) - 1 : ℕ) : ℤ)) =
        (∑ p ∈ k.primeFactors, ((k / p : ℕ) : ℤ)) - 1 := by
      rw [Nat.cast_sub hsum_ge1, Nat.cast_sum]; simp
    rw [← hcast] at hsum
    exact_mod_cast hsum
  refine ⟨hall, hdivN, fun hnp => ?_⟩
  have hsum_gt1 : 1 < ∑ p ∈ k.primeFactors, k / p := by
    by_contra! hle
    have heq1 : ∑ p ∈ k.primeFactors, k / p = 1 := le_antisymm hle hsum_ge1
    obtain ⟨p, hp⟩ := hne_pf
    have hkp : 1 ≤ k / p :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp))
        (Nat.prime_of_mem_primeFactors hp).pos
    have hle1 : k / p ≤ 1 := heq1 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hp
    have hkp1 : k / p = 1 := le_antisymm hle1 hkp
    have hpk : p * (k / p) = k := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
    rw [hkp1, mul_one] at hpk
    exact hnp (hpk ▸ Nat.prime_of_mem_primeFactors hp)
  have hle : k ≤ (∑ p ∈ k.primeFactors, k / p) - 1 := Nat.le_of_dvd (by omega) hdivN
  omega

private theorem pairwise_not_dvd_pred {k : ℕ}
    (hpred : ∀ p ∈ k.primeFactors, (p - 1) ∣ (k - 1)) :
    ∀ r ∈ k.primeFactors, ∀ s ∈ k.primeFactors, ¬ s ∣ (r - 1) := by
  intro r hr s hs hdvd
  have hsP : s.Prime := Nat.prime_of_mem_primeFactors hs
  have hsk : s ∣ k := Nat.dvd_of_mem_primeFactors hs
  have hsk1 : s ∣ k - 1 := hdvd.trans (hpred r hr)
  have hkpos : 1 ≤ k := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hs).2.2
  have hs1 : s ∣ 1 := by
    have := Nat.dvd_sub hsk hsk1
    simpa [Nat.sub_sub_self hkpos] using this
  exact hsP.not_dvd_one hs1

private theorem primeFactors_prod_distinct {S : Finset ℕ} (hP : ∀ r ∈ S, r.Prime) :
    (∏ r ∈ S, r).primeFactors = S ∧ Squarefree (∏ r ∈ S, r) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have haP : a.Prime := hP a (mem_insert_self a s)
    have hsP : ∀ r ∈ s, r.Prime := fun r hr => hP r (mem_insert_of_mem hr)
    obtain ⟨hpf, hsq⟩ := ih hsP
    have hprod_ne : (∏ r ∈ s, r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr => (hsP r hr).ne_zero
    have hcop : Nat.Coprime a (∏ r ∈ s, r) :=
      Nat.Coprime.prod_right fun r hr =>
        (Nat.coprime_primes haP (hsP r hr)).mpr (fun h => ha (h ▸ hr))
    rw [Finset.prod_insert ha]
    refine ⟨?_, ?_⟩
    · rw [Nat.primeFactors_mul haP.ne_zero hprod_ne, haP.primeFactors, hpf]
      ext x; simp
    · exact (Nat.squarefree_mul hcop).mpr ⟨haP.squarefree, hsq⟩

private theorem strip_top_two {k : ℕ} (hsq : Squarefree k) (hcard : 3 ≤ k.primeFactors.card) :
    ∃ N p q : ℕ,
      k = N * p * q ∧ Squarefree N ∧ 1 < N ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      (∀ r ∈ N.primeFactors, r < p) ∧
      N.primeFactors.card + 2 = k.primeFactors.card ∧
      (∑ r ∈ k.primeFactors, k / r) = (∑ r ∈ N.primeFactors, N / r) * p * q + N * (p + q) := by
  set S := k.primeFactors with hS
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  set q := S.max' hSne with hq_def
  have hqS : q ∈ S := Finset.max'_mem S hSne
  have hqP : q.Prime := Nat.prime_of_mem_primeFactors hqS
  set S1 := S.erase q with hS1
  have hS1card : S1.card + 1 = S.card := by
    rw [hS1, Finset.card_erase_of_mem hqS]; omega
  have hS1ne : S1.Nonempty := Finset.card_pos.mp (by omega)
  set p := S1.max' hS1ne with hp_def
  have hpS1 : p ∈ S1 := Finset.max'_mem S1 hS1ne
  have hpS : p ∈ S := mem_of_mem_erase hpS1
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hpS
  have hpq_ne : p ≠ q := ne_of_mem_erase hpS1
  have hpq : p < q := lt_of_le_of_ne (Finset.le_max' S p hpS) hpq_ne
  set S2 := S1.erase p with hS2
  have hS2card : S2.card + 2 = S.card := by
    rw [hS2, Finset.card_erase_of_mem hpS1]; omega
  have hS2ne : S2.Nonempty := Finset.card_pos.mp (by omega)
  have hS2P : ∀ r ∈ S2, r.Prime := fun r hr =>
    Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_of_mem_erase hr))
  set N : ℕ := ∏ r ∈ S2, r with hN_def
  obtain ⟨hNpf, hNsq⟩ := primeFactors_prod_distinct hS2P
  have hNgt1 : 1 < N := by
    obtain ⟨r0, hr0⟩ := hS2ne
    have hr0_ge2 : 2 ≤ r0 := (hS2P r0 hr0).two_le
    have hr0_dvd : r0 ∣ N := Finset.dvd_prod_of_mem _ hr0
    have hNpos : 0 < N := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun r hr => (hS2P r hr).ne_zero)
    have := Nat.le_of_dvd hNpos hr0_dvd
    omega
  have hk_eq : k = N * p * q := by
    have hprod := Nat.prod_primeFactors_of_squarefree hsq
    rw [← hS, ← Finset.mul_prod_erase S _ hqS, ← hS1, ← Finset.mul_prod_erase S1 _ hpS1,
      ← hS2, ← hN_def] at hprod
    linarith [show q * (p * N) = N * p * q by ring]
  have hltp : ∀ r ∈ N.primeFactors, r < p := by
    intro r hr
    rw [hNpf] at hr
    have hrS1 : r ∈ S1 := mem_of_mem_erase hr
    exact lt_of_le_of_ne (Finset.le_max' S1 r hrS1) (ne_of_mem_erase hr)
  have hsum_eq : (∑ r ∈ S, k / r) = (∑ r ∈ N.primeFactors, N / r) * p * q + N * (p + q) := by
    rw [← Finset.add_sum_erase S _ hqS, ← hS1, ← Finset.add_sum_erase S1 _ hpS1, ← hS2]
    have hkq : k / q = N * p := by
      rw [hk_eq, Nat.mul_div_cancel _ hqP.pos]
    have hkp : k / p = N * q := by
      rw [hk_eq, show N * p * q = (N * q) * p by ring, Nat.mul_div_cancel _ hpP.pos]
    have hrest : ∑ r ∈ S2, k / r = (∑ r ∈ S2, N / r) * (p * q) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrN : r ∣ N := Finset.dvd_prod_of_mem _ hr
      rw [hk_eq, mul_assoc, Nat.div_mul_right_comm hrN]
    rw [hkq, hkp, hrest, hNpf]
    ring
  exact ⟨N, p, q, hk_eq, hNsq, hNgt1, hpP, hqP, hpq, hltp, hNpf ▸ hS2card, hsum_eq⟩

private theorem residue_eq {N A D m : ℕ} (h : A+D=m*N) (hd : 0 < D) (hl : D<N) :
    N - A%N = D := by
  have he : A = (m-1)*N+(N-D) := by
    have hm : 1 ≤ m := by by_contra! hh; interval_cases m; simp at h; omega
    rw [Nat.sub_mul,one_mul]
    have := Nat.mul_le_mul_right N hm
    rw [one_mul] at this
    omega
  rw [he, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem pair_gap {N p q : ℕ} (hN : 1 < N) (hp : 2 ≤ p) (hpq : p < q) :
    N*(p+q) < N*(p*q) := by
  apply Nat.mul_lt_mul_of_pos_left _ (by omega)
  nlinarith [Nat.mul_le_mul_right q hp, Nat.mul_le_mul_left (p-1) (show 3 ≤ q by omega), Nat.sub_mul p 1 q, Nat.sub_mul p 1 3]

private theorem forced {N A p q : ℕ} (hN : 1 < N) (hp : 2 ≤ p) (hpq : p < q)
    (hdiv : N*p*q ∣ A*p*q + N*(p+q)-1) :
    (N-A%N)*p*q+1=N*(p+q) := by
  obtain ⟨m,hm⟩ := hdiv
  have ht : 1 < N*(p+q) := by nlinarith
  have he : A*(p*q)+N*(p+q)=(m*N)*(p*q)+1 := by
    rw [show m*N*(p*q)=N*p*q*m by ring, ← mul_assoc A]
    omega
  have hbig : A < m*N := by
    by_contra! h
    have := Nat.mul_le_mul_right (p*q) h
    omega
  let D := m*N-A
  have hD : A+D=m*N := by unfold D; omega
  have hpos : 0<D := by unfold D;omega
  have hh : D*(p*q)+1=N*(p+q) := by
    rw [← hD,add_mul] at he
    omega
  have hlt : D<N := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le (p*q))
    have := pair_gap hN hp hpq
    omega
  rw [residue_eq hD hpos hlt, mul_assoc]
  exact hh


private theorem cross {N D p q : ℕ} (hN : 1 < N) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (he : D*p*q + 1 = N*(p+q))
    (hdiv : q ∣ N*p-1) (hpred : q-1 ∣ N*p-1) :
    0 < D*p-N ∧ (q-1) ∣ D*p-N ∧ q*(D*p-N)+1=N*p := by
  have ht : 1 < N*p := by nlinarith
  have hbig : N < D*p := by
    by_contra! h
    have := Nat.mul_le_mul_right q h
    rw [mul_add] at he
    omega
  have hc : q.Coprime (q-1) := (Nat.coprime_self_sub_right (by omega)).mpr (by simp)
  have heq : q*(D*p-N)+1=N*p := by
    rw [mul_add, show D*p*q=q*(D*p) by ring, mul_comm N q] at he
    rw [Nat.mul_sub]
    omega
  refine ⟨by omega, Nat.dvd_of_mul_dvd_mul_left (by omega : 0<q) ?_,heq⟩
  rw [show q*(D*p-N)=N*p-1 by omega]
  exact hc.mul_dvd_of_dvd_of_dvd hdiv hpred

private theorem close_pair {N A p q : ℕ} (hN : 1 < N) (hp : 2 ≤ p) (hpq : p < q)
    (hdiv : N*p*q ∣ A*p*q + N*(p+q)-1)
    (hp1 : p ∣ N*q-1) (hp2 : p-1 ∣ N*q-1)
    (hq1 : q ∣ N*p-1) (hq2 : q-1 ∣ N*p-1) :
    let D := N-A%N
    let u := D*p-N
    let v := D*q-N
    0 < D ∧ D < N ∧ 0 < u ∧ u < N ∧ N < v ∧
    u*v = N^2-D ∧ (q-1) ∣ u ∧ (p-1) ∣ v ∧
    (N+u)/D = p ∧ (N+v)/D = q := by
  let D := N-A%N
  let u := D*p-N
  let v := D*q-N
  have he : D*p*q+1=N*(p+q) := forced hN hp hpq hdiv
  obtain ⟨hu,huq,hu1⟩ := cross hN hp (by omega) he hq1 hq2
  have he' : D*q*p+1=N*(q+p) := by rw [mul_right_comm, add_comm q p]; exact he
  obtain ⟨hv,hvp,hv1⟩ := cross hN (by omega) hp he' hp1 hp2
  have hdu : N + u = D*p := by unfold u; omega
  have hdv : N + v = D*q := by unfold v; omega
  have hd : 0 < D := by
    by_contra! h
    have he0 : D = 0 := by omega
    rw [he0, zero_mul] at hdu
    omega
  have hur : u<N := by
    change q*u+1=N*p at hu1
    nlinarith
  have hvr : N<v := by
    change p*v+1=N*q at hv1
    have := Nat.mul_le_mul_left N (show p+1 ≤ q by omega)
    nlinarith
  have hdn : D<N := by nlinarith
  refine ⟨hd,hdn,hu,hur,hvr,?_,huq,hvp,?_,?_⟩
  · have hv' : u*v+D=N^2 := by
      change p*v+1=N*q at hv1
      change q*u+1=N*p at hu1
      nlinarith [congrArg (fun z : ℕ => z*v) hdu, congrArg (fun z : ℕ => D*z) hv1,
        congrArg (fun z : ℕ => N*z) hdv]
    exact (Nat.eq_sub_of_add_eq hv')
  · change (N+u)/D=p
    rw [hdu,Nat.mul_div_cancel_left _ hd]
  · change (N+v)/D=q
    rw [hdv,Nat.mul_div_cancel_left _ hd]

private theorem budget_reduce (f : ℕ → ℕ) (n : ℕ) :
    (∑ p ∈ range n, f p) =
      Nat.rec (motive := fun _ => ℕ) 0 (fun i z => z + f i) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
private theorem small_budget (a b c : Bool) :
    (∑ p ∈ range 800,
      if 3 ≤ p ∧ (p % 2 ≠ 0 ∨ p = 2) ∧
          (p % 3 ≠ 0 ∨ p = 3) ∧
          (p % 5 ≠ 0 ∨ p = 5) ∧
          (p % 7 ≠ 0 ∨ p = 7) ∧
          (p % 11 ≠ 0 ∨ p = 11) ∧
          (p % 13 ≠ 0 ∨ p = 13) ∧
          (p % 17 ≠ 0 ∨ p = 17) ∧
          (p % 19 ≠ 0 ∨ p = 19) ∧
          (p % 23 ≠ 0 ∨ p = 23) ∧ (if a then ¬ 3 ∣ p-1 else p ≠ 3) ∧
        (if b then ¬ 5 ∣ p-1 else p ≠ 5) ∧ (if c then ¬ 7 ∣ p-1 else p ≠ 7)
      then (1000000+p-1)/p-1250 else 0) ≤ 858495 := by
  rw [budget_reduce]
  cases a <;> cases b <;> cases c <;> decide +kernel

private theorem cost_cap (S : Finset ℕ)
    (hpr : ∀ p ∈ S, p.Prime)
    (hp3 : ∀ p ∈ S, 3 ≤ p)
    (hpair : ∀ p ∈ S, ∀ q ∈ S, ¬ q ∣ p-1) :
    ∑ p ∈ S, ((1000000+p-1)/p-1250) ≤ 858495 := by
  let a := decide (3 ∈ S)
  let b := decide (5 ∈ S)
  let c := decide (7 ∈ S)
  let weight (p : ℕ) :=
    if 3 ≤ p ∧ (p % 2 ≠ 0 ∨ p = 2) ∧
          (p % 3 ≠ 0 ∨ p = 3) ∧
          (p % 5 ≠ 0 ∨ p = 5) ∧
          (p % 7 ≠ 0 ∨ p = 7) ∧
          (p % 11 ≠ 0 ∨ p = 11) ∧
          (p % 13 ≠ 0 ∨ p = 13) ∧
          (p % 17 ≠ 0 ∨ p = 17) ∧
          (p % 19 ≠ 0 ∨ p = 19) ∧
          (p % 23 ≠ 0 ∨ p = 23) ∧ (if a then ¬ 3 ∣ p-1 else p ≠ 3) ∧
        (if b then ¬ 5 ∣ p-1 else p ≠ 5) ∧ (if c then ¬ 7 ∣ p-1 else p ≠ 7)
    then (1000000+p-1)/p-1250 else 0
  have hw : ∀ p ∈ S, (1000000+p-1)/p-1250 = weight p := by
    intro p hp
    have hc (q : ℕ) : if decide (q ∈ S) then ¬ q ∣ p-1 else p ≠ q := by
      split
      · exact hpair p hp q (by simpa using ‹decide (q ∈ S) = true›)
      · rename_i hne
        intro he
        subst q
        exact hne (decide_eq_true hp)
    have ok (q : ℕ) (hq : 1 < q) : p % q ≠ 0 ∨ p = q := by
      by_cases h : p % q = 0
      · exact Or.inr (((hpr p hp).eq_one_or_self_of_dvd q
          (Nat.dvd_of_mod_eq_zero h)).resolve_left hq.ne').symm
      · exact Or.inl h
    unfold weight
    exact (if_pos ⟨hp3 p hp,
      ok 2 (by decide),ok 3 (by decide),ok 5 (by decide),ok 7 (by decide),ok 11 (by decide),ok 13 (by decide),ok 17 (by decide),ok 19 (by decide),ok 23 (by decide),
      hc 3,hc 5,hc 7⟩).symm
  have he : ∑ p ∈ S, weight p = ∑ p ∈ S ∩ range 800, weight p := by
    symm
    apply sum_subset inter_subset_left
    intro p hp hn
    rw [← hw p hp]
    have h800 : 800 ≤ p := by
      by_contra! h
      exact hn (mem_inter.mpr ⟨hp,mem_range.mpr h⟩)
    exact Nat.sub_eq_zero_of_le (by
      have := (Nat.div_lt_iff_lt_mul (show 0<p by omega)).mpr
        (show 1000000+p-1 < 1251*p by omega)
      omega)
  rw [sum_congr rfl hw, he]
  exact (sum_le_sum_of_subset inter_subset_right).trans (small_budget a b c)

private theorem prime_count_ge {k : ℕ} (_hk : 1 < k) (_hsq : Squarefree k)
    (hp3 : ∀ p ∈ k.primeFactors, 3 ≤ p)
    (hpair : ∀ p ∈ k.primeFactors, ∀ q ∈ k.primeFactors, ¬ q ∣ p-1)
    (hrec : k < ∑ p ∈ k.primeFactors, k/p) :
    114 ≤ k.primeFactors.card := by
  have hc := cost_cap k.primeFactors (fun _ h => Nat.prime_of_mem_primeFactors h) hp3 hpair
  have hu : 1000000*k < (∑ p ∈ k.primeFactors, (((1000000+p-1)/p-1250)+1250))*k := by
    apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hrec (by decide : 0<1000000))
    rw [Finset.mul_sum, Finset.sum_mul]
    apply sum_le_sum
    intro p hp
    have hpp := hp3 p hp
    have hl := Nat.div_add_mod (1000000+p-1) p
    have hr := Nat.mod_lt (1000000+p-1) (by omega : 0 < p)
    have h1 : 1000000 ≤ ((1000000+p-1)/p-1250+1250)*p := by
      have hh := Nat.mul_le_mul_left p (show (1000000+p-1)/p ≤ (1000000+p-1)/p-1250+1250 by omega)
      rw [mul_comm _ p]
      omega
    exact le_trans (Nat.mul_le_mul_right (k/p) h1)
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le k p))
  have hl := lt_of_mul_lt_mul_right hu (Nat.zero_le k)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hl
  omega

/-- Branch `3 ∣ N`: no odd squarefree base `N` with `3 ∣ N` and at least `112` distinct prime
factors admits larger primes `p < q` satisfying the Giuga congruences, mod-3 congruence filter,
pairwise non-divisibility, and the deterministic `N ^ 2 - D` divisor factorization. -/
def H1 : Prop := ∀ N p q : ℕ,
    Odd N → Squarefree N → 3 ∣ N → 112 ≤ N.primeFactors.card →
    p.Prime → q.Prime → p < q → (∀ r ∈ N.primeFactors, r < p) →
    (∀ r ∈ (N * p * q).primeFactors, r = 3 ∨ r % 3 = 2) →
    (∀ r ∈ (N * p * q).primeFactors, ∀ s ∈ (N * p * q).primeFactors, ¬ s ∣ (r - 1)) →
    (∀ r ∈ (N * p * q).primeFactors, r * (r - 1) ∣ (N * p * q) / r - 1) →
    let A := ∑ r ∈ N.primeFactors, N / r
    let D := N - A % N
    let u := D * p - N
    let v := D * q - N
    0 < D ∧ D < N ∧ 0 < u ∧ u < N ∧ N < v ∧ u * v = N ^ 2 - D ∧
    (q - 1) ∣ u ∧ (p - 1) ∣ v ∧ (N + u) / D = p ∧ (N + v) / D = q →
    False

/-- Branch `¬ 3 ∣ N`: no odd squarefree base `N` with `3 ∤ N` and at least `112` distinct prime
factors admits larger primes `p < q` (all primes `≥ 5`) satisfying the Giuga congruences,
pairwise non-divisibility, and the deterministic `N ^ 2 - D` divisor factorization. -/
def H2 : Prop := ∀ N p q : ℕ,
    Odd N → Squarefree N → ¬ 3 ∣ N → 112 ≤ N.primeFactors.card →
    p.Prime → q.Prime → p < q → (∀ r ∈ N.primeFactors, r < p) →
    (∀ r ∈ (N * p * q).primeFactors, 5 ≤ r) →
    (∀ r ∈ (N * p * q).primeFactors, ∀ s ∈ (N * p * q).primeFactors, ¬ s ∣ (r - 1)) →
    (∀ r ∈ (N * p * q).primeFactors, r * (r - 1) ∣ (N * p * q) / r - 1) →
    let A := ∑ r ∈ N.primeFactors, N / r
    let D := N - A % N
    let u := D * p - N
    let v := D * q - N
    0 < D ∧ D < N ∧ 0 < u ∧ u < N ∧ N < v ∧ u * v = N ^ 2 - D ∧
    (q - 1) ∣ u ∧ (p - 1) ∣ v ∧ (N + u) / D = p ∧ (N + v) / D = q →
    False

theorem main : H1 → H2 → OMA.R_oeis_a235140_R1.H2 := by
  intro h1 h2 n hn hsq hmod
  by_contra hnp
  set k : ℕ := 2 * n + 1 with hk_def
  have hk3 : 3 ≤ k := by omega
  have hodd : Odd k := ⟨n, by omega⟩
  have hdvd_num : (k : ℤ) ∣ ((k : ℚ) * bernoulli (k - 1) + 1).num := by
    have hkeqQ : (k : ℚ) = 2 * (n : ℚ) + 1 := by rw [hk_def]; push_cast; ring
    have hkeqZ : (k : ℤ) = 2 * (n : ℤ) + 1 := by rw [hk_def]; push_cast; ring
    have hk1 : k - 1 = 2 * n := by omega
    rw [hkeqQ, hkeqZ, hk1]
    exact Int.dvd_of_emod_eq_zero hmod
  have hsum_int := (agoh_bridge k hk3 hodd).mp hdvd_num
  obtain ⟨hgiuga, hdiv_sum, hrec⟩ := giuga_of_prime_sum hk3 hsum_int
  have hrec_lt : k < ∑ r ∈ k.primeFactors, k / r := hrec hnp
  have hp3 : ∀ r ∈ k.primeFactors, 3 ≤ r := by
    intro r hr
    have hrP := Nat.prime_of_mem_primeFactors hr
    have hr2 : r ≠ 2 := by
      intro h2eq
      subst h2eq
      have h2k : 2 ∣ k := Nat.dvd_of_mem_primeFactors hr
      obtain ⟨t, ht⟩ := h2k
      omega
    have := hrP.two_le
    omega
  have hpair : ∀ r ∈ k.primeFactors, ∀ s ∈ k.primeFactors, ¬ s ∣ (r - 1) :=
    pairwise_not_dvd_pred (fun r hr => (hgiuga r hr).1)
  have hcard114 : 114 ≤ k.primeFactors.card :=
    prime_count_ge (by omega) hsq hp3 hpair hrec_lt
  obtain ⟨N, p, q, hk_eq, hNsq, hNgt1, hpP, hqP, hpq, hltp, hNcard_eq, hsum_split⟩ :=
    strip_top_two hsq (by omega)
  have hNodd : Odd N := by
    rcases Nat.even_or_odd N with ⟨t, ht⟩ | h
    · exfalso
      have h2k : 2 ∣ k := by rw [hk_eq, ht]; exact ⟨t * p * q, by ring⟩
      obtain ⟨m, hm⟩ := h2k
      omega
    · exact h
  have hNcard112 : 112 ≤ N.primeFactors.card := by omega
  have hdiv_pair : N * p * q ∣ (∑ r ∈ N.primeFactors, N / r) * p * q + N * (p + q) - 1 := by
    rw [← hk_eq, ← hsum_split]
    exact hdiv_sum
  have hp_mem : p ∈ k.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hpP, by rw [hk_eq]; exact ⟨N * q, by ring⟩, by omega⟩
  have hq_mem : q ∈ k.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hqP, by rw [hk_eq]; exact ⟨N * p, by ring⟩, by omega⟩
  have hkp_eq : k / p = N * q := by
    rw [hk_eq, show N * p * q = (N * q) * p by ring, Nat.mul_div_cancel _ hpP.pos]
  have hkq_eq : k / q = N * p := by
    rw [hk_eq, Nat.mul_div_cancel _ hqP.pos]
  have hp_giuga := (hgiuga p hp_mem).2.2
  have hq_giuga := (hgiuga q hq_mem).2.2
  rw [hkp_eq] at hp_giuga
  rw [hkq_eq] at hq_giuga
  have hclose := close_pair hNgt1 hpP.two_le hpq hdiv_pair
    (dvd_of_mul_right_dvd hp_giuga) (dvd_of_mul_left_dvd hp_giuga)
    (dvd_of_mul_right_dvd hq_giuga) (dvd_of_mul_left_dvd hq_giuga)
  have hgiuga_Npq : ∀ r ∈ (N * p * q).primeFactors, r * (r - 1) ∣ (N * p * q) / r - 1 := by
    rw [← hk_eq]
    exact fun r hr => (hgiuga r hr).2.2
  have hpair_Npq : ∀ r ∈ (N * p * q).primeFactors, ∀ s ∈ (N * p * q).primeFactors, ¬ s ∣ (r - 1) := by
    rw [← hk_eq]
    exact hpair
  by_cases h3 : 3 ∣ k
  · have h3mem : 3 ∈ k.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by decide, h3, by omega⟩
    have h3N : 3 ∣ N := by
      have hNne : N.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨r0, hr0⟩ := hNne
      have hr0_mem : r0 ∈ k.primeFactors := by
        rw [Nat.mem_primeFactors]
        exact ⟨Nat.prime_of_mem_primeFactors hr0,
          (Nat.dvd_of_mem_primeFactors hr0).trans (by rw [hk_eq]; exact ⟨p * q, by ring⟩),
          by omega⟩
      have h3ltp : 3 < p := lt_of_le_of_lt (hp3 r0 hr0_mem) (hltp r0 hr0)
      have h3ne_p : 3 ≠ p := by omega
      have h3ne_q : 3 ≠ q := by omega
      rw [hk_eq] at h3
      have h3P : Nat.Prime 3 := by decide
      rcases h3P.dvd_mul.mp h3 with h3Np | h3q
      · rcases h3P.dvd_mul.mp h3Np with h3N' | h3p
        · exact h3N'
        · exact absurd ((Nat.prime_dvd_prime_iff_eq h3P hpP).mp h3p) h3ne_p
      · exact absurd ((Nat.prime_dvd_prime_iff_eq h3P hqP).mp h3q) h3ne_q
    have hmod3 : ∀ r ∈ (N * p * q).primeFactors, r = 3 ∨ r % 3 = 2 := by
      rw [← hk_eq]
      intro r hr
      have hrP := Nat.prime_of_mem_primeFactors hr
      have hnot3 : ¬ 3 ∣ (r - 1) := hpair r hr 3 h3mem
      by_cases hr3 : r = 3
      · exact Or.inl hr3
      · right
        have hnd3 : ¬ 3 ∣ r := fun hd => hr3 ((Nat.prime_dvd_prime_iff_eq (by decide) hrP).mp hd).symm
        have hm0 : r % 3 ≠ 0 := fun h0 => hnd3 (Nat.dvd_of_mod_eq_zero h0)
        have hm1 : r % 3 ≠ 1 := fun h1 => hnot3 (Nat.dvd_of_mod_eq_zero (by omega))
        omega
    exact h1 N p q hNodd hNsq h3N hNcard112 hpP hqP hpq hltp hmod3 hpair_Npq hgiuga_Npq hclose
  · have h3notN : ¬ 3 ∣ N := fun hd => h3 (by rw [hk_eq]; exact hd.trans ⟨p * q, by ring⟩)
    have hge5 : ∀ r ∈ (N * p * q).primeFactors, 5 ≤ r := by
      rw [← hk_eq]
      intro r hr
      have hr3 := hp3 r hr
      have hrP := Nat.prime_of_mem_primeFactors hr
      have hne3 : r ≠ 3 := fun he => h3 (he ▸ Nat.dvd_of_mem_primeFactors hr)
      have hne4 : r ≠ 4 := fun he => (by decide : ¬ Nat.Prime 4) (he ▸ hrP)
      omega
    exact h2 N p q hNodd hNsq h3notN hNcard112 hpP hqP hpq hltp hge5 hpair_Npq hgiuga_Npq hclose

end OMA.R_oeis_a235140_R1_H2_R1
