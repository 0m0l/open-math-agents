import FormalConjectures.ErdosProblems.«236»
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.SumPrimeReciprocals

-- Reduction Erdos236.erdos_236.R3 of Erdős Problem 236
-- Credit: @MBimrose
-- Route: small-prime residue sieve with moduli q_p | 2^p - 1.

/-!
# Reduction of Erdős Problem 236 by a small-prime residue sieve

Erdős Problem 236 asks for `f n = o(log n)`, where `f n` counts the exponents `k ≥ 0` with
`n - 2^k` prime.

For a prime `p` and a prime `q` dividing `2^p - 1` one has `ord_q(2) = p`. Hence if `n ≡ 2^a (mod q)`
then `q ∣ n - 2^k` exactly when `k ≡ a (mod p)`: such a prime modulus rules out one residue class of
exponents. Taking the primes `p ≤ z(n)` with `q_p = Nat.minFac (2^p - 1)` and assuming that `n` is
aligned, `n ≡ 2^{a_p} (mod q_p)` for every `p ≤ z(n)`, every representation `n = p' + 2^k` has to avoid
one residue class modulo each `p ≤ z(n)`; a full-period count then gives
`f n ≤ (log₂ n / ∏ p + 1) * ∏ (p - 1) + z(n)`.
With `z(n) = log₂(log₂ n)/(8 C + 8)` one has `∏_{p ≤ z} p ≤ 4^z ≤ sqrt(log₂ n)`, and
`∏_{p ≤ z} (1 - 1/p) → 0` because the sum of the reciprocals of the primes diverges (Mathlib's
`Nat.Primes.not_summable_one_div`). Hence that bound is `o(log n)` on the aligned family.

The reduction isolates the remaining case: `H2` is the claim for `n` that are **not** aligned with
`2` modulo one of the small prime moduli; the aligned family (`H1`) is proved outright in this file.
-/

namespace OMA.R_Erdos236_erdos_236_R3

open Filter Asymptotics
open scoped BigOperators

/-! ### The residue sieve counting lemma -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A product of a pairwise coprime family divides every common multiple. -/
private lemma prod_dvd_of_pairwise_coprime {f : ι → ℕ} {N : ℕ}
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (f i) (f j))
    (h : ∀ i, f i ∣ N) : ∏ i, f i ∣ N := by
  classical
  have key : ∀ s : Finset ι,
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j)) →
      (∀ i ∈ s, f i ∣ N) → ∏ i ∈ s, f i ∣ N := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _; simp
    | insert a s ha ih =>
      intro hcs hs
      rw [Finset.prod_insert ha]
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ (hs a (Finset.mem_insert_self a s)) (ih ?_ ?_)
      · rw [Nat.coprime_prod_right_iff]
        intro i hi
        exact hcs a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
      · exact fun i hi j hj hij =>
          hcs i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      · exact fun i hi => hs i (Finset.mem_insert_of_mem hi)
  simpa using key Finset.univ (fun i _ j _ hij => hcop i j hij) (fun i _ => h i)

/-- Two numbers in `[0, ∏ i, m i)` congruent modulo every `m i` are equal (pairwise coprime). -/
private lemma prod_mod_inj {m : ι → ℕ} (_hm : ∀ i, 1 ≤ m i)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j))
    {r r' : ℕ} (hr : r < ∏ i, m i) (hr' : r' < ∏ i, m i)
    (h : ∀ i, r % m i = r' % m i) : r = r' := by
  classical
  rcases le_total r r' with hle | hle
  · rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      have hdvd : ∏ i, m i ∣ r' - r := by
        refine prod_dvd_of_pairwise_coprime (f := m) hcop (fun i => ?_)
        exact (Nat.modEq_iff_dvd' (n := m i) hle).mp (h i)
      have hltM : r' - r < ∏ i, m i := lt_of_le_of_lt (Nat.sub_le _ _) hr'
      have hzero := Nat.eq_zero_of_dvd_of_lt hdvd hltM
      omega
    · exact heq
  · rcases lt_or_eq_of_le hle with hlt | heq
    · exfalso
      have hdvd : ∏ i, m i ∣ r - r' := by
        refine prod_dvd_of_pairwise_coprime (f := m) hcop (fun i => ?_)
        exact (Nat.modEq_iff_dvd' (n := m i) hle).mp (h i).symm
      have hltM : r - r' < ∏ i, m i := lt_of_le_of_lt (Nat.sub_le _ _) hr
      have hzero := Nat.eq_zero_of_dvd_of_lt hdvd hltM
      omega
    · exact heq.symm

/-- The number of residues in one full period avoiding all forbidden classes is at most
`∏ i, (m i - 1)`. -/
private lemma card_residues_le (m a : ι → ℕ) (hm : ∀ i, 1 ≤ m i)
    (hcop : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j)) :
    ((Finset.range (∏ i, m i)).filter (fun r => ∀ i, r % m i ≠ a i % m i)).card ≤
      ∏ i, (m i - 1) := by
  classical
  have hpos : ∀ i, 0 < m i := fun i => lt_of_lt_of_le Nat.zero_lt_one (hm i)
  set T : Finset ((i : ι) → Fin (m i)) :=
    Fintype.piFinset (fun i =>
      (Finset.univ : Finset (Fin (m i))).filter (fun x : Fin (m i) => (x : ℕ) ≠ a i % m i)) with hT
  have hTcard : T.card = ∏ i, (m i - 1) := by
    rw [hT, Fintype.card_piFinset]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have hlt : a i % m i < m i := Nat.mod_lt _ (hpos i)
    have hset :
        (Finset.univ : Finset (Fin (m i))).filter (fun x : Fin (m i) => (x : ℕ) ≠ a i % m i)
        = (Finset.univ : Finset (Fin (m i))).erase (⟨a i % m i, hlt⟩ : Fin (m i)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · intro hx
        exact ⟨fun h => hx (by rw [h]), trivial⟩
      · intro hx h
        exact hx.1 (Fin.ext h)
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin]
  rw [← hTcard]
  refine Finset.card_le_card_of_injOn
    (fun r : ℕ => (fun i => (⟨r % m i, Nat.mod_lt r (hpos i)⟩ : Fin (m i)))) ?_ ?_
  · intro r hr
    show (fun i => (⟨r % m i, Nat.mod_lt r (hpos i)⟩ : Fin (m i))) ∈ T
    rw [hT, Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2 i⟩
  · intro r hr r' hr' heq
    have hrR : r ∈ (Finset.range (∏ i, m i)).filter (fun r => ∀ i, r % m i ≠ a i % m i) :=
      Finset.mem_coe.mp hr
    have hrR' : r' ∈ (Finset.range (∏ i, m i)).filter (fun r => ∀ i, r % m i ≠ a i % m i) :=
      Finset.mem_coe.mp hr'
    refine prod_mod_inj hm hcop (Finset.mem_range.mp (Finset.mem_filter.mp hrR).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hrR').1) (fun i => ?_)
    exact congrArg Fin.val (congrFun heq i)

/-- **Periodic residue-avoidance counting lemma.** For pairwise coprime moduli `m i ≥ 1` and
arbitrary residues `a i`, the count of `k < K` avoiding the class `a i (mod m i)` for every `i`
is at most `(K / ∏ i, m i + 1) * ∏ i, (m i - 1)`. -/
theorem card_avoid_le (m a : ι → ℕ)
    (hm : ∀ i, 1 ≤ m i) (hcop : ∀ i j, i ≠ j → Nat.Coprime (m i) (m j)) (K : ℕ) :
    ((Finset.range K).filter (fun k => ∀ i, k % m i ≠ a i % m i)).card ≤
      (K / (∏ i, m i) + 1) * ∏ i, (m i - 1) := by
  classical
  have hpos : ∀ i, 0 < m i := fun i => lt_of_lt_of_le Nat.zero_lt_one (hm i)
  have hMpos : 0 < ∏ i, m i := Finset.prod_pos (fun i _ => hpos i)
  have hmod_dvd : ∀ i, m i ∣ ∏ j, m j := fun i =>
    Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  set R : Finset ℕ :=
    (Finset.range (∏ i, m i)).filter (fun r => ∀ i, r % m i ≠ a i % m i) with hR
  have hRcard : R.card ≤ ∏ i, (m i - 1) := card_residues_le m a hm hcop
  have hmain : ((Finset.range K).filter (fun k => ∀ i, k % m i ≠ a i % m i)).card ≤
      R.card * (K / (∏ i, m i) + 1) := by
    have h1 : ((Finset.range K).filter (fun k => ∀ i, k % m i ≠ a i % m i)).card
        ≤ (R ×ˢ Finset.range (K / (∏ i, m i) + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun k : ℕ => (k % (∏ i, m i), k / (∏ i, m i))) ?_ ?_
      · intro k hk
        have hkK : k < K := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        have hP : ∀ i, k % m i ≠ a i % m i := (Finset.mem_filter.mp hk).2
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · rw [hR, Finset.mem_filter]
          refine ⟨Finset.mem_range.mpr (Nat.mod_lt k hMpos), fun i => ?_⟩
          change k % (∏ i, m i) % m i ≠ a i % m i
          rw [Nat.mod_mod_of_dvd k (hmod_dvd i)]
          exact hP i
        · exact Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hkK)))
      · intro k _ k' _ heq
        have h1 : k % (∏ i, m i) = k' % (∏ i, m i) := congrArg Prod.fst heq
        have h2 : k / (∏ i, m i) = k' / (∏ i, m i) := congrArg Prod.snd heq
        calc k = k % (∏ i, m i) + (∏ i, m i) * (k / (∏ i, m i)) :=
              (Nat.mod_add_div k (∏ i, m i)).symm
          _ = k' % (∏ i, m i) + (∏ i, m i) * (k' / (∏ i, m i)) := by rw [h1, h2]
          _ = k' := Nat.mod_add_div k' (∏ i, m i)
    rwa [Finset.card_product, Finset.card_range] at h1
  calc ((Finset.range K).filter (fun k => ∀ i, k % m i ≠ a i % m i)).card
      ≤ R.card * (K / (∏ i, m i) + 1) := hmain
    _ = (K / (∏ i, m i) + 1) * R.card := Nat.mul_comm _ _
    _ ≤ (K / (∏ i, m i) + 1) * ∏ i, (m i - 1) :=
        Nat.mul_le_mul_left _ hRcard

/-- The product `∏_{p ≤ z} (1 - 1/p)` tends to `0` (from the divergence of `∑ 1/p`;
proved by the loan worker sw-qod.13.5). -/
lemma exists_prod_prime_recip_le (δ : ℝ) (hδ : 0 < δ) :
    ∃ Z : ℕ, ∀ z : ℕ, Z ≤ z → (∏ p ∈ Nat.primesLE z, (1 - (1 : ℝ) / (p : ℝ))) ≤ δ := by
  by_cases hδ1 : 1 ≤ δ
  · -- the product is at most 1 anyway
    refine ⟨0, fun z _ => ?_⟩
    have hfac_nonneg : ∀ p ∈ Nat.primesLE z, (0 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp
        exact_mod_cast hpp.two_le
      have hle : 1 / (p : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      linarith
    have hfac_le : ∀ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ)) ≤ 1 := by
      intro p hp
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
    have hone : (∏ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ))) ≤ ∏ p ∈ Nat.primesLE z, (1 : ℝ) := by
      apply Finset.prod_le_prod
      · exact hfac_nonneg
      · exact hfac_le
    have hone1 : (∏ p ∈ Nat.primesLE z, (1 : ℝ)) = 1 := by simp
    rw [hone1] at hone
    exact hone.trans hδ1
  · have hδlt : δ < 1 := lt_of_not_ge hδ1
    -- divergence of the prime reciprocal sum, as an atTop -> atTop limit of partial sums
    have hnn : ∀ n : ℕ, 0 ≤ Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) n := by
      intro n
      by_cases hp : n.Prime
      · simp [Set.indicator, hp]
      · simp [Set.indicator, hp]
    have htend :
        Tendsto (fun N : ℕ => ∑ i ∈ Finset.range N,
            Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg hnn).mp not_summable_one_div_on_primes
    have hlogpos : 0 < Real.log (1 / δ) := by
      apply Real.log_pos
      rw [lt_div_iff₀ hδ]
      simpa using hδlt
    obtain ⟨Z, hZ⟩ := tendsto_atTop_atTop.mp htend (Real.log (1 / δ))
    -- hZ : ∀ b, Z ≤ b → log (1/δ) ≤ ∑ i ∈ range b, indicator ...
    refine ⟨Z, fun z hz => ?_⟩
    -- the tail of the prime-reciprocal sum is at least log (1/δ)
    have hsumZ : Real.log (1 / δ) ≤ ∑ p ∈ Nat.primesLE Z, (1 : ℝ) / (p : ℝ) := by
      have h := hZ (Z + 1) (Nat.le_succ Z)
      have hrewrite : (∑ i ∈ Finset.range (Z + 1),
          Set.indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i)
          = ∑ p ∈ Nat.primesLE Z, (1 : ℝ) / (p : ℝ) := by
        rw [Nat.primesLE, Nat.primesBelow_eq_filter_range, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hp : i.Prime
        · simp [Set.indicator, hp]
        · simp [Set.indicator, hp]
      rwa [hrewrite] at h
    have hsub : Nat.primesLE Z ⊆ Nat.primesLE z := by
      unfold Nat.primesLE Nat.primesBelow
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    have hsum : Real.log (1 / δ) ≤ ∑ p ∈ Nat.primesLE z, (1 : ℝ) / (p : ℝ) := by
      refine hsumZ.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity))
    -- product bound via 1 - x ≤ exp (-x)
    have hprod : (∏ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ)))
        ≤ Real.exp (-(∑ p ∈ Nat.primesLE z, (1 : ℝ) / (p : ℝ))) := by
      have hstep : (∏ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ)))
          ≤ ∏ p ∈ Nat.primesLE z, Real.exp (-(1 / (p : ℝ))) := by
        refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
        · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
            have hpp : p.Prime := Nat.prime_of_mem_primesBelow hp
            exact_mod_cast hpp.two_le
          have hle : 1 / (p : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith
          linarith
        · exact Real.one_sub_le_exp_neg _
      calc (∏ p ∈ Nat.primesLE z, (1 - 1 / (p : ℝ)))
          ≤ ∏ p ∈ Nat.primesLE z, Real.exp (-(1 / (p : ℝ))) := hstep
        _ = Real.exp (∑ p ∈ Nat.primesLE z, -(1 / (p : ℝ))) := by
            rw [Real.exp_sum]
        _ = Real.exp (-(∑ p ∈ Nat.primesLE z, (1 : ℝ) / (p : ℝ))) := by
            rw [Finset.sum_neg_distrib]
    have hexp : Real.exp (-(∑ p ∈ Nat.primesLE z, (1 : ℝ) / (p : ℝ))) ≤ δ := by
      have h1 : Real.exp (-(∑ p ∈ Nat.primesLE z, (1 : ℝ) / (p : ℝ)))
          ≤ Real.exp (Real.log δ) := by
        apply Real.exp_le_exp.mpr
        have : Real.log δ = -Real.log (1 / δ) := by
          rw [one_div, Real.log_inv]; ring
        rw [this]
        linarith
      rwa [Real.exp_log hδ] at h1
    exact hprod.trans hexp


/-- Cast of a product of `p - 1` over a set of primes. -/
private lemma cast_prod_sub (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((S.prod (fun p => p - 1) : ℕ) : ℝ) = S.prod (fun p => (p:ℝ) - 1) := by
  rw [Nat.cast_prod]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  push_cast [Nat.cast_sub (hS p hp).one_le]
  ring

/-- Cast of a product of primes. -/
private lemma cast_prod_id (S : Finset ℕ) :
    ((S.prod (fun p => p) : ℕ) : ℝ) = S.prod (fun p => (p:ℝ)) := by
  rw [Nat.cast_prod]

/-- `prod (p - 1) = prod p * prod (1 - 1/p)` over a set of primes. -/
private lemma ratio_eq (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((S.prod (fun p => p - 1) : ℕ) : ℝ) =
      ((S.prod (fun p => p) : ℕ) : ℝ) * (S.prod (fun p => (1 - 1 / (p:ℝ)))) := by
  rw [cast_prod_sub S hS, cast_prod_id S, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun p hp => ?_)
  have hp0 : (p:ℝ) ≠ 0 := by
    have hp1 : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast (hS p hp).one_le
    linarith
  field_simp

/-- `prod (p - 1) <= prod p` over a set of primes. -/
private lemma prod_sub_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((S.prod (fun p => p - 1) : ℕ) : ℝ) ≤ ((S.prod (fun p => p) : ℕ) : ℝ) := by
  rw [cast_prod_sub S hS, cast_prod_id S]
  refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
  · have hp1 : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast (hS p hp).one_le
    linarith
  · have hp1 : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast (hS p hp).one_le
    linarith

/-! ### Orders of `2` modulo `Nat.minFac (2^p - 1)` -/

/-! ### Orders of `2` modulo `Nat.minFac (2^p - 1)` -/

/-- `2^p - 1` is odd, for `p ≥ 1`. -/
lemma odd_two_pow_sub_one (p : ℕ) (hp : 1 ≤ p) : Odd (2 ^ p - 1) := by
  have heven : Even (2 ^ p) := by
    obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
    rw [pow_succ]
    exact ⟨2 ^ k, by ring⟩
  exact Nat.Even.sub_odd (Nat.one_le_pow p 2 (by norm_num)) heven odd_one

/-- `Nat.minFac (2^p - 1)` is a divisor of `2^p - 1`. -/
lemma minFac_dvd_two_pow_sub_one (p : ℕ) : Nat.minFac (2 ^ p - 1) ∣ 2 ^ p - 1 :=
  Nat.minFac_dvd (2 ^ p - 1)

/-- `Nat.minFac (2^p - 1)` is prime, for prime `p`. -/
lemma minFac_prime_two_pow_sub_one (p : ℕ) (hp : p.Prime) :
    (Nat.minFac (2 ^ p - 1)).Prime := by
  have hne1 : 2 ^ p - 1 ≠ 1 := by
    have h4 : 2 ^ 2 ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp.two_le
    norm_num at h4
    omega
  exact Nat.minFac_prime hne1

/-- `2` does not divide `2^p - 1`, for `p ≥ 1`. -/
lemma not_two_dvd_two_pow_sub_one (p : ℕ) (hp : 1 ≤ p) : ¬ 2 ∣ 2 ^ p - 1 := by
  rcases odd_two_pow_sub_one p hp with ⟨k, hk⟩
  intro ⟨c, hc⟩
  omega

/-- `Nat.minFac (2^p - 1)` is at least `3`, for prime `p`. -/
lemma minFac_three_le (p : ℕ) (hp : p.Prime) : 3 ≤ Nat.minFac (2 ^ p - 1) := by
  have hpr := minFac_prime_two_pow_sub_one p hp
  have h2le : 2 ≤ Nat.minFac (2 ^ p - 1) := hpr.two_le
  have hne : Nat.minFac (2 ^ p - 1) ≠ 2 := by
    intro h
    have hdvd : Nat.minFac (2 ^ p - 1) ∣ 2 ^ p - 1 := minFac_dvd_two_pow_sub_one p
    rw [h] at hdvd
    exact not_two_dvd_two_pow_sub_one p hp.one_le hdvd
  omega

/-- `2^p ≡ 1` modulo any prime divisor `q` of `2^p - 1`. -/
lemma pow_two_zmod_eq_one (p q : ℕ) (hq : q.Prime) (hdvd : q ∣ 2 ^ p - 1) :
    (2 : ZMod q) ^ p = 1 := by
  have h1 : ((2 ^ p - 1 : ℕ) : ZMod q) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact hdvd
  have h2 : ((2 ^ p - 1 : ℕ) : ZMod q) = (2 : ZMod q) ^ p - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow p 2 (by norm_num)), Nat.cast_pow, Nat.cast_ofNat,
      Nat.cast_one]
  have h3 : (2 : ZMod q) ^ p - 1 = 0 := by rw [← h2]; exact h1
  exact sub_eq_zero.mp h3

/-- The order of `2` modulo a prime divisor `q` of `2^p - 1` is `p`. -/
lemma orderOf_two_zMod (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ 2 ^ p - 1) :
    orderOf (2 : ZMod q) = p := by
  have hq_ne2 : q ≠ 2 := by
    intro h2
    subst h2
    rcases odd_two_pow_sub_one p hp.one_le with ⟨k, hk⟩
    obtain ⟨c, hc⟩ := hdvd
    omega
  have hq3 : 3 ≤ q := by
    rcases hq.eq_two_or_odd' with h | h
    · exact absurd h hq_ne2
    · obtain ⟨k, hk⟩ := h
      have := hq.two_le
      omega
  have hpow : (2 : ZMod q) ^ p = 1 := pow_two_zmod_eq_one p q hq hdvd
  have hdvdorder : orderOf (2 : ZMod q) ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hpow
  rcases hp.eq_one_or_self_of_dvd _ hdvdorder with h | h
  · exfalso
    have h1 : (2 : ZMod q) ^ orderOf (2 : ZMod q) = 1 := pow_orderOf_eq_one 2
    rw [h, pow_one] at h1
    have h2 : ((2 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by simpa using h1
    rw [ZMod.natCast_eq_natCast_iff] at h2
    rw [Nat.ModEq] at h2
    have e1 : 2 % q = 2 := Nat.mod_eq_of_lt (by omega)
    have e2 : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
    rw [e1, e2] at h2
    omega
  · exact h

/-- Powers of `2` agree modulo `q` exactly for exponents congruent modulo `p`. -/
lemma pow_two_eq_iff (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ 2 ^ p - 1)
    {k a : ℕ} : (2 : ZMod q) ^ k = (2 : ZMod q) ^ a ↔ k ≡ a [MOD p] := by
  have hpow : (2 : ZMod q) ^ p = 1 := pow_two_zmod_eq_one p q hq hdvd
  have hord : orderOf (2 : ZMod q) = p := orderOf_two_zMod p q hp hq hdvd
  have hfin : IsOfFinOrder (2 : ZMod q) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, hpow⟩
  have h1 := hfin.pow_eq_pow_iff_modEq (n := k) (m := a)
  rw [hord] at h1
  exact h1

/-- Divisibilty bridge: if `n ≡ 2^a (mod q)` and `2^k ≤ n`, then `q ∣ n - 2^k ↔ k ≡ a (mod p)`. -/
lemma dvd_sub_iff (p q n : ℕ) (hp : p.Prime) (hq : q.Prime) (hdvd : q ∣ 2 ^ p - 1)
    {a k : ℕ} (hn : (n : ZMod q) = (2 : ZMod q) ^ a) (hk : 2 ^ k ≤ n) :
    q ∣ n - 2 ^ k ↔ k ≡ a [MOD p] := by
  have hcast : ((n - 2 ^ k : ℕ) : ZMod q) = (n : ZMod q) - (2 : ZMod q) ^ k := by
    rw [Nat.cast_sub hk, Nat.cast_pow, Nat.cast_ofNat]
  have key : (2 : ZMod q) ^ a = (2 : ZMod q) ^ k ↔ a ≡ k [MOD p] :=
    pow_two_eq_iff p q hp hq hdvd (k := a) (a := k)
  have hiff : q ∣ n - 2 ^ k ↔ (2 : ZMod q) ^ a = (2 : ZMod q) ^ k := by
    rw [← ZMod.natCast_eq_zero_iff, hcast, hn, sub_eq_zero]
  rw [hiff, key, Nat.ModEq.comm]

/-! ### The aligned case -/

/-- Pure `ℕ` count of exponents `k ≤ log₂ n` with `n - 2^k` prime. -/
lemma f_eq (n : ℕ) :
    Erdos236.f n = ((Finset.range (Nat.log 2 n + 1)).filter (fun k => Nat.Prime (n - 2 ^ k))).card := by
  unfold Erdos236.f
  rw [Nat.log2_eq_log_two]
  simp only [Finset.card_def, Finset.filter_val, Finset.range_val,
    Multiset.range, Multiset.filter_coe, Multiset.coe_card]

set_option maxHeartbeats 2000000 in
/-- Sieve bound on the aligned family: if `n ≡ 2^{a_p} (mod Nat.minFac (2^p - 1))` for every prime
`p ≤ log₂(log₂ n)/4`, then `f n = o(log n)`; in the explicit form `C * f n ≤ log₂ n` eventually. -/
lemma aligned_case (C : ℕ) (hC : 1 ≤ C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (∀ p : ℕ, p.Prime → p ≤ Nat.log 2 (Nat.log 2 n + 1) / 4 →
        ∃ a : ℕ, (n : ZMod (Nat.minFac (2 ^ p - 1))) = (2 : ZMod (Nat.minFac (2 ^ p - 1))) ^ a) →
      C * Erdos236.f n ≤ Nat.log 2 n := by
  classical
  obtain ⟨Z, hZ⟩ := exists_prod_prime_recip_le (1 / (8 * (C : ℝ))) (by positivity)
  -- a threshold, doubly exponential in Z and C
  refine ⟨2 ^ (max (max (2 ^ (Z * (8 * C + 8) + 1)) (32 * C * C + 8)) 4), fun n hn hal => ?_⟩
  set B : ℕ := max (max (2 ^ (Z * (8 * C + 8) + 1)) (32 * C * C + 8)) 4 with hB
  have hnpos : 1 ≤ n := by
    have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow _ _ (by norm_num)
    omega
  set L : ℕ := Nat.log 2 n with hL
  have hLB : B ≤ L := by
    rw [hL]
    exact (Nat.le_log_iff_pow_le (b := 2) (by norm_num) (x := B) (y := n) (by omega)).mpr hn
  have hLB2 : 2 ^ (Z * (8 * C + 8) + 1) ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLB
  have hLB32 : 32 * C * C + 8 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLB
  have hL4 : 4 ≤ L := le_trans (le_max_right _ _) hLB
  -- the sieve set and the exponents
  set z : ℕ := Nat.log 2 (L + 1) / (8 * C + 8) with hz
  set S : Finset ℕ := Nat.primesLE z with hS
  set q : ℕ → ℕ := fun p => Nat.minFac (2 ^ p - 1) with hq
  have hlogbig : Z * (8 * C + 8) + 1 ≤ Nat.log 2 (L + 1) := by
    refine (Nat.le_log_iff_pow_le (b := 2) (by norm_num) (x := Z * (8 * C + 8) + 1)
      (y := L + 1) (by omega)).mpr ?_
    omega
  have hzZ : Z ≤ z := by
    rw [hz, Nat.le_div_iff_mul_le (by omega)]
    omega
  have hzpos : z ≠ 0 := by
    intro h0
    have h1 := hZ z hzZ
    have h52 : (∏ p ∈ Nat.primesLE z, (1 - (1 : ℝ) / (p : ℝ))) = 1 := by
      rw [h0]
      simp [Nat.primesLE]
    rw [h52] at h1
    have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    have h8 : (0 : ℝ) < 8 * (C : ℝ) := by positivity
    have hlt : (1 : ℝ) / (8 * (C : ℝ)) < 1 := by
      rw [div_lt_one h8]
      nlinarith
    linarith
  -- the forbidden classes from the alignment hypothesis
  set a : ℕ → ℕ := fun p => if h : p.Prime ∧ p ≤ z then Classical.choose (hal p h.1 (by
      have : z ≤ Nat.log 2 (L + 1) / 4 := by
        rw [hz]
        exact Nat.div_le_div_left (by omega : (4 : ℕ) ≤ 8 * C + 8) (by norm_num)
      have : Nat.log 2 (L + 1) = Nat.log 2 (Nat.log 2 n + 1) := by rw [hL]
      omega)) else 0 with ha
  have ha_spec : ∀ p ∈ S, (n : ZMod (q p)) = (2 : ZMod (q p)) ^ (a p) := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primesLE hp
    have hpz : p ≤ z := Nat.le_of_mem_primesLE hp
    have hle : p ≤ Nat.log 2 (Nat.log 2 n + 1) / 4 := by
      have hzle : z ≤ Nat.log 2 (L + 1) / 4 := by
        rw [hz]
        exact Nat.div_le_div_left (by omega : (4 : ℕ) ≤ 8 * C + 8) (by norm_num)
      have hLL : Nat.log 2 (L + 1) = Nat.log 2 (Nat.log 2 n + 1) := by rw [hL]
      omega
    have haeq : a p = Classical.choose (hal p hpp hle) := by
      simp only [ha]
      rw [dif_pos ⟨hpp, hpz⟩]
    rw [haeq]
    exact Classical.choose_spec (hal p hpp hle)
  -- the count
  set A : Finset ℕ := (Finset.range (L + 1)).filter (fun k => Nat.Prime (n - 2 ^ k)) with hA
  set Bs : Finset ℕ := (Finset.range (L + 1)).filter (fun k => ∀ p ∈ S, k % p ≠ a p % p) with hBs
  have hAcard : A.card = Erdos236.f n := by
    rw [f_eq n, hA]
  set E : Finset ℕ := (Finset.range (L + 1)).filter (fun k => ∃ p ∈ S, q p = n - 2 ^ k) with hE
  have hsub : A ⊆ Bs ∪ E := by
    intro k hk
    rw [hA] at hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨hkL, hkprime⟩ := hk
    by_cases hb : ∀ p ∈ S, k % p ≠ a p % p
    · refine Finset.mem_union_left _ ?_
      rw [hBs]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkL, hb⟩
    · push Not at hb
      obtain ⟨p, hpS, hpk⟩ := hb
      have hpp : p.Prime := Nat.prime_of_mem_primesLE hpS
      have hqprime : (q p).Prime := minFac_prime_two_pow_sub_one p hpp
      have hqdvd : q p ∣ 2 ^ p - 1 := minFac_dvd_two_pow_sub_one p
      have hq3 : 3 ≤ q p := minFac_three_le p hpp
      have h2k : 2 ^ k ≤ n := by
        have hkL' : k ≤ L := by omega
        calc 2 ^ k ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hkL'
          _ ≤ n := by simpa [hL] using Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have hd : q p ∣ n - 2 ^ k :=
        (dvd_sub_iff p (q p) n hpp hqprime hqdvd (ha_spec p hpS) h2k).mpr hpk
      have heq : n - 2 ^ k = q p :=
        (hkprime.dvd_iff_eq (by omega : q p ≠ 1)).mp hd
      refine Finset.mem_union_right _ ?_
      rw [hE]
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkL, ⟨p, hpS, heq.symm⟩⟩
  have hEcard : E.card ≤ S.card := by
    classical
    set f : ℕ → ℕ := fun k => if h : ∃ p ∈ S, q p = n - 2 ^ k then Classical.choose h else 0 with hf
    have hf_mem : ∀ k ∈ E, f k ∈ S := by
      intro k hk
      rw [hE] at hk
      simp only [Finset.mem_filter] at hk
      obtain ⟨-, h⟩ := hk
      have e1 : f k = Classical.choose h := by simp only [hf]; exact dif_pos h
      rw [e1]
      exact (Classical.choose_spec h).1
    have hf_inj : ∀ k ∈ E, ∀ k' ∈ E, f k = f k' → k = k' := by
      intro k hk k' hk' heq
      rw [hE] at hk hk'
      simp only [Finset.mem_filter, Finset.mem_range] at hk hk'
      obtain ⟨hkL, hpk⟩ := hk
      obtain ⟨hkL', hpk'⟩ := hk'
      have hqk : q (f k) = n - 2 ^ k := by
        have e1 : f k = Classical.choose hpk := by simp only [hf]; exact dif_pos hpk
        rw [e1]; exact (Classical.choose_spec hpk).2
      have hqk' : q (f k') = n - 2 ^ k' := by
        have e1 : f k' = Classical.choose hpk' := by simp only [hf]; exact dif_pos hpk'
        rw [e1]; exact (Classical.choose_spec hpk').2
      have hnk : n - 2 ^ k = n - 2 ^ k' := by rw [← hqk, ← hqk', heq]
      have h2k : 2 ^ k ≤ n := by
        calc 2 ^ k ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ n := by simpa [hL] using Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have h2k' : 2 ^ k' ≤ n := by
        calc 2 ^ k' ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ ≤ n := by simpa [hL] using Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      rcases lt_trichotomy k k' with h | h | h
      · exfalso
        have hp' : 2 ^ k < 2 ^ k' := Nat.pow_lt_pow_right (by norm_num) h
        omega
      · exact h
      · exfalso
        have hp' : 2 ^ k' < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) h
        omega
    exact Finset.card_le_card_of_injOn f (fun k hk => hf_mem k hk) (fun k hk k' hk' heq => hf_inj k hk k' hk' heq)
  have hscard2 : S.card ≤ z + 1 := by
    have hsub2 : S ⊆ Finset.range (z + 1) := by
      intro p hp
      rw [hS] at hp
      exact Finset.mem_range.mpr (by have := Nat.le_of_mem_primesLE hp; omega)
    calc S.card ≤ (Finset.range (z + 1)).card := Finset.card_le_card hsub2
      _ = z + 1 := Finset.card_range (z + 1)
  have hcardA : A.card ≤ Bs.card + S.card := by
    have h1 : A.card ≤ (Bs ∪ E).card := Finset.card_le_card hsub
    have h2 : (Bs ∪ E).card ≤ Bs.card + E.card := Finset.card_union_le _ _
    omega
  -- the arithmetic
  set M : ℕ := S.prod id with hM
  set P : ℕ := S.prod (fun p => p - 1) with hP
  have hprod1 : (∏ i : ↥S, (i : ℕ)) = M := by
    rw [hM]
    exact Finset.prod_coe_sort S id
  have hprod2 : (∏ i : ↥S, ((i : ℕ) - 1)) = P := by
    rw [hP]
    exact Finset.prod_coe_sort S (fun p => p - 1)
  have hBs_eq : Bs = (Finset.range (L + 1)).filter
      (fun k => ∀ i : ↥S, k % (i : ℕ) ≠ a (i : ℕ) % (i : ℕ)) := by
    rw [hBs]
    refine Finset.filter_congr ?_
    intro k _
    exact ⟨fun h i => h i.val i.property, fun h p hp => h ⟨p, hp⟩⟩
  have hcardBs : Bs.card ≤ ((L + 1) / M + 1) * P := by
    rw [hBs_eq, ← hprod1, ← hprod2]
    exact card_avoid_le (fun i : ↥S => (i : ℕ)) (fun i : ↥S => a (i : ℕ))
      (fun i => by have := Nat.two_le_of_mem_primesLE i.property; omega)
      (fun i j hij => (Nat.coprime_primes (Nat.prime_of_mem_primesLE i.property)
        (Nat.prime_of_mem_primesLE j.property)).mpr (fun h => hij (Subtype.ext h)))
      (L + 1)
  have hf : Erdos236.f n ≤ ((L + 1) / M + 1) * P + (z + 1) := by
    rw [← hAcard]
    calc A.card ≤ Bs.card + S.card := hcardA
      _ ≤ (((L + 1) / M + 1) * P) + (z + 1) := by omega
  have hMprim : M = primorial z := by
    have h1 : M = ∏ p ∈ Nat.primesLE z, p := by rw [hM, hS]; rfl
    rw [h1, ← primorial_eq_prod_primesLE]
  have hMlt : M < 4 ^ z := by
    rw [hMprim]
    exact primorial_lt_four_pow z hzpos
  have h4z : 4 * z ≤ Nat.log 2 (L + 1) := by
    rw [hz]
    have h1 : 4 * (Nat.log 2 (L + 1) / (8 * C + 8)) ≤ 4 * (Nat.log 2 (L + 1) / 4) := by
      refine Nat.mul_le_mul_left _ ?_
      exact Nat.div_le_div_left (by omega : (4 : ℕ) ≤ 8 * C + 8) (by norm_num)
    have h2 : 4 * (Nat.log 2 (L + 1) / 4) ≤ Nat.log 2 (L + 1) := by omega
    omega
  have hMsq : M ^ 2 ≤ L + 1 := by
    have h1 : M ^ 2 < (4 ^ z) ^ 2 := Nat.pow_lt_pow_left hMlt (by norm_num)
    have h2 : (4 ^ z) ^ 2 = 2 ^ (4 * z) := by
      rw [← pow_mul]
      have h4 : (4 : ℕ) = 2 ^ 2 := by norm_num
      rw [h4, ← pow_mul]
      congr 1
      ring
    have h3 : 2 ^ (4 * z) ≤ 2 ^ (Nat.log 2 (L + 1)) := Nat.pow_le_pow_right (by norm_num) h4z
    have h4 : 2 ^ (Nat.log 2 (L + 1)) ≤ L + 1 := Nat.pow_log_le_self 2 (by omega)
    omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by
    have h0 : 0 < M := by
      rw [hMprim]
      exact primorial_pos z
    exact_mod_cast h0
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
  have hPval : (P : ℝ) = ((S.prod (fun p => p - 1) : ℕ) : ℝ) := by rw [hP]
  have hMval : (M : ℝ) = ((S.prod (fun p => p) : ℕ) : ℝ) := by
    rw [hM]
    rfl
  have hPM' : (P : ℝ) = (M : ℝ) * S.prod (fun p => (1 - 1 / (p:ℝ))) := by
    rw [hPval, hMval]
    exact ratio_eq S (fun p hp => Nat.prime_of_mem_primesLE hp)
  have hPMratio : (P : ℝ) / (M : ℝ) = S.prod (fun p => (1 - 1 / (p:ℝ))) := by
    rw [hPM']
    field_simp
  have hPMle : (P : ℝ) / (M : ℝ) ≤ 1 / (8 * (C : ℝ)) := by
    rw [hPMratio, hS]
    exact hZ z hzZ
  have hPle : (P : ℝ) ≤ (M : ℝ) := by
    rw [hPval, hMval]
    exact prod_sub_le S (fun p hp => Nat.prime_of_mem_primesLE hp)
  -- C * M <= L / 4
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
  have hCpos : (0 : ℝ) < (C : ℝ) := by linarith
  have hCM : (C : ℝ) * (M : ℝ) ≤ (L : ℝ) / 4 := by
    have hM2 : (M : ℝ) ^ 2 ≤ (L : ℝ) + 1 := by
      have h' : ((M ^ 2 : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast hMsq
      push_cast at h'
      linarith
    have h32 : (32 : ℝ) * (C : ℝ) ^ 2 + 8 ≤ (L : ℝ) := by
      have h' : ((32 * C * C + 8 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLB32
      push_cast at h'
      linarith
    have h1 : (C : ℝ) ≤ Real.sqrt ((L : ℝ) / 32) := by
      have h4 : (C : ℝ) ^ 2 ≤ (L : ℝ) / 32 := by nlinarith [h32]
      calc (C : ℝ) = Real.sqrt ((C : ℝ) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt ((L : ℝ) / 32) := Real.sqrt_le_sqrt h4
    have h2 : (M : ℝ) ≤ Real.sqrt (2 * (L : ℝ)) := by
      have h3 : (M : ℝ) ^ 2 ≤ 2 * (L : ℝ) := by
        have h4 : (1 : ℝ) ≤ (L : ℝ) := by
          have h5 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
          linarith
        linarith
      calc (M : ℝ) = Real.sqrt ((M : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (2 * (L : ℝ)) := Real.sqrt_le_sqrt h3
    calc (C : ℝ) * (M : ℝ) ≤ Real.sqrt ((L : ℝ) / 32) * Real.sqrt (2 * (L : ℝ)) := by
          exact mul_le_mul h1 h2 (by positivity) (Real.sqrt_nonneg _)
      _ = (L : ℝ) / 4 := by
          rw [← Real.sqrt_mul (by positivity)]
          have h5 : (L : ℝ) / 32 * (2 * (L : ℝ)) = ((L : ℝ) / 4) ^ 2 := by ring
          rw [h5, Real.sqrt_sq (by positivity)]
  -- C * (z + 1) <= L / 4
  have hCz : (C : ℝ) * ((z : ℝ) + 1) ≤ (L : ℝ) / 2 := by
    have h1 : (z : ℝ) * ((8 : ℝ) * (C : ℝ) + 8) ≤ (Nat.log 2 (L + 1) : ℝ) := by
      have h2 : z * (8 * C + 8) ≤ Nat.log 2 (L + 1) := by
        rw [hz]
        exact Nat.div_mul_le_self _ _
      have h' : ((z * (8 * C + 8) : ℕ) : ℝ) ≤ ((Nat.log 2 (L + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      push_cast at h'
      linarith
    have hlog : (Nat.log 2 (L + 1) : ℝ) ≤ (L : ℝ) + 1 := by
      have h' : ((Nat.log 2 (L + 1) : ℕ) : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.log_le_self 2 (L + 1)
      push_cast at h'
      linarith
    have hz8 : (z : ℝ) * ((8 : ℝ) * (C : ℝ) + 8) ≤ (L : ℝ) + 1 := by linarith
    have hCle : (C : ℝ) ≤ (L : ℝ) / 8 := by
      have h' : ((32 * C * C + 8 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast hLB32
      push_cast at h'
      nlinarith
    have h8 : (0 : ℝ) < (8 : ℝ) * (C : ℝ) + 8 := by positivity
    have hzn : (0 : ℝ) ≤ (z : ℝ) := Nat.cast_nonneg z
    have hL4r : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
    nlinarith [hz8, hCle, hC1, hCpos, h8, hzn, hL4r]
  -- the counting bound, cast
  have hf_cast : (Erdos236.f n : ℝ) ≤
      ((L : ℝ) + 1) * ((P : ℝ) / (M : ℝ)) + (P : ℝ) + ((z : ℝ) + 1) := by
    have hPnn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
    have h1 : (Erdos236.f n : ℝ) ≤ (((L + 1) / M + 1 : ℕ) : ℝ) * (P : ℝ) + ((z : ℝ) + 1) := by
      have h2 : (Erdos236.f n : ℝ) ≤ ((((L + 1) / M + 1 : ℕ)) * P + (z + 1) : ℕ) := by
        exact_mod_cast hf
      push_cast at h2 ⊢
      linarith
    have hdiv : (((L + 1) / M + 1 : ℕ) : ℝ) ≤ ((L : ℝ) + 1) / (M : ℝ) + 1 := by
      have h3 : (((L + 1) / M : ℕ) : ℝ) ≤ ((L : ℝ) + 1) / (M : ℝ) := by
        simpa using (Nat.cast_div_le (α := ℝ) (m := L + 1) (n := M))
      have h4 : (((L + 1) / M + 1 : ℕ) : ℝ) = (((L + 1) / M : ℕ) : ℝ) + 1 := by
        push_cast; ring
      rw [h4]
      linarith
    have h5 : (((L + 1) / M + 1 : ℕ) : ℝ) * (P : ℝ) ≤ (((L : ℝ) + 1) / (M : ℝ) + 1) * (P : ℝ) :=
      mul_le_mul_of_nonneg_right hdiv hPnn
    have h6 : (((L : ℝ) + 1) / (M : ℝ) + 1) * (P : ℝ) =
        ((L : ℝ) + 1) * ((P : ℝ) / (M : ℝ)) + (P : ℝ) := by
      field_simp
    linarith
  have hfinal : (C : ℝ) * (Erdos236.f n : ℝ) ≤ (L : ℝ) := by
    have hPnn : (0 : ℝ) ≤ (P : ℝ) := Nat.cast_nonneg P
    have h1 : (C : ℝ) * ((P : ℝ) / (M : ℝ)) ≤ 1 / 8 := by
      have h2 := mul_le_mul_of_nonneg_left hPMle (le_of_lt hCpos)
      have h3 : (C : ℝ) * (1 / (8 * (C : ℝ))) = 1 / 8 := by
        field_simp
      linarith [h2, h3]
    have h2 : (C : ℝ) * (((L : ℝ) + 1) * ((P : ℝ) / (M : ℝ))) ≤ ((L : ℝ) + 1) / 8 := by
      have h3 : ((L : ℝ) + 1) * ((C : ℝ) * ((P : ℝ) / (M : ℝ))) ≤ ((L : ℝ) + 1) * (1 / 8) := by
        refine mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have h3 : (C : ℝ) * (M : ℝ) ≤ (L : ℝ) / 4 := hCM
    have h4 : (C : ℝ) * ((z : ℝ) + 1) ≤ (L : ℝ) / 2 := hCz
    have h5 := mul_le_mul_of_nonneg_left hf_cast (le_of_lt hCpos)
    have h6 : (C : ℝ) * (P : ℝ) ≤ (C : ℝ) * (M : ℝ) := by
      refine mul_le_mul_of_nonneg_left hPle (le_of_lt hCpos)
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by
      have h9 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL4
      linarith
    nlinarith [h5, h2, h3, h4, h6, hL1]
  have hfin : C * Erdos236.f n ≤ L := by
    have hcast : (C * Erdos236.f n : ℝ) ≤ (L : ℝ) := by
      have : (C * Erdos236.f n : ℝ) = (C : ℝ) * (Erdos236.f n : ℝ) := by push_cast; ring
      rw [this]; exact hfinal
    exact_mod_cast hcast
  exact hfin

/-- `H1`: the aligned case, where `n` is congruent to a fixed power of `2` modulo every
`Nat.minFac (2^p - 1)` for the small primes `p`. This is **proved** in this file
(`H1_proven` = `aligned_case`). -/
def H1 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∀ p : ℕ, p.Prime → p ≤ Nat.log 2 (Nat.log 2 n + 1) / 4 →
        ∃ a : ℕ, (n : ZMod (Nat.minFac (2 ^ p - 1))) = (2 : ZMod (Nat.minFac (2 ^ p - 1))) ^ a) →
    C * Erdos236.f n ≤ Nat.log 2 n

/-- `H2`: the complementary case (the density-one core): `n` misses at least one of the
aligned classes. This is the single remaining open input. -/
def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ¬ (∀ p : ℕ, p.Prime → p ≤ Nat.log 2 (Nat.log 2 n + 1) / 4 →
        ∃ a : ℕ, (n : ZMod (Nat.minFac (2 ^ p - 1))) = (2 : ZMod (Nat.minFac (2 ^ p - 1))) ^ a) →
    C * Erdos236.f n ≤ Nat.log 2 n

/-- `H1` holds: this is the content of `aligned_case` (sic). -/
theorem H1_proven : H1 := fun C hC => aligned_case C hC

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → type_of% @Erdos236.erdos_236 := by
  intro h1 h2
  have hall : ∀ C : ℕ, 1 ≤ C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * Erdos236.f n ≤ Nat.log 2 n := by
    intro C hC
    obtain ⟨N1, hN1⟩ := h1 C hC
    obtain ⟨N2, hN2⟩ := h2 C hC
    refine ⟨max N1 N2, fun n hn => ?_⟩
    by_cases hfam : (∀ p : ℕ, p.Prime → p ≤ Nat.log 2 (Nat.log 2 n + 1) / 4 →
        ∃ a : ℕ, (n : ZMod (Nat.minFac (2 ^ p - 1))) = (2 : ZMod (Nat.minFac (2 ^ p - 1))) ^ a)
    · exact hN1 n (le_of_max_le_left hn) hfam
    · exact hN2 n (le_of_max_le_right hn) hfam
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpos : 0 < c * Real.log 2 := mul_pos hc hl2
  obtain ⟨C, hC1, hCc⟩ : ∃ C : ℕ, 1 ≤ C ∧ 1 ≤ c * Real.log 2 * (C : ℝ) := by
    refine ⟨⌈1 / (c * Real.log 2)⌉₊ + 1, by omega, ?_⟩
    have h1 := Nat.le_ceil (1 / (c * Real.log 2))
    rw [div_le_iff₀ hpos] at h1
    push_cast
    nlinarith
  obtain ⟨N, hN⟩ := hall C hC1
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hb := hN n hnN
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg hlogn]
  have hL : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h := Real.log_le_log (by positivity)
      (show ((2 : ℝ) ^ (Nat.log 2 n)) ≤ (n : ℝ) by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
    rwa [Real.log_pow] at h
  have hb' : (C : ℝ) * (Erdos236.f n : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hb
  have hf0 : (0 : ℝ) ≤ (Erdos236.f n : ℝ) := Nat.cast_nonneg _
  have e1 : c * ((Nat.log 2 n : ℝ) * Real.log 2) ≤ c * Real.log n :=
    mul_le_mul_of_nonneg_left hL hc.le
  have e2 : c * Real.log 2 * ((C : ℝ) * (Erdos236.f n : ℝ)) ≤ c * Real.log 2 * (Nat.log 2 n : ℝ) :=
    mul_le_mul_of_nonneg_left hb' hpos.le
  have e3 : (Erdos236.f n : ℝ) ≤ c * Real.log 2 * (C : ℝ) * (Erdos236.f n : ℝ) := by
    have : (1 : ℝ) ≤ c * Real.log 2 * (C : ℝ) := hCc
    nlinarith [hf0, this]
  nlinarith [e1, e2, e3, hf0]

end OMA.R_Erdos236_erdos_236_R3
