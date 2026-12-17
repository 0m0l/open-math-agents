import OMAReductions.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R1_H1_R1
import Mathlib

/-!
# Proof of Erdos968.erdos_968.variants.infinite_increasingTriples.R1.H1.R1.H1

We prove the sifted-interval existence theorem (`H1`) by a completely elementary two-stage
construction using Chebyshev's bounds, Selberg's upper-bound sieve in arithmetic progressions,
and first/second-moment averaging over a fixed primorial modulus `P₀`:

1. Given `A ≥ 2`, `ε > 0`, `R > 0`, choose a constant integer `K ≥ max(1000, ⌈R⌉ + 2)` large
   enough that `(∏_{p ≤ K} (1 - 1/p)) * K * log K ≥ 4 * A`, and let `y = K * x`.
2. Choose the minimal `z₁ ≥ K` so that `α := ∏_{p ≤ z₁} (1 - 1/p)` satisfies
   `2 * A ≤ α * K * log K ≤ 4 * A`, and set `P₀ = ∏_{p ≤ z₁} p`.
   For sufficiently large `x`, every prime `p ≤ z₁` divides `P` (since `B = 1` or
   `B ≥ b * log x > z₁`), so `P = P₀ * P₁` with `Nat.Coprime P₀ P₁`.
3. Set `m ≡ 0 [MOD P₁]` and average over `r ∈ range P₀` (lifting `(r, 0)` to `m < P` via CRT).
   The survivors `S₁ = {a ∈ Ioc x (K * x) : a.Coprime P₁}` consist of `S_main = {s * q : 1 ≤ s < K,
   q > x prime, s * q ≤ K * x}` plus `O((log x)^(z₁ + 1))` smooth-plus-`B` error terms.
   By Chebyshev's bounds, `|S₁| ≍ K * log K * (x / log x)`, so `E_r[|T_r|] = α * |S₁| ≍ A * x / log x`.
4. Using Selberg's upper-bound sieve in arithmetic progressions for the fixed divisors `d ∣ P₀`,
   the expected count of close pairs `(a₁, a₂)` with `0 < a₂ - a₁ < ε * y` is
   `O(A^2 * ε * (x / log x)^2)` with an absolute constant, and setting `ε = 1` bounds
   `E_r[|T_r|^2] ≤ C₂ * (E_r[|T_r|])^2`.
5. Paley-Zygmund and Markov then produce a single `r ∈ range P₀` simultaneously satisfying the
   lower bound, upper bound, and close-pair bound with universal constants `L, U > 0`.
-/

open Finset Filter Real
open scoped BigOperators Classical Topology

namespace OMA.E968H1

/- ## Part 1: Elementary harmonic, inverse-square, and squarefree helpers -/

private lemma sum_inv_sq_le_two_sub (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
        ext x; simp only [mem_Icc, mem_insert]; omega]
      rw [sum_insert (by simp)]
      have hih := ih hk1
      have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk1R : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        have hdiff : 1 / (k : ℝ) - 1 / ((k : ℝ) + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
          field_simp; ring
        rw [hdiff]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have h := sum_inv_sq_le_two_sub N (Nat.pos_of_ne_zero hN)
    have : (0 : ℝ) ≤ 1 / (N : ℝ) := by positivity
    linarith

private lemma log_succ_le_sum_inv (N : ℕ) :
    Real.log ((N + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp)]
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hlog : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
        1 / ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hk2.ne' hk1.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos hk2 hk1)
      have hsub : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    linarith

private lemma log_le_sum_inv (N : ℕ) (hN : 1 ≤ N) :
    Real.log (N : ℝ) ≤ ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) :=
  (Real.log_le_log (Nat.cast_pos.mpr hN) (by exact_mod_cast Nat.le_succ N)).trans
    (log_succ_le_sum_inv N)

private lemma sum_inv_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
        ext x; simp only [mem_Icc, mem_insert]; omega]
      rw [sum_insert (by simp)]
      have hih := ih hk1
      have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
      have hk1R : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hle := Real.log_le_sub_one_of_pos (div_pos hkR hk1R)
        rw [Real.log_div hkR.ne' hk1R.ne'] at hle
        have hsub : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith

private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (g : α → β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.image g, f b ≤ ∑ a ∈ s, f (g a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [image_insert, sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [insert_eq_of_mem hmem]; linarith [hf (g a)]
    · rw [sum_insert hmem]; linarith

private lemma sum_biUnion_le_sum {α β : Type*} [DecidableEq β] (s : Finset α)
    (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    calc ∑ b ∈ t a ∪ s.biUnion t, f b
        ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
          have hui := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
          linarith [sum_nonneg (s := t a ∩ s.biUnion t) (fun b _ => hf b)]
      _ ≤ ∑ b ∈ t a, f b + ∑ a' ∈ s, ∑ b ∈ t a', f b := by linarith

private lemma primeFactors_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).primeFactors = s := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ s, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hs' q hq).ne_zero
    rw [prod_insert hps, Nat.primeFactors_mul hp.ne_zero hprod_ne, hp.primeFactors, ih hs']
    ext q; simp

private lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      exact (Nat.coprime_primes hp (hs' q hq)).mpr (fun h => hps (h ▸ hq))
    rw [prod_insert hps]
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ih hs'⟩

private lemma squarefree_dvd_iff_primeFactors_subset {m t : ℕ} (hm : Squarefree m) :
    t ∈ m.divisors ↔ ∃ s ∈ m.primeFactors.powerset, ∏ p ∈ s, p = t := by
  constructor
  · intro ht
    rw [Nat.mem_divisors] at ht
    have htsq : Squarefree t := hm.squarefree_of_dvd ht.1
    refine ⟨t.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree htsq⟩
    rw [mem_powerset]
    exact Nat.primeFactors_mono ht.1 ht.2
  · rintro ⟨s, hs, rfl⟩
    rw [mem_powerset] at hs
    rw [Nat.mem_divisors]
    refine ⟨?_, hm.ne_zero⟩
    have hsub : ∏ p ∈ s, p ∣ ∏ p ∈ m.primeFactors, p :=
      Finset.prod_dvd_prod_of_subset s m.primeFactors id hs
    rwa [Nat.prod_primeFactors_of_squarefree hm] at hsub

private lemma divisors_eq_image_powerset_of_squarefree {m : ℕ} (hm : Squarefree m) :
    m.divisors = m.primeFactors.powerset.image (fun s => ∏ p ∈ s, p) := by
  ext t
  rw [squarefree_dvd_iff_primeFactors_subset hm, mem_image]

private lemma injOn_prod_powerset_primeFactors (m : ℕ) :
    Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (m.primeFactors.powerset : Set (Finset ℕ)) := by
  intro s₁ hs₁ s₂ hs₂ heq
  rw [mem_coe, mem_powerset] at hs₁ hs₂
  have h1 : (∏ p ∈ s₁, p).primeFactors = s₁ :=
    primeFactors_prod_primes s₁ fun p hp => Nat.prime_of_mem_primeFactors (hs₁ hp)
  have h2 : (∏ p ∈ s₂, p).primeFactors = s₂ :=
    primeFactors_prod_primes s₂ fun p hp => Nat.prime_of_mem_primeFactors (hs₂ hp)
  dsimp only at heq
  rw [← h1, ← h2, heq]

private lemma prod_one_add_eq_sum_powerset {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    ∏ i ∈ s, (1 + f i) = ∑ t ∈ s.powerset, ∏ i ∈ t, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [prod_insert has, ih, powerset_insert, sum_union]
    · rw [sum_image]
      · rw [one_add_mul, mul_sum]
        congr 1
        refine sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun h => has (mem_powerset.mp ht h)
        rw [prod_insert hat]
      · intro t₁ ht₁ t₂ ht₂ heq
        have h1 : a ∉ t₁ := fun h => has (mem_powerset.mp ht₁ h)
        have h2 : a ∉ t₂ := fun h => has (mem_powerset.mp ht₂ h)
        have := congrArg (fun u => u.erase a) heq
        simpa [erase_insert h1, erase_insert h2] using this
    · rw [disjoint_left]
      intro t ht1 ht2
      rw [mem_image] at ht2
      obtain ⟨u, _, rfl⟩ := ht2
      exact has (mem_powerset.mp ht1 (mem_insert_self a u))

private lemma sum_divisors_eq_prod_one_add_of_squarefree {m : ℕ} (hm : Squarefree m) (f : ℕ → ℝ) :
    ∑ t ∈ m.divisors, (∏ p ∈ t.primeFactors, f p) = ∏ p ∈ m.primeFactors, (1 + f p) := by
  rw [divisors_eq_image_powerset_of_squarefree hm,
    sum_image (fun s₁ hs₁ s₂ hs₂ h => injOn_prod_powerset_primeFactors m hs₁ hs₂ h),
    prod_one_add_eq_sum_powerset]
  refine sum_congr rfl fun s hs => ?_
  rw [primeFactors_prod_primes s fun p hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)]

private lemma totient_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∏ p ∈ s, p).totient = ∏ p ∈ s, (p - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) :=
      Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp (hs' q hq)).mpr (fun h => hps (h ▸ hq))
    rw [prod_insert hps, prod_insert hps, Nat.totient_mul hcop, Nat.totient_prime hp, ih hs']

private lemma totient_eq_prod_primeFactors_of_squarefree {m : ℕ} (hm : Squarefree m) :
    m.totient = ∏ p ∈ m.primeFactors, (p - 1) := by
  have h1 := totient_prod_primes m.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rwa [Nat.prod_primeFactors_of_squarefree hm] at h1

private lemma totient_div_self_of_squarefree {m : ℕ} (hm : Squarefree m) :
    (m.totient : ℝ) / (m : ℝ) = ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hm_eq : (m : ℝ) = ∏ p ∈ m.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm]
  have ht_eq : (m.totient : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) - 1) := by
    rw [totient_eq_prod_primeFactors_of_squarefree hm, Nat.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  rw [hm_eq, ht_eq, ← prod_div_distrib]
  refine prod_congr rfl fun p hp => ?_
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  field_simp

private def muSq (k : ℕ) : ℝ := (-1 : ℝ) ^ k.primeFactors.card

private lemma muSq_mul_of_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    muSq (a * b) = muSq a * muSq b := by
  unfold muSq
  rw [Nat.primeFactors_mul ha hb, card_union_of_disjoint, pow_add]
  rw [disjoint_left]
  intro p hpa hpb
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpa
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpa)
    (Nat.dvd_of_mem_primeFactors hpb))

private lemma muSq_mul_self (k : ℕ) : muSq k * muSq k = 1 := by
  unfold muSq; rw [← mul_pow]; norm_num

private lemma sum_muSq_divisors {m : ℕ} (hm : Squarefree m) :
    ∑ t ∈ m.divisors, muSq t = if m = 1 then 1 else 0 := by
  have h1 : ∑ t ∈ m.divisors, muSq t = ∏ p ∈ m.primeFactors, (1 + (-1 : ℝ)) := by
    have := sum_divisors_eq_prod_one_add_of_squarefree hm (fun _ => (-1 : ℝ))
    simpa [muSq, prod_const] using this
  rw [h1]
  by_cases hm1 : m = 1
  · subst hm1; simp
  · rw [if_neg hm1]
    have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by
      have := hm.ne_zero; omega)
    obtain ⟨p, hp⟩ := hne
    exact Finset.prod_eq_zero hp (by ring)

/- ## Part 2: Chebyshev wrappers and Euler product estimates -/

private lemma pi_upper (N : ℕ) (hN : 2 ≤ N) :
    (N.primesLE.card : ℝ) ≤ 5 * (N : ℝ) / Real.log (N : ℝ) := by
  rw [Nat.primesLE_card_eq_primeCounting]
  have hNR : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos hNR
  have hcheb := Chebyshev.pi_le_log4_mul_div hNR
  rw [Nat.floor_natCast] at hcheb
  have hlog_sqrt : Real.log (Real.sqrt (N : ℝ)) = Real.log (N : ℝ) / 2 :=
    Real.log_sqrt (by positivity)
  rw [hlog_sqrt] at hcheb
  have hlog4 : Real.log (4 : ℝ) < 3 / 2 := by
    have h2 : Real.log (2 : ℝ) < 0.6931471808 := Real.log_two_lt_d9
    have h4 : Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; ring
    linarith
  have hsqrt_le : Real.sqrt (N : ℝ) ≤ 2 * (N : ℝ) / Real.log (N : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have h1 : Real.log (Real.sqrt (N : ℝ)) ≤ Real.sqrt (N : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity))
    have h2 : Real.log (N : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by linarith
    have h3 : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt (by positivity)
    nlinarith [Real.sqrt_nonneg (N : ℝ)]
  have hterm1 : Real.log 4 * (N : ℝ) / (Real.log (N : ℝ) / 2) ≤ 3 * (N : ℝ) / Real.log (N : ℝ) := by
    rw [div_div_eq_mul_div, show Real.log 4 * (N : ℝ) * 2 = (2 * Real.log 4) * (N : ℝ) by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hlog_pos.le
  have hsum5 : 3 * (N : ℝ) / Real.log (N : ℝ) + 2 * (N : ℝ) / Real.log (N : ℝ) =
      5 * (N : ℝ) / Real.log (N : ℝ) := by ring
  linarith

private lemma pi_lower (N : ℕ) (hN : 100 ≤ N) :
    (1 / 2 : ℝ) * (N : ℝ) / Real.log (N : ℝ) ≤ (N.primesLE.card : ℝ) := by
  rw [Nat.primesLE_card_eq_primeCounting]
  have hNR : (100 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hcheb := Chebyshev.pi_ge N
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogN1 : Real.log ((N : ℝ) + 1) ≤ (19 / 100 : ℝ) * (N : ℝ) := by
    have ht : (4 : ℝ) ≤ (1 / 25 : ℝ) * (N : ℝ) := by linarith
    have h4 : (N : ℝ) + 1 ≤ ((1 / 25 : ℝ) * (N : ℝ)) ^ (4 : ℕ) := by
      have ht2 : (16 : ℝ) ≤ ((1 / 25 : ℝ) * (N : ℝ)) ^ (2 : ℕ) := by nlinarith
      have ht3 : (64 : ℝ) ≤ ((1 / 25 : ℝ) * (N : ℝ)) ^ (3 : ℕ) := by
        calc (64 : ℝ) = 16 * 4 := by norm_num
          _ ≤ ((1 / 25 : ℝ) * (N : ℝ)) ^ (2 : ℕ) * ((1 / 25 : ℝ) * (N : ℝ)) := by nlinarith
          _ = ((1 / 25 : ℝ) * (N : ℝ)) ^ (3 : ℕ) := by ring
      have ht4 : (64 : ℝ) * ((1 / 25 : ℝ) * (N : ℝ)) ≤ ((1 / 25 : ℝ) * (N : ℝ)) ^ (4 : ℕ) := by
        calc (64 : ℝ) * ((1 / 25 : ℝ) * (N : ℝ))
            ≤ ((1 / 25 : ℝ) * (N : ℝ)) ^ (3 : ℕ) * ((1 / 25 : ℝ) * (N : ℝ)) := by nlinarith
          _ = ((1 / 25 : ℝ) * (N : ℝ)) ^ (4 : ℕ) := by ring
      linarith
    have h1 : Real.log ((N : ℝ) + 1) ≤ 4 * Real.log ((1 / 25 : ℝ) * (N : ℝ)) := by
      have hlg := Real.log_le_log (by linarith) h4
      rw [Real.log_pow] at hlg; push_cast at hlg; exact hlg
    have h2 : Real.log ((1 / 25 : ℝ) * (N : ℝ)) ≤ (1 / 25 : ℝ) * (N : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by linarith)
    linarith
  have hnum : (1 / 2 : ℝ) * (N : ℝ) ≤ (N : ℝ) * Real.log 2 - Real.log ((N : ℝ) + 1) := by nlinarith
  exact (div_le_div_of_nonneg_right hnum hlog_pos.le).trans hcheb

private lemma sum_inv_primesLE_le (K : ℕ) (hK : 4 ≤ K) :
    ∑ p ∈ K.primesLE, (1 : ℝ) / (p : ℝ) ≤ 1 + 15 * Real.log ((Nat.log 2 K + 1 : ℕ) : ℝ) := by
  let J := Nat.log 2 K + 1
  have hJ2 : 2 ≤ J := by
    have : 2 ≤ Nat.log 2 K := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  have hKlt : K < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) K
  let blk : ℕ → Finset ℕ := fun j => ((2 ^ (j + 1)).primesLE).filter (fun p => 2 ^ j < p)
  let U : Finset ℕ := (Ico 1 J).biUnion blk
  have hsub : K.primesLE ⊆ insert 2 U := by
    intro p hp
    have hpr : p.Prime := Nat.prime_of_mem_primesLE hp
    have hple : p ≤ K := Nat.le_of_mem_primesLE hp
    by_cases hp2 : p = 2
    · exact mem_insert.mpr (Or.inl hp2)
    · refine mem_insert.mpr (Or.inr ?_)
      dsimp only [U, blk]
      rw [mem_biUnion]
      have hp3 : 3 ≤ p := by have := hpr.two_le; omega
      let j := Nat.log 2 (p - 1)
      have hj1 : 1 ≤ j := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have hpow_le : 2 ^ j ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
      have hpow_gt : p - 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (p - 1)
      have hjlt : j < J := by
        have hle_j : 2 ^ j < 2 ^ J := by omega
        exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hle_j
      refine ⟨j, mem_Ico.mpr ⟨hj1, hjlt⟩, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hpr⟩, by omega⟩⟩
  let invP : ℕ → ℝ := fun p => (1 : ℝ) / (p : ℝ)
  have hinvP_nn : ∀ p : ℕ, 0 ≤ invP p := fun _ => by dsimp [invP]; positivity
  have hsum1 : ∑ p ∈ K.primesLE, invP p ≤ (1 : ℝ) / 2 + ∑ j ∈ Ico 1 J, ∑ p ∈ blk j, invP p := by
    have hs1 : ∑ p ∈ K.primesLE, invP p ≤ ∑ p ∈ insert 2 U, invP p :=
      sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hinvP_nn p
    have hs2 : ∑ p ∈ insert 2 U, invP p ≤ (1 : ℝ) / 2 + ∑ p ∈ U, invP p := by
      by_cases h2 : 2 ∈ U
      · rw [insert_eq_of_mem h2]; linarith
      · rw [sum_insert h2]; dsimp [invP]; norm_num
    have hs3 : ∑ p ∈ U, invP p ≤ ∑ j ∈ Ico 1 J, ∑ p ∈ blk j, invP p :=
      sum_biUnion_le_sum (Ico 1 J) blk invP hinvP_nn
    linarith
  have hblock : ∀ j ∈ Ico 1 J, ∑ p ∈ blk j, invP p ≤ 15 / ((j + 1 : ℕ) : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
    have hpow2 : 2 ≤ 2 ^ (j + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hcard : ((blk j).card : ℝ) ≤
        5 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log ((2 ^ (j + 1) : ℕ) : ℝ) := by
      have h1 : (blk j).card ≤ (2 ^ (j + 1)).primesLE.card := card_filter_le _ _
      exact (Nat.cast_le.mpr h1).trans (pi_upper (2 ^ (j + 1)) hpow2)
    have hterm : ∑ p ∈ blk j, invP p ≤ ((blk j).card : ℝ) * (1 / ((2 ^ j : ℕ) : ℝ)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun p hp => ?_
      have hgt : 2 ^ j < p := (mem_filter.mp hp).2
      dsimp [invP]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hgt.le)
    have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_eq : Real.log ((2 ^ (j + 1) : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow]; norm_num
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have h2j1 : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by
      rw [pow_succ]; push_cast; ring
    calc ∑ p ∈ blk j, invP p
        ≤ (5 * ((2 ^ (j + 1) : ℕ) : ℝ) / Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) *
            (1 / ((2 ^ j : ℕ) : ℝ)) :=
          hterm.trans (mul_le_mul_of_nonneg_right hcard (by positivity))
      _ = 10 / (((j + 1 : ℕ) : ℝ) * Real.log 2) := by
          rw [hlog_eq, h2j1]; field_simp; norm_num
      _ ≤ 15 / ((j + 1 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hj1R : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
          nlinarith
  have hsum2 : ∑ j ∈ Ico 1 J, (15 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ 15 * Real.log (J : ℝ) := by
    have hshift : ∑ j ∈ Ico 1 J, (15 : ℝ) / ((j + 1 : ℕ) : ℝ) =
        15 * (∑ n ∈ Icc 1 J, (1 : ℝ) / (n : ℝ) - 1) := by
      have hsub1 : ∑ n ∈ Icc 1 J, (1 : ℝ) / (n : ℝ) =
          1 + ∑ n ∈ Icc 2 J, (1 : ℝ) / (n : ℝ) := by
        rw [show Icc 1 J = insert 1 (Icc 2 J) by ext x; simp only [mem_Icc, mem_insert]; omega]
        rw [sum_insert (by simp)]; norm_num
      have hbij : ∑ j ∈ Ico 1 J, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) = ∑ n ∈ Icc 2 J, (1 : ℝ) / (n : ℝ) := by
        refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [mem_Ico, mem_Icc] at hj ⊢; omega
        · intro a _ b _ h; omega
        · intro n hn; simp only [mem_Icc] at hn; exact ⟨n - 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hsub1, add_sub_cancel_left, ← hbij, mul_sum]
      refine sum_congr rfl fun j _ => by ring
    rw [hshift]
    have := sum_inv_le_one_add_log J (by omega)
    linarith
  have hsum_blk : ∑ j ∈ Ico 1 J, ∑ p ∈ blk j, invP p ≤ 15 * Real.log (J : ℝ) :=
    (sum_le_sum hblock).trans hsum2
  change ∑ p ∈ K.primesLE, invP p ≤ _
  linarith

private lemma prod_one_sub_inv_primesLE_ge (K : ℕ) (hK : 4 ≤ K) :
    Real.exp (-2) / ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ (30 : ℕ) ≤
      ∏ p ∈ K.primesLE, (1 - (1 : ℝ) / (p : ℝ)) := by
  have hfac : ∀ p ∈ K.primesLE, Real.exp (-(2 : ℝ) / (p : ℝ)) ≤ 1 - (1 : ℝ) / (p : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primesLE hp).two_le
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hpos : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpR
      linarith
    have hinv : Real.log ((1 - 1 / (p : ℝ))⁻¹) ≤ 2 / (p : ℝ) := by
      have h1 : (1 - 1 / (p : ℝ))⁻¹ - 1 = 1 / ((p : ℝ) - 1) := by
        have hne1 : (p : ℝ) ≠ 0 := by linarith
        have hne2 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      have h2 : Real.log ((1 - 1 / (p : ℝ))⁻¹) ≤ (1 - 1 / (p : ℝ))⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      have h3 : 1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      linarith
    rw [Real.log_inv] at hinv
    calc Real.exp (-(2 : ℝ) / (p : ℝ))
        ≤ Real.exp (Real.log (1 - 1 / (p : ℝ))) := Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
      _ = 1 - 1 / (p : ℝ) := Real.exp_log hpos
  have hprod_ge : Real.exp (-(2 : ℝ) * ∑ p ∈ K.primesLE, (1 : ℝ) / (p : ℝ)) ≤
      ∏ p ∈ K.primesLE, (1 - (1 : ℝ) / (p : ℝ)) := by
    have heq : Real.exp (-(2 : ℝ) * ∑ p ∈ K.primesLE, (1 : ℝ) / (p : ℝ)) =
        ∏ p ∈ K.primesLE, Real.exp (-(2 : ℝ) / (p : ℝ)) := by
      rw [← Real.exp_sum, mul_sum]
      congr 1; refine sum_congr rfl fun p _ => by ring
    rw [heq]
    exact prod_le_prod (fun _ _ => (Real.exp_pos _).le) hfac
  have hsum := sum_inv_primesLE_le K hK
  have hJpos : (0 : ℝ) < ((Nat.log 2 K + 1 : ℕ) : ℝ) := by positivity
  have hlog30 : (30 : ℝ) * Real.log ((Nat.log 2 K + 1 : ℕ) : ℝ) =
      Real.log (((Nat.log 2 K + 1 : ℕ) : ℝ) ^ (30 : ℕ)) := by
    rw [Real.log_pow]; norm_num
  have hexp_eq : Real.exp (-2) / ((Nat.log 2 K + 1 : ℕ) : ℝ) ^ (30 : ℕ) =
      Real.exp (-2 - 30 * Real.log ((Nat.log 2 K + 1 : ℕ) : ℝ)) := by
    rw [sub_eq_add_neg, Real.exp_add, hlog30, Real.exp_neg (Real.log _),
      Real.exp_log (pow_pos hJpos 30), div_eq_mul_inv]
  rw [hexp_eq]
  exact (Real.exp_le_exp.mpr (by linarith)).trans hprod_ge

private lemma prod_one_sub_inv_primesLE_le_inv_log (z : ℕ) (hz : 2 ≤ z) :
    ∏ p ∈ z.primesLE, (1 - (1 : ℝ) / (p : ℝ)) ≤ 1 / Real.log (z : ℝ) := by
  have hlog_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hprod_pos : 0 < ∏ p ∈ z.primesLE, (1 - (1 : ℝ) / (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  rw [le_div_iff₀ hlog_pos]
  suffices h : ∑ n ∈ Icc 1 z, (1 : ℝ) / (n : ℝ) ≤
      ∏ p ∈ z.primesLE, (1 - (1 : ℝ) / (p : ℝ))⁻¹ by
    have h1 := (log_le_sum_inv z (by omega)).trans h
    rw [prod_inv_distrib] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hprod_pos.le
    rwa [mul_inv_cancel₀ hprod_pos.ne'] at h2
  have hgeom : ∀ p ∈ z.primesLE,
      ∑ k ∈ range (z + 1), (1 : ℝ) / (p : ℝ) ^ k ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
    have hlt1 : (1 : ℝ) / (p : ℝ) < 1 := by
      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    have hsum_eq : ∑ k ∈ range (z + 1), (1 : ℝ) / (p : ℝ) ^ k =
        (1 - ((1 : ℝ) / (p : ℝ)) ^ (z + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
      have h1 : ∀ k, (1 : ℝ) / (p : ℝ) ^ k = ((1 : ℝ) / (p : ℝ)) ^ k := fun k => by rw [one_div_pow]
      simp_rw [h1]
      rw [geom_sum_eq hlt1.ne]
      have hne1 : (1 : ℝ) / (p : ℝ) - 1 ≠ 0 := by linarith
      have hne2 : (1 : ℝ) - 1 / (p : ℝ) ≠ 0 := by linarith
      rw [div_eq_div_iff hne1 hne2]; ring
    rw [hsum_eq, ← one_div]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (z + 1) := by positivity
    linarith
  have hprod_geom : ∏ p ∈ z.primesLE, (∑ k ∈ range (z + 1), (1 : ℝ) / (p : ℝ) ^ k) ≤
      ∏ p ∈ z.primesLE, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
    prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by positivity) hgeom
  refine le_trans ?_ hprod_geom
  rw [Finset.prod_sum]
  have hsub : Icc 1 z ⊆ (z.primesLE.pi fun _ => range (z + 1)).image
      (fun e => ∏ p ∈ z.primesLE.attach, p.1 ^ (e p.1 p.2)) := by
    intro n hn
    rw [mem_Icc] at hn
    rw [mem_image]
    refine ⟨fun p _ => n.factorization p, ?_, ?_⟩
    · rw [Finset.mem_pi]
      intro p hp
      rw [mem_range]
      have hpr := Nat.prime_of_mem_primesLE hp
      have hpow : p ^ n.factorization p ≤ n :=
        Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n p)
      have h2pow : 2 ^ n.factorization p ≤ n :=
        (Nat.pow_le_pow_left hpr.two_le _).trans hpow
      have hlt : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
      omega
    · have hpf_sub : n.primeFactors ⊆ z.primesLE := by
        intro p hp
        exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hn.2,
          Nat.prime_of_mem_primeFactors hp⟩
      calc ∏ p ∈ z.primesLE.attach, p.1 ^ n.factorization p.1
          = ∏ p ∈ z.primesLE, p ^ n.factorization p := prod_attach z.primesLE (fun p => p ^ n.factorization p)
        _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
            symm
            refine prod_subset hpf_sub fun p _ hpnot => ?_
            have h0 : n.factorization p = 0 := by
              by_contra hne
              exact hpnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primesLE ‹_›,
                (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primesLE ‹_›) (by omega)).mpr (by omega),
                by omega⟩)
            simp [h0]
        _ = n := by
            rw [← Nat.prod_factorization_eq_prod_primeFactors]
            exact Nat.prod_factorization_pow_eq_self (by omega)
  let invN : ℕ → ℝ := fun n => (1 : ℝ) / (n : ℝ)
  have hinvN : ∀ n : ℕ, 0 ≤ invN n := fun _ => by dsimp [invN]; positivity
  calc ∑ n ∈ Icc 1 z, invN n
      ≤ ∑ n ∈ (z.primesLE.pi fun _ => range (z + 1)).image
          (fun e => ∏ p ∈ z.primesLE.attach, p.1 ^ (e p.1 p.2)), invN n :=
        sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hinvN n
    _ ≤ ∑ e ∈ z.primesLE.pi (fun _ => range (z + 1)),
          invN (∏ p ∈ z.primesLE.attach, p.1 ^ (e p.1 p.2)) :=
        sum_image_le_of_nonneg _ _ invN hinvN
    _ = ∑ e ∈ z.primesLE.pi (fun _ => range (z + 1)),
          ∏ p ∈ z.primesLE.attach, (1 : ℝ) / (p.1 : ℝ) ^ (e p.1 p.2) := by
        refine sum_congr rfl fun e _ => ?_
        dsimp [invN]
        rw [Nat.cast_prod, one_div, ← prod_inv_distrib]
        refine prod_congr rfl fun p _ => by rw [Nat.cast_pow, one_div]

private lemma exists_K_and_z1 (A R : ℝ) (hA : 2 ≤ A) (_hR : 0 < R) :
    ∃ K z₁ : ℕ, 1000 ≤ K ∧ R ≤ (K : ℝ) ∧ K ≤ z₁ ∧
      2 * A ≤ (∏ p ∈ z₁.primesLE, (1 - (1 : ℝ) / (p : ℝ))) * (K : ℝ) * Real.log (K : ℝ) ∧
      (∏ p ∈ z₁.primesLE, (1 - (1 : ℝ) / (p : ℝ))) * (K : ℝ) * Real.log (K : ℝ) ≤ 4 * A := by
  -- First find K ≥ max(1000, ⌈R⌉) with (∏_{p ≤ K} (1 - 1/p)) * K * log K ≥ 4 * A
  have hexK : ∃ K : ℕ, 1000 ≤ K ∧ R ≤ (K : ℝ) ∧
      4 * A ≤ (∏ p ∈ K.primesLE, (1 - (1 : ℝ) / (p : ℝ))) * (K : ℝ) * Real.log (K : ℝ) := by
    -- For K = 2^m with large m: Nat.log 2 K + 1 = m + 1, K * log K ≥ 2^m, while (m+1)^30 grows polynomially.
    -- Use elementary bound: for m ≥ 200, (m + 1)^30 ≤ 2^(m / 2), or directly m + 1 ≤ 2^(m/60) for large m.
    -- Even simpler: by tendsto_pow_const_div_const_pow_of_one_lt
    have htend : Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (30 : ℕ) / (2 : ℝ) ^ m) atTop (𝓝 0) := by
      have h1 := tendsto_pow_const_div_const_pow_of_one_lt (30 : ℕ) (by norm_num : (1 : ℝ) < 2)
      have h2 := h1.comp (tendsto_add_atTop_nat 1)
      have h3 : (fun m : ℕ => ((m + 1 : ℕ) : ℝ) ^ (30 : ℕ) / (2 : ℝ) ^ m) =
          fun m : ℕ => 2 * (((m + 1 : ℕ) : ℝ) ^ (30 : ℕ) / (2 : ℝ) ^ (m + 1)) := by
        ext m; rw [pow_succ]; ring
      rw [h3]
      simpa using h2.const_mul 2
    have hpos : (0 : ℝ) < Real.exp (-2) / (4 * A) := by positivity
    have hev := (tendsto_order.mp htend).2 (Real.exp (-2) / (4 * A)) hpos
    rw [Filter.eventually_atTop] at hev
    obtain ⟨m₀, hm₀⟩ := hev
    let m := max m₀ (max 20 (Nat.ceil R + 1))
    refine ⟨2 ^ m, ?_, ?_, ?_⟩
    · calc 1000 ≤ 2 ^ 10 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    · have h1 : R ≤ (m : ℝ) := by
        have : (Nat.ceil R : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show Nat.ceil R ≤ m by omega)
        exact (Nat.le_ceil R).trans this
      have h2 : (m : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self.le
      linarith
    · have hm_ge : m₀ ≤ m := le_max_left _ _
      have hlt := hm₀ m hm_ge
      have hK4 : 4 ≤ 2 ^ m := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hprod := prod_one_sub_inv_primesLE_ge (2 ^ m) hK4
      have hlog2m : Nat.log 2 (2 ^ m) = m := Nat.log_pow (by norm_num) m
      rw [hlog2m] at hprod
      have hlogK_ge : (1 : ℝ) ≤ Real.log ((2 ^ m : ℕ) : ℝ) := by
        have h1 : Real.exp 1 ≤ ((2 ^ m : ℕ) : ℝ) := by
          have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          have : (3 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by
            exact_mod_cast (show 3 ≤ 2 ^ m by
              calc 3 ≤ 2 ^ 2 := by norm_num
                _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega))
          linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log ((2 ^ m : ℕ) : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
      have hdiv : 4 * A ≤ Real.exp (-2) / ((m + 1 : ℕ) : ℝ) ^ (30 : ℕ) * ((2 ^ m : ℕ) : ℝ) := by
        have h1 : ((m + 1 : ℕ) : ℝ) ^ (30 : ℕ) / (2 : ℝ) ^ m < Real.exp (-2) / (4 * A) := hlt
        rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
        rw [Nat.cast_pow, Nat.cast_ofNat, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        linarith
      have hKpos : 0 ≤ ((2 ^ m : ℕ) : ℝ) * Real.log ((2 ^ m : ℕ) : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hprod hKpos
      have hstep2 := le_mul_of_one_le_right (by positivity : 0 ≤ Real.exp (-2) / ((m + 1 : ℕ) : ℝ) ^ (30 : ℕ) * ((2 ^ m : ℕ) : ℝ)) hlogK_ge
      linarith
  obtain ⟨K, hK1000, hKR, hKprod⟩ := hexK
  -- Now find minimal z₁ ≥ K such that (∏_{p ≤ z₁} (1 - 1/p)) * K * log K ≤ 4 * A
  let P (z : ℕ) : Prop := K ≤ z ∧
    (∏ p ∈ z.primesLE, (1 - (1 : ℝ) / (p : ℝ))) * (K : ℝ) * Real.log (K : ℝ) ≤ 4 * A
  have hexz : ∃ z, P z := by
    let Z := max K (Nat.ceil (Real.exp ((K : ℝ) * Real.log (K : ℝ) / (4 * A))) + 2)
    refine ⟨Z, le_max_left _ _, ?_⟩
    have hZ2 : 2 ≤ Z := by omega
    have hle := prod_one_sub_inv_primesLE_le_inv_log Z hZ2
    have hKlog_pos : 0 < (K : ℝ) * Real.log (K : ℝ) :=
      mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (show 1 < K by omega)))
    have hlogZ : (K : ℝ) * Real.log (K : ℝ) / (4 * A) ≤ Real.log (Z : ℝ) := by
      have h1 : Real.exp ((K : ℝ) * Real.log (K : ℝ) / (4 * A)) ≤ (Z : ℝ) := by
        have h2 : Nat.ceil (Real.exp ((K : ℝ) * Real.log (K : ℝ) / (4 * A))) ≤ Z := by omega
        exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
      calc (K : ℝ) * Real.log (K : ℝ) / (4 * A)
          = Real.log (Real.exp ((K : ℝ) * Real.log (K : ℝ) / (4 * A))) := (Real.log_exp _).symm
        _ ≤ Real.log (Z : ℝ) := Real.log_le_log (Real.exp_pos _) h1
    have hlogZ_pos : 0 < Real.log (Z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
    have hprod_le : (∏ p ∈ Z.primesLE, (1 - (1 : ℝ) / (p : ℝ))) * ((K : ℝ) * Real.log (K : ℝ)) ≤
        (1 / Real.log (Z : ℝ)) * ((K : ℝ) * Real.log (K : ℝ)) :=
      mul_le_mul_of_nonneg_right hle hKlog_pos.le
    have hdiv_le : (1 / Real.log (Z : ℝ)) * ((K : ℝ) * Real.log (K : ℝ)) ≤ 4 * A := by
      rw [one_div_mul_eq_div, div_le_iff₀ hlogZ_pos]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * A)).mp hlogZ
      linarith
    linarith
  let z₁ := Nat.find hexz
  have hz₁ : P z₁ := Nat.find_spec hexz
  refine ⟨K, z₁, hK1000, hKR, hz₁.1, ?_, hz₁.2⟩
  by_cases hEq : z₁ = K
  · rw [hEq]; linarith
  · have hlt : K ≤ z₁ - 1 := by omega
    have hnot : ¬ P (z₁ - 1) := Nat.find_min hexz (by omega)
    have hgt : 4 * A < (∏ p ∈ (z₁ - 1).primesLE, (1 - (1 : ℝ) / (p : ℝ))) * (K : ℝ) * Real.log (K : ℝ) := by
      by_contra hle; push Not at hle; exact hnot ⟨hlt, hle⟩
    have hstep : (1 / 2 : ℝ) * (∏ p ∈ (z₁ - 1).primesLE, (1 - (1 : ℝ) / (p : ℝ))) ≤
        ∏ p ∈ z₁.primesLE, (1 - (1 : ℝ) / (p : ℝ)) := by
      by_cases hpr : z₁.Prime
      · have hmem : z₁ ∉ (z₁ - 1).primesLE := by
          intro hm; have := Nat.le_of_mem_primesLE hm; omega
        have hins : z₁.primesLE = insert z₁ (z₁ - 1).primesLE := by
          ext p; simp only [Nat.mem_primesLE, mem_insert]; constructor
          · rintro ⟨hle, hp⟩
            by_cases he : p = z₁
            · exact Or.inl he
            · exact Or.inr ⟨by omega, hp⟩
          · rintro (rfl | ⟨hle, hp⟩)
            · exact ⟨le_rfl, hpr⟩
            · exact ⟨by omega, hp⟩
        rw [hins, prod_insert hmem]
        have hfac : (1 / 2 : ℝ) ≤ 1 - (1 : ℝ) / (z₁ : ℝ) := by
          have hz2 : (2 : ℝ) ≤ (z₁ : ℝ) := by exact_mod_cast hpr.two_le
          have : (1 : ℝ) / (z₁ : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hz2
          linarith
        have hnn : 0 ≤ ∏ p ∈ (z₁ - 1).primesLE, (1 - (1 : ℝ) / (p : ℝ)) := by
          refine prod_nonneg fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          linarith
        exact mul_le_mul_of_nonneg_right hfac hnn
      · have heq : z₁.primesLE = (z₁ - 1).primesLE := by
          ext p; simp only [Nat.mem_primesLE]; constructor
          · rintro ⟨hle, hp⟩
            have hne : p ≠ z₁ := fun h => hpr (h ▸ hp)
            exact ⟨by omega, hp⟩
          · rintro ⟨hle, hp⟩; exact ⟨by omega, hp⟩
        rw [heq]
        have hnn : 0 ≤ ∏ p ∈ (z₁ - 1).primesLE, (1 - (1 : ℝ) / (p : ℝ)) := by
          refine prod_nonneg fun p hp => ?_
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).two_le
          have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
          linarith
        linarith
    have hKlog_pos : 0 < (K : ℝ) * Real.log (K : ℝ) :=
      mul_pos (by positivity) (Real.log_pos (by exact_mod_cast (show 1 < K by omega)))
    have hmul := mul_le_mul_of_nonneg_right hstep hKlog_pos.le
    linarith

/- ## Part 3: Selberg upper-bound sieve in arithmetic progressions -/

private lemma card_Ioc_mod_abs_le_one (a b M r₀ : ℕ) (hab : a ≤ b) (hM : 1 ≤ M) (hr₀ : r₀ < M) :
    |((((Ioc a b).filter (fun n => n % M = r₀)).card : ℝ) - ((b - a : ℕ) : ℝ) / (M : ℝ))| ≤ 1 := by
  let S := (Ioc a b).filter (fun n => n % M = r₀)
  let r' := (r₀ + M - (a + 1) % M) % M
  have hr'_lt : r' < M := Nat.mod_lt _ (by omega)
  have hmod_r' : (a + 1 + r') % M = r₀ := by
    have h1 : (a + 1) % M < M := Nat.mod_lt _ (by omega)
    have h2 : ((a + 1) % M + (r₀ + M - (a + 1) % M)) % M = r₀ := by
      have : (a + 1) % M + (r₀ + M - (a + 1) % M) = r₀ + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr₀]
    calc (a + 1 + r') % M
        = ((a + 1) % M + r' % M) % M := Nat.add_mod _ _ _
      _ = (((a + 1) % M) % M + (r₀ + M - (a + 1) % M) % M) % M := by
          rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt hr'_lt]
      _ = ((a + 1) % M + (r₀ + M - (a + 1) % M)) % M := (Nat.add_mod _ _ _).symm
      _ = r₀ := h2
  have hbound : ((b - a) / M : ℕ) ≤ S.card ∧ S.card ≤ (b - a) / M + 1 := by
    by_cases hle : a + 1 + r' ≤ b
    · let q := (b - (a + 1 + r')) / M
      have hS_eq : S = (range (q + 1)).image (fun j => a + 1 + r' + j * M) := by
        ext n
        simp only [S, mem_filter, mem_Ioc, mem_image, mem_range]
        constructor
        · rintro ⟨⟨ha, hb⟩, hmod⟩
          have hge : a + 1 + r' ≤ n := by
            by_contra hlt; push Not at hlt
            have hd : n - (a + 1) < r' := by omega
            have h1 : (n - (a + 1)) % M = r' := by
              have hadd : (a + 1) + (n - (a + 1)) = n := by omega
              have hmod1 : ((a + 1) % M + (n - (a + 1)) % M) % M = r₀ := by
                rw [← Nat.add_mod, hadd, hmod]
              have h3 : (n - (a + 1)) < M := by omega
              rw [Nat.mod_eq_of_lt h3] at hmod1
              have h4 : (a + 1) % M < M := Nat.mod_lt _ (by omega)
              have h5 : (a + 1) % M + (n - (a + 1)) < 2 * M := by omega
              by_cases hltM : (a + 1) % M + (n - (a + 1)) < M
              · rw [Nat.mod_eq_of_lt hltM] at hmod1
                dsimp [r']
                have : r₀ + M - (a + 1) % M = M + (n - (a + 1)) := by omega
                rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt h3]
              · have : (a + 1) % M + (n - (a + 1)) = M + r₀ := by
                  have := Nat.mod_eq_sub_mod (show M ≤ (a + 1) % M + (n - (a + 1)) by omega)
                  rw [Nat.mod_eq_of_lt (by omega : (a + 1) % M + (n - (a + 1)) - M < M)] at this
                  omega
                dsimp [r']
                have : r₀ + M - (a + 1) % M = n - (a + 1) := by omega
                rw [this, Nat.mod_eq_of_lt h3]
            have : n - (a + 1) = r' := by rw [← h1, Nat.mod_eq_of_lt (by omega)]
            omega
          have hdvd : M ∣ n - (a + 1 + r') := by
            rw [Nat.dvd_iff_mod_eq_zero]
            have h1 : (a + 1 + r') + (n - (a + 1 + r')) = n := by omega
            have h2 : ((a + 1 + r') % M + (n - (a + 1 + r')) % M) % M = r₀ := by
              rw [← Nat.add_mod, h1, hmod]
            rw [hmod_r'] at h2
            have h3 : (n - (a + 1 + r')) % M < M := Nat.mod_lt _ (by omega)
            by_cases hltM : r₀ + (n - (a + 1 + r')) % M < M
            · rw [Nat.mod_eq_of_lt hltM] at h2; omega
            · have := Nat.mod_eq_sub_mod (show M ≤ r₀ + (n - (a + 1 + r')) % M by omega)
              rw [Nat.mod_eq_of_lt (by omega : r₀ + (n - (a + 1 + r')) % M - M < M)] at this
              omega
          refine ⟨(n - (a + 1 + r')) / M, ?_, ?_⟩
          · have : (n - (a + 1 + r')) / M ≤ q := Nat.div_le_div_right (by omega)
            omega
          · have hmul : (n - (a + 1 + r')) / M * M = n - (a + 1 + r') := Nat.div_mul_cancel hdvd
            omega
        · rintro ⟨j, hj, rfl⟩
          have hjle : j * M ≤ b - (a + 1 + r') := by
            have : j ≤ q := by omega
            exact (Nat.mul_le_mul_right M this).trans (Nat.div_mul_le_self _ M)
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [Nat.add_mul_mod_self_right, hmod_r']
      have hcard : S.card = q + 1 := by
        rw [hS_eq, card_image_of_injective _ (fun j₁ j₂ h => by
          have : j₁ * M = j₂ * M := by omega
          exact Nat.eq_of_mul_eq_mul_right (by omega) this), card_range]
      rw [hcard]
      have hq1 : (b - a) / M ≤ q + 1 := by
        have : b - a ≤ (b - (a + 1 + r')) + M := by omega
        have h1 : (b - a) / M ≤ ((b - (a + 1 + r')) + M) / M := Nat.div_le_div_right this
        rwa [Nat.add_div_right _ (by omega)] at h1
      have hq2 : q ≤ (b - a) / M := Nat.div_le_div_right (by omega)
      omega
    · have hS_empty : S = ∅ := by
        ext n
        simp only [S, mem_filter, mem_Ioc, notMem_empty, iff_false, not_and]
        intro ⟨ha, hb⟩ hmod
        have hltM : n - (a + 1) < M := by omega
        have hadd : (a + 1) + (n - (a + 1)) = n := by omega
        have hmod1 : ((a + 1) % M + (n - (a + 1))) % M = r₀ := by
          have := Nat.add_mod (a + 1) (n - (a + 1)) M
          rw [hadd, hmod, Nat.mod_eq_of_lt hltM] at this
          exact this.symm
        have h4 : (a + 1) % M < M := Nat.mod_lt _ (by omega)
        have heq : r' = n - (a + 1) := by
          by_cases hlt2 : (a + 1) % M + (n - (a + 1)) < M
          · rw [Nat.mod_eq_of_lt hlt2] at hmod1
            dsimp [r']
            have : r₀ + M - (a + 1) % M = M + (n - (a + 1)) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hltM]
          · have := Nat.mod_eq_sub_mod (show M ≤ (a + 1) % M + (n - (a + 1)) by omega)
            rw [Nat.mod_eq_of_lt (by omega : (a + 1) % M + (n - (a + 1)) - M < M)] at this
            dsimp [r']
            have : r₀ + M - (a + 1) % M = n - (a + 1) := by omega
            rw [this, Nat.mod_eq_of_lt hltM]
        omega
      rw [hS_empty, card_empty]
      have h0 : (b - a) / M = 0 := Nat.div_eq_of_lt (by omega)
      omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hdiv1 : (((b - a) / M : ℕ) : ℝ) ≤ ((b - a : ℕ) : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMpos]
    exact_mod_cast Nat.div_mul_le_self (b - a) M
  have hdiv2 : ((b - a : ℕ) : ℝ) / (M : ℝ) < (((b - a) / M : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hMpos]
    have hlt : b - a < ((b - a) / M + 1) * M := by
      have := Nat.div_add_mod (b - a) M
      have := Nat.mod_lt (b - a) (show 0 < M by omega)
      nlinarith
    exact_mod_cast hlt
  have h1 : (((b - a) / M : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hbound.1
  have h2 : (S.card : ℝ) ≤ (((b - a) / M : ℕ) : ℝ) + 1 := by exact_mod_cast hbound.2
  rw [abs_le]; constructor <;> linarith

private lemma card_Icc_coprime_eq_totient (d : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 d).filter (fun t => Nat.Coprime t d)).card = d.totient := by
  rw [Nat.totient]
  refine Finset.card_bij (fun t _ => t % d) ?_ ?_ ?_
  · intro t ht
    simp only [mem_filter, mem_Icc, mem_range] at ht ⊢
    refine ⟨Nat.mod_lt t (by omega), ?_⟩
    rw [Nat.Coprime, Nat.gcd_comm, ← Nat.gcd_rec]
    exact ht.2.symm
  · intro t₁ h1 t₂ h2 heq
    simp only [mem_filter, mem_Icc] at h1 h2
    by_cases h1d : t₁ = d
    · by_cases h2d : t₂ = d
      · exact h1d.trans h2d.symm
      · rw [h1d, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
    · by_cases h2d : t₂ = d
      · rw [h2d, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at heq; omega
      · rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
  · intro r hr
    simp only [mem_filter, mem_range] at hr
    by_cases hr0 : r = 0
    · subst hr0
      refine ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd, le_rfl⟩, ?_⟩, Nat.mod_self d⟩
      have hd1 : d = 1 := by simpa [Nat.Coprime] using hr.2
      subst hd1; simp
    · refine ⟨r, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hr.1.le⟩, hr.2.symm⟩, Nat.mod_eq_of_lt hr.1⟩

private lemma selberg_ap_primes (a b d' c z : ℕ) (hab : a ≤ b) (hd' : 1 ≤ d') (hz : 2 * d' ≤ z) :
    (((Ioc a b).filter (fun n => n.Prime ∧ n % d' = c % d')).card : ℝ) ≤
      (z : ℝ) + 2 * ((b - a : ℕ) : ℝ) / ((d'.totient : ℝ) * Real.log ((z / d' : ℕ) : ℝ)) +
        (z : ℝ) ^ 2 := by
  let S_all := (Ioc a b).filter (fun n => n.Prime ∧ n % d' = c % d')
  let S₁ := S_all.filter (· ≤ z)
  let S₂ := S_all.filter (fun p => z < p)
  have hsplit : S_all.card = S₁.card + S₂.card := by
    have hu : S_all = S₁ ∪ S₂ := by
      ext p; simp only [S₁, S₂, mem_union, mem_filter]; constructor
      · intro hp; by_cases h : p ≤ z
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hd_s : Disjoint S₁ S₂ := by
      rw [disjoint_left]; intro p h1 h2; simp only [S₁, S₂, mem_filter] at h1 h2; omega
    rw [hu, card_union_of_disjoint hd_s]
  have hS₁ : (S₁.card : ℝ) ≤ (z : ℝ) := by
    have hsub : S₁ ⊆ Icc 1 z := by
      intro p hp
      simp only [S₁, S_all, mem_filter, mem_Icc] at hp ⊢
      exact ⟨hp.1.2.1.one_le, hp.2⟩
    exact_mod_cast (card_le_card hsub).trans (by simp)
  -- Selberg sieve on D = {k ∈ Icc 1 z : Squarefree k ∧ Nat.Coprime k d'}
  let D : Finset ℕ := (Icc 1 z).filter (fun k => Squarefree k ∧ Nat.Coprime k d')
  have h1D : 1 ∈ D := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, squarefree_one, Nat.coprime_one_left d'⟩
  let g : ℕ → ℝ := fun k => (1 : ℝ) / (k : ℝ)
  let h : ℕ → ℝ := fun k => (1 : ℝ) / (k.totient : ℝ)
  have hg_pos : ∀ {k : ℕ}, 1 ≤ k → 0 < g k := fun hk => by dsimp [g]; positivity
  have hh_pos : ∀ {k : ℕ}, 1 ≤ k → 0 < h k := fun hk => by
    dsimp [h]; exact one_div_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega)))
  let Sval : ℝ := ∑ r ∈ D, h r
  have hS_pos : 0 < Sval := by
    have h1 : h 1 ≤ Sval :=
      single_le_sum (f := h) (fun r hr => (hh_pos (mem_Icc.mp (mem_filter.mp hr).1).1).le) h1D
    have : h 1 = 1 := by simp [h]
    linarith
  let y : ℕ → ℝ := fun r => muSq r * h r / Sval
  let lam : ℕ → ℝ := fun k => (k : ℝ) * ∑ r ∈ D.filter (k ∣ ·), muSq (r / k) * y r
  -- Property 1: lam 1 = 1
  have hlam1 : lam 1 = 1 := by
    have hf1 : D.filter (1 ∣ ·) = D := by ext r; simp
    simp only [lam, Nat.cast_one, one_mul, hf1, Nat.div_one, y]
    have hterm : ∀ r ∈ D, muSq r * (muSq r * h r / Sval) = h r / Sval := by
      intro r _
      have := muSq_mul_self r
      calc muSq r * (muSq r * h r / Sval) = (muSq r * muSq r) * h r / Sval := by ring
        _ = h r / Sval := by rw [this, one_mul]
    rw [sum_congr rfl hterm, ← sum_div]
    exact div_self hS_pos.ne'
  -- Property 2: inversion ∑_{r ∣ k ∈ D} lam k * g k = y r
  have hinv : ∀ r ∈ D, ∑ k ∈ D.filter (r ∣ ·), lam k * g k = y r := by
    intro r hr
    have hrsq : Squarefree r := (mem_filter.mp hr).2.1
    have hterm : ∀ k ∈ D.filter (r ∣ ·),
        lam k * g k = ∑ m ∈ D.filter (k ∣ ·), muSq (m / k) * y m := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hk).1).1).1
      have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      simp only [lam, g]; field_simp
    rw [sum_congr rfl hterm]
    have hswap :
        ∑ k ∈ D.filter (r ∣ ·), ∑ m ∈ D.filter (k ∣ ·), muSq (m / k) * y m =
          ∑ m ∈ D.filter (r ∣ ·), (∑ t ∈ (m / r).divisors, muSq t) * y m := by
      simp_rw [sum_filter]
      have hpull : ∀ k ∈ D,
          (if r ∣ k then ∑ m ∈ D, if k ∣ m then muSq (m / k) * y m else 0 else 0) =
            ∑ m ∈ D, (if r ∣ k then if k ∣ m then muSq (m / k) * y m else 0 else 0) :=
        fun k _ => by split_ifs <;> simp
      rw [sum_congr rfl hpull, sum_comm]
      have hfilt : ∀ m ∈ D,
          (∑ k ∈ D, if r ∣ k then if k ∣ m then muSq (m / k) * y m else 0 else 0) =
            if r ∣ m then (∑ t ∈ (m / r).divisors, muSq t) * y m else 0 := by
        intro m hm
        have hmsq : Squarefree m := (mem_filter.mp hm).2.1
        have hmcop : Nat.Coprime m d' := (mem_filter.mp hm).2.2
        by_cases hrm : r ∣ m
        · rw [if_pos hrm, sum_mul]
          have hsub : D.filter (fun k => r ∣ k ∧ k ∣ m) = (m / r).divisors.image (fun t => m / t) := by
            ext k
            simp only [D, mem_filter, mem_Icc, mem_image, Nat.mem_divisors]
            constructor
            · rintro ⟨⟨⟨hk1, _⟩, _, _⟩, hrk, hkm⟩
              refine ⟨m / k, ⟨?_, Nat.div_ne_zero_iff.mpr ⟨hrsq.ne_zero,
                Nat.le_of_dvd (Nat.pos_of_ne_zero hmsq.ne_zero) hrm⟩⟩, Nat.div_div_self hkm hmsq.ne_zero⟩
              obtain ⟨a1, ha1⟩ := hrk
              obtain ⟨b1, hb1⟩ := hkm
              have hmk : m / k = b1 := by rw [hb1, Nat.mul_div_cancel_left b1 (by omega)]
              have hmr : m / r = a1 * b1 := by
                have : m = r * (a1 * b1) := by rw [hb1, ha1]; ring
                rw [this, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hrsq.ne_zero)]
              rw [hmk, hmr]; exact dvd_mul_left b1 a1
            · rintro ⟨t, ⟨htmr, _⟩, rfl⟩
              have htm : t ∣ m := htmr.trans (Nat.div_dvd_of_dvd hrm)
              have ht0 : t ≠ 0 := fun h0 => hmsq.ne_zero (by rw [h0, zero_dvd_iff] at htm; exact htm)
              have hmt_dvd : m / t ∣ m := Nat.div_dvd_of_dvd htm
              have hmt_pos : 1 ≤ m / t := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hmsq.ne_zero) htm)
                (Nat.pos_of_ne_zero ht0)
              have hmt_le : m / t ≤ z := (Nat.div_le_self m t).trans (mem_Icc.mp (mem_filter.mp hm).1).2
              have hrmt : r ∣ m / t := by
                obtain ⟨q, hq⟩ := htmr
                have : m = t * (r * q) := by rw [← Nat.mul_div_cancel' hrm, hq]; ring
                exact ⟨q, by rw [this, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ht0)]⟩
              exact ⟨⟨⟨hmt_pos, hmt_le⟩, hmsq.squarefree_of_dvd hmt_dvd,
                hmcop.coprime_dvd_left hmt_dvd⟩, hrmt, hmt_dvd⟩
          have hrew : (∑ k ∈ D, if r ∣ k then if k ∣ m then muSq (m / k) * y m else 0 else 0) =
              ∑ k ∈ D.filter (fun k => r ∣ k ∧ k ∣ m), muSq (m / k) * y m := by
            conv_rhs => rw [Finset.sum_filter]
            refine sum_congr rfl fun k _ => by by_cases h1 : r ∣ k <;> by_cases h2 : k ∣ m <;> simp [h1, h2]
          rw [hrew, hsub, sum_image]
          · refine sum_congr rfl fun t ht => ?_
            have htm : t ∣ m := (Nat.mem_divisors.mp ht).1.trans (Nat.div_dvd_of_dvd hrm)
            rw [Nat.div_div_self htm hmsq.ne_zero]
          · intro t₁ ht₁ t₂ ht₂ heq
            dsimp only at heq
            have h1 : t₁ ∣ m := (Nat.mem_divisors.mp ht₁).1.trans (Nat.div_dvd_of_dvd hrm)
            have h2 : t₂ ∣ m := (Nat.mem_divisors.mp ht₂).1.trans (Nat.div_dvd_of_dvd hrm)
            have hmul1 : (m / t₁) * t₁ = m := Nat.div_mul_cancel h1
            have hmul2 : (m / t₂) * t₂ = m := Nat.div_mul_cancel h2
            rw [heq] at hmul1
            have hpos : 0 < m / t₂ := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hmsq.ne_zero) h2)
              (Nat.pos_of_ne_zero fun h0 => hmsq.ne_zero (by rw [h0, zero_dvd_iff] at h2; exact h2))
            exact Nat.eq_of_mul_eq_mul_left hpos (hmul1.trans hmul2.symm)
        · rw [if_neg hrm]
          refine Finset.sum_eq_zero fun k _ => ?_
          split_ifs with h1 h2
          · exact absurd (h1.trans h2) hrm
          · rfl
          · rfl
      rw [sum_congr rfl hfilt, ← sum_filter]
    rw [hswap]
    have hterm_eq : ∀ m ∈ D.filter (r ∣ ·),
        (∑ t ∈ (m / r).divisors, muSq t) * y m = if m = r then y r else 0 := by
      intro m hm
      have hmsq : Squarefree m := (mem_filter.mp (mem_filter.mp hm).1).2.1
      have hrm : r ∣ m := (mem_filter.mp hm).2
      rw [sum_muSq_divisors (hmsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hrm))]
      by_cases hmr : m = r
      · subst hmr; rw [if_pos rfl, Nat.div_self (Nat.pos_of_ne_zero hrsq.ne_zero), if_pos rfl, one_mul]
      · rw [if_neg hmr]
        have hne1 : m / r ≠ 1 := fun h1 => hmr (by have := Nat.mul_div_cancel' hrm; rw [h1, mul_one] at this; exact this.symm)
        rw [if_neg hne1, zero_mul]
    rw [sum_congr rfl hterm_eq, sum_ite_eq', if_pos (mem_filter.mpr ⟨hr, dvd_refl r⟩)]
  -- Property 3: |lam k| ≤ 1 for all k ∈ D
  have hlam_abs : ∀ k ∈ D, |lam k| ≤ 1 := by
    intro k hk
    have hksq : Squarefree k := (mem_filter.mp hk).2.1
    have hkcop : Nat.Coprime k d' := (mem_filter.mp hk).2.2
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hksq.ne_zero
    let Mset : Finset ℕ := (Icc 1 (z / k)).filter (fun m => Squarefree m ∧ Nat.Coprime m k ∧ Nat.Coprime m d')
    have hfilt_eq : D.filter (k ∣ ·) = Mset.image (k * ·) := by
      ext r
      simp only [D, Mset, mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨⟨hr1, hrz⟩, hrsq, hrcop⟩, hkr⟩
        refine ⟨r / k, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, Nat.mul_div_cancel' hkr⟩
        · exact Nat.div_pos (Nat.le_of_dvd hr1 hkr) hk_pos
        · exact (Nat.le_div_iff_mul_le hk_pos).mpr (by rw [mul_comm, Nat.mul_div_cancel' hkr]; exact hrz)
        · exact hrsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hkr)
        · rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hc
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hc
          exact hp.not_isUnit (hrsq p (by
            rw [← Nat.mul_div_cancel' hkr]
            exact mul_dvd_mul (hpd.trans (Nat.gcd_dvd_right _ _)) (hpd.trans (Nat.gcd_dvd_left _ _))))
        · exact hrcop.coprime_dvd_left (Nat.div_dvd_of_dvd hkr)
      · rintro ⟨m, ⟨⟨hm1, hmz⟩, hmsq, hcopk, hcopd⟩, rfl⟩
        have hkm_le : k * m ≤ z := by have := (Nat.le_div_iff_mul_le hk_pos).mp hmz; linarith
        exact ⟨⟨⟨Nat.mul_pos hk_pos hm1, hkm_le⟩,
          (Nat.squarefree_mul hcopk.symm).mpr ⟨hksq, hmsq⟩, hkcop.mul_left hcopd⟩, dvd_mul_right k m⟩
    have hlam_form : lam k = (muSq k * ((k : ℝ) / (k.totient : ℝ)) / Sval) * ∑ m ∈ Mset, h m := by
      simp only [lam, hfilt_eq, sum_image (fun a1 _ b1 _ hEq => Nat.eq_of_mul_eq_mul_left hk_pos hEq)]
      have hterm : ∀ m ∈ Mset,
          muSq (k * m / k) * y (k * m) = (muSq k * h k / Sval) * h m := by
        intro m hm
        obtain ⟨_, hmsq, hcopk, _⟩ := mem_filter.mp hm
        rw [Nat.mul_div_cancel_left m hk_pos]
        have htmul : h (k * m) = h k * h m := by
          dsimp [h]; rw [Nat.totient_mul hcopk.symm]; push_cast; ring
        simp only [y, muSq_mul_of_coprime hksq.ne_zero hmsq.ne_zero hcopk.symm, htmul]
        have hmsq1 := muSq_mul_self m
        calc muSq m * (muSq k * muSq m * (h k * h m) / Sval)
            = (muSq m * muSq m) * (muSq k * h k / Sval) * h m := by ring
          _ = (muSq k * h k / Sval) * h m := by rw [hmsq1, one_mul]
      rw [sum_congr rfl hterm, ← mul_sum]
      dsimp [h]; ring
    have hdiv_eq : (k : ℝ) / (k.totient : ℝ) = ∑ t ∈ k.divisors, h t := by
      have hk_eq : (k : ℝ) = ∏ p ∈ k.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hksq]
      have hkt_eq : (k.totient : ℝ) = ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) := by
        rw [totient_eq_prod_primeFactors_of_squarefree hksq, Nat.cast_prod]
        refine prod_congr rfl fun p hp => by
          rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
      have hprod : (k : ℝ) / (k.totient : ℝ) = ∏ p ∈ k.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
        rw [hk_eq, hkt_eq, ← prod_div_distrib]
        refine prod_congr rfl fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
        have hne : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp; ring
      rw [hprod, ← sum_divisors_eq_prod_one_add_of_squarefree hksq]
      refine sum_congr rfl fun t ht => ?_
      have htsq : Squarefree t := hksq.squarefree_of_dvd (Nat.mem_divisors.mp ht).1
      dsimp [h]
      rw [totient_eq_prod_primeFactors_of_squarefree htsq, Nat.cast_prod, one_div, ← prod_inv_distrib]
      refine prod_congr rfl fun p hp => by
        rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one, one_div]
    rw [hlam_form, abs_mul, abs_div, abs_mul,
      show |muSq k| = 1 by unfold muSq; rw [abs_pow, abs_neg, abs_one, one_pow],
      one_mul, abs_of_pos (div_pos (Nat.cast_pos.mpr hk_pos) (Nat.cast_pos.mpr (Nat.totient_pos.mpr hk_pos))),
      abs_of_pos hS_pos, abs_of_nonneg (sum_nonneg fun m hm => (hh_pos (mem_Icc.mp (mem_filter.mp hm).1).1).le)]
    rw [div_mul_eq_mul_div, div_le_one hS_pos, hdiv_eq, sum_mul_sum]
    have hprod_eq : ∑ t ∈ k.divisors, ∑ m ∈ Mset, h t * h m =
        ∑ p ∈ k.divisors ×ˢ Mset, h (p.1 * p.2) := by
      rw [← sum_product']
      refine sum_congr rfl fun ⟨t, m⟩ hp => ?_
      simp only [mem_product, Nat.mem_divisors, Mset, mem_filter] at hp
      have hcop : Nat.Coprime t m := (hp.2.2.2.1.coprime_dvd_right hp.1.1).symm
      dsimp [h]; rw [Nat.totient_mul hcop]; push_cast; ring
    rw [hprod_eq]
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2)
        ((k.divisors ×ˢ Mset : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro ⟨t₁, m₁⟩ h1 ⟨t₂, m₂⟩ h2 heq
      rw [mem_coe, mem_product, Nat.mem_divisors] at h1 h2
      dsimp only [Mset] at h1 h2; rw [mem_filter] at h1 h2; dsimp only at heq
      have ht1_eq : Nat.gcd (t₁ * m₁) k = t₁ := by
        rw [Nat.Coprime.gcd_mul_right_cancel t₁ h1.2.2.2.1, Nat.gcd_eq_left h1.1.1]
      have ht2_eq : Nat.gcd (t₂ * m₂) k = t₂ := by
        rw [Nat.Coprime.gcd_mul_right_cancel t₂ h2.2.2.2.1, Nat.gcd_eq_left h2.1.1]
      have ht_eq : t₁ = t₂ := by rw [← ht1_eq, ← ht2_eq, heq]
      have ht1_pos : 0 < t₁ := Nat.pos_of_ne_zero fun h0 =>
        hksq.ne_zero (by rw [h0, zero_dvd_iff] at h1; exact h1.1.1)
      have hm_eq : m₁ = m₂ := by rw [ht_eq] at heq; exact Nat.eq_of_mul_eq_mul_left (ht_eq ▸ ht1_pos) heq
      exact Prod.ext ht_eq hm_eq
    have hsubD : (k.divisors ×ˢ Mset).image (fun p : ℕ × ℕ => p.1 * p.2) ⊆ D := by
      intro r hr
      simp only [mem_image, mem_product, Nat.mem_divisors, Mset, mem_filter, D, mem_Icc] at hr ⊢
      obtain ⟨⟨t, m⟩, ⟨⟨htk, _⟩, ⟨⟨hm1, hmz⟩, hmsq, hcopk, hcopd⟩⟩, rfl⟩ := hr
      have htsq : Squarefree t := hksq.squarefree_of_dvd htk
      have ht_le : t ≤ k := Nat.le_of_dvd hk_pos htk
      have htm_le : t * m ≤ z :=
        (Nat.mul_le_mul_right m ht_le).trans (by have := (Nat.le_div_iff_mul_le hk_pos).mp hmz; linarith)
      exact ⟨⟨Nat.mul_pos (Nat.pos_of_ne_zero htsq.ne_zero) hm1, htm_le⟩,
        (Nat.squarefree_mul (hcopk.coprime_dvd_right htk).symm).mpr ⟨htsq, hmsq⟩,
        (hkcop.coprime_dvd_left htk).mul_left hcopd⟩
    calc ∑ p ∈ k.divisors ×ˢ Mset, h (p.1 * p.2)
        = ∑ r ∈ (k.divisors ×ˢ Mset).image (fun p : ℕ × ℕ => p.1 * p.2), h r :=
          (sum_image (fun a1 ha1 b1 hb1 hEq => hinj ha1 hb1 hEq)).symm
      _ ≤ ∑ r ∈ D, h r := sum_le_sum_of_subset_of_nonneg hsubD fun r hr _ =>
          (hh_pos (mem_Icc.mp (mem_filter.mp hr).1).1).le
  -- Property 4: Quadratic form Q(lam) = 1 / Sval
  have hQ : ∑ k₁ ∈ D, ∑ k₂ ∈ D, lam k₁ * lam k₂ * g (Nat.lcm k₁ k₂) = 1 / Sval := by
    have h1 :
        ∑ k₁ ∈ D, ∑ k₂ ∈ D, lam k₁ * lam k₂ * g (Nat.lcm k₁ k₂) =
          ∑ k₁ ∈ D, ∑ k₂ ∈ D, ∑ r ∈ (Nat.gcd k₁ k₂).divisors,
            (lam k₁ * g k₁) * (lam k₂ * g k₂) * (1 / h r) := by
      refine sum_congr rfl fun k₁ hk₁ => sum_congr rfl fun k₂ hk₂ => ?_
      have hk1_pos : 0 < k₁ := (mem_Icc.mp (mem_filter.mp hk₁).1).1
      have hk2_pos : 0 < k₂ := (mem_Icc.mp (mem_filter.mp hk₂).1).1
      have hlcm_eq : g (Nat.lcm k₁ k₂) = g k₁ * g k₂ * (Nat.gcd k₁ k₂ : ℝ) := by
        have hgl : Nat.gcd k₁ k₂ * Nat.lcm k₁ k₂ = k₁ * k₂ := Nat.gcd_mul_lcm k₁ k₂
        have hglR : (Nat.gcd k₁ k₂ : ℝ) * (Nat.lcm k₁ k₂ : ℝ) = (k₁ : ℝ) * (k₂ : ℝ) := by exact_mod_cast hgl
        have hlcm_pos : (0 : ℝ) < (Nat.lcm k₁ k₂ : ℝ) := Nat.cast_pos.mpr (Nat.lcm_pos hk1_pos hk2_pos)
        dsimp [g]; field_simp; linarith
      have hsum_tot : (Nat.gcd k₁ k₂ : ℝ) = ∑ r ∈ (Nat.gcd k₁ k₂).divisors, (1 / h r) := by
        have ht : ∑ r ∈ (Nat.gcd k₁ k₂).divisors, r.totient = Nat.gcd k₁ k₂ := Nat.sum_totient _
        conv_lhs => rw [← ht, Nat.cast_sum]
        refine sum_congr rfl fun r _ => by dsimp [h]; rw [one_div_one_div]
      rw [hlcm_eq, hsum_tot, mul_sum, mul_sum]
      refine sum_congr rfl fun r _ => by ring
    rw [h1]
    have h2 :
        ∑ k₁ ∈ D, ∑ k₂ ∈ D, ∑ r ∈ (Nat.gcd k₁ k₂).divisors,
            (lam k₁ * g k₁) * (lam k₂ * g k₂) * (1 / h r) =
          ∑ r ∈ D, (1 / h r) * (∑ k₁ ∈ D.filter (r ∣ ·), lam k₁ * g k₁) *
            (∑ k₂ ∈ D.filter (r ∣ ·), lam k₂ * g k₂) := by
      have hinner : ∀ k₁ ∈ D, ∀ k₂ ∈ D,
          ∑ r ∈ (Nat.gcd k₁ k₂).divisors, (lam k₁ * g k₁) * (lam k₂ * g k₂) * (1 / h r) =
            ∑ r ∈ D, if r ∣ k₁ ∧ r ∣ k₂ then (lam k₁ * g k₁) * (lam k₂ * g k₂) * (1 / h r) else 0 := by
        intro k₁ hk₁ k₂ hk₂
        have hsq1 : Squarefree k₁ := (mem_filter.mp hk₁).2.1
        have hcop1 : Nat.Coprime k₁ d' := (mem_filter.mp hk₁).2.2
        have hle1 : k₁ ≤ z := (mem_Icc.mp (mem_filter.mp hk₁).1).2
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext r
        simp only [D, mem_filter, mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨hrk1, hrk2⟩, hne⟩
          have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero fun h0 => hne (by
            rw [h0, zero_dvd_iff] at hrk1; exact Nat.gcd_eq_zero_iff.mpr ⟨hrk1, by
              rw [h0, zero_dvd_iff] at hrk2; exact hrk2⟩)
          exact ⟨⟨⟨hr_pos, (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq1.ne_zero) hrk1).trans hle1⟩,
            hsq1.squarefree_of_dvd hrk1, hcop1.coprime_dvd_left hrk1⟩, hrk1, hrk2⟩
        · rintro ⟨_, hrk1, hrk2⟩
          exact ⟨⟨hrk1, hrk2⟩, (Nat.gcd_pos_of_pos_left k₂ (Nat.pos_of_ne_zero hsq1.ne_zero)).ne'⟩
      rw [sum_congr rfl fun k₁ hk₁ => sum_congr rfl fun k₂ hk₂ => hinner k₁ hk₁ k₂ hk₂]
      rw [sum_comm]
      have hswap2 : ∀ k₂ ∈ D,
          ∑ k₁ ∈ D, ∑ r ∈ D, (if r ∣ k₁ ∧ r ∣ k₂ then (lam k₁ * g k₁) * (lam k₂ * g k₂) * (1 / h r) else 0) =
            ∑ r ∈ D, ∑ k₁ ∈ D, (if r ∣ k₁ ∧ r ∣ k₂ then (lam k₁ * g k₁) * (lam k₂ * g k₂) * (1 / h r) else 0) :=
        fun _ _ => sum_comm
      rw [sum_congr rfl hswap2, sum_comm]
      refine sum_congr rfl fun r _ => ?_
      have hsf : ∑ k ∈ D.filter (r ∣ ·), lam k * g k =
          ∑ k ∈ D, if r ∣ k then lam k * g k else 0 := sum_filter _ _
      rw [hsf, mul_sum]
      refine sum_congr rfl fun k₂ _ => ?_
      by_cases hr2 : r ∣ k₂
      · rw [if_pos hr2, mul_sum, sum_mul]
        refine sum_congr rfl fun k₁ _ => by
          by_cases hr1 : r ∣ k₁
          · simp [hr1, hr2]; ring
          · simp [hr1, hr2]
      · rw [if_neg hr2, mul_zero]
        exact Finset.sum_eq_zero fun k₁ _ => by simp [hr2]
    rw [h2]
    have h3 : ∀ r ∈ D,
        (1 / h r) * (∑ k₁ ∈ D.filter (r ∣ ·), lam k₁ * g k₁) *
          (∑ k₂ ∈ D.filter (r ∣ ·), lam k₂ * g k₂) = h r / Sval ^ 2 := by
      intro r hr
      rw [hinv r hr]
      have hhr : h r ≠ 0 := (hh_pos (mem_Icc.mp (mem_filter.mp hr).1).1).ne'
      have hmu := muSq_mul_self r
      dsimp only [y]
      calc (1 / h r) * (muSq r * h r / Sval) * (muSq r * h r / Sval)
          = (muSq r * muSq r) * ((1 / h r) * h r) * (h r / Sval ^ 2) := by ring
        _ = h r / Sval ^ 2 := by rw [hmu, one_div_mul_cancel hhr, one_mul, one_mul]
    rw [sum_congr rfl h3, ← sum_div]
    change Sval / Sval ^ 2 = 1 / Sval
    field_simp
  -- Property 5: Sieve inequality on S₂
  let A := (Ioc a b).filter (fun n => n % d' = c % d')
  have hS₂_le : (S₂.card : ℝ) ≤ ∑ n ∈ A, (∑ k ∈ D.filter (· ∣ n), lam k) ^ 2 := by
    have hsub : S₂ ⊆ A := fun p hp => by
      simp only [S₂, S_all, A, mem_filter] at hp ⊢; exact ⟨hp.1.1, hp.1.2.2⟩
    have hone : ∀ p ∈ S₂, (1 : ℝ) ≤ (∑ k ∈ D.filter (· ∣ p), lam k) ^ 2 := by
      intro p hp
      simp only [S₂, S_all, mem_filter] at hp
      have hfilt1 : D.filter (· ∣ p) = {1} := by
        ext k
        simp only [D, mem_filter, mem_Icc, mem_singleton]
        constructor
        · rintro ⟨⟨⟨hk1, hkz⟩, _, _⟩, hkp⟩
          rcases hp.1.2.1.eq_one_or_self_of_dvd k hkp with rfl | rfl
          · rfl
          · omega
        · rintro rfl; exact ⟨⟨⟨le_rfl, by omega⟩, squarefree_one, Nat.coprime_one_left d'⟩, one_dvd p⟩
      rw [hfilt1, sum_singleton, hlam1]; norm_num
    calc (S₂.card : ℝ) = ∑ _p ∈ S₂, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ S₂, (∑ k ∈ D.filter (· ∣ p), lam k) ^ 2 := sum_le_sum hone
      _ ≤ ∑ n ∈ A, (∑ k ∈ D.filter (· ∣ n), lam k) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have hexpand :
      ∑ n ∈ A, (∑ k ∈ D.filter (· ∣ n), lam k) ^ 2 =
        ∑ k₁ ∈ D, ∑ k₂ ∈ D, lam k₁ * lam k₂ *
          (((A.filter (fun n => Nat.lcm k₁ k₂ ∣ n)).card : ℝ)) := by
    have hsq : ∀ n ∈ A, (∑ k ∈ D.filter (· ∣ n), lam k) ^ 2 =
        ∑ k₁ ∈ D, ∑ k₂ ∈ D, if Nat.lcm k₁ k₂ ∣ n then lam k₁ * lam k₂ else 0 := by
      intro n _
      rw [sq, sum_mul_sum]
      simp_rw [sum_filter]
      refine sum_congr rfl fun k₁ _ => ?_
      by_cases h1 : k₁ ∣ n
      · rw [if_pos h1]
        refine sum_congr rfl fun k₂ _ => by
          by_cases h2 : k₂ ∣ n
          · simp [h1, h2, Nat.lcm_dvd_iff]
          · simp [h1, h2, Nat.lcm_dvd_iff]
      · rw [if_neg h1]
        symm; refine Finset.sum_eq_zero fun k₂ _ => by simp [h1, Nat.lcm_dvd_iff]
    rw [sum_congr rfl hsq, sum_comm]
    refine sum_congr rfl fun k₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k₂ _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hmain_err :
      ∑ k₁ ∈ D, ∑ k₂ ∈ D, lam k₁ * lam k₂ *
          (((A.filter (fun n => Nat.lcm k₁ k₂ ∣ n)).card : ℝ)) ≤
        ((b - a : ℕ) : ℝ) / ((d' : ℝ) * Sval) + (z : ℝ) ^ 2 := by
    have hsplit_sum :
        ∑ k₁ ∈ D, ∑ k₂ ∈ D, lam k₁ * lam k₂ *
            (((A.filter (fun n => Nat.lcm k₁ k₂ ∣ n)).card : ℝ)) =
          ((b - a : ℕ) : ℝ) / (d' : ℝ) * (∑ k₁ ∈ D, ∑ k₂ ∈ D, lam k₁ * lam k₂ * g (Nat.lcm k₁ k₂)) +
          ∑ k₁ ∈ D, ∑ k₂ ∈ D, lam k₁ * lam k₂ *
            ((((A.filter (fun n => Nat.lcm k₁ k₂ ∣ n)).card : ℝ)) -
              ((b - a : ℕ) : ℝ) / ((d' : ℝ) * (Nat.lcm k₁ k₂ : ℝ))) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k₁ _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k₂ _ => ?_
      dsimp [g]; ring
    rw [hsplit_sum, hQ]
    have hmain_eq : ((b - a : ℕ) : ℝ) / (d' : ℝ) * (1 / Sval) = ((b - a : ℕ) : ℝ) / ((d' : ℝ) * Sval) := by ring
    rw [hmain_eq]
    have herr_le :
        ∑ k₁ ∈ D, ∑ k₂ ∈ D, lam k₁ * lam k₂ *
            ((((A.filter (fun n => Nat.lcm k₁ k₂ ∣ n)).card : ℝ)) -
              ((b - a : ℕ) : ℝ) / ((d' : ℝ) * (Nat.lcm k₁ k₂ : ℝ))) ≤ (z : ℝ) ^ 2 := by
      have hterm : ∀ k₁ ∈ D, ∀ k₂ ∈ D,
          lam k₁ * lam k₂ *
            ((((A.filter (fun n => Nat.lcm k₁ k₂ ∣ n)).card : ℝ)) -
              ((b - a : ℕ) : ℝ) / ((d' : ℝ) * (Nat.lcm k₁ k₂ : ℝ))) ≤ 1 := by
        intro k₁ hk₁ k₂ hk₂
        have hk1_pos : 0 < k₁ := (mem_Icc.mp (mem_filter.mp hk₁).1).1
        have hk2_pos : 0 < k₂ := (mem_Icc.mp (mem_filter.mp hk₂).1).1
        have hcop1 : Nat.Coprime k₁ d' := (mem_filter.mp hk₁).2.2
        have hcop2 : Nat.Coprime k₂ d' := (mem_filter.mp hk₂).2.2
        let m := Nat.lcm k₁ k₂
        have hm_pos : 0 < m := Nat.lcm_pos hk1_pos hk2_pos
        have hm_cop : Nat.Coprime m d' := by
          have : m ∣ k₁ * k₂ := Nat.lcm_dvd (dvd_mul_right k₁ k₂) (dvd_mul_left k₂ k₁)
          exact (hcop1.mul_left hcop2).coprime_dvd_left this
        -- CRT gives a unique residue class mod (m * d')
        let crt := Nat.chineseRemainder hm_cop 0 c
        let r₀ := crt.val % (m * d')
        have hmd_pos : 1 ≤ m * d' := Nat.mul_pos hm_pos (by omega)
        have hr₀_lt : r₀ < m * d' := Nat.mod_lt _ (by omega)
        have hfilt_eq : A.filter (fun n => m ∣ n) = (Ioc a b).filter (fun n => n % (m * d') = r₀) := by
          ext n
          simp only [A, mem_filter]
          constructor
          · rintro ⟨⟨hIoc, hmodd⟩, hmdvd⟩
            refine ⟨hIoc, ?_⟩
            have h1 : n ≡ crt.val [MOD m] := by
              change n % m = crt.val % m
              rw [Nat.dvd_iff_mod_eq_zero.mp hmdvd]
              exact (crt.property.1.trans (Nat.ModEq.refl 0)).symm
            have h2 : n ≡ crt.val [MOD d'] := by
              exact (show n ≡ c [MOD d'] from hmodd).trans crt.property.2.symm
            exact (Nat.modEq_and_modEq_iff_modEq_mul hm_cop).mp ⟨h1, h2⟩
          · rintro ⟨hIoc, hmodmd⟩
            have hmod : n ≡ crt.val [MOD m * d'] := by
              change n % (m * d') = crt.val % (m * d'); exact hmodmd
            have ⟨h1, h2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hm_cop).mpr hmod
            refine ⟨⟨hIoc, h2.trans crt.property.2⟩, Nat.dvd_iff_mod_eq_zero.mpr ?_⟩
            exact h1.trans crt.property.1
        have hdiff_le : |(((A.filter (fun n => m ∣ n)).card : ℝ) -
            ((b - a : ℕ) : ℝ) / ((d' : ℝ) * (m : ℝ)))| ≤ 1 := by
          rw [hfilt_eq]
          have heq : ((d' : ℝ) * (m : ℝ)) = ((m * d' : ℕ) : ℝ) := by push_cast; ring
          rw [heq]
          exact card_Ioc_mod_abs_le_one a b (m * d') r₀ hab hmd_pos hr₀_lt
        have hl1 := hlam_abs k₁ hk₁
        have hl2 := hlam_abs k₂ hk₂
        have habs : |lam k₁ * lam k₂ *
            (((A.filter (fun n => m ∣ n)).card : ℝ) - ((b - a : ℕ) : ℝ) / ((d' : ℝ) * (m : ℝ)))| ≤ 1 := by
          rw [abs_mul, abs_mul]
          calc |lam k₁| * |lam k₂| * |_ - _| ≤ 1 * 1 * 1 := by gcongr
            _ = 1 := by norm_num
        exact (le_abs_self _).trans habs
      have hD_le : (D.card : ℝ) ≤ (z : ℝ) := by
        have h1 : D.card ≤ (Icc 1 z).card := card_filter_le _ _
        simp only [Nat.card_Icc, Nat.add_sub_cancel] at h1
        exact_mod_cast h1
      calc ∑ k₁ ∈ D, ∑ k₂ ∈ D, lam k₁ * lam k₂ *
              ((((A.filter (fun n => Nat.lcm k₁ k₂ ∣ n)).card : ℝ)) -
                ((b - a : ℕ) : ℝ) / ((d' : ℝ) * (Nat.lcm k₁ k₂ : ℝ)))
          ≤ ∑ _k₁ ∈ D, ∑ _k₂ ∈ D, (1 : ℝ) :=
            sum_le_sum fun k₁ hk₁ => sum_le_sum fun k₂ hk₂ => hterm k₁ hk₁ k₂ hk₂
        _ = (D.card : ℝ) * (D.card : ℝ) := by simp [sum_const, nsmul_eq_mul]
        _ ≤ (z : ℝ) * (z : ℝ) := by gcongr
        _ = (z : ℝ) ^ 2 := by ring
    linarith
  -- Property 6: Lower bound Sval ≥ (d'.totient / (2 * d')) * log (z / d')
  have hS_lower : ((d'.totient : ℝ) / (2 * (d' : ℝ))) * Real.log ((z / d' : ℕ) : ℝ) ≤ Sval := by
    let C := (Icc 1 z).filter (fun m => Nat.Coprime m d')
    have hC_le : ∑ m ∈ C, (1 : ℝ) / (m : ℝ) ≤ 2 * Sval := by
      have hsub : C ⊆ (D ×ˢ Icc 1 z).image (fun p : ℕ × ℕ => p.2 ^ 2 * p.1) := by
        intro n hn
        simp only [C, mem_filter, mem_Icc] at hn
        obtain ⟨⟨hn1, hnz⟩, hncop⟩ := hn
        obtain ⟨a1, s1, hmul, ha1sq⟩ := Nat.sq_mul_squarefree n
        have ha1_pos : 1 ≤ a1 := Nat.pos_of_ne_zero ha1sq.ne_zero
        have hs1_pos : 1 ≤ s1 := by
          by_contra h0; have : s1 = 0 := by omega
          rw [this] at hmul; simp at hmul; omega
        have ha1_le : a1 ≤ z := by have : 1 * a1 ≤ s1 ^ 2 * a1 := Nat.mul_le_mul_right a1 (by nlinarith); omega
        have hs1_le : s1 ≤ z := (show s1 ≤ s1 ^ 2 * a1 by nlinarith).trans (hmul.le.trans hnz)
        have ha1_cop : Nat.Coprime a1 d' := hncop.coprime_dvd_left ⟨s1 ^ 2, by rw [mul_comm, hmul]⟩
        exact mem_image.mpr ⟨(a1, s1), mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨ha1_pos, ha1_le⟩,
          ha1sq, ha1_cop⟩, mem_Icc.mpr ⟨hs1_pos, hs1_le⟩⟩, hmul⟩
      let invN : ℕ → ℝ := fun n => (1 : ℝ) / (n : ℝ)
      have hinvN : ∀ n : ℕ, 0 ≤ invN n := fun _ => by dsimp [invN]; positivity
      have h1 : ∑ m ∈ C, invN m ≤ (∑ r ∈ D, (1 : ℝ) / (r : ℝ)) * (∑ s ∈ Icc 1 z, (1 : ℝ) / (s : ℝ) ^ 2) := by
        calc ∑ m ∈ C, invN m
            ≤ ∑ m ∈ (D ×ˢ Icc 1 z).image (fun p : ℕ × ℕ => p.2 ^ 2 * p.1), invN m :=
              sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hinvN n
          _ ≤ ∑ p ∈ D ×ˢ Icc 1 z, invN (p.2 ^ 2 * p.1) :=
              sum_image_le_of_nonneg (D ×ˢ Icc 1 z) (fun p : ℕ × ℕ => p.2 ^ 2 * p.1) invN hinvN
          _ = (∑ r ∈ D, (1 : ℝ) / (r : ℝ)) * (∑ s ∈ Icc 1 z, (1 : ℝ) / (s : ℝ) ^ 2) := by
              rw [sum_product, sum_mul]
              refine sum_congr rfl fun r _ => ?_
              rw [mul_sum]; refine sum_congr rfl fun s _ => by dsimp [invN]; push_cast; ring
      have h2 : ∑ r ∈ D, (1 : ℝ) / (r : ℝ) ≤ Sval := by
        refine sum_le_sum fun r hr => ?_
        have hr1 : 1 ≤ r := (mem_Icc.mp (mem_filter.mp hr).1).1
        dsimp [h]
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega)))
          (by exact_mod_cast Nat.totient_le r)
      have h3 := sum_inv_sq_le_two z
      have hD_nn : 0 ≤ ∑ r ∈ D, (1 : ℝ) / (r : ℝ) := sum_nonneg fun _ _ => by positivity
      nlinarith
    -- Lower bound ∑_{m ∈ C} 1/m via blocks of length d'
    let Q := z / d'
    have hQ2 : 2 ≤ Q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    let T := (Icc 1 d').filter (fun t => Nat.Coprime t d')
    have hsub_C : (range Q ×ˢ T).image (fun p : ℕ × ℕ => p.1 * d' + p.2) ⊆ C := by
      intro m hm
      simp only [mem_image, mem_product, mem_range, T, C, mem_filter, mem_Icc] at hm ⊢
      obtain ⟨⟨j, t⟩, ⟨hj, ⟨ht1, htd⟩, htcop⟩, rfl⟩ := hm
      have hle : j * d' + t ≤ z := by
        have h1 : (j + 1) * d' ≤ Q * d' := Nat.mul_le_mul_right d' (by omega)
        have h2 : Q * d' ≤ z := Nat.div_mul_le_self z d'
        linarith
      refine ⟨⟨by omega, hle⟩, ?_⟩
      simpa [Nat.coprime_mul_left_add_right] using htcop
    have hinj_C : Set.InjOn (fun p : ℕ × ℕ => p.1 * d' + p.2)
        ((range Q ×ˢ T : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
      intro ⟨j₁, t₁⟩ h1 ⟨j₂, t₂⟩ h2 heq
      rw [mem_coe, mem_product] at h1 h2
      have ht1 := mem_Icc.mp (mem_filter.mp h1.2).1
      have ht2 := mem_Icc.mp (mem_filter.mp h2.2).1
      dsimp only at heq
      have hj : j₁ = j₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : j₁ * d' + d' ≤ j₂ * d' := by simpa [add_mul, one_mul] using Nat.mul_le_mul_right d' hlt
          omega
        · have : j₂ * d' + d' ≤ j₁ * d' := by simpa [add_mul, one_mul] using Nat.mul_le_mul_right d' hgt
          omega
      subst hj
      exact Prod.ext rfl (by omega)
    have hC_ge : ((d'.totient : ℝ) / (d' : ℝ)) * Real.log (Q : ℝ) ≤ ∑ m ∈ C, (1 : ℝ) / (m : ℝ) := by
      calc ((d'.totient : ℝ) / (d' : ℝ)) * Real.log (Q : ℝ)
          ≤ ((d'.totient : ℝ) / (d' : ℝ)) * ∑ n ∈ Icc 1 Q, (1 : ℝ) / (n : ℝ) :=
            mul_le_mul_of_nonneg_left (log_le_sum_inv Q (by omega)) (by positivity)
        _ = ∑ j ∈ range Q, ∑ _t ∈ T, (1 : ℝ) / (((j + 1) * d' : ℕ) : ℝ) := by
            have hTcard : (T.card : ℝ) = (d'.totient : ℝ) := by
              exact_mod_cast card_Icc_coprime_eq_totient d' hd'
            rw [mul_sum]
            refine (Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_)
            · intro n hn; simp only [mem_Icc, mem_range] at hn ⊢; omega
            · intro a1 ha1 b1 hb1 hEq; simp only [mem_Icc] at ha1 hb1; omega
            · intro j hj; simp only [mem_range] at hj
              exact ⟨j + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro n hn
              simp only [mem_Icc] at hn
              rw [sum_const, nsmul_eq_mul, hTcard, show n - 1 + 1 = n by omega]
              push_cast; ring
        _ ≤ ∑ j ∈ range Q, ∑ t ∈ T, (1 : ℝ) / ((j * d' + t : ℕ) : ℝ) := by
            refine sum_le_sum fun j _ => sum_le_sum fun t ht => ?_
            have htI := mem_Icc.mp (mem_filter.mp ht).1
            exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega)) (by
              exact_mod_cast (show j * d' + t ≤ (j + 1) * d' by linarith))
        _ = ∑ p ∈ range Q ×ˢ T, (1 : ℝ) / ((p.1 * d' + p.2 : ℕ) : ℝ) := by rw [← sum_product']
        _ = ∑ m ∈ (range Q ×ˢ T).image (fun p : ℕ × ℕ => p.1 * d' + p.2), (1 : ℝ) / (m : ℝ) :=
            (sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) (fun a1 ha1 b1 hb1 hEq => hinj_C ha1 hb1 hEq)).symm
        _ ≤ ∑ m ∈ C, (1 : ℝ) / (m : ℝ) := sum_le_sum_of_subset_of_nonneg hsub_C fun _ _ _ => by positivity
    have hdiv_eq : ((d'.totient : ℝ) / (2 * (d' : ℝ))) * Real.log ((z / d' : ℕ) : ℝ) =
        (((d'.totient : ℝ) / (d' : ℝ)) * Real.log (Q : ℝ)) / 2 := by dsimp [Q]; ring
    linarith
  have hlogQ_pos : 0 < Real.log ((z / d' : ℕ) : ℝ) := by
    have hQ2 : 2 ≤ z / d' := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    exact Real.log_pos (by exact_mod_cast (show 1 < z / d' by omega))
  have htot_pos : (0 : ℝ) < (d'.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hd'_pos : (0 : ℝ) < (d' : ℝ) := by positivity
  have hmain_le : ((b - a : ℕ) : ℝ) / ((d' : ℝ) * Sval) ≤
      2 * ((b - a : ℕ) : ℝ) / ((d'.totient : ℝ) * Real.log ((z / d' : ℕ) : ℝ)) := by
    have hden : (d'.totient : ℝ) * Real.log ((z / d' : ℕ) : ℝ) / 2 ≤ (d' : ℝ) * Sval := by
      have := mul_le_mul_of_nonneg_left hS_lower hd'_pos.le
      have heq : (d' : ℝ) * ((d'.totient : ℝ) / (2 * (d' : ℝ)) * Real.log ((z / d' : ℕ) : ℝ)) =
          (d'.totient : ℝ) * Real.log ((z / d' : ℕ) : ℝ) / 2 := by field_simp
      linarith
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg (b - a))
      (div_pos (mul_pos htot_pos hlogQ_pos) two_pos) hden
    have heq2 : ((b - a : ℕ) : ℝ) / ((d'.totient : ℝ) * Real.log ((z / d' : ℕ) : ℝ) / 2) =
        2 * ((b - a : ℕ) : ℝ) / ((d'.totient : ℝ) * Real.log ((z / d' : ℕ) : ℝ)) := by field_simp
    linarith
  have hS₂_bound : (S₂.card : ℝ) ≤
      2 * ((b - a : ℕ) : ℝ) / ((d'.totient : ℝ) * Real.log ((z / d' : ℕ) : ℝ)) + (z : ℝ) ^ 2 :=
    (hS₂_le.trans (hexpand ▸ hmain_err)).trans (by linarith)
  have hSR : (S_all.card : ℝ) = (S₁.card : ℝ) + (S₂.card : ℝ) := by exact_mod_cast hsplit
  linarith

/- ## Part 4: Averaging over `range P₀` and CRT pair probability -/

private lemma coprime_add_left_mod (x a m : ℕ) :
    Nat.Coprime (x + a) m ↔ Nat.Coprime (x % m + a) m := by
  have hmod : (x + a) % m = (x % m + a) % m := by
    calc (x + a) % m = (x % m + a % m) % m := Nat.add_mod x a m
      _ = ((x % m) % m + a % m) % m := by rw [Nat.mod_mod]
      _ = (x % m + a) % m := (Nat.add_mod (x % m) a m).symm
  simp only [Nat.Coprime]
  rw [Nat.gcd_comm (x + a) m, Nat.gcd_rec m (x + a), Nat.gcd_comm (x % m + a) m, Nat.gcd_rec m (x % m + a), hmod]

private lemma add_neg_mod_eq_zero (a p : ℕ) (hp : 0 < p) :
    ((p - a % p) % p + a) % p = 0 := by
  have h1 : a % p < p := Nat.mod_lt _ hp
  calc ((p - a % p) % p + a) % p
      = (((p - a % p) % p) % p + a % p) % p := Nat.add_mod _ _ _
    _ = ((p - a % p) % p + (a % p) % p) % p := by rw [Nat.mod_mod, Nat.mod_mod]
    _ = (p - a % p + a % p) % p := (Nat.add_mod _ _ _).symm
    _ = p % p := by rw [show p - a % p + a % p = p by omega]
    _ = 0 := Nat.mod_self p

private lemma card_coprime_shift (M a : ℕ) (hM : 1 ≤ M) :
    ((range M).filter (fun r => Nat.Coprime (r + a) M)).card = M.totient := by
  rw [Nat.totient]
  refine Finset.card_bij (fun r _ => (r + a) % M) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_range] at hr ⊢
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    have hcop := hr.2
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec] at hcop
    rwa [Nat.Coprime, Nat.gcd_comm]
  · intro r₁ h1 r₂ h2 heq
    simp only [mem_filter, mem_range] at h1 h2
    have hmod : r₁ + a ≡ r₂ + a [MOD M] := heq
    have hmod' : r₁ ≡ r₂ [MOD M] := Nat.ModEq.add_right_cancel' a hmod
    change r₁ % M = r₂ % M at hmod'
    rwa [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at hmod'
  · intro u hu
    simp only [mem_filter, mem_range] at hu
    let r := (u + M - a % M) % M
    have hr_lt : r < M := Nat.mod_lt _ (by omega)
    have hmod : (r + a) % M = u := by
      have ha_lt : a % M < M := Nat.mod_lt _ (by omega)
      calc (r + a) % M
          = ((u + M - a % M) % M + a % M) % M := by
            rw [Nat.add_mod r a M, Nat.mod_eq_of_lt hr_lt]
        _ = ((u + M - a % M) % M + (a % M) % M) % M := by rw [Nat.mod_mod]
        _ = (u + M - a % M + a % M) % M := (Nat.add_mod _ _ _).symm
        _ = (u + M) % M := by rw [show u + M - a % M + a % M = u + M by omega]
        _ = u := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hu.1]
    refine ⟨r, mem_filter.mpr ⟨mem_range.mpr hr_lt, ?_⟩, hmod⟩
    rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, hmod, Nat.gcd_comm]
    exact hu.2

private lemma card_pair_coprime_mul {M₁ M₂ a₁ a₂ : ℕ} (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
    (hcop : Nat.Coprime M₁ M₂) :
    ((range (M₁ * M₂)).filter (fun r => Nat.Coprime (r + a₁) (M₁ * M₂) ∧
        Nat.Coprime (r + a₂) (M₁ * M₂))).card =
      ((range M₁).filter (fun r => Nat.Coprime (r + a₁) M₁ ∧ Nat.Coprime (r + a₂) M₁)).card *
      ((range M₂).filter (fun r => Nat.Coprime (r + a₁) M₂ ∧ Nat.Coprime (r + a₂) M₂)).card := by
  rw [← card_product]
  refine Finset.card_bij (fun r _ => (r % M₁, r % M₂)) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_range, mem_product] at hr ⊢
    obtain ⟨_, h1, h2⟩ := hr
    have h1a : Nat.Coprime (r + a₁) M₁ := h1.coprime_dvd_right (dvd_mul_right M₁ M₂)
    have h1b : Nat.Coprime (r + a₁) M₂ := h1.coprime_dvd_right (dvd_mul_left M₂ M₁)
    have h2a : Nat.Coprime (r + a₂) M₁ := h2.coprime_dvd_right (dvd_mul_right M₁ M₂)
    have h2b : Nat.Coprime (r + a₂) M₂ := h2.coprime_dvd_right (dvd_mul_left M₂ M₁)
    exact ⟨⟨Nat.mod_lt _ (by omega), (coprime_add_left_mod r a₁ M₁).mp h1a, (coprime_add_left_mod r a₂ M₁).mp h2a⟩,
      ⟨Nat.mod_lt _ (by omega), (coprime_add_left_mod r a₁ M₂).mp h1b, (coprime_add_left_mod r a₂ M₂).mp h2b⟩⟩
  · intro r₁ h1 r₂ h2 heq
    simp only [mem_filter, mem_range, Prod.mk.injEq] at h1 h2 heq
    have hm : r₁ ≡ r₂ [MOD M₁ * M₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨heq.1, heq.2⟩
    change r₁ % (M₁ * M₂) = r₂ % (M₁ * M₂) at hm
    rwa [Nat.mod_eq_of_lt h1.1, Nat.mod_eq_of_lt h2.1] at hm
  · intro ⟨r₁, r₂⟩ hr
    simp only [mem_product, mem_filter, mem_range] at hr
    let crt := Nat.chineseRemainder hcop r₁ r₂
    let r := crt.val % (M₁ * M₂)
    have h1 : r % M₁ = r₁ := by
      have := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr
        (show r ≡ crt.val [MOD M₁ * M₂] from Nat.mod_modEq crt.val (M₁ * M₂))
      have hr1 := this.1.trans crt.property.1
      change r % M₁ = r₁ % M₁ at hr1
      rwa [Nat.mod_eq_of_lt hr.1.1] at hr1
    have h2 : r % M₂ = r₂ := by
      have := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr
        (show r ≡ crt.val [MOD M₁ * M₂] from Nat.mod_modEq crt.val (M₁ * M₂))
      have hr2 := this.2.trans crt.property.2
      change r % M₂ = r₂ % M₂ at hr2
      rwa [Nat.mod_eq_of_lt hr.2.1] at hr2
    refine ⟨r, mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))),
      Nat.Coprime.mul_right ((coprime_add_left_mod r a₁ M₁).mpr (h1 ▸ hr.1.2.1))
        ((coprime_add_left_mod r a₁ M₂).mpr (h2 ▸ hr.2.2.1)),
      Nat.Coprime.mul_right ((coprime_add_left_mod r a₂ M₁).mpr (h1 ▸ hr.1.2.2))
        ((coprime_add_left_mod r a₂ M₂).mpr (h2 ▸ hr.2.2.2))⟩, Prod.ext h1 h2⟩

private lemma card_pair_coprime_prime {p a₁ a₂ : ℕ} (hp : p.Prime) (hlt : a₁ < a₂) :
    (((range p).filter (fun r => Nat.Coprime (r + a₁) p ∧ Nat.Coprime (r + a₂) p)).card : ℝ) ≤
      ((p.totient : ℝ) ^ 2 / (p : ℝ)) * (if p ∣ (a₂ - a₁) then 1 + 1 / ((p : ℝ) - 1) else 1) := by
  have hp_pos : 0 < p := hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have htot : (p.totient : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [htot]
  by_cases hdvd : p ∣ (a₂ - a₁)
  · rw [if_pos hdvd]
    have hsub : ((range p).filter (fun r => Nat.Coprime (r + a₁) p ∧ Nat.Coprime (r + a₂) p)).card ≤
        ((range p).filter (fun r => Nat.Coprime (r + a₁) p)).card :=
      card_le_card (fun r hr => by simp only [mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.1⟩)
    rw [card_coprime_shift p a₁ hp.one_le, Nat.totient_prime hp] at hsub
    have hcast : ((((range p).filter (fun r => Nat.Coprime (r + a₁) p ∧ Nat.Coprime (r + a₂) p)).card : ℝ)) ≤
        (p : ℝ) - 1 := by
      have : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
      exact (Nat.cast_le.mpr hsub).trans_eq this
    have hrhs : ((p : ℝ) - 1) ^ 2 / (p : ℝ) * (1 + 1 / ((p : ℝ) - 1)) = (p : ℝ) - 1 := by
      have h1 : (p : ℝ) ≠ 0 := by linarith
      have h2 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp; ring
    linarith
  · rw [if_neg hdvd, mul_one]
    let r₁ := (p - a₁ % p) % p
    let r₂ := (p - a₂ % p) % p
    have hr₁_lt : r₁ < p := Nat.mod_lt _ hp_pos
    have hr₂_lt : r₂ < p := Nat.mod_lt _ hp_pos
    have hmod1 : (r₁ + a₁) % p = 0 := add_neg_mod_eq_zero a₁ p hp_pos
    have hmod2 : (r₂ + a₂) % p = 0 := add_neg_mod_eq_zero a₂ p hp_pos
    have hr_ne : r₁ ≠ r₂ := by
      intro heq
      have hmod1' : (r₂ + a₁) % p = 0 := heq ▸ hmod1
      have hsame : a₁ % p = a₂ % p := by
        have h1 : r₂ + a₁ ≡ r₂ + a₂ [MOD p] := hmod1'.trans hmod2.symm
        exact Nat.ModEq.add_left_cancel' r₂ h1
      have hsub_mod : (a₂ - a₁) % p = 0 := by
        have : a₁ + (a₂ - a₁) = a₂ := by omega
        have h1 : (a₁ % p + (a₂ - a₁) % p) % p = a₂ % p := by rw [← Nat.add_mod, this]
        rw [hsame] at h1
        have hlt2 : (a₂ - a₁) % p < p := Nat.mod_lt _ hp_pos
        have ha2_lt : a₂ % p < p := Nat.mod_lt _ hp_pos
        by_cases hsum : a₂ % p + (a₂ - a₁) % p < p
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · have := Nat.mod_eq_sub_mod (show p ≤ a₂ % p + (a₂ - a₁) % p by omega)
          rw [Nat.mod_eq_of_lt (by omega : a₂ % p + (a₂ - a₁) % p - p < p)] at this
          omega
      exact hdvd (Nat.dvd_iff_mod_eq_zero.mpr hsub_mod)
    have hsub : (range p).filter (fun r => Nat.Coprime (r + a₁) p ∧ Nat.Coprime (r + a₂) p) ⊆
        ((range p).erase r₁).erase r₂ := by
      intro r hr
      simp only [mem_filter, mem_range, mem_erase] at hr ⊢
      refine ⟨?_, ?_, hr.1⟩
      · rintro rfl
        exact hp.not_dvd_one (hr.2.2.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr hmod2) (dvd_refl p))
      · rintro rfl
        exact hp.not_dvd_one (hr.2.1.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_iff_mod_eq_zero.mpr hmod1) (dvd_refl p))
    have hcard : ((range p).filter (fun r => Nat.Coprime (r + a₁) p ∧ Nat.Coprime (r + a₂) p)).card ≤ p - 2 := by
      have h1 := card_le_card hsub
      rw [card_erase_of_mem (mem_erase.mpr ⟨hr_ne.symm, mem_range.mpr hr₂_lt⟩),
        card_erase_of_mem (mem_range.mpr hr₁_lt), card_range] at h1
      omega
    have hcast : ((((range p).filter (fun r => Nat.Coprime (r + a₁) p ∧ Nat.Coprime (r + a₂) p)).card : ℝ)) ≤
        (p : ℝ) - 2 := by
      have : ((p - 2 : ℕ) : ℝ) = (p : ℝ) - 2 := by rw [Nat.cast_sub hp.two_le]; norm_num
      exact (Nat.cast_le.mpr hcard).trans_eq this
    have hineq : (p : ℝ) - 2 ≤ ((p : ℝ) - 1) ^ 2 / (p : ℝ) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    linarith

private lemma card_pair_coprime_prod_primes_aux (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    {a₁ a₂ : ℕ} (hlt : a₁ < a₂) :
    (((range (∏ p ∈ s, p)).filter (fun r => Nat.Coprime (r + a₁) (∏ p ∈ s, p) ∧
        Nat.Coprime (r + a₂) (∏ p ∈ s, p))).card : ℝ) ≤
      (((∏ p ∈ s, p).totient : ℝ) ^ 2 / ((∏ p ∈ s, p : ℕ) : ℝ)) *
        ∏ p ∈ s, (if p ∣ (a₂ - a₁) then 1 + 1 / ((p : ℝ) - 1) else 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hs p (mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (mem_insert_of_mem hq)
    have hM_pos : 1 ≤ ∏ q ∈ s, q := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq => (hs' q hq).ne_zero)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hs' q hq)).mpr (fun h => hps (h ▸ hq))
    rw [prod_insert hps, prod_insert hps, card_pair_coprime_mul hp.one_le hM_pos hcop,
      Nat.cast_mul, Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul]
    have h1 := card_pair_coprime_prime hp hlt
    have h2 := ih hs'
    have hnn2 : 0 ≤ (((range (∏ q ∈ s, q)).filter (fun r => Nat.Coprime (r + a₁) (∏ q ∈ s, q) ∧
        Nat.Coprime (r + a₂) (∏ q ∈ s, q))).card : ℝ) := Nat.cast_nonneg _
    have hnn_if : (0 : ℝ) ≤ if p ∣ a₂ - a₁ then 1 + 1 / ((p : ℝ) - 1) else 1 := by
      split_ifs
      · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        positivity
      · norm_num
    calc _ ≤ (((p.totient : ℝ) ^ 2 / (p : ℝ)) * (if p ∣ a₂ - a₁ then 1 + 1 / ((p : ℝ) - 1) else 1)) *
            ((((∏ q ∈ s, q).totient : ℝ) ^ 2 / ((∏ q ∈ s, q : ℕ) : ℝ)) *
              ∏ q ∈ s, if q ∣ a₂ - a₁ then 1 + 1 / ((q : ℝ) - 1) else 1) :=
          mul_le_mul h1 h2 hnn2 (mul_nonneg (by positivity) hnn_if)
      _ = ((p.totient : ℝ) * ((∏ q ∈ s, q).totient : ℝ)) ^ 2 / ((p : ℝ) * ((∏ q ∈ s, q : ℕ) : ℝ)) *
            ((if p ∣ a₂ - a₁ then 1 + 1 / ((p : ℝ) - 1) else 1) *
              ∏ q ∈ s, if q ∣ a₂ - a₁ then 1 + 1 / ((q : ℝ) - 1) else 1) := by ring

private lemma card_pair_coprime_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    {a₁ a₂ : ℕ} (hlt : a₁ < a₂) :
    let M := ∏ p ∈ s, p
    (((range M).filter (fun r => Nat.Coprime (r + a₁) M ∧ Nat.Coprime (r + a₂) M)).card : ℝ) ≤
      ((M.totient : ℝ) ^ 2 / (M : ℝ)) *
        ∑ d ∈ M.divisors.filter (· ∣ (a₂ - a₁)), (1 : ℝ) / (d.totient : ℝ) := by
  intro M
  have hMsq : Squarefree M := squarefree_prod_primes s hs
  have hMpf : M.primeFactors = s := primeFactors_prod_primes s hs
  have hsum_eq :
      ∑ d ∈ M.divisors.filter (· ∣ (a₂ - a₁)), (1 : ℝ) / (d.totient : ℝ) =
        ∏ p ∈ s, (if p ∣ (a₂ - a₁) then 1 + 1 / ((p : ℝ) - 1) else 1) := by
    have hsub : M.divisors.filter (· ∣ (a₂ - a₁)) =
        (s.filter (· ∣ (a₂ - a₁))).powerset.image (fun t => ∏ p ∈ t, p) := by
      ext d
      simp only [mem_filter, mem_image, mem_powerset]
      rw [squarefree_dvd_iff_primeFactors_subset hMsq, hMpf]
      constructor
      · rintro ⟨⟨t, hts, rfl⟩, hddvd⟩
        refine ⟨t, fun p hp => mem_filter.mpr ⟨mem_powerset.mp hts hp,
          (Finset.dvd_prod_of_mem _ hp).trans hddvd⟩, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        have hts : t ⊆ s := fun p hp => (mem_filter.mp (ht hp)).1
        refine ⟨⟨t, mem_powerset.mpr hts, rfl⟩, ?_⟩
        have hprod_dvd : ∀ u : Finset ℕ, (∀ p ∈ u, p.Prime ∧ p ∣ (a₂ - a₁)) → (∏ p ∈ u, p) ∣ (a₂ - a₁) := by
          intro u hu
          induction u using Finset.induction_on with
          | empty => simp
          | insert p u hpu ihu =>
            have hp := (hu p (mem_insert_self p u)).1
            have hpd := (hu p (mem_insert_self p u)).2
            have hu' : ∀ q ∈ u, q.Prime ∧ q ∣ (a₂ - a₁) := fun q hq => hu q (mem_insert_of_mem hq)
            have hcop : Nat.Coprime p (∏ q ∈ u, q) := Nat.Coprime.prod_right fun q hq =>
              (Nat.coprime_primes hp (hu' q hq).1).mpr (fun h => hpu (h ▸ hq))
            rw [prod_insert hpu]
            exact hcop.mul_dvd_of_dvd_of_dvd hpd (ihu hu')
        exact hprod_dvd t fun p hp => ⟨hs p (hts hp), (mem_filter.mp (ht hp)).2⟩
    rw [hsub, sum_image]
    · have h1 : ∑ t ∈ (s.filter (· ∣ (a₂ - a₁))).powerset, (1 : ℝ) / ((∏ p ∈ t, p).totient : ℝ) =
          ∏ p ∈ s.filter (· ∣ (a₂ - a₁)), (1 + 1 / ((p : ℝ) - 1)) := by
        rw [prod_one_add_eq_sum_powerset]
        refine sum_congr rfl fun t ht => ?_
        have hts : ∀ p ∈ t, p.Prime := fun p hp => hs p (mem_filter.mp (mem_powerset.mp ht hp)).1
        rw [totient_prod_primes t hts, Nat.cast_prod, one_div, ← prod_inv_distrib]
        refine prod_congr rfl fun p hp => by
          rw [Nat.cast_sub (hts p hp).one_le, Nat.cast_one, one_div]
      rw [h1, prod_filter]
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 : t₁ ∈ M.primeFactors.powerset := mem_powerset.mpr fun p hp =>
        hMpf.symm ▸ (mem_filter.mp (mem_powerset.mp ht₁ hp)).1
      have h2 : t₂ ∈ M.primeFactors.powerset := mem_powerset.mpr fun p hp =>
        hMpf.symm ▸ (mem_filter.mp (mem_powerset.mp ht₂ hp)).1
      exact injOn_prod_powerset_primeFactors M h1 h2 heq
  rw [hsum_eq]
  exact card_pair_coprime_prod_primes_aux s hs hlt

/- ## Part 5: Structure of `S₁`, smooth error bound, and pair sums -/

private lemma card_smooth_set_le (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) (Y : ℕ) (_hY : 2 ≤ Y) :
    ((Icc 1 Y).filter (fun a => a.primeFactors ⊆ F)).card ≤ (Nat.log 2 Y + 1) ^ F.card := by
  let S := (Icc 1 Y).filter (fun a => a.primeFactors ⊆ F)
  let B := F.pi (fun _ => range (Nat.log 2 Y + 1))
  have hBcard : B.card = (Nat.log 2 Y + 1) ^ F.card := by
    simp [B, card_pi]
  rw [← hBcard]
  refine Finset.card_le_card_of_injOn (fun a => fun p _ => a.factorization p) ?_ ?_
  · intro a ha
    rw [mem_coe] at ha
    obtain ⟨hIcc, hsub⟩ := mem_filter.mp ha
    have ha1 := (mem_Icc.mp hIcc).1
    have haY := (mem_Icc.mp hIcc).2
    rw [mem_coe, Finset.mem_pi]
    intro p hp
    rw [mem_range]
    have hpr := hF p hp
    have hpow : 2 ^ a.factorization p ≤ Y :=
      (Nat.pow_le_pow_left hpr.two_le _).trans ((Nat.le_of_dvd (by omega) (Nat.ordProj_dvd a p)).trans haY)
    have hle : a.factorization p ≤ Nat.log 2 Y := Nat.le_log_of_pow_le (by norm_num) hpow
    dsimp only; omega
  · intro a₁ h1 a₂ h2 heq
    rw [mem_coe] at h1 h2
    obtain ⟨hIcc1, hsub1⟩ := mem_filter.mp h1
    obtain ⟨hIcc2, hsub2⟩ := mem_filter.mp h2
    have ha1_ne : a₁ ≠ 0 := by have := (mem_Icc.mp hIcc1).1; omega
    have ha2_ne : a₂ ≠ 0 := by have := (mem_Icc.mp hIcc2).1; omega
    have hfac_eq : a₁.factorization = a₂.factorization := by
      ext p
      by_cases hpF : p ∈ F
      · exact congrFun (congrFun heq p) hpF
      · have h01 : a₁.factorization p = 0 := by
          by_contra hne
          have hmem : p ∈ a₁.primeFactors := by
            rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne
          exact hpF (hsub1 hmem)
        have h02 : a₂.factorization p = 0 := by
          by_contra hne
          have hmem : p ∈ a₂.primeFactors := by
            rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hne
          exact hpF (hsub2 hmem)
        rw [h01, h02]
    have h1eq := Nat.prod_factorization_pow_eq_self ha1_ne
    have h2eq := Nat.prod_factorization_pow_eq_self ha2_ne
    rw [← h1eq, ← h2eq, hfac_eq]

private lemma sum_inv_totient_sq_divisors_le (P₀ : ℕ) (hP₀ : Squarefree P₀) :
    ∑ d ∈ P₀.divisors, (1 : ℝ) / (d.totient : ℝ) ^ 2 ≤ 8 := by
  have heq : ∑ d ∈ P₀.divisors, (1 : ℝ) / (d.totient : ℝ) ^ 2 =
      ∏ p ∈ P₀.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    rw [← sum_divisors_eq_prod_one_add_of_squarefree hP₀]
    refine sum_congr rfl fun d hd => ?_
    have hdsq : Squarefree d := hP₀.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
    rw [totient_eq_prod_primeFactors_of_squarefree hdsq, Nat.cast_prod, ← prod_pow, one_div, ← prod_inv_distrib]
    refine prod_congr rfl fun p hp => by
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one, one_div]
  rw [heq]
  have h1 : ∏ p ∈ P₀.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1) ^ 2) ≤
      Real.exp (∑ p ∈ P₀.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) ^ 2) := by
    rw [Real.exp_sum]
    exact prod_le_prod (fun _ _ => by positivity) (fun p _ => by
      linarith [Real.add_one_le_exp ((1 : ℝ) / ((p : ℝ) - 1) ^ 2)])
  have h2 : ∑ p ∈ P₀.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) ^ 2 ≤ 2 := by
    let M := P₀.primeFactors.sup id + 1
    have hsub : P₀.primeFactors.image (fun p : ℕ => p - 1) ⊆ Icc 1 M := by
      intro n hn
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      have hle : p ≤ P₀.primeFactors.sup id := Finset.le_sup (f := id) hp
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun p : ℕ => p - 1) (P₀.primeFactors : Set ℕ) := by
      intro p₁ h1 p₂ h2 hEq
      have hp1 := (Nat.prime_of_mem_primeFactors h1).two_le
      have hp2 := (Nat.prime_of_mem_primeFactors h2).two_le
      dsimp only at hEq; omega
    calc ∑ p ∈ P₀.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) ^ 2
        = ∑ p ∈ P₀.primeFactors, (1 : ℝ) / (((p - 1 : ℕ) : ℝ)) ^ 2 := by
          refine sum_congr rfl fun p hp => by
            rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le, Nat.cast_one]
      _ = ∑ n ∈ P₀.primeFactors.image (fun p : ℕ => p - 1), (1 : ℝ) / (n : ℝ) ^ 2 :=
          (sum_image (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (fun a1 ha1 b1 hb1 hEq => hinj ha1 hb1 hEq)).symm
      _ ≤ ∑ n ∈ Icc 1 M, (1 : ℝ) / (n : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 2 := sum_inv_sq_le_two M
  have hexp2 : Real.exp 2 ≤ 8 := by
    have h1e : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  exact h1.trans ((Real.exp_le_exp.mpr h2).trans hexp2)

/- ## Part 6: Paley-Zygmund + Markov selection lemma -/

private lemma exists_good_residue (N : ℕ) (hN : 1 ≤ N) (f g : ℕ → ℝ) (μ C₂ E : ℝ)
    (hμ : 0 < μ) (hC₂ : 1 ≤ C₂) (hE : 0 < E)
    (hf_nn : ∀ r ∈ range N, 0 ≤ f r)
    (hg_nn : ∀ r ∈ range N, 0 ≤ g r)
    (hf_mean : ∑ r ∈ range N, f r = (N : ℝ) * μ)
    (hf_sq : ∑ r ∈ range N, (f r) ^ 2 ≤ (N : ℝ) * C₂ * μ ^ 2)
    (hg_mean : ∑ r ∈ range N, g r ≤ (N : ℝ) * E) :
    ∃ r ∈ range N, μ / 2 ≤ f r ∧ f r ≤ 16 * C₂ * μ ∧ g r ≤ 16 * C₂ * E := by
  let Good := (range N).filter (fun r => μ / 2 ≤ f r)
  let Bad₁ := (range N).filter (fun r => 16 * C₂ * μ < f r)
  let Bad₂ := (range N).filter (fun r => 16 * C₂ * E < g r)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  -- Paley-Zygmund: |Good| ≥ N / (4 * C₂)
  have hGood_ge : (N : ℝ) / (4 * C₂) ≤ (Good.card : ℝ) := by
    have hsplit : ∑ r ∈ range N, f r = ∑ r ∈ Good, f r + ∑ r ∈ (range N).filter (fun r => ¬ μ / 2 ≤ f r), f r :=
      (sum_filter_add_sum_filter_not (range N) (fun r => μ / 2 ≤ f r) f).symm
    have hlow : ∑ r ∈ (range N).filter (fun r => ¬ μ / 2 ≤ f r), f r ≤ (N : ℝ) * (μ / 2) := by
      calc ∑ r ∈ (range N).filter (fun r => ¬ μ / 2 ≤ f r), f r
          ≤ ∑ _r ∈ (range N).filter (fun r => ¬ μ / 2 ≤ f r), (μ / 2) :=
            sum_le_sum fun r hr => le_of_not_ge (mem_filter.mp hr).2
        _ = ((((range N).filter (fun r => ¬ μ / 2 ≤ f r)).card : ℝ)) * (μ / 2) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (μ / 2) := by
            gcongr; exact_mod_cast (card_filter_le _ _).trans_eq (card_range N)
    have hGood_sum : (N : ℝ) * (μ / 2) ≤ ∑ r ∈ Good, f r := by linarith
    have hcs := sum_mul_sq_le_sq_mul_sq Good (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
    have hsq_sub : ∑ r ∈ Good, (f r) ^ 2 ≤ ∑ r ∈ range N, (f r) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hsq_ge : ((N : ℝ) * (μ / 2)) ^ 2 ≤ (Good.card : ℝ) * ((N : ℝ) * C₂ * μ ^ 2) := by
      calc ((N : ℝ) * (μ / 2)) ^ 2
          ≤ (∑ r ∈ Good, f r) ^ 2 := pow_le_pow_left₀ (by positivity) hGood_sum 2
        _ ≤ (Good.card : ℝ) * ∑ r ∈ Good, (f r) ^ 2 := hcs
        _ ≤ (Good.card : ℝ) * ((N : ℝ) * C₂ * μ ^ 2) :=
            mul_le_mul_of_nonneg_left (hsq_sub.trans hf_sq) (Nat.cast_nonneg _)
    rw [div_le_iff₀ (by positivity)]
    have hpos_m : 0 < (N : ℝ) * μ ^ 2 := by positivity
    nlinarith
  -- Markov on Bad₁
  have hBad1_lt : (Bad₁.card : ℝ) < (N : ℝ) / (16 * C₂) := by
    by_cases hempty : Bad₁ = ∅
    · rw [hempty, card_empty, Nat.cast_zero]; positivity
    · have hne : Bad₁.Nonempty := nonempty_iff_ne_empty.mpr hempty
      have hlt : (Bad₁.card : ℝ) * (16 * C₂ * μ) < ∑ r ∈ Bad₁, f r := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_lt_sum_of_nonempty hne fun r hr => (mem_filter.mp hr).2
      have hle : ∑ r ∈ Bad₁, f r ≤ (N : ℝ) * μ :=
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r hr _ => hf_nn r hr).trans_eq hf_mean
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
  -- Markov on Bad₂
  have hBad2_lt : (Bad₂.card : ℝ) < (N : ℝ) / (16 * C₂) := by
    by_cases hempty : Bad₂ = ∅
    · rw [hempty, card_empty, Nat.cast_zero]; positivity
    · have hne : Bad₂.Nonempty := nonempty_iff_ne_empty.mpr hempty
      have hlt : (Bad₂.card : ℝ) * (16 * C₂ * E) < ∑ r ∈ Bad₂, g r := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_lt_sum_of_nonempty hne fun r hr => (mem_filter.mp hr).2
      have hle : ∑ r ∈ Bad₂, g r ≤ (N : ℝ) * E :=
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r hr _ => hg_nn r hr).trans hg_mean
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
  -- Therefore Good \ (Bad₁ ∪ Bad₂) is nonempty
  have hdiff_pos : 0 < (Good \ (Bad₁ ∪ Bad₂)).card := by
    by_contra h0
    have hsub : Good ⊆ Bad₁ ∪ Bad₂ := by
      have hempty : Good \ (Bad₁ ∪ Bad₂) = ∅ := card_eq_zero.mp (by omega)
      exact sdiff_eq_empty_iff_subset.mp hempty
    have hle1 : Good.card ≤ Bad₁.card + Bad₂.card :=
      (card_le_card hsub).trans (card_union_le Bad₁ Bad₂)
    have hleR : (Good.card : ℝ) ≤ (Bad₁.card : ℝ) + (Bad₂.card : ℝ) := by exact_mod_cast hle1
    have : (N : ℝ) / (4 * C₂) < (N : ℝ) / (16 * C₂) + (N : ℝ) / (16 * C₂) := by linarith
    have h1 : (N : ℝ) / (16 * C₂) + (N : ℝ) / (16 * C₂) = (N : ℝ) / (8 * C₂) := by ring
    have h2 : (N : ℝ) / (8 * C₂) < (N : ℝ) / (4 * C₂) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  obtain ⟨r, hr⟩ := card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff, mem_union] at hr
  obtain ⟨hrG, hrNot⟩ := hr
  push Not at hrNot
  have hrR : r ∈ range N := (mem_filter.mp hrG).1
  refine ⟨r, hrR, (mem_filter.mp hrG).2, ?_, ?_⟩
  · by_contra hgt; push Not at hgt
    exact hrNot.1 (mem_filter.mpr ⟨hrR, hgt⟩)
  · by_contra hgt; push Not at hgt
    exact hrNot.2 (mem_filter.mpr ⟨hrR, hgt⟩)

/- ## Part 7: Main theorem -/

private lemma log_pow_div_self_tendsto (m : ℕ) :
    Tendsto (fun x : ℕ => ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ m / ((x : ℝ) / Real.log (x : ℝ)))
      atTop (𝓝 0) := by
  have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / (2 * (m + 1 : ℕ)) by positivity)
  have h2 := h1.bound (show (0 : ℝ) < 1 by norm_num)
  rw [Filter.eventually_atTop] at h2
  refine Metric.tendsto_atTop.mpr fun η hη => ?_
  obtain ⟨X₀, hX₀⟩ := h2
  -- Use simpler direct bound: for large x, log x ≤ x^(1/(4*(m+1)))
  have h3 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / (2 * (m + 2 : ℕ)) by positivity)).tendsto_div_nhds_zero
  have h4 := (tendsto_order.mp h3).2 (1 : ℝ) zero_lt_one
  rw [Filter.eventually_atTop] at h4
  obtain ⟨X₁, hX₁⟩ := h4
  -- Even cleaner: for x ≥ X, Nat.log 2 x + 1 ≤ 3 * log x, so numerator ≤ (3 * log x)^m,
  -- and numerator / (x / log x) = 3^m * (log x)^(m+1) / x → 0 by isLittleO_log_rpow_rpow_atTop
  have hlim : Tendsto (fun t : ℝ => (3 : ℝ) ^ m * (Real.log t ^ (m + 1) / t)) atTop (𝓝 0) := by
    have hlo := isLittleO_log_rpow_rpow_atTop (m + 1 : ℝ) (show (0 : ℝ) < 1 by norm_num)
    have ht0 := hlo.tendsto_div_nhds_zero
    have hcm := ht0.const_mul ((3 : ℝ) ^ m)
    rw [mul_zero] at hcm
    refine hcm.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    rw [Real.rpow_one, show (m + 1 : ℝ) = ((m + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hlimN := hlim.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hlimN η hη
  refine ⟨max N₁ 16, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx
  have hxN1 : N₁ ≤ x := le_trans (le_max_left _ _) hx
  have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hlog2_ge : (1 : ℝ) ≤ Real.log (x : ℝ) := by
    have : Real.exp 1 ≤ (x : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 3 ≤ x by omega)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (x : ℝ) := Real.log_le_log (Real.exp_pos 1) this
  have hnatlog_le : ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ 3 * Real.log (x : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlg : (Nat.log 2 x : ℝ) * Real.log 2 ≤ Real.log (x : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow
    have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    push_cast
    nlinarith
  have hval_le : ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ m / ((x : ℝ) / Real.log (x : ℝ)) ≤
      (3 : ℝ) ^ m * (Real.log (x : ℝ) ^ (m + 1) / (x : ℝ)) := by
    have hpow_le : ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ m ≤ (3 * Real.log (x : ℝ)) ^ m :=
      pow_le_pow_left₀ (by positivity) hnatlog_le m
    rw [div_div_eq_mul_div, mul_pow] at *
    have h1 : ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ m * Real.log (x : ℝ) ≤
        (3 : ℝ) ^ m * Real.log (x : ℝ) ^ m * Real.log (x : ℝ) :=
      mul_le_mul_of_nonneg_right hpow_le hlog_pos.le
    have h2 : (3 : ℝ) ^ m * Real.log (x : ℝ) ^ m * Real.log (x : ℝ) / (x : ℝ) =
        (3 : ℝ) ^ m * (Real.log (x : ℝ) ^ (m + 1) / (x : ℝ)) := by
      rw [pow_succ]; ring
    rw [← h2]
    exact div_le_div_of_nonneg_right h1 (by positivity)
  have hdist := hN₁ x hxN1
  dsimp only [Function.comp_apply] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact lt_of_le_of_lt hval_le hdist

private lemma sum_close_pairs_triples_le (K P₀ : ℕ) (hK : 1000 ≤ K) (hP₀_sq : Squarefree P₀)
    (Cval : ℝ) (hCval_nn : 0 ≤ Cval) :
    ∑ d ∈ P₀.divisors, ∑ s₁ ∈ Ico 1 K, ∑ s₂ ∈ Ico 1 K,
      (if Nat.gcd s₂ d ∣ s₁ then
        Cval / ((s₁ : ℝ) * (s₂ : ℝ) * ((Nat.gcd s₂ d).totient : ℝ) * (((d / Nat.gcd s₂ d).totient : ℝ) ^ 2))
      else 0) ≤
    64 * Cval * (Real.log (K : ℝ)) ^ 2 := by
  let Triples := (P₀.divisors ×ˢ (Ico 1 K ×ˢ Ico 1 K)).filter (fun t => Nat.gcd t.2.2 t.1 ∣ t.2.1)
  have hrew_sum :
      ∑ d ∈ P₀.divisors, ∑ s₁ ∈ Ico 1 K, ∑ s₂ ∈ Ico 1 K,
        (if Nat.gcd s₂ d ∣ s₁ then
          Cval / ((s₁ : ℝ) * (s₂ : ℝ) * ((Nat.gcd s₂ d).totient : ℝ) * (((d / Nat.gcd s₂ d).totient : ℝ) ^ 2))
        else 0) =
      ∑ t ∈ Triples,
        Cval / ((t.2.1 : ℝ) * (t.2.2 : ℝ) * ((Nat.gcd t.2.2 t.1).totient : ℝ) *
          (((t.1 / Nat.gcd t.2.2 t.1).totient : ℝ) ^ 2)) := by
    simp only [Triples]
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_product]
  rw [hrew_sum]
  let Quads := Icc 1 K ×ˢ (P₀.divisors ×ˢ (Icc 1 K ×ˢ Icc 1 K))
  let φ : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ := fun t =>
    (Nat.gcd t.2.2 t.1, t.1 / Nat.gcd t.2.2 t.1, t.2.1 / Nat.gcd t.2.2 t.1, t.2.2 / Nat.gcd t.2.2 t.1)
  have hφ_maps : Triples.image φ ⊆ Quads := by
    intro q hq
    obtain ⟨⟨d, s₁, s₂⟩, ht, rfl⟩ := mem_image.mp hq
    simp only [Triples, mem_filter, mem_product, mem_Ico] at ht
    obtain ⟨⟨hd, ⟨hs₁1, hs₁K⟩, ⟨hs₂1, hs₂K⟩⟩, hgs₁⟩ := ht
    let g := Nat.gcd s₂ d
    have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d hs₂1
    have hg_le : g ≤ K := (Nat.gcd_le_left d hs₂1).trans hs₂K.le
    have hd_dvd : d ∣ P₀ := (Nat.mem_divisors.mp hd).1
    have hd'_dvd : d / g ∣ P₀ := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right s₂ d)).trans hd_dvd
    have ht₁_pos : 1 ≤ s₁ / g := Nat.div_pos (Nat.le_of_dvd hs₁1 hgs₁) hg_pos
    have ht₂_pos : 1 ≤ s₂ / g := Nat.div_pos (Nat.le_of_dvd hs₂1 (Nat.gcd_dvd_left s₂ d)) hg_pos
    simp only [Quads, mem_product, mem_Icc, Nat.mem_divisors, φ]
    exact ⟨⟨hg_pos, hg_le⟩, ⟨hd'_dvd, hP₀_sq.ne_zero⟩,
      ⟨ht₁_pos, (Nat.div_le_self s₁ g).trans hs₁K.le⟩,
      ⟨ht₂_pos, (Nat.div_le_self s₂ g).trans hs₂K.le⟩⟩
  have hφ_inj : Set.InjOn φ (Triples : Set (ℕ × ℕ × ℕ)) := by
    intro ⟨d₁, s₁₁, s₁₂⟩ h1 ⟨d₂, s₂₁, s₂₂⟩ h2 heq
    rw [mem_coe] at h1 h2
    have hg1 : Nat.gcd s₁₂ d₁ ∣ s₁₁ := (mem_filter.mp h1).2
    have hg2 : Nat.gcd s₂₂ d₂ ∣ s₂₁ := (mem_filter.mp h2).2
    simp only [φ, Prod.mk.injEq] at heq
    obtain ⟨eg, ed', et₁, et₂⟩ := heq
    have hd_eq : d₁ = d₂ := by
      have a1 := Nat.mul_div_cancel' (Nat.gcd_dvd_right s₁₂ d₁)
      have a2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right s₂₂ d₂)
      rw [← a1, ← a2, ed', eg]
    have hs₁_eq : s₁₁ = s₂₁ := by
      have a1 := Nat.mul_div_cancel' hg1
      have a2 := Nat.mul_div_cancel' hg2
      rw [← a1, ← a2, et₁, eg]
    have hs₂_eq : s₁₂ = s₂₂ := by
      have a1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left s₁₂ d₁)
      have a2 := Nat.mul_div_cancel' (Nat.gcd_dvd_left s₂₂ d₂)
      rw [← a1, ← a2, et₂, eg]
    exact Prod.ext hd_eq (Prod.ext hs₁_eq hs₂_eq)
  let wq : ℕ × ℕ × ℕ × ℕ → ℝ := fun q =>
    Cval / (((q.1 : ℝ) ^ 2 * (q.1.totient : ℝ)) * (q.2.2.1 : ℝ) * (q.2.2.2 : ℝ) * ((q.2.1.totient : ℝ) ^ 2))
  have hterm_eq : ∀ t ∈ Triples,
      Cval / ((t.2.1 : ℝ) * (t.2.2 : ℝ) * ((Nat.gcd t.2.2 t.1).totient : ℝ) *
        (((t.1 / Nat.gcd t.2.2 t.1).totient : ℝ) ^ 2)) = wq (φ t) := by
    intro ⟨d, s₁, s₂⟩ ht
    have hgs₁ : Nat.gcd s₂ d ∣ s₁ := (mem_filter.mp ht).2
    have hgs₂ : Nat.gcd s₂ d ∣ s₂ := Nat.gcd_dvd_left s₂ d
    have hs₁_eq : (s₁ : ℝ) = (Nat.gcd s₂ d : ℝ) * ((s₁ / Nat.gcd s₂ d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hgs₁).symm
    have hs₂_eq : (s₂ : ℝ) = (Nat.gcd s₂ d : ℝ) * ((s₂ / Nat.gcd s₂ d : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hgs₂).symm
    dsimp only [wq, φ]
    rw [hs₁_eq, hs₂_eq]; ring
  have hsum_quads : ∑ t ∈ Triples, wq (φ t) ≤ ∑ q ∈ Quads, wq q := by
    rw [← sum_image (fun a1 ha1 b1 hb1 hEq => hφ_inj ha1 hb1 hEq)]
    exact sum_le_sum_of_subset_of_nonneg hφ_maps fun q _ _ => by dsimp [wq]; positivity
  rw [sum_congr rfl hterm_eq]
  refine hsum_quads.trans ?_
  have hfactor : ∑ q ∈ Quads, wq q =
      Cval * ((∑ g ∈ Icc 1 K, (1 : ℝ) / ((g : ℝ) ^ 2 * (g.totient : ℝ))) *
        ((∑ d' ∈ P₀.divisors, (1 : ℝ) / (d'.totient : ℝ) ^ 2) *
          ((∑ t₁ ∈ Icc 1 K, (1 : ℝ) / (t₁ : ℝ)) *
            (∑ t₂ ∈ Icc 1 K, (1 : ℝ) / (t₂ : ℝ))))) := by
    simp only [Quads, wq]
    rw [sum_product]
    simp_rw [sum_product]
    symm
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_mul, mul_sum, mul_sum]
    refine sum_congr rfl fun d' _ => ?_
    rw [sum_mul, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun t₁ _ => ?_
    rw [mul_sum, mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun t₂ _ => by ring
  rw [hfactor]
  have hf1 : ∑ g ∈ Icc 1 K, (1 : ℝ) / ((g : ℝ) ^ 2 * (g.totient : ℝ)) ≤ 2 := by
    calc ∑ g ∈ Icc 1 K, (1 : ℝ) / ((g : ℝ) ^ 2 * (g.totient : ℝ))
        ≤ ∑ g ∈ Icc 1 K, (1 : ℝ) / (g : ℝ) ^ 2 := by
          refine sum_le_sum fun g hg => ?_
          have hg1 : 1 ≤ g := (mem_Icc.mp hg).1
          have htot1 : (1 : ℝ) ≤ (g.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hg1
          exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) htot1)
      _ ≤ 2 := sum_inv_sq_le_two K
  have hf2 : ∑ d' ∈ P₀.divisors, (1 : ℝ) / (d'.totient : ℝ) ^ 2 ≤ 8 :=
    sum_inv_totient_sq_divisors_le P₀ hP₀_sq
  have hlogK_ge1 : (1 : ℝ) ≤ Real.log (K : ℝ) := by
    have h1 : Real.exp 1 ≤ (K : ℝ) := by
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 3 ≤ K by omega)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (K : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
  have hf3 : ∑ t ∈ Icc 1 K, (1 : ℝ) / (t : ℝ) ≤ 2 * Real.log (K : ℝ) := by
    linarith [sum_inv_le_one_add_log K (by omega)]
  have hnn1 : 0 ≤ ∑ g ∈ Icc 1 K, (1 : ℝ) / ((g : ℝ) ^ 2 * (g.totient : ℝ)) := sum_nonneg fun _ _ => by positivity
  have hnn2 : 0 ≤ ∑ d' ∈ P₀.divisors, (1 : ℝ) / (d'.totient : ℝ) ^ 2 := sum_nonneg fun _ _ => by positivity
  have hnn3 : 0 ≤ ∑ t ∈ Icc 1 K, (1 : ℝ) / (t : ℝ) := sum_nonneg fun _ _ => by positivity
  have hmul34 : (∑ t₁ ∈ Icc 1 K, (1 : ℝ) / (t₁ : ℝ)) * (∑ t₂ ∈ Icc 1 K, (1 : ℝ) / (t₂ : ℝ)) ≤
      (2 * Real.log (K : ℝ)) * (2 * Real.log (K : ℝ)) :=
    mul_le_mul hf3 hf3 hnn3 (by linarith)
  have hmul234 := mul_le_mul hf2 hmul34 (mul_nonneg hnn3 hnn3) (by norm_num)
  have hmul1234 := mul_le_mul hf1 hmul234 (mul_nonneg hnn2 (mul_nonneg hnn3 hnn3)) (by norm_num)
  calc Cval * ((∑ g ∈ Icc 1 K, (1 : ℝ) / ((g : ℝ) ^ 2 * (g.totient : ℝ))) *
          ((∑ d' ∈ P₀.divisors, (1 : ℝ) / (d'.totient : ℝ) ^ 2) *
            ((∑ t₁ ∈ Icc 1 K, (1 : ℝ) / (t₁ : ℝ)) * (∑ t₂ ∈ Icc 1 K, (1 : ℝ) / (t₂ : ℝ)))))
      ≤ Cval * (2 * (8 * ((2 * Real.log (K : ℝ)) * (2 * Real.log (K : ℝ))))) :=
        mul_le_mul_of_nonneg_left hmul1234 hCval_nn
    _ = 64 * Cval * (Real.log (K : ℝ)) ^ 2 := by ring

private lemma close_pairs_cell_bound (K P₀ x z d s₁ s₂ : ℕ) (ε : ℝ)
    (hε : 0 < ε) (hx16 : 16 ≤ x) (hP₀_pos : 1 ≤ P₀) (hP₀x : P₀ < x)
    (hdsq : Squarefree d) (hd_pos : 1 ≤ d) (hd_le : d ≤ P₀)
    (hs₁1 : 1 ≤ s₁) (_hs₁K : s₁ < K) (hs₂1 : 1 ≤ s₂) (hs₂K : s₂ < K)
    (hz2P₀ : 2 * P₀ ≤ z)
    (hlogz : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((z / P₀ : ℕ) : ℝ))
    (hεx : 2 ≤ ε * (x : ℝ))
    (hz_err : (z : ℝ) + (z : ℝ) ^ 2 ≤ ε * (x : ℝ) / ((P₀ : ℝ) * Real.log (x : ℝ))) :
    let cell : Finset (ℕ × ℕ) :=
      (((Ioc x (K * x / s₁)).filter Nat.Prime) ×ˢ ((Ioc x (K * x / s₂)).filter Nat.Prime)).filter
        (fun qq => s₁ * qq.1 < s₂ * qq.2 ∧ ((s₂ * qq.2 : ℕ) : ℝ) - (s₁ * qq.1 : ℕ) < ε * ((K * x : ℕ) : ℝ) ∧
          d ∣ (s₂ * qq.2 - s₁ * qq.1))
    (1 : ℝ) / (d.totient : ℝ) * (cell.card : ℝ) ≤
      if Nat.gcd s₂ d ∣ s₁ then
        85 * ε * (K : ℝ) ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 /
          ((s₁ : ℝ) * (s₂ : ℝ) * ((Nat.gcd s₂ d).totient : ℝ) * (((d / Nat.gcd s₂ d).totient : ℝ) ^ 2))
      else 0 := by
  intro cell
  let g := Nat.gcd s₂ d
  let d' := d / g
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d hs₂1
  have hgd : g ∣ d := Nat.gcd_dvd_right s₂ d
  have hgs₂ : g ∣ s₂ := Nat.gcd_dvd_left s₂ d
  have hgd'_eq : g * d' = d := Nat.mul_div_cancel' hgd
  have hd'_pos : 1 ≤ d' := Nat.div_pos (Nat.le_of_dvd hd_pos hgd) hg_pos
  have hd'_le : d' ≤ P₀ := (Nat.div_le_self d g).trans hd_le
  have hcop_gd' : Nat.Coprime g d' := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hc
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hc
    exact hp.not_isUnit (hdsq p (by
      rw [← hgd'_eq]
      exact mul_dvd_mul (hpd.trans (Nat.gcd_dvd_left _ _)) (hpd.trans (Nat.gcd_dvd_right _ _))))
  have hdtot : d.totient = g.totient * d'.totient := by
    rw [← hgd'_eq, Nat.totient_mul hcop_gd']
  by_cases hgs₁ : g ∣ s₁
  · rw [if_pos hgs₁]
    let t₁ := s₁ / g
    let t₂ := s₂ / g
    have ht₁_eq : g * t₁ = s₁ := Nat.mul_div_cancel' hgs₁
    have ht₂_eq : g * t₂ = s₂ := Nat.mul_div_cancel' hgs₂
    have hcop_t₂d' : Nat.Coprime t₂ d' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hex_u : ∃ u : ℕ, (u * t₂) % d' = 1 % d' := by
      have hbez : (1 : ℤ) = (t₂ : ℤ) * Nat.gcdA t₂ d' + (d' : ℤ) * Nat.gcdB t₂ d' := by
        have h1 := Nat.gcd_eq_gcd_ab t₂ d'
        rw [hcop_t₂d'.gcd_eq_one] at h1
        simpa using h1
      have hd'_int : (0 : ℤ) < (d' : ℤ) := by exact_mod_cast hd'_pos
      let r : ℤ := Nat.gcdA t₂ d' % (d' : ℤ)
      have hr_nn : 0 ≤ r := Int.emod_nonneg _ hd'_int.ne'
      refine ⟨r.toNat, ?_⟩
      have hr_cast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr_nn
      have hdm : (d' : ℤ) * (Nat.gcdA t₂ d' / (d' : ℤ)) + r = Nat.gcdA t₂ d' :=
        Int.mul_ediv_add_emod (Nat.gcdA t₂ d') (d' : ℤ)
      have hdiv : (d' : ℤ) ∣ (r * (t₂ : ℤ) - 1) := by
        refine ⟨-(Nat.gcdA t₂ d' / (d' : ℤ) * (t₂ : ℤ) + Nat.gcdB t₂ d'), ?_⟩
        have hr_eq : r = Nat.gcdA t₂ d' - (d' : ℤ) * (Nat.gcdA t₂ d' / (d' : ℤ)) := by linarith only [hdm]
        rw [hr_eq, hbez]; ring
      have hmod_int : (r * (t₂ : ℤ)) % (d' : ℤ) = (1 : ℤ) % (d' : ℤ) :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)
      have hcast1 : (((r.toNat * t₂) % d' : ℕ) : ℤ) = (r * (t₂ : ℤ)) % (d' : ℤ) := by
        rw [Int.natCast_emod, Nat.cast_mul, hr_cast]
      have hcast2 : ((1 % d' : ℕ) : ℤ) = (1 : ℤ) % (d' : ℤ) := by
        rw [Int.natCast_emod, Nat.cast_one]
      exact_mod_cast (hcast1.trans (hmod_int.trans hcast2.symm))
    obtain ⟨u, hu⟩ := hex_u
    have hcell_le : (cell.card : ℝ) ≤
        ∑ q₁ ∈ (Ioc x (K * x / s₁)).filter Nat.Prime,
          (((Ioc (s₁ * q₁ / s₂) (s₁ * q₁ / s₂ + Nat.ceil (ε * ((K * x : ℕ) : ℝ) / (s₂ : ℝ)) + 1)).filter
            (fun q₂ => q₂.Prime ∧ q₂ % d' = (u * t₁ * q₁) % d')).card : ℝ) := by
      have hnat : cell.card ≤
          ∑ q₁ ∈ (Ioc x (K * x / s₁)).filter Nat.Prime,
            ((Ioc (s₁ * q₁ / s₂) (s₁ * q₁ / s₂ + Nat.ceil (ε * ((K * x : ℕ) : ℝ) / (s₂ : ℝ)) + 1)).filter
              (fun q₂ => q₂.Prime ∧ q₂ % d' = (u * t₁ * q₁) % d')).card := by
        have hfib : cell.card =
            ∑ q₁ ∈ (Ioc x (K * x / s₁)).filter Nat.Prime,
              (((Ioc x (K * x / s₂)).filter Nat.Prime).filter
                (fun q₂ => s₁ * q₁ < s₂ * q₂ ∧ ((s₂ * q₂ : ℕ) : ℝ) - (s₁ * q₁ : ℕ) < ε * ((K * x : ℕ) : ℝ) ∧
                  d ∣ (s₂ * q₂ - s₁ * q₁))).card := by
          simp only [cell]
          rw [card_eq_sum_ones, sum_filter, sum_product]
          refine sum_congr rfl fun q₁ _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        rw [hfib]
        refine sum_le_sum fun q₁ hq₁ => card_le_card fun q₂ hq₂ => ?_
        simp only [mem_filter, mem_Ioc] at hq₁ hq₂ ⊢
        obtain ⟨⟨_, hq₂_pr⟩, hlt, hclose, hdvd⟩ := hq₂
        refine ⟨⟨?_, ?_⟩, hq₂_pr, ?_⟩
        · exact (Nat.div_lt_iff_lt_mul hs₂1).mpr (by rw [mul_comm q₂ s₂]; exact hlt)
        · have hdiff : (s₂ : ℝ) * (q₂ : ℝ) < ((s₁ * q₁ : ℕ) : ℝ) + ε * ((K * x : ℕ) : ℝ) := by
            rw [Nat.cast_mul] at hclose; linarith only [hclose]
          have hq₂_lt : (q₂ : ℝ) < ((s₁ * q₁ : ℕ) : ℝ) / (s₂ : ℝ) + ε * ((K * x : ℕ) : ℝ) / (s₂ : ℝ) := by
            rw [← add_div, lt_div_iff₀ (by positivity)]; linarith only [hdiff]
          have hdiv_le : ((s₁ * q₁ : ℕ) : ℝ) / (s₂ : ℝ) < ((s₁ * q₁ / s₂ : ℕ) : ℝ) + 1 := by
            rw [div_lt_iff₀ (by positivity)]
            have h1 : s₁ * q₁ < (s₁ * q₁ / s₂ + 1) * s₂ := by
              have hdm := Nat.div_add_mod (s₁ * q₁) s₂
              have hml := Nat.mod_lt (s₁ * q₁) hs₂1
              nlinarith only [hdm, hml]
            exact_mod_cast h1
          have hceil := Nat.le_ceil (ε * ((K * x : ℕ) : ℝ) / (s₂ : ℝ))
          have hlt_nat : (q₂ : ℝ) < ((s₁ * q₁ / s₂ + Nat.ceil (ε * ((K * x : ℕ) : ℝ) / (s₂ : ℝ)) + 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]
            linarith only [hq₂_lt, hdiv_le, hceil]
          have : q₂ < s₁ * q₁ / s₂ + Nat.ceil (ε * ((K * x : ℕ) : ℝ) / (s₂ : ℝ)) + 1 := by exact_mod_cast hlt_nat
          omega
        · have hsub_eq : s₂ * q₂ - s₁ * q₁ = g * (t₂ * q₂ - t₁ * q₁) := by
            rw [← ht₁_eq, ← ht₂_eq, mul_assoc, mul_assoc, ← Nat.mul_sub]
          rw [hsub_eq, ← hgd'_eq] at hdvd
          have hd'dvd : d' ∣ (t₂ * q₂ - t₁ * q₁) := (mul_dvd_mul_iff_left (by omega : g ≠ 0)).mp hdvd
          have hmod1 : t₂ * q₂ ≡ t₁ * q₁ [MOD d'] := by
            have hle_t : t₁ * q₁ ≤ t₂ * q₂ := by
              have : g * (t₁ * q₁) ≤ g * (t₂ * q₂) := by rw [← mul_assoc, ← mul_assoc, ht₁_eq, ht₂_eq]; omega
              exact Nat.le_of_mul_le_mul_left this hg_pos
            exact (Nat.modEq_iff_dvd' hle_t).mpr hd'dvd |>.symm
          have hmod2 : u * (t₂ * q₂) ≡ u * (t₁ * q₁) [MOD d'] := hmod1.mul_left u
          have hmod3 : (u * t₂) * q₂ ≡ 1 * q₂ [MOD d'] := (show u * t₂ ≡ 1 [MOD d'] from hu).mul_right q₂
          have hmod4 : q₂ ≡ u * t₁ * q₁ [MOD d'] := by
            have h0 : 1 * q₂ = q₂ := one_mul q₂
            have h1 : (u * t₂) * q₂ = u * (t₂ * q₂) := mul_assoc u t₂ q₂
            have h2 : u * (t₁ * q₁) = u * t₁ * q₁ := (mul_assoc u t₁ q₁).symm
            exact (h0 ▸ hmod3.symm).trans ((h1 ▸ hmod2).trans (by rw [h2]))
          exact hmod4
      exact_mod_cast hnat
    have hinner_le : ∀ q₁ ∈ (Ioc x (K * x / s₁)).filter Nat.Prime,
        (((Ioc (s₁ * q₁ / s₂) (s₁ * q₁ / s₂ + Nat.ceil (ε * ((K * x : ℕ) : ℝ) / (s₂ : ℝ)) + 1)).filter
          (fun q₂ => q₂.Prime ∧ q₂ % d' = (u * t₁ * q₁) % d')).card : ℝ) ≤
          17 * ε * (K : ℝ) * (x : ℝ) / ((s₂ : ℝ) * (d'.totient : ℝ) * Real.log (x : ℝ)) := by
      intro q₁ _
      let len := Nat.ceil (ε * ((K * x : ℕ) : ℝ) / (s₂ : ℝ)) + 1
      have hsel := selberg_ap_primes (s₁ * q₁ / s₂) (s₁ * q₁ / s₂ + len) d' (u * t₁ * q₁) z
        (Nat.le_add_right _ _) hd'_pos (by omega)
      rw [Nat.add_sub_cancel_left] at hsel
      have hlen_le : (len : ℝ) ≤ 2 * ε * (K : ℝ) * (x : ℝ) / (s₂ : ℝ) := by
        have h1 : 2 ≤ ε * ((K * x : ℕ) : ℝ) / (s₂ : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          have hs₂R : (s₂ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hs₂K.le
          have hs₂_nn : (0 : ℝ) ≤ (s₂ : ℝ) := by positivity
          rw [Nat.cast_mul]; nlinarith only [hεx, hs₂R, hs₂_nn]
        have hceil_lt : (Nat.ceil (ε * ((K * x : ℕ) : ℝ) / (s₂ : ℝ)) : ℝ) <
            ε * ((K * x : ℕ) : ℝ) / (s₂ : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        rw [Nat.cast_mul] at hceil_lt
        dsimp [len]
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_mul]
        have h1' : 2 ≤ ε * ((K : ℝ) * (x : ℝ)) / (s₂ : ℝ) := by rwa [Nat.cast_mul] at h1
        have heq : 2 * ε * (K : ℝ) * (x : ℝ) / (s₂ : ℝ) = 2 * (ε * ((K : ℝ) * (x : ℝ)) / (s₂ : ℝ)) := by ring
        linarith only [h1', hceil_lt, heq]
      have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
      have hlogz_d' : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((z / d' : ℕ) : ℝ) := by
        have hdiv_ge : z / P₀ ≤ z / d' := Nat.div_le_div_left hd'_le hd'_pos
        have hpos_zP : 0 < ((z / P₀ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.div_pos (by omega) hP₀_pos)
        exact hlogz.trans (Real.log_le_log hpos_zP (by exact_mod_cast hdiv_ge))
      have htot_pos : (0 : ℝ) < (d'.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd'_pos)
      have hmain_part :
          2 * (len : ℝ) / ((d'.totient : ℝ) * Real.log ((z / d' : ℕ) : ℝ)) ≤
            16 * ε * (K : ℝ) * (x : ℝ) / ((s₂ : ℝ) * (d'.totient : ℝ) * Real.log (x : ℝ)) := by
        have h1 : 2 * (len : ℝ) ≤ 4 * ε * (K : ℝ) * (x : ℝ) / (s₂ : ℝ) := by
          have he : 2 * (2 * ε * (K : ℝ) * (x : ℝ) / (s₂ : ℝ)) = 4 * ε * (K : ℝ) * (x : ℝ) / (s₂ : ℝ) := by ring
          linarith only [hlen_le, he]
        have h2 : (d'.totient : ℝ) * ((1 / 4 : ℝ) * Real.log (x : ℝ)) ≤
            (d'.totient : ℝ) * Real.log ((z / d' : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlogz_d' htot_pos.le
        calc 2 * (len : ℝ) / ((d'.totient : ℝ) * Real.log ((z / d' : ℕ) : ℝ))
            ≤ (4 * ε * (K : ℝ) * (x : ℝ) / (s₂ : ℝ)) /
                ((d'.totient : ℝ) * ((1 / 4 : ℝ) * Real.log (x : ℝ))) :=
              div_le_div₀ (by positivity) h1 (by positivity) h2
          _ = 16 * ε * (K : ℝ) * (x : ℝ) / ((s₂ : ℝ) * (d'.totient : ℝ) * Real.log (x : ℝ)) := by
              field_simp; ring
      have herr_part :
          (z : ℝ) + (z : ℝ) ^ 2 ≤
            ε * (K : ℝ) * (x : ℝ) / ((s₂ : ℝ) * (d'.totient : ℝ) * Real.log (x : ℝ)) := by
        have htot_le : (d'.totient : ℝ) ≤ (P₀ : ℝ) := by
          exact_mod_cast (Nat.totient_le d').trans hd'_le
        have hs₂_le : (s₂ : ℝ) ≤ (K : ℝ) := by exact_mod_cast hs₂K.le
        have h1 : ε * (x : ℝ) / ((P₀ : ℝ) * Real.log (x : ℝ)) ≤
            ε * (K : ℝ) * (x : ℝ) / ((s₂ : ℝ) * (d'.totient : ℝ) * Real.log (x : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hA : (s₂ : ℝ) * (d'.totient : ℝ) ≤ (K : ℝ) * (P₀ : ℝ) :=
            mul_le_mul hs₂_le htot_le htot_pos.le (by positivity)
          have hB : 0 ≤ ε * (x : ℝ) * Real.log (x : ℝ) := by positivity
          have hm := mul_le_mul_of_nonneg_right hA hB
          linarith only [hm]
        exact hz_err.trans h1
      have hsum_eq : 16 * ε * (K : ℝ) * (x : ℝ) / ((s₂ : ℝ) * (d'.totient : ℝ) * Real.log (x : ℝ)) +
          ε * (K : ℝ) * (x : ℝ) / ((s₂ : ℝ) * (d'.totient : ℝ) * Real.log (x : ℝ)) =
          17 * ε * (K : ℝ) * (x : ℝ) / ((s₂ : ℝ) * (d'.totient : ℝ) * Real.log (x : ℝ)) := by ring
      rw [Nat.add_assoc]
      exact hsel.trans (by linarith only [hmain_part, herr_part, hsum_eq])
    have hq1_card : ((((Ioc x (K * x / s₁)).filter Nat.Prime).card : ℝ)) ≤
        5 * (K : ℝ) * (x : ℝ) / ((s₁ : ℝ) * Real.log (x : ℝ)) := by
      by_cases hle_x : K * x / s₁ ≤ x
      · have hempty : (Ioc x (K * x / s₁)).filter Nat.Prime = ∅ := by
          ext q; simp only [mem_filter, mem_Ioc, notMem_empty, iff_false]; omega
        rw [hempty, card_empty, Nat.cast_zero]
        have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
        positivity
      · push Not at hle_x
        have hsub_pr : (Ioc x (K * x / s₁)).filter Nat.Prime ⊆ (K * x / s₁).primesLE := by
          intro q hq
          simp only [mem_filter, mem_Ioc] at hq
          exact Nat.mem_primesLE.mpr ⟨hq.1.2, hq.2⟩
        have h1 : ((((Ioc x (K * x / s₁)).filter Nat.Prime).card : ℝ)) ≤
            5 * ((K * x / s₁ : ℕ) : ℝ) / Real.log ((K * x / s₁ : ℕ) : ℝ) :=
          (Nat.cast_le.mpr (card_le_card hsub_pr)).trans (pi_upper (K * x / s₁) (by omega))
        have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
        have hlog_le : Real.log (x : ℝ) ≤ Real.log ((K * x / s₁ : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hle_x.le)
        have hdiv_le : ((K * x / s₁ : ℕ) : ℝ) ≤ (K : ℝ) * (x : ℝ) / (s₁ : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self (K * x) s₁
        calc ((((Ioc x (K * x / s₁)).filter Nat.Prime).card : ℝ))
            ≤ 5 * ((K * x / s₁ : ℕ) : ℝ) / Real.log ((K * x / s₁ : ℕ) : ℝ) := h1
          _ ≤ 5 * ((K : ℝ) * (x : ℝ) / (s₁ : ℝ)) / Real.log (x : ℝ) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)) hlogx_pos hlog_le
          _ = 5 * (K : ℝ) * (x : ℝ) / ((s₁ : ℝ) * Real.log (x : ℝ)) := by ring
    have hcell_tot : (cell.card : ℝ) ≤
        85 * ε * (K : ℝ) ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 /
          ((s₁ : ℝ) * (s₂ : ℝ) * (d'.totient : ℝ)) := by
      have hsum_le : ∑ q₁ ∈ (Ioc x (K * x / s₁)).filter Nat.Prime,
          (((Ioc (s₁ * q₁ / s₂) (s₁ * q₁ / s₂ + Nat.ceil (ε * ((K * x : ℕ) : ℝ) / (s₂ : ℝ)) + 1)).filter
            (fun q₂ => q₂.Prime ∧ q₂ % d' = (u * t₁ * q₁) % d')).card : ℝ) ≤
          ((((Ioc x (K * x / s₁)).filter Nat.Prime).card : ℝ)) *
            (17 * ε * (K : ℝ) * (x : ℝ) / ((s₂ : ℝ) * (d'.totient : ℝ) * Real.log (x : ℝ))) := by
        rw [← nsmul_eq_mul, ← sum_const]
        exact sum_le_sum hinner_le
      have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
      calc (cell.card : ℝ)
          ≤ ((((Ioc x (K * x / s₁)).filter Nat.Prime).card : ℝ)) *
              (17 * ε * (K : ℝ) * (x : ℝ) / ((s₂ : ℝ) * (d'.totient : ℝ) * Real.log (x : ℝ))) :=
            hcell_le.trans hsum_le
        _ ≤ (5 * (K : ℝ) * (x : ℝ) / ((s₁ : ℝ) * Real.log (x : ℝ))) *
              (17 * ε * (K : ℝ) * (x : ℝ) / ((s₂ : ℝ) * (d'.totient : ℝ) * Real.log (x : ℝ))) :=
            mul_le_mul_of_nonneg_right hq1_card (by positivity)
        _ = 85 * ε * (K : ℝ) ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 /
              ((s₁ : ℝ) * (s₂ : ℝ) * (d'.totient : ℝ)) := by ring
    calc (1 : ℝ) / (d.totient : ℝ) * (cell.card : ℝ)
        ≤ (1 : ℝ) / (d.totient : ℝ) *
            (85 * ε * (K : ℝ) ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 /
              ((s₁ : ℝ) * (s₂ : ℝ) * (d'.totient : ℝ))) :=
          mul_le_mul_of_nonneg_left hcell_tot (by positivity)
      _ = 85 * ε * (K : ℝ) ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 /
            ((s₁ : ℝ) * (s₂ : ℝ) * (g.totient : ℝ) * ((d'.totient : ℝ) ^ 2)) := by
          rw [hdtot, Nat.cast_mul]; ring
  · rw [if_neg hgs₁]
    have hempty : cell = ∅ := by
      ext ⟨q₁, q₂⟩
      simp only [cell, mem_filter, mem_product, mem_Ioc, notMem_empty, iff_false, not_and]
      intro ⟨⟨⟨hxq₁, _⟩, hq₁_pr⟩, _⟩ hlt _ hdvd
      have hgs₂q₂ : g ∣ s₂ * q₂ := dvd_mul_of_dvd_left hgs₂ q₂
      have hg_sub : g ∣ s₂ * q₂ - s₁ * q₁ := hgd.trans hdvd
      have hgs₁q₁ : g ∣ s₁ * q₁ := by
        have : s₁ * q₁ + (s₂ * q₂ - s₁ * q₁) = s₂ * q₂ := by omega
        exact (Nat.dvd_add_left hg_sub).mp (this.symm ▸ hgs₂q₂)
      have hcop_gq₁ : Nat.Coprime g q₁ := by
        have hg_lt : g < q₁ := lt_of_le_of_lt ((Nat.le_of_dvd hd_pos hgd).trans hd_le) (lt_trans hP₀x hxq₁)
        exact (hq₁_pr.coprime_iff_not_dvd.mpr (fun h => by have := Nat.le_of_dvd hg_pos h; omega)).symm
      exact hgs₁ (hcop_gq₁.dvd_of_dvd_mul_right hgs₁q₁)
    rw [hempty, card_empty, Nat.cast_zero, mul_zero]

private lemma close_pairs_main_bound (K z₁ : ℕ) (hK : 1000 ≤ K) (_hKz : K ≤ z₁)
    (ε : ℝ) (hε : 0 < ε) :
    let P₀ := (z₁.primesLE).prod id
    ∀ᶠ x : ℕ in atTop,
      let S_main := (Ico 1 K).biUnion fun s =>
        ((Ioc x (K * x / s)).filter Nat.Prime).image (fun q => s * q)
      ∑ p ∈ S_main.offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < ε * ((K * x : ℕ) : ℝ)),
          ∑ d ∈ P₀.divisors.filter (· ∣ (p.2 - p.1)), (1 : ℝ) / (d.totient : ℝ) ≤
        5440 * ε * ((K : ℝ) * Real.log (K : ℝ)) ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 := by
  intro P₀
  have hP₀_sq : Squarefree P₀ := squarefree_prod_primes z₁.primesLE (fun p hp => Nat.prime_of_mem_primesLE hp)
  have hP₀_pos : 1 ≤ P₀ := Nat.pos_of_ne_zero hP₀_sq.ne_zero
  -- Eventual x requirements for Selberg AP sieve with z = ⌊x^(1/3)⌋₊
  have hlog_cube : ∀ᶠ x : ℕ in atTop,
      P₀ < x ∧ K < x ∧ 2 * P₀ ≤ Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) ∧
      (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) / P₀ : ℕ) : ℝ) ∧
      2 ≤ ε * (x : ℝ) ∧
      ((Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) + (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ^ 2) ≤
        ε * (x : ℝ) / ((P₀ : ℝ) * Real.log (x : ℝ)) := by
    have h1 : ∀ᶠ x : ℕ in atTop, P₀ < x := eventually_gt_atTop P₀
    have h2 : ∀ᶠ x : ℕ in atTop, K < x := eventually_gt_atTop K
    have h3 : ∀ᶠ x : ℕ in atTop, 2 ≤ ε * (x : ℝ) := by
      filter_upwards [eventually_ge_atTop (Nat.ceil (2 / ε) + 1)] with x hx
      have : 2 / ε ≤ (x : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil (2 / ε) ≤ x by omega))
      exact (div_le_iff₀ hε).mp this |> fun h => by linarith
    -- For x^(1/3) ≥ 4 * P₀ * x^(1/4), i.e., x^(1/12) ≥ 4 * P₀:
    have h4 : ∀ᶠ x : ℕ in atTop,
        2 * P₀ ≤ Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) ∧
        (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) / P₀ : ℕ) : ℝ) := by
      have htend : Tendsto (fun x : ℕ => (x : ℝ) ^ ((1 : ℝ) / 12)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 12)).comp tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 16, htend.eventually_ge_atTop (4 * (P₀ : ℝ))] with x hx16 h12
      have hxR : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx16
      have hpow_eq : (x : ℝ) ^ ((1 : ℝ) / 3) = (x : ℝ) ^ ((1 : ℝ) / 4) * (x : ℝ) ^ ((1 : ℝ) / 12) := by
        rw [← Real.rpow_add (by linarith)]; congr 1; norm_num
      have hx14_ge2 : (2 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 4) := by
        have h1 : (16 : ℝ) ^ ((1 : ℝ) / 4) ≤ (x : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (by positivity) hxR (by norm_num : (0 : ℝ) ≤ 1 / 4)
        have h2 : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
          rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have hz_ge : 4 * (P₀ : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 4) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) := by
        rw [hpow_eq]; nlinarith
      have hfloor_ge : 2 * (P₀ : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 4) ≤ (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) := by
        have hlt := Nat.lt_floor_add_one ((x : ℝ) ^ ((1 : ℝ) / 3))
        have hP1 : (1 : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hP₀_pos
        nlinarith
      have h2P : 2 * P₀ ≤ Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) := by
        have : (2 * P₀ : ℝ) ≤ (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) := by nlinarith
        exact_mod_cast this
      refine ⟨h2P, ?_⟩
      have hdiv_ge : (x : ℝ) ^ ((1 : ℝ) / 4) ≤ ((Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) / P₀ : ℕ) : ℝ) := by
        have h1 : (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) / (P₀ : ℝ) - 1 ≤
            ((Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) / P₀ : ℕ) : ℝ) := by
          have hlt : Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) <
              (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) / P₀ + 1) * P₀ := by
            have := Nat.div_add_mod (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3))) P₀
            have := Nat.mod_lt (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3))) (show 0 < P₀ by omega)
            nlinarith
          have hltR : (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) <
              (((Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) / P₀ : ℕ) : ℝ) + 1) * (P₀ : ℝ) := by exact_mod_cast hlt
          rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
          linarith
        have h2 : 2 * (x : ℝ) ^ ((1 : ℝ) / 4) ≤ (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) / (P₀ : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; linarith
        linarith
      calc (1 / 4 : ℝ) * Real.log (x : ℝ)
          = Real.log ((x : ℝ) ^ ((1 : ℝ) / 4)) := (Real.log_rpow (by linarith) _).symm
        _ ≤ Real.log ((Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) / P₀ : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) hdiv_ge
    -- Error bound: z + z^2 ≤ 2 * x^(2/3) ≤ ε * x / (P₀ * log x)
    have h5 : ∀ᶠ x : ℕ in atTop,
        ((Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) + (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ^ 2) ≤
          ε * (x : ℝ) / ((P₀ : ℝ) * Real.log (x : ℝ)) := by
      have hlo := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 3 by norm_num)).tendsto_div_nhds_zero
      have hlim := (hlo.comp tendsto_natCast_atTop_atTop)
      have hev := (tendsto_order.mp hlim).2 (ε / (2 * (P₀ : ℝ))) (by positivity)
      filter_upwards [eventually_ge_atTop 16, hev] with x hx16 hlt
      have hxR : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx16
      have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
      have hz_le : (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) :=
        Nat.floor_le (by positivity)
      have hx13_ge1 : (1 : ℝ) ≤ (x : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have hsum_le : (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) +
          (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ^ 2 ≤ 2 * (x : ℝ) ^ ((2 : ℝ) / 3) := by
        have hsq : ((x : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 = (x : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [sq, ← Real.rpow_add (by linarith)]; congr 1; norm_num
        have hle1 : (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ≤ (x : ℝ) ^ ((2 : ℝ) / 3) := by
          calc _ ≤ (x : ℝ) ^ ((1 : ℝ) / 3) := hz_le
            _ ≤ (x : ℝ) ^ ((1 : ℝ) / 3) * (x : ℝ) ^ ((1 : ℝ) / 3) := le_mul_of_one_le_right (by positivity) hx13_ge1
            _ = (x : ℝ) ^ ((2 : ℝ) / 3) := by rw [← sq, hsq]
        have hle2 : (Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3)) : ℝ) ^ 2 ≤ (x : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [← hsq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hz_le 2
        linarith
      have hmul : (x : ℝ) ^ ((2 : ℝ) / 3) * (x : ℝ) ^ ((1 : ℝ) / 3) = (x : ℝ) := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have hdiv : 2 * (x : ℝ) ^ ((2 : ℝ) / 3) ≤ ε * (x : ℝ) / ((P₀ : ℝ) * Real.log (x : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hlt' : Real.log (x : ℝ) * (2 * (P₀ : ℝ)) < ε * (x : ℝ) ^ ((1 : ℝ) / 3) := by
          dsimp only [Function.comp_apply] at hlt
          rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
          linarith
        calc 2 * (x : ℝ) ^ ((2 : ℝ) / 3) * ((P₀ : ℝ) * Real.log (x : ℝ))
            = (x : ℝ) ^ ((2 : ℝ) / 3) * (Real.log (x : ℝ) * (2 * (P₀ : ℝ))) := by ring
          _ ≤ (x : ℝ) ^ ((2 : ℝ) / 3) * (ε * (x : ℝ) ^ ((1 : ℝ) / 3)) :=
              mul_le_mul_of_nonneg_left hlt'.le (by positivity)
          _ = ε * ((x : ℝ) ^ ((2 : ℝ) / 3) * (x : ℝ) ^ ((1 : ℝ) / 3)) := by ring
          _ = ε * (x : ℝ) := by rw [hmul]
      exact hsum_le.trans hdiv
    filter_upwards [h1, h2, h3, h4, h5] with x hx1 hx2 hx3 hx4 hx5
    exact ⟨hx1, hx2, hx4.1, hx4.2, hx3, hx5⟩
  filter_upwards [hlog_cube, eventually_ge_atTop 16] with x hx hx16
  obtain ⟨hP₀x, hKx, hz2P₀, hlogz, hεx, hz_err⟩ := hx
  let z := Nat.floor ((x : ℝ) ^ ((1 : ℝ) / 3))
  intro S_main
  let Pairs := S_main.offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < ε * ((K * x : ℕ) : ℝ))
  -- Swap sum over p ∈ Pairs and d ∈ P₀.divisors
  have hswap :
      ∑ p ∈ Pairs, ∑ d ∈ P₀.divisors.filter (· ∣ (p.2 - p.1)), (1 : ℝ) / (d.totient : ℝ) =
        ∑ d ∈ P₀.divisors, (1 : ℝ) / (d.totient : ℝ) *
          ((Pairs.filter (fun p => d ∣ (p.2 - p.1))).card : ℝ) := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  change ∑ p ∈ Pairs, ∑ d ∈ P₀.divisors.filter (· ∣ (p.2 - p.1)), (1 : ℝ) / (d.totient : ℝ) ≤ _
  rw [hswap]
  -- Bound for each d ∈ P₀.divisors by decomposing over (s₁, s₂) ∈ Ico 1 K ×ˢ Ico 1 K
  have hd_bound : ∀ d ∈ P₀.divisors,
      (1 : ℝ) / (d.totient : ℝ) * ((Pairs.filter (fun p => d ∣ (p.2 - p.1))).card : ℝ) ≤
        ∑ s₁ ∈ Ico 1 K, ∑ s₂ ∈ Ico 1 K,
          if Nat.gcd s₂ d ∣ s₁ then
            85 * ε * (K : ℝ) ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 /
              ((s₁ : ℝ) * (s₂ : ℝ) * ((Nat.gcd s₂ d).totient : ℝ) * (((d / Nat.gcd s₂ d).totient : ℝ) ^ 2))
          else 0 := by
    intro d hd
    have hdsq : Squarefree d := hP₀_sq.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
    have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hdsq.ne_zero
    have hd_le : d ≤ P₀ := Nat.le_of_dvd hP₀_pos (Nat.mem_divisors.mp hd).1
    let cell (s₁ s₂ : ℕ) : Finset (ℕ × ℕ) :=
      (((Ioc x (K * x / s₁)).filter Nat.Prime) ×ˢ ((Ioc x (K * x / s₂)).filter Nat.Prime)).filter
        (fun qq => s₁ * qq.1 < s₂ * qq.2 ∧ ((s₂ * qq.2 : ℕ) : ℝ) - (s₁ * qq.1 : ℕ) < ε * ((K * x : ℕ) : ℝ) ∧
          d ∣ (s₂ * qq.2 - s₁ * qq.1))
    have hsub_P : Pairs.filter (fun p => d ∣ (p.2 - p.1)) ⊆
        (Ico 1 K ×ˢ Ico 1 K).biUnion fun ss =>
          (cell ss.1 ss.2).image (fun qq => (ss.1 * qq.1, ss.2 * qq.2)) := by
      intro ⟨a₁, a₂⟩ hp
      simp only [Pairs, mem_filter, mem_offDiag, S_main, mem_biUnion, mem_image] at hp
      obtain ⟨⟨⟨⟨s₁, hs₁, q₁, hq₁, rfl⟩, ⟨s₂, hs₂, q₂, hq₂, rfl⟩, _⟩, hlt, hclose⟩, hdvd⟩ := hp
      simp only [mem_biUnion, mem_product, mem_image, cell, mem_filter]
      exact ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, (q₁, q₂), ⟨⟨hq₁, hq₂⟩, hlt, hclose, hdvd⟩, rfl⟩
    have hcard_le : ((Pairs.filter (fun p => d ∣ (p.2 - p.1))).card : ℝ) ≤
        ∑ s₁ ∈ Ico 1 K, ∑ s₂ ∈ Ico 1 K, ((cell s₁ s₂).card : ℝ) := by
      have h1 : (Pairs.filter (fun p => d ∣ (p.2 - p.1))).card ≤
          ∑ ss ∈ Ico 1 K ×ˢ Ico 1 K, ((cell ss.1 ss.2).image (fun qq => (ss.1 * qq.1, ss.2 * qq.2))).card :=
        (card_le_card hsub_P).trans card_biUnion_le
      have h2 : ∑ ss ∈ Ico 1 K ×ˢ Ico 1 K, ((cell ss.1 ss.2).image (fun qq => (ss.1 * qq.1, ss.2 * qq.2))).card ≤
          ∑ ss ∈ Ico 1 K ×ˢ Ico 1 K, (cell ss.1 ss.2).card :=
        sum_le_sum fun ss _ => card_image_le
      have h3 := h1.trans h2
      rw [sum_product] at h3
      exact_mod_cast h3
    refine (mul_le_mul_of_nonneg_left hcard_le (by positivity)).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun s₁ hs₁ => ?_
    rw [mul_sum]
    refine sum_le_sum fun s₂ hs₂ => ?_
    have hs₁1 : 1 ≤ s₁ := (mem_Ico.mp hs₁).1
    have hs₁K : s₁ < K := (mem_Ico.mp hs₁).2
    have hs₂1 : 1 ≤ s₂ := (mem_Ico.mp hs₂).1
    have hs₂K : s₂ < K := (mem_Ico.mp hs₂).2
    exact close_pairs_cell_bound K P₀ x z d s₁ s₂ ε hε hx16 hP₀_pos hP₀x hdsq hd_pos hd_le
      hs₁1 hs₁K hs₂1 hs₂K hz2P₀ hlogz hεx hz_err
  -- Sum hd_bound over d ∈ P₀.divisors and reindex by (g, d', t₁, t₂)
  refine (sum_le_sum hd_bound).trans ?_
  have hsum := sum_close_pairs_triples_le K P₀ hK hP₀_sq
    (85 * ε * (K : ℝ) ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2) (by positivity)
  refine hsum.trans (le_of_eq ?_)
  ring

private lemma primorial_erase_ge (K : ℕ) (hK : 1 ≤ K) :
    ∀ᶠ x : ℕ in atTop, ∀ B : ℕ, B ≤ x →
      K * x ≤ ((x.primesLE).erase B).prod id := by
  have hlim1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 4 by norm_num)).tendsto_div_nhds_zero
  have hlim2 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)).tendsto_div_nhds_zero
  have hev1 := (tendsto_order.mp (hlim1.comp tendsto_natCast_atTop_atTop)).2 (1 / 10 : ℝ) (by norm_num)
  have hev2 := (tendsto_order.mp (hlim2.comp tendsto_natCast_atTop_atTop)).2 (1 / 10 : ℝ) (by norm_num)
  filter_upwards [eventually_ge_atTop (max 100 (4 * K + 10)), hev1, hev2] with x hx h1 h2 B hBx
  have hx100 : 100 ≤ x := le_trans (le_max_left _ _) hx
  have hxK : 4 * K + 10 ≤ x := le_trans (le_max_right _ _) hx
  have hxR : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx100
  have hlog2 : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have htheta := Chebyshev.theta_ge x
  have hsqrt_log : 2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) ≤ (1 / 5 : ℝ) * (x : ℝ) := by
    have hlt : Real.log (x : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 2) < 1 / 10 := h2
    rw [div_lt_iff₀ (by positivity)] at hlt
    rw [Real.sqrt_eq_rpow]
    have hmul : (x : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((1 : ℝ) / 2) = (x : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    nlinarith [Real.rpow_pos_of_pos (by linarith : (0 : ℝ) < x) ((1 : ℝ) / 2)]
  have hlogx1 : Real.log ((x : ℝ) + 1) ≤ (1 / 10 : ℝ) * (x : ℝ) := by
    have hlt : Real.log (x : ℝ) / (x : ℝ) ^ ((1 : ℝ) / 2) < 1 / 10 := h2
    rw [div_lt_iff₀ (by positivity)] at hlt
    have hsqx : (x : ℝ) ^ ((1 : ℝ) / 2) ≤ (x : ℝ) / 10 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by linarith)]; nlinarith
    have h2x : Real.log ((x : ℝ) + 1) ≤ Real.log (2 * (x : ℝ)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h2x
    have := Real.log_two_lt_d9
    linarith
  have hlogx : Real.log (x : ℝ) ≤ (1 / 10 : ℝ) * (x : ℝ) :=
    (Real.log_le_log (by linarith) (by linarith : (x : ℝ) ≤ (x : ℝ) + 1)).trans hlogx1
  have hlogKx : Real.log ((K * x : ℕ) : ℝ) ≤ (1 / 4 : ℝ) * (x : ℝ) := by
    have hK_le : (K : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show K ≤ x by omega)
    have h1 : ((K * x : ℕ) : ℝ) ≤ (x : ℝ) ^ (2 : ℕ) := by push_cast; nlinarith
    have h2 : Real.log ((K * x : ℕ) : ℝ) ≤ Real.log ((x : ℝ) ^ (2 : ℕ)) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 : ((2 : ℕ) : ℝ) * Real.log (x : ℝ) = 2 * Real.log (x : ℝ) := by norm_num
    linarith
  have hP_pos : 0 < ((x.primesLE).erase B).prod id :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primesLE (mem_of_mem_erase hp)).pos
  have hlog_all : ∑ p ∈ x.primesLE, Real.log (p : ℝ) = Real.log (((x.primesLE).prod id : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    simp only [id_eq]
    exact (Real.log_prod fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE hp).ne_zero).symm
  have hlogP : Chebyshev.theta (x : ℝ) - Real.log (x : ℝ) ≤
      Real.log ((((x.primesLE).erase B).prod id : ℕ) : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    by_cases hB : B ∈ x.primesLE
    · have hprod : (x.primesLE).prod id = B * ((x.primesLE).erase B).prod id :=
        (mul_prod_erase x.primesLE id hB).symm
      have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hB).pos
      rw [hlog_all, hprod, Nat.cast_mul, Real.log_mul hBpos.ne' (Nat.cast_pos.mpr hP_pos).ne']
      have hlogB : Real.log (B : ℝ) ≤ Real.log (x : ℝ) := Real.log_le_log hBpos (by exact_mod_cast hBx)
      linarith
    · rw [erase_eq_of_notMem hB, hlog_all]
      have hlogx_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
      linarith
  have hlog_cmp : Real.log ((K * x : ℕ) : ℝ) ≤ Real.log ((((x.primesLE).erase B).prod id : ℕ) : ℝ) := by
    nlinarith only [htheta, hlog2, hsqrt_log, hlogx1, hlogx, hlogKx, hlogP, hxR]
  have hreal_le : ((K * x : ℕ) : ℝ) ≤ ((((x.primesLE).erase B).prod id : ℕ) : ℝ) :=
    (Real.log_le_log_iff (by positivity) (Nat.cast_pos.mpr hP_pos)).mp hlog_cmp
  exact_mod_cast hreal_le

private lemma card_S_main_bounds (K x : ℕ) (hK1000 : 1000 ≤ K) (hx100 : 100 ≤ x) (hK4x : K ^ 4 ≤ x) :
    let S_main := (Ico 1 K).biUnion fun s =>
      ((Ioc x (K * x / s)).filter Nat.Prime).image (fun q => s * q)
    (1 / 16 : ℝ) * (K : ℝ) * Real.log (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) ≤ (S_main.card : ℝ) ∧
    (S_main.card : ℝ) ≤ 10 * (K : ℝ) * Real.log (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) := by
  intro S_main
  have hKx : K ≤ x := le_trans (Nat.le_self_pow (by norm_num : 4 ≠ 0) K) hK4x
  have hSmain_card : S_main.card = ∑ s ∈ Ico 1 K, ((Ioc x (K * x / s)).filter Nat.Prime).card := by
    have hdisj : Set.PairwiseDisjoint (Ico 1 K : Set ℕ)
        (fun s => ((Ioc x (K * x / s)).filter Nat.Prime).image (fun q => s * q)) := by
      intro s₁ hs₁ s₂ hs₂ hne
      change Disjoint _ _
      rw [disjoint_left]
      intro a h1 h2
      simp only [mem_image, mem_filter, mem_Ioc] at h1 h2
      obtain ⟨q₁, ⟨⟨hxq1, _⟩, hq1pr⟩, rfl⟩ := h1
      obtain ⟨q₂, ⟨⟨hxq2, _⟩, hq2pr⟩, heq⟩ := h2
      have hs₂K : s₂ < K := (mem_Ico.mp hs₂).2
      have hq1_dvd : q₁ ∣ s₂ * q₂ := ⟨s₁, by rw [heq, mul_comm]⟩
      rcases hq1pr.dvd_mul.mp hq1_dvd with hd | hd
      · have hs₂1 : 1 ≤ s₂ := (mem_Ico.mp hs₂).1
        have := Nat.le_of_dvd hs₂1 hd
        omega
      · have hqq : q₁ = q₂ := (Nat.prime_dvd_prime_iff_eq hq1pr hq2pr).mp hd
        subst hqq
        exact hne (Nat.eq_of_mul_eq_mul_right hq1pr.pos heq.symm)
    rw [card_biUnion hdisj]
    refine sum_congr rfl fun s hs => ?_
    have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
    exact card_image_of_injective _ fun q₁ q₂ h => Nat.eq_of_mul_eq_mul_left hs1 h
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  refine ⟨?_, ?_⟩
  · rw [hSmain_card, Nat.cast_sum]
    have hsub24 : Icc 1 (K / 24) ⊆ Ico 1 K := fun s hs => by
      simp only [mem_Icc, mem_Ico] at hs ⊢; omega
    have h1 : ∑ s ∈ Icc 1 (K / 24), ((((Ioc x (K * x / s)).filter Nat.Prime).card : ℝ)) ≤
        ∑ s ∈ Ico 1 K, ((((Ioc x (K * x / s)).filter Nat.Prime).card : ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hsub24 fun _ _ _ => Nat.cast_nonneg _
    have hterm : ∀ s ∈ Icc 1 (K / 24),
        (1 / 8 : ℝ) * ((K : ℝ) / (s : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) ≤
          ((((Ioc x (K * x / s)).filter Nat.Prime).card : ℝ)) := by
      intro s hs
      have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
      have hs24 : s ≤ K / 24 := (mem_Icc.mp hs).2
      have h24s : 24 * s ≤ K := by omega
      have h24x : 24 * x ≤ K * x / s := (Nat.le_div_iff_mul_le hs1).mpr (by
        calc 24 * x * s = (24 * s) * x := by ring
          _ ≤ K * x := Nat.mul_le_mul_right x h24s)
      have hcard_diff : (K * x / s).primesLE.card - x.primesLE.card ≤
          ((Ioc x (K * x / s)).filter Nat.Prime).card := by
        have hsub : (K * x / s).primesLE \ x.primesLE ⊆ (Ioc x (K * x / s)).filter Nat.Prime := by
          intro p hp
          rw [Finset.mem_sdiff] at hp
          have h1 := Nat.mem_primesLE.mp hp.1
          have hgt : x < p := by
            by_contra hle; push Not at hle
            exact hp.2 (Nat.mem_primesLE.mpr ⟨hle, h1.2⟩)
          exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt, h1.1⟩, h1.2⟩
        have h2 : (K * x / s).primesLE.card - x.primesLE.card ≤ ((K * x / s).primesLE \ x.primesLE).card :=
          le_card_sdiff _ _
        exact h2.trans (card_le_card hsub)
      have hpi_hi := pi_upper x (by omega)
      have hpi_lo := pi_lower (K * x / s) (by omega)
      have hlog_div : Real.log ((K * x / s : ℕ) : ℝ) ≤ (5 / 4 : ℝ) * Real.log (x : ℝ) := by
        have hle1 : ((K * x / s : ℕ) : ℝ) ≤ (K : ℝ) * (x : ℝ) := by
          exact_mod_cast Nat.div_le_self (K * x) s
        have hlogK_le : Real.log (K : ℝ) ≤ (1 / 4 : ℝ) * Real.log (x : ℝ) := by
          have h4 : (K : ℝ) ^ (4 : ℕ) ≤ (x : ℝ) := by exact_mod_cast hK4x
          have hlg := Real.log_le_log (by positivity) h4
          rw [Real.log_pow] at hlg; push_cast at hlg; linarith
        calc Real.log ((K * x / s : ℕ) : ℝ)
            ≤ Real.log ((K : ℝ) * (x : ℝ)) := Real.log_le_log (by exact_mod_cast (show 0 < K * x / s by omega)) hle1
          _ = Real.log (K : ℝ) + Real.log (x : ℝ) := Real.log_mul (by positivity) (by positivity)
          _ ≤ (5 / 4 : ℝ) * Real.log (x : ℝ) := by linarith
      have hdiv_ge : (K : ℝ) * (x : ℝ) / (s : ℝ) - 1 ≤ ((K * x / s : ℕ) : ℝ) := by
        have hlt : K * x < (K * x / s + 1) * s := by
          have hdm := Nat.div_add_mod (K * x) s
          have hml := Nat.mod_lt (K * x) hs1
          nlinarith only [hdm, hml]
        have hltR : (K : ℝ) * (x : ℝ) < (((K * x / s : ℕ) : ℝ) + 1) * (s : ℝ) := by exact_mod_cast hlt
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        linarith
      have hKx_s_ge : (24 : ℝ) * (x : ℝ) ≤ (K : ℝ) * (x : ℝ) / (s : ℝ) := by
        rw [le_div_iff₀ (by positivity)]
        have h24R : (24 : ℝ) * (s : ℝ) ≤ (K : ℝ) := by exact_mod_cast h24s
        have hxnn : (0 : ℝ) ≤ (x : ℝ) := by positivity
        nlinarith only [h24R, hxnn]
      have hdiv_ge2 : (11 / 12 : ℝ) * ((K : ℝ) * (x : ℝ) / (s : ℝ)) ≤ ((K * x / s : ℕ) : ℝ) := by
        have hxR : (100 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx100
        linarith only [hdiv_ge, hKx_s_ge, hxR]
      have hlo2 : (1 / 3 : ℝ) * ((K : ℝ) / (s : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) ≤
          ((K * x / s).primesLE.card : ℝ) := by
        have hlog_pos2 : 0 < Real.log ((K * x / s : ℕ) : ℝ) :=
          Real.log_pos (by exact_mod_cast (show 1 < K * x / s by omega))
        calc (1 / 3 : ℝ) * ((K : ℝ) / (s : ℝ)) * ((x : ℝ) / Real.log (x : ℝ))
            ≤ (1 / 2 : ℝ) * ((11 / 12 : ℝ) * ((K : ℝ) * (x : ℝ) / (s : ℝ))) / ((5 / 4 : ℝ) * Real.log (x : ℝ)) := by
              have : (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) * (11 / 12) / (5 / 4) := by norm_num
              have hnn : 0 ≤ (K : ℝ) * (x : ℝ) / ((s : ℝ) * Real.log (x : ℝ)) := by positivity
              have e1 : (1 / 3 : ℝ) * ((K : ℝ) / (s : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) =
                  (1 / 3 : ℝ) * ((K : ℝ) * (x : ℝ) / ((s : ℝ) * Real.log (x : ℝ))) := by ring
              have e2 : (1 / 2 : ℝ) * ((11 / 12 : ℝ) * ((K : ℝ) * (x : ℝ) / (s : ℝ))) / ((5 / 4 : ℝ) * Real.log (x : ℝ)) =
                  ((1 / 2 : ℝ) * (11 / 12) / (5 / 4)) * ((K : ℝ) * (x : ℝ) / ((s : ℝ) * Real.log (x : ℝ))) := by ring
              rw [e1, e2]; exact mul_le_mul_of_nonneg_right this hnn
          _ ≤ (1 / 2 : ℝ) * ((K * x / s : ℕ) : ℝ) / Real.log ((K * x / s : ℕ) : ℝ) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdiv_ge2 (by norm_num)) hlog_pos2 hlog_div
          _ ≤ ((K * x / s).primesLE.card : ℝ) := hpi_lo
      have hdiffR : ((K * x / s).primesLE.card : ℝ) - (x.primesLE.card : ℝ) ≤
          ((((Ioc x (K * x / s)).filter Nat.Prime).card : ℝ)) := by
        have hsub_le : x.primesLE.card ≤ (K * x / s).primesLE.card :=
          card_le_card fun p hp => Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans (by omega),
            Nat.prime_of_mem_primesLE hp⟩
        have hcast : (((K * x / s).primesLE.card - x.primesLE.card : ℕ) : ℝ) =
            ((K * x / s).primesLE.card : ℝ) - (x.primesLE.card : ℝ) := Nat.cast_sub hsub_le
        exact hcast ▸ Nat.cast_le.mpr hcard_diff
      have hK_div_s : (24 : ℝ) ≤ (K : ℝ) / (s : ℝ) := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast h24s
      have hxlog_nn : 0 ≤ (x : ℝ) / Real.log (x : ℝ) := by positivity
      have hcomb : (1 / 8 : ℝ) * ((K : ℝ) / (s : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) ≤
          (1 / 3 : ℝ) * ((K : ℝ) / (s : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) - 5 * (x : ℝ) / Real.log (x : ℝ) := by
        have hrew : (5 : ℝ) * (x : ℝ) / Real.log (x : ℝ) = 5 * ((x : ℝ) / Real.log (x : ℝ)) := by ring
        rw [hrew]
        nlinarith only [hK_div_s, hxlog_nn]
      linarith only [hlo2, hpi_hi, hdiffR, hcomb]
    have hsum_lo : (1 / 16 : ℝ) * (K : ℝ) * Real.log (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) ≤
        ∑ s ∈ Icc 1 (K / 24), (1 / 8 : ℝ) * ((K : ℝ) / (s : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) := by
      have hpull : ∑ s ∈ Icc 1 (K / 24), (1 / 8 : ℝ) * ((K : ℝ) / (s : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) =
          ((1 / 8 : ℝ) * (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ))) * ∑ s ∈ Icc 1 (K / 24), (1 : ℝ) / (s : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl fun s _ => by ring
      rw [hpull]
      have hK24 : 1 ≤ K / 24 := by omega
      have hlog_half : (1 / 2 : ℝ) * Real.log (K : ℝ) ≤ Real.log ((K / 24 : ℕ) : ℝ) := by
        have hsq : (K : ℝ) ≤ ((K / 24 : ℕ) : ℝ) ^ (2 : ℕ) := by
          have h24 : 24 * (K / 24) + 24 ≥ K := by omega
          have h41 : (K / 24 : ℕ) ≥ 41 := by omega
          have hnat : K ≤ (K / 24) ^ 2 := by nlinarith only [h24, h41]
          exact_mod_cast hnat
        have hlg := Real.log_le_log (by positivity) hsq
        rw [Real.log_pow] at hlg; push_cast at hlg; linarith
      have hharm := hlog_half.trans (log_le_sum_inv (K / 24) hK24)
      have hnn : 0 ≤ (1 / 8 : ℝ) * (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) := by positivity
      calc (1 / 16 : ℝ) * (K : ℝ) * Real.log (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ))
          = ((1 / 8 : ℝ) * (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ))) * ((1 / 2 : ℝ) * Real.log (K : ℝ)) := by ring
        _ ≤ ((1 / 8 : ℝ) * (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ))) * ∑ s ∈ Icc 1 (K / 24), (1 : ℝ) / (s : ℝ) :=
            mul_le_mul_of_nonneg_left hharm hnn
    exact hsum_lo.trans ((sum_le_sum hterm).trans h1)
  · rw [hSmain_card, Nat.cast_sum]
    have hterm : ∀ s ∈ Ico 1 K,
        ((((Ioc x (K * x / s)).filter Nat.Prime).card : ℝ)) ≤
          5 * (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) * ((1 : ℝ) / (s : ℝ)) := by
      intro s hs
      have hs1 : 1 ≤ s := (mem_Ico.mp hs).1
      by_cases hle : K * x / s ≤ x
      · have hempty : (Ioc x (K * x / s)).filter Nat.Prime = ∅ := by
          ext q; simp only [mem_filter, mem_Ioc, notMem_empty, iff_false]; omega
        rw [hempty, card_empty, Nat.cast_zero]; positivity
      · push Not at hle
        have hsub_pr : (Ioc x (K * x / s)).filter Nat.Prime ⊆ (K * x / s).primesLE := fun q hq =>
          Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp (mem_filter.mp hq).1).2, (mem_filter.mp hq).2⟩
        have h1 := (Nat.cast_le.mpr (card_le_card hsub_pr)).trans (pi_upper (K * x / s) (by omega))
        have hlog_le : Real.log (x : ℝ) ≤ Real.log ((K * x / s : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hle.le)
        have hdiv_le : ((K * x / s : ℕ) : ℝ) ≤ (K : ℝ) * (x : ℝ) / (s : ℝ) := by
          rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self (K * x) s
        calc ((((Ioc x (K * x / s)).filter Nat.Prime).card : ℝ))
            ≤ 5 * ((K * x / s : ℕ) : ℝ) / Real.log ((K * x / s : ℕ) : ℝ) := h1
          _ ≤ 5 * ((K : ℝ) * (x : ℝ) / (s : ℝ)) / Real.log (x : ℝ) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hdiv_le (by norm_num)) hlogx_pos hlog_le
          _ = 5 * (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) * ((1 : ℝ) / (s : ℝ)) := by ring
    have hlogK_ge1 : (1 : ℝ) ≤ Real.log (K : ℝ) := by
      have h1 : Real.exp 1 ≤ (K : ℝ) := by
        have := Real.exp_one_lt_d9
        have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 3 ≤ K by omega)
        linarith
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (K : ℝ) := Real.log_le_log (Real.exp_pos 1) h1
    have hharm : ∑ s ∈ Ico 1 K, (1 : ℝ) / (s : ℝ) ≤ 2 * Real.log (K : ℝ) := by
      have hsub : Ico 1 K ⊆ Icc 1 K := fun s hs => by simp only [mem_Ico, mem_Icc] at hs ⊢; omega
      have h1 : ∑ s ∈ Ico 1 K, (1 : ℝ) / (s : ℝ) ≤ ∑ s ∈ Icc 1 K, (1 : ℝ) / (s : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      linarith [sum_inv_le_one_add_log K (by omega)]
    calc ∑ s ∈ Ico 1 K, ((((Ioc x (K * x / s)).filter Nat.Prime).card : ℝ))
        ≤ ∑ s ∈ Ico 1 K, 5 * (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) * ((1 : ℝ) / (s : ℝ)) :=
          sum_le_sum hterm
      _ = 5 * (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) * ∑ s ∈ Ico 1 K, (1 : ℝ) / (s : ℝ) :=
          (mul_sum _ _ _).symm
      _ ≤ 5 * (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) * (2 * Real.log (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ = 10 * (K : ℝ) * Real.log (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) := by ring

private lemma close_pairs_avg_bound (K z₁ x : ℕ) (A η : ℝ) (S₁ S_main : Finset ℕ)
    (hK : 1000 ≤ K) (hx : 100 ≤ x) (_hA : 2 ≤ A) (hη : 0 < η)
    (hSmain_sub : S_main ⊆ S₁)
    (hS1_hi : (S₁.card : ℝ) ≤ 11 * (K : ℝ) * Real.log (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)))
    (hα_hi' : ((((z₁.primesLE).prod id).totient : ℝ) / (((z₁.primesLE).prod id : ℕ) : ℝ)) *
        (K : ℝ) * Real.log (K : ℝ) ≤ 4 * A)
    (hmain_η : ∑ p ∈ S_main.offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < η * ((K * x : ℕ) : ℝ)),
        ∑ d ∈ ((z₁.primesLE).prod id).divisors.filter (· ∣ (p.2 - p.1)), (1 : ℝ) / (d.totient : ℝ) ≤
      5440 * η * ((K : ℝ) * Real.log (K : ℝ)) ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2)
    (herr_η : ((S₁ \ S_main).card : ℝ) ≤
      10 * η * ((K : ℝ) * Real.log (K : ℝ)) ^ 2 /
          (22 * (((z₁.primesLE).prod id : ℕ) : ℝ) * (K : ℝ) * Real.log (K : ℝ)) *
        ((x : ℝ) / Real.log (x : ℝ))) :
    let P₀ : ℕ := (z₁.primesLE).prod id
    let y : ℕ := K * x
    let Tr (r : ℕ) : Finset ℕ := S₁.filter (fun a => Nat.Coprime (r + a) P₀)
    ∑ r ∈ range P₀,
        ((((Tr r).offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < η * (y : ℝ))).card : ℝ)) ≤
      (P₀ : ℝ) * (87200 * A ^ 2 * η * ((x : ℝ) / Real.log (x : ℝ)) ^ 2) := by
  intro P₀ y Tr
  have hP₀_sq : Squarefree P₀ :=
    squarefree_prod_primes z₁.primesLE (fun p hp => Nat.prime_of_mem_primesLE hp)
  have hP₀_pos : 1 ≤ P₀ := Nat.pos_of_ne_zero hP₀_sq.ne_zero
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  let α : ℝ := (P₀.totient : ℝ) / (P₀ : ℝ)
  let Q := S₁.offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < η * (y : ℝ))
  have hswap : ∑ r ∈ range P₀,
      ((((Tr r).offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < η * (y : ℝ))).card : ℝ)) =
      ∑ p ∈ Q, (((range P₀).filter (fun r => Nat.Coprime (r + p.1) P₀ ∧ Nat.Coprime (r + p.2) P₀)).card : ℝ) := by
    suffices hnat : ∑ r ∈ range P₀,
        ((Tr r).offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < η * (y : ℝ))).card =
        ∑ p ∈ Q, ((range P₀).filter (fun r => Nat.Coprime (r + p.1) P₀ ∧ Nat.Coprime (r + p.2) P₀)).card by
      exact_mod_cast hnat
    have h1 : ∀ r ∈ range P₀,
        ((Tr r).offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < η * (y : ℝ))).card =
        ∑ p ∈ Q, if Nat.Coprime (r + p.1) P₀ ∧ Nat.Coprime (r + p.2) P₀ then 1 else 0 := by
      intro r _
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1
      ext ⟨a₁, a₂⟩
      simp only [Tr, Q, mem_filter, mem_offDiag]
      tauto
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun p _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [hswap]
  have hterm_le : ∀ p ∈ Q,
      (((range P₀).filter (fun r => Nat.Coprime (r + p.1) P₀ ∧ Nat.Coprime (r + p.2) P₀)).card : ℝ) ≤
        ((P₀.totient : ℝ) ^ 2 / (P₀ : ℝ)) *
          ∑ d ∈ P₀.divisors.filter (· ∣ (p.2 - p.1)), (1 : ℝ) / (d.totient : ℝ) := by
    intro p hp
    have hlt : p.1 < p.2 := (mem_filter.mp hp).2.1
    exact card_pair_coprime_prod_primes z₁.primesLE (fun q hq => Nat.prime_of_mem_primesLE hq) hlt
  have hsum1 : ∑ p ∈ Q, (((range P₀).filter (fun r => Nat.Coprime (r + p.1) P₀ ∧ Nat.Coprime (r + p.2) P₀)).card : ℝ) ≤
      ((P₀.totient : ℝ) ^ 2 / (P₀ : ℝ)) *
        ∑ p ∈ Q, ∑ d ∈ P₀.divisors.filter (· ∣ (p.2 - p.1)), (1 : ℝ) / (d.totient : ℝ) := by
    rw [mul_sum]; exact sum_le_sum hterm_le
  let Q_main := S_main.offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < η * (y : ℝ))
  have hQm_sub : Q_main ⊆ Q := fun p hp => by
    simp only [Q_main, Q, mem_filter, mem_offDiag] at hp ⊢
    exact ⟨⟨hSmain_sub hp.1.1, hSmain_sub hp.1.2.1, hp.1.2.2⟩, hp.2⟩
  have hsplitQ : ∑ p ∈ Q, ∑ d ∈ P₀.divisors.filter (· ∣ (p.2 - p.1)), (1 : ℝ) / (d.totient : ℝ) =
      (∑ p ∈ Q_main, ∑ d ∈ P₀.divisors.filter (· ∣ (p.2 - p.1)), (1 : ℝ) / (d.totient : ℝ)) +
      (∑ p ∈ Q \ Q_main, ∑ d ∈ P₀.divisors.filter (· ∣ (p.2 - p.1)), (1 : ℝ) / (d.totient : ℝ)) := by
    rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hQm_sub]
  have hQerr_card : (Q \ Q_main).card ≤ 2 * (S₁ \ S_main).card * S₁.card := by
    have hsub : Q \ Q_main ⊆ ((S₁ \ S_main) ×ˢ S₁) ∪ (S₁ ×ˢ (S₁ \ S_main)) := by
      intro ⟨a₁, a₂⟩ hp
      rw [Finset.mem_sdiff] at hp
      obtain ⟨hpQ, hpNot⟩ := hp
      simp only [Q, Q_main, mem_filter, mem_offDiag] at hpQ hpNot
      simp only [mem_union, mem_product, Finset.mem_sdiff]
      by_cases h1 : a₁ ∈ S_main
      · refine Or.inr ⟨hpQ.1.1, hpQ.1.2.1, fun h2 => hpNot ⟨⟨h1, h2, hpQ.1.2.2⟩, hpQ.2⟩⟩
      · exact Or.inl ⟨⟨hpQ.1.1, h1⟩, hpQ.1.2.1⟩
    calc (Q \ Q_main).card
        ≤ (((S₁ \ S_main) ×ˢ S₁) ∪ (S₁ ×ˢ (S₁ \ S_main))).card := card_le_card hsub
      _ ≤ ((S₁ \ S_main) ×ˢ S₁).card + (S₁ ×ˢ (S₁ \ S_main)).card := card_union_le _ _
      _ = 2 * (S₁ \ S_main).card * S₁.card := by simp [card_product]; ring
  have hQerr_sum : ∑ p ∈ Q \ Q_main, ∑ d ∈ P₀.divisors.filter (· ∣ (p.2 - p.1)), (1 : ℝ) / (d.totient : ℝ) ≤
      10 * η * ((K : ℝ) * Real.log (K : ℝ)) ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 := by
    have hinner : ∀ p ∈ Q \ Q_main,
        ∑ d ∈ P₀.divisors.filter (· ∣ (p.2 - p.1)), (1 : ℝ) / (d.totient : ℝ) ≤ (P₀ : ℝ) := by
      intro p _
      calc ∑ d ∈ P₀.divisors.filter (· ∣ (p.2 - p.1)), (1 : ℝ) / (d.totient : ℝ)
          ≤ ∑ _d ∈ P₀.divisors.filter (· ∣ (p.2 - p.1)), (1 : ℝ) := by
            refine sum_le_sum fun d hd => ?_
            have hd_ne : d ≠ 0 := fun h0 => hP₀_sq.ne_zero (by
              have := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1; rw [h0, zero_dvd_iff] at this; exact this)
            have h1 : (1 : ℝ) ≤ (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hd_ne)
            exact div_le_one_of_le₀ h1 (by positivity)
        _ = (((P₀.divisors.filter (· ∣ (p.2 - p.1))).card : ℝ)) := by simp
        _ ≤ (P₀ : ℝ) := by
            have hsub : P₀.divisors.filter (· ∣ (p.2 - p.1)) ⊆ Icc 1 P₀ := fun d hd => by
              have hmem := Nat.mem_divisors.mp (mem_filter.mp hd).1
              have hd_ne : d ≠ 0 := fun h0 => hP₀_sq.ne_zero (by rw [h0, zero_dvd_iff] at hmem; exact hmem.1)
              exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hd_ne, Nat.le_of_dvd hP₀_pos hmem.1⟩
            exact_mod_cast (card_le_card hsub).trans (by simp)
    calc ∑ p ∈ Q \ Q_main, ∑ d ∈ P₀.divisors.filter (· ∣ (p.2 - p.1)), (1 : ℝ) / (d.totient : ℝ)
        ≤ ((Q \ Q_main).card : ℝ) * (P₀ : ℝ) := by
          rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hinner
      _ ≤ (2 * ((S₁ \ S_main).card : ℝ) * (S₁.card : ℝ)) * (P₀ : ℝ) := by
          gcongr; exact_mod_cast hQerr_card
      _ ≤ (2 * (10 * η * ((K : ℝ) * Real.log (K : ℝ)) ^ 2 / (22 * (P₀ : ℝ) * (K : ℝ) * Real.log (K : ℝ)) *
            ((x : ℝ) / Real.log (x : ℝ))) *
            (11 * (K : ℝ) * Real.log (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)))) * (P₀ : ℝ) := by
          gcongr
      _ = 10 * η * ((K : ℝ) * Real.log (K : ℝ)) ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 := by
          have hP0 : (P₀ : ℝ) ≠ 0 := by positivity
          have hK0 : (K : ℝ) ≠ 0 := by positivity
          have hlogK0 : Real.log (K : ℝ) ≠ 0 := hlogK_pos.ne'
          field_simp; ring
  have hQ_tot : ∑ p ∈ Q, ∑ d ∈ P₀.divisors.filter (· ∣ (p.2 - p.1)), (1 : ℝ) / (d.totient : ℝ) ≤
      5450 * η * ((K : ℝ) * Real.log (K : ℝ)) ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 := by
    rw [hsplitQ]; linarith only [hmain_η, hQerr_sum]
  have hcoeff : (P₀.totient : ℝ) ^ 2 / (P₀ : ℝ) = (P₀ : ℝ) * α ^ 2 := by
    dsimp [α]
    have hP0 : (P₀ : ℝ) ≠ 0 := by positivity
    field_simp
  have hαsq : α ^ 2 * ((K : ℝ) * Real.log (K : ℝ)) ^ 2 ≤ 16 * A ^ 2 := by
    have h1 : (α * (K : ℝ) * Real.log (K : ℝ)) ^ 2 ≤ (4 * A) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hα_hi' 2
    have e1 : (α * (K : ℝ) * Real.log (K : ℝ)) ^ 2 = α ^ 2 * ((K : ℝ) * Real.log (K : ℝ)) ^ 2 := by ring
    have e2 : (4 * A) ^ 2 = 16 * A ^ 2 := by ring
    linarith only [h1, e1, e2]
  calc ∑ p ∈ Q, (((range P₀).filter (fun r => Nat.Coprime (r + p.1) P₀ ∧ Nat.Coprime (r + p.2) P₀)).card : ℝ)
      ≤ (P₀ : ℝ) * α ^ 2 * (5450 * η * ((K : ℝ) * Real.log (K : ℝ)) ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2) :=
        hsum1.trans (by rw [hcoeff]; exact mul_le_mul_of_nonneg_left hQ_tot (by positivity))
    _ = (P₀ : ℝ) * (5450 * (α ^ 2 * ((K : ℝ) * Real.log (K : ℝ)) ^ 2) * η * ((x : ℝ) / Real.log (x : ℝ)) ^ 2) := by ring
    _ ≤ (P₀ : ℝ) * (5450 * (16 * A ^ 2) * η * ((x : ℝ) / Real.log (x : ℝ)) ^ 2) := by gcongr
    _ = (P₀ : ℝ) * (87200 * A ^ 2 * η * ((x : ℝ) / Real.log (x : ℝ)) ^ 2) := by ring

private lemma card_sq_eq_card_add_two_pairs (T : Finset ℕ) :
    T.card ^ 2 = T.card + 2 * (T.offDiag.filter (fun p => p.1 < p.2)).card := by
  have hoff_card : T.offDiag.card = 2 * (T.offDiag.filter (fun p => p.1 < p.2)).card := by
    have hu : T.offDiag =
        (T.offDiag.filter (fun p => p.1 < p.2)) ∪ (T.offDiag.filter (fun p => p.2 < p.1)) := by
      ext ⟨a₁, a₂⟩
      simp only [mem_union, mem_filter, mem_offDiag]
      constructor
      · intro h; rcases lt_or_gt_of_ne h.2.2 with hlt | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hgt⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint (T.offDiag.filter (fun p => p.1 < p.2))
        (T.offDiag.filter (fun p => p.2 < p.1)) := by
      rw [disjoint_left]; intro p h1 h2; simp only [mem_filter] at h1 h2; omega
    have hsym : (T.offDiag.filter (fun p => p.2 < p.1)).card =
        (T.offDiag.filter (fun p => p.1 < p.2)).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨a, b⟩ h; simp only [mem_filter, mem_offDiag] at h ⊢; exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩, h.2⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro ⟨a, b⟩ h; simp only [mem_filter, mem_offDiag] at h
        exact ⟨(b, a), mem_filter.mpr ⟨mem_offDiag.mpr ⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩, h.2⟩, rfl⟩
    conv_lhs => rw [hu]
    rw [card_union_of_disjoint hdisj, hsym, two_mul]
  have hdiag : T.offDiag.card = T.card * T.card - T.card := Finset.offDiag_card T
  have h1 : T.card ≤ T.card * T.card := Nat.le_mul_self _
  rw [sq]; omega

private lemma crt_coprime_filter (x y P₀ P₁ r : ℕ) (hP₀_pos : 1 ≤ P₀) (hP₁_pos : 1 ≤ P₁)
    (hcop : Nat.Coprime P₀ P₁) :
    ∃ m : ℕ, m < P₀ * P₁ ∧
      (Ioc x y).filter (fun a => (m + a).Coprime (P₀ * P₁)) =
        ((Ioc x y).filter (fun a => a.Coprime P₁)).filter (fun a => (r + a).Coprime P₀) := by
  have hP_pos : 1 ≤ P₀ * P₁ := Nat.mul_pos hP₀_pos hP₁_pos
  let crt := Nat.chineseRemainder hcop r 0
  let m := crt.val % (P₀ * P₁)
  have hm_lt : m < P₀ * P₁ := Nat.mod_lt _ hP_pos
  have hm_P₀ : m ≡ r [MOD P₀] :=
    ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr (Nat.mod_modEq crt.val (P₀ * P₁))).1.trans crt.property.1
  have hm_P₁ : m ≡ 0 [MOD P₁] :=
    ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr (Nat.mod_modEq crt.val (P₀ * P₁))).2.trans crt.property.2
  refine ⟨m, hm_lt, ?_⟩
  ext a
  simp only [mem_filter]
  have hcop_iff : (m + a).Coprime (P₀ * P₁) ↔ a.Coprime P₁ ∧ (r + a).Coprime P₀ := by
    rw [Nat.coprime_mul_iff_right]
    have h0 : (m + a).Coprime P₀ ↔ (r + a).Coprime P₀ := by
      have hmod : (m + a) % P₀ = (r + a) % P₀ := hm_P₀.add_right a
      simp only [Nat.Coprime]
      rw [Nat.gcd_comm (m + a) P₀, Nat.gcd_rec P₀ (m + a), Nat.gcd_comm (r + a) P₀, Nat.gcd_rec P₀ (r + a), hmod]
    have h1 : (m + a).Coprime P₁ ↔ a.Coprime P₁ := by
      have hmod : (m + a) % P₁ = a % P₁ := by
        have h := hm_P₁.add_right a
        change (m + a) % P₁ = (0 + a) % P₁ at h
        rwa [zero_add] at h
      simp only [Nat.Coprime]
      rw [Nat.gcd_comm (m + a) P₁, Nat.gcd_rec P₁ (m + a), Nat.gcd_comm a P₁, Nat.gcd_rec P₁ a, hmod]
    rw [h0, h1, and_comm]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, (hcop_iff.mp h2).1⟩, (hcop_iff.mp h2).2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, hcop_iff.mpr ⟨h2, h3⟩⟩

private lemma eventually_smooth_bound (K z₁ P₀ : ℕ) (ε : ℝ) (hK1000 : 1000 ≤ K) (hP₀_pos : 1 ≤ P₀) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      (((Nat.log 2 (K * x) + 1 : ℕ) : ℝ) ^ (z₁ + 1)) ≤
        min ((K : ℝ) * Real.log (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)))
          (min (10 * ε * ((K : ℝ) * Real.log (K : ℝ)) ^ 2 / (22 * (P₀ : ℝ) * (K : ℝ) * Real.log (K : ℝ)) *
              ((x : ℝ) / Real.log (x : ℝ)))
            (10 * ((K : ℝ) * Real.log (K : ℝ)) ^ 2 / (22 * (P₀ : ℝ) * (K : ℝ) * Real.log (K : ℝ)) *
              ((x : ℝ) / Real.log (x : ℝ)))) := by
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  let δ := min ((K : ℝ) * Real.log (K : ℝ))
    (min (10 * ε * ((K : ℝ) * Real.log (K : ℝ)) ^ 2 / (22 * (P₀ : ℝ) * (K : ℝ) * Real.log (K : ℝ)))
      (10 * ((K : ℝ) * Real.log (K : ℝ)) ^ 2 / (22 * (P₀ : ℝ) * (K : ℝ) * Real.log (K : ℝ))))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have ht := log_pow_div_self_tendsto (z₁ + 1)
  have hlim := (tendsto_order.mp ht).2 (δ / ((Nat.log 2 K + 2 : ℕ) : ℝ) ^ (z₁ + 1)) (by positivity)
  filter_upwards [hlim, eventually_ge_atTop 16] with x hx hx16
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hnat_le : Nat.log 2 (K * x) + 1 ≤ (Nat.log 2 K + 2) * (Nat.log 2 x + 1) := by
    have h1 : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
    have h2 : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by norm_num) x
    have h3 : K * x < 2 ^ (Nat.log 2 K + 1 + (Nat.log 2 x + 1)) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' h1 h2
    have h4 : Nat.log 2 (K * x) < Nat.log 2 K + 1 + (Nat.log 2 x + 1) :=
      Nat.log_lt_of_lt_pow (by positivity) h3
    nlinarith only [h4]
  have hpow_le : (((Nat.log 2 (K * x) + 1 : ℕ) : ℝ) ^ (z₁ + 1)) ≤
      ((Nat.log 2 K + 2 : ℕ) : ℝ) ^ (z₁ + 1) * (((Nat.log 2 x + 1 : ℕ) : ℝ) ^ (z₁ + 1)) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hnat_le) (z₁ + 1)
  have hdiv_lt : ((Nat.log 2 x + 1 : ℕ) : ℝ) ^ (z₁ + 1) / ((x : ℝ) / Real.log (x : ℝ)) <
      δ / ((Nat.log 2 K + 2 : ℕ) : ℝ) ^ (z₁ + 1) := hx
  have hmul : ((Nat.log 2 K + 2 : ℕ) : ℝ) ^ (z₁ + 1) * (((Nat.log 2 x + 1 : ℕ) : ℝ) ^ (z₁ + 1)) ≤
      δ * ((x : ℝ) / Real.log (x : ℝ)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hdiv_lt
    linarith only [hdiv_lt]
  have hfin := hpow_le.trans hmul
  have hmin_eq : δ * ((x : ℝ) / Real.log (x : ℝ)) =
      min ((K : ℝ) * Real.log (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)))
        (min (10 * ε * ((K : ℝ) * Real.log (K : ℝ)) ^ 2 / (22 * (P₀ : ℝ) * (K : ℝ) * Real.log (K : ℝ)) *
            ((x : ℝ) / Real.log (x : ℝ)))
          (10 * ((K : ℝ) * Real.log (K : ℝ)) ^ 2 / (22 * (P₀ : ℝ) * (K : ℝ) * Real.log (K : ℝ)) *
            ((x : ℝ) / Real.log (x : ℝ)))) := by
    dsimp [δ]
    rw [min_mul_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ (by positivity)]
  rwa [hmin_eq] at hfin

private theorem h1_proof :
    OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R1_H1_R1.H1 := by
  intro b hb
  let C₂ : ℝ := 11161664
  refine ⟨1 / 16, 16 * C₂ * 87200, by norm_num, by norm_num [C₂], ?_⟩
  intro A hA ε hε R hR
  obtain ⟨K, z₁, hK1000, hKR, hKz₁, hα_lo, hα_hi⟩ := exists_K_and_z1 A R hA hR
  let P₀ : ℕ := (z₁.primesLE).prod id
  have hP₀_sq : Squarefree P₀ :=
    squarefree_prod_primes z₁.primesLE (fun p hp => Nat.prime_of_mem_primesLE hp)
  have hP₀_pos : 1 ≤ P₀ := Nat.pos_of_ne_zero hP₀_sq.ne_zero
  have hP₀_pf : P₀.primeFactors = z₁.primesLE :=
    primeFactors_prod_primes z₁.primesLE (fun p hp => Nat.prime_of_mem_primesLE hp)
  let α : ℝ := (P₀.totient : ℝ) / (P₀ : ℝ)
  have hα_eq : α = ∏ p ∈ z₁.primesLE, (1 - (1 : ℝ) / (p : ℝ)) := by
    dsimp [α]; rw [totient_div_self_of_squarefree hP₀_sq, hP₀_pf]
  have hα_lo' : 2 * A ≤ α * (K : ℝ) * Real.log (K : ℝ) := by rw [hα_eq]; exact hα_lo
  have hα_hi' : α * (K : ℝ) * Real.log (K : ℝ) ≤ 4 * A := by rw [hα_eq]; exact hα_hi
  have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  have hα_pos : 0 < α := by
    have : 0 < α * ((K : ℝ) * Real.log (K : ℝ)) := by linarith
    exact pos_of_mul_pos_left this (by positivity)
  -- Collect all eventual conditions on x
  have hev_close_eps := close_pairs_main_bound K z₁ hK1000 hKz₁ ε hε
  have hev_close_one := close_pairs_main_bound K z₁ hK1000 hKz₁ 1 zero_lt_one
  have hev_prim := primorial_erase_ge K (by omega)
  have hev_b : ∀ᶠ x : ℕ in atTop, (z₁ : ℝ) < b * Real.log (x : ℝ) := by
    have ht := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hb
    exact ht.eventually_gt_atTop (z₁ : ℝ)
  -- Smooth error o(x / log x)
  have hev_smooth := eventually_smooth_bound K z₁ P₀ ε hK1000 hP₀_pos hε
  -- Also need x / log x ≥ 44 / A (so μ ≤ A^2 * (x / log x)^2) and K^4 ≤ x (so log(K*x) ≤ (5/4)*log x)
  have hev_xlog : ∀ᶠ x : ℕ in atTop, 44 ≤ (x : ℝ) / Real.log (x : ℝ) := by
    have ht := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
    have hev := (tendsto_order.mp (ht.comp tendsto_natCast_atTop_atTop)).2 (1 / 44 : ℝ) (by norm_num)
    filter_upwards [hev, eventually_ge_atTop 16] with x hx hx16
    have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    dsimp only [Function.comp_apply] at hx
    rw [Real.rpow_one] at hx
    rw [le_div_iff₀ hlogx_pos]
    rw [div_lt_iff₀ (by positivity)] at hx
    linarith
  filter_upwards [hev_close_eps, hev_close_one, hev_prim, hev_b, hev_smooth, hev_xlog,
    eventually_ge_atTop (max (max 100 (K ^ 4)) (z₁ + 1))] with
    x hclose_eps hclose_one hprim hb_lt hsmooth hxlog hxbig
  have hx100 : 100 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxbig
  have hK4x : K ^ 4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hxbig
  have hz₁x : z₁ + 1 ≤ x := le_trans (le_max_right _ _) hxbig
  have hKx : K ≤ x := le_trans (Nat.le_self_pow (by norm_num : 4 ≠ 0) K) hK4x
  intro B hB
  let P := ((x.primesLE).erase B).prod id
  have hBx : B ≤ x := by
    rcases hB with rfl | ⟨_, _, hle⟩
    · omega
    · exact hle
  -- Check B ∉ z₁.primesLE, hence z₁.primesLE ⊆ (x.primesLE).erase B
  have hB_not_z₁ : B ∉ z₁.primesLE := by
    intro hmem
    rcases hB with rfl | ⟨_, hge, _⟩
    · exact Nat.not_prime_one (Nat.prime_of_mem_primesLE hmem)
    · have hle : (B : ℝ) ≤ (z₁ : ℝ) := by exact_mod_cast Nat.le_of_mem_primesLE hmem
      linarith
  have hz₁_sub : z₁.primesLE ⊆ (x.primesLE).erase B := by
    intro p hp
    refine mem_erase.mpr ⟨fun h => hB_not_z₁ (h ▸ hp), ?_⟩
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primesLE hp).trans (by omega), Nat.prime_of_mem_primesLE hp⟩
  let primes₁ := ((x.primesLE).erase B) \ z₁.primesLE
  let P₁ : ℕ := primes₁.prod id
  have hP_eq : P = P₀ * P₁ := by
    dsimp [P, P₀, P₁, primes₁]
    rw [← prod_union disjoint_sdiff_self_right, union_sdiff_of_subset hz₁_sub]
  have hcop_P₀P₁ : Nat.Coprime P₀ P₁ := by
    refine Nat.Coprime.prod_left fun p hp => Nat.Coprime.prod_right fun q hq => ?_
    have hprp := Nat.prime_of_mem_primesLE hp
    have hprq := Nat.prime_of_mem_primesLE (mem_of_mem_erase (Finset.mem_sdiff.mp hq).1)
    exact (Nat.coprime_primes hprp hprq).mpr (fun h => (Finset.mem_sdiff.mp hq).2 (h ▸ hp))
  have hP₁_pos : 1 ≤ P₁ := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun q hq =>
    (Nat.prime_of_mem_primesLE (mem_of_mem_erase (Finset.mem_sdiff.mp hq).1)).ne_zero)
  have hP_pos : 1 ≤ P := by rw [hP_eq]; exact Nat.mul_pos hP₀_pos hP₁_pos
  -- Define S₁ and S_main
  let y := K * x
  let S₁ := (Ioc x y).filter (fun a => Nat.Coprime a P₁)
  let S_main := (Ico 1 K).biUnion fun s =>
    ((Ioc x (K * x / s)).filter Nat.Prime).image (fun q => s * q)
  have hSmain_sub : S_main ⊆ S₁ := by
    intro a ha
    simp only [S_main, mem_biUnion, mem_image, mem_Ico, mem_filter, mem_Ioc] at ha
    obtain ⟨s, ⟨hs1, hsK⟩, q, ⟨⟨hxq, hqle⟩, hqpr⟩, rfl⟩ := ha
    simp only [S₁, mem_filter, mem_Ioc, y]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · calc x < q := hxq
        _ = 1 * q := (one_mul q).symm
        _ ≤ s * q := Nat.mul_le_mul_right q hs1
    · calc s * q ≤ s * (K * x / s) := Nat.mul_le_mul_left s hqle
        _ ≤ K * x := Nat.mul_div_le (K * x) s
    · refine Nat.Coprime.mul_left ?_ ?_
      · refine Nat.Coprime.prod_right fun p hp => ?_
        have hp_pr := Nat.prime_of_mem_primesLE (mem_of_mem_erase (Finset.mem_sdiff.mp hp).1)
        have hp_gt : z₁ < p := by
          by_contra hle; push Not at hle
          exact (Finset.mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hle, hp_pr⟩)
        exact (hp_pr.coprime_iff_not_dvd.mpr fun h => by
          have := Nat.le_of_dvd (by omega) h; omega).symm
      · refine Nat.Coprime.prod_right fun p hp => ?_
        have hp_mem := mem_of_mem_erase (Finset.mem_sdiff.mp hp).1
        have hp_pr := Nat.prime_of_mem_primesLE hp_mem
        have hp_le := Nat.le_of_mem_primesLE hp_mem
        exact (Nat.coprime_primes hqpr hp_pr).mpr (by omega)
  -- Bound |S₁ \ S_main| ≤ (Nat.log 2 (K * x) + 1)^(z₁ + 1)
  have hSerr_card : (S₁ \ S_main).card ≤ (Nat.log 2 (K * x) + 1) ^ (z₁ + 1) := by
    let F : Finset ℕ := if B = 1 then z₁.primesLE else insert B z₁.primesLE
    have hF_pr : ∀ p ∈ F, p.Prime := by
      intro p hp
      dsimp only [F] at hp
      split_ifs at hp with hB1
      · exact Nat.prime_of_mem_primesLE hp
      · rcases mem_insert.mp hp with rfl | hp'
        · rcases hB with h1 | ⟨hBpr, _, _⟩
          · exact absurd h1 hB1
          · exact hBpr
        · exact Nat.prime_of_mem_primesLE hp'
    have hF_card : F.card ≤ z₁ + 1 := by
      have hcard_z1 : z₁.primesLE.card ≤ z₁ := by
        have hsub : z₁.primesLE ⊆ Icc 1 z₁ := fun p hp =>
          mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, Nat.le_of_mem_primesLE hp⟩
        exact (card_le_card hsub).trans (by simp)
      dsimp only [F]
      split_ifs
      · omega
      · exact (card_insert_le B z₁.primesLE).trans (by omega)
    have hsub_smooth : S₁ \ S_main ⊆ (Icc 1 (K * x)).filter (fun a => a.primeFactors ⊆ F) := by
      intro a ha
      rw [Finset.mem_sdiff] at ha
      obtain ⟨haS₁, haNot⟩ := ha
      obtain ⟨hIoc, hacop⟩ := mem_filter.mp haS₁
      obtain ⟨hxa, hay⟩ := mem_Ioc.mp hIoc
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hay⟩, ?_⟩
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hpa := Nat.dvd_of_mem_primeFactors hp
      have hpx : p ≤ x := by
        by_contra hgt; push Not at hgt
        let s := a / p
        have hsp : s * p = a := Nat.div_mul_cancel hpa
        have hs1 : 1 ≤ s := Nat.div_pos (Nat.le_of_dvd (by omega) hpa) hp_pr.pos
        have hsK : s < K := by
          by_contra hge; push Not at hge
          have h1 : K * p ≤ s * p := Nat.mul_le_mul_right p hge
          have h2 : K * x < K * p := Nat.mul_lt_mul_of_pos_left hgt (by omega)
          omega
        have hple : p ≤ K * x / s := (Nat.le_div_iff_mul_le hs1).mpr (by rw [mul_comm, hsp]; exact hay)
        exact haNot (mem_biUnion.mpr ⟨s, mem_Ico.mpr ⟨hs1, hsK⟩,
          mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt, hple⟩, hp_pr⟩, hsp⟩⟩)
      have hp_not_p1 : p ∉ primes₁ := by
        intro hmem
        have hpP₁ : p ∣ P₁ := Finset.dvd_prod_of_mem id hmem
        exact hp_pr.not_dvd_one (hacop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpP₁)
      have hp_le : p ∈ x.primesLE := Nat.mem_primesLE.mpr ⟨hpx, hp_pr⟩
      dsimp only [F]
      by_cases hB1 : B = 1
      · rw [if_pos hB1]
        by_contra hpnot
        exact hp_not_p1 (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨by have := hp_pr.two_le; omega, hp_le⟩, hpnot⟩)
      · rw [if_neg hB1]
        by_cases hpB : p = B
        · exact mem_insert.mpr (Or.inl hpB)
        · refine mem_insert.mpr (Or.inr ?_)
          by_contra hpnot
          exact hp_not_p1 (Finset.mem_sdiff.mpr ⟨mem_erase.mpr ⟨hpB, hp_le⟩, hpnot⟩)
    calc (S₁ \ S_main).card
        ≤ ((Icc 1 (K * x)).filter (fun a => a.primeFactors ⊆ F)).card := card_le_card hsub_smooth
      _ ≤ (Nat.log 2 (K * x) + 1) ^ F.card := card_smooth_set_le F hF_pr (K * x) (by nlinarith only [hK1000, hx100])
      _ ≤ (Nat.log 2 (K * x) + 1) ^ (z₁ + 1) := Nat.pow_le_pow_right (by omega) hF_card
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  obtain ⟨hSmain_lo, hSmain_hi⟩ := card_S_main_bounds K x hK1000 hx100 hK4x
  -- Combine into S₁ bounds
  have hS1_split : S₁.card = S_main.card + (S₁ \ S_main).card := by
    rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_of_subset hSmain_sub]
  have hS1_lo : (1 / 16 : ℝ) * (K : ℝ) * Real.log (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) ≤ (S₁.card : ℝ) := by
    have : (S_main.card : ℝ) ≤ (S₁.card : ℝ) := Nat.cast_le.mpr (card_le_card hSmain_sub)
    linarith
  have hSerr_le1 : ((S₁ \ S_main).card : ℝ) ≤ (K : ℝ) * Real.log (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) :=
    (Nat.cast_le.mpr hSerr_card).trans (by
      have := hsmooth.trans (min_le_left _ _)
      exact_mod_cast this)
  have hS1_hi : (S₁.card : ℝ) ≤ 11 * (K : ℝ) * Real.log (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ)) := by
    have hcast : (S₁.card : ℝ) = (S_main.card : ℝ) + ((S₁ \ S_main).card : ℝ) := by exact_mod_cast hS1_split
    linarith
  -- Define T_r, first moment, and close-pair expectation
  let Tr (r : ℕ) : Finset ℕ := S₁.filter (fun a => Nat.Coprime (r + a) P₀)
  let μ : ℝ := α * (S₁.card : ℝ)
  have hμ_lo : (1 / 8 : ℝ) * A * ((x : ℝ) / Real.log (x : ℝ)) ≤ μ := by
    dsimp [μ]
    calc (1 / 8 : ℝ) * A * ((x : ℝ) / Real.log (x : ℝ))
        = (1 / 16 : ℝ) * (2 * A) * ((x : ℝ) / Real.log (x : ℝ)) := by ring
      _ ≤ (1 / 16 : ℝ) * (α * (K : ℝ) * Real.log (K : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) := by gcongr
      _ = α * ((1 / 16 : ℝ) * (K : ℝ) * Real.log (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ))) := by ring
      _ ≤ α * (S₁.card : ℝ) := mul_le_mul_of_nonneg_left hS1_lo hα_pos.le
  have hμ_hi : μ ≤ 44 * A * ((x : ℝ) / Real.log (x : ℝ)) := by
    dsimp [μ]
    calc α * (S₁.card : ℝ)
        ≤ α * (11 * (K : ℝ) * Real.log (K : ℝ) * ((x : ℝ) / Real.log (x : ℝ))) :=
          mul_le_mul_of_nonneg_left hS1_hi hα_pos.le
      _ = 11 * (α * (K : ℝ) * Real.log (K : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) := by ring
      _ ≤ 11 * (4 * A) * ((x : ℝ) / Real.log (x : ℝ)) := by gcongr
      _ = 44 * A * ((x : ℝ) / Real.log (x : ℝ)) := by ring
  have hμ_pos : 0 < μ := by
    have : 0 < (1 / 8 : ℝ) * A * ((x : ℝ) / Real.log (x : ℝ)) := by positivity
    linarith
  have hf_mean : ∑ r ∈ range P₀, ((Tr r).card : ℝ) = (P₀ : ℝ) * μ := by
    have hnat : ∑ r ∈ range P₀, (Tr r).card = P₀.totient * S₁.card := by
      simp only [Tr]
      have h1 : ∀ r ∈ range P₀, (S₁.filter (fun a => Nat.Coprime (r + a) P₀)).card =
          ∑ a ∈ S₁, if Nat.Coprime (r + a) P₀ then 1 else 0 := fun r _ => by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      rw [sum_congr rfl h1, sum_comm]
      have h2 : ∀ a ∈ S₁, ∑ r ∈ range P₀, (if Nat.Coprime (r + a) P₀ then 1 else 0) = P₀.totient := fun a _ => by
        rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
        exact card_coprime_shift P₀ a hP₀_pos
      rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
    have hcast : ∑ r ∈ range P₀, ((Tr r).card : ℝ) = (P₀.totient : ℝ) * (S₁.card : ℝ) := by
      exact_mod_cast hnat
    rw [hcast]
    dsimp [μ, α]
    have hP₀R : (P₀ : ℝ) ≠ 0 := by positivity
    field_simp
  have hg_mean : ∑ r ∈ range P₀,
      ((((Tr r).offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < ε * (y : ℝ))).card : ℝ)) ≤
      (P₀ : ℝ) * (87200 * A ^ 2 * ε * ((x : ℝ) / Real.log (x : ℝ)) ^ 2) :=
    close_pairs_avg_bound K z₁ x A ε S₁ S_main hK1000 hx100 hA hε hSmain_sub hS1_hi hα_hi' hclose_eps
      ((Nat.cast_le.mpr hSerr_card).trans (by
        rw [Nat.cast_pow]
        exact hsmooth.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hg1_mean : ∑ r ∈ range P₀,
      ((((Tr r).offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < (1 : ℝ) * (y : ℝ))).card : ℝ)) ≤
      (P₀ : ℝ) * (87200 * A ^ 2 * 1 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2) :=
    close_pairs_avg_bound K z₁ x A 1 S₁ S_main hK1000 hx100 hA zero_lt_one hSmain_sub hS1_hi hα_hi' hclose_one
      ((Nat.cast_le.mpr hSerr_card).trans (by
        rw [Nat.cast_pow, mul_one]
        exact hsmooth.trans ((min_le_right _ _).trans (min_le_right _ _))))
  -- Second moment of Tr.card
  have hf_sq : ∑ r ∈ range P₀, ((Tr r).card : ℝ) ^ 2 ≤ (P₀ : ℝ) * C₂ * μ ^ 2 := by
    have hsq_eq : ∀ r ∈ range P₀, ((Tr r).card : ℝ) ^ 2 = ((Tr r).card : ℝ) +
        2 * ((((Tr r).offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < (1 : ℝ) * (y : ℝ))).card : ℝ)) := by
      intro r _
      suffices hnat : (Tr r).card ^ 2 = (Tr r).card +
          2 * ((Tr r).offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < (1 : ℝ) * (y : ℝ))).card by
        exact_mod_cast hnat
      have hfilt_eq : (Tr r).offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < (1 : ℝ) * (y : ℝ)) =
          (Tr r).offDiag.filter (fun p => p.1 < p.2) := by
        ext ⟨a₁, a₂⟩
        simp only [mem_filter, mem_offDiag]
        refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
        have ha1 : x < a₁ := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp h.1.1).1).1).1
        have ha2 : a₂ ≤ y := (mem_Ioc.mp (mem_filter.mp (mem_filter.mp h.1.2.1).1).1).2
        have h1 : (0 : ℝ) < (a₁ : ℝ) := by exact_mod_cast (show 0 < a₁ by omega)
        have h2 : (a₂ : ℝ) ≤ (y : ℝ) := by exact_mod_cast ha2
        linarith only [h1, h2]
      rw [hfilt_eq]
      exact card_sq_eq_card_add_two_pairs (Tr r)
    rw [sum_congr rfl hsq_eq, sum_add_distrib, ← mul_sum, hf_mean]
    have hμ_le_sq : μ ≤ A ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 := by
      have h44 : 44 ≤ A * ((x : ℝ) / Real.log (x : ℝ)) := by nlinarith only [hA, hxlog]
      have h1 : 44 * (A * ((x : ℝ) / Real.log (x : ℝ))) ≤ (A * ((x : ℝ) / Real.log (x : ℝ))) ^ 2 := by
        nlinarith only [h44]
      have e1 : (A * ((x : ℝ) / Real.log (x : ℝ))) ^ 2 = A ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 := by ring
      linarith only [hμ_hi, h1, e1]
    have hμ_sq_lo : (1 / 64 : ℝ) * A ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 ≤ μ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hμ_lo 2
      have h2 : ((1 / 8 : ℝ) * A * ((x : ℝ) / Real.log (x : ℝ))) ^ 2 =
          (1 / 64 : ℝ) * A ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2 := by ring
      linarith only [h1, h2]
    have hsum_le : (P₀ : ℝ) * μ + 2 * ((P₀ : ℝ) * (87200 * A ^ 2 * 1 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2)) ≤
        (P₀ : ℝ) * (174401 * A ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2) := by
      have hP0_nn : (0 : ℝ) ≤ (P₀ : ℝ) := by positivity
      nlinarith only [hP0_nn, hμ_le_sq]
    have hfin : (P₀ : ℝ) * (174401 * A ^ 2 * ((x : ℝ) / Real.log (x : ℝ)) ^ 2) ≤ (P₀ : ℝ) * C₂ * μ ^ 2 := by
      dsimp [C₂]
      have hP0_nn : (0 : ℝ) ≤ (P₀ : ℝ) := by positivity
      nlinarith only [hP0_nn, hμ_sq_lo]
    linarith only [hg1_mean, hsum_le, hfin]
  -- Apply Paley-Zygmund + Markov
  obtain ⟨r, hr_mem, hr_lo, hr_hi, hr_pair⟩ := exists_good_residue P₀ hP₀_pos
    (fun r => ((Tr r).card : ℝ))
    (fun r => ((((Tr r).offDiag.filter (fun p => p.1 < p.2 ∧ (p.2 : ℝ) - p.1 < ε * (y : ℝ))).card : ℝ)))
    μ C₂ (87200 * A ^ 2 * ε * ((x : ℝ) / Real.log (x : ℝ)) ^ 2)
    hμ_pos (by norm_num [C₂]) (by positivity)
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
    hf_mean hf_sq hg_mean
  -- Lift r (mod P₀) and 0 (mod P₁) to m < P via CRT
  obtain ⟨m, hm_lt', hT_eq'⟩ := crt_coprime_filter x y P₀ P₁ r hP₀_pos hP₁_pos hcop_P₀P₁
  have hm_lt : m < P := hP_eq.symm ▸ hm_lt'
  have hT_eq : (Ioc x y).filter (fun a => (m + a).Coprime P) = Tr r := by
    rw [hP_eq]; exact hT_eq'
  refine ⟨m, y, hm_lt, ?_, hprim B hBx, ?_, ?_, ?_, ?_⟩
  · dsimp [y]; nlinarith only [hK1000, hx100]
  · dsimp [y]; push_cast; nlinarith only [hKR, hx100]
  · rw [hT_eq]
    have h1 : (1 / 16 : ℝ) * A * ((x : ℝ) / Real.log (x : ℝ)) ≤ ((Tr r).card : ℝ) := by
      linarith only [hr_lo, hμ_lo]
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.log (x : ℝ) / (x : ℝ))
    have hcancel : (1 / 16 : ℝ) * A * ((x : ℝ) / Real.log (x : ℝ)) * (Real.log (x : ℝ) / (x : ℝ)) =
        (1 / 16 : ℝ) * A := by
      have hx0 : (x : ℝ) ≠ 0 := by positivity
      have hlg0 : Real.log (x : ℝ) ≠ 0 := hlogx_pos.ne'
      field_simp
    linarith only [hmul, hcancel]
  · rw [hT_eq]
    have h1 : ((Tr r).card : ℝ) ≤ 16 * C₂ * 44 * A * ((x : ℝ) / Real.log (x : ℝ)) := by
      have hC2_pos : (0 : ℝ) < 16 * C₂ := by positivity
      nlinarith only [hr_hi, hμ_hi, hC2_pos]
    have hmul := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Real.log (x : ℝ) / (x : ℝ))
    have hcancel : 16 * C₂ * 44 * A * ((x : ℝ) / Real.log (x : ℝ)) * (Real.log (x : ℝ) / (x : ℝ)) =
        16 * C₂ * 44 * A := by
      have hx0 : (x : ℝ) ≠ 0 := by positivity
      have hlg0 : Real.log (x : ℝ) ≠ 0 := hlogx_pos.ne'
      field_simp
    have hleU : 16 * C₂ * 44 * A ≤ 16 * C₂ * 87200 * A := by
      dsimp [C₂]; linarith only [hA]
    linarith only [hmul, hcancel, hleU]
  · rw [hT_eq]
    have hmul := mul_le_mul_of_nonneg_right hr_pair (by positivity : 0 ≤ (Real.log (x : ℝ) / (x : ℝ)) ^ 2)
    have hcancel : 16 * C₂ * (87200 * A ^ 2 * ε * ((x : ℝ) / Real.log (x : ℝ)) ^ 2) *
        (Real.log (x : ℝ) / (x : ℝ)) ^ 2 = 16 * C₂ * 87200 * A ^ 2 * ε := by
      have hx0 : (x : ℝ) ≠ 0 := by positivity
      have hlg0 : Real.log (x : ℝ) ≠ 0 := hlogx_pos.ne'
      field_simp
    linarith only [hmul, hcancel]

end OMA.E968H1

theorem OMA.solution : OMA.R_Erdos968_erdos_968_variants_infinite_increasingTriples_R1_H1_R1.H1 :=
  OMA.E968H1.h1_proof

