import OMAReductions.R_Erdos726_erdos_726_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev

/-!
# Mertens second-theorem estimate on a prime band

We prove hypothesis `H2` of reduction `Erdos726.erdos_726.R1.H1.R1`: for `B = (k + 3) ^ 4` and
`T = 2 ^ (k.sqrt.sqrt ^ 3)`, the reciprocal prime sum `∑_{B < p ≤ T} 1 / p` satisfies
`|(∑ 1 / p) - (3 / 4) * log k| ≤ ε * log k` for all sufficiently large `k`.

The proof is completely elementary and discrete:
1. From `ArithmeticFunction.vonMangoldt_sum` and `Chebyshev.psi_le_const_mul_self`, we deduce
   Mertens' first theorem `|∑_{p ≤ N} log p / p - log N| ≤ C` by bounding the prime-power tail
   via a telescoping square-root bound.
2. Discrete Abel summation with weight `1 / log n` and the elementary telescoping inequalities
   `(v - u) / v ≤ log v - log u ≤ (v - u) / u` give
   `|∑_{B < p ≤ T} 1 / p - (log (log T) - log (log (B + 1)))| ≤ C'`.
3. Comparing `log (log T)` with `(3 / 4) * log k` and bounding `log (log (B + 1))` by an
   arbitrary small fraction of `log k` finishes the estimate.
-/

namespace OMA.Proof_Erdos726_erdos_726_R1_H1_R1_H2

open Finset ArithmeticFunction

private lemma card_Icc_dvd (N d : ℕ) (hd : 1 ≤ d) :
    ((Icc 1 N).filter (fun k => d ∣ k)).card = N / d := by
  have hbij : ((Icc 1 N).filter (fun k => d ∣ k)).card = (Icc 1 (N / d)).card := by
    symm
    refine Finset.card_bij (fun m _ => m * d) ?_ ?_ ?_
    · intro m hm
      rw [mem_Icc] at hm
      rw [mem_filter, mem_Icc]
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_left d m⟩
      calc m * d ≤ (N / d) * d := Nat.mul_le_mul_right d hm.2
        _ ≤ N := Nat.div_mul_le_self N d
    · intro m₁ _ m₂ _ h
      exact Nat.eq_of_mul_eq_mul_right (by omega) h
    · intro k hk
      rw [mem_filter, mem_Icc] at hk
      obtain ⟨⟨hk1, hkN⟩, ⟨m, rfl⟩⟩ := hk
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hk1
        omega
      have hmd : m ≤ N / d := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        linarith
      exact ⟨m, mem_Icc.mpr ⟨hm1, hmd⟩, mul_comm m d⟩
  rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

private lemma sum_log_eq_sum_vonMangoldt_div (N : ℕ) :
    (∑ k ∈ Icc 1 N, Real.log (k : ℝ)) =
      ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
  have h1 : (∑ k ∈ Icc 1 N, Real.log (k : ℝ)) =
      ∑ k ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ k then Λ d else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkN : k ≤ N := (mem_Icc.mp hk).2
    rw [← ArithmeticFunction.vonMangoldt_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hd, hk0⟩
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hdN : d ≤ N := (Nat.le_of_dvd (by omega) hd).trans hkN
      exact ⟨⟨hd1, hdN⟩, hd⟩
    · rintro ⟨_, hd⟩
      exact ⟨hd, by omega⟩
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_Icc_dvd N d (mem_Icc.mp hd).1,
    mul_comm]

private lemma sum_log_bounds (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ (∑ k ∈ Icc 1 N, Real.log (k : ℝ)) ∧
    (∑ k ∈ Icc 1 N, Real.log (k : ℝ)) ≤ (N : ℝ) * Real.log (N : ℝ) := by
  constructor
  · induction N with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have hm1 : 1 ≤ m := by omega
        have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hstep : ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) -
            ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
          have hlog : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤
              ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hm1pos hmpos)
          rw [Real.log_div hm1pos.ne' hmpos.ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hmpos.le
          have hmul' : (m : ℝ) * (((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1) = 1 := by
            push_cast
            field_simp [hmpos.ne']
            ring
          push_cast at hmul hmul' ⊢
          linarith
        rw [Finset.sum_Icc_succ_top (by omega)]
        linarith [ih hm1]
  · calc
      (∑ k ∈ Icc 1 N, Real.log (k : ℝ)) ≤ ∑ _k ∈ Icc 1 N, Real.log (N : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact Real.log_le_log (by exact_mod_cast (mem_Icc.mp hk).1)
          (by exact_mod_cast (mem_Icc.mp hk).2)
      _ = (N : ℝ) * Real.log (N : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        have : N + 1 - 1 = N := by omega
        rw [this]

private lemma mertens_vonMangoldt (N : ℕ) (hN : 1 ≤ N) :
    |(∑ d ∈ Icc 1 N, Λ d / (d : ℝ)) - Real.log (N : ℝ)| ≤ Real.log 4 + 5 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsum_eq := sum_log_eq_sum_vonMangoldt_div N
  have hpsi_eq : (∑ d ∈ Icc 1 N, Λ d) = Chebyshev.psi (N : ℝ) := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    rfl
  have hlo : (N : ℝ) * (∑ d ∈ Icc 1 N, Λ d / (d : ℝ)) - Chebyshev.psi (N : ℝ) ≤
      ∑ k ∈ Icc 1 N, Real.log (k : ℝ) := by
    rw [hsum_eq, ← hpsi_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
    have hdiv : (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
      have hlt : N < (N / d + 1) * d := by
        have h1 := Nat.div_add_mod N d
        have h2 := Nat.mod_lt N (mem_Icc.mp hd).1
        nlinarith
      have hltR : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
      rw [sub_le_iff_le_add, div_le_iff₀ hdpos]
      linarith
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    have hmul := mul_le_mul_of_nonneg_left hdiv hΛ
    linarith [show (N : ℝ) * (Λ d / (d : ℝ)) - Λ d = Λ d * ((N : ℝ) / (d : ℝ) - 1) by ring]
  have hhi : (∑ k ∈ Icc 1 N, Real.log (k : ℝ)) ≤
      (N : ℝ) * (∑ d ∈ Icc 1 N, Λ d / (d : ℝ)) := by
    rw [hsum_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
    have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hdpos]
      exact_mod_cast Nat.div_mul_le_self N d
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    calc Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * ((N : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv hΛ
      _ = (N : ℝ) * (Λ d / (d : ℝ)) := by ring
  have hpsi_le : Chebyshev.psi (N : ℝ) ≤ (Real.log 4 + 4) * (N : ℝ) :=
    Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg N)
  obtain ⟨hlog_lo, hlog_hi⟩ := sum_log_bounds N hN
  rw [abs_le]
  constructor
  · have : (N : ℝ) * ((∑ d ∈ Icc 1 N, Λ d / (d : ℝ)) - Real.log (N : ℝ)) ≥ -(N : ℝ) := by
      linarith
    have h1 : -(1 : ℝ) ≤ (∑ d ∈ Icc 1 N, Λ d / (d : ℝ)) - Real.log (N : ℝ) := by
      nlinarith
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  · have : (N : ℝ) * ((∑ d ∈ Icc 1 N, Λ d / (d : ℝ)) - Real.log (N : ℝ)) ≤
        (Real.log 4 + 4) * (N : ℝ) := by
      linarith
    have h1 : (∑ d ∈ Icc 1 N, Λ d / (d : ℝ)) - Real.log (N : ℝ) ≤ Real.log 4 + 4 := by
      nlinarith
    linarith

private lemma log_div_mul_pred_le (p : ℕ) (hp : 2 ≤ p) :
    Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      4 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have : 1 ≤ p - 1 := by omega
    positivity
  have hp1_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hs_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hs1_pos : 0 < Real.sqrt ((p - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hp1_pos
  have hs_ge1 : 1 ≤ Real.sqrt (p : ℝ) := by
    rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ p)
  have hs_sq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  have hs1_sq : Real.sqrt ((p - 1 : ℕ) : ℝ) ^ 2 = (p : ℝ) - 1 := by
    rw [Real.sq_sqrt hp1_pos.le, hp1_eq]
  have hlog_le : Real.log (p : ℝ) ≤ 2 * Real.sqrt ((p - 1 : ℕ) : ℝ) := by
    have h1 : Real.log (p : ℝ) = 2 * Real.log (Real.sqrt (p : ℝ)) := by
      rw [Real.log_sqrt hp_pos.le]; ring
    have h2 : Real.log (Real.sqrt (p : ℝ)) ≤ Real.sqrt (p : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos hs_pos
    have h3 : Real.sqrt (p : ℝ) - 1 ≤ Real.sqrt ((p - 1 : ℕ) : ℝ) := by
      nlinarith [hs_sq, hs1_sq, hs_ge1, hs1_pos]
    linarith
  have hdiff : Real.sqrt (p : ℝ) - Real.sqrt ((p - 1 : ℕ) : ℝ) =
      1 / (Real.sqrt (p : ℝ) + Real.sqrt ((p - 1 : ℕ) : ℝ)) := by
    have hsum_pos : 0 < Real.sqrt (p : ℝ) + Real.sqrt ((p - 1 : ℕ) : ℝ) := by positivity
    rw [eq_div_iff hsum_pos.ne']
    nlinarith [hs_sq, hs1_sq]
  have hsum_le : Real.sqrt (p : ℝ) + Real.sqrt ((p - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
    have : Real.sqrt ((p - 1 : ℕ) : ℝ) ≤ Real.sqrt (p : ℝ) :=
      Real.sqrt_le_sqrt (by rw [hp1_eq]; linarith)
    linarith
  have hinv_diff : 1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ) ≥
      1 / (2 * (p : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)) := by
    have h1 : 1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ) =
        (Real.sqrt (p : ℝ) - Real.sqrt ((p - 1 : ℕ) : ℝ)) /
          (Real.sqrt ((p - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
      field_simp [hs_pos.ne', hs1_pos.ne']
    rw [h1, hdiff, div_div]
    apply one_div_le_one_div_of_le (by positivity)
    have : Real.sqrt ((p - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) *
        (Real.sqrt (p : ℝ) + Real.sqrt ((p - 1 : ℕ) : ℝ)) ≤
        Real.sqrt ((p - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) * (2 * Real.sqrt (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_le (by positivity)
    nlinarith [hs_sq]
  have hden : (p : ℝ) - 1 = Real.sqrt ((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ) := by
    nlinarith [hs1_sq]
  have hmain : Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      2 / ((p : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)) := by
    have hsub_pos : 0 < (p : ℝ) - 1 := by rw [← hp1_eq]; exact hp1_pos
    rw [div_le_div_iff₀ (mul_pos hp_pos hsub_pos) (mul_pos hp_pos hs1_pos)]
    have hmul := mul_le_mul_of_nonneg_right hlog_le (mul_pos hp_pos hs1_pos).le
    nlinarith only [hmul, hden, hp_pos]
  linarith [show 4 * (1 / (2 * (p : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ))) =
      2 / ((p : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ)) by field_simp [hp_pos.ne', hs1_pos.ne']; ring]

private lemma sum_geom_tail_le (p K : ℕ) (hp : 2 ≤ p) :
    (∑ m ∈ Icc 2 K, (1 : ℝ) / (p : ℝ) ^ m) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  by_cases hK : K < 2
  · have hempty : Icc 2 K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity
  · have hK2 : 2 ≤ K := by omega
    have hind : ∀ t : ℕ, (∑ m ∈ Icc 2 (t + 1), (1 : ℝ) / (p : ℝ) ^ m) =
        (1 / ((p : ℝ) * ((p : ℝ) - 1))) * (1 - 1 / (p : ℝ) ^ t) := by
      intro t
      induction t with
      | zero =>
        simp
      | succ n ih =>
        rw [show n + 1 + 1 = (n + 1) + 1 by omega,
          Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1 + 1), ih]
        have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
        have hp1_ne : (p : ℝ) - 1 ≠ 0 := hp1_pos.ne'
        have hpn_ne : (p : ℝ) ^ n ≠ 0 := pow_ne_zero n hp_ne
        rw [pow_succ, pow_succ]
        field_simp [hp_ne, hp1_ne, hpn_ne]
        ring
    have hKeq : K = (K - 1) + 1 := by omega
    rw [hKeq, hind (K - 1)]
    have hnn : 0 ≤ 1 / (p : ℝ) ^ (K - 1) := by positivity
    nlinarith [show 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) by positivity]

private lemma sum_nonprime_vonMangoldt_div_le (N : ℕ) :
    (∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ)) ≤ 4 := by
  classical
  let S : Finset ℕ := ((Icc 1 N).filter Nat.Prime).biUnion
    (fun p => (Icc 2 (Nat.log p N)).image (fun m => p ^ m))
  have hsub : (∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ)) ≤
      ∑ d ∈ S, Λ d / (d : ℝ) := by
    have hsub1 : (∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ)) =
        ∑ d ∈ ((Icc 1 N).filter (fun d => ¬ d.Prime)) ∩ S, Λ d / (d : ℝ) := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun d hd hnot => ?_
      have hd_mem := (mem_filter.mp hd).1
      have hd_np := (mem_filter.mp hd).2
      have hΛ0 : Λ d = 0 := by
        by_contra hne
        have hpp : IsPrimePow d := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne
        rw [isPrimePow_nat_iff] at hpp
        obtain ⟨p, m, hp, hm, rfl⟩ := hpp
        have hm2 : 2 ≤ m := by
          by_contra hm1
          have hm_eq : m = 1 := by omega
          rw [hm_eq, pow_one] at hd_np
          exact hd_np hp
        have hpN : p ≤ N := (Nat.le_self_pow (by omega) p).trans (mem_Icc.mp hd_mem).2
        have hmlog : m ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt (mem_Icc.mp hd_mem).2
        have hmemS : p ^ m ∈ S := by
          rw [mem_biUnion]
          exact ⟨p, mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le, hpN⟩, hp⟩,
            mem_image.mpr ⟨m, mem_Icc.mpr ⟨hm2, hmlog⟩, rfl⟩⟩
        exact hnot (mem_inter.mpr ⟨hd, hmemS⟩)
      simp [hΛ0]
    rw [hsub1]
    refine Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun d _ _ => ?_
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  have hbi : (∑ d ∈ S, Λ d / (d : ℝ)) =
      ∑ p ∈ (Icc 1 N).filter Nat.Prime,
        ∑ m ∈ Icc 2 (Nat.log p N), Λ (p ^ m) / ((p ^ m : ℕ) : ℝ) := by
    have hdisj : Set.PairwiseDisjoint (((Icc 1 N).filter Nat.Prime) : Set ℕ)
        (fun p => (Icc 2 (Nat.log p N)).image (fun m => p ^ m)) := by
      intro p₁ hp₁ p₂ hp₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨m₁, hm₁, rfl⟩ := mem_image.mp hx₁
      obtain ⟨m₂, hm₂, heq⟩ := mem_image.mp hx₂
      have hp1 : p₁.Prime := (mem_filter.mp hp₁).2
      have hp2 : p₂.Prime := (mem_filter.mp hp₂).2
      have hdvd : p₁ ∣ p₂ ^ m₂ := heq ▸ dvd_pow_self p₁ (by have := (mem_Icc.mp hm₁).1; omega)
      exact hne ((Nat.prime_dvd_prime_iff_eq hp1 hp2).mp (hp1.dvd_of_dvd_pow hdvd))
    rw [Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := (mem_filter.mp hp).2.two_le
    exact Finset.sum_image fun a _ b _ hab => Nat.pow_right_injective hp2 hab
  have hprimes : (∑ p ∈ (Icc 1 N).filter Nat.Prime,
      ∑ m ∈ Icc 2 (Nat.log p N), Λ (p ^ m) / ((p ^ m : ℕ) : ℝ)) ≤
      ∑ p ∈ Icc 2 N, 4 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) := by
    calc
      (∑ p ∈ (Icc 1 N).filter Nat.Prime,
          ∑ m ∈ Icc 2 (Nat.log p N), Λ (p ^ m) / ((p ^ m : ℕ) : ℝ))
          ≤ ∑ p ∈ (Icc 1 N).filter Nat.Prime,
              4 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hprime : p.Prime := (mem_filter.mp hp).2
        have hp2 : 2 ≤ p := hprime.two_le
        have heq : (∑ m ∈ Icc 2 (Nat.log p N), Λ (p ^ m) / ((p ^ m : ℕ) : ℝ)) =
            Real.log (p : ℝ) * ∑ m ∈ Icc 2 (Nat.log p N), (1 : ℝ) / (p : ℝ) ^ m := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hm0 : m ≠ 0 := by have := (mem_Icc.mp hm).1; omega
          rw [ArithmeticFunction.vonMangoldt_apply_pow hm0,
            ArithmeticFunction.vonMangoldt_apply_prime hprime, Nat.cast_pow]
          ring
        rw [heq]
        have hlog0 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
        calc Real.log (p : ℝ) * ∑ m ∈ Icc 2 (Nat.log p N), (1 : ℝ) / (p : ℝ) ^ m
            ≤ Real.log (p : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left (sum_geom_tail_le p (Nat.log p N) hp2) hlog0
          _ = Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
          _ ≤ 4 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) :=
              log_div_mul_pred_le p hp2
      _ ≤ ∑ p ∈ Icc 2 N, 4 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro p hp
          rw [mem_filter, mem_Icc] at hp
          exact mem_Icc.mpr ⟨hp.2.two_le, hp.1.2⟩
        · intro p hp _
          have hp2 : 2 ≤ p := (mem_Icc.mp hp).1
          have h1 : (0 : ℝ) < Real.sqrt ((p - 1 : ℕ) : ℝ) := by
            apply Real.sqrt_pos.mpr
            have : 1 ≤ p - 1 := by omega
            positivity
          have h2 : Real.sqrt ((p - 1 : ℕ) : ℝ) ≤ Real.sqrt (p : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le p 1)
          have h3 : 1 / Real.sqrt (p : ℝ) ≤ 1 / Real.sqrt ((p - 1 : ℕ) : ℝ) :=
            one_div_le_one_div_of_le h1 h2
          linarith
  have htele : (∑ p ∈ Icc 2 N, 4 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ))) ≤ 4 := by
    rw [← Finset.mul_sum]
    have ht : ∀ M : ℕ, (∑ p ∈ Icc 2 M, (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ))) ≤ 1 := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        by_cases hm : m = 0
        · subst hm; simp
        · have hm1 : 1 ≤ m := by omega
          have hform : ∀ t : ℕ, 1 ≤ t →
              (∑ p ∈ Icc 2 t, (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ))) =
                1 - 1 / Real.sqrt (t : ℝ) := by
            intro t ht
            induction t with
            | zero => omega
            | succ r ihr =>
              rcases eq_or_ne r 0 with rfl | hr
              · simp
              · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ r + 1), ihr (by omega)]
                have : r + 1 - 1 = r := by omega
                rw [this]
                ring
          rw [hform (m + 1) (by omega)]
          have : 0 ≤ 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
          linarith
    linarith [ht N]
  exact hsub.trans (hbi.le.trans (hprimes.trans htele))

private noncomputable def M1 (n : ℕ) : ℝ :=
  ∑ p ∈ (Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

private lemma mertens_first (N : ℕ) (hN : 1 ≤ N) :
    |M1 N - Real.log (N : ℝ)| ≤ Real.log 4 + 9 := by
  have hsplit : (∑ d ∈ Icc 1 N, Λ d / (d : ℝ)) =
      M1 N + ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime (fun d => Λ d / (d : ℝ))]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  have hnp_nn : 0 ≤ ∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) :=
    Finset.sum_nonneg fun d _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  have hnp_le : (∑ d ∈ (Icc 1 N).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ)) ≤ 4 :=
    sum_nonprime_vonMangoldt_div_le N
  have hm := abs_le.mp (mertens_vonMangoldt N hN)
  rw [abs_le]
  constructor <;> linarith

private lemma abel_sum_primes (B T : ℕ) (hB : 2 ≤ B) (hBT : B < T) :
    (∑ p ∈ (Ioc B T).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
      M1 T / Real.log (T : ℝ) - M1 B / Real.log ((B + 1 : ℕ) : ℝ) +
        ∑ n ∈ Ico (B + 1) T, M1 n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (M1 n - M1 (n - 1)) / Real.log (n : ℝ) = if n.Prime then (1 : ℝ) / (n : ℝ) else 0 := by
    intro n hn
    have hsub : M1 n - M1 (n - 1) = if n.Prime then Real.log (n : ℝ) / (n : ℝ) else 0 := by
      unfold M1
      have hne : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hne, Finset.sum_filter, Finset.sum_Icc_succ_top (by omega : 1 ≤ (n - 1) + 1),
        ← hne, ← Finset.sum_filter]
      ring
    rw [hsub]
    split_ifs with hp
    · have hlog : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      field_simp [hlog]
    · simp
  have hrec : ∀ t : ℕ, B < t →
      (∑ p ∈ (Ioc B t).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
        M1 t / Real.log (t : ℝ) - M1 B / Real.log ((B + 1 : ℕ) : ℝ) +
          ∑ n ∈ Ico (B + 1) t, M1 n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
    intro t ht
    induction t with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = B
      · subst hm
        have hIoc : Ioc m (m + 1) = {m + 1} := by
          ext x; simp only [mem_Ioc, mem_singleton]; omega
        rw [hIoc, Finset.sum_filter, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty,
          add_zero, ← hstep (m + 1) (by omega)]
        have : m + 1 - 1 = m := by omega
        rw [this]
        ring
      · have hBm : B < m := by omega
        have hIoc_succ : Ioc B (m + 1) = insert (m + 1) (Ioc B m) := by
          ext x; simp only [mem_Ioc, mem_insert]; omega
        have hnotmem : m + 1 ∉ Ioc B m := by simp
        rw [hIoc_succ, Finset.sum_filter, Finset.sum_insert hnotmem, ← Finset.sum_filter, ih hBm,
          Finset.sum_Ico_succ_top (by omega : B + 1 ≤ m)]
        have hst := hstep (m + 1) (by omega)
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub] at hst
        rw [← hst]
        ring
  exact hrec T hBT

private lemma log_log_diff_bounds (n : ℕ) (hn : 3 ≤ n) :
    (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) ≤
      Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ∧
    Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) ≤
      (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) +
        (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hu : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hv : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
  have huv : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log hnpos (by exact_mod_cast Nat.le_succ n)
  constructor
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hu hv)
    rw [Real.log_div hu.ne' hv.ne'] at h1
    have h2 : (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) =
        1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) := by
      field_simp [hv.ne']
    linarith
  · have h1 := Real.log_le_sub_one_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne'] at h1
    have hstep : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 := by
      rw [← Real.log_div hn1pos.ne' hnpos.ne']
      have hle := Real.log_le_sub_one_of_pos (div_pos hn1pos hnpos)
      have hdiv : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hnpos]
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
        push_cast
        linarith
      linarith
    have hdiff_nn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
      linarith [one_div_le_one_div_of_le hu huv]
    have hid : Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) - 1 -
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) =
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) *
          (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
      field_simp [hu.ne', hv.ne']
    have hmul : (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) *
        (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) ≤
        1 * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_right hstep hdiff_nn
    linarith

private lemma sum_inv_prime_band (B T : ℕ) (hB : 2 ≤ B) (hBT : B < T) :
    |(∑ p ∈ (Ioc B T).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
      (Real.log (Real.log (T : ℝ)) - Real.log (Real.log ((B + 1 : ℕ) : ℝ)))| ≤
        (3 * (Real.log 4 + 9) + 3) / Real.log 2 := by
  let C : ℝ := Real.log 4 + 9
  have hCpos : 0 < C := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [abel_sum_primes B T hB hBT]
  have hT2 : 2 ≤ T := by omega
  have hB1 : 3 ≤ B + 1 := by omega
  have hlogT_ge : Real.log 2 ≤ Real.log (T : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hT2)
  have hlogB1_ge : Real.log 2 ≤ Real.log ((B + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ B + 1))
  have hlogB_ge : Real.log 2 ≤ Real.log (B : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hB)
  have hbdT : |M1 T / Real.log (T : ℝ) - 1| ≤ C / Real.log 2 := by
    have hlogT_pos : 0 < Real.log (T : ℝ) := lt_of_lt_of_le hlog2 hlogT_ge
    rw [show M1 T / Real.log (T : ℝ) - 1 = (M1 T - Real.log (T : ℝ)) / Real.log (T : ℝ) by
      field_simp [hlogT_pos.ne']]
    rw [abs_div, abs_of_pos hlogT_pos]
    calc |M1 T - Real.log (T : ℝ)| / Real.log (T : ℝ)
        ≤ C / Real.log (T : ℝ) :=
          div_le_div_of_nonneg_right (mertens_first T (by omega)) hlogT_pos.le
      _ ≤ C / Real.log 2 :=
          div_le_div_of_nonneg_left hCpos.le hlog2 hlogT_ge
  have hbdB : |M1 B / Real.log ((B + 1 : ℕ) : ℝ) - 1| ≤ (C + 1) / Real.log 2 := by
    have hlogB1_pos : 0 < Real.log ((B + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlog2 hlogB1_ge
    rw [show M1 B / Real.log ((B + 1 : ℕ) : ℝ) - 1 =
        ((M1 B - Real.log (B : ℝ)) - (Real.log ((B + 1 : ℕ) : ℝ) - Real.log (B : ℝ))) /
          Real.log ((B + 1 : ℕ) : ℝ) by field_simp [hlogB1_pos.ne']; ring]
    rw [abs_div, abs_of_pos hlogB1_pos]
    have hdiffB : 0 ≤ Real.log ((B + 1 : ℕ) : ℝ) - Real.log (B : ℝ) ∧
        Real.log ((B + 1 : ℕ) : ℝ) - Real.log (B : ℝ) ≤ 1 := by
      have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
      have hB1pos : (0 : ℝ) < ((B + 1 : ℕ) : ℝ) := by positivity
      constructor
      · linarith [Real.log_le_log hBpos (by exact_mod_cast Nat.le_succ B : (B : ℝ) ≤ ((B + 1 : ℕ) : ℝ))]
      · rw [← Real.log_div hB1pos.ne' hBpos.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos hB1pos hBpos)
        have h2 : ((B + 1 : ℕ) : ℝ) / (B : ℝ) - 1 ≤ 1 := by
          rw [sub_le_iff_le_add, div_le_iff₀ hBpos]
          have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
          push_cast; linarith
        linarith
    have hnum : |(M1 B - Real.log (B : ℝ)) - (Real.log ((B + 1 : ℕ) : ℝ) - Real.log (B : ℝ))| ≤ C + 1 := by
      have h1 := abs_le.mp (mertens_first B (by omega))
      rw [abs_le]
      constructor <;> linarith
    calc |(M1 B - Real.log (B : ℝ)) - (Real.log ((B + 1 : ℕ) : ℝ) - Real.log (B : ℝ))| /
          Real.log ((B + 1 : ℕ) : ℝ)
        ≤ (C + 1) / Real.log ((B + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hlogB1_pos.le
      _ ≤ (C + 1) / Real.log 2 :=
          div_le_div_of_nonneg_left (by linarith) hlog2 hlogB1_ge
  have htele_inv : (∑ n ∈ Ico (B + 1) T,
      (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) =
      1 / Real.log ((B + 1 : ℕ) : ℝ) - 1 / Real.log (T : ℝ) := by
    have hrec : ∀ t : ℕ, B + 1 ≤ t →
        (∑ n ∈ Ico (B + 1) t, (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) =
          1 / Real.log ((B + 1 : ℕ) : ℝ) - 1 / Real.log (t : ℝ) := by
      intro t ht
      induction t with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = B
        · subst hm; simp
        · rw [Finset.sum_Ico_succ_top (by omega : B + 1 ≤ m), ih (by omega)]
          ring
    exact hrec T (by omega)
  have htele_ll : (∑ n ∈ Ico (B + 1) T,
      (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))) =
      Real.log (Real.log (T : ℝ)) - Real.log (Real.log ((B + 1 : ℕ) : ℝ)) := by
    have hrec : ∀ t : ℕ, B + 1 ≤ t →
        (∑ n ∈ Ico (B + 1) t,
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))) =
          Real.log (Real.log (t : ℝ)) - Real.log (Real.log ((B + 1 : ℕ) : ℝ)) := by
      intro t ht
      induction t with
      | zero => omega
      | succ m ih =>
        by_cases hm : m = B
        · subst hm; simp
        · rw [Finset.sum_Ico_succ_top (by omega : B + 1 ≤ m), ih (by omega)]
          ring
    exact hrec T (by omega)
  have hinv_le : 1 / Real.log ((B + 1 : ℕ) : ℝ) - 1 / Real.log (T : ℝ) ≤ 1 / Real.log 2 := by
    have h1 : 1 / Real.log ((B + 1 : ℕ) : ℝ) ≤ 1 / Real.log 2 :=
      one_div_le_one_div_of_le hlog2 hlogB1_ge
    have h2 : 0 ≤ 1 / Real.log (T : ℝ) := by
      have : 0 < Real.log (T : ℝ) := lt_of_lt_of_le hlog2 hlogT_ge
      positivity
    linarith
  have hsplit_sum :
      (∑ n ∈ Ico (B + 1) T, M1 n * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) =
      (∑ n ∈ Ico (B + 1) T,
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ)) +
      (∑ n ∈ Ico (B + 1) T,
        (M1 n - Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn3 : 3 ≤ n := by have := (mem_Ico.mp hn).1; omega
    have hu : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hv : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    field_simp [hu.ne', hv.ne']
    ring
  have herr_sum :
      |∑ n ∈ Ico (B + 1) T,
        (M1 n - Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| ≤
      C / Real.log 2 := by
    calc
      |∑ n ∈ Ico (B + 1) T,
          (M1 n - Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))|
          ≤ ∑ n ∈ Ico (B + 1) T,
              |(M1 n - Real.log (n : ℝ)) * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Ico (B + 1) T, C * (1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn3 : 3 ≤ n := by have := (mem_Ico.mp hn).1; omega
        have hu : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have huv : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
        have hnn : 0 ≤ 1 / Real.log (n : ℝ) - 1 / Real.log ((n + 1 : ℕ) : ℝ) := by
          linarith [one_div_le_one_div_of_le hu huv]
        rw [abs_mul, abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_right (mertens_first n (by omega)) hnn
      _ = C * (1 / Real.log ((B + 1 : ℕ) : ℝ) - 1 / Real.log (T : ℝ)) := by
        rw [← Finset.mul_sum, htele_inv]
      _ ≤ C * (1 / Real.log 2) := mul_le_mul_of_nonneg_left hinv_le hCpos.le
      _ = C / Real.log 2 := by ring
  have hmain_le :
      (∑ n ∈ Ico (B + 1) T,
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ)) ≤
      Real.log (Real.log (T : ℝ)) - Real.log (Real.log ((B + 1 : ℕ) : ℝ)) := by
    rw [← htele_ll]
    refine Finset.sum_le_sum fun n hn => ?_
    exact (log_log_diff_bounds n (by have := (mem_Ico.mp hn).1; omega)).1
  have hmain_ge :
      Real.log (Real.log (T : ℝ)) - Real.log (Real.log ((B + 1 : ℕ) : ℝ)) - 1 / Real.log 2 ≤
      ∑ n ∈ Ico (B + 1) T,
        (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ) := by
    have hsum_le :
        Real.log (Real.log (T : ℝ)) - Real.log (Real.log ((B + 1 : ℕ) : ℝ)) ≤
        (∑ n ∈ Ico (B + 1) T,
          (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) / Real.log ((n + 1 : ℕ) : ℝ)) +
        (1 / Real.log ((B + 1 : ℕ) : ℝ) - 1 / Real.log (T : ℝ)) := by
      rw [← htele_ll, ← htele_inv, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun n hn => ?_
      exact (log_log_diff_bounds n (by have := (mem_Ico.mp hn).1; omega)).2
    linarith
  rw [hsplit_sum]
  have h1 := abs_le.mp hbdT
  have h2 := abs_le.mp hbdB
  have h3 := abs_le.mp herr_sum
  have hadd : C / Real.log 2 + (C + 1) / Real.log 2 + C / Real.log 2 + 1 / Real.log 2 =
      (3 * C + 2) / Real.log 2 := by ring
  have h32 : (3 * C + 2) / Real.log 2 ≤ (3 * C + 3) / Real.log 2 :=
    div_le_div_of_nonneg_right (by linarith) hlog2.le
  rw [abs_le]
  constructor <;> linarith

private lemma nat_add_two_le_two_pow (r : ℕ) (hr : 3 ≤ r) : r + 2 ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 3
    · have : m = 2 := by omega
      subst this; decide
    · have h1 := ih (by omega)
      rw [pow_succ]
      omega

end OMA.Proof_Erdos726_erdos_726_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos726_erdos_726_R1_H1_R1.H2 := by
  intro ε hε
  let C0 : ℝ := (3 * (Real.log 4 + 9) + 3) / Real.log 2
  let c : ℝ := ε / 32
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let Ctot : ℝ := C0 + 3 + |Real.log (Real.log 2)| + |Real.log c| + 1
  obtain ⟨K0, hK0⟩ := exists_nat_gt (Real.exp (2 * Ctot / ε))
  refine ⟨max K0 625, ?_⟩
  intro k hk j
  dsimp only
  intro _hx
  have hk625 : 625 ≤ k := le_trans (le_max_right K0 625) hk
  have hkK0 : K0 ≤ k := le_trans (le_max_left K0 625) hk
  let x := 2 ^ k + j * (k + 1) ^ 2
  let B := (k + 3) ^ 4
  let T := 2 ^ (k.sqrt.sqrt ^ 3)
  let r := k.sqrt.sqrt
  have hr4_le : r ^ 4 ≤ k := by
    have h1 : r ^ 2 ≤ k.sqrt := by
      simpa [sq] using Nat.sqrt_le k.sqrt
    have h2 : k.sqrt ^ 2 ≤ k := by
      simpa [sq] using Nat.sqrt_le k
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ ≤ k.sqrt ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ k := h2
  have hk_lt_r4 : k < (r + 1) ^ 4 := by
    have h1 : k.sqrt < (r + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt k.sqrt
    have h2 : k < (k.sqrt + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt k
    calc k < (k.sqrt + 1) ^ 2 := h2
      _ ≤ ((r + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = (r + 1) ^ 4 := by ring
  have hr5 : 5 ≤ r := by
    by_contra hlt
    have hr4 : r ≤ 4 := by omega
    have : (r + 1) ^ 4 ≤ 5 ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  have hr3_le_k : r ^ 3 ≤ k := by
    calc r ^ 3 = r ^ 3 * 1 := (mul_one _).symm
      _ ≤ r ^ 3 * r := Nat.mul_le_mul_left _ (by omega)
      _ = r ^ 4 := by ring
      _ ≤ k := hr4_le
  have hTx : T ≤ x := by
    calc T = 2 ^ (r ^ 3) := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hr3_le_k
      _ ≤ x := Nat.le_add_right _ _
  have hBT : B < T := by
    have hk3 : k + 3 ≤ (r + 2) ^ 4 := by
      have : (r + 1) ^ 4 + 3 ≤ (r + 2) ^ 4 := by
        have h1 : (r + 2) ^ 4 = (r + 1) ^ 4 + 4 * (r + 1) ^ 3 + 6 * (r + 1) ^ 2 + 4 * (r + 1) + 1 := by
          ring
        nlinarith only [h1]
      omega
    have hB_le : B ≤ (r + 2) ^ 16 := by
      calc B = (k + 3) ^ 4 := rfl
        _ ≤ ((r + 2) ^ 4) ^ 4 := Nat.pow_le_pow_left hk3 4
        _ = (r + 2) ^ 16 := by ring
    have hpow16 : (r + 2) ^ 16 ≤ 2 ^ (16 * r) := by
      calc (r + 2) ^ 16 ≤ (2 ^ r) ^ 16 :=
            Nat.pow_le_pow_left
              (OMA.Proof_Erdos726_erdos_726_R1_H1_R1_H2.nat_add_two_le_two_pow r (by omega)) 16
        _ = 2 ^ (16 * r) := by rw [← pow_mul, mul_comm]
    have h16r : 16 * r < r ^ 3 := by
      have hr2 : 25 ≤ r ^ 2 := by nlinarith only [hr5]
      have : 16 * r < 25 * r := by omega
      have : 25 * r ≤ r ^ 2 * r := Nat.mul_le_mul_right r hr2
      have : r ^ 2 * r = r ^ 3 := by ring
      omega
    have hlt2 : 2 ^ (16 * r) < 2 ^ (r ^ 3) := Nat.pow_lt_pow_right (by decide) h16r
    exact lt_of_le_of_lt (hB_le.trans hpow16) hlt2
  have hB2 : 2 ≤ B := by
    have : 3 ^ 4 ≤ (k + 3) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  have hfilt : (Finset.range (x + 1)).filter (fun p : ℕ => p.Prime ∧ B < p ∧ p ≤ T) =
      (Finset.Ioc B T).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨_, hp, hBp, hpT⟩
      exact ⟨⟨hBp, hpT⟩, hp⟩
    · rintro ⟨⟨hBp, hpT⟩, hp⟩
      exact ⟨by omega, hp, hBp, hpT⟩
  rw [hfilt]
  have hband := OMA.Proof_Erdos726_erdos_726_R1_H1_R1_H2.sum_inv_prime_band B T hB2 hBT
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hrpos : (0 : ℝ) < (r : ℝ) := by positivity
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlogT_eq : Real.log (T : ℝ) = (r : ℝ) ^ 3 * Real.log 2 := by
    dsimp only [T]
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hllT_eq : Real.log (Real.log (T : ℝ)) = 3 * Real.log (r : ℝ) + Real.log (Real.log 2) := by
    rw [hlogT_eq, Real.log_mul (pow_ne_zero 3 hrpos.ne') hlog2_pos.ne', Real.log_pow]
    push_cast
    rfl
  have h3logr_le : 3 * Real.log (r : ℝ) ≤ (3 : ℝ) / 4 * Real.log (k : ℝ) := by
    have h4 : 4 * Real.log (r : ℝ) ≤ Real.log (k : ℝ) := by
      have := Real.log_le_log (pow_pos hrpos 4) (by exact_mod_cast hr4_le : (r : ℝ) ^ 4 ≤ (k : ℝ))
      rwa [Real.log_pow] at this
    linarith
  have h3logr_ge : (3 : ℝ) / 4 * Real.log (k : ℝ) - 3 ≤ 3 * Real.log (r : ℝ) := by
    have h4 : Real.log (k : ℝ) ≤ 4 * Real.log ((r + 1 : ℕ) : ℝ) := by
      have := Real.log_le_log hkpos
        (by exact_mod_cast hk_lt_r4.le : (k : ℝ) ≤ ((r + 1 : ℕ) : ℝ) ^ 4)
      rwa [Real.log_pow] at this
    have hr1 : Real.log ((r + 1 : ℕ) : ℝ) ≤ Real.log (r : ℝ) + 1 := by
      have hdiv : Real.log (((r + 1 : ℕ) : ℝ) / (r : ℝ)) ≤ ((r + 1 : ℕ) : ℝ) / (r : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (by positivity) hrpos)
      rw [Real.log_div (by positivity) hrpos.ne'] at hdiv
      have hle1 : ((r + 1 : ℕ) : ℝ) / (r : ℝ) - 1 ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ hrpos]
        have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
        push_cast; linarith
      linarith
    linarith
  have hllT_diff : |Real.log (Real.log (T : ℝ)) - (3 : ℝ) / 4 * Real.log (k : ℝ)| ≤
      3 + |Real.log (Real.log 2)| := by
    rw [hllT_eq]
    have h1 := neg_abs_le (Real.log (Real.log 2))
    have h2 := le_abs_self (Real.log (Real.log 2))
    rw [abs_le]
    constructor <;> linarith
  have hllB_nonneg : 0 ≤ Real.log (Real.log ((B + 1 : ℕ) : ℝ)) := by
    apply Real.log_nonneg
    have h3 : (3 : ℝ) ≤ ((B + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ B + 1)
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr (he.trans h3)
  have hlogB1_le : Real.log ((B + 1 : ℕ) : ℝ) ≤ 16 * Real.log (k : ℝ) := by
    have hB1_le : B + 1 ≤ k ^ 8 := by
      have hk2 : k + 3 ≤ 2 * k := by omega
      have h1 : B ≤ (2 * k) ^ 4 := Nat.pow_le_pow_left hk2 4
      have h2 : (2 * k) ^ 4 = 16 * k ^ 4 := by ring
      have h3 : 16 * k ^ 4 + 1 ≤ k ^ 4 * k ^ 4 := by
        have hk4 : 17 ≤ k ^ 4 := by
          have : 3 ^ 4 ≤ k ^ 4 := Nat.pow_le_pow_left (by omega) 4
          omega
        nlinarith only [hk4]
      have h4 : k ^ 4 * k ^ 4 = k ^ 8 := by ring
      omega
    have hlog := Real.log_le_log (by positivity)
      (by exact_mod_cast hB1_le : ((B + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 8)
    rw [Real.log_pow] at hlog
    push_cast at hlog ⊢
    linarith
  have hllB_le : Real.log (Real.log ((B + 1 : ℕ) : ℝ)) ≤
      (ε / 2) * Real.log (k : ℝ) + |Real.log c| := by
    have hlogB1_pos : 0 < Real.log ((B + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < B + 1))
    have h1 : Real.log (Real.log ((B + 1 : ℕ) : ℝ)) =
        Real.log (c * Real.log ((B + 1 : ℕ) : ℝ)) - Real.log c := by
      rw [Real.log_mul hc_pos.ne' hlogB1_pos.ne']; ring
    have h2 : Real.log (c * Real.log ((B + 1 : ℕ) : ℝ)) ≤ c * Real.log ((B + 1 : ℕ) : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (mul_pos hc_pos hlogB1_pos)
    have h3 : c * Real.log ((B + 1 : ℕ) : ℝ) ≤ (ε / 2) * Real.log (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlogB1_le hc_pos.le
      dsimp only [c] at this ⊢
      linarith
    have h4 : -Real.log c ≤ |Real.log c| := neg_le_abs (Real.log c)
    linarith
  have hCtot_bound : Ctot ≤ (ε / 2) * Real.log (k : ℝ) := by
    have hk_gt : Real.exp (2 * Ctot / ε) < (k : ℝ) :=
      lt_of_lt_of_le hK0 (by exact_mod_cast hkK0)
    have hlog_gt : 2 * Ctot / ε < Real.log (k : ℝ) :=
      (Real.lt_log_iff_exp_lt hkpos).mpr hk_gt
    have hmul := mul_lt_mul_of_pos_left hlog_gt (show 0 < ε / 2 by positivity)
    have : (ε / 2) * (2 * Ctot / ε) = Ctot := by field_simp [hε.ne']
    linarith
  have hb := abs_le.mp hband
  have ht := abs_le.mp hllT_diff
  rw [abs_le]
  constructor <;> linarith
