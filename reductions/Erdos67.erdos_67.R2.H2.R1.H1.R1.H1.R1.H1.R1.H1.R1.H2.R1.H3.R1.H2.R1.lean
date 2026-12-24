import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
# Reduction of MRT `eq:normclaim` (`...H3.R1.H2`)

Reduces the `S_cond`-restricted Halász bound at `t₁`:
`‖∑_{n ≤ u} 1_{S_cond}(n) f(n) n^{-i t₁}‖ ≤ C * u * (exp (-M₀ / 2) + (log X)^(-1/16))`
to two subgoals:
1. (`H1`) Euler-product upper bound for the `Y`-smooth Dirichlet series (`Y = exp (sqrt (log X))`):
   `‖∑_{a Y-smooth, a ∈ S_cond} h(a) a^{-(σ + iτ)}‖ ≤ C * log Y * exp (-D_{≤ Y}(τ) / 2)`.
2. (`H2`) `log(roughPart_Y)`-weighted Halász bound for `1_{S_cond}(n) h(n)`:
   given `H1`, `‖∑_{n ≤ u} 1_{S_cond}(n) h(n) * logRough_Y(n)‖ ≤ C * u * log u * (exp (-M₀ / 2) + (log X)^(-1/16))`.

`main` shifts `h(n) = f(n) n^{-i t₁}`, applies Abel summation to weight by `log n`,
splits `log n = logSmooth_Y(n) + logRough_Y(n)`, and bounds `∑_{n ≤ u} logSmooth_Y(n) ≪ u * log Y`
via dyadic Chebyshev `∑_{p ≤ Y} (log p) / p ≤ 16 * log Y`.
-/

open Finset Real
open scoped Classical BigOperators

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-- Pointwise Euler-product upper bound for the `Y`-smooth part of `1_{S_cond} h`. -/
def H1 : Prop :=
  ∃ C P₀ X₁ : ℝ, 1 ≤ C ∧ ∀ X P₁ Q₁ : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) →
    let Y : ℝ := Real.exp (Real.sqrt (Real.log X))
    let Scond : Set ℕ := {n | ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤ Y →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ (p : ℝ) ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    ∀ h : ℕ → ℂ, h 1 = 1 → (∀ m n : ℕ, h (m * n) = h m * h n) → (∀ n : ℕ, ‖h n‖ ≤ 1) →
    ∀ σ τ : ℝ, 1 + 1 / (2 * Real.log X) ≤ σ → σ ≤ 1 + 1 / (10 * Real.sqrt (Real.log X)) → |τ| ≤ X / 4 →
    let D_le : ℝ := ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
      (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ)
    ‖∑' a : ℕ, if 1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ Y) ∧ a ∈ Scond
        then h a * (a : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ))) else 0‖ ≤
      C * Real.log Y * Real.exp (-D_le / 2)

/-- `log(roughPart_Y)`-weighted Halász bound for `1_{S_cond} h`, assuming a `Y`-smooth Euler bound. -/
def H2 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ u : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → X / 2 ≤ u → u ≤ 2 * X →
    let Y : ℝ := Real.exp (Real.sqrt (Real.log X))
    let Scond : Set ℕ := {n | ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤ Y →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ (p : ℝ) ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    ∀ h : ℕ → ℂ, h 1 = 1 → (∀ m n : ℕ, h (m * n) = h m * h n) → (∀ n : ℕ, ‖h n‖ ≤ 1) →
    ∀ C₁ : ℝ, 1 ≤ C₁ →
    (∀ σ τ : ℝ, 1 + 1 / (2 * Real.log X) ≤ σ → σ ≤ 1 + 1 / (10 * Real.sqrt (Real.log X)) → |τ| ≤ X / 4 →
      let D_le : ℝ := ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
        (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ)
      ‖∑' a : ℕ, if 1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ Y) ∧ a ∈ Scond
          then h a * (a : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ))) else 0‖ ≤
        C₁ * Real.log Y * Real.exp (-D_le / 2)) →
    let M₀ : ℝ := ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 - (h p).re) / (p : ℝ)
    M₀ < (1 / 8 : ℝ) * Real.log (Real.log X) →
    (∀ τ : ℝ, |τ| ≤ X / 4 →
      M₀ ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ)) →
    ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
      Scond.indicator h n *
        ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
          (n.factorization p : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)‖ ≤
      C * C₁ * u * Real.log u * (Real.exp (-M₀ / 2) + 1 / Real.log X ^ (1 / 16 : ℝ))

section Helpers

private lemma prod_primes_Ioc_dvd_choose (m : ℕ) :
    ∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p ∣ Nat.choose (2 * m) m := by
  have hsq : ∀ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p ∣ Nat.choose (2 * m) m := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have h1 : p ∣ (2 * m).factorial := hp.2.dvd_factorial.2 hp.1.2
    have h2 : ¬ p ∣ m.factorial := fun h => by
      have := hp.2.dvd_factorial.1 h; omega
    have h3 : Nat.choose (2 * m) m * (m.factorial * m.factorial) = (2 * m).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      have hsub : 2 * m - m = m := by omega
      rw [hsub] at this
      linarith
    rw [← h3] at h1
    rcases hp.2.dvd_mul.1 h1 with h | h
    · exact h
    · exfalso; rcases hp.2.dvd_mul.1 h with h' | h' <;> exact h2 h'
  exact Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.mp hp).2.prime) hsq

private lemma sum_log_primes_Ioc_le (m : ℕ) :
    ∑ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, Real.log (p : ℝ) ≤ (2 * m : ℝ) * Real.log 2 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hpos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
    have hle_nat : ∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p ≤ Nat.choose (2 * m) m :=
      Nat.le_of_dvd hpos (prod_primes_Ioc_dvd_choose m)
    have hchoose_le : Nat.choose (2 * m) m ≤ 2 ^ (2 * m) := by
      have h := Nat.sum_range_choose (2 * m)
      have hmem : m ∈ Finset.range (2 * m + 1) := Finset.mem_range.2 (by omega)
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans h.le
    have hprod_le : ((∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
      exact_mod_cast hle_nat.trans hchoose_le
    have hprod_pos : (0 : ℝ) < ((∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      exact Finset.prod_pos fun p hp => by
        have := (Finset.mem_filter.mp hp).2.pos; positivity
    have hlog := Real.log_le_log hprod_pos hprod_le
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      have := (Finset.mem_filter.mp hp).2.pos; positivity), Real.log_pow] at hlog
    simpa [Nat.cast_mul] using hlog

private lemma sum_log_div_prime_le (Y : ℝ) (hY : 2 ≤ Y) :
    ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤ 8 * Real.log Y := by
  -- Dyadic blocks (2^k, 2^(k+1)] for k = 0..K where 2^K ≤ ⌊Y⌋₊ < 2^(K+1)
  set N : ℕ := ⌊Y⌋₊
  have hN2 : 2 ≤ N := Nat.le_floor (by exact_mod_cast hY)
  set K : ℕ := Nat.log 2 N
  have hK1 : 1 ≤ K := Nat.le_log_of_pow_le (by norm_num) (by simpa using hN2)
  have h2K_le : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_lt : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hsub : (Finset.Icc 1 N).filter Nat.Prime ⊆
      (Finset.range (K + 1)).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Icc] at hp
    have hp2 : 2 ≤ p := hp.2.two_le
    have hk : Nat.log 2 (p - 1) < K + 1 := by
      have hpN : p ≤ N := hp.1.2
      have h1 : p - 1 < 2 ^ (K + 1) := by omega
      exact (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr h1
    refine Finset.mem_biUnion.mpr ⟨Nat.log 2 (p - 1), Finset.mem_range.mpr hk, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, ?_⟩, hp.2⟩
    · have := Nat.pow_log_le_self 2 (show p - 1 ≠ 0 by omega); omega
    · have := Nat.lt_pow_succ_log_self (show 1 < 2 by norm_num) (p - 1)
      rw [pow_succ'] at this; omega
  have hsum_le : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      ∑ k ∈ Finset.range (K + 1),
        ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.range (K + 1)).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime),
            Real.log (p : ℝ) / (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => by
            have hp2 : (1 : ℝ) ≤ (p : ℝ) := by
              rw [Finset.mem_biUnion] at hp
              rcases hp with ⟨_, _, hpf⟩
              exact_mod_cast (Finset.mem_filter.mp hpf).2.one_lt.le
            exact div_nonneg (Real.log_nonneg hp2) (by linarith)
      _ = ∑ k ∈ Finset.range (K + 1),
            ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
          refine Finset.sum_biUnion fun a _ b _ hab => ?_
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hpa hpb
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hpa hpb
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · have hle : 2 * 2 ^ a ≤ 2 ^ b := by
              rw [← pow_succ']
              exact Nat.pow_le_pow_right (by norm_num) hlt
            omega
          · have hle : 2 * 2 ^ b ≤ 2 ^ a := by
              rw [← pow_succ']
              exact Nat.pow_le_pow_right (by norm_num) hgt
            omega
  have hblock : ∀ k : ℕ,
      ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        2 * Real.log 2 := by
    intro k
    have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    calc ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime,
            Real.log (p : ℝ) / ((2 ^ k : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
          have hp_gt : ((2 ^ k : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.1.1.le
          exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)) h2k_pos hp_gt
      _ = (∑ p ∈ (Finset.Ioc (2 ^ k) (2 * 2 ^ k)).filter Nat.Prime, Real.log (p : ℝ)) / ((2 ^ k : ℕ) : ℝ) := by
          rw [← Finset.sum_div]
      _ ≤ ((2 * (2 ^ k) : ℕ) : ℝ) * Real.log 2 / ((2 ^ k : ℕ) : ℝ) := by
          apply div_le_div_of_nonneg_right _ h2k_pos.le
          simpa [Nat.cast_mul] using sum_log_primes_Ioc_le (2 ^ k)
      _ = 2 * Real.log 2 := by
          push_cast; field_simp [h2k_pos.ne']
  have hK_log : ((K + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log Y := by
    have h1 : (2 : ℝ) ^ K ≤ Y := by
      calc (2 : ℝ) ^ K = ((2 ^ K : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ (N : ℝ) := by exact_mod_cast h2K_le
        _ ≤ Y := Nat.floor_le (by linarith)
    have h2 : (K : ℝ) * Real.log 2 ≤ Real.log Y := by
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at this
    have h3 : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
    push_cast; linarith
  calc ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
      ≤ ∑ _k ∈ Finset.range (K + 1), (2 * Real.log 2) :=
        hsum_le.trans (Finset.sum_le_sum fun k _ => hblock k)
    _ = ((K + 1 : ℕ) : ℝ) * (2 * Real.log 2) := by simp
    _ = 2 * (((K + 1 : ℕ) : ℝ) * Real.log 2) := by ring
    _ ≤ 2 * (2 * Real.log Y) := mul_le_mul_of_nonneg_left hK_log (by norm_num)
    _ ≤ 8 * Real.log Y := by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ Y)]

private lemma log_eq_sum_factorization (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
  have hprod := Nat.factorization_prod_pow_eq_self (show n ≠ 0 by omega)
  have hcast : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    conv_lhs => rw [← hprod]
    rw [Finsupp.prod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow]
  rw [hcast, Real.log_prod (fun p hp => by
    have := (Nat.mem_primeFactors.mp hp).1.pos; positivity)]
  refine Finset.sum_congr rfl fun p _ => Real.log_pow (p : ℝ) (n.factorization p)

private lemma sum_factorization_le (N p : ℕ) (hp : p.Prime) :
    (∑ n ∈ Finset.Icc 1 N, (n.factorization p : ℝ)) ≤ 2 * (N : ℝ) / (p : ℝ) := by
  have hp2 : 2 ≤ p := hp.two_le
  -- n.factorization p = #{k ∈ Icc 1 N | p^k ∣ n}
  have hfac_eq : ∀ n ∈ Finset.Icc 1 N,
      n.factorization p = ((Finset.Icc 1 N).filter (fun k => p ^ k ∣ n)).card := by
    intro n hn
    have hn0 : n ≠ 0 := by simp only [Finset.mem_Icc] at hn; omega
    have hleN : n.factorization p ≤ N := by
      have h1 : p ^ n.factorization p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.ordProj_dvd n p)
      have h2 : n.factorization p < p ^ n.factorization p := Nat.lt_pow_self hp.one_lt
      simp only [Finset.mem_Icc] at hn; omega
    have hset : (Finset.Icc 1 N).filter (fun k => p ^ k ∣ n) = Finset.Icc 1 (n.factorization p) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hk1, _⟩, hdvd⟩
        exact ⟨hk1, (hp.pow_dvd_iff_le_factorization hn0).mp hdvd⟩
      · rintro ⟨hk1, hkle⟩
        exact ⟨⟨hk1, hkle.trans hleN⟩, (hp.pow_dvd_iff_le_factorization hn0).mpr hkle⟩
    rw [hset, Nat.card_Icc]; omega
  have hswap : (∑ n ∈ Finset.Icc 1 N, (n.factorization p : ℝ)) =
      ∑ k ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun n => p ^ k ∣ n)).card : ℝ) := by
    have hnat : ∑ n ∈ Finset.Icc 1 N, n.factorization p =
        ∑ k ∈ Finset.Icc 1 N, ((Finset.Icc 1 N).filter (fun n => p ^ k ∣ n)).card := by
      calc ∑ n ∈ Finset.Icc 1 N, n.factorization p
          = ∑ n ∈ Finset.Icc 1 N, ((Finset.Icc 1 N).filter (fun k => p ^ k ∣ n)).card :=
            Finset.sum_congr rfl hfac_eq
        _ = ∑ n ∈ Finset.Icc 1 N, ∑ k ∈ Finset.Icc 1 N, (if p ^ k ∣ n then 1 else 0) := by
            refine Finset.sum_congr rfl fun n _ => ?_; rw [Finset.card_filter]
        _ = ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (if p ^ k ∣ n then 1 else 0) :=
            Finset.sum_comm
        _ = ∑ k ∈ Finset.Icc 1 N, ((Finset.Icc 1 N).filter (fun n => p ^ k ∣ n)).card := by
            refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.card_filter]
    exact_mod_cast hnat
  rw [hswap]
  have hcard_le : ∀ k ∈ Finset.Icc 1 N,
      (((Finset.Icc 1 N).filter (fun n => p ^ k ∣ n)).card : ℝ) ≤ (N : ℝ) / ((p : ℝ) ^ k) := by
    intro k _
    have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
    have hnat : ((Finset.Icc 1 N).filter (fun n => p ^ k ∣ n)).card ≤ N / p ^ k := by
      have hinj : ∀ n ∈ (Finset.Icc 1 N).filter (fun n => p ^ k ∣ n),
          n / p ^ k ∈ Finset.Icc 1 (N / p ^ k) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        rcases hn.2 with ⟨m, rfl⟩
        have hm1 : 1 ≤ m := by
          by_contra hm0; push Not at hm0; interval_cases m; simp at hn
        rw [Nat.mul_div_cancel_left m hpk_pos]
        exact ⟨hm1, (Nat.le_div_iff_mul_le hpk_pos).mpr (by rw [mul_comm]; exact hn.1.2)⟩
      have hcard := Finset.card_le_card_of_injOn (fun n => n / p ^ k) hinj (by
        intro a ha b hb hab
        simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
        rcases ha.2 with ⟨ma, rfl⟩; rcases hb.2 with ⟨mb, rfl⟩
        dsimp only at hab
        rw [Nat.mul_div_cancel_left ma hpk_pos, Nat.mul_div_cancel_left mb hpk_pos] at hab
        exact congr_arg (p ^ k * ·) hab)
      have hcard_Icc : (Finset.Icc 1 (N / p ^ k)).card = N / p ^ k := by
        simp only [Nat.card_Icc, Nat.add_sub_cancel]
      rwa [hcard_Icc] at hcard
    calc (((Finset.Icc 1 N).filter (fun n => p ^ k ∣ n)).card : ℝ)
        ≤ ((N / p ^ k : ℕ) : ℝ) := by exact_mod_cast hnat
      _ ≤ (N : ℝ) / ((p ^ k : ℕ) : ℝ) := Nat.cast_div_le
      _ = (N : ℝ) / (p : ℝ) ^ k := by push_cast; rfl
  have hgeom : ∑ k ∈ Finset.Icc 1 N, (1 / (p : ℝ)) ^ k ≤ 2 / (p : ℝ) := by
    have hp1 : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
      apply one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp2)
    have hsum_range : ∑ k ∈ Finset.Icc 1 N, (1 / (p : ℝ)) ^ k =
        (1 / (p : ℝ)) * ∑ j ∈ Finset.range N, (1 / (p : ℝ)) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk
        rw [← pow_succ', Nat.sub_add_cancel hk.1]
    rw [hsum_range, geom_sum_eq (by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      exact ne_of_lt (by rw [div_lt_one (by positivity)]; linarith))]
    have hden_ge : 1 / 2 ≤ 1 - 1 / (p : ℝ) := by linarith
    have hnum_le : 1 - (1 / (p : ℝ)) ^ N ≤ 1 := by
      have : 0 ≤ (1 / (p : ℝ)) ^ N := by positivity
      linarith
    have hfrac : ((1 / (p : ℝ)) ^ N - 1) / (1 / (p : ℝ) - 1) ≤ 2 := by
      have heq : ((1 / (p : ℝ)) ^ N - 1) / (1 / (p : ℝ) - 1) =
          (1 - (1 / (p : ℝ)) ^ N) / (1 - 1 / (p : ℝ)) := by
        rw [← neg_div_neg_eq]; ring_nf
      rw [heq]
      calc (1 - (1 / (p : ℝ)) ^ N) / (1 - 1 / (p : ℝ))
          ≤ 1 / (1 / 2) := div_le_div₀ zero_le_one hnum_le (by norm_num) hden_ge
        _ = 2 := by norm_num
    calc (1 / (p : ℝ)) * (((1 / (p : ℝ)) ^ N - 1) / (1 / (p : ℝ) - 1))
        ≤ (1 / (p : ℝ)) * 2 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 2 / (p : ℝ) := by ring
  calc ∑ k ∈ Finset.Icc 1 N, (((Finset.Icc 1 N).filter (fun n => p ^ k ∣ n)).card : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 N, (N : ℝ) / (p : ℝ) ^ k := Finset.sum_le_sum hcard_le
    _ = (N : ℝ) * ∑ k ∈ Finset.Icc 1 N, (1 / (p : ℝ)) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [one_div_pow, mul_one_div]
    _ ≤ (N : ℝ) * (2 / (p : ℝ)) := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg N)
    _ = 2 * (N : ℝ) / (p : ℝ) := by ring

private lemma sum_log_smooth_le (N : ℕ) (Y : ℝ) (hY : 2 ≤ Y) :
    ∑ n ∈ Finset.Icc 1 N,
      ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y),
        (n.factorization p : ℝ) * Real.log (p : ℝ) ≤
      16 * (N : ℝ) * Real.log Y := by
  let Pset := (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime
  have hswap : ∑ n ∈ Finset.Icc 1 N,
        ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y),
          (n.factorization p : ℝ) * Real.log (p : ℝ) =
      ∑ p ∈ Pset, Real.log (p : ℝ) * ∑ n ∈ Finset.Icc 1 N, (n.factorization p : ℝ) := by
    have hinner : ∀ n ∈ Finset.Icc 1 N,
        ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y),
          (n.factorization p : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ Pset, (n.factorization p : ℝ) * Real.log (p : ℝ) := by
      intro n hn
      have hn0 : n ≠ 0 := by simp only [Finset.mem_Icc] at hn; omega
      refine Finset.sum_subset ?_ fun p hp hnot => ?_
      · intro p hp
        have hp' := Finset.mem_filter.mp hp
        have hpf := Nat.mem_primeFactors.mp hp'.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpf.1.pos, Nat.le_floor hp'.2⟩, hpf.1⟩
      · have hp_mem := Finset.mem_filter.mp hp
        have hpY : (p : ℝ) ≤ Y := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hp_mem.1).2
        have hndvd : ¬ p ∣ n := fun hd =>
          hnot (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_mem.2, hd, hn0⟩, hpY⟩)
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd]; simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => mul_comm _ _
  rw [hswap]
  calc ∑ p ∈ Pset, Real.log (p : ℝ) * ∑ n ∈ Finset.Icc 1 N, (n.factorization p : ℝ)
      ≤ ∑ p ∈ Pset, Real.log (p : ℝ) * (2 * (N : ℝ) / (p : ℝ)) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpp : p.Prime := (Finset.mem_filter.mp hp).2
        exact mul_le_mul_of_nonneg_left (sum_factorization_le N p hpp)
          (Real.log_nonneg (by exact_mod_cast hpp.one_lt.le))
    _ = 2 * (N : ℝ) * ∑ p ∈ Pset, Real.log (p : ℝ) / (p : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ 2 * (N : ℝ) * (8 * Real.log Y) :=
        mul_le_mul_of_nonneg_left (sum_log_div_prime_le Y hY) (by positivity)
    _ = 16 * (N : ℝ) * Real.log Y := by ring

private lemma abel_log_diff_le (u : ℝ) (hu : 1 ≤ u) (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * (Real.log u : ℂ) -
      ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n * (Real.log (n : ℝ) : ℂ)‖ ≤ 2 * u := by
  have h1 : (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n) * (Real.log u : ℂ) -
      ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n * (Real.log (n : ℝ) : ℂ) =
      ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n * ((Real.log u - Real.log (n : ℝ) : ℝ) : ℂ) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => by push_cast; ring
  rw [h1]
  have htri : ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n * ((Real.log u - Real.log (n : ℝ) : ℝ) : ℂ)‖ ≤
      ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (Real.log u - Real.log (n : ℝ)) := by
    calc ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, a n * ((Real.log u - Real.log (n : ℝ) : ℝ) : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ‖a n * ((Real.log u - Real.log (n : ℝ) : ℝ) : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (Real.log u - Real.log (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          simp only [Finset.mem_Icc] at hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn.1
          have hnu : (n : ℝ) ≤ u := (Nat.le_floor_iff (by linarith)).mp hn.2
          have hnn : 0 ≤ Real.log u - Real.log (n : ℝ) := sub_nonneg.mpr (Real.log_le_log hn_pos hnu)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
          exact mul_le_of_le_one_left hnn (ha n)
  -- Bound ∑_{n=1}^N (log u - log n) ≤ 2 u using log(u/n) ≤ u/n? No, use ∫_1^N log x dx ≤ ∑_{n=1}^N log n!
  set N : ℕ := ⌊u⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hu)
  have hNu : (N : ℝ) ≤ u := Nat.floor_le (by linarith)
  have huN1 : u < (N : ℝ) + 1 := Nat.lt_floor_add_one u
  have hsum_log_all : ∀ M : ℕ, 1 ≤ M →
      (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) ≤ ∑ n ∈ Finset.Icc 1 M, Real.log (n : ℝ) := by
    intro M
    induction M with
    | zero => intro h0; omega
    | succ m ih =>
      intro _
      by_cases hm : m = 0
      · subst hm; simp
      · have hm1 : 1 ≤ m := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hstep : ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) -
            ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) ≤ Real.log ((m + 1 : ℕ) : ℝ) := by
          have hlog1 : Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ 1 / (m : ℝ) := by
            have := Real.log_le_sub_one_of_pos (show 0 < ((m + 1 : ℕ) : ℝ) / (m : ℝ) by positivity)
            have heq : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
              push_cast; field_simp [hm_pos.ne']; ring
            linarith
          have hmul := mul_le_mul_of_nonneg_left hlog1 hm_pos.le
          rw [Real.log_div (by positivity) hm_pos.ne'] at hmul
          have h1 : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp [hm_pos.ne']
          push_cast at hmul ⊢; linarith
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        linarith [ih hm1]
  have hsum_log : (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) :=
    hsum_log_all N hN1
  have hlog_uN : (N : ℝ) * (Real.log u - Real.log (N : ℝ)) ≤ 1 := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    have h1 : Real.log (u / (N : ℝ)) ≤ u / (N : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by linarith) hN_pos.ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hN_pos.le
    have h3 : (N : ℝ) * (u / (N : ℝ) - 1) = u - (N : ℝ) := by field_simp [hN_pos.ne']
    linarith
  have hsum_sub : ∑ n ∈ Finset.Icc 1 N, (Real.log u - Real.log (n : ℝ)) =
      (N : ℝ) * Real.log u - ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
    simp [show N + 1 - 1 = N by omega]
  rw [hsum_sub] at htri
  linarith

end Helpers

theorem main : H1 → H2 →
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2
  obtain ⟨C₁, P₀₁, X₁₁, hC₁_pos, hH1⟩ := h1
  obtain ⟨C₂, P₀₂, X₁₂, hC₂_pos, hH2⟩ := h2
  refine ⟨4 * (C₂ * C₁) + 64, max (max P₀₁ P₀₂) 2, max (max X₁₁ X₁₂) (Real.exp 16), by positivity, ?_⟩
  intro X P₁ Q₁ u hX hP₁ hlogQ hP₁Q₁ hQ₁ hu_lo hu_hi Scond f hf1 hfmul hfbnd t₁ ht₁ M₀ hM₀_lt hM₀_min
  have hX_ge1 : X₁₁ ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX_ge2 : X₁₂ ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX_e16 : Real.exp 16 ≤ X := (le_max_right _ _).trans hX
  have hP₀_le1 : P₀₁ ≤ P₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans hP₁
  have hP₀_le2 : P₀₂ ≤ P₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans hP₁
  have hlogX_ge16 : 16 ≤ Real.log X := by
    rw [← Real.log_exp 16]; exact Real.log_le_log (Real.exp_pos 16) hX_e16
  have hlogX_pos : 0 < Real.log X := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 16) hX_e16
  have hu_pos : 0 < u := by linarith
  have hu_ge1 : 1 ≤ u := by
    have : (16 : ℝ) ≤ X := by linarith [Real.add_one_le_exp (16 : ℝ)]
    linarith
  have hlogu_ge : (1 / 2 : ℝ) * Real.log X ≤ Real.log u := by
    have h1 : Real.log (X / 2) ≤ Real.log u := Real.log_le_log (by linarith) hu_lo
    rw [Real.log_div hX_pos.ne' (by norm_num)] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlogu_le : Real.log u ≤ 2 * Real.log X := by
    have h1 : Real.log u ≤ Real.log (2 * X) := Real.log_le_log hu_pos hu_hi
    rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlogu_pos : 0 < Real.log u := by linarith
  -- Define shifted completely multiplicative function h(n) = f(n) * n^(-I * t₁)
  let h : ℕ → ℂ := fun n => if n = 0 then 0 else f n * (n : ℂ) ^ (-Complex.I * (t₁ : ℂ))
  have hh1 : h 1 = 1 := by simp [h, hf1]
  have hhmul : ∀ m n : ℕ, h (m * n) = h m * h n := by
    intro m n
    by_cases hm : m = 0
    · simp [h, hm]
    by_cases hn : n = 0
    · simp [h, hn]
    have hmn : m * n ≠ 0 := mul_ne_zero hm hn
    simp only [h, if_neg hm, if_neg hn, if_neg hmn, hfmul, Nat.cast_mul]
    rw [← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
        Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring
  have hhbnd : ∀ n : ℕ, ‖h n‖ ≤ 1 := by
    intro n
    by_cases hn : n = 0
    · simp [h, hn]
    simp only [h, if_neg hn, norm_mul]
    have hnp : ‖(n : ℂ) ^ (-Complex.I * (t₁ : ℂ))‖ = 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      simp
    rw [hnp, mul_one]; exact hfbnd n
  have hhp_eq : ∀ p : ℕ, p.Prime →
      h p = f p * Complex.exp (-Complex.I * (t₁ : ℂ) * Real.log (p : ℝ)) := by
    intro p hp
    simp only [h, if_neg hp.ne_zero]
    congr 1
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero),
        ← Complex.ofReal_natCast p, ← Complex.ofReal_log (Nat.cast_nonneg p)]
    congr 1; ring
  have hM₀_eq : (∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 - (h p).re) / (p : ℝ)) = M₀ := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hhp_eq p (Finset.mem_filter.mp hp).2]
  have hM₀_shift : ∀ τ : ℝ, |τ| ≤ X / 4 →
      M₀ ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ) := by
    intro τ hτ
    have ht_le : |t₁ + τ| ≤ X := by
      calc |t₁ + τ| ≤ |t₁| + |τ| := abs_add_le t₁ τ
        _ ≤ 3 * X / 4 + X / 4 := add_le_add ht₁ hτ
        _ = X := by ring
    have hmin := hM₀_min (t₁ + τ) ht_le
    refine hmin.trans_eq (Finset.sum_congr rfl fun p hp => ?_)
    have hexp : Complex.exp (-Complex.I * ((t₁ + τ : ℝ) : ℂ) * (Real.log (p : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (t₁ : ℂ) * (Real.log (p : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (τ : ℂ) * (Real.log (p : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; rw [Complex.ofReal_add]; ring
    rw [hhp_eq p (Finset.mem_filter.mp hp).2]
    congr 3
    rw [mul_assoc (f p), ← hexp]
  -- Apply H1 and H2 to h
  have hEuler := hH1 X P₁ Q₁ hX_ge1 hP₀_le1 hlogQ hP₁Q₁ hQ₁ h hh1 hhmul hhbnd
  have hrough := hH2 X P₁ Q₁ u hX_ge2 hP₀_le2 hlogQ hP₁Q₁ hQ₁ hu_lo hu_hi h hh1 hhmul hhbnd
    C₁ hC₁_pos hEuler (by rwa [hM₀_eq]) (fun τ hτ => by rw [hM₀_eq]; exact hM₀_shift τ hτ)
  rw [hM₀_eq] at hrough
  set Y : ℝ := Real.exp (Real.sqrt (Real.log X))
  have hY_ge2 : 2 ≤ Y := by
    have hsq : 4 ≤ Real.sqrt (Real.log X) := by
      rw [show (4 : ℝ) = Real.sqrt 16 by norm_num]; exact Real.sqrt_le_sqrt hlogX_ge16
    have : (4 : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) := by
      linarith [Real.add_one_le_exp (Real.sqrt (Real.log X))]
    linarith
  have hlogY : Real.log Y = Real.sqrt (Real.log X) := Real.log_exp _
  -- Match Scond.indicator f n * n^(-I * t₁) = Scond.indicator h n for n ∈ Icc 1 ⌊u⌋₊
  have hind_eq : ∀ n ∈ Finset.Icc 1 ⌊u⌋₊,
      Scond.indicator f n * (n : ℂ) ^ (-Complex.I * (t₁ : ℂ)) = Scond.indicator h n := by
    intro n hn
    have hn0 : n ≠ 0 := by simp only [Finset.mem_Icc] at hn; omega
    by_cases hS : n ∈ Scond
    · simp [Set.indicator_of_mem hS, h, hn0]
    · simp [Set.indicator_of_notMem hS]
  rw [Finset.sum_congr rfl hind_eq]
  -- Split log n = logSmooth + logRough
  have hsplit : ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n * (Real.log (n : ℝ) : ℂ) =
      (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n *
        ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y),
          (n.factorization p : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)) +
      (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n *
        ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
          (n.factorization p : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [log_eq_sum_factorization n hn1]
    have hpart := (Finset.sum_filter_add_sum_filter_not n.primeFactors (fun p : ℕ => (p : ℝ) ≤ Y)
      (fun p => (n.factorization p : ℝ) * Real.log (p : ℝ))).symm
    simp only [not_le] at hpart
    rw [hpart, Complex.ofReal_add, mul_add]
  have hsmooth_bnd : ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n *
      ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y),
        (n.factorization p : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)‖ ≤ 16 * u * Real.log Y := by
    calc ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n *
            ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y),
              (n.factorization p : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, ‖Scond.indicator h n *
            ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y),
              (n.factorization p : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
            ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y),
              (n.factorization p : ℝ) * Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun n _ => ?_
          have hnn : 0 ≤ ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Y),
              (n.factorization p : ℝ) * Real.log (p : ℝ) :=
            Finset.sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _)
              (Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1.one_lt.le))
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
          have hind_le : ‖Scond.indicator h n‖ ≤ 1 := by
            by_cases hS : n ∈ Scond
            · rw [Set.indicator_of_mem hS]; exact hhbnd n
            · rw [Set.indicator_of_notMem hS, norm_zero]; exact zero_le_one
          exact mul_le_of_le_one_left hnn hind_le
      _ ≤ 16 * (⌊u⌋₊ : ℝ) * Real.log Y := sum_log_smooth_le ⌊u⌋₊ Y hY_ge2
      _ ≤ 16 * u * Real.log Y := by
          have hfl : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_pos.le
          have hlogY_nn : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
          nlinarith
  have habel := abel_log_diff_le u hu_ge1 (Scond.indicator h) (fun n => by
    by_cases hS : n ∈ Scond
    · rw [Set.indicator_of_mem hS]; exact hhbnd n
    · rw [Set.indicator_of_notMem hS, norm_zero]; exact zero_le_one)
  have htot_mul : ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n‖ * Real.log u ≤
      C₂ * C₁ * u * Real.log u * (Real.exp (-M₀ / 2) + 1 / Real.log X ^ (1 / 16 : ℝ)) +
        16 * u * Real.log Y + 2 * u := by
    have hnorm_mul : ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n) * (Real.log u : ℂ)‖ =
        ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n‖ * Real.log u := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogu_pos.le]
    rw [← hnorm_mul]
    have htri1 : ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n) * (Real.log u : ℂ)‖ ≤
        ‖(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n) * (Real.log u : ℂ) -
          ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n * (Real.log (n : ℝ) : ℂ)‖ +
        ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n * (Real.log (n : ℝ) : ℂ)‖ := by
      simpa [sub_add_cancel] using norm_add_le
        ((∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n) * (Real.log u : ℂ) -
          ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n * (Real.log (n : ℝ) : ℂ))
        (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n * (Real.log (n : ℝ) : ℂ))
    have htri2 : ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n * (Real.log (n : ℝ) : ℂ)‖ ≤
        16 * u * Real.log Y +
        C₂ * C₁ * u * Real.log u * (Real.exp (-M₀ / 2) + 1 / Real.log X ^ (1 / 16 : ℝ)) := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add hsmooth_bnd hrough)
    linarith
  -- Divide by log u and absorb (16 * log Y + 2) / log u ≤ 64 / (log X)^(1/16)
  rw [← le_div_iff₀ hlogu_pos] at htot_mul
  have herr_le : (16 * u * Real.log Y + 2 * u) / Real.log u ≤
      64 * u * (1 / Real.log X ^ (1 / 16 : ℝ)) := by
    have hsq_le : Real.sqrt (Real.log X) ≤ Real.log X / Real.log X ^ (1 / 16 : ℝ) := by
      rw [Real.sqrt_eq_rpow, le_div_iff₀ (Real.rpow_pos_of_pos hlogX_pos _),
          ← Real.rpow_add hlogX_pos]
      conv_rhs => rw [← Real.rpow_one (Real.log X)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h1_le : 1 ≤ Real.sqrt (Real.log X) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_le_sqrt (by linarith)
    have hnum : 16 * u * Real.log Y + 2 * u ≤ 32 * u * (Real.log X / Real.log X ^ (1 / 16 : ℝ)) := by
      rw [hlogY]
      have : 16 * u * Real.sqrt (Real.log X) + 2 * u ≤ 32 * u * Real.sqrt (Real.log X) := by nlinarith
      calc 16 * u * Real.sqrt (Real.log X) + 2 * u
          ≤ 32 * u * Real.sqrt (Real.log X) := this
        _ ≤ 32 * u * (Real.log X / Real.log X ^ (1 / 16 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq_le (by positivity)
    calc (16 * u * Real.log Y + 2 * u) / Real.log u
        ≤ (32 * u * (Real.log X / Real.log X ^ (1 / 16 : ℝ))) / ((1 / 2 : ℝ) * Real.log X) :=
          div_le_div₀ (by positivity) hnum (by positivity) hlogu_ge
      _ = 64 * u * (1 / Real.log X ^ (1 / 16 : ℝ)) := by
          field_simp [hlogX_pos.ne', (Real.rpow_pos_of_pos hlogX_pos _).ne']; ring
  have hmain_div : (C₂ * C₁ * u * Real.log u * (Real.exp (-M₀ / 2) + 1 / Real.log X ^ (1 / 16 : ℝ)) +
      16 * u * Real.log Y + 2 * u) / Real.log u =
      C₂ * C₁ * u * (Real.exp (-M₀ / 2) + 1 / Real.log X ^ (1 / 16 : ℝ)) +
      (16 * u * Real.log Y + 2 * u) / Real.log u := by
    field_simp [hlogu_pos.ne']; ring
  rw [hmain_div] at htot_mul
  have hexp_nn : 0 ≤ Real.exp (-M₀ / 2) := (Real.exp_pos _).le
  have hpow_nn : 0 ≤ 1 / Real.log X ^ (1 / 16 : ℝ) := by positivity
  have hCCu_nn : 0 ≤ C₂ * C₁ * u := by positivity
  calc ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Scond.indicator h n‖
      ≤ C₂ * C₁ * u * (Real.exp (-M₀ / 2) + 1 / Real.log X ^ (1 / 16 : ℝ)) +
        64 * u * (1 / Real.log X ^ (1 / 16 : ℝ)) := by linarith
    _ ≤ (4 * (C₂ * C₁) + 64) * u * (Real.exp (-M₀ / 2) + 1 / Real.log X ^ (1 / 16 : ℝ)) := by
        nlinarith [hCCu_nn, hu_pos, hexp_nn, hpow_nn]

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
