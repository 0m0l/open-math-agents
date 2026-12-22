import OMAReductions.R_Erdos423_erdos_423_R3
import Mathlib

-- Step Erdos423.erdos_423.R3.H1
-- Credit: @YevhenDiachenko0
-- Proof: a second-moment count. Pick odd primes P with mu = sum 1/p large (the prime reciprocal
-- series diverges). Let X(m) count the p in P dividing m. Over 1..N the sum of X is at least
-- N mu - |P| and the sum of X^2 is at most N mu^2 + N mu, so the sum of (X - mu)^2 is at most
-- 2 N mu once N is at least 2|P|. On the bad set X is at most 1, so each bad m contributes at
-- least (mu - 1)^2, which gives at most 8 N / mu bad m. This follows the sieve sketch in the
-- docstring of the parent reduction.

namespace OMA.P_Erdos423R3H1

open Finset Filter
open scoped Classical

lemma exists_P (T : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 2 < p) ∧ T ≤ ∑ p ∈ P, (1 : ℝ) / p := by
  have hns := not_summable_one_div_on_primes
  rw [not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun n => Set.indicator_nonneg (fun n _ => by positivity) n)] at hns
  obtain ⟨K, hK⟩ := (hns.eventually_ge_atTop (T + 1)).exists
  refine ⟨(range K).filter (fun p => p.Prime ∧ 2 < p), fun p hp => (mem_filter.1 hp).2, ?_⟩
  rw [← Finset.sum_filter_add_sum_filter_not (range K) (fun p => p.Prime ∧ 2 < p)] at hK
  have hA : ∑ x ∈ (range K).filter (fun p => p.Prime ∧ 2 < p),
      Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) x =
      ∑ p ∈ (range K).filter (fun p => p.Prime ∧ 2 < p), (1 : ℝ) / p := by
    refine Finset.sum_congr rfl fun x hx => ?_
    exact Set.indicator_of_mem (show x ∈ {p | p.Prime} from (mem_filter.1 hx).2.1) _
  have hB : ∑ x ∈ (range K).filter (fun p => ¬ (p.Prime ∧ 2 < p)),
      Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) x ≤ 1 := by
    calc ∑ x ∈ (range K).filter (fun p => ¬ (p.Prime ∧ 2 < p)),
          Set.indicator {p | p.Prime} (fun n : ℕ => (1 : ℝ) / n) x
        ≤ ∑ x ∈ (range K).filter (fun p => ¬ (p.Prime ∧ 2 < p)),
          (if x = 2 then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun x hx => ?_
          by_cases hp : x.Prime
          · have hx2 : x = 2 := by
              have h1 := (mem_filter.1 hx).2
              have h2 := hp.two_le
              by_contra h3
              exact h1 ⟨hp, by omega⟩
            subst hx2
            rw [Set.indicator_of_mem (show (2 : ℕ) ∈ {p | p.Prime} from Nat.prime_two)]
            norm_num
          · rw [Set.indicator_of_notMem (show x ∉ {p | p.Prime} from hp)]
            split_ifs <;> norm_num
      _ ≤ 1 := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> norm_num
  linarith

lemma div_lower (N p : ℕ) (hp : 0 < p) : (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have h1 := Nat.div_add_mod N p
  have h2 := Nat.mod_lt N hp
  have key : N ≤ p * (N / p) + p := by linarith
  have key' : (N : ℝ) ≤ p * ((N / p : ℕ) : ℝ) + p := by exact_mod_cast key
  rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
  linarith

lemma Icc_eq_Ioc (N : ℕ) : Icc 1 N = Ioc 0 N := by
  ext x; simp only [mem_Icc, mem_Ioc]; omega

lemma card_dvd (N d : ℕ) : ((Icc 1 N).filter (fun m => d ∣ m)).card = N / d := by
  rw [Icc_eq_Ioc]; exact Nat.Ioc_filter_dvd_card_eq_div N d

lemma count_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (N : ℕ)
    (hμ : 1 ≤ ∑ p ∈ P, (1 : ℝ) / p) :
    (((Icc 1 N).filter (fun m => ¬ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p * q ∣ m)).card : ℝ) *
        ((∑ p ∈ P, (1 : ℝ) / p) - 1) ^ 2 ≤
      N * (∑ p ∈ P, (1 : ℝ) / p) + 2 * (∑ p ∈ P, (1 : ℝ) / p) * P.card := by
  set μ := ∑ p ∈ P, (1 : ℝ) / p with hμdef
  set B := (Icc 1 N).filter (fun m => ¬ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p * q ∣ m) with hBdef
  set X : ℕ → ℝ := fun m => ∑ p ∈ P, if p ∣ m then (1 : ℝ) else 0 with hXdef
  have hXB : ∀ m ∈ B, X m ≤ 1 := by
    intro m hm
    have hm' := (mem_filter.1 hm).2
    simp only [hXdef, Finset.sum_boole]
    have hc : (P.filter (fun p => p ∣ m)).card ≤ 1 := by
      by_contra h
      push Not at h
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h
      rw [mem_filter] at hp hq
      exact hm' ⟨p, hp.1, q, hq.1, hpq, Nat.Coprime.mul_dvd_of_dvd_of_dvd
        ((Nat.coprime_primes (hP p hp.1) (hP q hq.1)).2 hpq) hp.2 hq.2⟩
    exact_mod_cast hc
  have hS1 : (N : ℝ) * μ - P.card ≤ ∑ m ∈ Icc 1 N, X m := by
    simp only [hXdef]
    rw [Finset.sum_comm]
    have : ∀ p ∈ P, (N : ℝ) / p - 1 ≤ ∑ m ∈ Icc 1 N, (if p ∣ m then (1 : ℝ) else 0) := by
      intro p hp
      rw [Finset.sum_boole, card_dvd]
      exact div_lower N p (hP p hp).pos
    calc (N : ℝ) * μ - P.card = ∑ p ∈ P, ((N : ℝ) / p - 1) := by
          rw [Finset.sum_sub_distrib, hμdef, Finset.mul_sum]
          simp [div_eq_mul_inv]
      _ ≤ _ := Finset.sum_le_sum this
  have hpair : ∀ p ∈ P, ∀ q ∈ P,
      ∑ m ∈ Icc 1 N, ((if p ∣ m then (1 : ℝ) else 0) * (if q ∣ m then (1 : ℝ) else 0)) ≤
        (N : ℝ) * ((1 : ℝ) / p * ((1 : ℝ) / q)) + (if p = q then (N : ℝ) * ((1 : ℝ) / p) else 0) := by
    intro p hp q hq
    simp only [ite_zero_mul_ite_zero, mul_one]
    rw [Finset.sum_boole]
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (hP q hq).pos
    by_cases hpq : p = q
    · subst hpq
      simp only [and_self, if_true]
      rw [card_dvd]
      have h1 : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p := Nat.cast_div_le
      have h2 : 0 ≤ (N : ℝ) * ((1 : ℝ) / p * ((1 : ℝ) / p)) := by positivity
      have h3 : (N : ℝ) / p = N * (1 / p) := by ring
      linarith
    · rw [if_neg hpq]
      have hfe : (Icc 1 N).filter (fun m => p ∣ m ∧ q ∣ m) = (Icc 1 N).filter (fun m => p * q ∣ m) := by
        refine Finset.filter_congr fun m _ => ⟨fun h => Nat.Coprime.mul_dvd_of_dvd_of_dvd
          ((Nat.coprime_primes (hP p hp) (hP q hq)).2 hpq) h.1 h.2,
          fun h => ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩⟩
      rw [hfe, card_dvd]
      have h1 : ((N / (p * q) : ℕ) : ℝ) ≤ (N : ℝ) / ((p * q : ℕ) : ℝ) := Nat.cast_div_le
      have h3 : (N : ℝ) / ((p * q : ℕ) : ℝ) = N * (1 / p * (1 / q)) := by
        push_cast; field_simp
      linarith
  have hS2 : ∑ m ∈ Icc 1 N, X m ^ 2 ≤ N * μ ^ 2 + N * μ := by
    have e1 : ∀ m, X m ^ 2 = ∑ p ∈ P, ∑ q ∈ P,
        ((if p ∣ m then (1 : ℝ) else 0) * (if q ∣ m then (1 : ℝ) else 0)) := by
      intro m
      simp only [hXdef, sq, Finset.sum_mul_sum]
    simp only [e1]
    rw [Finset.sum_comm]
    calc ∑ p ∈ P, ∑ m ∈ Icc 1 N, ∑ q ∈ P,
          ((if p ∣ m then (1 : ℝ) else 0) * (if q ∣ m then (1 : ℝ) else 0))
        = ∑ p ∈ P, ∑ q ∈ P, ∑ m ∈ Icc 1 N,
          ((if p ∣ m then (1 : ℝ) else 0) * (if q ∣ m then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]
      _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((N : ℝ) * ((1 : ℝ) / p * ((1 : ℝ) / q)) +
          (if p = q then (N : ℝ) * ((1 : ℝ) / p) else 0)) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair p hp q hq
      _ = N * μ ^ 2 + N * μ := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, ← Finset.mul_sum]
          rw [hμdef, sq, Finset.sum_mul_sum]
          simp [Finset.mul_sum]
  have hX0 : ∀ m, 0 ≤ X m := fun m => Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num
  clear_value X μ
  have hvar : ∑ m ∈ Icc 1 N, (X m - μ) ^ 2 ≤ N * μ + 2 * μ * P.card := by
    have e : ∑ m ∈ Icc 1 N, (X m - μ) ^ 2 =
        ∑ m ∈ Icc 1 N, X m ^ 2 - 2 * μ * ∑ m ∈ Icc 1 N, X m + N * μ ^ 2 := by
      have h1 : ∑ m ∈ Icc 1 N, (X m - μ) ^ 2 =
          ∑ m ∈ Icc 1 N, (X m ^ 2 - 2 * μ * X m + μ ^ 2) :=
        Finset.sum_congr rfl fun m _ => by ring
      have h3 : ∑ m ∈ Icc 1 N, μ ^ 2 = N * μ ^ 2 := by simp
      rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, h3, ← Finset.mul_sum]
    rw [e]
    have hμ0 : 0 ≤ μ := by linarith
    nlinarith [hS1, hS2, mul_le_mul_of_nonneg_left hS1 hμ0]
  have hB : (B.card : ℝ) * (μ - 1) ^ 2 ≤ ∑ m ∈ B, (X m - μ) ^ 2 := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun m hm => ?_
    have h1 := hXB m hm
    have h0 := hX0 m
    nlinarith
  have hsub : ∑ m ∈ B, (X m - μ) ^ 2 ≤ ∑ m ∈ Icc 1 N, (X m - μ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  linarith

theorem h1 : OMA.R_Erdos423_erdos_423_R3.H1 := by
  intro ε hε
  obtain ⟨P, hP, hμ⟩ := exists_P (max 3 (8 / ε))
  refine ⟨P, hP, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * P.card)] with N hN
  have hμ3 : 3 ≤ ∑ p ∈ P, (1 : ℝ) / p := le_trans (le_max_left _ _) hμ
  have hμ8 : 8 / ε ≤ ∑ p ∈ P, (1 : ℝ) / p := le_trans (le_max_right _ _) hμ
  have hc := count_bound P (fun p hp => (hP p hp).1) N (by linarith)
  set μ := ∑ p ∈ P, (1 : ℝ) / p with hμdef
  set b := (((Icc 1 N).filter (fun m => ¬ ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ p * q ∣ m)).card : ℝ) with hbdef
  have hN' : (2 * P.card : ℝ) ≤ N := by exact_mod_cast hN
  have hb0 : 0 ≤ b := by positivity
  have hμpos : 0 < μ := by linarith
  have h1 : b * (μ - 1) ^ 2 ≤ 2 * N * μ := by nlinarith
  have h2 : μ ^ 2 / 4 ≤ (μ - 1) ^ 2 := by nlinarith
  have h3 : b * μ ^ 2 ≤ 8 * N * μ := by nlinarith
  have h4 : b * μ ≤ 8 * N := by
    by_contra h
    push Not at h
    nlinarith
  have h5 : 8 ≤ ε * μ := by
    rw [div_le_iff₀ hε] at hμ8
    linarith
  nlinarith

end OMA.P_Erdos423R3H1

theorem OMA.solution : OMA.R_Erdos423_erdos_423_R3.H1 :=
  OMA.P_Erdos423R3H1.h1
