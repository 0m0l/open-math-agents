/-
SPDX-License-Identifier: Apache-2.0
Reduction step proof for oeis-a181487.R1.H2 (vanishing upper density of multiples of near-T*-perfect numbers).
Reuses `SAbundantDensity` and `GranvilleAlpha` infrastructure from the merged Apache-2.0 proof of `oeis-a181487`:
Source: https://github.com/lefttosolve2/open-math-agents/blob/fa307969dc2571368c410b9d75f7e1be75de303c/proofs/oeis-a181487.lean (via LTS Wiki)
Original proof by @JohannesDav (PR #163394, commit 0397d1d850e32c9061299599d8b4e107fb799824).
Changes: replaced root import with `OMAReductions.R_oeis_a181487_R1`, trimmed unused sections after `exists_bad_factor_trial`,
and added `NearPerfectH2` proving `OMA.R_oeis_a181487_R1.H2` by tracking the maximum smooth-core bound across finitely many prime-gap trials.
-/

import OMAReductions.R_oeis_a181487_R1
-- AI-authored by gpt-6.2-astra in Codex CLI.
-- uses note #526459
-- The weak recursion, stabilization framework, and smooth-fiber arguments build
-- on mwiederrecht’s reduction in PR 124643.

/-! De Koninck and Ivić, On a sum of divisors problem (1998).

For real α > 0, retain n when the sum of retained proper divisors is at most αn.
The complement is called the strict α-abundant set in this file.
GranvillePositive.deKoninckIvic proves existence and positivity of the density
for every α. GranvilleLevels.density_zero treats exact positive levels of a
proper-divisor sum with an arbitrary fixed choice of divisors containing 1.

GranvilleStrict.problem_one proves the strict density comparison for every positive threshold.

GranvilleLevels.problem_two gives an absolute bound on the reciprocal sum of each
exact divisor-sum level, uniform in both the level and the divisor selection.

Write n = a*m with a supported on small primes and m having no prime below
a larger cutoff. The divisors with full factor m give a multiple of m; all
other divisors give a strictly positive remainder bounded by σ(a)(σ(m)-m).
For real thresholds, distinct fractions with small denominators are separated
by their integer cross products. This confines the troublesome near-equalities
to multiples of one rare denominator. Repeated prime gaps then determine the
recursion on periodic sets of arbitrarily large combined density. -/

namespace SAbundantDensity
def gap (b y n : ℕ) : Prop := ∀ p, p.Prime → b < p → p ≤ y → ¬p ∣ n
end SAbundantDensity

/-!
The smooth/rough decomposition, fiber periodicity, and period counting lemmas below
are adapted from mwiederrecht's A181487 reduction, PR 124643.
-/

namespace SAbundantDensity

open Finset Filter
open scoped BigOperators Classical

lemma smooth_rough_decomp (y n : ℕ) (hn : 1 ≤ n) :
    let m := ∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p)
    let r := ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ y), p ^ (n.factorization p)
    1 ≤ m ∧ 1 ≤ r ∧ m * r = n ∧ Nat.Coprime m r ∧
    (∀ p ∈ m.primeFactors, p ≤ y) ∧ (∀ p ∈ r.primeFactors, y < p) := by
  intro m r
  have hn0 : n ≠ 0 := by omega
  have hmr : m * r = n := by
    dsimp [m, r]
    rw [Finset.prod_filter_mul_prod_filter_not]
    exact (Nat.prod_primeFactors_pow_factorization hn0).symm
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (hmr.symm ▸ hn0))
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hmr.symm ▸ hn0))
  have hsmooth : ∀ p ∈ m.primeFactors, p ≤ y := by
    intro p hp
    obtain ⟨hpr, hpm, _⟩ := Nat.mem_primeFactors.mp hp
    have hmem : ∃ q ∈ n.primeFactors.filter (· ≤ y), p ∣ q ^ (n.factorization q) :=
      (Prime.dvd_finsetProd_iff hpr.prime _).mp hpm
    obtain ⟨q, hq, hpq⟩ := hmem
    obtain ⟨hqn, hqy⟩ := Finset.mem_filter.mp hq
    have hqpr : q.Prime := (Nat.mem_primeFactors.mp hqn).1
    have hpq' : p ∣ q := hpr.dvd_of_dvd_pow hpq
    rwa [(Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hpq']
  have hrough : ∀ p ∈ r.primeFactors, y < p := by
    intro p hp
    obtain ⟨hpr, hpr_dvd, _⟩ := Nat.mem_primeFactors.mp hp
    have hmem : ∃ q ∈ n.primeFactors.filter (fun q => ¬ q ≤ y), p ∣ q ^ (n.factorization q) :=
      (Prime.dvd_finsetProd_iff hpr.prime _).mp hpr_dvd
    obtain ⟨q, hq, hpq⟩ := hmem
    obtain ⟨hqn, hqy⟩ := Finset.mem_filter.mp hq
    have hqpr : q.Prime := (Nat.mem_primeFactors.mp hqn).1
    have hpq' : p ∣ q := hpr.dvd_of_dvd_pow hpq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hpq'
    omega
  have hcop : Nat.Coprime m r := by
    refine Nat.coprime_of_dvd fun p hp hpm hpr => ?_
    have h1 := hsmooth p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
    have h2 := hrough p (Nat.mem_primeFactors.mpr ⟨hp, hpr, by omega⟩)
    omega
  exact ⟨hm1, hr1, hmr, hcop, hsmooth, hrough⟩

lemma smooth_part_eq_iff {y m n : ℕ} (hm1 : 1 ≤ m) (hn1 : 1 ≤ n)
    (hsmooth : ∀ p ∈ m.primeFactors, p ≤ y) :
    (∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p)) = m ↔
      m ∣ n ∧ Nat.Coprime (n / m) (∏ p ∈ (Finset.range (y + 1)).filter Nat.Prime, p) := by
  set P := ∏ p ∈ (Finset.range (y + 1)).filter Nat.Prime, p
  set m' := ∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p)
  set r' := ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ y), p ^ (n.factorization p)
  obtain ⟨hm'1, hr'1, hmr', hcop', hsm', hrg'⟩ := smooth_rough_decomp y n hn1
  constructor
  · intro heq
    have hmn : m ∣ n := ⟨r', by rw [← heq, hmr']⟩
    have hdiv : n / m = r' := by
      have hmr_eq : m * r' = n := by rwa [← heq]
      rw [← hmr_eq, Nat.mul_div_cancel_left _ (by omega)]
    refine ⟨hmn, ?_⟩
    rw [hdiv]
    refine Nat.coprime_of_dvd fun p hp hpr hpP => ?_
    have h1 : y < p := hrg' p (Nat.mem_primeFactors.mpr ⟨hp, hpr, by omega⟩)
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpP
    obtain ⟨hqy, hqpr⟩ := Finset.mem_filter.mp hq
    have heq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hqpr).mp hpq
    have hqy' : q ≤ y := Nat.lt_succ_iff.mp (Finset.mem_range.mp hqy)
    omega
  · rintro ⟨hmn, hcop_div⟩
    set r := n / m
    have hmr : m * r = n := Nat.mul_div_cancel' hmn
    have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hmr.symm ▸ (by omega : n ≠ 0)))
    have hrg : ∀ p ∈ r.primeFactors, y < p := by
      intro p hp
      obtain ⟨hpr, hpr_dvd, _⟩ := Nat.mem_primeFactors.mp hp
      by_contra! hle
      have hpP : p ∣ P := Finset.dvd_prod_of_mem _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hpr⟩)
      exact hpr.ne_one (Nat.dvd_one.mp (hcop_div ▸ Nat.dvd_gcd hpr_dvd hpP))
    have hcop_mr : Nat.Coprime m r := by
      refine Nat.coprime_of_dvd fun p hp hpm hpr => ?_
      have h1 := hsmooth p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
      have h2 := hrg p (Nat.mem_primeFactors.mpr ⟨hp, hpr, by omega⟩)
      omega
    have h1 : m' ∣ m := by
      have hm'_dvd : m' ∣ m * r := ⟨r', by rw [hmr, hmr']⟩
      have hcop_m'r : Nat.Coprime m' r := by
        refine Nat.coprime_of_dvd fun p hp hpm' hpr => ?_
        have ha := hsm' p (Nat.mem_primeFactors.mpr ⟨hp, hpm', by omega⟩)
        have hb := hrg p (Nat.mem_primeFactors.mpr ⟨hp, hpr, by omega⟩)
        omega
      exact hcop_m'r.dvd_of_dvd_mul_right hm'_dvd
    have h2 : m ∣ m' := by
      have hm_dvd : m ∣ m' * r' := ⟨r, by rw [hmr', hmr]⟩
      have hcop_mr' : Nat.Coprime m r' := by
        refine Nat.coprime_of_dvd fun p hp hpm hpr' => ?_
        have ha := hsmooth p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
        have hb := hrg' p (Nat.mem_primeFactors.mpr ⟨hp, hpr', by omega⟩)
        omega
      exact hcop_mr'.dvd_of_dvd_mul_right hm_dvd
    exact Nat.dvd_antisymm h1 h2

lemma periodic_density {q : ℕ} (hq : 0 < q) (P : ℕ → Prop)
    (hper : ∀ n : ℕ, 1 ≤ n → (P (n + q) ↔ P n)) :
    Tendsto (fun x : ℕ => (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} : ℝ) / (x : ℝ))
      atTop (nhds ((((Finset.Icc 1 q).filter P).card : ℝ) / (q : ℝ))) := by
  set c := ((Finset.Icc 1 q).filter P).card
  have hshift : ∀ k : ℕ, ((Finset.Icc (k * q + 1) ((k + 1) * q)).filter P).card = c := by
    intro k
    induction k with
    | zero => simp [c]
    | succ k ih =>
      rw [← ih]
      refine Finset.card_bij (fun n _ => n - q) ?_ ?_ ?_
      · intro n hn
        obtain ⟨hnI, hnP⟩ := Finset.mem_filter.mp hn
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hnI
        have hge : k * q + 1 ≤ n - q := by
          have : (k + 1) * q = k * q + q := by ring
          omega
        have hle : n - q ≤ (k + 1) * q := by
          have : (k + 1 + 1) * q = (k + 1) * q + q := by ring
          omega
        have hsub : n - q + q = n := by
          have : (k + 1) * q = k * q + q := by ring
          omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge, hle⟩,
          (hper (n - q) (by omega)).mp (hsub.symm ▸ hnP)⟩
      · intro a ha b hb hab
        have ha1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        have hb1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
        have : (k + 1) * q = k * q + q := by ring
        omega
      · intro b hb
        obtain ⟨hbI, hbP⟩ := Finset.mem_filter.mp hb
        obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hbI
        have h1 : (k + 1) * q + 1 ≤ b + q := by
          have : (k + 1) * q = k * q + q := by ring
          omega
        have h2 : b + q ≤ (k + 1 + 1) * q := by
          have : (k + 1 + 1) * q = (k + 1) * q + q := by ring
          omega
        exact ⟨b + q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩,
          (hper b (by omega)).mpr hbP⟩, Nat.add_sub_cancel b q⟩
  have hblock : ∀ k : ℕ, ((Finset.Icc 1 (k * q)).filter P).card = k * c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hunion : Finset.Icc 1 ((k + 1) * q) = Finset.Icc 1 (k * q) ∪ Finset.Icc (k * q + 1) ((k + 1) * q) := by
        ext n
        simp only [Finset.mem_Icc, Finset.mem_union]
        have : (k + 1) * q = k * q + q := by ring
        omega
      have hdisj : Disjoint (Finset.Icc 1 (k * q)) (Finset.Icc (k * q + 1) ((k + 1) * q)) := by
        rw [Finset.disjoint_left]
        intro n h1 h2
        have := (Finset.mem_Icc.mp h1).2
        have := (Finset.mem_Icc.mp h2).1
        omega
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        ih, hshift k]
      ring
  have hbounds : ∀ x : ℕ, (x / q) * c ≤ Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} ∧
      Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} ≤ (x / q + 1) * c := by
    intro x
    have hset : {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} = (((Finset.Icc 1 x).filter P : Finset ℕ) : Set ℕ) := by
      ext n; simp [and_assoc]
    rw [hset, Set.ncard_coe_finset]
    have hlo : (x / q) * q ≤ x := by rw [mul_comm]; exact Nat.mul_div_le x q
    have hhi : x ≤ (x / q + 1) * q := by
      have := Nat.lt_mul_div_succ x hq
      rw [mul_comm] at this
      omega
    constructor
    · rw [← hblock (x / q)]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hlo))
    · rw [← hblock (x / q + 1)]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hhi))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * (c : ℝ) + 1) / ε)
  refine ⟨max N 1, fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (le_max_right N 1).trans hx
  have hxN : N ≤ x := (le_max_left N 1).trans hx
  have hxpos : (0 : ℝ) < x := Nat.cast_pos.mpr (by omega)
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  obtain ⟨hlo, hhi⟩ := hbounds x
  have hloR : ((x / q : ℕ) : ℝ) * (c : ℝ) ≤ (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} : ℝ) ≤ (((x / q : ℕ) : ℝ) + 1) * (c : ℝ) := by
    exact_mod_cast hhi
  have hdiv_le : ((x / q : ℕ) : ℝ) * (q : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast (show (x / q) * q ≤ x by rw [mul_comm]; exact Nat.mul_div_le x q)
  have hdiv_gt : (x : ℝ) < (((x / q : ℕ) : ℝ) + 1) * (q : ℝ) := by
    have := Nat.lt_mul_div_succ x hq
    rw [mul_comm] at this
    exact_mod_cast this
  have hupper : (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} : ℝ) / (x : ℝ) - (c : ℝ) / (q : ℝ) ≤ (c : ℝ) / (x : ℝ) := by
    have h1 : (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} : ℝ) ≤ (x : ℝ) / (q : ℝ) * (c : ℝ) + (c : ℝ) := by
      have : ((x / q : ℕ) : ℝ) ≤ (x : ℝ) / (q : ℝ) := (le_div_iff₀ hqpos).mpr hdiv_le
      nlinarith [Nat.cast_nonneg (α := ℝ) c]
    rw [sub_le_iff_le_add, div_le_iff₀ hxpos]
    have h2 : ((c : ℝ) / (q : ℝ) + (c : ℝ) / (x : ℝ)) * (x : ℝ) = (x : ℝ) / (q : ℝ) * (c : ℝ) + (c : ℝ) := by
      field_simp
    linarith
  have hlower : -((c : ℝ) / (x : ℝ)) ≤ (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} : ℝ) / (x : ℝ) - (c : ℝ) / (q : ℝ) := by
    have h1 : (x : ℝ) / (q : ℝ) * (c : ℝ) - (c : ℝ) ≤ (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ x ∧ P n} : ℝ) := by
      have : (x : ℝ) / (q : ℝ) - 1 ≤ ((x / q : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hqpos]; linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) c]
    rw [le_sub_iff_add_le, add_comm, ← sub_eq_add_neg, le_div_iff₀ hxpos]
    have h2 : ((c : ℝ) / (q : ℝ) - (c : ℝ) / (x : ℝ)) * (x : ℝ) = (x : ℝ) / (q : ℝ) * (c : ℝ) - (c : ℝ) := by
      field_simp
    linarith
  rw [Real.dist_eq, abs_lt]
  have hcx : (c : ℝ) / (x : ℝ) < ε := by
    rw [div_lt_iff₀ hxpos]
    have hlt : (2 * (c : ℝ) + 1) / ε < (x : ℝ) := hN.trans_le (Nat.cast_le.mpr hxN)
    have h2 := (div_lt_iff₀ hε).mp hlt
    linarith [Nat.cast_nonneg (α := ℝ) c]
  exact ⟨by linarith, by linarith⟩

lemma smooth_fiber_periodic {y m : ℕ} (hm1 : 1 ≤ m) (hsm : ∀ p ∈ m.primeFactors, p ≤ y) :
    let q := m * (∏ p ∈ (Finset.range (y + 1)).filter Nat.Prime, p)
    0 < q ∧ ∀ n : ℕ, 1 ≤ n →
      ((∏ p ∈ (n + q).primeFactors.filter (· ≤ y), p ^ ((n + q).factorization p)) = m ↔
       (∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p)) = m) := by
  set P := ∏ p ∈ (Finset.range (y + 1)).filter Nat.Prime, p
  have hPpos : 0 < P := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  refine ⟨Nat.mul_pos (by omega) hPpos, fun n hn => ?_⟩
  rw [smooth_part_eq_iff hm1 (by omega) hsm, smooth_part_eq_iff hm1 hn hsm]
  have hdvd : m ∣ n + m * P ↔ m ∣ n := Nat.dvd_add_left (dvd_mul_right m P)
  constructor
  · rintro ⟨h1, h2⟩
    have hmn : m ∣ n := hdvd.mp h1
    refine ⟨hmn, ?_⟩
    have hdiv : (n + m * P) / m = n / m + P := by
      rw [Nat.add_mul_div_left _ _ (by omega)]
    rw [hdiv] at h2
    exact (Nat.coprime_add_self_left.mp h2)
  · rintro ⟨hmn, hcop⟩
    refine ⟨hdvd.mpr hmn, ?_⟩
    have hdiv : (n + m * P) / m = n / m + P := by
      rw [Nat.add_mul_div_left _ _ (by omega)]
    rw [hdiv]
    exact Nat.coprime_add_self_left.mpr hcop


/-- Empirical frequency over the positive integers through N. -/
noncomputable def freq (P : ℕ → Prop) (N : ℕ) : ℝ :=
  (((Finset.Ioc 0 N).filter P).card : ℝ) / N

def LocalPred (P : ℕ → Prop) : Prop :=
  ∃ q : ℕ, 0 < q ∧ ∀ n : ℕ, 1 ≤ n → (P (n+q) ↔ P n)

lemma freq_eq_ncard (P : ℕ → Prop) (N : ℕ) :
    freq P N = (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ P n} : ℝ)/N := by
  have he : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ P n} =
      (((Finset.Ioc 0 N).filter P : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter,Finset.mem_Ioc]
    tauto
  rw [he,Set.ncard_coe_finset]
  rfl

lemma LocalPred.limit {P : ℕ → Prop} (hP : LocalPred P) :
    ∃ c : ℝ, Tendsto (freq P) atTop (nhds c) := by
  obtain ⟨q,hq,hP⟩ := hP
  refine ⟨_, (periodic_density hq P hP).congr fun n => (freq_eq_ncard P n).symm⟩

lemma local_const (C : Prop) : LocalPred (fun _ => C) :=
  ⟨1, by decide, fun _ _ => Iff.rfl⟩

lemma LocalPred.not {P : ℕ → Prop} (hP : LocalPred P) : LocalPred (fun n => ¬P n) := by
  obtain ⟨q,hq,h⟩ := hP
  exact ⟨q,hq,fun n hn => not_congr (h n hn)⟩

lemma period_mul {P : ℕ → Prop} {q : ℕ} (h : ∀ n, 1 ≤ n → (P (n+q) ↔ P n))
    (k n : ℕ) (hn : 1 ≤ n) : P (n+k*q) ↔ P n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact (h _ (by omega)).trans ih

lemma LocalPred.combine {P Q : ℕ → Prop} (hP : LocalPred P) (hQ : LocalPred Q)
    (f : Prop → Prop → Prop) : LocalPred (fun n => f (P n) (Q n)) := by
  obtain ⟨p,hp,hP⟩ := hP
  obtain ⟨q,hq,hQ⟩ := hQ
  refine ⟨p*q,Nat.mul_pos hp hq,fun n hn => ?_⟩
  have a : P (n+p*q) ↔ P n := by simpa only [Nat.mul_comm q p] using period_mul hP q n hn
  have b : Q (n+p*q) ↔ Q n := period_mul hQ p n hn
  change f (P _) (Q _) ↔ f (P _) (Q _)
  rw [propext a,propext b]

lemma LocalPred.congr {P Q : ℕ → Prop} (hP : LocalPred P)
    (hPQ : ∀ n, 1 ≤ n → (P n ↔ Q n)) : LocalPred Q := by
  obtain ⟨q,hq,hP⟩ := hP
  exact ⟨q,hq,fun n hn => (hPQ _ (by omega)).symm.trans ((hP n hn).trans (hPQ _ hn))⟩

lemma local_exists_finset {ι : Type*} (s : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ s, LocalPred (P i)) : LocalPred (fun n => ∃ i ∈ s, P i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using local_const False
  | @insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self _ _)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact (h1.combine h2 Or).congr (by intros; simp)

lemma local_dvd (q : ℕ) (hq : 0<q) : LocalPred (fun n => q ∣ n) :=
  ⟨q,hq,fun _ _ => Nat.dvd_add_left (dvd_refl q)⟩

def smoothCore (y n : ℕ) := ∏ p ∈ n.primeFactors.filter (· ≤ y), p ^ (n.factorization p)

lemma local_smoothCore (y m : ℕ) : LocalPred (fun n => smoothCore y n = m) := by
  by_cases h : 1 ≤ m ∧ ∀ p ∈ m.primeFactors, p ≤ y
  · exact ⟨_,smooth_fiber_periodic (y:=y) h.1 h.2⟩
  · refine (local_const False).congr (fun n hn => ?_)
    obtain ⟨h1,_,_,_,hs,_⟩ := smooth_rough_decomp y n hn
    refine ⟨False.elim,fun he => ?_⟩
    subst m
    exact h ⟨h1,hs⟩

lemma freq_mono {P Q : ℕ → Prop} (h : ∀ n, 1 ≤ n → P n → Q n) (N : ℕ) :
    freq P N ≤ freq Q N := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro n hn
  obtain ⟨hi,hP⟩ := Finset.mem_filter.mp hn
  exact Finset.mem_filter.mpr ⟨hi,h n (Finset.mem_Ioc.mp hi).1 hP⟩

lemma freq_or_le (P Q : ℕ → Prop) (N : ℕ) :
    freq (fun n => P n ∨ Q n) N ≤ freq P N + freq Q N := by
  unfold freq
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  rw [← Nat.cast_add]
  apply Nat.cast_le.mpr
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro n hn
  have unpack (A : ℕ → Prop) (s : Finset ℕ) (x : ℕ) (hx : x ∈ s.filter A) : x ∈ s ∧ A x := Finset.mem_filter.mp hx
  obtain ⟨h,hP | hQ⟩ := unpack (fun n => P n ∨ Q n) _ n hn
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h,hP⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h,hQ⟩)

lemma freq_dist (P Q : ℕ → Prop) (N : ℕ) :
    dist (freq P N) (freq Q N) ≤ freq (fun n => ¬ (P n ↔ Q n)) N := by
  let D := fun n => ¬ (P n ↔ Q n)
  have h1 := (freq_mono (P:=P) (Q:=fun n => Q n ∨ D n) (by intro n _ hp; dsimp [D]; tauto) N).trans
    (freq_or_le Q D N)
  have h2 := (freq_mono (P:=Q) (Q:=fun n => P n ∨ D n) (by intro n _ hq; dsimp [D]; tauto) N).trans
    (freq_or_le P D N)
  rw [Real.dist_eq,abs_le]
  change -(freq D N) ≤ _ ∧ _ ≤ freq D N
  constructor <;> linarith

theorem density_of_local_approx (P : ℕ → Prop) (h0 : ¬ P 0)
    (h : ∀ ε : ℝ, 0<ε → ∃ Q : ℕ → Prop, LocalPred Q ∧
      ∀ᶠ N : ℕ in atTop, freq (fun n => ¬ (P n ↔ Q n)) N ≤ ε) :
    ∃ c : ℝ, Tendsto (fun N : ℕ => (Set.ncard {n : ℕ | n ≤ N ∧ P n} : ℝ)/N)
      atTop (nhds c) := by
  have hc : CauchySeq (freq P) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨Q,hQ,herr⟩ := h (ε/4) (by linarith)
    obtain ⟨c,hc⟩ := hQ.limit
    have hqc := (Metric.tendsto_nhds.mp hc) (ε/4) (by linarith)
    obtain ⟨M,hM⟩ := eventually_atTop.mp (herr.and hqc)
    refine ⟨M,fun i hi j hj => ?_⟩
    have h1 := (freq_dist P Q i).trans (hM i hi).1
    have h2 := (freq_dist P Q j).trans (hM j hj).1
    have h3 := (hM i hi).2
    have h4 := (hM j hj).2
    calc
      dist (freq P i) (freq P j) ≤ dist (freq P i) c + dist (freq P j) c := dist_triangle_right _ _ _
      _ ≤ (dist (freq P i) (freq Q i) + dist (freq Q i) c) +
          (dist (freq P j) (freq Q j) + dist (freq Q j) c) :=
        add_le_add (dist_triangle _ _ _) (dist_triangle _ _ _)
      _ < ε := by linarith
  obtain ⟨c,hc⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨c,hc.congr fun N => ?_⟩
  rw [freq_eq_ncard]
  have he : {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ P n} = {n : ℕ | n ≤ N ∧ P n} := by
    ext n
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun z => z.2,fun z => ⟨Nat.pos_of_ne_zero (fun hn => h0 (hn ▸ z.2)),z⟩⟩
  rw [he]

end SAbundantDensity

namespace SAbundantDensity
open Finset Filter
open scoped BigOperators Classical

-- The following divisor-pairing lemma is due to mwiederrecht (reduction 124643).
lemma sum_properDivisors_div_eq_roughTail {y n m r : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hmnr : m * r = n)
    (hsmooth : ∀ p ∈ m.primeFactors, p ≤ y)
    (hrough : ∀ p ∈ r.primeFactors, y < p) :
    (∑ u ∈ r.properDivisors, (u : ℝ)) / (r : ℝ) =
      ∑ v ∈ n.divisors.filter (fun v => 1 < v ∧ ∀ p ∈ v.primeFactors, y < p),
        (1 : ℝ) / (v : ℝ) := by
  have hr0 : r ≠ 0 := by omega
  have hn0 : n ≠ 0 := by subst hmnr; exact mul_ne_zero (by omega) hr0
  have hcop : Nat.Coprime m r := by
    refine Nat.coprime_of_dvd fun p hp hpm hpr => ?_
    have h1 : p ≤ y := hsmooth p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
    have h2 : y < p := hrough p (Nat.mem_primeFactors.mpr ⟨hp, hpr, hr0⟩)
    omega
  have hfilt : n.divisors.filter (fun v => 1 < v ∧ ∀ p ∈ v.primeFactors, y < p) =
      r.divisors.filter (1 < ·) := by
    ext v
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hvn, _⟩, hv1, hvp⟩
      refine ⟨⟨?_, hr0⟩, hv1⟩
      have hcopvm : Nat.Coprime v m := by
        refine Nat.coprime_of_dvd fun p hp hpv hpm => ?_
        have h1 : y < p := hvp p (Nat.mem_primeFactors.mpr ⟨hp, hpv, by omega⟩)
        have h2 : p ≤ y := hsmooth p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
        omega
      rw [← hmnr] at hvn
      exact hcopvm.dvd_of_dvd_mul_left hvn
    · rintro ⟨⟨hvr, _⟩, hv1⟩
      refine ⟨⟨hvr.trans (hmnr ▸ dvd_mul_left r m), hn0⟩, hv1, fun p hp => ?_⟩
      obtain ⟨hpr, hpv, _⟩ := Nat.mem_primeFactors.mp hp
      exact hrough p (Nat.mem_primeFactors.mpr ⟨hpr, hpv.trans hvr, hr0⟩)
  rw [hfilt, Finset.sum_div]
  refine Finset.sum_bij (fun u _ => r / u) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hur, hult⟩ := Nat.mem_properDivisors.mp hu
    have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hur (by omega)
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hur, hr0⟩, ?_⟩
    exact (Nat.lt_div_iff_mul_lt' hur 1).mpr (by omega)
  · intro u₁ hu₁ u₂ hu₂ h
    have h1 := Nat.mul_div_cancel' (Nat.mem_properDivisors.mp hu₁).1
    have h2 := Nat.mul_div_cancel' (Nat.mem_properDivisors.mp hu₂).1
    have hpos : 0 < r / u₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_properDivisors.mp hu₁).1)
      (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hu₁).1 (by omega))
    rw [← h] at h2
    exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
  · intro v hv
    obtain ⟨hv', hv1⟩ := Finset.mem_filter.mp hv
    have hvr : v ∣ r := (Nat.mem_divisors.mp hv').1
    refine ⟨r / v, Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hvr, Nat.div_lt_self (by omega) hv1⟩, ?_⟩
    exact Nat.div_div_self hvr hr0
  · intro u hu
    obtain ⟨hur, _⟩ := Nat.mem_properDivisors.mp hu
    have hu0 : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hur (by omega)).ne'
    have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
    have hmul : (u : ℝ) * ((r / u : ℕ) : ℝ) = (r : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hur
    have hdiv0 : ((r / u : ℕ) : ℝ) ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hmul; exact hrR hmul.symm
    rw [div_eq_div_iff hrR hdiv0, one_mul, hmul]

private theorem reciprocal_sum (B n : ℕ) (hB : 0 < B) :
    (∑ r ∈ Finset.Ico B (B+n), (1 : ℝ) / ((r : ℝ) * (r+1))) =
      1 / (B : ℝ) - 1 / (B+n : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    push_cast
    have h : (0 : ℝ) < B + n := by positivity
    field_simp
    ring

private theorem empiricalTail (B M N : ℕ) (hB : 0 < B) (active : ℕ → ℕ → Prop)
    [DecidableRel active] (hd : ∀ k r, active k r → r ∣ k) :
    (∑ k ∈ Finset.Ioc 0 N, ∑ j ∈ Finset.Ico B (B+M),
      if active k (j+1) then 1 / ((j : ℝ)+1) else 0) ≤ N / (B : ℝ) := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ j ∈ Finset.Ico B (B+M), (N : ℝ) * (1 / ((j : ℝ)*(j+1))) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj0 : (0 : ℝ) < j := by exact_mod_cast lt_of_lt_of_le hB (Finset.mem_Ico.mp hj).1
      let x := (j : ℝ)+1
      have hx : 0 < x := by dsimp [x]; positivity
      have hc : ((N / (j+1) : ℕ) : ℝ) * x ≤ N := by
        dsimp [x]
        exact_mod_cast Nat.div_mul_le_self N (j+1)
      calc
        _ ≤ ∑ k ∈ Finset.Ioc 0 N, (if (j+1) ∣ k then 1/x else 0) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases ha : active k (j+1)
          · simp [ha, hd k (j+1) ha,x]
          · simp only [if_neg ha]
            split <;> positivity
        _ = ((N / (j+1) : ℕ) : ℝ) * (1/x) := by
          rw [← Finset.sum_filter]
          simp [Nat.Ioc_filter_dvd_card_eq_div]
        _ ≤ _ := by
          have hcast : 0 ≤ ((N / (j+1) : ℕ) : ℝ) := by positivity
          dsimp [x] at *
          field_simp
          nlinarith
    _ ≤ _ := by
      rw [← Finset.mul_sum, reciprocal_sum B M hB, mul_sub, mul_one_div]
      have hpos : 0 ≤ (N : ℝ) * (1 / (B+M : ℕ)) := by positivity
      linarith

private theorem empiricalTailCount (B M N : ℕ) (hB : 0 < B) (active : ℕ → ℕ → Prop)
    [DecidableRel active] (hd : ∀ k r, active k r → r ∣ k) (η : ℝ) (hη : 0 < η) :
    let T := fun k : ℕ => ∑ j ∈ Finset.Ico B (B+M),
      if active k (j+1) then 1 / ((j : ℝ)+1) else 0
    (((Finset.Ioc 0 N).filter (fun k => η ≤ T k)).card : ℝ) / N ≤ 1 / ((B : ℝ) * η) := by
  classical
  intro T
  let I := Finset.Ioc 0 N
  let A := I.filter (fun k => η ≤ T k)
  have hT (k : ℕ) : 0 ≤ T k := by
    dsimp [T]
    apply Finset.sum_nonneg
    intro j hj
    split
    · positivity
    · exact le_rfl
  have hsum : (A.card : ℝ)*η ≤ (N : ℝ)/B := calc
    _ = ∑ _k ∈ A, η := by simp
    _ ≤ ∑ k ∈ A, T k := Finset.sum_le_sum (fun k hk => (Finset.mem_filter.mp hk).2)
    _ ≤ ∑ k ∈ I, T k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun k _ _ => hT k)
    _ ≤ _ := empiricalTail B M N hB active hd
  change (A.card : ℝ) / N ≤ _
  by_cases hz : N = 0
  · rw [hz]
    simp only [Nat.cast_zero, div_zero]
    positivity
  · have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hB' : (0 : ℝ) < B := by exact_mod_cast hB
    field_simp at hsum ⊢
    linarith


noncomputable def largeDivisorTail (y n : ℕ) : ℝ :=
  ∑ v ∈ n.divisors.filter (y < ·), (1:ℝ)/v

private lemma tail_interval (y N n : ℕ) (hn : 0<n) (hnN : n≤N) :
    largeDivisorTail y n = ∑ j ∈ Ico y (y+N), if j+1 ∣ n then (1:ℝ)/((j:ℝ)+1) else 0 := by
  rw [largeDivisorTail,← Finset.sum_filter]
  apply Finset.sum_bij (fun v _ => v-1)
  · intro v hv
    obtain ⟨hd,hy⟩ := Finset.mem_filter.mp hv
    have h := (Nat.le_of_dvd hn (Nat.mem_divisors.mp hd).1).trans hnN
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),by
      simpa [show v-1+1=v by omega] using (Nat.mem_divisors.mp hd).1⟩
  · intro a ha b hb h
    have := (Finset.mem_filter.mp ha).2
    have := (Finset.mem_filter.mp hb).2
    omega
  · intro j hj
    obtain ⟨hi,hd⟩ := Finset.mem_filter.mp hj
    have := (Finset.mem_Ico.mp hi).1
    exact ⟨j+1,Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,by omega⟩,by omega⟩
  · intro v hv
    have := (Finset.mem_filter.mp hv).2
    have h : ((v-1:ℕ):ℝ)+1 = v := by exact_mod_cast (show v-1+1=v by omega)
    rw [h]

theorem largeDivisorTail_freq (y N : ℕ) (hy : 0<y) (η : ℝ) (hη : 0<η) :
    freq (fun n => η ≤ largeDivisorTail y n) N ≤ 1 / ((y:ℝ)*η) := by
  classical
  have H := empiricalTailCount y N N hy (fun n v => v ∣ n) (fun _ _ h => h) η hη
  convert H using 3
  apply congrArg (fun F : Finset ℕ => (F.card : ℝ)/N)
  apply Finset.filter_congr
  intro n hn
  rw [tail_interval y N n (Finset.mem_Ioc.mp hn).1 (Finset.mem_Ioc.mp hn).2]



lemma smoothCore_gap {b y n : ℕ} (hby : b ≤ y) (hg : gap b y n) :
    smoothCore b n = smoothCore y n := by
  unfold smoothCore
  have he : n.primeFactors.filter (·≤b) = n.primeFactors.filter (·≤y) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h,hb⟩; exact ⟨h,hb.trans hby⟩
    · rintro ⟨h,hy⟩
      refine ⟨h,le_of_not_gt (fun hb => ?_)⟩
      exact hg p (Nat.prime_of_mem_primeFactors h) hb hy (Nat.dvd_of_mem_primeFactors h)
  rw [he]

end SAbundantDensity

namespace SAbundantDensity
open Finset Real

private theorem div_le_factorial_exponent {p : ℕ} (hp : p.Prime) (B : ℕ) :
    B / p ≤ B.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p B < Nat.log p B + 2 by omega)]
  simpa using (Finset.single_le_sum (f := fun i : ℕ => B / p ^ i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Finset.Ico 1 (Nat.log p B + 2) by simp))

private theorem le_twice_floor {B p : ℕ} (hp : 0 < p) (h : p ≤ B) :
    B ≤ 2 * (B / p) * p := by
  have hq : 1 ≤ B / p := Nat.div_pos h hp
  have hr := Nat.mod_lt B hp
  have hm := Nat.mod_add_div B p
  have hh : p ≤ p * (B / p) := by simpa using Nat.mul_le_mul_left p hq
  nlinarith

theorem prime_log_weight_le (s : Finset ℕ) {B : ℕ} (hB : 1 ≤ B)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ B) :
    (∑ p ∈ s, Real.log p / p) ≤ 2 * Real.log B := by
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  have hsum : (B : ℝ) * (∑ p ∈ s, Real.log p / p) ≤
      2 * (∑ p ∈ s, (B.factorial.factorization p : ℝ) * Real.log p) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hps
    obtain ⟨hp,hle⟩ := hs p hps
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
    have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.one_le
    have he : B ≤ 2 * B.factorial.factorization p * p :=
      (le_twice_floor hp.pos hle).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (div_le_factorial_exponent hp B)))
    have hreal : (B:ℝ) ≤ 2 * B.factorial.factorization p * p := by exact_mod_cast he
    calc
      (B:ℝ) * (Real.log p / p) = ((B:ℝ)/p) * Real.log p := by ring
      _ ≤ (2 * B.factorial.factorization p) * Real.log p :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hp0).mpr hreal) (Real.log_nonneg hp1)
      _ = _ := by ring
  have hsub : s ⊆ B.factorial.primeFactors := fun p hp =>
    (hs p hp).1.mem_primeFactors (Nat.dvd_factorial (hs p hp).1.pos (hs p hp).2) B.factorial_ne_zero
  have hlog : (∑ p ∈ s, (B.factorial.factorization p : ℝ) * Real.log p) ≤ Real.log B.factorial := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp _
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast
      (Nat.prime_of_mem_primeFactors hp).one_le))
  have hfac : Real.log B.factorial ≤ (B:ℝ)*Real.log B := by
    have h := Real.log_le_log (show 0 < (B.factorial:ℝ) by exact_mod_cast B.factorial_pos)
      (show (B.factorial:ℝ) ≤ (B:ℝ)^B by exact_mod_cast B.factorial_le_pow)
    simpa only [Real.log_pow] using h
  apply (le_of_mul_le_mul_left _ hb)
  nlinarith [hlog.trans hfac]

private theorem sum_factorizations_eq (N p : ℕ) :
    ∑ n ∈ Finset.Ioc 0 N, n.factorization p = N.factorial.factorization p := by
  have hset : Finset.Ioc 0 N = Finset.Ico 1 (N+1) := by ext i; simp; omega
  rw [hset, ← Finset.prod_Ico_id_eq_factorial N]
  exact (Nat.factorization_prod_apply (fun (n : ℕ) hn => by
    have h := (Finset.mem_Ico.mp hn).1
    omega) (p := p)).symm

/-- Uniform first moment of the logarithm of the part supported on a finite prime set. -/
theorem smooth_log_sum_le (s : Finset ℕ) {B : ℕ} (hB : 1 ≤ B)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ p ≤ B) (N : ℕ) :
    (∑ n ∈ Finset.Ioc 0 N, ∑ p ∈ s, (n.factorization p:ℝ)*Real.log p) ≤
      (N:ℝ)*(4*Real.log B) := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ p ∈ s, (N:ℝ)*(2*(Real.log p/p)) := by
      apply Finset.sum_le_sum
      intro p hp
      have hpr := (hs p hp).1
      have htwo : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
      have hpred : (0:ℝ) < (p:ℝ)-1 := by linarith
      have hlog := Real.log_nonneg (show (1:ℝ) ≤ p by linarith)
      rw [← Finset.sum_mul, ← Nat.cast_sum, sum_factorizations_eq]
      have hfac : (N.factorial.factorization p:ℝ) ≤ (N:ℝ)/((p:ℝ)-1) := by
        have h := (Nat.cast_le (α := ℝ)).mpr (Nat.factorization_factorial_le_div_pred hpr N)
        refine h.trans ?_
        simpa only [Nat.cast_sub hpr.one_le, Nat.cast_one] using
          (Nat.cast_div_le (α := ℝ) (m := N) (n := p-1))
      have hrat : (N:ℝ)/((p:ℝ)-1) ≤ 2*(N:ℝ)/p := by
        apply (div_le_div_iff₀ hpred (by positivity : 0 < (p:ℝ))).mpr
        nlinarith [mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr htwo)]
      calc
        (N.factorial.factorization p:ℝ)*Real.log p ≤ (2*(N:ℝ)/p)*Real.log p :=
          mul_le_mul_of_nonneg_right (hfac.trans hrat) hlog
        _ = _ := by ring
    _ = (N:ℝ)*(2*(∑ p ∈ s, Real.log p / p)) := by rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
      linarith [prime_log_weight_le s hB hs]

/-- Every block (B,B^L] of primes has uniformly positive avoidance probability. -/
theorem gap_mass_ge (s : Finset ℕ) {B L : ℕ} (hB : 2 ≤ B)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ B < p ∧ p ≤ B^L) :
    Real.exp (-(4*(L:ℝ))) ≤ ∏ p ∈ s, (1 - (p:ℝ)⁻¹) := by
  have hb1 : (1:ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hb0 := Real.log_pos hb1
  have hlogW := prime_log_weight_le s (B := B^L) (Nat.one_le_pow _ _ (by omega))
    (fun p h => ⟨(hs p h).1, (hs p h).2.2⟩)
  push_cast at hlogW
  rw [Real.log_pow] at hlogW
  have hinv : (∑ p ∈ s, (p:ℝ)⁻¹) ≤ 2 * L := by
    apply le_of_mul_le_mul_left _ hb0
    calc
      Real.log B * (∑ p ∈ s, (p:ℝ)⁻¹) ≤ ∑ p ∈ s, Real.log p/p := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro p hp
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right
          (Real.log_le_log (by positivity) (by exact_mod_cast (hs p hp).2.1.le)) (by positivity)
      _ ≤ _ := by linarith
  have hfac (p : ℕ) (hp : p ∈ s) : Real.exp (-(2*(p:ℝ)⁻¹)) ≤ 1-(p:ℝ)⁻¹ := by
    have htwo : (2:ℝ) ≤ p := by exact_mod_cast (hs p hp).1.two_le
    have hp0 : 0 < (p:ℝ) := by linarith
    have hx : 0 < 1-(p:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
    apply (Real.le_log_iff_exp_le hx).mp
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at h
    have he : (1-(p:ℝ)⁻¹)⁻¹ - 1 ≤ 2*(p:ℝ)⁻¹ := by
      have heq : (1-(p:ℝ)⁻¹)⁻¹ - 1 = 1/((p:ℝ)-1) := by
        have hne : (p:ℝ)-1 ≠ 0 := by linarith
        field_simp [hp0.ne',hne]; ring
      rw [heq, ← div_eq_mul_inv]
      apply (div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-1) hp0).mpr
      linarith
    linarith
  calc
    _ ≤ Real.exp (∑ p ∈ s, -(2*(p:ℝ)⁻¹)) := by
      apply Real.exp_le_exp.mpr
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      linarith
    _ = ∏ p ∈ s, Real.exp (-(2*(p:ℝ)⁻¹)) := Real.exp_sum ..
    _ ≤ _ := Finset.prod_le_prod (fun p _ => (Real.exp_pos _).le) hfac

end SAbundantDensity

namespace SAbundantDensity
open Finset Filter
open scoped BigOperators Classical

def PeriodAt (P : ℕ → Prop) (q : ℕ) : Prop := ∀ n, 1 ≤ n → (P (n+q) ↔ P n)

lemma PeriodAt.mul {P : ℕ → Prop} {p : ℕ} (h : PeriodAt P p) (q : ℕ) :
    PeriodAt P (p*q) := by
  intro n hn
  simpa only [Nat.mul_comm q p] using period_mul h q n hn

lemma PeriodAt.and {P Q : ℕ → Prop} {p q : ℕ} (hP : PeriodAt P p) (hQ : PeriodAt Q q) :
    PeriodAt (fun n => P n ∧ Q n) (p*q) := by
  intro n hn
  exact and_congr (hP.mul q n hn) (period_mul hQ p n hn)

lemma PeriodAt.not {P : ℕ → Prop} {p : ℕ} (hP : PeriodAt P p) :
    PeriodAt (fun n => ¬ P n) p := fun n hn => not_congr (hP n hn)

lemma PeriodAt.residue {P : ℕ → Prop} {p : ℕ} (h : PeriodAt P p) (n : ℕ) :
    P (n+1) ↔ P (n%p+1) := by
  have eq : n%p + 1 + (n/p)*p = n+1 := by
    have := Nat.mod_add_div n p
    rw [Nat.mul_comm (n/p) p]
    omega
  simpa only [eq] using period_mul h (n/p) (n%p+1) (by omega)

noncomputable def residues (P : ℕ → Prop) (p : ℕ) :=
  (Finset.range p).filter (fun n => P (n+1))

lemma mem_residues {P : ℕ → Prop} {x p : ℕ} : x ∈ residues P p ↔ x<p ∧ P (x+1) := by simp [residues]

lemma card_residues (P : ℕ → Prop) (p : ℕ) :
    (residues P p).card = ((Finset.Icc 1 p).filter P).card := by
  apply Finset.card_bij (fun n _ => n+1)
  · intro n hn
    obtain ⟨hnr,hnp⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,Nat.succ_le_of_lt (Finset.mem_range.mp hnr)⟩,hnp⟩
  · intros; omega
  · intro n hn
    obtain ⟨hni,hnp⟩ := Finset.mem_filter.mp hn
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hni
    have e : n-1+1=n := by omega
    refine ⟨n-1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),e.symm ▸ hnp⟩,e⟩

lemma PeriodAt.limit {P : ℕ → Prop} {p : ℕ} (h : PeriodAt P p) (hp : 0<p) :
    Tendsto (freq P) atTop (nhds (((residues P p).card:ℝ)/p)) := by
  rw [card_residues]
  exact (periodic_density hp P h).congr fun N => (freq_eq_ncard P N).symm

lemma card_residues_coprime {P Q : ℕ → Prop} {p q : ℕ}
    (hP : PeriodAt P p) (hQ : PeriodAt Q q) (hp : 0<p) (hq : 0<q) (h : p.Coprime q) :
    (residues (fun n => P n ∧ Q n) (p*q)).card =
      (residues P p).card * (residues Q q).card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun n _ => (n%p,n%q))
  · intro n hn
    obtain ⟨_,h1,h2⟩ := mem_residues.mp hn
    exact Finset.mem_product.mpr
      ⟨mem_residues.mpr ⟨Nat.mod_lt n hp,(hP.residue n).mp h1⟩,
       mem_residues.mpr ⟨Nat.mod_lt n hq,(hQ.residue n).mp h2⟩⟩
  · intro a ha b hb hab
    have e : a ≡ b [MOD p*q] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp
      ⟨congrArg Prod.fst hab,congrArg Prod.snd hab⟩
    exact e.eq_of_lt_of_lt (mem_residues.mp ha).1
      (mem_residues.mp hb).1
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨har,hPa⟩ := mem_residues.mp ha
    obtain ⟨hbr,hQb⟩ := mem_residues.mp hb
    let z := Nat.chineseRemainder h a b
    have za : z.val%p=a := Eq.trans z.property.1 (Nat.mod_eq_of_lt har)
    have zb : z.val%q=b := Eq.trans z.property.2 (Nat.mod_eq_of_lt hbr)
    refine ⟨z.val,mem_residues.mpr ⟨Nat.chineseRemainder_lt_mul h _ _ hp.ne' hq.ne',?_,?_⟩,Prod.ext za zb⟩
    · exact (hP.residue _).mpr (za.symm ▸ hPa)
    · exact (hQ.residue _).mpr (zb.symm ▸ hQb)

lemma tendsto_freq_and_of_coprime {P Q : ℕ → Prop} {p q : ℕ} {a b : ℝ}
    (hP : PeriodAt P p) (hQ : PeriodAt Q q) (hp : 0<p) (hq : 0<q) (h : p.Coprime q)
    (hPa : Tendsto (freq P) atTop (nhds a)) (hQb : Tendsto (freq Q) atTop (nhds b)) :
    Tendsto (freq (fun n => P n ∧ Q n)) atTop (nhds (a*b)) := by
  rw [tendsto_nhds_unique hPa (hP.limit hp), tendsto_nhds_unique hQb (hQ.limit hq)]
  have H := (hP.and hQ).limit (Nat.mul_pos hp hq)
  rwa [card_residues_coprime hP hQ hp hq h,Nat.cast_mul,Nat.cast_mul,← div_mul_div_comm] at H

end SAbundantDensity

namespace SAbundantDensity
open scoped Classical

/-- A positive period using only primes from the indicated initial segment. -/
def SmoothLocal (B : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (∀ p ∈ q.primeFactors, p ≤ B) ∧
    ∀ n : ℕ, 1 ≤ n → (P (n+q) ↔ P n)

lemma SmoothLocal.toLocal {B : ℕ} {P : ℕ → Prop} (h : SmoothLocal B P) : LocalPred P := by
  obtain ⟨q,hq,_,ht⟩ := h
  exact ⟨q,hq,ht⟩

lemma SmoothLocal.mono {B C : ℕ} {P : ℕ → Prop} (h : SmoothLocal B P) (hBC : B ≤ C) :
    SmoothLocal C P := by
  obtain ⟨q,hq,hp,ht⟩ := h
  exact ⟨q,hq,fun p hm => (hp p hm).trans hBC,ht⟩

lemma smoothLocal_const (B : ℕ) (C : Prop) : SmoothLocal B (fun _ => C) :=
  ⟨1,by decide,by simp,fun _ _ => Iff.rfl⟩

lemma SmoothLocal.congr {B : ℕ} {P Q : ℕ → Prop} (h : SmoothLocal B P)
    (he : ∀ n, 1 ≤ n → (P n ↔ Q n)) : SmoothLocal B Q := by
  obtain ⟨q,hq,hs,ht⟩ := h
  exact ⟨q,hq,hs,fun n hn => (he _ (by omega)).symm.trans ((ht _ hn).trans (he _ hn))⟩

lemma SmoothLocal.not {B : ℕ} {P : ℕ → Prop} (h : SmoothLocal B P) :
    SmoothLocal B (fun n => ¬ P n) := by
  obtain ⟨q,hq,hs,ht⟩ := h
  exact ⟨q,hq,hs,fun n hn => not_congr (ht n hn)⟩

lemma smoothLocal_prime_dvd {B p : ℕ} (hp : p.Prime) (hB : p ≤ B) :
    SmoothLocal B (fun n => p ∣ n) := by
  refine ⟨p,hp.pos,?_,fun _ _ => Nat.dvd_add_left (dvd_refl p)⟩
  intro q hq
  obtain ⟨hqprime,hd,_⟩ := Nat.mem_primeFactors.mp hq
  exact ((Nat.prime_dvd_prime_iff_eq hqprime hp).mp hd) ▸ hB

lemma smooth_of_mul {B u v : ℕ} (hu : (∀ p ∈ u.primeFactors, p ≤ B))
    (hv : (∀ p ∈ v.primeFactors, p ≤ B)) : ∀ p ∈ (u*v).primeFactors, p ≤ B := by
  intro p hp
  obtain ⟨hpr,hd,hz⟩ := Nat.mem_primeFactors.mp hp
  rcases hpr.dvd_mul.mp hd with h | h
  · exact hu p (Nat.mem_primeFactors.mpr ⟨hpr,h,left_ne_zero_of_mul hz⟩)
  · exact hv p (Nat.mem_primeFactors.mpr ⟨hpr,h,right_ne_zero_of_mul hz⟩)

lemma SmoothLocal.combine {B : ℕ} {P Q : ℕ → Prop} (hP : SmoothLocal B P) (hQ : SmoothLocal B Q)
    (f : Prop → Prop → Prop) : SmoothLocal B (fun n => f (P n) (Q n)) := by
  obtain ⟨p,hp,hps,hP⟩ := hP
  obtain ⟨q,hq,hqs,hQ⟩ := hQ
  refine ⟨p*q,Nat.mul_pos hp hq,smooth_of_mul hps hqs,fun n hn => ?_⟩
  have a : P (n+p*q) ↔ P n := by simpa only [Nat.mul_comm q p] using period_mul hP q n hn
  have b : Q (n+p*q) ↔ Q n := period_mul hQ p n hn
  change f (P (n+p*q)) (Q (n+p*q)) ↔ f (P n) (Q n)
  rw [propext a,propext b]

lemma smoothLocal_exists_finset {ι : Type*} (B : ℕ) (s : Finset ι) (P : ι → ℕ → Prop)
    (h : ∀ i ∈ s, SmoothLocal B (P i)) : SmoothLocal B (fun n => ∃ i ∈ s, P i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smoothLocal_const B False
  | @insert i s hi ih =>
    have h1 := h i (Finset.mem_insert_self _ _)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact (h1.combine h2 Or).congr (by intros; simp)

lemma smoothLocal_fiber (B m : ℕ) : SmoothLocal B (fun n => smoothCore B n = m) := by
  by_cases h : 1 ≤ m ∧ ∀ p ∈ m.primeFactors, p ≤ B
  · let s := (Finset.range (B+1)).filter Nat.Prime
    have hs : ∀ p ∈ (∏ q ∈ s, q).primeFactors, p ≤ B := by
      intro p hp
      have ⟨hpr,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
      obtain ⟨q,hq,hpq⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).mp hdiv
      obtain ⟨hqB,hqp⟩ := Finset.mem_filter.mp hq
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hpr hqp).mp hpq
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hqB)
    obtain ⟨hq,ht⟩ := smooth_fiber_periodic (y:=B) h.1 h.2
    exact ⟨_,hq,smooth_of_mul h.2 hs,ht⟩
  · apply (smoothLocal_const B False).congr
    intro n hn
    obtain ⟨h1,_,_,_,hs,_⟩ := smooth_rough_decomp B n hn
    refine ⟨False.elim,fun he => ?_⟩
    change smoothCore B n = m at he
    subst m
    exact h ⟨h1,hs⟩

/-- Finite lookup tables in the bounded smooth part have a period coprime to
every prime above the smoothness cutoff. -/
theorem smoothLocal_bounded (B A : ℕ) (W : ℕ → Prop) :
    SmoothLocal B (fun n => smoothCore B n ≤ A ∧ W (smoothCore B n)) := by
  classical
  let s := (Finset.range (A+1)).filter W
  apply (smoothLocal_exists_finset B s (fun i n => smoothCore B n = i)
    (fun i _ => smoothLocal_fiber B i)).congr
  intro n _
  constructor
  · rintro ⟨i,hi,rfl⟩
    have ⟨hle,hw⟩ := Finset.mem_filter.mp hi
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hle),hw⟩
  · rintro ⟨hle,hw⟩
    exact ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle),hw⟩,rfl⟩

lemma smoothLocal_gap (b y : ℕ) : SmoothLocal y (gap b y) := by
  classical
  let s := (Finset.range (y+1)).filter (fun p => p.Prime ∧ b < p)
  have h := smoothLocal_exists_finset y s (fun p n => p ∣ n) (by
    intro p hp
    obtain ⟨hpy,hpr,_⟩ := Finset.mem_filter.mp hp
    exact smoothLocal_prime_dvd hpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hpy)))
  apply h.not.congr
  intro n _
  change (¬ ∃ p ∈ s, p ∣ n) ↔ gap b y n
  constructor
  · intro hh p hpr hbp hpy hd
    exact hh ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpy),hpr,hbp⟩,hd⟩
  · rintro hh ⟨p,hp,hd⟩
    obtain ⟨hpy,hpr,hbp⟩ := Finset.mem_filter.mp hp
    exact hh p hpr hbp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hpy)) hd

end SAbundantDensity

namespace SAbundantDensity
open Finset Filter
open scoped BigOperators Classical

def gapPrimes (b y : ℕ) := (Finset.Ioc b y).filter Nat.Prime
def avoids (s : Finset ℕ) (n : ℕ) := ∀ p ∈ s, ¬p ∣ n

lemma gap_iff (b y n : ℕ) : gap b y n ↔ avoids (gapPrimes b y) n := by
  unfold gap avoids gapPrimes
  simp only [Finset.mem_filter,Finset.mem_Ioc]
  constructor
  · intro h p hp
    exact h p hp.2 hp.1.1 hp.1.2
  · intro h p hp h1 h2
    exact h p ⟨⟨h1,h2⟩,hp⟩

lemma avoids_period (s : Finset ℕ) : PeriodAt (avoids s) (∏ p ∈ s, p) := by
  intro n hn
  unfold avoids
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  exact not_congr (Nat.dvd_add_left (Finset.dvd_prod_of_mem (fun p : ℕ => p) hp))

lemma tendsto_freq_not_dvd {p : ℕ} (hp : 0<p) :
    Tendsto (freq (fun n => ¬p ∣ n)) atTop (nhds (1-(p:ℝ)⁻¹)) := by
  have hper : PeriodAt (fun n => ¬p ∣ n) p :=
    fun _ _ => not_congr (Nat.dvd_add_left (dvd_refl p))
  have eq : (@Finset.filter ℕ (fun n => ¬p ∣ n) (fun _ => Classical.propDecidable _) (Finset.Icc 1 p)) = Finset.Icc 1 (p-1) := by
    ext n
    simp only [Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1,h2⟩,h⟩
      have hne : n ≠ p := fun e => h (e ▸ dvd_refl p)
      omega
    · rintro ⟨h1,h2⟩
      exact ⟨⟨h1,by omega⟩,fun hd => (by have := Nat.le_of_dvd h1 hd; omega)⟩
  have h := hper.limit hp
  rw [card_residues,eq] at h
  have hcard : (Finset.Icc 1 (p-1)).card=p-1 := by simp
  rw [hcard,Nat.cast_sub (by omega : 1≤p),Nat.cast_one,sub_div,div_self (Nat.cast_ne_zero.mpr hp.ne'),one_div] at h
  exact h

lemma avoids_density (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    Tendsto (freq (avoids s)) atTop (nhds (∏ p ∈ s, (1-(p:ℝ)⁻¹))) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : (avoids ∅) = fun _ => True := by funext n; simp [avoids]
    simp only [he,Finset.prod_empty]
    have H := (show PeriodAt (fun _ => True) 1 from fun _ _ => Iff.rfl).limit (by decide)
    simpa [residues] using H
  | @insert p s hp ih =>
    have hprime := h p (Finset.mem_insert_self p s)
    have hs (q) (hq : q ∈ s) := h q (Finset.mem_insert_of_mem hq)
    have hc : p.Coprime (∏ q ∈ s, q) := hprime.coprime_iff_not_dvd.mpr (by
      intro hdiv
      obtain ⟨q,hq,hd⟩ := (Prime.dvd_finsetProd_iff hprime.prime _).mp hdiv
      exact hp (((Nat.prime_dvd_prime_iff_eq hprime (hs q hq)).mp hd).symm ▸ hq))
    have hper : PeriodAt (fun n => ¬p ∣ n) p :=
      fun _ _ => not_congr (Nat.dvd_add_left (dvd_refl p))
    have hlim := tendsto_freq_and_of_coprime hper (avoids_period s)
      hprime.pos (Finset.prod_pos fun q hq => (hs q hq).pos) hc (tendsto_freq_not_dvd hprime.pos) (ih hs)
    have he : avoids (insert p s) = fun n => ¬p ∣ n ∧ avoids s n := by
      funext n
      simp [avoids]
    rwa [he,Finset.prod_insert hp]

theorem gap_trial {P : ℕ → Prop} {b : ℕ} (y : ℕ) {d : ℝ} (hP : SmoothLocal b P)
    (hd : Tendsto (freq P) atTop (nhds d)) :
    Tendsto (freq (fun n => P n ∧ gap b y n)) atTop
      (nhds (d * ∏ p ∈ gapPrimes b y, (1-(p:ℝ)⁻¹))) := by
  let s := gapPrimes b y
  obtain ⟨q,hq,hsq,hper⟩ := hP
  have hmem {p} (hp : p ∈ s) : (b<p ∧ p≤y) ∧ p.Prime := by simpa [s,gapPrimes] using hp
  have hs : ∀ p ∈ s, Nat.Prime p := fun p hp => (hmem hp).2
  have hcop : q.Coprime (∏ p ∈ s,p) := by
    refine Nat.coprime_of_dvd fun p hp hdq hdp => ?_
    obtain ⟨u,hu,hpu⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdp
    have hpu' := (Nat.prime_dvd_prime_iff_eq hp (hs u hu)).mp hpu
    have hsmall := hsq p (Nat.mem_primeFactors.mpr ⟨hp,hdq,hq.ne'⟩)
    have hbig := (hmem hu).1.1
    omega
  have hlim := tendsto_freq_and_of_coprime hper (avoids_period s) hq
    (Finset.prod_pos fun p hp => (hs p hp).pos) hcop hd (avoids_density s hs)
  have he : (fun n => P n ∧ gap b y n) = (fun n => P n ∧ avoids s n) := by
    funext n
    rw [gap_iff]
  rwa [he]

end SAbundantDensity

namespace GranvillePositive
open Finset Filter Topology SAbundantDensity
open scoped Classical

-- The following divisor-pairing lemma is due to mwiederrecht (reduction 124643).
private lemma sum_properDivisors_div_eq_roughTail {y n m r : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hmnr : m * r = n)
    (hsmooth : ∀ p ∈ m.primeFactors, p ≤ y)
    (hrough : ∀ p ∈ r.primeFactors, y < p) :
    (∑ u ∈ r.properDivisors, (u : ℝ)) / (r : ℝ) =
      ∑ v ∈ n.divisors.filter (fun v => 1 < v ∧ ∀ p ∈ v.primeFactors, y < p),
        (1 : ℝ) / (v : ℝ) := by
  have hr0 : r ≠ 0 := by omega
  have hn0 : n ≠ 0 := by subst hmnr; exact mul_ne_zero (by omega) hr0
  have hcop : Nat.Coprime m r := by
    refine Nat.coprime_of_dvd fun p hp hpm hpr => ?_
    have h1 : p ≤ y := hsmooth p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
    have h2 : y < p := hrough p (Nat.mem_primeFactors.mpr ⟨hp, hpr, hr0⟩)
    omega
  have hfilt : n.divisors.filter (fun v => 1 < v ∧ ∀ p ∈ v.primeFactors, y < p) =
      r.divisors.filter (1 < ·) := by
    ext v
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hvn, _⟩, hv1, hvp⟩
      refine ⟨⟨?_, hr0⟩, hv1⟩
      have hcopvm : Nat.Coprime v m := by
        refine Nat.coprime_of_dvd fun p hp hpv hpm => ?_
        have h1 : y < p := hvp p (Nat.mem_primeFactors.mpr ⟨hp, hpv, by omega⟩)
        have h2 : p ≤ y := hsmooth p (Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩)
        omega
      rw [← hmnr] at hvn
      exact hcopvm.dvd_of_dvd_mul_left hvn
    · rintro ⟨⟨hvr, _⟩, hv1⟩
      refine ⟨⟨hvr.trans (hmnr ▸ dvd_mul_left r m), hn0⟩, hv1, fun p hp => ?_⟩
      obtain ⟨hpr, hpv, _⟩ := Nat.mem_primeFactors.mp hp
      exact hrough p (Nat.mem_primeFactors.mpr ⟨hpr, hpv.trans hvr, hr0⟩)
  rw [hfilt, Finset.sum_div]
  refine Finset.sum_bij (fun u _ => r / u) ?_ ?_ ?_ ?_
  · intro u hu
    obtain ⟨hur, hult⟩ := Nat.mem_properDivisors.mp hu
    have hu0 : 0 < u := Nat.pos_of_dvd_of_pos hur (by omega)
    refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hur, hr0⟩, ?_⟩
    exact (Nat.lt_div_iff_mul_lt' hur 1).mpr (by omega)
  · intro u₁ hu₁ u₂ hu₂ h
    have h1 := Nat.mul_div_cancel' (Nat.mem_properDivisors.mp hu₁).1
    have h2 := Nat.mul_div_cancel' (Nat.mem_properDivisors.mp hu₂).1
    have hpos : 0 < r / u₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_properDivisors.mp hu₁).1)
      (Nat.pos_of_dvd_of_pos (Nat.mem_properDivisors.mp hu₁).1 (by omega))
    rw [← h] at h2
    exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
  · intro v hv
    obtain ⟨hv', hv1⟩ := Finset.mem_filter.mp hv
    have hvr : v ∣ r := (Nat.mem_divisors.mp hv').1
    refine ⟨r / v, Nat.mem_properDivisors.mpr ⟨Nat.div_dvd_of_dvd hvr, Nat.div_lt_self (by omega) hv1⟩, ?_⟩
    exact Nat.div_div_self hvr hr0
  · intro u hu
    obtain ⟨hur, _⟩ := Nat.mem_properDivisors.mp hu
    have hu0 : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hur (by omega)).ne'
    have hrR : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr0
    have hmul : (u : ℝ) * ((r / u : ℕ) : ℝ) = (r : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hur
    have hdiv0 : ((r / u : ℕ) : ℝ) ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hmul; exact hrR hmul.symm
    rw [div_eq_div_iff hrR hdiv0, one_mul, hmul]

private lemma avoidance_lower (B : ℕ) (hb : 1 ≤ B) :
    1/(B:ℝ) ≤ ∏ p ∈ Nat.primesLE B, (1 - (p:ℝ)⁻¹) := by
  induction B, hb using Nat.le_induction with
  | base => simp [Nat.primesLE_one]
  | succ k hk ih =>
    have hk0 : 0 < (k:ℝ) := by exact_mod_cast hk
    have hs : 0 < (k:ℝ)+1 := by positivity
    rw [Nat.primesLE_succ]
    split
    · rw [Finset.prod_insert (Nat.notMem_primesLE k),Nat.cast_add_one]
      have hnon : 0 ≤ 1-((k:ℝ)+1)⁻¹ :=
        sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
      calc
        _ = (1-((k:ℝ)+1)⁻¹)*(1/(k:ℝ)) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ih hnon
    · rw [Nat.cast_add_one]
      exact (one_div_le_one_div_of_le hk0 (by linarith)).trans ih

private lemma ratio_le_of_rough {y n : ℕ} (_hy : 1 ≤ y) (hn : 1 ≤ n)
    (hrough : ∀ p ∈ n.primeFactors, y < p) :
    (∑ d ∈ n.properDivisors, (d:ℝ))/(n:ℝ) ≤ largeDivisorTail y n := by
  rw [sum_properDivisors_div_eq_roughTail (m := 1) (n := n) (y := y) (by decide) hn
    (Nat.one_mul n) (by simp) hrough]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
  intro v hv
  obtain ⟨hv,h1,hp⟩ := Finset.mem_filter.mp hv
  have hmin := Nat.minFac_prime (by omega : v≠1)
  have hmem := Nat.mem_primeFactors.mpr ⟨hmin,Nat.minFac_dvd v,(by omega : v ≠ 0)⟩
  exact Finset.mem_filter.mpr ⟨hv,(hp _ hmem).trans_le (Nat.le_of_dvd (by omega) (Nat.minFac_dvd v))⟩

/-- For every positive threshold, a positive proportion of all integers have
ordinary proper-divisor sum strictly below that threshold times n. -/
theorem positive_deficient {α : ℝ} (hα : 0<α) :
    ∃ δ : ℝ, 0<δ ∧ ∀ᶠ N : ℕ in atTop, δ ≤
      freq (fun n => (∑ d ∈ n.properDivisors, (d:ℝ)) < α*n) N := by
  let c := Real.exp (-8)
  have hc : 0 < c := Real.exp_pos _
  obtain ⟨k,hk⟩ := exists_nat_gt (1/(α*c))
  let b := max 2 k
  have hb : 2≤b := le_max_left _ _
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have hbk : 1/(α*c)<(b:ℝ) := hk.trans_le (by exact_mod_cast (le_max_right 2 k))
  let P := fun n => gap 1 b n
  let mass := ∏ p ∈ Nat.primesLE b, (1-(p:ℝ)⁻¹)
  have heq : gapPrimes 1 b = Nat.primesLE b := by
    ext p
    simp only [gapPrimes,Finset.mem_filter,Finset.mem_Ioc,Nat.mem_primesLE]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.one_lt,h.1⟩,h.2⟩⟩
  have hP : Tendsto (freq P) atTop (𝓝 mass) := by
    have h := avoids_density (Nat.primesLE b) (fun p hp => Nat.prime_of_mem_primesLE hp)
    have hpred : P = avoids (Nat.primesLE b) := by
      funext n; exact propext (heq ▸ gap_iff 1 b n)
    rwa [← hpred] at h
  let G := fun n => P n ∧ gap b (b^2) n
  let g := ∏ p ∈ gapPrimes b (b^2), (1-(p:ℝ)⁻¹)
  have hg : c ≤ g := by
    convert gap_mass_ge (gapPrimes b (b^2)) (B := b) (L := 2) hb (fun p hp => by
      obtain ⟨h,hp⟩ := Finset.mem_filter.mp hp
      exact ⟨hp,(Finset.mem_Ioc.mp h).1,(Finset.mem_Ioc.mp h).2⟩) using 1 ; norm_num [c]
  have hG : Tendsto (freq G) atTop (𝓝 (mass*g)) :=
    gap_trial (b^2) (smoothLocal_gap 1 b) hP
  let err := 1/((b:ℝ)^2*α)
  have hlow : err < mass*g := by
    have haux : 1 < (b:ℝ)*(α*c) := (div_lt_iff₀ (mul_pos hα hc)).mp hbk
    have hsmall : err < (1/(b:ℝ))*c := by
      dsimp [err]
      apply (div_lt_iff₀ (mul_pos (sq_pos_of_pos hb0) hα)).mpr
      calc
        1 < (b:ℝ)*(α*c) := haux
        _ = _ := by field_simp
    exact hsmall.trans_le (mul_le_mul (avoidance_lower b (by omega)) hg hc.le
      ((show 0 ≤ 1/(b:ℝ) by positivity).trans (avoidance_lower b (by omega))))
  let δ := (mass*g-err)/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  refine ⟨δ,hδ,?_⟩
  have hbelow : δ+err < mass*g := by dsimp [δ]; linarith
  filter_upwards [hG.eventually (lt_mem_nhds hbelow)] with N hN
  have htail := largeDivisorTail_freq (b^2) N (by positivity) α hα
  change δ+err < freq G N at hN
  push_cast at htail
  have hsub := freq_mono (P := G)
    (Q := fun n => (∑ d ∈ n.properDivisors, (d:ℝ)) < α*n ∨ α ≤ largeDivisorTail (b^2) n)
    (fun n hn hg => by
      by_cases ht : α ≤ largeDivisorTail (b^2) n
      · exact Or.inr ht
      · left
        have hrough (p : ℕ) (hp : p ∈ n.primeFactors) : b^2 < p := by
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hd := Nat.dvd_of_mem_primeFactors hp
          by_contra! h
          by_cases h1 : p≤b
          · exact hg.1 p hpr hpr.one_lt h1 hd
          · exact hg.2 p hpr (by omega) h hd
        have hratio := ratio_le_of_rough (y:=b^2) (Nat.one_le_pow _ _ (by omega)) hn hrough
        exact (div_lt_iff₀ (by exact_mod_cast hn : 0<(n:ℝ))).mp
          (hratio.trans_lt (lt_of_not_ge ht))) N
  have hadd := freq_or_le (fun n => (∑ d ∈ n.properDivisors, (d:ℝ)) < α*n)
    (fun n => α ≤ largeDivisorTail (b^2) n) N
  change freq _ N ≤ err at htail
  linarith only [hN,hsub,hadd,htail]

end GranvillePositive

namespace SAbundantDensity
open Filter Topology
open scoped Classical

/-- Each trial predicts the answer on a periodic event. The error on that event
can be made arbitrarily small while its hit rate is bounded uniformly below. -/
def HasTrial (T : ℕ → Prop) (s c : ℝ) : Prop :=
  ∀ F : ℕ → Prop, LocalPred F → ∀ f : ℝ, Tendsto (freq F) atTop (𝓝 f) →
  ∀ η : ℝ, 0 < η → ∃ D W : ℕ → Prop, LocalPred D ∧ LocalPred W ∧
    (∃ g : ℝ, Tendsto (freq (fun n => F n ∧ D n)) atTop (𝓝 g) ∧ c*(f-s) ≤ g) ∧
    ∀ᶠ N : ℕ in atTop, freq (fun n => D n ∧ ¬ (T n ↔ W n)) N ≤ η

lemma freq_split (P Q : ℕ → Prop) (N : ℕ) :
    freq (fun n => P n ∧ ¬ Q n) N = freq P N - freq (fun n => P n ∧ Q n) N := by
  classical
  let I := Finset.Ioc 0 N
  let C := I.filter P
  have hcard := Finset.card_filter_add_card_filter_not (s := C) Q
  have h1 : (@Finset.filter ℕ (fun n => P n ∧ Q n) (fun _ => Classical.propDecidable _) I) =
      C.filter Q := by ext n; simp [C,and_assoc]
  have h2 : (@Finset.filter ℕ (fun n => P n ∧ ¬Q n) (fun _ => Classical.propDecidable _) I) =
      C.filter (fun n => ¬Q n) := by ext n; simp [C,and_assoc]
  unfold freq
  rw [← sub_div]
  apply congrArg (fun x : ℝ => x / N)
  rw [h1,h2]
  have hr : ((C.filter Q).card:ℝ) + (C.filter (fun n => ¬Q n)).card = C.card := by exact_mod_cast hcard
  change ((C.filter (fun n => ¬Q n)).card:ℝ) = (C.card:ℝ) - (C.filter Q).card
  linarith

lemma freq_true_limit : Tendsto (freq (fun _ => True)) atTop (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp [freq,Nat.ne_zero_of_lt hN]

private lemma cover_iter {T : ℕ → Prop} {s c : ℝ} (hs : 0 ≤ s) (hc : c ≤ 1)
    (trial : HasTrial T s c) {η : ℝ} (hη : 0<η) (k : ℕ) :
    ∃ F Q : ℕ → Prop, LocalPred F ∧ LocalPred Q ∧
      (∃ f, Tendsto (freq F) atTop (𝓝 f) ∧ f ≤ s + (1-c)^k) ∧
      ∀ᶠ N : ℕ in atTop, freq (fun n => ¬F n ∧ ¬ (T n ↔ Q n)) N ≤ k*η := by
  induction k with
  | zero =>
    refine ⟨_,_,local_const True,local_const False,⟨1,freq_true_limit,by simp [hs]⟩,?_⟩
    filter_upwards with N
    simp [freq]
  | succ k ih =>
    obtain ⟨F,Q,hF,hQ,⟨f,hf,hfb⟩,he⟩ := ih
    obtain ⟨D,W,hD,hW,⟨g,hg,hgb⟩,he'⟩ := trial F hF f hf η hη
    let newQ := fun n => (F n ∧ W n) ∨ (¬F n ∧ Q n)
    refine ⟨fun n => F n ∧ ¬ D n, newQ,hF.combine hD.not And,
      (hF.combine hW And).combine (hF.not.combine hQ And) Or,⟨f-g,?_,?_⟩,?_⟩
    · exact (hf.sub hg).congr (fun N => (freq_split F D N).symm)
    · rw [pow_succ]
      have hmul := mul_le_mul_of_nonneg_right hfb (sub_nonneg.mpr hc)
      linarith only [hgb,hmul]
    · filter_upwards [he,he'] with N h1 h2
      have hsub := freq_mono (P := fun n => ¬(F n ∧ ¬D n) ∧ ¬(T n ↔ newQ n))
        (Q := fun n => (¬ F n ∧ ¬(T n ↔ Q n)) ∨ (D n ∧ ¬(T n ↔ W n)))
        (fun n _ h => by dsimp [newQ] at h; tauto) N
      have ho := freq_or_le (fun n => ¬ F n ∧ ¬(T n ↔ Q n)) (fun n => D n ∧ ¬(T n ↔ W n)) N
      push_cast
      linarith only [hsub,ho,h1,h2]

theorem approximate_of_trials {T : ℕ → Prop} {s c : ℝ} (hs : 0<s) (hc : 0<c) (hc1 : c ≤ 1)
    (trial : HasTrial T s c) :
    ∃ Q : ℕ → Prop, LocalPred Q ∧
      ∀ᶠ N : ℕ in atTop, freq (fun n => ¬ (T n ↔ Q n)) N ≤ 4*s := by
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hc1) (by linarith : 1-c<1)).eventually
    (gt_mem_nhds hs)).exists
  have hk' : (1-c)^k < s := hk
  let η : ℝ := s/(k+1)
  have hp : 0 < (k:ℝ)+1 := by positivity
  have hη : 0<η := div_pos hs hp
  obtain ⟨F,Q,hF,hQ,⟨f,hf,hfb⟩,he⟩ := cover_iter hs.le hc1 trial hη k
  refine ⟨Q,hQ,?_⟩
  have hf' := hf.eventually (gt_mem_nhds (by linarith : f < 3*s))
  filter_upwards [hf',he] with N h1 h2
  have hsub := freq_mono (P := fun n => ¬ (T n ↔ Q n))
    (Q := fun n => F n ∨ (¬F n ∧ ¬(T n ↔ Q n))) (fun n _ h => by tauto) N
  have ho := freq_or_le F (fun n => ¬F n ∧ ¬(T n ↔ Q n)) N
  have heta : ((k:ℝ)+1)*η = s := by dsimp [η]; field_simp
  change freq F N < 3*s at h1
  nlinarith only [hsub,ho,h1,h2,heta,hη]

end SAbundantDensity

namespace SAbundantDensity
open Finset Real

private lemma log_smoothCore_le (B n : ℕ) :
    Real.log (smoothCore B n) ≤ ∑ p ∈ Nat.primesLE B, (n.factorization p : ℝ)*Real.log p := by
  classical
  unfold smoothCore
  rw [Nat.cast_prod, Real.log_prod]
  · simp only [Nat.cast_pow, Real.log_pow]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨hpr,hB⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hB,Nat.prime_of_mem_primeFactors hpr⟩
    · intro p hp _
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast
        (Nat.prime_of_mem_primesLE hp).one_le))
  · intro p hp
    exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

theorem freq_large_core {B C : ℕ} (hB : 1 ≤ B) (hC : 1 < C) (N : ℕ) :
    freq (fun n => C < smoothCore B n) N ≤ 4*Real.log B/Real.log C := by
  classical
  have hc : 0 < Real.log (C:ℝ) := Real.log_pos (by exact_mod_cast hC)
  let bad := (Finset.Ioc 0 N).filter (fun n => C < smoothCore B n)
  have hcard : (bad.card:ℝ)*Real.log C ≤ (N:ℝ)*(4*Real.log B) := by
    calc
      (bad.card:ℝ)*Real.log C = ∑ _n ∈ bad, Real.log C := by simp
      _ ≤ ∑ n ∈ bad, ∑ p ∈ Nat.primesLE B, (n.factorization p : ℝ)*Real.log p := by
        apply Finset.sum_le_sum
        intro n hn
        apply le_trans _ (log_smoothCore_le B n)
        apply Real.log_le_log (by positivity)
        exact_mod_cast (Finset.mem_filter.mp hn).2.le
      _ ≤ ∑ n ∈ Finset.Ioc 0 N, ∑ p ∈ Nat.primesLE B, (n.factorization p : ℝ)*Real.log p := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        intro n _ _
        apply Finset.sum_nonneg
        intro p hp
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast
          (Nat.prime_of_mem_primesLE hp).one_le))
      _ ≤ _ := smooth_log_sum_le _ hB (fun p hp => (Nat.mem_primesLE.mp hp).symm) N
  by_cases hN : N = 0
  · simp only [freq,hN,Nat.cast_zero,div_zero]
    apply div_nonneg _ hc.le
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hB))
  · have he : freq (fun n => C < smoothCore B n) N = (bad.card:ℝ)/N := by
      unfold freq
      apply congrArg (fun t : Finset ℕ => (t.card:ℝ)/N)
      ext n
      simp only [bad,Finset.mem_filter]
    rw [he]
    apply (div_le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hN : (0:ℝ)<N) hc).mpr
    linarith only [hcard]

theorem freq_large_pow_core {B K : ℕ} (hB : 1 < B) (hK : 0 < K) (N : ℕ) :
    freq (fun n => B^K < smoothCore B n) N ≤ 4/(K:ℝ) := by
  have h := freq_large_core hB.le (one_lt_pow₀ hB (Nat.ne_of_gt hK)) N
  have hb : 0 < Real.log (B:ℝ) := Real.log_pos (by exact_mod_cast hB)
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  push_cast at h
  rw [Real.log_pow] at h
  calc
    _ ≤ _ := h
    _ = _ := by field_simp

end SAbundantDensity

namespace GranvilleAlpha

def divisorTotal (a : ℕ) : ℕ := ∑ d ∈ a.divisors, d

open Classical in
def IsAbundant (α : ℝ) (T : Set ℕ) : Prop :=
  ∀ n : ℕ, n ∈ T ↔ α*n < ((∑ d ∈ n.properDivisors.filter (fun d => d ∉ T), d : ℕ) : ℝ)

def Good (α : ℝ) (a m : ℕ) : Prop :=
  0 < a ∧ 1 < m ∧ a.Coprime m ∧
    ∀ d : ℕ, d ∣ a → ∀ k : ℕ, (k:ℝ) < α*d →
      ((divisorTotal a * (∑ u ∈ m.properDivisors, u) : ℕ) : ℝ) < (α*d-k)*m

private theorem divisorTotal_mono {d a : ℕ} (ha : 0 < a) (hd : d ∣ a) :
    divisorTotal d ≤ divisorTotal a := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro k hk
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hk).1.trans hd,ha.ne'⟩

theorem Good.of_dvd {α : ℝ} {d a m : ℕ} (h : Good α a m) (hd : d ∣ a) : Good α d m := by
  refine ⟨Nat.pos_of_dvd_of_pos hd h.1,h.2.1,h.2.2.1.coprime_dvd_left hd,?_⟩
  intro e he k hk
  apply lt_of_le_of_lt _ (h.2.2.2 e (he.trans hd) k hk)
  exact_mod_cast Nat.mul_le_mul_right (∑ u ∈ m.properDivisors,u) (divisorTotal_mono h.1 hd)

private theorem sum_proper_add_self {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ) :
    (∑ e ∈ m.properDivisors, f e) + f m = ∑ e ∈ m.divisors, f e := by
  have hset : m.properDivisors = m.divisors.erase m := by
    ext e
    rw [Nat.mem_properDivisors,Finset.mem_erase,Nat.mem_divisors]
    constructor
    · rintro ⟨hd,hl⟩
      exact ⟨hl.ne,hd,hm.ne'⟩
    · rintro ⟨hne,hd,_⟩
      exact ⟨hd,lt_of_le_of_ne (Nat.le_of_dvd hm hd) hne⟩
  rw [hset]
  exact Finset.sum_erase_add _ f (Nat.mem_divisors.mpr ⟨dvd_rfl,hm.ne'⟩)

private theorem sum_product_divisors {a m : ℕ} (h : a.Coprime m) (f : ℕ → ℕ) :
    ∑ k ∈ (a*m).divisors, f k = ∑ d ∈ a.divisors, ∑ e ∈ m.divisors, f (d*e) := by
  rw [h.divisors_mul,Finset.sum_map]
  change (∑ x ∈ (a.divisors ×ˢ m.divisors).attach, f (x.val.1*x.val.2)) = _
  rw [Finset.sum_attach _ (fun x : ℕ×ℕ => f (x.1*x.2)),Finset.sum_product]

open Classical in
noncomputable def coreScore (T : Set ℕ) (a m : ℕ) : ℕ :=
  ∑ d ∈ a.properDivisors, if d*m ∈ T then 0 else d

open Classical in
/-- Even if the top layer is exactly at threshold, the bottom divisor 1 gives
a strict crossing. A strictly positive deficit exceeds the lower-layer contribution. -/
theorem test_of_selected_divisors {α : ℝ} {T : Set ℕ} (h1 : 1 ∉ T) {a m : ℕ}
    (h : Good α a m) :
    (α*(a*m:ℕ) < ((∑ d ∈ (a*m).properDivisors.filter (fun d => d ∉ T), d : ℕ):ℝ) ↔
        α*a ≤ (coreScore T a m:ℝ)) ∧
      α*(a*m:ℕ) ≠ ((∑ d ∈ (a*m).properDivisors.filter (fun d => d ∉ T), d : ℕ):ℝ) := by
  classical
  obtain ⟨ha,hm,hcop,hsmall⟩ := h
  have hmp : 0 < m := by omega
  have hprod : 1 < a*m := hm.trans_le (by simpa using Nat.mul_le_mul_right m (show 1 ≤ a from ha))
  let F (k : ℕ) := if k < a*m ∧ k ∉ T then k else 0
  let E := ∑ d ∈ a.divisors, ∑ e ∈ m.properDivisors, F (d*e)
  have hEpos : 0 < E := by
    have hin := Finset.single_le_sum (f := fun e => F (1*e)) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hm)
    have hout := Finset.single_le_sum (f := fun d => ∑ e ∈ m.properDivisors, F (d*e))
      (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨one_dvd a,ha.ne'⟩ : 1 ∈ a.divisors)
    exact lt_of_lt_of_le (by simp [F,hprod,h1] : 0 < F (1*1)) (hin.trans hout)
  have hElt : E ≤ divisorTotal a * (∑ u ∈ m.properDivisors,u) := by
    unfold divisorTotal
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro e he
    dsimp [F]
    split <;> omega
  have htop : (∑ d ∈ a.divisors, F (d*m)) = coreScore T a m * m := by
    rw [← sum_proper_add_self ha,coreScore,Finset.sum_mul]
    have ha0 : F (a*m) = 0 := by simp [F]
    rw [ha0,add_zero]
    apply Finset.sum_congr rfl
    intro d hd
    have hlt := Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hd).2 hmp
    by_cases ht : d*m ∈ T <;> simp [F,hlt,ht]
  have hsum : (∑ k ∈ (a*m).properDivisors.filter (fun k => k ∉ T), k) =
      E + coreScore T a m * m := by
    calc
      _ = ∑ k ∈ (a*m).divisors, F k := by
        rw [← sum_proper_add_self (Nat.mul_pos ha hmp), Finset.sum_filter]
        have ha0 : F (a*m) = 0 := by simp [F]
        rw [ha0,add_zero]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases ht : k ∈ T <;> simp [F,(Nat.mem_properDivisors.mp hk).2,ht]
      _ = ∑ d ∈ a.divisors, ((∑ e ∈ m.properDivisors, F (d*e)) + F (d*m)) := by
        rw [sum_product_divisors hcop]
        exact Finset.sum_congr rfl (fun d _ => (sum_proper_add_self hmp _).symm)
      _ = _ := by rw [Finset.sum_add_distrib,htop]
  rw [hsum]
  push_cast
  have hmR : (0:ℝ) < m := by exact_mod_cast hmp
  have hEP : (0:ℝ) < E := by exact_mod_cast hEpos
  have hle : (E:ℝ) ≤ ((divisorTotal a * (∑ u ∈ m.properDivisors, u) : ℕ) : ℝ) := by exact_mod_cast hElt
  by_cases hs : α*a ≤ (coreScore T a m:ℝ)
  · have H := mul_le_mul_of_nonneg_right hs hmR.le
    exact ⟨⟨fun _ => hs,fun _ => by nlinarith only [H,hEP]⟩,by intro he; nlinarith only [H,hEP,he]⟩
  · have gap := hsmall a dvd_rfl (coreScore T a m) (lt_of_not_ge hs)
    exact ⟨⟨fun hx => by exfalso; nlinarith only [hx,gap,hle],fun hx => (hs hx).elim⟩,
      by intro he; nlinarith only [he,gap,hle]⟩

/-- On a good factorization the ordinary abundancy test is a weak test on
the smooth factor. Even equality on the smooth factor gives strict abundance. -/
theorem ordinary_test {α : ℝ} {a m : ℕ} (h : Good α a m) :
    α*(a*m:ℕ) < ((∑ d ∈ (a*m).properDivisors, d : ℕ):ℝ) ↔
      α*a ≤ ((∑ d ∈ a.properDivisors, d : ℕ):ℝ) := by
  simpa [coreScore] using (test_of_selected_divisors (T := ∅) (by simp) h).1

open Classical in
theorem arbitrary_good_excludes_level {α : ℝ} {T : Set ℕ} (h1 : 1 ∉ T) {a m : ℕ}
    (h : Good α a m) :
    α*(a*m:ℕ) ≠ ((∑ d ∈ (a*m).properDivisors.filter (fun d => d ∉ T), d : ℕ):ℝ) :=
  (test_of_selected_divisors h1 h).2

open Classical in
theorem top_test_full {α : ℝ} (hα : 0<α) {T : Set ℕ} (hT : IsAbundant α T) {a m : ℕ}
    (h : Good α a m) : (a*m ∈ T ↔ α*a ≤ (coreScore T a m:ℝ)) ∧
      α*(a*m:ℕ) ≠ ((∑ d ∈ (a*m).properDivisors.filter (fun d => d ∉ T), d : ℕ):ℝ) := by
  have h1 : 1 ∉ T := by
    intro hx
    have bad := (hT 1).mp hx
    simp at bad
    linarith
  exact ⟨(hT _).trans (test_of_selected_divisors h1 h).1,(test_of_selected_divisors h1 h).2⟩

open Classical in
theorem good_excludes_perfect {α : ℝ} (hα : 0 < α) {T : Set ℕ} (hT : IsAbundant α T)
    {a m : ℕ} (h : Good α a m) :
    α*(a*m:ℕ) ≠ ((∑ d ∈ (a*m).properDivisors.filter (fun d => d ∉ T), d : ℕ):ℝ) :=
  (top_test_full hα hT h).2

theorem representative_equiv {α : ℝ} (hα : 0<α) {T : Set ℕ} (hT : IsAbundant α T) (a : ℕ) :
    ∀ m r : ℕ, Good α a m → Good α a r → (a*m ∈ T ↔ a*r ∈ T) := by
  classical
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro m r hm hr
    rw [(top_test_full hα hT hm).1,(top_test_full hα hT hr).1]
    have he : coreScore T a m = coreScore T a r := by
      unfold coreScore
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨hdv,hlt⟩ := Nat.mem_properDivisors.mp hd
      rw [ih d hlt m r (hm.of_dvd hdv) (hr.of_dvd hdv)]
    rw [he]

def lookup (α : ℝ) (T : Set ℕ) (a : ℕ) : Prop :=
  ∃ r : ℕ, Good α a r ∧ a*r ∈ T

theorem mem_iff_lookup {α : ℝ} (hα : 0<α) {T : Set ℕ} (hT : IsAbundant α T) {a m : ℕ} (h : Good α a m) :
    a*m ∈ T ↔ lookup α T a := by
  constructor
  · intro hx
    exact ⟨m,h,hx⟩
  · rintro ⟨r,hr,hx⟩
    exact (representative_equiv hα hT a m r h hr).mpr hx

end GranvilleAlpha

namespace SAbundantDensity
open Finset
open scoped Classical

theorem alpha_good_from_gap {α : ℝ} {b y A n q : ℕ} (hn : A < n) (hby : b ≤ y)
    (hg : gap b y n) (hc : smoothCore b n ≤ A)
    (ht : largeDivisorTail y n < 1/((A:ℝ)^3)) (hq : ¬ q ∣ n)
    (hsep : ∀ d k : ℕ, 0 < d → d ≤ A → 0 < α*d-k → α*d-k < 1/(A:ℝ) → q ∣ d) :
    ∃ m, smoothCore b n * m = n ∧ GranvilleAlpha.Good α (smoothCore b n) m := by
  have hpos : 1 ≤ n := by omega
  let a := smoothCore y n
  let m := ∏ p ∈ n.primeFactors.filter (fun p => ¬p≤y), p^n.factorization p
  rw [smoothCore_gap hby hg] at hc ⊢
  obtain ⟨ha,hm,he,hd,hs,hr⟩ := smooth_rough_decomp y n hpos
  change (1 ≤ a) at ha
  change (1 ≤ m) at hm
  change (a * m = n) at he
  change a ≤ A at hc
  have hm1 : 1 < m := by
    by_contra! h
    have : m=1 := by omega
    simp [this] at he
    omega
  refine ⟨m,he,ha,hm1,hd,?_⟩
  have hratio := sum_properDivisors_div_eq_roughTail ha hm he hs hr
  have hle : (∑ d ∈ m.properDivisors, (d:ℝ))/(m:ℝ) ≤ largeDivisorTail y n := by
    rw [hratio]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (by intros; positivity)
    intro v hv
    obtain ⟨hv,h1,hp⟩ := Finset.mem_filter.mp hv
    have hmin := Nat.minFac_prime (by omega : v ≠ 1)
    have hmem := Nat.mem_primeFactors.mpr ⟨hmin,Nat.minFac_dvd v,(by omega : v ≠ 0)⟩
    exact Finset.mem_filter.mpr ⟨hv,(hp _ hmem).trans_le (Nat.le_of_dvd (by omega) (Nat.minFac_dvd v))⟩
  have hA : 0 < (A:ℝ) := by exact_mod_cast (by omega : 0<A)
  have hσ : GranvilleAlpha.divisorTotal a ≤ A^2 := calc
    _ ≤ ∑ _ ∈ a.divisors, A := Finset.sum_le_sum (fun d hdv =>
      (Nat.le_of_dvd ha (Nat.mem_divisors.mp hdv).1).trans hc)
    _ ≤ A^2 := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      rw [pow_two]
      apply Nat.mul_le_mul_right
      exact (Nat.card_divisors_le_self a).trans hc
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hineq := (div_lt_div_iff₀ hmR (pow_pos hA 3)).mp (hle.trans_lt ht)
  intro d hdv k hk
  have hdpos := Nat.pos_of_dvd_of_pos hdv ha
  have hsub : 1/(A:ℝ) ≤ α*d-k := by
    by_contra! hx
    have H := hsep d k hdpos ((Nat.le_of_dvd ha hdv).trans hc) (sub_pos.mpr hk) hx
    exact hq (H.trans (hdv.trans ⟨m,he.symm⟩))
  push_cast
  calc
    _ ≤ (A:ℝ)^2*(∑ e ∈ m.properDivisors, (e:ℝ)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hσ
    _ < (1/(A:ℝ))*m := by
      rw [one_div_mul_eq_div]
      apply (lt_div_iff₀ hA).mpr
      linarith only [hineq]
    _ ≤ _ := mul_le_mul_of_nonneg_right hsub hmR.le

end SAbundantDensity

namespace SAbundantDensity
open Filter Topology
open scoped Classical

theorem small_denominator_separation (α : ℝ) (hα : 0 ≤ α) (M : ℕ) :
    ∀ᶠ A : ℕ in atTop, ∀ q k : ℕ, q ≤ M → 0 < α*q-k → 1/(A:ℝ) ≤ α*q-k := by
  obtain ⟨K,hK⟩ := exists_nat_gt (α*(M:ℝ))
  let s := Finset.range (M+1) ×ˢ Finset.range (K+1)
  have hsep : ∀ᶠ A : ℕ in atTop, ∀ v ∈ s,
      0 < α*(v.1:ℝ)-v.2 → 1/(A:ℝ) ≤ α*(v.1:ℝ)-v.2 := by
    apply s.eventually_all.mpr
    intro v _
    by_cases h : 0 < α*(v.1:ℝ)-v.2
    · have ht : Tendsto (fun A : ℕ => (1:ℝ)/(A:ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      filter_upwards [ht.eventually (gt_mem_nhds h)] with A hA
      exact fun _ => le_of_lt hA
    · exact Filter.Eventually.of_forall (fun A he => False.elim (h he))
  filter_upwards [hsep] with A hA
  intro q k hq hk
  have hle : (k:ℝ) < (K:ℝ) := by
    have := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq : (q:ℝ) ≤ M) hα
    linarith
  have hkn : k < K := by exact_mod_cast hle
  exact hA (q,k) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
    Finset.mem_range.mpr (by omega)⟩) hk

private theorem same_lower_fraction {α : ℝ} {A d e k j : ℕ} (hA : 0 < A)
    (hd : d ≤ A) (he : e ≤ A) (hk : 0 < α*d-k) (hj : 0 < α*e-j)
    (hk' : α*d-k < 1/(A:ℝ)) (hj' : α*e-j < 1/(A:ℝ)) : k*e = j*d := by
  have hAR : (0:ℝ) < A := by exact_mod_cast hA
  have bound₁ : (α*d-k)*(e:ℝ) < 1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he) hk.le).trans_lt ((lt_div_iff₀ hAR).mp hk')
  have bound₂ : (α*e-j)*(d:ℝ) < 1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd) hj.le).trans_lt ((lt_div_iff₀ hAR).mp hj')
  have pos₁ := mul_nonneg hk.le (Nat.cast_nonneg (α := ℝ) e)
  have pos₂ := mul_nonneg hj.le (Nat.cast_nonneg (α := ℝ) d)
  have h1 : (k:ℝ)*e < (j:ℝ)*d + 1 := by linarith only [bound₂,pos₁]
  have h2 : (j:ℝ)*d < (k:ℝ)*e + 1 := by linarith only [bound₁,pos₂]
  have h1' : k*e < j*d+1 := by exact_mod_cast h1
  have h2' : j*d < k*e+1 := by exact_mod_cast h2
  omega

/-- At a sufficiently large cutoff, every strictly positive error below 1/A
comes from a multiple of one common large denominator. -/
theorem common_large_denominator (α : ℝ) (hα : 0 ≤ α) (M : ℕ) :
    ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ q : ℕ, M < q ∧
      ∀ d k : ℕ, 0 < d → d ≤ A → 0 < α*d-k → α*d-k < 1/(A:ℝ) → q ∣ d := by
  obtain ⟨a₀,ha₀⟩ := eventually_atTop.mp (small_denominator_separation α hα M)
  refine ⟨max 1 a₀,fun A hA => ?_⟩
  have hAp : 0 < A := (le_max_left 1 a₀).trans hA
  have hsep := ha₀ A ((le_max_right 1 a₀).trans hA)
  by_cases h : ∃ d k : ℕ, 0 < d ∧ d ≤ A ∧ 0 < α*d-k ∧ α*d-k < 1/(A:ℝ)
  · obtain ⟨d,k,hd,hdA,hk,hk'⟩ := h
    let g := d.gcd k
    let q := d/g
    let j := k/g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left k hd
    have hdg : g*q = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d k)
    have hkg : g*j = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right d k)
    have hcop : q.Coprime j := Nat.coprime_div_gcd_div_gcd hg
    have hdR : (g:ℝ)*q = d := by exact_mod_cast hdg
    have hkR : (g:ℝ)*j = k := by exact_mod_cast hkg
    have hε : (g:ℝ)*(α*q-j) = α*d-k := by rw [←hdR,←hkR]; ring
    have hg1 : (1:ℝ) ≤ g := by exact_mod_cast hg
    have hp : 0 < α*q-j := pos_of_mul_pos_right (hε.symm ▸ hk) (by positivity : (0:ℝ) ≤ g)
    have hl : α*q-j < 1/(A:ℝ) := calc
      _ ≤ (g:ℝ)*(α*q-j) := by simpa using mul_le_mul_of_nonneg_right hg1 hp.le
      _ < _ := hε ▸ hk'
    refine ⟨q,lt_of_not_ge (fun hq => (hsep q j hq hp).not_gt hl),?_⟩
    intro e l he heA hpos hlt
    have hcross := same_lower_fraction hAp hdA heA hk hpos hk' hlt
    have heq : j*e = l*q := by
      apply Nat.eq_of_mul_eq_mul_left hg
      calc
        g*(j*e) = k*e := by rw [←Nat.mul_assoc,hkg]
        _ = l*d := hcross
        _ = g*(l*q) := by rw [←hdg]; ring
    apply hcop.dvd_of_dvd_mul_left
    rw [heq]
    exact dvd_mul_left _ _
  · exact ⟨M+1,by omega,fun d k hd hA h1 h2 => (h ⟨d,k,hd,hA,h1,h2⟩).elim⟩

theorem freq_multiples_le (q N : ℕ) (_hq : 0<q) :
    freq (fun n => q ∣ n) N ≤ 1/(q:ℝ) := by
  classical
  unfold freq
  have he : (@Finset.filter ℕ (fun n => q ∣ n) (fun _ => Classical.propDecidable _) (Finset.Ioc 0 N)) =
      (Finset.Ioc 0 N).filter (fun n => q ∣ n) := by ext n; simp
  rw [he,Nat.Ioc_filter_dvd_card_eq_div]
  by_cases hN : N=0
  · simp [hN]
  · have hNR : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    apply (div_le_iff₀ hNR).mpr
    calc
      _ ≤ (N:ℝ)/q := Nat.cast_div_le
      _ = _ := by ring

/-- The multiples of all near-threshold denominators together have uniformly
small frequency, even when the threshold is irrational. -/
theorem rare_lower_denominators (α : ℝ) (hα : 0 ≤ α) (η : ℝ) (hη : 0 < η) :
    ∃ A₀ : ℕ, ∀ A ≥ A₀, ∃ q : ℕ, 0 < q ∧
      (∀ d k : ℕ, 0 < d → d ≤ A → 0 < α*d-k → α*d-k < 1/(A:ℝ) → q ∣ d) ∧
      ∀ N : ℕ, freq (fun n => q ∣ n) N ≤ η := by
  obtain ⟨M,hM⟩ := exists_nat_gt (1/η)
  obtain ⟨a₀,h₀⟩ := common_large_denominator α hα M
  refine ⟨a₀,fun A hA => ?_⟩
  obtain ⟨q,hq,ht⟩ := h₀ A hA
  have hpos : 0 < q := by omega
  have hr : (0:ℝ) < q := by exact_mod_cast hpos
  have he : (1:ℝ)/η < q := hM.trans (Nat.cast_lt.mpr hq)
  have hbound : (1:ℝ)/q ≤ η := (div_le_iff₀ hr).mpr (by
    have H := (div_lt_iff₀ hη).mp he
    linarith only [H])
  exact ⟨q,hpos,ht,fun N => (freq_multiples_le q N hpos).trans hbound⟩

end SAbundantDensity

namespace SAbundantDensity
open Filter Topology
open scoped Classical

theorem exists_bad_factor_trial {α : ℝ} (hα : 0 < α) (q K : ℕ) (hK : 0 < K) (η : ℝ) (hη : 0 < η) :
    ∃ b : ℕ, q ≤ b ∧ 1 < b ∧ ∀ᶠ N : ℕ in atTop, freq (fun n =>
      (smoothCore b n ≤ b^K ∧ gap b ((b^K)^6) n) ∧
      ¬ ∃ m, smoothCore b n * m = n ∧ GranvilleAlpha.Good α (smoothCore b n) m) N ≤ η := by
  obtain ⟨A₀,hA₀⟩ := rare_lower_denominators α hα.le (η/3) (by positivity)
  obtain ⟨u,hu⟩ := exists_nat_gt (3/η)
  let b := max (max 2 q) (max A₀ u)
  have hb : 1 < b := by dsimp [b]; omega
  have hqB : q ≤ b := by dsimp [b]; omega
  have hub : u ≤ b := by dsimp [b]; omega
  let A := b^K
  have hbA : b≤A := Nat.le_self_pow hK.ne' b
  obtain ⟨r,hr,hsep,hrare⟩ := hA₀ A (by dsimp [b] at hbA; omega)
  refine ⟨b,hqB,hb,?_⟩
  have ha : 0<A := by omega
  have har : (0:ℝ)<A := by exact_mod_cast ha
  have tpos : (0:ℝ)<1/(A:ℝ)^3 := by positivity
  have hbudget : 1/(A:ℝ)<η/3 := by
    have hbr : (u:ℝ) ≤ A := by exact_mod_cast hub.trans hbA
    apply (div_lt_iff₀ har).mpr
    nlinarith only [(div_lt_iff₀ hη).mp (hu.trans_le hbr)]
  have htail (N : ℕ) : freq (fun n => 1/(A:ℝ)^3 ≤ largeDivisorTail (A^6) n) N ≤ η/3 := by
    apply (largeDivisorTail_freq (A^6) N (pow_pos ha _) _ tpos).trans
    calc
      _ = 1/(A:ℝ)^3 := by push_cast; field_simp
      _ ≤ 1/(A:ℝ) := by
        apply one_div_le_one_div_of_le har
        exact_mod_cast (Nat.le_self_pow (by decide : 3≠0) A)
      _ ≤ η/3 := hbudget.le
  have hsmall (N : ℕ) : freq (fun n => n ≤ A) N ≤ (A:ℝ)/N := by
    unfold freq
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
    apply Nat.cast_le.mpr
    calc
      _ ≤ (Finset.Ioc 0 A).card := Finset.card_le_card (by
        intro n hn
        simp only [Finset.mem_filter,Finset.mem_Ioc] at hn ⊢
        exact ⟨hn.1.1,hn.2⟩)
      _ = _ := by simp
  have hlim : Tendsto (fun N : ℕ => (A:ℝ)/N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0<η/3 by positivity))] with N hN
  let V := fun n => 1/(A:ℝ)^3 ≤ largeDivisorTail (A^6) n
  have hy : b ≤ A^6 := hbA.trans (Nat.le_self_pow (by decide) A)
  apply le_trans (freq_mono (Q := fun n => n ≤ A ∨ (V n ∨ r∣n)) (fun n _ h => by
    by_contra! hx
    have ht : largeDivisorTail (A^6) n < 1/(A:ℝ)^3 := lt_of_not_ge hx.2.1
    obtain ⟨m,hm,hgood⟩ := alpha_good_from_gap (by omega : A<n) hy h.1.2 h.1.1 ht hx.2.2 hsep
    exact h.2 ⟨m,hm,hgood⟩) N)
  have H := freq_or_le (fun n => n ≤ A) (fun n => V n ∨ r ∣ n) N
  have H' := freq_or_le V (fun n => r ∣ n) N
  have Ht : freq V N ≤ η/3 := htail N
  change (A:ℝ)/N < η/3 at hN
  linarith only [H,H',Ht,hsmall N,hN,hrare N]


end SAbundantDensity

namespace NearPerfectH2
open Finset Filter Topology SAbundantDensity GranvilleAlpha
open scoped BigOperators Classical

private lemma sum_properDivisors_div_le_of_dvd {u r : ℕ} (hur : u ∣ r) (hr : r ≠ 0) :
    (∑ a ∈ u.properDivisors, (a : ℝ)) / (u : ℝ) ≤
      (∑ b ∈ r.properDivisors, (b : ℝ)) / (r : ℝ) := by
  obtain ⟨v, rfl⟩ := hur
  have hu0 : u ≠ 0 := left_ne_zero_of_mul hr
  have hv0 : v ≠ 0 := right_ne_zero_of_mul hr
  have hupos : (0 : ℝ) < u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu0)
  have hvpos : (0 : ℝ) < v := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv0)
  rw [Nat.cast_mul, div_le_div_iff₀ hupos (mul_pos hupos hvpos)]
  have hsum : (∑ a ∈ u.properDivisors, (a : ℝ)) * (v : ℝ) ≤
      ∑ b ∈ (u * v).properDivisors, (b : ℝ) := by
    rw [Finset.sum_mul]
    calc
      ∑ a ∈ u.properDivisors, (a : ℝ) * (v : ℝ)
          = ∑ b ∈ u.properDivisors.image (· * v), (b : ℝ) := by
            rw [Finset.sum_image]
            · refine Finset.sum_congr rfl fun a _ => by simp
            · intro x _ y _ hxy
              exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hv0) hxy
      _ ≤ ∑ b ∈ (u * v).properDivisors, (b : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
            intro b hb
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
            obtain ⟨had, halt⟩ := Nat.mem_properDivisors.mp ha
            exact Nat.mem_properDivisors.mpr
              ⟨mul_dvd_mul_right had v, Nat.mul_lt_mul_of_pos_right halt (Nat.pos_of_ne_zero hv0)⟩
  nlinarith

private lemma divisorTotal_mono' {d a : ℕ} (ha : 0 < a) (hd : d ∣ a) :
    divisorTotal d ≤ divisorTotal a := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
  intro k hk
  exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hk).1.trans hd, ha.ne'⟩

private lemma sum_proper_add_self' {m : ℕ} (hm : 0 < m) (f : ℕ → ℕ) :
    (∑ e ∈ m.properDivisors, f e) + f m = ∑ e ∈ m.divisors, f e := by
  have hset : m.properDivisors = m.divisors.erase m := by
    ext e
    rw [Nat.mem_properDivisors, Finset.mem_erase, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, hl⟩
      exact ⟨hl.ne, hd, hm.ne'⟩
    · rintro ⟨hne, hd, _⟩
      exact ⟨hd, lt_of_le_of_ne (Nat.le_of_dvd hm hd) hne⟩
  rw [hset]
  exact Finset.sum_erase_add _ f (Nat.mem_divisors.mpr ⟨dvd_rfl, hm.ne'⟩)

private lemma sum_product_divisors' {a m : ℕ} (h : a.Coprime m) (f : ℕ → ℕ) :
    ∑ k ∈ (a * m).divisors, f k = ∑ d ∈ a.divisors, ∑ e ∈ m.divisors, f (d * e) := by
  rw [h.divisors_mul, Finset.sum_map]
  change (∑ x ∈ (a.divisors ×ˢ m.divisors).attach, f (x.val.1 * x.val.2)) = _
  rw [Finset.sum_attach _ (fun x : ℕ × ℕ => f (x.1 * x.2)), Finset.sum_product]

/-- `n` has a divisor `d ∉ Tstar` within relative gap `1 / (2 * A)` below `d`. -/
private def nearBad (Tstar : Set ℕ) (A : ℕ) (n : ℕ) : Prop :=
  ∃ d : ℕ, d ∣ n ∧ d ∉ Tstar ∧
    (1 - (1 : ℝ) / (2 * (A : ℝ))) * (d : ℝ) <
      (∑ u ∈ d.properDivisors.filter (fun u => u ∉ Tstar), (u : ℝ))

private lemma nearBad_anti {Tstar : Set ℕ} {A₁ A₂ n : ℕ} (hA₁ : 0 < A₁) (hle : A₁ ≤ A₂)
    (h : nearBad Tstar A₂ n) : nearBad Tstar A₁ n := by
  obtain ⟨d, hd, hnot, hlt⟩ := h
  refine ⟨d, hd, hnot, ?_⟩
  have h1 : (0 : ℝ) < 2 * (A₁ : ℝ) := by positivity
  have h2 : 2 * (A₁ : ℝ) ≤ 2 * (A₂ : ℝ) := by
    have : (A₁ : ℝ) ≤ (A₂ : ℝ) := Nat.cast_le.mpr hle
    linarith
  have hdiv : (1 : ℝ) / (2 * (A₂ : ℝ)) ≤ (1 : ℝ) / (2 * (A₁ : ℝ)) :=
    one_div_le_one_div_of_le h1 h2
  have hmul : (1 - (1 : ℝ) / (2 * (A₁ : ℝ))) * (d : ℝ) ≤
      (1 - (1 : ℝ) / (2 * (A₂ : ℝ))) * (d : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg d)
  exact hmul.trans_lt hlt

/-- Any `(1/2)`-good factorization `n = a * m` with `a ≤ A` rules out every `nearBad Tstar A` divisor. -/
private lemma good_excludes_nearBad {Tstar : Set ℕ}
    (hTs : ∀ m : ℕ, m ∈ Tstar ↔ 1 ≤ m ∧ m ≤ ∑ d ∈ m.properDivisors.filter (fun d => d ∉ Tstar), d)
    {a m A n : ℕ} (hA : 0 < A) (haA : a ≤ A) (hmul : a * m = n)
    (hgood : GranvilleAlpha.Good ((1 : ℝ) / 2) a m) :
    ¬ nearBad Tstar A n := by
  rintro ⟨d, hdn, hdnot, hgap⟩
  obtain ⟨ha, hm, hcop, hsmall⟩ := hgood
  have hmp : 0 < m := by omega
  have hn_pos : 0 < n := hmul ▸ Nat.mul_pos ha hmp
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn_pos
  have hS_lt : ∑ u ∈ d.properDivisors.filter (fun u => u ∉ Tstar), u < d := by
    by_contra! hge
    exact hdnot ((hTs d).mpr ⟨hd_pos, hge⟩)
  let d0 := Nat.gcd d a
  let r := Nat.gcd d m
  have hd0_dvd : d0 ∣ a := Nat.gcd_dvd_right d a
  have hr_dvd : r ∣ m := Nat.gcd_dvd_right d m
  have hd0_pos : 0 < d0 := Nat.pos_of_dvd_of_pos hd0_dvd ha
  have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd hmp
  have hd0r_cop : d0.Coprime r := (hcop.coprime_dvd_left hd0_dvd).coprime_dvd_right hr_dvd
  have hd_eq : d0 * r = d := by
    have h1 : Nat.gcd d (a * m) = d0 * r := by
      simpa [d0, r] using hcop.gcd_mul d
    rw [hmul, Nat.gcd_eq_left hdn] at h1
    exact h1.symm
  have hd0_le_A : d0 ≤ A := (Nat.le_of_dvd ha hd0_dvd).trans haA
  let F (k : ℕ) : ℕ := if k < d0 * r ∧ k ∉ Tstar then k else 0
  let E : ℕ := ∑ u ∈ d0.divisors, ∑ v ∈ r.properDivisors, F (u * v)
  have htop : (∑ u ∈ d0.divisors, F (u * r)) = coreScore Tstar d0 r * r := by
    rw [← sum_proper_add_self' hd0_pos, coreScore, Finset.sum_mul]
    have ha0 : F (d0 * r) = 0 := by simp [F]
    rw [ha0, add_zero]
    apply Finset.sum_congr rfl
    intro u hu
    have hlt := Nat.mul_lt_mul_of_pos_right (Nat.mem_properDivisors.mp hu).2 hr_pos
    by_cases ht : u * r ∈ Tstar <;> simp [F, hlt, ht]
  have hsum : (∑ k ∈ d.properDivisors.filter (fun k => k ∉ Tstar), k) =
      E + coreScore Tstar d0 r * r := by
    rw [← hd_eq]
    calc
      _ = ∑ k ∈ (d0 * r).divisors, F k := by
        rw [← sum_proper_add_self' (Nat.mul_pos hd0_pos hr_pos), Finset.sum_filter]
        have ha0 : F (d0 * r) = 0 := by simp [F]
        rw [ha0, add_zero]
        apply Finset.sum_congr rfl
        intro k hk
        by_cases ht : k ∈ Tstar <;> simp [F, (Nat.mem_properDivisors.mp hk).2, ht]
      _ = ∑ u ∈ d0.divisors, ((∑ v ∈ r.properDivisors, F (u * v)) + F (u * r)) := by
        rw [sum_product_divisors' hd0r_cop]
        exact Finset.sum_congr rfl (fun u _ => (sum_proper_add_self' hr_pos _).symm)
      _ = _ := by rw [Finset.sum_add_distrib, htop]
  have hcore_lt : coreScore Tstar d0 r < d0 := by
    have h1 : coreScore Tstar d0 r * r < d0 * r := by omega
    exact Nat.lt_of_mul_lt_mul_right h1
  have hcore_le : (coreScore Tstar d0 r : ℝ) ≤ (d0 : ℝ) - 1 := by
    have : coreScore Tstar d0 r + 1 ≤ d0 := hcore_lt
    have hR : (coreScore Tstar d0 r : ℝ) + 1 ≤ (d0 : ℝ) := by exact_mod_cast this
    linarith
  have hElt : E ≤ divisorTotal d0 * (∑ v ∈ r.properDivisors, v) := by
    unfold divisorTotal
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro u _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    dsimp [F]
    split <;> omega
  have hgood_half : ((divisorTotal a * (∑ v ∈ m.properDivisors, v) : ℕ) : ℝ) <
      ((1 : ℝ) / 2) * (m : ℝ) := by
    have h := hsmall 1 (one_dvd a) 0 (by norm_num)
    simpa using h
  have hER : (E : ℝ) < ((1 : ℝ) / 2) * (r : ℝ) := by
    have hE1 : (E : ℝ) ≤ (divisorTotal d0 : ℝ) * (∑ v ∈ r.properDivisors, (v : ℝ)) := by
      have : (E : ℝ) ≤ ((divisorTotal d0 * (∑ v ∈ r.properDivisors, v) : ℕ) : ℝ) :=
        Nat.cast_le.mpr hElt
      simpa [Nat.cast_mul, Nat.cast_sum] using this
    have hdiv_le : (divisorTotal d0 : ℝ) ≤ (divisorTotal a : ℝ) :=
      Nat.cast_le.mpr (divisorTotal_mono' ha hd0_dvd)
    have hprop_le := sum_properDivisors_div_le_of_dvd hr_dvd hmp.ne'
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr_pos
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmp
    have hsum_r_le : (∑ v ∈ r.properDivisors, (v : ℝ)) ≤
        ((∑ v ∈ m.properDivisors, (v : ℝ)) / (m : ℝ)) * (r : ℝ) :=
      (div_le_iff₀ hrR).mp hprop_le
    have hE2 : (E : ℝ) ≤
        ((divisorTotal a : ℝ) * (∑ v ∈ m.properDivisors, (v : ℝ))) / (m : ℝ) * (r : ℝ) := by
      calc
        (E : ℝ) ≤ (divisorTotal d0 : ℝ) * (∑ v ∈ r.properDivisors, (v : ℝ)) := hE1
        _ ≤ (divisorTotal a : ℝ) * (((∑ v ∈ m.properDivisors, (v : ℝ)) / (m : ℝ)) * (r : ℝ)) :=
          mul_le_mul hdiv_le hsum_r_le (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
        _ = ((divisorTotal a : ℝ) * (∑ v ∈ m.properDivisors, (v : ℝ))) / (m : ℝ) * (r : ℝ) := by ring
    have hE3 : ((divisorTotal a : ℝ) * (∑ v ∈ m.properDivisors, (v : ℝ))) / (m : ℝ) < (1 : ℝ) / 2 := by
      rw [div_lt_iff₀ hmR]
      simpa [Nat.cast_mul, Nat.cast_sum] using hgood_half
    exact hE2.trans_lt (mul_lt_mul_of_pos_right hE3 hrR)
  have hS_cast : (∑ u ∈ d.properDivisors.filter (fun u => u ∉ Tstar), (u : ℝ)) =
      (E : ℝ) + (coreScore Tstar d0 r : ℝ) * (r : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) hsum
    simpa [Nat.cast_sum, Nat.cast_add, Nat.cast_mul] using this
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr_pos
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hd0A_R : (d0 : ℝ) / (2 * (A : ℝ)) ≤ (1 : ℝ) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (d0 : ℝ) ≤ (A : ℝ) := Nat.cast_le.mpr hd0_le_A
    linarith
  have hdR : (d : ℝ) = (d0 : ℝ) * (r : ℝ) := by exact_mod_cast hd_eq.symm
  have hlow : ((d0 : ℝ) - (1 : ℝ) / 2) * (r : ℝ) ≤
      (1 - (1 : ℝ) / (2 * (A : ℝ))) * (d : ℝ) := by
    rw [hdR]
    have h1 : (1 - (1 : ℝ) / (2 * (A : ℝ))) * ((d0 : ℝ) * (r : ℝ)) =
        ((d0 : ℝ) - (d0 : ℝ) / (2 * (A : ℝ))) * (r : ℝ) := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by linarith) hrR.le
  have hupp : (E : ℝ) + (coreScore Tstar d0 r : ℝ) * (r : ℝ) < ((d0 : ℝ) - (1 : ℝ) / 2) * (r : ℝ) := by
    have h1 : (coreScore Tstar d0 r : ℝ) * (r : ℝ) ≤ ((d0 : ℝ) - 1) * (r : ℝ) :=
      mul_le_mul_of_nonneg_right hcore_le hrR.le
    linarith
  rw [hS_cast] at hgap
  linarith

private lemma near_iter {Tstar : Set ℕ}
    (hTs : ∀ m : ℕ, m ∈ Tstar ↔ 1 ≤ m ∧ m ≤ ∑ d ∈ m.properDivisors.filter (fun d => d ∉ Tstar), d)
    {K : ℕ} (hK : 0 < K) {η : ℝ} (hη : 0 < η) (k : ℕ) :
    let s : ℝ := 4 / (K : ℝ)
    let c : ℝ := Real.exp (-(4 * ((K * 6 : ℕ) : ℝ)))
    ∃ (F : ℕ → Prop) (A : ℕ), LocalPred F ∧ 0 < A ∧
      (∃ f, Tendsto (freq F) atTop (𝓝 f) ∧ f ≤ s + (1 - c) ^ k) ∧
      ∀ᶠ N : ℕ in atTop, freq (fun n => ¬ F n ∧ nearBad Tstar A n) N ≤ k * η := by
  intro s c
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hc : c ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  induction k with
  | zero =>
    refine ⟨fun _ => True, 1, local_const True, by omega,
      ⟨1, freq_true_limit, by simp [hs]⟩, ?_⟩
    filter_upwards with N
    simp [freq]
  | succ k ih =>
    obtain ⟨F, Aprev, hF, hAprev, ⟨f, hf, hfb⟩, he⟩ := ih
    have ⟨q, hq, hper⟩ := hF
    obtain ⟨b, hqb, hb, herr⟩ :=
      exists_bad_factor_trial (α := (1 : ℝ) / 2) (by norm_num) q K hK η hη
    let Anew := b ^ K
    let y := Anew ^ 6
    let small := fun n => smoothCore b n ≤ Anew
    let D := fun n => small n ∧ gap b y n
    have hfl : SmoothLocal b F :=
      ⟨q, hq, fun p hp => (Nat.le_of_dvd hq (Nat.dvd_of_mem_primeFactors hp)).trans hqb, hper⟩
    have hsmall : SmoothLocal b small :=
      (smoothLocal_bounded b Anew (fun _ => True)).congr (by simp [small])
    have hD : LocalPred D := hsmall.toLocal.combine (smoothLocal_gap b y).toLocal And
    let P := fun n => F n ∧ small n
    have hP : SmoothLocal b P := hfl.combine hsmall And
    obtain ⟨d, hd⟩ := hP.toLocal.limit
    have hd0 : 0 ≤ d :=
      ge_of_tendsto hd (Eventually.of_forall (fun N => by unfold freq; positivity))
    have hdiff := (hf.sub hd).congr (fun N => (freq_split F small N).symm)
    have hfe : f - d ≤ s := le_of_tendsto hdiff (Eventually.of_forall (fun N => by
      apply (freq_mono (Q := fun n => b ^ K < smoothCore b n) _ N).trans
        (freq_large_pow_core hb hK N)
      intro n _ hn
      exact lt_of_not_ge hn.2))
    let mass := ∏ p ∈ gapPrimes b y, (1 - (p : ℝ)⁻¹)
    have hm : c ≤ mass := by
      apply gap_mass_ge _ hb
      intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      refine ⟨hp2, (Finset.mem_Ioc.mp hp1).1, ?_⟩
      simpa only [y, Anew, pow_mul] using (Finset.mem_Ioc.mp hp1).2
    have hlim := gap_trial y hP hd
    have hg : Tendsto (freq (fun n => F n ∧ D n)) atTop (𝓝 (d * mass)) :=
      hlim.congr (fun N => by
        apply congrArg (fun Z : ℕ → Prop => freq Z N)
        funext n
        exact propext and_assoc)
    have hgb : c * (f - s) ≤ d * mass := calc
      c * (f - s) ≤ c * d :=
        mul_le_mul_of_nonneg_left (by linarith only [hfe]) (Real.exp_pos _).le
      _ ≤ d * mass := by simpa only [mul_comm] using mul_le_mul_of_nonneg_right hm hd0
    have hAnew_pos : 0 < Anew := pow_pos (by omega) K
    let A := max Aprev Anew
    refine ⟨fun n => F n ∧ ¬ D n, A, hF.combine hD.not And,
      lt_of_lt_of_le hAprev (le_max_left _ _), ⟨f - d * mass, ?_, ?_⟩, ?_⟩
    · exact (hf.sub hg).congr (fun N => (freq_split F D N).symm)
    · rw [pow_succ]
      have hmul := mul_le_mul_of_nonneg_right hfb (sub_nonneg.mpr hc)
      linarith only [hgb, hmul]
    · filter_upwards [he, herr] with N h1 h2
      have hsub := freq_mono
        (P := fun n => ¬ (F n ∧ ¬ D n) ∧ nearBad Tstar A n)
        (Q := fun n => (¬ F n ∧ nearBad Tstar Aprev n) ∨
          (D n ∧ ¬ ∃ m, smoothCore b n * m = n ∧
            GranvilleAlpha.Good ((1 : ℝ) / 2) (smoothCore b n) m))
        (fun n _ hn => by
          by_cases hFn : F n
          · right
            have hDn : D n := by tauto
            refine ⟨hDn, ?_⟩
            rintro ⟨m, hm, hgood⟩
            exact good_excludes_nearBad hTs hAnew_pos hDn.1 hm hgood
              (nearBad_anti hAnew_pos (le_max_right Aprev Anew) hn.2)
          · left
            exact ⟨hFn, nearBad_anti hAprev (le_max_left Aprev Anew) hn.2⟩) N
      have ho := freq_or_le (fun n => ¬ F n ∧ nearBad Tstar Aprev n)
        (fun n => D n ∧ ¬ ∃ m, smoothCore b n * m = n ∧
          GranvilleAlpha.Good ((1 : ℝ) / 2) (smoothCore b n) m) N
      push_cast
      linarith only [hsub, ho, h1, h2]

theorem h2_proof : OMA.R_oeis_a181487_R1.H2 := by
  intro Tstar hTs ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (16 / ε)
  have hK0 : 0 < (K : ℝ) := (by positivity : 0 < 16 / ε).trans hK
  have hKpos : 0 < K := by exact_mod_cast hK0
  let s : ℝ := 4 / (K : ℝ)
  let c : ℝ := Real.exp (-(4 * ((K * 6 : ℕ) : ℝ)))
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_le : c ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  obtain ⟨k, hk⟩ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hc_le) (by linarith : 1 - c < 1)).eventually
      (gt_mem_nhds hs_pos)).exists
  have hk' : (1 - c) ^ k < s := hk
  let ηerr : ℝ := s / (k + 1)
  have hp : 0 < (k : ℝ) + 1 := by positivity
  have hηerr : 0 < ηerr := div_pos hs_pos hp
  obtain ⟨F, A, _, hA, ⟨f, hf, hfb⟩, he⟩ := near_iter hTs hKpos hηerr k
  have hf' := hf.eventually (gt_mem_nhds (by linarith : f < 3 * s))
  refine ⟨(1 : ℝ) / (2 * (A : ℝ)), by positivity, ?_⟩
  have h4s : 4 * s < ε := by
    dsimp [s]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hK0).mpr
    linarith only [(div_lt_iff₀ hε).mp hK]
  filter_upwards [hf', he, Filter.eventually_ge_atTop 1] with x h1 h2 hx1
  have hsub := freq_mono (P := nearBad Tstar A)
    (Q := fun n => F n ∨ (¬ F n ∧ nearBad Tstar A n)) (fun n _ h => by tauto) x
  have ho := freq_or_le F (fun n => ¬ F n ∧ nearBad Tstar A n) x
  have heta : ((k : ℝ) + 1) * ηerr = s := by dsimp [ηerr]; field_simp
  have hfreq : freq (nearBad Tstar A) x ≤ 4 * s := by
    change freq F x < 3 * s at h1
    nlinarith only [hsub, ho, h1, h2, heta, hηerr]
  have hset_eq : {n : ℕ | 1 ≤ n ∧ n ≤ x ∧
      ∃ d : ℕ, d ∣ n ∧ d ∉ Tstar ∧
        (1 - (1 : ℝ) / (2 * (A : ℝ))) * (d : ℝ) <
          (∑ u ∈ d.properDivisors.filter (fun u => u ∉ Tstar), (u : ℝ))} =
      (((Finset.Ioc 0 x).filter (nearBad Tstar A) : Finset ℕ) : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, nearBad]
    constructor
    · rintro ⟨h1n, hnx, hd⟩
      exact ⟨⟨by omega, hnx⟩, hd⟩
    · rintro ⟨⟨h0n, hnx⟩, hd⟩
      exact ⟨by omega, hnx, hd⟩
  rw [hset_eq, Set.ncard_coe_finset]
  have hxR : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hcard : (((Finset.Ioc 0 x).filter (nearBad Tstar A)).card : ℝ) / (x : ℝ) ≤ 4 * s := by
    simpa [freq] using hfreq
  have hcard_le : (((Finset.Ioc 0 x).filter (nearBad Tstar A)).card : ℝ) ≤ (4 * s) * (x : ℝ) :=
    (div_le_iff₀ hxR).mp hcard
  exact hcard_le.trans (mul_le_mul_of_nonneg_right h4s.le hxR.le)

end NearPerfectH2

theorem OMA.solution : OMA.R_oeis_a181487_R1.H2 := NearPerfectH2.h2_proof
