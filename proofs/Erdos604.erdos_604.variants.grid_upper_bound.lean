import FormalConjectures.ErdosProblems.«604»
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Defs

namespace OMA.E604
open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction EuclideanGeometry Classical

noncomputable section

def Allowed (step : ℕ → ℕ) (n : ℕ) : Prop := ∀ p, step p ∣ n.factorization p
def indicator (step : ℕ → ℕ) : ArithmeticFunction ℝ := ⟨fun n => if n ≠ 0 ∧ Allowed step n then 1 else 0, by simp⟩
def goodStep (p : ℕ) := if p % 4 = 3 then 2 else 1
def splitStep (p : ℕ) := if p % 4 = 1 then 1 else 0
def badStep (p : ℕ) := if p % 4 = 1 then 0 else goodStep p
abbrev good := indicator goodStep
abbrev splitPart := indicator splitStep
abbrev bad := indicator badStep
def chi : ArithmeticFunction ℝ := ⟨fun n => (ZMod.χ₄ n : ℝ), by norm_num [ZMod.χ₄_nat_eq_if_mod_four]⟩
abbrev zetaR : ArithmeticFunction ℝ := ↑ArithmeticFunction.zeta
def reciprocal (f : ArithmeticFunction ℝ) (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, f n / (n : ℝ)
def logCount (n : ℕ) : ℝ := ∑ d ∈ n.divisors, good (n / d) * Λ d
def sums (N : ℕ) : Finset ℕ := (Ioc 0 N).filter (Allowed goodStep)

lemma indicator_nonneg (step : ℕ → ℕ) (n : ℕ) : 0 ≤ indicator step n := by
  change 0 ≤ if n ≠ 0 ∧ Allowed step n then (1 : ℝ) else 0; split <;> norm_num

lemma indicator_mult (step : ℕ → ℕ) : (indicator step).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [indicator, Allowed], fun {m n} hm hn h => ?_⟩
  have ha : Allowed step (m * n) ↔ Allowed step m ∧ Allowed step n := by
    simp only [Allowed, Nat.factorization_mul hm hn, Finsupp.add_apply, ← forall_and]
    refine forall_congr' fun p => ?_
    have hz : m.factorization p = 0 ∨ n.factorization p = 0 :=
      if hp : p ∈ m.primeFactors then Or.inr (Finsupp.notMem_support_iff.mp (disjoint_left.mp h.disjoint_primeFactors hp))
      else Or.inl (Finsupp.notMem_support_iff.mp hp)
    rcases hz with hz | hz <;> simp [hz]
  by_cases h₁ : Allowed step m <;> by_cases h₂ : Allowed step n <;> simp [indicator, hm, hn, ha, h₁, h₂]

lemma indicator_pow (step : ℕ → ℕ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    indicator step (p ^ k) = if step p ∣ k then 1 else 0 := by
  have h : Allowed step (p ^ k) ↔ step p ∣ k := by
    rw [Allowed, hp.factorization_pow]
    exact ⟨fun h => by simpa using h p, fun h q => by by_cases hqp : p = q <;> simp_all⟩
  simp [indicator, hp.ne_zero, h]

lemma conv_pow (f g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (f * g) (p ^ k) = ∑ j ∈ range (k + 1), f (p ^ j) * g (p ^ (k - j)) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (f := fun a b => f a * g b), Nat.sum_divisors_prime_pow hp]
  refine sum_congr rfl fun j hj => ?_
  rw [Nat.div_eq_of_eq_mul_left (pow_pos hp.pos _) (by rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp hj))])]

lemma conv_zero (step : ℕ → ℕ) (g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (h : step p = 0) (k : ℕ) :
    (indicator step * g) (p ^ k) = g (p ^ k) := by
  rw [conv_pow _ _ hp]; simp_rw [indicator_pow step hp, h, zero_dvd_iff]; rw [sum_eq_single 0] <;> simp +contextual

lemma sum_conv_cutoff (F : ℕ → ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, ∑ x ∈ n.divisorsAntidiagonal, F x.1 x.2) = ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 (N / a), F a b := by
  let T := Ioc 0 N ×ˢ Ioc 0 N
  calc _ = ∑ x ∈ T with x.1 * x.2 ∈ Ioc 0 N, F x.1 x.2 := by
        rw [← sum_fiberwise_eq_sum_filter T (Ioc 0 N) fun x => x.1 * x.2]
        exact sum_congr rfl fun n hn => by obtain ⟨hn, hN⟩ := mem_Ioc.mp hn; rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn.ne' hN]
    _ = _ := by
        rw [sum_filter, sum_product]; refine sum_congr rfl fun a ha => ?_; rw [← sum_filter]; congr 1; ext b
        have hp := (mem_Ioc.mp ha).1; simp only [mem_filter, mem_Ioc, Nat.le_div_iff_mul_le hp]
        have : b * a ≤ N → b ≤ N := fun h => (Nat.le_mul_of_pos_right _ hp).trans h
        grind [Nat.mul_pos, Nat.mul_comm]

lemma reciprocal_mul (f g : ArithmeticFunction ℝ) (N : ℕ) :
    reciprocal (f * g) N = ∑ a ∈ Ioc 0 N, f a / (a : ℝ) * reciprocal g (N / a) := by
  unfold reciprocal; simp only [mul_apply, sum_div, mul_sum]
  rw [← sum_conv_cutoff fun a b => f a / (a : ℝ) * (g b / (b : ℝ))]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun x hx => by rw [← (Nat.mem_divisorsAntidiagonal.mp hx).1, Nat.cast_mul, div_mul_div_comm]

lemma sum_indicator (step : ℕ → ℕ) (N : ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ Ioc 0 N, indicator step n * f n) = ∑ n ∈ (Ioc 0 N).filter (Allowed step), f n := by
  rw [sum_filter]; exact sum_congr rfl fun n hn => by by_cases h : Allowed step n <;> simp [indicator, (mem_Ioc.mp hn).1.ne', h]

lemma good_reciprocal_bound : ∃ C : ℝ, 0 < C ∧ ∀ N ≥ 3, reciprocal good N ≤ C * (Real.log N).sqrt := by
  have hca (n : ℕ) : chi n = (ZMod.χ₄ n : ℝ) := rfl
  have chi_mult : chi.IsMultiplicative := ⟨by norm_num [chi, ZMod.χ₄_nat_eq_if_mod_four], fun {_ _} _ => by
    simp only [hca, Nat.cast_mul, map_mul, Int.cast_mul]⟩
  have hgf : good = splitPart * bad :=
    (IsMultiplicative.eq_iff_eq_on_prime_powers _ (indicator_mult _) _ ((indicator_mult _).mul (indicator_mult _))).2 fun p k hp => by
      by_cases h : p % 4 = 1
      · rw [mul_comm, conv_zero _ _ hp (by simp [badStep, h])]; simp [indicator_pow _ hp, goodStep, splitStep, h]
      · rw [conv_zero _ _ hp (by simp [splitStep, h])]; simp [indicator_pow _ hp, badStep, h]
  have hsg : splitPart * good = zetaR * chi :=
    (IsMultiplicative.eq_iff_eq_on_prime_powers _ ((indicator_mult _).mul (indicator_mult _)) _ (isMultiplicative_zeta.natCast.mul chi_mult)).2 fun p k hp => by
      rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
      have hcp : ∀ j, chi (p ^ j) = chi p ^ j := fun j => by simp only [hca, Nat.cast_pow, map_pow, Int.cast_pow]
      simp only [hcp]
      rcases hp.eq_two_or_odd with rfl | hpodd
      · rw [show chi 2 = 0 by norm_num [chi, ZMod.χ₄_nat_eq_if_mod_four], conv_zero _ _ Nat.prime_two (by decide)]
        simp [indicator_pow _ Nat.prime_two, goodStep]
      by_cases h : p % 4 = 1
      · rw [conv_pow _ _ hp, show chi p = 1 by simp only [hca, ZMod.χ₄_nat_one_mod_four h, Int.cast_one]]
        simp [indicator_pow _ hp, goodStep, splitStep, h]
      · have h3 : p % 4 = 3 := by omega
        rw [conv_zero _ _ hp (by simp [splitStep, h]), show chi p = -1 by simp only [hca, ZMod.χ₄_nat_three_mod_four h3, Int.cast_neg, Int.cast_one], neg_one_geom_sum]
        have he : Even (k + 1) ↔ ¬ 2 ∣ k := by rw [even_iff_two_dvd]; omega
        by_cases hk : 2 ∣ k <;> simp [indicator_pow _ hp, goodStep, h3, he, hk]
  have hgc : good * good = bad * (zetaR * chi) := by rw [← hsg, ← mul_assoc, mul_comm bad splitPart, ← hgf]
  have hchi_le : ∀ N, reciprocal chi N ≤ 1 := fun N => by
    have hper (k r : ℕ) : chi (4 * k + r) = chi r := by
      simp only [hca, ZMod.χ₄_nat_eq_if_mod_four, show (4 * k + r) % 2 = r % 2 by omega, show (4 * k + r) % 4 = r % 4 by omega]
    have h0 (k : ℕ) : chi (4 * k) = 0 := by simpa only [add_zero] using (hper k 0).trans (ArithmeticFunction.map_zero (f := chi))
    have h1 : chi 1 = 1 := chi_mult.map_one
    have h2 : chi 2 = 0 := by norm_num [chi, ZMod.χ₄_nat_eq_if_mod_four]
    have h3 : chi 3 = -1 := by norm_num [chi, ZMod.χ₄_nat_eq_if_mod_four]
    have hstep (n : ℕ) : reciprocal chi (n + 1) = reciprocal chi n + chi (n + 1) / (n + 1 : ℕ) := by simp only [reciprocal, sum_Ioc_succ_top (Nat.zero_le n)]
    have peak (k : ℕ) : reciprocal chi (4 * k + 1) ≤ 1 := by
      induction k with
      | zero => simp [reciprocal, h1]
      | succ k ih =>
        rw [show 4 * (k + 1) + 1 = ((((4 * k + 1) + 1) + 1) + 1) + 1 by omega, hstep, hstep, hstep, hstep]
        simp only [show 4 * k + 1 + 1 = 4 * k + 2 by omega, show 4 * k + 2 + 1 = 4 * k + 3 by omega,
          show 4 * k + 3 + 1 = 4 * (k + 1) by omega, hper, h0, h1, h2, h3, zero_div, add_zero, neg_div]
        have : (1 : ℝ) / (↑(4 * (k + 1) + 1) : ℝ) ≤ 1 / (↑(4 * k + 3) : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 4 * k + 3 ≤ 4 * (k + 1) + 1))
        linarith
    conv_lhs => rw [show N = 4 * (N / 4) + N % 4 by omega]
    generalize N / 4 = k; have hr : N % 4 < 4 := Nat.mod_lt _ (by decide); generalize N % 4 = r at hr ⊢
    have hk := peak k; interval_cases r
    · rw [add_zero]; rw [hstep, hper, h1] at hk; linarith [show (0 : ℝ) ≤ 1 / (↑(4 * k + 1) : ℝ) by positivity]
    · exact hk
    · rw [show 4 * k + 2 = (4 * k + 1) + 1 by omega, hstep, show 4 * k + 1 + 1 = 4 * k + 2 by omega, hper, h2, zero_div, add_zero]; exact hk
    · rw [show 4 * k + 3 = (4 * k + 1) + 1 + 1 by omega, hstep, hstep]
      simp only [show 4 * k + 1 + 1 = 4 * k + 2 by omega, show 4 * k + 2 + 1 = 4 * k + 3 by omega, hper, h2, h3, zero_div, add_zero, neg_div]
      linarith [show (0 : ℝ) ≤ 1 / (↑(4 * k + 3) : ℝ) by positivity]
  have hzc (M : ℕ) : reciprocal (zetaR * chi) M ≤ 1 + Real.log M := by
    rw [reciprocal_mul]
    refine (sum_le_sum fun n hn => ?_).trans (by simpa [harmonic_eq_sum_Icc, show Icc 1 M = Ioc 0 M from Icc_succ_left_eq_Ioc 0 M] using harmonic_le_one_add_log M)
    simpa [zetaR, (mem_Ioc.mp hn).1.ne', one_div] using mul_le_mul_of_nonneg_left (hchi_le (M / n)) (inv_nonneg.mpr (Nat.cast_nonneg n) : 0 ≤ (n : ℝ)⁻¹)
  let u (n : ℕ) := ((n : ℝ) ^ 2)⁻¹
  have hu : Summable u := by simp [u, ← one_div, Real.summable_one_div_nat_pow]
  have hu' : 0 ≤ ∑' n, u n := tsum_nonneg fun n => by simp [u]
  have hB : 0 < 2 * (∑' n, u n) + 1 := by linarith
  have hbad : ∀ M, reciprocal bad M ≤ 2 * (∑' n, u n) + 1 := fun M => by
    let T := range 2 ×ˢ Ioc 0 M; let m (x : ℕ × ℕ) := (x.1 + 1) * x.2 ^ 2
    have hsub : (Ioc 0 M).filter (Allowed badStep) ⊆ T.image m := fun n hn => by
      obtain ⟨⟨hpos, hle⟩, hp⟩ := (mem_filter.mp hn).imp_left mem_Ioc.mp
      obtain ⟨c, a, hc, ha, hn', hs⟩ := Nat.sq_mul_squarefree_of_pos hpos
      have hcsub : c.primeFactors ⊆ {2} := fun p hp' => by_contra fun hne => by
        have hpP := Nat.prime_of_mem_primeFactors hp'
        have he := Nat.factorization_eq_one_of_squarefree hs hpP (Nat.dvd_of_mem_primeFactors hp')
        have hd := hp p; rw [← hn', Nat.factorization_mul (pow_ne_zero _ ha.ne') hc.ne', Nat.factorization_pow, Finsupp.add_apply, Finsupp.nsmul_apply, smul_eq_mul, he] at hd
        have hodd := hpP.eq_two_or_odd.resolve_left (by simpa using hne)
        by_cases h1 : p % 4 = 1
        · simp [badStep, h1] at hd
        · rw [show badStep p = 2 by simp [badStep, goodStep, show p % 4 = 3 by omega]] at hd; omega
      rw [← Nat.prod_primeFactors_of_squarefree hs] at hn'
      obtain ⟨k, hk, hnk⟩ : ∃ k < 2, n = (k + 1) * a ^ 2 :=
        if h2 : 2 ∈ c.primeFactors then ⟨1, by decide, by simpa [Subset.antisymm hcsub (singleton_subset_iff.mpr h2), mul_comm] using hn'.symm⟩
        else ⟨0, by decide, by simpa [eq_empty_iff_forall_notMem.mpr fun p hp' => h2 (mem_singleton.mp (hcsub hp') ▸ hp')] using hn'.symm⟩
      subst hnk
      exact mem_image.mpr ⟨(k, a), mem_product.mpr ⟨mem_range.mpr hk, mem_Ioc.mpr ⟨ha, (by nlinarith [Nat.le_mul_of_pos_left (a ^ 2) (Nat.succ_pos k)] : a ≤ (k + 1) * a ^ 2).trans hle⟩⟩, rfl⟩
    simp only [reciprocal, div_eq_mul_inv, sum_indicator]
    calc _ ≤ ∑ n ∈ T.image m, (n : ℝ)⁻¹ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ x ∈ T, ((m x : ℕ) : ℝ)⁻¹ := sum_image_le_of_nonneg fun _ _ => by positivity
      _ ≤ ∑ x ∈ T, u x.2 := sum_le_sum fun x _ => by
          dsimp [u, m]; push_cast; simp only [mul_inv]
          simpa using mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) x.1]) : ((x.1 : ℝ) + 1)⁻¹ ≤ 1) (by positivity : 0 ≤ ((x.2 : ℝ) ^ 2)⁻¹)
      _ = 2 * ∑ n ∈ Ioc 0 M, u n := by simp [T, sum_product, two_mul]
      _ ≤ 2 * (∑' n, u n) + 1 := by linarith [hu.sum_le_tsum (Ioc 0 M) fun n _ => by simp [u]]
  let B := 2 * (∑' n, u n) + 1
  refine ⟨Real.sqrt (4 * B), by positivity, fun N hN => ?_⟩
  have hconv (M : ℕ) : reciprocal (good * good) M ≤ B * (1 + Real.log M) := by
    rw [hgc, reciprocal_mul]
    calc _ ≤ ∑ n ∈ Ioc 0 M, bad n / (n : ℝ) * (1 + Real.log M) := sum_le_sum fun n hn =>
          mul_le_mul_of_nonneg_left (by
            obtain ⟨hn, hnM⟩ := mem_Ioc.mp hn
            have : Real.log (↑(M / n : ℕ)) ≤ Real.log M :=
              Real.log_le_log (by exact_mod_cast Nat.div_pos hnM hn) (by exact_mod_cast Nat.div_le_self M n)
            linarith [hzc (M / n)]) (div_nonneg (indicator_nonneg _ _) (Nat.cast_nonneg _))
      _ = reciprocal bad M * (1 + Real.log M) := by rw [reciprocal, sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbad M) (by positivity)
  have hlog : 1 ≤ Real.log N :=
    ((Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9]) : 1 ≤ Real.log 3).trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast hN))
  have hsq : reciprocal good N ^ 2 ≤ reciprocal (good * good) (N ^ 2) := by
    rw [reciprocal_mul, sq, mul_comm, show reciprocal good N * reciprocal good N = ∑ a ∈ Ioc 0 N, good a / (a : ℝ) * reciprocal good N by rw [← sum_mul]; rfl]
    refine (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right <|
      (Nat.le_div_iff_mul_le (mem_Ioc.mp ha).1).2 (by simpa [sq] using Nat.mul_le_mul_left N (mem_Ioc.mp ha).2))
      fun _ _ _ => div_nonneg (indicator_nonneg _ _) (Nat.cast_nonneg _)) (div_nonneg (indicator_nonneg _ _) (Nat.cast_nonneg _))).trans
      (sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (by nlinarith : N ≤ N ^ 2)) fun _ _ _ =>
        mul_nonneg (div_nonneg (indicator_nonneg _ _) (Nat.cast_nonneg _)) (sum_nonneg fun _ _ => div_nonneg (indicator_nonneg _ _) (Nat.cast_nonneg _)))
  have hsq' := hsq.trans (hconv (N ^ 2)); rw [Nat.cast_pow, Real.log_pow] at hsq'
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 4 * B), Real.sq_sqrt (by linarith : 0 ≤ Real.log N)]
  norm_num at hsq'; nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hlog)]

lemma log_le_logCount (n : ℕ) : good n * Real.log n ≤ 2 * logCount n := by
  refine Nat.recOnPrimeCoprime (by simp [logCount]) (fun p k hp => ?_) (fun a b ha hb hc ia ib => ?_) n
  · have hpow : logCount (p ^ k) = (∑ j ∈ range k, good (p ^ j)) * Real.log p := by
      have he : logCount (p ^ k) = (good * Λ) (p ^ k) := by rw [logCount, mul_apply, Nat.sum_divisorsAntidiagonal' fun a b => good a * Λ b]
      rw [he, conv_pow _ _ hp, sum_range_succ, Nat.sub_self, pow_zero, vonMangoldt_apply_one, mul_zero, add_zero, sum_mul]
      exact sum_congr rfl fun j hj => by rw [vonMangoldt_apply_pow (by have := mem_range.mp hj; omega), vonMangoldt_apply_prime hp]
    have hlog := Real.log_natCast_nonneg p
    rw [Nat.cast_pow, Real.log_pow, hpow]; simp_rw [indicator_pow goodStep hp]
    by_cases h : p % 4 = 3
    · simp only [goodStep, h, if_true]
      by_cases hk : 2 ∣ k
      · obtain ⟨a, rfl⟩ := hk
        have cnt (a : ℕ) : (∑ j ∈ range (2 * a), if 2 ∣ j then (1 : ℝ) else 0) = a := by
          induction a with
          | zero => simp
          | succ a ih => rw [show 2 * (a + 1) = (2 * a + 1) + 1 by omega, sum_range_succ, sum_range_succ, ih]; norm_num [show ¬ 2 ∣ 2 * a + 1 by omega]
        rw [if_pos (dvd_mul_right 2 a), cnt]; push_cast; nlinarith
      · rw [if_neg hk, zero_mul]; exact mul_nonneg (by norm_num) (mul_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) hlog)
    · simp [goodStep, h]; nlinarith [mul_nonneg (Nat.cast_nonneg k) hlog]
  · have hmul : logCount (a * b) = logCount a * good b + logCount b * good a := by
      simp only [logCount]
      have keep (m : ℕ) : (∑ d ∈ m.divisors, good (m / d) * Λ d) = ∑ d ∈ m.divisors with IsPrimePow d, good (m / d) * Λ d := by
        rw [sum_filter]; exact sum_congr rfl fun d _ => by by_cases hd : IsPrimePow d <;> simp [hd, vonMangoldt_eq_zero_iff.mpr]
      have ms {x y : ℕ} (h : x.Coprime y) : (∑ d ∈ x.divisors with IsPrimePow d, good (x * y / d) * Λ d) =
          (∑ d ∈ x.divisors with IsPrimePow d, good (x / d) * Λ d) * good y := by
        rw [sum_mul]; refine sum_congr rfl fun d hd => ?_
        have hdvd := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
        rw [mul_comm x y, Nat.mul_div_assoc _ hdvd, (indicator_mult _).map_mul_of_coprime (h.symm.coprime_dvd_right (Nat.div_dvd_of_dvd hdvd))]; ring
      rw [keep, Nat.mul_divisors_filter_prime_pow hc, filter_union, sum_union (Nat.disjoint_divisors_filter_isPrimePow hc),
        ms hc, mul_comm a b, ms hc.symm, ← keep, ← keep]
    rw [(indicator_mult _).map_mul_of_coprime hc, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), hmul]
    nlinarith [mul_le_mul_of_nonneg_right ia (indicator_nonneg goodStep b), mul_le_mul_of_nonneg_right ib (indicator_nonneg goodStep a)]

theorem main : type_of% @Erdos604.erdos_604.variants.grid_upper_bound := by
  obtain ⟨C, hC, hrec⟩ := good_reciprocal_bound
  let D := Real.log 4 + 4; have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsb : ∀ N ≥ 3, ((sums N).card : ℝ) ≤ (1 + 4 * D * C) * N / (Real.log N).sqrt := fun N hN => by
    have hN' : (0 : ℝ) ≤ N := by positivity
    have hlog := Real.log_pos (by exact_mod_cast (by omega : 1 < N) : (1 : ℝ) < N)
    have hsqrt := Real.sqrt_pos.2 hlog
    have hlc : (∑ n ∈ Ioc 0 N, logCount n) ≤ D * (N : ℝ) * reciprocal good N := by
      simp only [logCount, reciprocal, mul_sum]; simp_rw [← Nat.sum_divisorsAntidiagonal' fun a b => good a * Λ b]
      rw [sum_conv_cutoff fun a b => good a * Λ b]
      refine sum_le_sum fun n _ => ?_
      rw [← mul_sum, show (∑ b ∈ Ioc 0 (N / n), Λ b) = Chebyshev.psi (↑(N / n : ℕ)) by simp [Chebyshev.psi]]
      have hgood := indicator_nonneg goodStep n
      calc _ ≤ good n * (D * ↑(N / n : ℕ)) := mul_le_mul_of_nonneg_left (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)) hgood
        _ ≤ good n * (D * ((N : ℝ) / n)) := by gcongr; exact Nat.cast_div_le
        _ = _ := by ring
    have hW : (∑ m ∈ sums N, Real.log m) ≤ 2 * (D * N * (C * (Real.log N).sqrt)) := calc
      _ = ∑ m ∈ Ioc 0 N, good m * Real.log m := (sum_indicator _ _ _).symm
      _ ≤ 2 * ∑ m ∈ Ioc 0 N, logCount m := by rw [mul_sum]; exact sum_le_sum fun m _ => log_le_logCount m
      _ ≤ 2 * (D * N * reciprocal good N) := mul_le_mul_of_nonneg_left hlc (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hrec N hN) (mul_nonneg hD hN')) (by norm_num)
    let A := (sums N).filter fun m => m ≤ N.sqrt; let B := (sums N).filter fun m => ¬ m ≤ N.sqrt
    have hab : A.card + B.card = (sums N).card := card_filter_add_card_filter_not _
    have ha : A.card ≤ N.sqrt := by
      rw [← Nat.sub_zero N.sqrt, ← Nat.card_Ioc]
      exact card_le_card fun a hs => let ⟨hs1, hs2⟩ := mem_filter.mp hs; mem_Ioc.mpr ⟨(mem_Ioc.mp (filter_subset _ _ hs1)).1, hs2⟩
    have ha' : (A.card : ℝ) * (Real.log N).sqrt ≤ N :=
      (mul_le_mul ((by exact_mod_cast ha : (A.card : ℝ) ≤ N.sqrt).trans Real.nat_sqrt_le_real_sqrt)
        (Real.sqrt_le_sqrt (Real.log_le_self (by positivity))) (by positivity) (by positivity)).trans_eq (Real.mul_self_sqrt (by positivity))
    have hb : (B.card : ℝ) * Real.log N ≤ 2 * ∑ m ∈ sums N, Real.log m := calc
      _ = ∑ _m ∈ B, Real.log N := by simp
      _ ≤ ∑ m ∈ B, 2 * Real.log m := sum_le_sum fun m hm => by
          have hlt := Nat.sqrt_lt.mp (lt_of_not_ge (mem_filter.mp hm).2)
          simpa [Real.log_pow, mul_comm] using Real.log_le_log (by positivity : 0 < (N : ℝ)) (by exact_mod_cast (by simpa [sq] using hlt.le) : (N : ℝ) ≤ (m : ℝ) ^ 2)
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m _ _ => Real.log_natCast_nonneg m) (by norm_num)
    rw [← Real.sq_sqrt hlog.le, pow_two, ← mul_assoc] at hb
    rw [le_div_iff₀ hsqrt, ← hab, Nat.cast_add, add_mul]
    have hw := (div_le_iff₀ hsqrt).2 (by linarith only [hW] : 2 * (∑ m ∈ sums N, Real.log m) ≤ (4 * D * C * (N : ℝ)) * (Real.log N).sqrt)
    linarith only [add_le_add ha' ((le_div_iff₀ hsqrt).2 hb), hw]
  refine Asymptotics.IsBigO.of_bound (8 * (1 + 4 * D * C)) ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hgrid : Erdos604.pinnedDistinctDistances n ≤ (sums (8 * n)).card := by
    let m := n.sqrt + 1; let pt (i : Fin m × Fin m) : ℝ² := !₂[(i.1.val : ℝ), (i.2.val : ℝ)]
    have hinj : Function.Injective pt := fun i j h => Prod.ext
      (Fin.ext (by exact_mod_cast (show (i.1.val : ℝ) = j.1.val by simpa [pt] using congrArg (fun v : ℝ² => v 0) h)))
      (Fin.ext (by exact_mod_cast (show (i.2.val : ℝ) = j.2.val by simpa [pt] using congrArg (fun v : ℝ² => v 1) h)))
    obtain ⟨A, hA, hAn⟩ := exists_subset_card_eq (by simp [card_image_of_injective _ hinj]; exact (Nat.lt_succ_sqrt n).le : n ≤ (univ.image pt).card)
    have hnd (a b : ℕ) : (Nat.dist a b : ℝ) = |(a : ℝ) - b| := by
      rcases le_total a b with h | h
      · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]; ring
      · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    have hdist (i j : Fin m × Fin m) : dist (pt i) (pt j) = Real.sqrt ((Nat.dist i.1.val j.1.val ^ 2 + Nat.dist i.2.val j.2.val ^ 2 : ℕ) : ℝ) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]; simp [pt, Real.dist_eq, hnd]
    have hbox : 2 * m ^ 2 ≤ 8 * n := calc
      2 * m ^ 2 ≤ 2 * (2 * n.sqrt) ^ 2 := by have hp : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega); gcongr; dsimp [m]; omega
      _ = 8 * n.sqrt ^ 2 := by ring
      _ ≤ 8 * n := Nat.mul_le_mul_left _ (Nat.sqrt_le' n)
    refine (Nat.sInf_le (s := {v | ∃ A : Finset ℝ², A.card = n ∧ A.sup (distinctDistancesFrom A) = v}) ⟨A, hAn, rfl⟩).trans (Finset.sup_le fun q hq => ?_)
    obtain ⟨j, _, rfl⟩ := mem_image.mp (hA hq)
    unfold distinctDistancesFrom
    refine (card_le_card (t := (sums (8 * n)).image fun t : ℕ => Real.sqrt (t : ℝ)) fun d hd => ?_).trans card_image_le
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hd
    have hpA : p ∈ A := @mem_of_mem_erase _ (fun _ _ => Classical.propDecidable _) _ _ _ hp
    have hne : p ≠ pt j := @ne_of_mem_erase _ (fun _ _ => Classical.propDecidable _) _ _ _ hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp (hA hpA)
    let u := Nat.dist i.1.val j.1.val; let v := Nat.dist i.2.val j.2.val
    have hcoord (x y : Fin m) : Nat.dist x.val y.val ≤ m := by have := x.isLt; have := y.isLt; unfold Nat.dist; omega
    have hall : Allowed goodStep (u ^ 2 + v ^ 2) := fun p => by
      by_cases h : p % 4 = 3
      · by_cases hp' : p ∈ (u ^ 2 + v ^ 2).primeFactors
        · simpa [goodStep, h, Nat.factorization_def _ (Nat.prime_of_mem_primeFactors hp'), ← even_iff_two_dvd] using Nat.eq_sq_add_sq_iff.mp ⟨u, v, rfl⟩ p hp' h
        · simp [Finsupp.notMem_support_iff.mp (show p ∉ (u ^ 2 + v ^ 2).factorization.support from hp')]
      · simp [goodStep, h]
    refine mem_image.mpr ⟨u ^ 2 + v ^ 2, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, hall⟩, (hdist i j).symm⟩
    · by_contra! hz; have hd0 := hdist i j; change dist (pt i) (pt j) = Real.sqrt ((u ^ 2 + v ^ 2 : ℕ) : ℝ) at hd0
      rw [Nat.eq_zero_of_le_zero hz, Nat.cast_zero, Real.sqrt_zero] at hd0; exact hne (dist_eq_zero.mp hd0)
    · exact (by nlinarith [Nat.pow_le_pow_left (hcoord i.1 j.1) 2, Nat.pow_le_pow_left (hcoord i.2 j.2) 2] : u ^ 2 + v ^ 2 ≤ 2 * m ^ 2).trans hbox
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hlog : 0 < (Real.log n).sqrt := Real.sqrt_pos.2 (Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1 : ℝ) < n))
  calc (Erdos604.pinnedDistinctDistances n : ℝ) ≤ ((sums (8 * n)).card : ℝ) := by exact_mod_cast hgrid
    _ ≤ (1 + 4 * D * C) * (↑(8 * n : ℕ) : ℝ) / (Real.log (↑(8 * n : ℕ))).sqrt := hsb _ (by omega)
    _ ≤ _ := by push_cast; rw [← mul_div_assoc, show (1 + 4 * D * C) * (8 * (n : ℝ)) = 8 * (1 + 4 * D * C) * n by ring]; gcongr; nlinarith

end
end OMA.E604

theorem OMA.solution : type_of% @Erdos604.erdos_604.variants.grid_upper_bound := OMA.E604.main
