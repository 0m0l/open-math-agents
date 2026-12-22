import OMAReductions.R_oeis_a045637_R1
import Mathlib

open Finset Filter
open scoped Topology

namespace A045637

private def chi (n : ℕ) : ℝ := ((ZMod.χ₄ (n : ZMod 4) : ℤ) : ℝ)

private lemma chi_eq (n : ℕ) :
    chi n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  unfold chi
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

private noncomputable def term (s : ℝ) : ℕ →*₀ ℝ where
  toFun n := chi n / (n : ℝ) ^ s
  map_zero' := by simp [chi_eq]
  map_one' := by simp [chi_eq]
  map_mul' m n := by
    simp only [chi, Nat.cast_mul, map_mul, Int.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_div_mul_comm]

private lemma term_apply (s : ℝ) (n : ℕ) : term s n = chi n / (n : ℝ) ^ s := rfl

private lemma norm_term_le (s : ℝ) (n : ℕ) : ‖term s n‖ ≤ 1 / (n : ℝ) ^ s := by
  rw [term_apply, Real.norm_eq_abs, abs_div,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [chi_eq]
  split_ifs <;> norm_num

private lemma summable_norm_term {s : ℝ} (hs : 1 < s) : Summable (fun n => ‖term s n‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le s)
    (Real.summable_one_div_nat_rpow.mpr hs)

private lemma term_series_le_one {s : ℝ} (hs : 1 < s) : (∑' n, term s n) ≤ 1 := by
  have hs₀ : 0 < s := by linarith
  have hblock (n : ℕ) : (∑ i ∈ range 4, term s (4 * n + 2 + i)) ≤ 0 := by
    have h₀ : chi (4 * n + 2 + 0) = 0 := by rw [chi_eq, if_pos (by omega)]
    have h₁ : chi (4 * n + 2 + 1) = -1 := by
      rw [chi_eq, if_neg (by omega), if_neg (by omega)]
    have h₂ : chi (4 * n + 2 + 2) = 0 := by rw [chi_eq, if_pos (by omega)]
    have h₃ : chi (4 * n + 2 + 3) = 1 := by
      rw [chi_eq, if_neg (by omega), if_pos (by omega)]
    have hcmp : 1 / ((4 * n + 2 + 3 : ℕ) : ℝ) ^ s ≤
        1 / ((4 * n + 2 + 1 : ℕ) : ℝ) ^ s := by
      apply one_div_le_one_div_of_le (by positivity)
      apply Real.rpow_le_rpow (by positivity) _ hs₀.le
      exact_mod_cast (show 4 * n + 2 + 1 ≤ 4 * n + 2 + 3 by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, term_apply, h₀, h₁, h₂, h₃,
      zero_div, zero_add, add_zero, neg_div]
    linarith
  have hprefix (n : ℕ) : (∑ i ∈ range (4 * n + 2), term s i) ≤ 1 := by
    induction n with
    | zero => simp [Finset.sum_range_succ]
    | succ n ih =>
      rw [show 4 * (n + 1) + 2 = 4 * n + 2 + 4 by omega, Finset.sum_range_add]
      linarith [hblock n]
  have hcut : Tendsto (fun n : ℕ => 4 * n + 2) atTop atTop :=
    tendsto_atTop.2 fun k => eventually_atTop.2 ⟨k, fun n hn => by omega⟩
  exact le_of_tendsto ((summable_norm_term hs).of_norm.hasSum.tendsto_sum_nat.comp hcut)
    (Eventually.of_forall hprefix)

private noncomputable def primeTerm (s : ℝ) (n : ℕ) : ℝ :=
  if n.Prime then term s n else 0

private lemma summable_primeTerm {s : ℝ} (hs : 1 < s) : Summable (primeTerm s) := by
  apply Summable.of_norm
  apply (summable_norm_term hs).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro n
  by_cases hn : n.Prime <;> simp [primeTerm, hn]

/-- At every exponent greater than one the prime sum of the character is nonpositive. -/
private lemma prime_series_nonpos {s : ℝ} (hs : 1 < s) : (∑' n, primeTerm s n) ≤ 0 := by
  have hsum := summable_norm_term hs
  have hprod := EulerProduct.eulerProduct_completely_multiplicative hsum
  have hpos {p : ℕ} (hp : p.Prime) : 0 < 1 - term s p := by
    have h := Summable.norm_lt_one (f := (term s).toMonoidHom) hsum.of_norm hp.one_lt
    change ‖term s p‖ < 1 at h
    linarith [le_abs_self (term s p), show ‖term s p‖ = |term s p| from Real.norm_eq_abs _]
  have hfinite (n : ℕ) :
      (∑ i ∈ range n, primeTerm s i) ≤ (∏ p ∈ n.primesBelow, (1 - term s p)⁻¹) - 1 := by
    rw [show (∑ i ∈ range n, primeTerm s i) = ∑ p ∈ n.primesBelow, term s p by
      simp only [Nat.primesBelow, Finset.sum_filter, primeTerm]]
    have hfac (p : ℕ) (hp : p ∈ n.primesBelow) : 0 < (1 - term s p)⁻¹ :=
      inv_pos.mpr (hpos (Nat.mem_primesBelow.mp hp).2)
    calc
      (∑ p ∈ n.primesBelow, term s p) ≤ ∑ p ∈ n.primesBelow, Real.log ((1 - term s p)⁻¹) := by
        apply Finset.sum_le_sum
        intro p hp
        simpa using Real.one_sub_inv_le_log_of_pos (hfac p hp)
      _ = Real.log (∏ p ∈ n.primesBelow, (1 - term s p)⁻¹) :=
        (Real.log_prod fun p hp => (hfac p hp).ne').symm
      _ ≤ _ := Real.log_le_sub_one_of_pos (Finset.prod_pos hfac)
  have h := le_of_tendsto_of_tendsto' (summable_primeTerm hs).hasSum.tendsto_sum_nat
    (hprod.sub tendsto_const_nhds) hfinite
  linarith [term_series_le_one hs]

private noncomputable def weight (t : ℝ) (n : ℕ) : ℝ :=
  ((max 1 n : ℕ) : ℝ) ^ (-t)

private lemma weight_pos (t : ℝ) (n : ℕ) : 0 < weight t n := by
  apply Real.rpow_pos_of_pos
  exact_mod_cast (show 0 < max 1 n from lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))

private lemma weight_antitone {t : ℝ} (ht : 0 ≤ t) : Antitone (weight t) := by
  intro m n hmn
  apply Real.rpow_le_rpow_of_nonpos _ _ (neg_nonpos.mpr ht)
  · exact_mod_cast (show 0 < max 1 m from lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  · exact_mod_cast max_le_max_left 1 hmn

private lemma weight_mul_primeTerm (t : ℝ) (n : ℕ) :
    weight t n * primeTerm 1 n = primeTerm (1 + t) n := by
  by_cases hn : n.Prime
  · have hpos : 0 < (n : ℝ) := by exact_mod_cast hn.pos
    simp only [primeTerm, if_pos hn, term_apply, weight, max_eq_right hn.one_lt.le,
      Real.rpow_neg hpos.le, Real.rpow_add hpos, Real.rpow_one]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  · simp [primeTerm, hn]

private noncomputable def primePrefix (n : ℕ) : ℝ := ∑ i ∈ range n, primeTerm 1 i

/-- Summation by parts transfers an eventual lower bound to the damped series as its
exponent tends to one. -/
private lemma prime_prefix_small (B : ℕ) : ∃ n : ℕ, B < n ∧ primePrefix n ≤ 1 := by
  by_contra! h
  let N := B + 1
  have hlower (n : ℕ) (hn : N ≤ n) : 1 ≤ primePrefix n := (h n (by omega)).le
  let G (t : ℝ) := (∑ i ∈ range N, weight t i * primeTerm 1 i) +
    weight t N * (1 - primePrefix N)
  have hfinite (t : ℝ) (ht : 0 < t) (n : ℕ) (hn : N < n) :
      G t ≤ ∑ i ∈ range n, primeTerm (1 + t) i := by
    have hsum : (∑ i ∈ Ico N (n - 1), (weight t (i + 1) - weight t i) * primePrefix (i + 1))
        ≤ weight t (n - 1) - weight t N := by
      rw [← Finset.sum_Ico_sub (weight t) (show N ≤ n - 1 by omega)]
      apply Finset.sum_le_sum
      intro i hi
      have hN := (Finset.mem_Ico.mp hi).1
      simpa only [mul_one] using mul_le_mul_of_nonpos_left (hlower (i + 1) (by omega))
        (sub_nonpos.mpr (weight_antitone ht.le (Nat.le_succ i)))
    have hlast : weight t (n - 1) ≤ weight t (n - 1) * primePrefix n := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hlower n hn.le) (weight_pos t _).le
    have hparts := Finset.sum_Ico_by_parts (weight t) (primeTerm 1) hn
    simp only [smul_eq_mul] at hparts
    change _ = weight t (n - 1) * primePrefix n - weight t N * primePrefix N -
      ∑ i ∈ Ico N (n - 1), (weight t (i + 1) - weight t i) * primePrefix (i + 1) at hparts
    simp_rw [← weight_mul_primeTerm]
    rw [← Finset.sum_range_add_sum_Ico _ hn.le, hparts]
    dsimp only [G]
    linarith only [hsum, hlast]
  have hG (t : ℝ) (ht : 0 < t) : G t ≤ 0 := by
    have hs : 1 < 1 + t := by linarith
    have hle := ge_of_tendsto (summable_primeTerm hs).hasSum.tendsto_sum_nat
      (eventually_atTop.2 ⟨N + 1, fun n hn => hfinite t ht n (by omega)⟩)
    exact hle.trans (prime_series_nonpos hs)
  have hw (i : ℕ) : Continuous (fun t => weight t i) := by
    apply (Real.continuous_const_rpow _).comp continuous_neg
    exact_mod_cast (show max 1 i ≠ 0 from (ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))))
  have hcont : Continuous G :=
    (continuous_finsetSum _ (fun i _ => (hw i).mul continuous_const)).add
      ((hw N).mul continuous_const)
  have hzero : G 0 = 1 := by
    simp [G, weight, primePrefix]
  have hlim : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    hzero ▸ hcont.continuousAt.continuousWithinAt
  have hle : (1 : ℝ) ≤ 0 := le_of_tendsto hlim
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).mono fun t ht => hG t ht)
  norm_num at hle

private noncomputable def rawFactor (p : ℕ) : ℝ :=
  ((p * (p - (if p % 4 = 1 then 3 else 1)) : ℕ) : ℝ) / (((p - 1 : ℕ) : ℝ) ^ 2)

private noncomputable def factor (p : ℕ) : ℝ := if p.Prime then rawFactor p else 1

private lemma rawFactor_pos {p : ℕ} (hp : p.Prime) : 0 < rawFactor p := by
  have hp₂ := hp.two_le
  have hsub : (if p % 4 = 1 then 3 else 1) < p := by
    split_ifs <;> omega
  unfold rawFactor
  exact div_pos (by exact_mod_cast Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hsub))
    (pow_pos (by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt) _)

private lemma factor_pos (p : ℕ) : 0 < factor p := by
  by_cases hp : p.Prime
  · simpa only [factor, if_pos hp] using rawFactor_pos hp
  · simp [factor, hp]

/-- A telescoping bound on the loss from the primes that are one modulo four. -/
private noncomputable def budget (n : ℕ) : ℝ := 1 / (((n - 2) / 4 + 1 : ℕ) : ℝ)

private lemma budget_antitone : Antitone budget := by
  intro m n hmn
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (show (m - 2) / 4 + 1 ≤ (n - 2) / 4 + 1 by omega)

private lemma log_factor_ge (p : ℕ) :
    -primeTerm 1 p - (budget p - budget (p + 1)) ≤ Real.log (factor p) := by
  have hd : 0 ≤ budget p - budget (p + 1) :=
    sub_nonneg.mpr (budget_antitone (Nat.le_succ p))
  by_cases hp : p.Prime
  · rw [factor, if_pos hp, primeTerm, if_pos hp, term_apply, Real.rpow_one]
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos (rawFactor_pos hp))
    rcases eq_or_ne p 2 with rfl | hpne
    · norm_num [rawFactor, chi_eq, budget]
    have hodd : p % 2 = 1 := by
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two hpne
      omega
    have hp₂ := hp.two_le
    have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hp₀ : (0 : ℝ) < p := by linarith
    have hpden : (p : ℝ) - 1 ≠ 0 := by linarith
    by_cases hmod : p % 4 = 1
    · let k := p / 4
      have hk : 1 ≤ k := by omega
      have hp₅ : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
      have hp₃ : (0 : ℝ) < (p : ℝ) - 3 := by linarith
      have hk₁ : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hk₀ : (0 : ℝ) < k := by linarith
      have hp_eq : (p : ℝ) = 4 * (k : ℝ) + 1 := by
        exact_mod_cast (show p = 4 * k + 1 by omega)
      have hbudget : budget p - budget (p + 1) = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
        unfold budget
        rw [show (p - 2) / 4 + 1 = k by omega,
          show (p + 1 - 2) / 4 + 1 = k + 1 by omega, Nat.cast_add, Nat.cast_one]
        field_simp
        ring
      have hcorr : 4 / ((p : ℝ) * ((p : ℝ) - 3)) ≤ 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
        apply (div_le_div_iff₀ (mul_pos hp₀ hp₃) (by positivity)).mpr
        rw [hp_eq]
        nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith) hk₀.le]
      have hratio :
          1 - (((p : ℝ) * ((p : ℝ) - 3) / ((p : ℝ) - 1) ^ 2)⁻¹) =
            -(1 / (p : ℝ)) - 4 / ((p : ℝ) * ((p : ℝ) - 3)) := by
        field_simp [hp₀.ne', hp₃.ne', hpden]
        ring
      rw [chi_eq, if_neg (by omega), if_pos hmod]
      simp only [rawFactor, if_pos hmod, Nat.cast_mul, Nat.cast_sub (show 3 ≤ p by omega),
        Nat.cast_sub hp.one_lt.le, Nat.cast_ofNat, Nat.cast_one]
      rw [hbudget, hratio]
      linarith only [hcorr]
    · have hratio :
          1 - (((p : ℝ) * ((p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2)⁻¹) = 1 / (p : ℝ) := by
        field_simp [hp₀.ne', hpden]
        ring
      rw [chi_eq, if_neg (by omega), if_neg hmod]
      simp only [rawFactor, if_neg hmod, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one,
        neg_div, neg_neg]
      rw [hratio]
      linarith only [hd]
  · simpa [primeTerm, factor, hp] using neg_nonpos.mpr hd

private lemma product_lower (n : ℕ) (hn : primePrefix n ≤ 1) :
    (1 / 10 : ℝ) ≤ ∏ p ∈ range n, factor p := by
  have htel : (∑ p ∈ range n, (budget p - budget (p + 1))) = budget 0 - budget n := by
    simpa only [← Finset.sum_neg_distrib, neg_sub] using
      congrArg (fun x : ℝ => -x) (Finset.sum_range_sub budget n)
  have hsum : -primePrefix n - (budget 0 - budget n) ≤ ∑ p ∈ range n, Real.log (factor p) := by
    have h := Finset.sum_le_sum (s := range n) (fun p _ => log_factor_ge p)
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, htel] at h
    exact h
  have hlog : -2 ≤ Real.log (∏ p ∈ range n, factor p) := by
    rw [Real.log_prod (fun p _ => (factor_pos p).ne')]
    have h₀ : budget 0 = 1 := by norm_num [budget]
    have hpos : 0 ≤ budget n := by unfold budget; positivity
    linarith only [hsum, hn, h₀, hpos]
  have hexp : Real.exp 2 < 10 := calc
    Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    _ ≤ 3 * 3 := mul_le_mul Real.exp_one_lt_three.le Real.exp_one_lt_three.le
      (Real.exp_pos _).le (by norm_num)
    _ < 10 := by norm_num
  have hnum : (1 / 10 : ℝ) ≤ Real.exp (-2) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) hexp.le
  exact hnum.trans ((Real.exp_le_exp.mpr hlog).trans_eq
    (Real.exp_log (Finset.prod_pos fun p _ => factor_pos p)))

private lemma factor_product_shift (j : ℕ) :
    (∏ p ∈ range (2 + j), factor p) = ∏ i ∈ (range j).filter (fun i => (i + 2).Prime),
      (((i + 2) * ((i + 2) - (if (i + 2) % 4 = 1 then 3 else 1)) : ℕ) : ℝ) /
        ((i + 1 : ℕ) : ℝ) ^ 2 := by
  have hstart : (∏ p ∈ range 2, factor p) = 1 := by
    simp [Finset.prod_range_succ, factor, Nat.not_prime_zero, Nat.not_prime_one]
  rw [Finset.prod_range_add, hstart, one_mul, Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.add_comm 2 i]
  rfl

end A045637

theorem OMA.solution : OMA.R_oeis_a045637_R1.H1 := by
  intro B
  obtain ⟨n, hn, hsmall⟩ := A045637.prime_prefix_small (B + 2)
  let j := n - 2
  have hj : 2 + j = n := by omega
  refine ⟨j, by omega, ?_⟩
  rw [← A045637.factor_product_shift]
  exact A045637.product_lower (2 + j) (by rwa [hj])
