import OMAReductions.R_oeis_a377027_R2_H1_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

/-!
Proof of `oeis-a377027.R2.H1.R1.H2`:
For any `d, C, k : ℕ`, there exists `N ≥ 2` such that the count of
`max (1 + k * (Nat.log 2 N + 1)) (C * (Nat.log 2 N + 1) ^ d)`-smooth integers in `[1, N]`
plus `(1 + k * (Nat.log 2 N + 1)) + 1`, multiplied by `Nat.log 2 N + 1`, is strictly less than `N`.

Uses Rankin's trick with `s = 1 - 1 / (2 * (d + 2))`:
1. Bounds the smooth-number count by `N ^ (1 - α) * ∏_{p ≤ B} (1 - p ^ (-(1 - α)))⁻¹` via a
   finite Euler product expansion over prime factorizations with exponents `< L + 1`.
2. Bounds each Euler factor by `exp (3 * p ^ (-(1 - α)))` and the prime sum by `B ^ α / α`
   (proved by induction on `B` using weighted AM-GM).
3. Evaluates at the explicit power of two `N = 2 ^ (4 * R * t)` where `R = 2 * (d + 2)` and
   `t = 36 * (C + k + 2) ^ 2 * R ^ 3 + 4 * R + k + 10`.
-/

namespace A377027R2H1R1H2

open Finset

/-- For `0 ≤ x ≤ 2/3`, `(1 - x)⁻¹ ≤ exp (3 * x)`. -/
private lemma inv_one_sub_le_exp_three_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 2 / 3) :
    (1 - x)⁻¹ ≤ Real.exp (3 * x) := by
  have hpos : 0 < 1 - x := by linarith
  rw [inv_le_comm₀ hpos (Real.exp_pos _)]
  have hexp : 1 + 3 * x ≤ Real.exp (3 * x) := by linarith [Real.add_one_le_exp (3 * x)]
  have hmul : 1 ≤ (1 - x) * Real.exp (3 * x) := by
    calc (1 : ℝ) ≤ (1 - x) * (1 + 3 * x) := by nlinarith
      _ ≤ (1 - x) * Real.exp (3 * x) := by gcongr
  rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith

/-- For `p ≥ 2` and `s ≥ 3/4`, `(p : ℝ) ^ (-s) ≤ 2 / 3`. -/
private lemma prime_rpow_neg_le_two_thirds {p : ℕ} (hp : 2 ≤ p) {s : ℝ} (hs : 3 / 4 ≤ s) :
    (p : ℝ) ^ (-s) ≤ 2 / 3 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (p : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-s) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hp2 (by linarith))
  have h2 : (2 : ℝ) ^ (-s) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h3 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
    have hpow : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (4 : ℕ) ≤ (2 / 3 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) hpow
  linarith

/-- Induction bound: `∑_{n=1}^B n^{-(1-α)} ≤ B^α / α` for `0 < α < 1`. -/
private lemma sum_rpow_neg_le (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ B : ℕ, ∑ n ∈ Finset.Icc 1 B, (n : ℝ) ^ (-(1 - α)) ≤ (B : ℝ) ^ α / α
  | 0 => by simp; positivity
  | B + 1 => by
    have hsplit : Finset.Icc 1 (B + 1) = insert (B + 1) (Finset.Icc 1 B) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    rcases eq_or_ne B 0 with rfl | hB
    · simp only [zero_add, Nat.cast_one, Real.one_rpow, Finset.Icc_eq_empty_of_lt
        (by omega : 0 < 1), Finset.sum_empty, add_zero]
      exact (le_div_iff₀ hα0).2 (by linarith)
    · have ih := sum_rpow_neg_le α hα0 hα1 B
      have hBpos : (0 : ℝ) < B := by positivity
      have hB1pos : (0 : ℝ) < (B : ℝ) + 1 := by positivity
      have hamgm := Real.geom_mean_le_arith_mean2_weighted
        (le_of_lt hα0) (by linarith : 0 ≤ 1 - α)
        (div_nonneg (le_of_lt hBpos) (le_of_lt hB1pos)) zero_le_one
        (by ring : α + (1 - α) = 1)
      rw [Real.one_rpow, mul_one, mul_one,
        Real.div_rpow (le_of_lt hBpos) (le_of_lt hB1pos)] at hamgm
      have hmul := mul_le_mul_of_nonneg_right hamgm (le_of_lt (Real.rpow_pos_of_pos hB1pos α))
      rw [div_mul_cancel₀ _ (ne_of_gt (Real.rpow_pos_of_pos hB1pos α))] at hmul
      have hstep : (B : ℝ) ^ α + α * ((B : ℝ) + 1) ^ (-(1 - α)) ≤ ((B : ℝ) + 1) ^ α := by
        have hrw : (α * ((B : ℝ) / ((B : ℝ) + 1)) + (1 - α)) * ((B : ℝ) + 1) ^ α =
            ((B : ℝ) + 1) ^ α - α * ((B : ℝ) + 1) ^ (-(1 - α)) := by
          have h1 : α * ((B : ℝ) / ((B : ℝ) + 1)) + (1 - α) = 1 - α / ((B : ℝ) + 1) := by
            field_simp; ring
          rw [h1, sub_mul, one_mul, div_mul_eq_mul_div,
            show ((B : ℝ) + 1) ^ (-(1 - α)) = ((B : ℝ) + 1) ^ α / ((B : ℝ) + 1) by
              rw [show -(1 - α) = α - 1 by ring, Real.rpow_sub hB1pos, Real.rpow_one]]
          ring
        linarith
      have hdiv : (B : ℝ) ^ α / α + ((B : ℝ) + 1) ^ (-(1 - α)) ≤ ((B : ℝ) + 1) ^ α / α := by
        rw [show ((B : ℝ) + 1) ^ (-(1 - α)) = (α * ((B : ℝ) + 1) ^ (-(1 - α))) / α by
          field_simp, ← add_div]
        exact div_le_div_of_nonneg_right hstep (le_of_lt hα0)
      push_cast
      linarith

/-- Finite geometric sum bound: `∑_{e < L} x^e ≤ (1 - x)⁻¹` for `0 ≤ x < 1`. -/
private lemma geom_sum_le_inv {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∀ L : ℕ, ∑ e ∈ Finset.range L, x ^ e ≤ (1 - x)⁻¹
  | 0 => by simp; linarith
  | L + 1 => by
    have h1x : 0 < 1 - x := by linarith
    have ih := geom_sum_le_inv hx0 hx1 L
    rw [Finset.sum_range_succ']
    have hmul : ∑ k ∈ Finset.range L, x ^ (k + 1) = x * ∑ k ∈ Finset.range L, x ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hmul, pow_zero]
    calc x * ∑ k ∈ Finset.range L, x ^ k + 1 ≤ x * (1 - x)⁻¹ + 1 := by gcongr
      _ = (1 - x)⁻¹ := by field_simp; ring

/-- Rankin's trick bound for `B`-smooth integers in `[1, N]`. -/
private lemma smooth_card_le (N B L : ℕ) (hN : N < 2 ^ L) (α : ℝ) (hα0 : 0 < α) (hα1 : α ≤ 1 / 4) :
    let S := (Finset.Icc 1 N).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ B)
    (S.card : ℝ) ≤ (N : ℝ) ^ (1 - α) * Real.exp (3 * (B : ℝ) ^ α / α) := by
  intro S
  set s : ℝ := 1 - α
  have hs34 : 3 / 4 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hrankin : (S.card : ℝ) ≤ (N : ℝ) ^ s * ∑ m ∈ S, (m : ℝ) ^ (-s) := by
    rw [Finset.mul_sum]
    calc (S.card : ℝ) = ∑ _m ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ m ∈ S, (N : ℝ) ^ s * (m : ℝ) ^ (-s) := by
          apply Finset.sum_le_sum
          intro m hm
          simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
          have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
          have hle : (m : ℝ) ^ s ≤ (N : ℝ) ^ s :=
            Real.rpow_le_rpow (le_of_lt hmpos) (by exact_mod_cast hm.1.2) (le_of_lt hs0)
          rw [Real.rpow_neg (le_of_lt hmpos)]
          calc (1 : ℝ) = (m : ℝ) ^ s * ((m : ℝ) ^ s)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
            _ ≤ (N : ℝ) ^ s * ((m : ℝ) ^ s)⁻¹ := by gcongr
  set P := (Finset.Icc 2 B).filter Nat.Prime
  have heuler_fin : ∑ m ∈ S, (m : ℝ) ^ (-s) ≤
      ∏ p ∈ P, ∑ e ∈ Finset.range L, ((p : ℝ) ^ (-s)) ^ e := by
    rw [Finset.prod_sum]
    set F := P.pi (fun _ => Finset.range L)
    let Φ : ℕ → (∀ p ∈ P, ℕ) := fun m p _ => m.factorization p
    have hmaps : ∀ m ∈ S, Φ m ∈ F := by
      intro m hm
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
      simp only [F, Finset.mem_pi, Finset.mem_range]
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
      have hpow : 2 ^ (m.factorization p) ≤ m := by
        calc 2 ^ (m.factorization p) ≤ p ^ (m.factorization p) := Nat.pow_le_pow_left hp.1.1 _
          _ ≤ m := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p)
      by_contra hc
      push Not at hc
      have : 2 ^ L ≤ 2 ^ (m.factorization p) := Nat.pow_le_pow_right (by omega) hc
      omega
    have hinj : Set.InjOn Φ (S : Set ℕ) := by
      intro m₁ hm₁ m₂ hm₂ heq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hm₁ hm₂
      have hprod : ∀ m : ℕ, 1 ≤ m → (∀ p ∈ m.primeFactors, p ≤ B) →
          ∏ p ∈ P, p ^ (m.factorization p) = m := by
        intro m hm1 hsm
        have hsub : m.factorization.support ⊆ P := by
          intro p hp
          rw [Nat.support_factorization] at hp
          simp only [P, Finset.mem_filter, Finset.mem_Icc]
          have hpr := Nat.prime_of_mem_primeFactors hp
          exact ⟨⟨hpr.two_le, hsm p hp⟩, hpr⟩
        rw [← Finset.prod_subset hsub]
        · exact Nat.prod_factorization_pow_eq_self (by omega)
        · intro p _ hp
          rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
      rw [← hprod m₁ hm₁.1.1 hm₁.2, ← hprod m₂ hm₂.1.1 hm₂.2]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hfeq := congr_fun (congr_fun heq p) hp
      dsimp [Φ] at hfeq
      rw [hfeq]
    have hval : ∀ m ∈ S, (m : ℝ) ^ (-s) = ∏ p ∈ P.attach, ((p.1 : ℝ) ^ (-s)) ^ (Φ m p.1 p.2) := by
      intro m hm
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hm
      have hsub : m.factorization.support ⊆ P := by
        intro p hp
        rw [Nat.support_factorization] at hp
        simp only [P, Finset.mem_filter, Finset.mem_Icc]
        have hpr := Nat.prime_of_mem_primeFactors hp
        exact ⟨⟨hpr.two_le, hm.2 p hp⟩, hpr⟩
      have hmprod : (m : ℝ) = ∏ p ∈ P, (p : ℝ) ^ (m.factorization p) := by
        have hnat : ∏ p ∈ P, p ^ (m.factorization p) = m := by
          rw [← Finset.prod_subset hsub]
          · exact Nat.prod_factorization_pow_eq_self (by omega)
          · intro p _ hp; rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
        exact_mod_cast hnat.symm
      rw [hmprod, ← Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
      rw [← Finset.prod_attach P]
      refine Finset.prod_congr rfl fun p _ => ?_
      dsimp [Φ]
      rw [← Real.rpow_natCast (p.1 : ℝ), ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast ((p.1 : ℝ) ^ (-s)), ← Real.rpow_mul (by positivity)]
      ring_nf
    calc ∑ m ∈ S, (m : ℝ) ^ (-s)
        = ∑ m ∈ S, ∏ p ∈ P.attach, ((p.1 : ℝ) ^ (-s)) ^ (Φ m p.1 p.2) :=
          Finset.sum_congr rfl hval
      _ = ∑ f ∈ S.image Φ, ∏ p ∈ P.attach, ((p.1 : ℝ) ^ (-s)) ^ (f p.1 p.2) := by
          rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
      _ ≤ ∑ f ∈ F, ∏ p ∈ P.attach, ((p.1 : ℝ) ^ (-s)) ^ (f p.1 p.2) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro f hf
            rcases Finset.mem_image.mp hf with ⟨m, hm, rfl⟩
            exact hmaps m hm
          · intro f _ _
            exact Finset.prod_nonneg fun p _ => by positivity
  have heuler_exp : ∏ p ∈ P, ∑ e ∈ Finset.range L, ((p : ℝ) ^ (-s)) ^ e ≤
      Real.exp (3 * (B : ℝ) ^ α / α) := by
    have hprod : ∏ p ∈ P, ∑ e ∈ Finset.range L, ((p : ℝ) ^ (-s)) ^ e ≤
        ∏ p ∈ P, Real.exp (3 * (p : ℝ) ^ (-s)) := by
      apply Finset.prod_le_prod
      · intro p _; exact Finset.sum_nonneg fun e _ => by positivity
      · intro p hp
        simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
        set x : ℝ := (p : ℝ) ^ (-s)
        have hx0 : 0 ≤ x := by positivity
        have hx23 : x ≤ 2 / 3 := prime_rpow_neg_le_two_thirds hp.1.1 hs34
        have hgeom : ∑ e ∈ Finset.range L, x ^ e ≤ (1 - x)⁻¹ :=
          geom_sum_le_inv hx0 (by linarith) L
        exact le_trans hgeom (inv_one_sub_le_exp_three_mul hx0 hx23)
    rw [← Real.exp_sum, ← Finset.mul_sum] at hprod
    refine le_trans hprod (Real.exp_le_exp.mpr ?_)
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
    have hsub : P ⊆ Finset.Icc 1 B := by
      intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp
      simp only [Finset.mem_Icc]; omega
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
      (sum_rpow_neg_le α hα0 (by linarith) B)
  exact le_trans hrankin (mul_le_mul_of_nonneg_left (le_trans heuler_fin heuler_exp) (by positivity))

private lemma exp_le_two_rpow {y : ℝ} (hy : 0 ≤ y) : Real.exp y ≤ (2 : ℝ) ^ (2 * y) := by
  have he : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℝ) := by
    have h1 := Real.exp_one_lt_d9
    norm_num at h1 ⊢
    linarith
  calc Real.exp y = (Real.exp 1) ^ y := by rw [← Real.exp_mul, one_mul]
    _ ≤ ((2 : ℝ) ^ (2 : ℝ)) ^ y := Real.rpow_le_rpow (le_of_lt (Real.exp_pos 1)) he hy
    _ = (2 : ℝ) ^ (2 * y) := by rw [← Real.rpow_mul (by norm_num)]

private lemma sq_lt_two_pow : ∀ n : ℕ, 5 ≤ n → n ^ 2 < 2 ^ n
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by norm_num
  | n + 6, _ => by
    have ih := sq_lt_two_pow (n + 5) (by omega)
    have h2 : 2 ^ (n + 6) = 2 * 2 ^ (n + 5) := pow_succ' 2 (n + 5)
    nlinarith

private lemma main_aux (d C k R M t L : ℕ)
    (hR : R = 2 * (d + 2)) (hM : M = C + k + 2)
    (ht : t = 36 * M ^ 2 * R ^ 3 + 4 * R + k + 10) (hL : L = 4 * R * t) :
    2 ≤ 2 ^ L ∧
      (((Finset.Icc 1 (2 ^ L)).filter fun m =>
          ∀ p ∈ m.primeFactors,
            p ≤ max (1 + k * (Nat.log 2 (2 ^ L) + 1)) (C * (Nat.log 2 (2 ^ L) + 1) ^ d)).card +
        (1 + k * (Nat.log 2 (2 ^ L) + 1)) + 1) * (Nat.log 2 (2 ^ L) + 1) < 2 ^ L := by
  have hR4 : 4 ≤ R := by omega
  have hM2 : 2 ≤ M := by omega
  have ht10 : 10 ≤ t := by omega
  have hL_ge : 16 * t ≤ L := by nlinarith
  refine ⟨?_, ?_⟩
  · calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) (by omega)
  · have hlog : Nat.log 2 (2 ^ L) = L := Nat.log_pow (by omega : 1 < 2) L
    rw [hlog]
    set B : ℕ := max (1 + k * (L + 1)) (C * (L + 1) ^ d)
    set S := (Finset.Icc 1 (2 ^ L)).filter (fun m => ∀ p ∈ m.primeFactors, p ≤ B)
    have hNlt : 2 ^ L < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by omega) (by omega)
    set α : ℝ := 1 / (R : ℝ)
    have hRpos : (0 : ℝ) < R := by positivity
    have hα0 : 0 < α := by positivity
    have hα1 : α ≤ 1 / 4 := by
      have hR4' : (4 : ℝ) ≤ R := by exact_mod_cast hR4
      rw [show α = 1 / (R : ℝ) from rfl]
      exact one_div_le_one_div_of_le (by norm_num) hR4'
    have hsmooth := smooth_card_le (2 ^ L) B (L + 1) hNlt α hα0 hα1
    have hB_le : (B : ℝ) ≤ (M : ℝ) * ((L : ℝ) + 1) ^ (d + 1) := by
      have hBnat : B ≤ M * (L + 1) ^ (d + 1) := by
        apply max_le
        · have h1 : (L + 1) ≤ (L + 1) ^ (d + 1) := Nat.le_self_pow (by omega) _
          have h2 : 1 ≤ (L + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
          calc 1 + k * (L + 1) ≤ 1 * (L + 1) ^ (d + 1) + k * (L + 1) ^ (d + 1) := by nlinarith
            _ = (1 + k) * (L + 1) ^ (d + 1) := by ring
            _ ≤ M * (L + 1) ^ (d + 1) := Nat.mul_le_mul_right _ (by omega)
        · have h1 : (L + 1) ^ d ≤ (L + 1) ^ (d + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          calc C * (L + 1) ^ d ≤ C * (L + 1) ^ (d + 1) := Nat.mul_le_mul_left C h1
            _ ≤ M * (L + 1) ^ (d + 1) := Nat.mul_le_mul_right _ (by omega)
      exact_mod_cast hBnat
    have hBα : (B : ℝ) ^ α ≤ (M : ℝ) * ((L : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
      have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
      have h1 : (B : ℝ) ^ α ≤ ((M : ℝ) * ((L : ℝ) + 1) ^ (d + 1)) ^ α :=
        Real.rpow_le_rpow (by positivity) hB_le (le_of_lt hα0)
      rw [Real.mul_rpow (by positivity) (by positivity)] at h1
      have hMα : (M : ℝ) ^ α ≤ M := by
        calc (M : ℝ) ^ α ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
          _ = M := Real.rpow_one _
      have hLα : (((L : ℝ) + 1) ^ (d + 1)) ^ α ≤ ((L : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        apply Real.rpow_le_rpow_of_exponent_le hL1
        rw [show α = 1 / (R : ℝ) from rfl, mul_one_div, div_le_div_iff₀ hRpos (by norm_num : (0 : ℝ) < 2)]
        have : (R : ℝ) = 2 * ((d : ℝ) + 2) := by exact_mod_cast hR
        push_cast; linarith
      exact le_trans h1 (mul_le_mul hMα hLα (by positivity) (by positivity))
    have hexp_bound : 6 * (B : ℝ) ^ α / α ≤ 2 * (t : ℝ) := by
      have h1 : 6 * (B : ℝ) ^ α / α ≤ 6 * (M : ℝ) * (R : ℝ) * ((L : ℝ) + 1) ^ (1 / 2 : ℝ) := by
        have hrew : 6 * (B : ℝ) ^ α / α = 6 * (R : ℝ) * (B : ℝ) ^ α := by
          rw [show α = 1 / (R : ℝ) from rfl]; field_simp
        rw [hrew]
        calc 6 * (R : ℝ) * (B : ℝ) ^ α
            ≤ 6 * (R : ℝ) * ((M : ℝ) * ((L : ℝ) + 1) ^ (1 / 2 : ℝ)) := by gcongr
          _ = 6 * (M : ℝ) * (R : ℝ) * ((L : ℝ) + 1) ^ (1 / 2 : ℝ) := by ring
      have h2 : 6 * (M : ℝ) * (R : ℝ) * ((L : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ 2 * (t : ℝ) := by
        have hsq : (6 * (M : ℝ) * (R : ℝ) * ((L : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ 2 ≤ (2 * (t : ℝ)) ^ 2 := by
          have hrw : (((L : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ 2 = (L : ℝ) + 1 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
          have hLcast : (L : ℝ) = 4 * (R : ℝ) * (t : ℝ) := by exact_mod_cast hL
          calc (6 * (M : ℝ) * (R : ℝ) * ((L : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ 2
              = 36 * (M : ℝ) ^ 2 * (R : ℝ) ^ 2 * (((L : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ 2 := by ring
            _ = 36 * (M : ℝ) ^ 2 * (R : ℝ) ^ 2 * ((L : ℝ) + 1) := by rw [hrw]
            _ = 36 * (M : ℝ) ^ 2 * (R : ℝ) ^ 2 * (4 * (R : ℝ) * (t : ℝ) + 1) := by rw [hLcast]
            _ ≤ 4 * (t : ℝ) ^ 2 := by
                have ht_ge : (36 * (M : ℝ) ^ 2 * (R : ℝ) ^ 3 + 1) ≤ (t : ℝ) := by
                  have : 36 * M ^ 2 * R ^ 3 + 1 ≤ t := by omega
                  exact_mod_cast this
                have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
                have hR23 : (R : ℝ) ^ 2 ≤ (R : ℝ) ^ 3 := by
                  calc (R : ℝ) ^ 2 = (R : ℝ) ^ 2 * 1 := (mul_one _).symm
                    _ ≤ (R : ℝ) ^ 2 * (R : ℝ) := by gcongr
                    _ = (R : ℝ) ^ 3 := by ring
                have hMR : 36 * (M : ℝ) ^ 2 * (R : ℝ) ^ 2 ≤ 36 * (M : ℝ) ^ 2 * (R : ℝ) ^ 3 := by
                  gcongr
                have hA0 : 0 ≤ 36 * (M : ℝ) ^ 2 * (R : ℝ) ^ 3 := by positivity
                set A : ℝ := 36 * (M : ℝ) ^ 2 * (R : ℝ) ^ 3
                have hstep1 : 36 * (M : ℝ) ^ 2 * (R : ℝ) ^ 2 * (4 * (R : ℝ) * (t : ℝ) + 1) =
                    4 * A * (t : ℝ) + 36 * (M : ℝ) ^ 2 * (R : ℝ) ^ 2 := by ring
                rw [hstep1]
                nlinarith
            _ = (2 * (t : ℝ)) ^ 2 := by ring
        nlinarith [sq_nonneg (2 * (t : ℝ) - 6 * (M : ℝ) * (R : ℝ) * ((L : ℝ) + 1) ^ (1 / 2 : ℝ))]
      linarith
    have hScard : (S.card : ℝ) ≤ (2 : ℝ) ^ (L - 2 * t) := by
      have hexp2 : Real.exp (3 * (B : ℝ) ^ α / α) ≤ (2 : ℝ) ^ (2 * (t : ℝ)) := by
        refine le_trans (exp_le_two_rpow (by positivity)) ?_
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        calc 2 * (3 * (B : ℝ) ^ α / α) = 6 * (B : ℝ) ^ α / α := by ring
          _ ≤ 2 * (t : ℝ) := hexp_bound
      have hpow_combine : ((2 ^ L : ℕ) : ℝ) ^ (1 - α) * (2 : ℝ) ^ (2 * (t : ℝ)) =
          (2 : ℝ) ^ (L - 2 * t) := by
        push_cast
        rw [← Real.rpow_natCast (2 : ℝ) L, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_natCast (2 : ℝ) (L - 2 * t)]
        congr 1
        have hLcast : (L : ℝ) = 4 * (R : ℝ) * (t : ℝ) := by exact_mod_cast hL
        have h2t : 2 * t ≤ L := by omega
        rw [Nat.cast_sub h2t]
        push_cast
        rw [hLcast, show α = 1 / (R : ℝ) from rfl]
        field_simp; ring
      calc (S.card : ℝ) ≤ ((2 ^ L : ℕ) : ℝ) ^ (1 - α) * Real.exp (3 * (B : ℝ) ^ α / α) := hsmooth
        _ ≤ ((2 ^ L : ℕ) : ℝ) ^ (1 - α) * (2 : ℝ) ^ (2 * (t : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ (L - 2 * t) := hpow_combine
    have hScard_nat : S.card ≤ 2 ^ (L - 2 * t) := by exact_mod_cast hScard
    have hL1_lt : L + 1 < 2 ^ t := by
      have hsq := sq_lt_two_pow t (by omega)
      have h4R : 4 * R + 1 ≤ t := by omega
      nlinarith
    have hterm1 : S.card * (L + 1) < 2 ^ (L - 1) := by
      have h1 : 2 ^ (L - 2 * t) * 2 ^ t = 2 ^ (L - t) := by
        rw [← pow_add]; congr 1; omega
      have h2 : 2 ^ (L - t) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      calc S.card * (L + 1) ≤ 2 ^ (L - 2 * t) * (L + 1) := Nat.mul_le_mul_right _ hScard_nat
        _ < 2 ^ (L - 2 * t) * 2 ^ t := Nat.mul_lt_mul_of_pos_left hL1_lt (by positivity)
        _ = 2 ^ (L - t) := h1
        _ ≤ 2 ^ (L - 1) := h2
    have hterm2 : (1 + k * (L + 1) + 1) * (L + 1) < 2 ^ (L - 1) := by
      have h1 : 1 + k * (L + 1) + 1 ≤ (k + 2) * (L + 1) := by
        have : 2 ≤ 2 * (L + 1) := by omega
        calc 1 + k * (L + 1) + 1 = k * (L + 1) + 2 := by ring
          _ ≤ k * (L + 1) + 2 * (L + 1) := by omega
          _ = (k + 2) * (L + 1) := by ring
      have h2 : k + 2 < 2 ^ t := by
        have hsq := sq_lt_two_pow t (by omega)
        have hkt : k + 2 ≤ t := by omega
        have htsq : t ≤ t ^ 2 := Nat.le_self_pow (by omega) t
        omega
      have h3 : (k + 2) * (L + 1) * (L + 1) < 2 ^ t * 2 ^ t * 2 ^ t := by
        have h12 : (k + 2) * (L + 1) < 2 ^ t * 2 ^ t :=
          Nat.mul_lt_mul_of_lt_of_lt h2 hL1_lt
        exact Nat.mul_lt_mul_of_lt_of_lt h12 hL1_lt
      have h4 : 2 ^ t * 2 ^ t * 2 ^ t = 2 ^ (3 * t) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have h5 : 2 ^ (3 * t) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      calc (1 + k * (L + 1) + 1) * (L + 1)
          ≤ (k + 2) * (L + 1) * (L + 1) := Nat.mul_le_mul_right _ h1
        _ < 2 ^ t * 2 ^ t * 2 ^ t := h3
        _ = 2 ^ (3 * t) := h4
        _ ≤ 2 ^ (L - 1) := h5
    have hhalf : 2 ^ (L - 1) + 2 ^ (L - 1) = 2 ^ L := by
      have : L = (L - 1) + 1 := by omega
      conv_rhs => rw [this, pow_succ]
      ring
    calc (S.card + (1 + k * (L + 1)) + 1) * (L + 1)
        = S.card * (L + 1) + (1 + k * (L + 1) + 1) * (L + 1) := by ring
      _ < 2 ^ (L - 1) + 2 ^ (L - 1) := Nat.add_lt_add hterm1 hterm2
      _ = 2 ^ L := hhalf

end A377027R2H1R1H2

theorem OMA.solution : OMA.R_oeis_a377027_R2_H1_R1.H2 := by
  intro d C k
  let R := 2 * (d + 2)
  let M := C + k + 2
  let t := 36 * M ^ 2 * R ^ 3 + 4 * R + k + 10
  let L := 4 * R * t
  exact ⟨2 ^ L, A377027R2H1R1H2.main_aux d C k R M t L rfl rfl rfl rfl⟩
