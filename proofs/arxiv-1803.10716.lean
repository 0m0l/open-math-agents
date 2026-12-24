import OMAStatements.S_arxiv_1803_10716
import Mathlib

namespace OMA.P_arxiv_1803_10716

open Polynomial BigOperators Finset
open OMA.S_arxiv_1803_10716

/-- Elementary Bernoulli-type lower bound `(x + t)^m ≥ x^m + m * t * x^(m - 1)` for `x, t ≥ 0`. -/
private lemma pow_add_ge_lin (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    ∀ m : ℕ, 1 ≤ m → x ^ m + (m : ℝ) * t * x ^ (m - 1) ≤ (x + t) ^ m
  | 0, hm => absurd hm (by omega)
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := pow_add_ge_lin x t hx ht (m + 1) (by omega)
    have hxm : 0 ≤ x ^ (m + 1) := pow_nonneg hx _
    have hstep : (x + t) ^ (m + 2) = (x + t) ^ (m + 1) * (x + t) := pow_succ _ _
    rw [hstep]
    have h1 : (x ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * t * x ^ m) * (x + t) ≤
        (x + t) ^ (m + 1) * (x + t) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have h2 : 0 ≤ ((m + 1 : ℕ) : ℝ) * t ^ 2 * x ^ m := by positivity
    push_cast at h1 h2 ⊢
    have hm1 : (m + 1 : ℕ) - 1 = m := by omega
    calc x ^ (m + 2) + ((m : ℝ) + 2) * t * x ^ (m + 1)
        = (x ^ (m + 1) + ((m : ℝ) + 1) * t * x ^ m) * (x + t) -
            ((m : ℝ) + 1) * t ^ 2 * x ^ m := by ring
      _ ≤ (x ^ (m + 1) + ((m : ℝ) + 1) * t * x ^ m) * (x + t) := by linarith
      _ ≤ (x + t) ^ (m + 1) * (x + t) := h1

/-- Upper bound `∑_{p=1}^k 1/p ≤ 1 + log k` for `k ≥ 1`. -/
private lemma harmonic_le_one_add_log :
    ∀ k : ℕ, 1 ≤ k → ∑ p ∈ Icc 1 k, (p : ℝ)⁻¹ ≤ 1 + Real.log (k : ℝ)
  | 0, hk => absurd hk (by omega)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := harmonic_le_one_add_log (k + 1) (by omega)
    have hsplit : ∑ p ∈ Icc 1 (k + 2), (p : ℝ)⁻¹ =
        (∑ p ∈ Icc 1 (k + 1), (p : ℝ)⁻¹) + ((k + 2 : ℕ) : ℝ)⁻¹ := by
      have : Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) := by
        ext p; simp only [mem_Icc, mem_insert]; omega
      rw [this, sum_insert (by simp)]; ring
    have hpos1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hpos2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    have hlog : ((k + 2 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
      rw [Real.log_div hpos1.ne' hpos2.ne'] at h
      have heq : ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = -(((k + 2 : ℕ) : ℝ)⁻¹) := by
        field_simp; push_cast; ring
      linarith
    rw [hsplit]; linarith

/-- Lower bound `log (k + 1) ≤ ∑_{p=1}^k 1/p` for `k ≥ 1`. -/
private lemma log_succ_le_harmonic :
    ∀ k : ℕ, 1 ≤ k → Real.log ((k + 1 : ℕ) : ℝ) ≤ ∑ p ∈ Icc 1 k, (p : ℝ)⁻¹
  | 0, hk => absurd hk (by omega)
  | 1, _ => by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢; linarith
  | k + 2, _ => by
    have ih := log_succ_le_harmonic (k + 1) (by omega)
    have hsplit : ∑ p ∈ Icc 1 (k + 2), (p : ℝ)⁻¹ =
        (∑ p ∈ Icc 1 (k + 1), (p : ℝ)⁻¹) + ((k + 2 : ℕ) : ℝ)⁻¹ := by
      have : Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) := by
        ext p; simp only [mem_Icc, mem_insert]; omega
      rw [this, sum_insert (by simp)]; ring
    have hpos2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    have hpos3 : (0 : ℝ) < (k + 3 : ℕ) := by positivity
    have hlog : Real.log ((k + 3 : ℕ) : ℝ) - Real.log ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ)⁻¹ := by
      have h := Real.log_le_sub_one_of_pos (div_pos hpos3 hpos2)
      rw [Real.log_div hpos3.ne' hpos2.ne'] at h
      have heq : ((k + 3 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) - 1 = ((k + 2 : ℕ) : ℝ)⁻¹ := by
        field_simp; push_cast; ring
      linarith
    rw [hsplit]
    have heq : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by norm_cast
    rw [heq] at ih
    linarith

/-- Uniform bound `∑_{p=1}^k 1/p^2 ≤ 2 - 1/k` for `k ≥ 1`. -/
private lemma inv_sq_sum_le_sub :
    ∀ k : ℕ, 1 ≤ k → ∑ p ∈ Icc 1 k, (p : ℝ)⁻¹ ^ 2 ≤ 2 - (k : ℝ)⁻¹
  | 0, hk => absurd hk (by omega)
  | 1, _ => by norm_num
  | k + 2, _ => by
    have ih := inv_sq_sum_le_sub (k + 1) (by omega)
    have hsplit : ∑ p ∈ Icc 1 (k + 2), (p : ℝ)⁻¹ ^ 2 =
        (∑ p ∈ Icc 1 (k + 1), (p : ℝ)⁻¹ ^ 2) + ((k + 2 : ℕ) : ℝ)⁻¹ ^ 2 := by
      have : Icc 1 (k + 2) = insert (k + 2) (Icc 1 (k + 1)) := by
        ext p; simp only [mem_Icc, mem_insert]; omega
      rw [this, sum_insert (by simp)]; ring
    have hpos1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hpos2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    have htele : ((k + 2 : ℕ) : ℝ)⁻¹ ^ 2 ≤ ((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹ := by
      have hdiff : ((k + 1 : ℕ) : ℝ)⁻¹ - ((k + 2 : ℕ) : ℝ)⁻¹ =
          (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ))⁻¹ := by
        field_simp; push_cast; ring
      rw [hdiff, sq, ← mul_inv]
      refine inv_anti₀ (by positivity) ?_
      push_cast; nlinarith
    rw [hsplit]; linarith

private lemma inv_sq_sum_Icc_le (a k : ℕ) (ha : 1 ≤ a) :
    ∑ p ∈ Icc a k, (p : ℝ)⁻¹ ^ 2 ≤ 2 := by
  by_cases h : k < a
  · simp [Icc_eq_empty_of_lt h]
  · have hsub : Icc a k ⊆ Icc 1 k := Icc_subset_Icc ha le_rfl
    have h1 := sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => sq_nonneg ((p : ℝ)⁻¹))
    have h2 := inv_sq_sum_le_sub k (by omega)
    have h3 : 0 ≤ (k : ℝ)⁻¹ := by positivity
    linarith

/-- Coefficient of `segreTerm s n p`. -/
private lemma segreTerm_coeff {A : Type*} [CommRing A] [Algebra ℝ A]
    (s : ℕ → A) (n p r : ℕ) :
    (segreTerm s n p).coeff r = if r ≤ n then (p : ℝ)⁻¹ ^ r • s r else 0 := by
  unfold segreTerm
  rw [finsetSum_coeff]
  by_cases hr : r ≤ n
  · rw [if_pos hr, sum_eq_single r]
    · simp [coeff_C_mul, coeff_X_pow]
    · intro q _ hq
      simp [coeff_C_mul, coeff_X_pow, hq.symm]
    · intro hmem; exact absurd (mem_range.mpr (Nat.lt_succ_of_le hr)) hmem
  · rw [if_neg hr]
    apply sum_eq_zero
    intro q hq
    have hne : r ≠ q := by have := mem_range.mp hq; omega
    simp [coeff_C_mul, coeff_X_pow, hne]

/-- Coefficient of `P * segreTerm s n p` for `d ≤ n`. -/
private lemma coeff_mul_segreTerm {A : Type*} [CommRing A] [Algebra ℝ A]
    (P : Polynomial A) (s : ℕ → A) (n p d : ℕ) (hd : d ≤ n) :
    (P * segreTerm s n p).coeff d =
      ∑ r ∈ range (d + 1), (p : ℝ)⁻¹ ^ r • s r * P.coeff (d - r) := by
  rw [mul_comm, coeff_mul]
  rw [show Finset.HasAntidiagonal.antidiagonal d = (range (d + 1)).image (fun r => (r, d - r)) by
    ext ⟨a, b⟩
    simp only [HasAntidiagonal.mem_antidiagonal, mem_image, mem_range, Prod.mk.injEq]
    constructor
    · intro h; exact ⟨a, by omega, rfl, by omega⟩
    · rintro ⟨r, hr, rfl, rfl⟩; omega]
  rw [sum_image (by intro r₁ _ r₂ _ h; exact (Prod.mk.inj h).1)]
  refine sum_congr rfl fun r hr => ?_
  have hrn : r ≤ n := by have := mem_range.mp hr; omega
  rw [segreTerm_coeff, if_pos hrn]

/-- Coefficient of `∏_{p=a}^k segreTerm sInf n p` for `d = 0`. -/
private lemma prod_segreTerm_coeff_zero {A : Type*} [CommRing A] [Algebra ℝ A]
    (S : ℕ → ℕ → A) (hS0 : ∀ p, S p 0 = 1) (n a k : ℕ) :
    (∏ p ∈ Icc a k, segreTerm (S p) n p).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, eval_prod]
  apply prod_eq_one
  intro p _
  rw [← coeff_zero_eq_eval_zero, segreTerm_coeff, if_pos (Nat.zero_le n)]
  simp [hS0 p]

/-- Growth bound for coefficients of `∏_{p=a}^k segreTerm (fun _ => sInf) n p`. -/
private lemma norm_prod_segreTerm_coeff_le {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (sInf : ℕ → A) (h0 : sInf 0 = 1) (n a : ℕ) (ha : 1 ≤ a) :
    let C1 : ℝ := max 1 ‖(1 : A)‖
    let M : ℝ := (range (n + 1)).sup' ⟨0, mem_range.mpr (Nat.zero_lt_succ n)⟩ (fun r => ‖sInf r‖)
    let M' : ℝ := max 1 M
    ∀ k d : ℕ, d ≤ n →
      ‖(∏ p ∈ Icc a k, segreTerm sInf n p).coeff d‖ ≤
        C1 * (M' * (1 + ∑ p ∈ Icc a k, (p : ℝ)⁻¹)) ^ d := by
  intro C1 M M'
  have hC1_ge1 : 1 ≤ C1 := le_max_left _ _
  have hC1_one : ‖(1 : A)‖ ≤ C1 := le_max_right _ _
  have hM'_ge1 : 1 ≤ M' := le_max_left _ _
  have hM_le : ∀ r ≤ n, ‖sInf r‖ ≤ M' := fun r hr =>
    le_trans (le_sup' (fun r => ‖sInf r‖) (mem_range.mpr (Nat.lt_succ_of_le hr))) (le_max_right _ _)
  intro k
  induction k with
  | zero =>
    intro d hd
    have hempty : Icc a 0 = ∅ := Icc_eq_empty_of_lt (by omega)
    rw [hempty, prod_empty, sum_empty, add_zero, mul_one]
    by_cases hd0 : d = 0
    · subst hd0; simpa using hC1_one
    · rw [coeff_one, if_neg hd0, norm_zero]
      positivity
  | succ k ih =>
    intro d hd
    by_cases hk : k + 1 < a
    · have hempty : Icc a (k + 1) = ∅ := Icc_eq_empty_of_lt hk
      rw [hempty, prod_empty, sum_empty, add_zero, mul_one]
      by_cases hd0 : d = 0
      · subst hd0; simpa using hC1_one
      · rw [coeff_one, if_neg hd0, norm_zero]; positivity
    · have hmem : k + 1 ∉ Icc a k := by simp
      have hins : Icc a (k + 1) = insert (k + 1) (Icc a k) := by
        ext p; simp only [mem_Icc, mem_insert]; omega
      rw [hins, prod_insert hmem, sum_insert hmem, mul_comm, coeff_mul_segreTerm _ _ _ _ _ hd]
      set H : ℝ := ∑ p ∈ Icc a k, (p : ℝ)⁻¹
      set t : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
      have hH_nn : 0 ≤ H := sum_nonneg fun p _ => by positivity
      have ht_nn : 0 ≤ t := by positivity
      have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.succ_pos k))
      have hsplit : ∑ r ∈ range (d + 1), t ^ r • sInf r *
            (∏ p ∈ Icc a k, segreTerm sInf n p).coeff (d - r) =
          (∏ p ∈ Icc a k, segreTerm sInf n p).coeff d +
          ∑ r ∈ Icc 1 d, t ^ r • sInf r *
            (∏ p ∈ Icc a k, segreTerm sInf n p).coeff (d - r) := by
        have hrng : range (d + 1) = insert 0 (Icc 1 d) := by
          ext r; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hrng, sum_insert (by simp)]
        simp [h0]
      rw [hsplit]
      by_cases hd0 : d = 0
      · subst hd0
        simp only [Icc_eq_empty_of_lt (show 0 < 1 by omega), sum_empty, add_zero, pow_zero, mul_one]
        rw [prod_segreTerm_coeff_zero (fun _ => sInf) (fun _ => h0)]
        exact hC1_one
      · have hd1 : 1 ≤ d := by omega
        have hstep1 : ‖(∏ p ∈ Icc a k, segreTerm sInf n p).coeff d +
              ∑ r ∈ Icc 1 d, t ^ r • sInf r *
                (∏ p ∈ Icc a k, segreTerm sInf n p).coeff (d - r)‖ ≤
            C1 * (M' * (1 + H)) ^ d +
            ∑ r ∈ Icc 1 d, M' * t * (C1 * (M' * (1 + H)) ^ (d - 1)) := by
          refine le_trans (norm_add_le _ _) (add_le_add (ih d hd) ?_)
          refine le_trans (norm_sum_le _ _) (sum_le_sum fun r hr => ?_)
          have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
          have hrd : r ≤ d := (mem_Icc.mp hr).2
          have htr : t ^ r ≤ t := by
            calc t ^ r ≤ t ^ 1 := pow_le_pow_of_le_one ht_nn ht_le1 hr1
              _ = t := pow_one t
          have hpow : (M' * (1 + H)) ^ (d - r) ≤ (M' * (1 + H)) ^ (d - 1) := by
            refine pow_le_pow_right₀ ?_ (by omega)
            nlinarith
          have hnorm_s : ‖sInf r‖ ≤ M' := hM_le r (by omega)
          have hih_r := ih (d - r) (by omega)
          calc ‖t ^ r • sInf r * (∏ p ∈ Icc a k, segreTerm sInf n p).coeff (d - r)‖
              ≤ ‖t ^ r • sInf r‖ * ‖(∏ p ∈ Icc a k, segreTerm sInf n p).coeff (d - r)‖ :=
                norm_mul_le _ _
            _ = t ^ r * ‖sInf r‖ * ‖(∏ p ∈ Icc a k, segreTerm sInf n p).coeff (d - r)‖ := by
                rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht_nn _)]
            _ ≤ t * M' * (C1 * (M' * (1 + H)) ^ (d - 1)) := by
                refine mul_le_mul (mul_le_mul htr hnorm_s (norm_nonneg _) ht_nn) ?_
                  (norm_nonneg _) (by positivity)
                exact le_trans hih_r (mul_le_mul_of_nonneg_left hpow (by positivity))
            _ = M' * t * (C1 * (M' * (1 + H)) ^ (d - 1)) := by ring
        rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hstep1
        have hbern := pow_add_ge_lin (M' * (1 + H)) (M' * t) (by positivity) (by positivity) d hd1
        have hrew : M' * (1 + (t + H)) = M' * (1 + H) + M' * t := by ring
        rw [hrew]
        calc _ ≤ C1 * ((M' * (1 + H)) ^ d + (d : ℝ) * (M' * t) * (M' * (1 + H)) ^ (d - 1)) := by
                linarith
          _ ≤ C1 * (M' * (1 + H) + M' * t) ^ d := mul_le_mul_of_nonneg_left hbern (by positivity)

/-- Linear part `∏_{p=a}^k (1 + p^{-1} • a_1 * X)`. -/
private noncomputable def linProd {A : Type*} [CommRing A] [Algebra ℝ A]
    (a1 : A) (i k : ℕ) : Polynomial A :=
  ∏ p ∈ Icc (i + 1) k, (1 + Polynomial.C ((p : ℝ)⁻¹ • a1) * Polynomial.X)

private lemma linProd_coeff_zero {A : Type*} [CommRing A] [Algebra ℝ A]
    (a1 : A) (i k : ℕ) : (linProd a1 i k).coeff 0 = 1 := by
  unfold linProd
  rw [coeff_zero_eq_eval_zero, eval_prod]
  apply prod_eq_one; intro p _; simp

private lemma linProd_coeff_one {A : Type*} [CommRing A] [Algebra ℝ A]
    (a1 : A) (i k : ℕ) :
    (linProd a1 i k).coeff 1 = (∑ p ∈ Icc (i + 1) k, (p : ℝ)⁻¹) • a1 := by
  induction k with
  | zero =>
    unfold linProd
    have : Icc (i + 1) 0 = ∅ := Icc_eq_empty_of_lt (by omega)
    simp [this, coeff_one]
  | succ k ih =>
    by_cases hk : k + 1 < i + 1
    · unfold linProd
      have : Icc (i + 1) (k + 1) = ∅ := Icc_eq_empty_of_lt hk
      simp [this, coeff_one]
    · have hmem : k + 1 ∉ Icc (i + 1) k := by simp
      have hins : Icc (i + 1) (k + 1) = insert (k + 1) (Icc (i + 1) k) := by
        ext p; simp only [mem_Icc, mem_insert]; omega
      unfold linProd at ih ⊢
      rw [hins, prod_insert hmem, sum_insert hmem, add_mul, one_mul, coeff_add, ih,
        mul_assoc, coeff_C_mul, coeff_X_mul]
      have h0p : (∏ x ∈ Icc (i + 1) k, (1 + C ((x : ℝ)⁻¹ • a1) * X)).coeff 0 = 1 :=
        linProd_coeff_zero a1 i k
      rw [h0p, mul_one, add_smul, add_comm]

/-- Error bound comparing `coeff d (linProd a1 i k)` with `(H^d / d!) • a1^d`. -/
private lemma linProd_coeff_approx {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (a1 : A) (i : ℕ) :
    ∀ d : ℕ, ∃ K : ℝ, 0 ≤ K ∧ (d = 1 → K = 0) ∧ ∀ k : ℕ,
      ‖(linProd a1 i k).coeff d -
          ((∑ p ∈ Icc (i + 1) k, (p : ℝ)⁻¹) ^ d / (Nat.factorial d : ℝ)) • a1 ^ d‖ ≤
        K * (∑ p ∈ Icc (i + 1) k, (p : ℝ)⁻¹ ^ 2) *
          (1 + ∑ p ∈ Icc (i + 1) k, (p : ℝ)⁻¹) ^ (d - 2)
  | 0 => ⟨0, le_rfl, fun h => absurd h (by omega), fun k => by simp [linProd_coeff_zero]⟩
  | 1 => ⟨0, le_rfl, fun _ => rfl, fun k => by simp [linProd_coeff_one]⟩
  | d + 2 => by
    obtain ⟨Kprev, hKprev_nn, hKprev_one, hprev⟩ := linProd_coeff_approx a1 i (d + 1)
    let K : ℝ := max (‖a1‖ * Kprev) ((2 : ℝ) ^ (d + 2) * max 1 ‖a1 ^ (d + 2)‖)
    refine ⟨K, by positivity, fun h => absurd h (by omega), ?_⟩
    intro k
    induction k with
    | zero =>
      have hempty : Icc (i + 1) 0 = ∅ := Icc_eq_empty_of_lt (by omega)
      unfold linProd
      simp [hempty, coeff_one]
    | succ k ih =>
      by_cases hk : k + 1 < i + 1
      · have hempty : Icc (i + 1) (k + 1) = ∅ := Icc_eq_empty_of_lt hk
        unfold linProd
        simp [hempty, coeff_one]
      · have hmem : k + 1 ∉ Icc (i + 1) k := by simp
        have hins : Icc (i + 1) (k + 1) = insert (k + 1) (Icc (i + 1) k) := by
          ext p; simp only [mem_Icc, mem_insert]; omega
        set H : ℝ := ∑ p ∈ Icc (i + 1) k, (p : ℝ)⁻¹
        set Q : ℝ := ∑ p ∈ Icc (i + 1) k, (p : ℝ)⁻¹ ^ 2
        set t : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
        have hH_nn : 0 ≤ H := sum_nonneg fun p _ => by positivity
        have hQ_nn : 0 ≤ Q := sum_nonneg fun p _ => by positivity
        have ht_nn : 0 ≤ t := by positivity
        have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.succ_pos k))
        have hprod_step : (linProd a1 i (k + 1)).coeff (d + 2) =
            (linProd a1 i k).coeff (d + 2) +
            t • a1 * (linProd a1 i k).coeff (d + 1) := by
          unfold linProd
          rw [hins, prod_insert hmem, add_mul, one_mul, coeff_add, mul_assoc,
            coeff_C_mul, coeff_X_mul]
        have hsum_H : ∑ p ∈ Icc (i + 1) (k + 1), (p : ℝ)⁻¹ = H + t := by
          rw [hins, sum_insert hmem]; ring
        have hsum_Q : ∑ p ∈ Icc (i + 1) (k + 1), (p : ℝ)⁻¹ ^ 2 = Q + t ^ 2 := by
          rw [hins, sum_insert hmem]; ring
        -- Expand (H + t)^(d+2) / (d+2)!
        have hbinom : (H + t) ^ (d + 2) / (Nat.factorial (d + 2) : ℝ) =
            H ^ (d + 2) / (Nat.factorial (d + 2) : ℝ) +
            t * (H ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) +
            ∑ r ∈ Icc 2 (d + 2),
              ((Nat.choose (d + 2) r : ℝ) / (Nat.factorial (d + 2) : ℝ)) *
                t ^ r * H ^ (d + 2 - r) := by
          rw [add_comm H t, add_pow, sum_div]
          have hrng : range (d + 3) = insert 0 (insert 1 (Icc 2 (d + 2))) := by
            ext r; simp only [mem_range, mem_insert, mem_Icc]; omega
          rw [hrng, sum_insert (by simp), sum_insert (by simp)]
          have hfact : (Nat.factorial (d + 2) : ℝ) =
              ((d + 2 : ℕ) : ℝ) * (Nat.factorial (d + 1) : ℝ) := by
            exact_mod_cast Nat.factorial_succ (d + 1)
          have hch1 : (Nat.choose (d + 2) 1 : ℝ) = ((d + 2 : ℕ) : ℝ) := by
            simp [Nat.choose_one_right]
          have hpos_f : (Nat.factorial (d + 1) : ℝ) ≠ 0 := by positivity
          have hpos_d : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          have ht0 : t ^ 0 * H ^ (d + 2 - 0) * (Nat.choose (d + 2) 0 : ℝ) /
              (Nat.factorial (d + 2) : ℝ) = H ^ (d + 2) / (Nat.factorial (d + 2) : ℝ) := by
            simp
          have ht1 : t ^ 1 * H ^ (d + 2 - 1) * (Nat.choose (d + 2) 1 : ℝ) /
              (Nat.factorial (d + 2) : ℝ) = t * (H ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) := by
            rw [hfact, hch1, pow_one, show d + 2 - 1 = d + 1 by omega]; field_simp
          rw [ht0, ht1, add_assoc]
          congr 1; congr 1
          refine sum_congr rfl fun r _ => by ring
        set remR : ℝ := ∑ r ∈ Icc 2 (d + 2),
          ((Nat.choose (d + 2) r : ℝ) / (Nat.factorial (d + 2) : ℝ)) *
            t ^ r * H ^ (d + 2 - r)
        have hrem_nn : 0 ≤ remR := sum_nonneg fun r _ => by positivity
        have hrem_le : remR ≤ (2 : ℝ) ^ (d + 2) * t ^ 2 * (1 + H) ^ d := by
          calc remR ≤ ∑ r ∈ Icc 2 (d + 2),
                (Nat.choose (d + 2) r : ℝ) * (t ^ 2 * (1 + H) ^ d) := by
                refine sum_le_sum fun r hr => ?_
                have hr2 : 2 ≤ r := (mem_Icc.mp hr).1
                have hrd : r ≤ d + 2 := (mem_Icc.mp hr).2
                have hf1 : (Nat.choose (d + 2) r : ℝ) / (Nat.factorial (d + 2) : ℝ) ≤
                    (Nat.choose (d + 2) r : ℝ) :=
                  div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos (d + 2))
                have htr : t ^ r ≤ t ^ 2 := pow_le_pow_of_le_one ht_nn ht_le1 hr2
                have hHr : H ^ (d + 2 - r) ≤ (1 + H) ^ d := by
                  calc H ^ (d + 2 - r) ≤ (1 + H) ^ (d + 2 - r) :=
                        pow_le_pow_left₀ hH_nn (by linarith) _
                    _ ≤ (1 + H) ^ d := pow_le_pow_right₀ (by linarith) (by omega)
                calc ((Nat.choose (d + 2) r : ℝ) / (Nat.factorial (d + 2) : ℝ)) *
                        t ^ r * H ^ (d + 2 - r)
                    ≤ (Nat.choose (d + 2) r : ℝ) * t ^ 2 * (1 + H) ^ d := by
                      refine mul_le_mul (mul_le_mul hf1 htr (pow_nonneg ht_nn _) (by positivity))
                        hHr (pow_nonneg hH_nn _) (by positivity)
                  _ = (Nat.choose (d + 2) r : ℝ) * (t ^ 2 * (1 + H) ^ d) := by ring
            _ = (∑ r ∈ Icc 2 (d + 2), (Nat.choose (d + 2) r : ℝ)) * (t ^ 2 * (1 + H) ^ d) := by
                rw [sum_mul]
            _ ≤ (∑ r ∈ range (d + 3), (Nat.choose (d + 2) r : ℝ)) * (t ^ 2 * (1 + H) ^ d) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact sum_le_sum_of_subset_of_nonneg
                  (fun r hr => mem_range.mpr (by have := (mem_Icc.mp hr).2; omega))
                  (fun r _ _ => by positivity)
            _ = (2 : ℝ) ^ (d + 2) * t ^ 2 * (1 + H) ^ d := by
                have h2 : ∑ r ∈ range (d + 3), (Nat.choose (d + 2) r : ℝ) = (2 : ℝ) ^ (d + 2) := by
                  exact_mod_cast Nat.sum_range_choose (d + 2)
                rw [h2]; ring
        have hdecomp : (linProd a1 i (k + 1)).coeff (d + 2) -
              ((H + t) ^ (d + 2) / (Nat.factorial (d + 2) : ℝ)) • a1 ^ (d + 2) =
            ((linProd a1 i k).coeff (d + 2) -
              (H ^ (d + 2) / (Nat.factorial (d + 2) : ℝ)) • a1 ^ (d + 2)) +
            t • a1 * ((linProd a1 i k).coeff (d + 1) -
              (H ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) • a1 ^ (d + 1)) -
            remR • a1 ^ (d + 2) := by
          have hterm_eq : t • a1 * ((H ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) • a1 ^ (d + 1)) =
              (t * (H ^ (d + 1) / (Nat.factorial (d + 1) : ℝ))) • a1 ^ (d + 2) := by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_succ']
          rw [hprod_step, hbinom, add_smul, add_smul, mul_sub, hterm_eq]
          abel
        rw [hsum_H, hsum_Q, hdecomp]
        have htri : ‖((linProd a1 i k).coeff (d + 2) -
                (H ^ (d + 2) / (Nat.factorial (d + 2) : ℝ)) • a1 ^ (d + 2)) +
              t • a1 * ((linProd a1 i k).coeff (d + 1) -
                (H ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) • a1 ^ (d + 1)) -
              remR • a1 ^ (d + 2)‖ ≤
            ‖(linProd a1 i k).coeff (d + 2) -
                (H ^ (d + 2) / (Nat.factorial (d + 2) : ℝ)) • a1 ^ (d + 2)‖ +
            t * ‖a1‖ * ‖(linProd a1 i k).coeff (d + 1) -
                (H ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) • a1 ^ (d + 1)‖ +
            remR * ‖a1 ^ (d + 2)‖ := by
          refine le_trans (norm_sub_le _ _) (add_le_add ?_ ?_)
          · refine le_trans (norm_add_le _ _) (add_le_add le_rfl ?_)
            calc ‖t • a1 * _‖ ≤ ‖t • a1‖ * ‖_‖ := norm_mul_le _ _
              _ = t * ‖a1‖ * ‖_‖ := by rw [norm_smul, Real.norm_of_nonneg ht_nn]
          · rw [norm_smul, Real.norm_of_nonneg hrem_nn]
        have hterm2 := hprev k
        have hd_sub : d + 1 - 2 = d - 1 := by omega
        change ‖(linProd a1 i k).coeff (d + 1) - (H ^ (d + 1) / (Nat.factorial (d + 1) : ℝ)) • a1 ^ (d + 1)‖ ≤ Kprev * Q * (1 + H) ^ (d + 1 - 2) at hterm2
        rw [hd_sub] at hterm2
        change ‖(linProd a1 i k).coeff (d + 2) - (H ^ (d + 2) / (Nat.factorial (d + 2) : ℝ)) • a1 ^ (d + 2)‖ ≤ K * Q * (1 + H) ^ d at ih
        have hmid : t * ‖a1‖ * (Kprev * Q * (1 + H) ^ (d - 1)) ≤
            K * Q * (d * t * (1 + H) ^ (d - 1)) := by
          have hK1 : ‖a1‖ * Kprev ≤ K := le_max_left _ _
          by_cases hd0 : d = 0
          · subst hd0
            rw [hKprev_one rfl]; simp
          · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.pos_of_ne_zero hd0)
            calc t * ‖a1‖ * (Kprev * Q * (1 + H) ^ (d - 1))
                = (‖a1‖ * Kprev) * (Q * t * (1 + H) ^ (d - 1)) := by ring
              _ ≤ K * (Q * (d * t * (1 + H) ^ (d - 1))) := by
                  refine mul_le_mul hK1 ?_ (by positivity) (by positivity)
                  calc Q * t * (1 + H) ^ (d - 1)
                      = 1 * (Q * t * (1 + H) ^ (d - 1)) := by ring
                    _ ≤ (d : ℝ) * (Q * t * (1 + H) ^ (d - 1)) :=
                        mul_le_mul_of_nonneg_right hd1 (by positivity)
                    _ = Q * ((d : ℝ) * t * (1 + H) ^ (d - 1)) := by ring
              _ = K * Q * ((d : ℝ) * t * (1 + H) ^ (d - 1)) := by ring
        have hterm3 : remR * ‖a1 ^ (d + 2)‖ ≤ K * t ^ 2 * (1 + (H + t)) ^ d := by
          have hK2 : (2 : ℝ) ^ (d + 2) * max 1 ‖a1 ^ (d + 2)‖ ≤ K := le_max_right _ _
          have hna : ‖a1 ^ (d + 2)‖ ≤ max 1 ‖a1 ^ (d + 2)‖ := le_max_right _ _
          have hHp : (1 + H) ^ d ≤ (1 + (H + t)) ^ d :=
            pow_le_pow_left₀ (by linarith) (by linarith) d
          calc remR * ‖a1 ^ (d + 2)‖
              ≤ ((2 : ℝ) ^ (d + 2) * t ^ 2 * (1 + H) ^ d) * max 1 ‖a1 ^ (d + 2)‖ :=
                mul_le_mul hrem_le hna (norm_nonneg _) (by positivity)
            _ = ((2 : ℝ) ^ (d + 2) * max 1 ‖a1 ^ (d + 2)‖) * (t ^ 2 * (1 + H) ^ d) := by ring
            _ ≤ K * (t ^ 2 * (1 + (H + t)) ^ d) :=
                mul_le_mul hK2 (mul_le_mul_of_nonneg_left hHp (sq_nonneg t))
                  (by positivity) (by positivity)
            _ = K * t ^ 2 * (1 + (H + t)) ^ d := by ring
        have hcomb12 : K * Q * (1 + H) ^ d + K * Q * ((d : ℝ) * t * (1 + H) ^ (d - 1)) ≤
            K * Q * (1 + (H + t)) ^ d := by
          by_cases hd0 : d = 0
          · subst hd0; simp
          · have hb := pow_add_ge_lin (1 + H) t (by linarith) ht_nn d (by omega)
            rw [show (1 + H) + t = 1 + (H + t) by ring] at hb
            calc K * Q * (1 + H) ^ d + K * Q * ((d : ℝ) * t * (1 + H) ^ (d - 1))
                = K * Q * ((1 + H) ^ d + (d : ℝ) * t * (1 + H) ^ (d - 1)) := by ring
              _ ≤ K * Q * (1 + (H + t)) ^ d := mul_le_mul_of_nonneg_left hb (by positivity)
        calc _ ≤ K * Q * (1 + H) ^ d +
                t * ‖a1‖ * (Kprev * Q * (1 + H) ^ (d - 1)) +
                remR * ‖a1 ^ (d + 2)‖ := by
                linarith [htri, ih, mul_le_mul_of_nonneg_left hterm2 (by positivity : 0 ≤ t * ‖a1‖)]
          _ ≤ K * Q * (1 + H) ^ d +
                K * Q * ((d : ℝ) * t * (1 + H) ^ (d - 1)) +
                K * t ^ 2 * (1 + (H + t)) ^ d := by linarith [hmid, hterm3]
          _ ≤ K * Q * (1 + (H + t)) ^ d + K * t ^ 2 * (1 + (H + t)) ^ d := by linarith [hcomb12]
          _ = K * (Q + t ^ 2) * (1 + (H + t)) ^ d := by ring

/-- Difference bound comparing `coeff d (∏_{p=i+1}^k segreTerm sInf n p)` with
`coeff d (linProd (sInf 1) i k)`. -/
private lemma segre_sub_linProd_bound {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]
    (sInf : ℕ → A) (h0 : sInf 0 = 1) (n i : ℕ) :
    ∀ d : ℕ, d ≤ n → ∃ L : ℝ, 0 ≤ L ∧ (d = 1 → L = 0) ∧ ∀ k : ℕ,
      ‖(∏ p ∈ Icc (i + 1) k, segreTerm sInf n p).coeff d -
          (linProd (sInf 1) i k).coeff d‖ ≤
        L * (∑ p ∈ Icc (i + 1) k, (p : ℝ)⁻¹ ^ 2) *
          (1 + ∑ p ∈ Icc (i + 1) k, (p : ℝ)⁻¹) ^ (d - 2)
  | 0, _ => ⟨0, le_rfl, fun h => absurd h (by omega), fun k => by
      simp [prod_segreTerm_coeff_zero (fun _ => sInf) (fun _ => h0), linProd_coeff_zero]⟩
  | 1, hd => ⟨0, le_rfl, fun _ => rfl, fun k => by
      have heq : (∏ p ∈ Icc (i + 1) k, segreTerm sInf n p).coeff 1 =
          (∑ p ∈ Icc (i + 1) k, (p : ℝ)⁻¹) • sInf 1 := by
        induction k with
        | zero =>
          have : Icc (i + 1) 0 = ∅ := Icc_eq_empty_of_lt (by omega)
          simp [this, coeff_one]
        | succ k ih =>
          by_cases hk : k + 1 < i + 1
          · have : Icc (i + 1) (k + 1) = ∅ := Icc_eq_empty_of_lt hk
            simp [this, coeff_one]
          · have hmem : k + 1 ∉ Icc (i + 1) k := by simp
            have hins : Icc (i + 1) (k + 1) = insert (k + 1) (Icc (i + 1) k) := by
              ext p; simp only [mem_Icc, mem_insert]; omega
            rw [hins, prod_insert hmem, sum_insert hmem, mul_comm,
              coeff_mul_segreTerm _ _ _ _ _ hd, sum_range_succ, sum_range_one]
            simp only [Nat.sub_zero, Nat.sub_self, pow_zero, one_smul, pow_one, h0, one_mul,
              prod_segreTerm_coeff_zero (fun _ => sInf) (fun _ => h0), mul_one, ih,
              add_smul, add_comm]
      simp [heq, linProd_coeff_one]⟩
  | d + 2, hd => by
    obtain ⟨Lprev, hLprev_nn, hLprev_one, hprev⟩ := segre_sub_linProd_bound sInf h0 n i (d + 1) (by omega)
    let C1 : ℝ := max 1 ‖(1 : A)‖
    let M : ℝ := (range (n + 1)).sup' ⟨0, mem_range.mpr (Nat.zero_lt_succ n)⟩ (fun r => ‖sInf r‖)
    let M' : ℝ := max 1 M
    have hM'_ge1 : 1 ≤ M' := le_max_left _ _
    have hM_le : ∀ r ≤ n, ‖sInf r‖ ≤ M' := fun r hr =>
      le_trans (le_sup' (fun r => ‖sInf r‖) (mem_range.mpr (Nat.lt_succ_of_le hr))) (le_max_right _ _)
    let L : ℝ := max (‖sInf 1‖ * Lprev) (((d + 1 : ℕ) : ℝ) * M' * C1 * M' ^ d)
    refine ⟨L, by positivity, fun h => absurd h (by omega), ?_⟩
    intro k
    induction k with
    | zero =>
      have : Icc (i + 1) 0 = ∅ := Icc_eq_empty_of_lt (by omega)
      unfold linProd; simp [this]
    | succ k ih =>
      by_cases hk : k + 1 < i + 1
      · have : Icc (i + 1) (k + 1) = ∅ := Icc_eq_empty_of_lt hk
        unfold linProd; simp [this]
      · have hmem : k + 1 ∉ Icc (i + 1) k := by simp
        have hins : Icc (i + 1) (k + 1) = insert (k + 1) (Icc (i + 1) k) := by
          ext p; simp only [mem_Icc, mem_insert]; omega
        set H : ℝ := ∑ p ∈ Icc (i + 1) k, (p : ℝ)⁻¹
        set Q : ℝ := ∑ p ∈ Icc (i + 1) k, (p : ℝ)⁻¹ ^ 2
        set t : ℝ := ((k + 1 : ℕ) : ℝ)⁻¹
        set P : Polynomial A := ∏ p ∈ Icc (i + 1) k, segreTerm sInf n p
        set R : Polynomial A := linProd (sInf 1) i k
        have hH_nn : 0 ≤ H := sum_nonneg fun p _ => by positivity
        have hQ_nn : 0 ≤ Q := sum_nonneg fun p _ => by positivity
        have ht_nn : 0 ≤ t := by positivity
        have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.succ_pos k))
        have hsum_H : ∑ p ∈ Icc (i + 1) (k + 1), (p : ℝ)⁻¹ = H + t := by
          rw [hins, sum_insert hmem]; ring
        have hsum_Q : ∑ p ∈ Icc (i + 1) (k + 1), (p : ℝ)⁻¹ ^ 2 = Q + t ^ 2 := by
          rw [hins, sum_insert hmem]; ring
        have hP_step : (∏ p ∈ Icc (i + 1) (k + 1), segreTerm sInf n p).coeff (d + 2) =
            P.coeff (d + 2) + t • sInf 1 * P.coeff (d + 1) +
            ∑ r ∈ Icc 2 (d + 2), t ^ r • sInf r * P.coeff (d + 2 - r) := by
          rw [hins, prod_insert hmem, mul_comm, coeff_mul_segreTerm _ _ _ _ _ hd]
          have hrng : range (d + 3) = insert 0 (insert 1 (Icc 2 (d + 2))) := by
            ext r; simp only [mem_range, mem_insert, mem_Icc]; omega
          rw [hrng, sum_insert (by simp), sum_insert (by simp)]
          simp [h0, t, P, add_assoc]
        have hR_step : (linProd (sInf 1) i (k + 1)).coeff (d + 2) =
            R.coeff (d + 2) + t • sInf 1 * R.coeff (d + 1) := by
          dsimp only [R, linProd]
          rw [hins, prod_insert hmem, add_mul, one_mul, coeff_add, mul_assoc,
            coeff_C_mul, coeff_X_mul]
        have hdecomp : (∏ p ∈ Icc (i + 1) (k + 1), segreTerm sInf n p).coeff (d + 2) -
              (linProd (sInf 1) i (k + 1)).coeff (d + 2) =
            (P.coeff (d + 2) - R.coeff (d + 2)) +
            t • sInf 1 * (P.coeff (d + 1) - R.coeff (d + 1)) +
            ∑ r ∈ Icc 2 (d + 2), t ^ r • sInf r * P.coeff (d + 2 - r) := by
          rw [hP_step, hR_step, mul_sub]; abel
        rw [hsum_H, hsum_Q, hdecomp]
        have hgrowth := norm_prod_segreTerm_coeff_le sInf h0 n (i + 1) (by omega) k
        have htri : ‖(P.coeff (d + 2) - R.coeff (d + 2)) +
              t • sInf 1 * (P.coeff (d + 1) - R.coeff (d + 1)) +
              ∑ r ∈ Icc 2 (d + 2), t ^ r • sInf r * P.coeff (d + 2 - r)‖ ≤
            ‖P.coeff (d + 2) - R.coeff (d + 2)‖ +
            t * ‖sInf 1‖ * ‖P.coeff (d + 1) - R.coeff (d + 1)‖ +
            ∑ r ∈ Icc 2 (d + 2), ‖t ^ r • sInf r * P.coeff (d + 2 - r)‖ := by
          refine le_trans (norm_add_le _ _) (add_le_add ?_ (norm_sum_le _ _))
          refine le_trans (norm_add_le _ _) (add_le_add le_rfl ?_)
          calc ‖t • sInf 1 * _‖ ≤ ‖t • sInf 1‖ * ‖_‖ := norm_mul_le _ _
            _ = t * ‖sInf 1‖ * ‖_‖ := by rw [norm_smul, Real.norm_of_nonneg ht_nn]
        have hterm3 : ∑ r ∈ Icc 2 (d + 2), ‖t ^ r • sInf r * P.coeff (d + 2 - r)‖ ≤
            L * t ^ 2 * (1 + (H + t)) ^ d := by
          have hL2 : ((d + 1 : ℕ) : ℝ) * M' * C1 * M' ^ d ≤ L := le_max_right _ _
          have hsum_le : ∑ r ∈ Icc 2 (d + 2), ‖t ^ r • sInf r * P.coeff (d + 2 - r)‖ ≤
              ∑ r ∈ Icc 2 (d + 2), t ^ 2 * M' * (C1 * M' ^ d * (1 + H) ^ d) := by
            refine sum_le_sum fun r hr => ?_
            have hr2 : 2 ≤ r := (mem_Icc.mp hr).1
            have hrd : r ≤ d + 2 := (mem_Icc.mp hr).2
            have htr : t ^ r ≤ t ^ 2 := pow_le_pow_of_le_one ht_nn ht_le1 hr2
            have hgr := hgrowth (d + 2 - r) (by omega)
            have hpow : (M' * (1 + H)) ^ (d + 2 - r) ≤ (M' * (1 + H)) ^ d :=
              pow_le_pow_right₀ (by nlinarith) (by omega)
            calc ‖t ^ r • sInf r * P.coeff (d + 2 - r)‖
                ≤ ‖t ^ r • sInf r‖ * ‖P.coeff (d + 2 - r)‖ := norm_mul_le _ _
              _ = t ^ r * ‖sInf r‖ * ‖P.coeff (d + 2 - r)‖ := by
                  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht_nn _)]
              _ ≤ t ^ 2 * M' * (C1 * (M' * (1 + H)) ^ d) := by
                  refine mul_le_mul (mul_le_mul htr (hM_le r (by omega)) (norm_nonneg _)
                    (sq_nonneg t)) ?_ (norm_nonneg _) (by positivity)
                  exact le_trans hgr (mul_le_mul_of_nonneg_left hpow (by positivity))
              _ = t ^ 2 * M' * (C1 * M' ^ d * (1 + H) ^ d) := by rw [mul_pow]; ring
          rw [sum_const, Nat.card_Icc, show d + 2 + 1 - 2 = d + 1 by omega, nsmul_eq_mul] at hsum_le
          have hHp : (1 + H) ^ d ≤ (1 + (H + t)) ^ d :=
            pow_le_pow_left₀ (by linarith) (by linarith) d
          calc _ ≤ (((d + 1 : ℕ) : ℝ) * M' * C1 * M' ^ d) * (t ^ 2 * (1 + H) ^ d) := by
                linarith [hsum_le]
            _ ≤ L * (t ^ 2 * (1 + (H + t)) ^ d) :=
                mul_le_mul hL2 (mul_le_mul_of_nonneg_left hHp (sq_nonneg t))
                  (by positivity) (by positivity)
            _ = L * t ^ 2 * (1 + (H + t)) ^ d := by ring
        have hprev_k := hprev k
        have hd_sub : d + 1 - 2 = d - 1 := by omega
        change ‖P.coeff (d + 1) - R.coeff (d + 1)‖ ≤ Lprev * Q * (1 + H) ^ (d + 1 - 2) at hprev_k
        rw [hd_sub] at hprev_k
        change ‖P.coeff (d + 2) - R.coeff (d + 2)‖ ≤ L * Q * (1 + H) ^ d at ih
        have hmid : t * ‖sInf 1‖ * (Lprev * Q * (1 + H) ^ (d - 1)) ≤
            L * Q * ((d : ℝ) * t * (1 + H) ^ (d - 1)) := by
          by_cases hd0 : d = 0
          · subst hd0
            rw [hLprev_one rfl]; simp
          · have hL1 : ‖sInf 1‖ * Lprev ≤ L := le_max_left _ _
            have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.pos_of_ne_zero hd0)
            calc t * ‖sInf 1‖ * (Lprev * Q * (1 + H) ^ (d - 1))
                = (‖sInf 1‖ * Lprev) * (Q * t * (1 + H) ^ (d - 1)) := by ring
              _ ≤ L * (Q * ((d : ℝ) * t * (1 + H) ^ (d - 1))) := by
                  refine mul_le_mul hL1 ?_ (by positivity) (by positivity)
                  calc Q * t * (1 + H) ^ (d - 1)
                      = 1 * (Q * t * (1 + H) ^ (d - 1)) := by ring
                    _ ≤ (d : ℝ) * (Q * t * (1 + H) ^ (d - 1)) :=
                        mul_le_mul_of_nonneg_right hd1 (by positivity)
                    _ = Q * ((d : ℝ) * t * (1 + H) ^ (d - 1)) := by ring
              _ = L * Q * ((d : ℝ) * t * (1 + H) ^ (d - 1)) := by ring
        have hcomb12 : L * Q * (1 + H) ^ d + L * Q * ((d : ℝ) * t * (1 + H) ^ (d - 1)) ≤
            L * Q * (1 + (H + t)) ^ d := by
          by_cases hd0 : d = 0
          · subst hd0; simp
          · have hb := pow_add_ge_lin (1 + H) t (by linarith) ht_nn d (by omega)
            rw [show (1 + H) + t = 1 + (H + t) by ring] at hb
            calc L * Q * (1 + H) ^ d + L * Q * ((d : ℝ) * t * (1 + H) ^ (d - 1))
                = L * Q * ((1 + H) ^ d + (d : ℝ) * t * (1 + H) ^ (d - 1)) := by ring
              _ ≤ L * Q * (1 + (H + t)) ^ d := mul_le_mul_of_nonneg_left hb (by positivity)
        calc _ ≤ L * Q * (1 + H) ^ d +
                t * ‖sInf 1‖ * (Lprev * Q * (1 + H) ^ (d - 1)) +
                L * t ^ 2 * (1 + (H + t)) ^ d := by
                linarith [htri, ih, hterm3,
                  mul_le_mul_of_nonneg_left hprev_k (by positivity : 0 ≤ t * ‖sInf 1‖)]
          _ ≤ L * Q * (1 + H) ^ d +
                L * Q * ((d : ℝ) * t * (1 + H) ^ (d - 1)) +
                L * t ^ 2 * (1 + (H + t)) ^ d := by linarith [hmid]
          _ ≤ L * Q * (1 + (H + t)) ^ d + L * t ^ 2 * (1 + (H + t)) ^ d := by linarith [hcomb12]
          _ = L * (Q + t ^ 2) * (1 + (H + t)) ^ d := by ring

end OMA.P_arxiv_1803_10716

/-- Solution to `OMA.S_arxiv_1803_10716.main`. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_1803_10716.main := by
  intro A _ _ n hn i S sInf hS0 hsInf0 hstab
  open BigOperators Finset OMA.S_arxiv_1803_10716 in
  -- Tail bound for every q ≤ n: ‖P_tail(k).coeff q - ((log k)^q / q!) • (sInf 1)^q‖ ≤ C_q * (log k)^(q-1)
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog_ge : ∀ k : ℕ, 2 ≤ k → Real.log 2 ≤ Real.log (k : ℝ) := fun k hk =>
    Real.log_le_log (by norm_num) (by exact_mod_cast hk)
  have htail_bound : ∀ q : ℕ, q ≤ n → ∃ Cq : ℝ, 0 ≤ Cq ∧ ∀ k : ℕ, max i 2 ≤ k →
      ‖(∏ p ∈ Icc (i + 1) k, segreTerm sInf n p).coeff q -
          ((Real.log (k : ℝ)) ^ q / (Nat.factorial q : ℝ)) • (sInf 1) ^ q‖ ≤
        Cq * (Real.log (k : ℝ)) ^ (q - 1) := by
    intro q hqn
    obtain ⟨Kq, hKq_nn, _, hKq⟩ := OMA.P_arxiv_1803_10716.linProd_coeff_approx (sInf 1) i q
    obtain ⟨Lq, hLq_nn, _, hLq⟩ := OMA.P_arxiv_1803_10716.segre_sub_linProd_bound sInf hsInf0 n i q hqn
    let Hinit : ℝ := ∑ p ∈ Icc 1 i, (p : ℝ)⁻¹
    let B0 : ℝ := 1 + Hinit
    have hHinit_nn : 0 ≤ Hinit := sum_nonneg fun p _ => by positivity
    let C_H : ℝ := 1 + 2 / Real.log 2
    let C_err : ℝ := (Kq + Lq) * 2 * (1 + C_H) ^ q * (1 / Real.log 2)
    let C_hdiff : ℝ := (q : ℝ) * B0 * (C_H ^ (q - 1)) / (Nat.factorial q : ℝ) * ‖(sInf 1) ^ q‖
    refine ⟨C_err + C_hdiff, by positivity, ?_⟩
    intro k hk
    have hk2 : 2 ≤ k := le_trans (le_max_right i 2) hk
    have hki : i ≤ k := le_trans (le_max_left i 2) hk
    have hlogk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le hlog2_pos (hlog_ge k hk2)
    have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := hlog_ge k hk2
    set H : ℝ := ∑ p ∈ Icc (i + 1) k, (p : ℝ)⁻¹
    set Q : ℝ := ∑ p ∈ Icc (i + 1) k, (p : ℝ)⁻¹ ^ 2
    have hH_nn : 0 ≤ H := sum_nonneg fun p _ => by positivity
    have hQ_nn : 0 ≤ Q := sum_nonneg fun p _ => by positivity
    have hQ_le : Q ≤ 2 := OMA.P_arxiv_1803_10716.inv_sq_sum_Icc_le (i + 1) k (by omega)
    have hH_split : ∑ p ∈ Icc 1 k, (p : ℝ)⁻¹ = Hinit + H := by
      have hunion : Icc 1 k = Icc 1 i ∪ Icc (i + 1) k := by
        ext p; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Icc 1 i) (Icc (i + 1) k) := by
        rw [disjoint_left]; intro p hp1 hp2; have := (mem_Icc.mp hp1).2; have := (mem_Icc.mp hp2).1; omega
      rw [hunion, sum_union hdisj]
    have hH_ub : H ≤ 1 + Real.log (k : ℝ) := by
      have := OMA.P_arxiv_1803_10716.harmonic_le_one_add_log k (by omega)
      linarith
    have hH_lb : Real.log (k : ℝ) - Hinit ≤ H := by
      have h1 := OMA.P_arxiv_1803_10716.log_succ_le_harmonic k (by omega)
      have h2 : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ k)
      linarith
    have h2log : 2 ≤ (2 / Real.log 2) * Real.log (k : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]; linarith
    have h1H_le' : 1 + H ≤ (1 + C_H) * Real.log (k : ℝ) := by
      have : 1 + C_H = 2 + 2 / Real.log 2 := by dsimp only [C_H]; ring
      rw [this, add_mul]; linarith
    -- Combine the three error pieces
    have hdiff_H : |H ^ q - (Real.log (k : ℝ)) ^ q| ≤
        (q : ℝ) * B0 * (C_H * Real.log (k : ℝ)) ^ (q - 1) := by
      by_cases hq0 : q = 0
      · subst hq0; simp
      · have hmax_le : max H (Real.log (k : ℝ)) ≤ C_H * Real.log (k : ℝ) := by
          apply max_le
          · dsimp only [C_H]; linarith
          · dsimp only [C_H]; linarith [show 0 ≤ (2 / Real.log 2) * Real.log (k : ℝ) by linarith]
        have hgap : |H - Real.log (k : ℝ)| ≤ B0 := by
          rw [abs_le]; constructor <;> dsimp only [B0] <;> linarith
        -- Mean value / factoring x^q - y^q = (x - y) * sum_{j=0}^{q-1} x^j y^{q-1-j}
        have hfac : ∀ x y : ℝ, x ^ q - y ^ q =
            (x - y) * ∑ j ∈ range q, x ^ j * y ^ (q - 1 - j) := by
          intro x y
          rw [show q = (q - 1) + 1 by omega]
          simpa [Nat.add_sub_cancel, mul_comm] using (geom_sum₂_mul x y (q - 1 + 1)).symm
        rw [hfac H (Real.log (k : ℝ)), abs_mul]
        calc |H - Real.log (k : ℝ)| * |∑ j ∈ range q, H ^ j * (Real.log (k : ℝ)) ^ (q - 1 - j)|
            ≤ B0 * ∑ j ∈ range q, |H ^ j * (Real.log (k : ℝ)) ^ (q - 1 - j)| :=
              mul_le_mul hgap (abs_sum_le_sum_abs _ _) (abs_nonneg _) (by positivity)
          _ ≤ B0 * ∑ j ∈ range q, (C_H * Real.log (k : ℝ)) ^ (q - 1) := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (by positivity)
              have hjq : j < q := mem_range.mp hj
              rw [abs_of_nonneg (by positivity)]
              have hHj : H ^ j ≤ (C_H * Real.log (k : ℝ)) ^ j :=
                pow_le_pow_left₀ hH_nn (le_trans (le_max_left _ _) hmax_le) j
              have hLj : (Real.log (k : ℝ)) ^ (q - 1 - j) ≤
                  (C_H * Real.log (k : ℝ)) ^ (q - 1 - j) :=
                pow_le_pow_left₀ hlogk_pos.le (le_trans (le_max_right _ _) hmax_le) _
              calc H ^ j * (Real.log (k : ℝ)) ^ (q - 1 - j)
                  ≤ (C_H * Real.log (k : ℝ)) ^ j * (C_H * Real.log (k : ℝ)) ^ (q - 1 - j) :=
                    mul_le_mul hHj hLj (by positivity) (by positivity)
                _ = (C_H * Real.log (k : ℝ)) ^ (q - 1) := by
                    rw [← pow_add]; congr 1; omega
          _ = (q : ℝ) * B0 * (C_H * Real.log (k : ℝ)) ^ (q - 1) := by
              rw [sum_const, card_range, nsmul_eq_mul]; ring
    have htri : ‖(∏ p ∈ Icc (i + 1) k, segreTerm sInf n p).coeff q -
            ((Real.log (k : ℝ)) ^ q / (Nat.factorial q : ℝ)) • (sInf 1) ^ q‖ ≤
        ‖(∏ p ∈ Icc (i + 1) k, segreTerm sInf n p).coeff q -
            (OMA.P_arxiv_1803_10716.linProd (sInf 1) i k).coeff q‖ +
        ‖(OMA.P_arxiv_1803_10716.linProd (sInf 1) i k).coeff q -
            (H ^ q / (Nat.factorial q : ℝ)) • (sInf 1) ^ q‖ +
        ‖(H ^ q / (Nat.factorial q : ℝ)) • (sInf 1) ^ q -
            ((Real.log (k : ℝ)) ^ q / (Nat.factorial q : ℝ)) • (sInf 1) ^ q‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub
        ((∏ p ∈ Icc (i + 1) k, segreTerm sInf n p).coeff q)
        ((OMA.P_arxiv_1803_10716.linProd (sInf 1) i k).coeff q)
        (((Real.log (k : ℝ)) ^ q / (Nat.factorial q : ℝ)) • (sInf 1) ^ q)
      have h2 := norm_sub_le_norm_sub_add_norm_sub
        ((OMA.P_arxiv_1803_10716.linProd (sInf 1) i k).coeff q)
        ((H ^ q / (Nat.factorial q : ℝ)) • (sInf 1) ^ q)
        (((Real.log (k : ℝ)) ^ q / (Nat.factorial q : ℝ)) • (sInf 1) ^ q)
      linarith
    have hb12 : (Lq + Kq) * Q * (1 + H) ^ (q - 2) ≤ C_err * (Real.log (k : ℝ)) ^ (q - 1) := by
      have hpow : (1 + H) ^ (q - 2) ≤ ((1 + C_H) * Real.log (k : ℝ)) ^ (q - 2) :=
        pow_le_pow_left₀ (by linarith) h1H_le' _
      have hCH1_ge1 : 1 ≤ 1 + C_H := by dsimp only [C_H]; linarith [div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hlog2_pos.le]
      have hCHp : (1 + C_H) ^ (q - 2) ≤ (1 + C_H) ^ q := pow_le_pow_right₀ hCH1_ge1 (by omega)
      have hlogp : (Real.log (k : ℝ)) ^ (q - 2) ≤
          (1 / Real.log 2) * (Real.log (k : ℝ)) ^ (q - 1) := by
        by_cases hq2 : q < 2
        · have : q - 2 = 0 := by omega
          rw [this, pow_zero]
          have : (q - 1) = 0 := by omega
          rw [this, pow_zero, mul_one]
          exact one_le_div hlog2_pos |>.mpr (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)])
        · have : (Real.log (k : ℝ)) ^ (q - 1) =
              Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ (q - 2) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]
          have h1 : 1 ≤ (1 / Real.log 2) * Real.log (k : ℝ) := by
            rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hlog2_pos]; linarith
          calc (Real.log (k : ℝ)) ^ (q - 2)
              = 1 * (Real.log (k : ℝ)) ^ (q - 2) := by ring
            _ ≤ ((1 / Real.log 2) * Real.log (k : ℝ)) * (Real.log (k : ℝ)) ^ (q - 2) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (1 / Real.log 2) * (Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ (q - 2)) := by ring
      calc (Lq + Kq) * Q * (1 + H) ^ (q - 2)
          ≤ (Kq + Lq) * 2 * ((1 + C_H) ^ (q - 2) * (Real.log (k : ℝ)) ^ (q - 2)) := by
            rw [← mul_pow]
            refine mul_le_mul (mul_le_mul (by linarith) hQ_le hQ_nn (by positivity)) hpow (pow_nonneg (by linarith) _) (by positivity)
        _ ≤ (Kq + Lq) * 2 * ((1 + C_H) ^ q * ((1 / Real.log 2) * (Real.log (k : ℝ)) ^ (q - 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hCHp hlogp (by positivity) (by positivity)) (by positivity)
        _ = C_err * (Real.log (k : ℝ)) ^ (q - 1) := by dsimp only [C_err]; ring
    have hb3 : ‖(H ^ q / (Nat.factorial q : ℝ)) • (sInf 1) ^ q -
          ((Real.log (k : ℝ)) ^ q / (Nat.factorial q : ℝ)) • (sInf 1) ^ q‖ ≤
        C_hdiff * (Real.log (k : ℝ)) ^ (q - 1) := by
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, ← sub_div, abs_div,
        abs_of_pos (show (0 : ℝ) < (Nat.factorial q : ℝ) by positivity)]
      calc |H ^ q - (Real.log (k : ℝ)) ^ q| / (Nat.factorial q : ℝ) * ‖(sInf 1) ^ q‖
          ≤ ((q : ℝ) * B0 * (C_H * Real.log (k : ℝ)) ^ (q - 1)) / (Nat.factorial q : ℝ) *
              ‖(sInf 1) ^ q‖ := by
            refine mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hdiff_H (by positivity)) (norm_nonneg _)
        _ = C_hdiff * (Real.log (k : ℝ)) ^ (q - 1) := by
            rw [mul_pow]; dsimp only [C_hdiff]; ring
    have h1 := hLq k
    have h2 := hKq k
    change ‖(∏ p ∈ Icc (i + 1) k, segreTerm sInf n p).coeff q - (OMA.P_arxiv_1803_10716.linProd (sInf 1) i k).coeff q‖ ≤ Lq * Q * (1 + H) ^ (q - 2) at h1
    change ‖(OMA.P_arxiv_1803_10716.linProd (sInf 1) i k).coeff q - (H ^ q / (Nat.factorial q : ℝ)) • (sInf 1) ^ q‖ ≤ Kq * Q * (1 + H) ^ (q - 2) at h2
    linarith [htri, h1, h2, hb12, hb3]
  -- Now combine head product P_head = ∏_{p=1}^i with tail product P_tail = ∏_{p=i+1}^k
  let P_head : Polynomial A := ∏ p ∈ Icc 1 i, segreTerm (S p) n p
  have hhead0 : P_head.coeff 0 = 1 :=
    OMA.P_arxiv_1803_10716.prod_segreTerm_coeff_zero S hS0 n 1 i
  choose Cq hCq_nn hCq using htail_bound
  let C_head_term : ℕ → ℝ := fun r =>
    if hr : r ≤ n then
      if r = 0 then Cq n (le_refl n)
      else ‖P_head.coeff r‖ * ((1 / Real.log 2) ^ (r - 1) *
           (‖(sInf 1) ^ (n - r)‖ / (Nat.factorial (n - r) : ℝ) +
            Cq (n - r) (by omega) * (1 / Real.log 2)))
    else 0
  refine ⟨∑ r ∈ range (n + 1), C_head_term r,
    sum_nonneg fun r _ => by
      dsimp only [C_head_term]
      split_ifs with hr hr0
      · exact hCq_nn n (le_refl n)
      · exact mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity)
          (add_nonneg (by positivity) (mul_nonneg (hCq_nn (n - r) (by omega)) (by positivity))))
      · exact le_rfl, ?_⟩
  intro k hk
  have hk2 : 2 ≤ k := le_trans (le_max_right i 2) hk
  have hki : i ≤ k := le_trans (le_max_left i 2) hk
  have hlogk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le hlog2_pos (hlog_ge k hk2)
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := hlog_ge k hk2
  have hinv_log : 1 ≤ (1 / Real.log 2) * Real.log (k : ℝ) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hlog2_pos]; linarith
  have hprod_split : ∏ p ∈ Icc 1 k, segreTerm (S p) n p =
      P_head * ∏ p ∈ Icc (i + 1) k, segreTerm sInf n p := by
    have hunion : Icc 1 k = Icc 1 i ∪ Icc (i + 1) k := by
      ext p; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 i) (Icc (i + 1) k) := by
      rw [disjoint_left]; intro p hp1 hp2; have := (mem_Icc.mp hp1).2; have := (mem_Icc.mp hp2).1; omega
    rw [hunion, prod_union hdisj]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [hstab p (by have := (mem_Icc.mp hp).1; omega)]
  set P_tail : Polynomial A := ∏ p ∈ Icc (i + 1) k, segreTerm sInf n p
  have hcoeff_split : (∏ p ∈ Icc 1 k, segreTerm (S p) n p).coeff n =
      P_tail.coeff n + ∑ r ∈ Icc 1 n, P_head.coeff r * P_tail.coeff (n - r) := by
    rw [hprod_split, Polynomial.coeff_mul]
    rw [show Finset.HasAntidiagonal.antidiagonal n = (range (n + 1)).image (fun r => (r, n - r)) by
      ext ⟨a, b⟩
      simp only [HasAntidiagonal.mem_antidiagonal, mem_image, mem_range, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨a, by omega, rfl, by omega⟩
      · rintro ⟨r, hr, rfl, rfl⟩; omega]
    rw [sum_image (by intro r₁ _ r₂ _ h; exact (Prod.mk.inj h).1)]
    have hrng : range (n + 1) = insert 0 (Icc 1 n) := by
      ext r; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrng, sum_insert (by simp)]
    simp [hhead0]
  have hsign : (-sInf 1) ^ n = (-1 : A) ^ n * (sInf 1) ^ n := by
    rw [neg_eq_neg_one_mul, mul_pow]
  have hnorm_neg_one_pow_mul : ∀ m : ℕ, ∀ x : A, ‖(-1 : A) ^ m * x‖ = ‖x‖ := by
    intro m x
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_assoc, neg_one_mul, norm_neg, ih]
  unfold chiK
  rw [hsign, ← mul_smul_comm, ← mul_sub, hnorm_neg_one_pow_mul, hcoeff_split]
  have hdecomp : P_tail.coeff n + ∑ r ∈ Icc 1 n, P_head.coeff r * P_tail.coeff (n - r) -
        ((Real.log (k : ℝ)) ^ n / (Nat.factorial n : ℝ)) • (sInf 1) ^ n =
      (P_tail.coeff n - ((Real.log (k : ℝ)) ^ n / (Nat.factorial n : ℝ)) • (sInf 1) ^ n) +
      ∑ r ∈ Icc 1 n, P_head.coeff r * P_tail.coeff (n - r) := by abel
  rw [hdecomp]
  have hrng : range (n + 1) = insert 0 (Icc 1 n) := by
    ext r; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hrng, sum_insert (by simp), add_mul]
  refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
  · have h0 := hCq n (le_refl n) k hk
    have hC0 : C_head_term 0 = Cq n (le_refl n) := by simp [C_head_term]
    rw [hC0]; exact h0
  · rw [sum_mul]
    refine le_trans (norm_sum_le _ _) (sum_le_sum fun r hr => ?_)
    have hr1 : 1 ≤ r := (mem_Icc.mp hr).1
    have hrn : r ≤ n := (mem_Icc.mp hr).2
    have hqr := hCq (n - r) (by omega) k hk
    have htail_norm : ‖P_tail.coeff (n - r)‖ ≤
        (‖(sInf 1) ^ (n - r)‖ / (Nat.factorial (n - r) : ℝ) +
          Cq (n - r) (by omega) * (1 / Real.log 2)) * (Real.log (k : ℝ)) ^ (n - r) := by
      have h1 := norm_le_insert' (P_tail.coeff (n - r))
        (((Real.log (k : ℝ)) ^ (n - r) / (Nat.factorial (n - r) : ℝ)) • (sInf 1) ^ (n - r))
      have h2 : ‖((Real.log (k : ℝ)) ^ (n - r) / (Nat.factorial (n - r) : ℝ)) •
            (sInf 1) ^ (n - r)‖ =
          ‖(sInf 1) ^ (n - r)‖ / (Nat.factorial (n - r) : ℝ) * (Real.log (k : ℝ)) ^ (n - r) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; ring
      have h3 : (Real.log (k : ℝ)) ^ (n - r - 1) ≤
          (1 / Real.log 2) * (Real.log (k : ℝ)) ^ (n - r) := by
        by_cases hnr : n - r = 0
        · rw [hnr, Nat.zero_sub, pow_zero, mul_one]
          have : 1 / Real.log 2 ≥ 1 := by
            rw [ge_iff_le, le_div_iff₀ hlog2_pos]
            linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
          exact this
        · have : (Real.log (k : ℝ)) ^ (n - r) =
              Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ (n - r - 1) := by
            rw [← pow_succ']; congr 1; omega
          rw [this]
          calc (Real.log (k : ℝ)) ^ (n - r - 1)
              = 1 * (Real.log (k : ℝ)) ^ (n - r - 1) := by ring
            _ ≤ ((1 / Real.log 2) * Real.log (k : ℝ)) * (Real.log (k : ℝ)) ^ (n - r - 1) :=
                mul_le_mul_of_nonneg_right hinv_log (by positivity)
            _ = (1 / Real.log 2) * (Real.log (k : ℝ) * (Real.log (k : ℝ)) ^ (n - r - 1)) := by ring
      have h4 := norm_sub_le_norm_sub_add_norm_sub (P_tail.coeff (n - r))
        (((Real.log (k : ℝ)) ^ (n - r) / (Nat.factorial (n - r) : ℝ)) • (sInf 1) ^ (n - r)) 0
      simp only [sub_zero] at h4
      linarith [hqr, h2, h4, mul_le_mul_of_nonneg_left h3 (hCq_nn (n - r) (by omega))]
    have hlog_pow : (Real.log (k : ℝ)) ^ (n - r) ≤
        (1 / Real.log 2) ^ (r - 1) * (Real.log (k : ℝ)) ^ (n - 1) := by
      have h1 : (Real.log (k : ℝ)) ^ (n - 1) =
          (Real.log (k : ℝ)) ^ (r - 1) * (Real.log (k : ℝ)) ^ (n - r) := by
        rw [← pow_add]; congr 1; omega
      rw [h1]
      have h2 : 1 ≤ ((1 / Real.log 2) * Real.log (k : ℝ)) ^ (r - 1) :=
        one_le_pow₀ hinv_log
      rw [mul_pow] at h2
      calc (Real.log (k : ℝ)) ^ (n - r)
          = 1 * (Real.log (k : ℝ)) ^ (n - r) := by ring
        _ ≤ ((1 / Real.log 2) ^ (r - 1) * (Real.log (k : ℝ)) ^ (r - 1)) *
              (Real.log (k : ℝ)) ^ (n - r) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (1 / Real.log 2) ^ (r - 1) *
              ((Real.log (k : ℝ)) ^ (r - 1) * (Real.log (k : ℝ)) ^ (n - r)) := by ring
    have hCr : C_head_term r =
        ‖P_head.coeff r‖ * ((1 / Real.log 2) ^ (r - 1) *
          (‖(sInf 1) ^ (n - r)‖ / (Nat.factorial (n - r) : ℝ) +
           Cq (n - r) (by omega) * (1 / Real.log 2))) := by
      simp [C_head_term, hrn, (show r ≠ 0 by omega)]
    rw [hCr]
    calc ‖P_head.coeff r * P_tail.coeff (n - r)‖
        ≤ ‖P_head.coeff r‖ * ‖P_tail.coeff (n - r)‖ := norm_mul_le _ _
      _ ≤ ‖P_head.coeff r‖ * ((‖(sInf 1) ^ (n - r)‖ / (Nat.factorial (n - r) : ℝ) +
            Cq (n - r) (by omega) * (1 / Real.log 2)) * (Real.log (k : ℝ)) ^ (n - r)) :=
          mul_le_mul_of_nonneg_left htail_norm (norm_nonneg _)
      _ ≤ ‖P_head.coeff r‖ * ((‖(sInf 1) ^ (n - r)‖ / (Nat.factorial (n - r) : ℝ) +
            Cq (n - r) (by omega) * (1 / Real.log 2)) *
            ((1 / Real.log 2) ^ (r - 1) * (Real.log (k : ℝ)) ^ (n - 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog_pow (add_nonneg (by positivity) (mul_nonneg (hCq_nn (n - r) (by omega)) (by positivity)))) (norm_nonneg _)
      _ = _ := by ring
