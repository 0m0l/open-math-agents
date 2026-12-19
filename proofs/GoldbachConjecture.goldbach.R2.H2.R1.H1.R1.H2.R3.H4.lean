import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3
import Mathlib

/-!
# Finite Euler-Product Singular-Series Bounds for Goldbach's Conjecture

Proves `OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3.H4`:
for all `m D : ℕ` with `0 < m`, `1000000000 ≤ D`, and `(2 * m) ^ 3 < (D + 1) ^ 8`,
setting `M = D.factorial` and the local Goldbach singular-series weights `w p i`,
the finite Euler products satisfy:
1. `131 / 100 < E w`,
2. `E |w| ≤ (217 / 100) * E w`,
3. `E (|w| * √(p^i)) ≤ (98 / 5 * exp (log D / 12)) * E w`.
-/

namespace GoldbachEuler

open Finset

lemma sqrt_pow_eq {a : ℝ} (ha : 0 ≤ a) (i : ℕ) : Real.sqrt (a ^ i) = Real.sqrt a ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha i), ih]

lemma prod_subset_le_of_one_le {ι : Type*} [DecidableEq ι] {S T : Finset ι} {f : ι → ℝ}
    (hsub : S ⊆ T) (hf : ∀ x ∈ T, 1 ≤ f x) : ∏ x ∈ S, f x ≤ ∏ x ∈ T, f x := by
  rw [← Finset.prod_sdiff hsub]
  have h1 : 1 ≤ ∏ x ∈ T \ S, f x := Finset.one_le_prod fun x hx ↦ hf x (Finset.mem_sdiff.mp hx).1
  have hS : 0 ≤ ∏ x ∈ S, f x := Finset.prod_nonneg fun x hx ↦ zero_le_one.trans (hf x (hsub hx))
  calc ∏ x ∈ S, f x = 1 * ∏ x ∈ S, f x := (one_mul _).symm
    _ ≤ (∏ x ∈ T \ S, f x) * ∏ x ∈ S, f x := mul_le_mul_of_nonneg_right h1 hS

lemma prod_subset_ge_of_le_one {ι : Type*} [DecidableEq ι] {S T : Finset ι} {f : ι → ℝ}
    (hsub : S ⊆ T) (hf0 : ∀ x ∈ T, 0 ≤ f x) (hf1 : ∀ x ∈ T, f x ≤ 1) :
    ∏ x ∈ T, f x ≤ ∏ x ∈ S, f x := by
  rw [← Finset.prod_sdiff hsub]
  have h1 : ∏ x ∈ T \ S, f x ≤ 1 := Finset.prod_le_one
    (fun x hx ↦ hf0 x (Finset.mem_sdiff.mp hx).1)
    (fun x hx ↦ hf1 x (Finset.mem_sdiff.mp hx).1)
  have hS : 0 ≤ ∏ x ∈ S, f x := Finset.prod_nonneg fun x hx ↦ hf0 x (hsub hx)
  calc (∏ x ∈ T \ S, f x) * ∏ x ∈ S, f x
      ≤ 1 * ∏ x ∈ S, f x := mul_le_mul_of_nonneg_right h1 hS
    _ = ∏ x ∈ S, f x := one_mul _

/-- Exact geometric sum `∑ i ∈ range (e + 1), r ^ i = (1 - r ^ (e + 1)) / (1 - r)` for `r ≠ 1`. -/
lemma sum_range_pow_eq (r : ℝ) (hr : r ≠ 1) (e : ℕ) :
    ∑ i ∈ range (e + 1), r ^ i = (1 - r ^ (e + 1)) / (1 - r) := by
  have h := geom_sum_mul r (e + 1)
  have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  rw [eq_div_iff h1]
  linarith

/-- For `r ∈ (0, 1)`, `∑ i ∈ Ico 1 (e + 1), r ^ i < r / (1 - r)`. -/
lemma sum_Ico_pow_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (e : ℕ) :
    ∑ i ∈ Ico 1 (e + 1), r ^ i < r / (1 - r) := by
  have hsplit : ∑ i ∈ range (e + 1), r ^ i = 1 + ∑ i ∈ Ico 1 (e + 1), r ^ i := by
    rw [← Finset.sum_range_add_sum_Ico (f := fun i ↦ r ^ i) (show 1 ≤ e + 1 by omega)]
    simp
  have hgeom := sum_range_pow_eq r hr1.ne e
  have hpos : 0 < r ^ (e + 1) := pow_pos hr0 (e + 1)
  have hden : 0 < 1 - r := sub_pos.mpr hr1
  have hlt : (1 - r ^ (e + 1)) / (1 - r) < 1 / (1 - r) := by
    apply div_lt_div_of_pos_right _ hden
    linarith
  have hdiff : 1 / (1 - r) - 1 = r / (1 - r) := by
    field_simp [hden.ne']; ring
  linarith

/-- Local `p = 2` sum of `w 2 i = 2⁻¹ ^ i`: bounded below by `2 - 1 / 1024` when `e ≥ 10`. -/
lemma local_two_w_ge {e : ℕ} (he : 10 ≤ e) :
    (2 : ℝ) - 1 / 1024 ≤ ∑ i ∈ range (e + 1), (1 / (2 : ℝ) ^ i) := by
  have hcongr : ∑ i ∈ range (e + 1), (1 / (2 : ℝ) ^ i) =
      ∑ i ∈ range (e + 1), ((2 : ℝ)⁻¹) ^ i := by
    refine sum_congr rfl fun i _ ↦ by rw [one_div, inv_pow]
  rw [hcongr, sum_range_pow_eq (2 : ℝ)⁻¹ (by norm_num)]
  have hpow : ((2 : ℝ)⁻¹) ^ (e + 1) ≤ ((2 : ℝ)⁻¹) ^ 11 :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
  have h11 : ((2 : ℝ)⁻¹) ^ 11 = 1 / 2048 := by norm_num
  have hden : (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [hden]
  linarith

/-- Local `p = 2` sqrt-weighted sum: `∑ (1 / 2^i) * √(2^i) < 2 + √2`. -/
lemma local_two_sqrt_lt (e : ℕ) :
    ∑ i ∈ range (e + 1), (1 / (2 : ℝ) ^ i) * Real.sqrt ((2 : ℝ) ^ i) < 2 + Real.sqrt 2 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr_eq : ∀ i : ℕ, (1 / (2 : ℝ) ^ i) * Real.sqrt ((2 : ℝ) ^ i) = (Real.sqrt 2)⁻¹ ^ i := by
    intro i
    rw [sqrt_pow_eq (by norm_num : (0 : ℝ) ≤ 2), inv_pow, one_div]
    have h2 : (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
    have h2i : (2 : ℝ) ^ i = (Real.sqrt 2 ^ i) ^ 2 := by
      conv_lhs => rw [h2, ← pow_mul, mul_comm, pow_mul]
    rw [h2i, sq]
    field_simp [hs2.ne']
  simp_rw [hr_eq]
  have hr1 : (Real.sqrt 2)⁻¹ < 1 := by
    rw [inv_lt_one_iff₀]; right; exact Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [sum_range_pow_eq _ hr1.ne]
  have hden : 0 < 1 - (Real.sqrt 2)⁻¹ := sub_pos.mpr hr1
  have hlt : (1 - (Real.sqrt 2)⁻¹ ^ (e + 1)) / (1 - (Real.sqrt 2)⁻¹) <
      1 / (1 - (Real.sqrt 2)⁻¹) := by
    apply div_lt_div_of_pos_right _ hden
    have : 0 < (Real.sqrt 2)⁻¹ ^ (e + 1) := pow_pos (inv_pos.mpr hs2) _
    linarith
  have heq : 1 / (1 - (Real.sqrt 2)⁻¹) = 2 + Real.sqrt 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [div_eq_iff hden.ne']
    have hmul : (2 + Real.sqrt 2) * (1 - (Real.sqrt 2)⁻¹) =
        2 + Real.sqrt 2 - 2 * (Real.sqrt 2)⁻¹ - Real.sqrt 2 * (Real.sqrt 2)⁻¹ := by ring
    rw [hmul, mul_inv_cancel₀ hs2.ne']
    have h2inv : 2 * (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
      calc (2 : ℝ) * (Real.sqrt 2)⁻¹
          = (Real.sqrt 2 * Real.sqrt 2) * (Real.sqrt 2)⁻¹ := by rw [← sq, hsq]
        _ = Real.sqrt 2 := by rw [mul_assoc, mul_inv_cancel₀ hs2.ne', mul_one]
    linarith
  linarith

/-- For any odd prime `p ≥ 3`, `∑_{i=1}^e p^{-i} < 1 / (p - 1)`. -/
lemma sum_Ico_inv_prime_lt {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) < 1 / ((p : ℝ) - 1) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hcongr : ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) =
      ∑ i ∈ Ico 1 (e + 1), ((p : ℝ)⁻¹) ^ i :=
    sum_congr rfl fun i _ ↦ by rw [one_div, inv_pow]
  rw [hcongr]
  have hlt := sum_Ico_pow_lt (inv_pos.mpr (by linarith : (0 : ℝ) < p))
    (inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < p)) e
  have heq : (p : ℝ)⁻¹ / (1 - (p : ℝ)⁻¹) = 1 / ((p : ℝ) - 1) := by
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1]
  linarith

/-- For any prime `p ≥ 3`, `∑_{i=1}^e (1 / p^i) * √(p^i) < 1 / (√p - 1)`. -/
lemma sum_Ico_inv_sqrt_prime_lt {p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) * Real.sqrt ((p : ℝ) ^ i) < 1 / (Real.sqrt p - 1) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hsp : 1 < Real.sqrt p := Real.lt_sqrt_of_sq_lt (by linarith)
  have hsp0 : 0 < Real.sqrt p := by linarith
  have hr_eq : ∀ i : ℕ, (1 / (p : ℝ) ^ i) * Real.sqrt ((p : ℝ) ^ i) = (Real.sqrt p)⁻¹ ^ i := by
    intro i
    rw [sqrt_pow_eq (by linarith : (0 : ℝ) ≤ p), inv_pow, one_div]
    have hp_sq : (p : ℝ) = Real.sqrt p ^ 2 := (Real.sq_sqrt (by linarith)).symm
    have hpi : (p : ℝ) ^ i = (Real.sqrt p ^ i) ^ 2 := by
      conv_lhs => rw [hp_sq, ← pow_mul, mul_comm, pow_mul]
    rw [hpi, sq]
    field_simp [hsp0.ne']
  simp_rw [hr_eq]
  have hlt := sum_Ico_pow_lt (inv_pos.mpr hsp0) (inv_lt_one_of_one_lt₀ hsp) e
  have heq : (Real.sqrt p)⁻¹ / (1 - (Real.sqrt p)⁻¹) = 1 / (Real.sqrt p - 1) := by
    have h1 : Real.sqrt p - 1 ≠ 0 := by linarith
    field_simp [hsp0.ne', h1]
  linarith

/-- Telescoping lower bound for `∏_{k ∈ S} (1 - 1 / (4 k^2))` over any finite set of `k ≥ 29`. -/
lemma prod_one_sub_inv_four_sq_ge (S : Finset ℕ) (hS : ∀ k ∈ S, 29 ≤ k) :
    (111 : ℝ) / 112 ≤ ∏ k ∈ S, (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
  by_cases hne : S.Nonempty
  · obtain ⟨N, hN, hsub⟩ : ∃ N, 29 ≤ N ∧ S ⊆ Icc 29 N :=
      ⟨S.max' hne, hS _ (S.max'_mem hne), fun k hk ↦ mem_Icc.mpr ⟨hS k hk, S.le_max' k hk⟩⟩
    have hle1 : ∀ k ∈ Icc 29 N, 0 ≤ 1 - 1 / (4 * (k : ℝ) ^ 2) ∧
        1 - 1 / (4 * (k : ℝ) ^ 2) ≤ 1 := by
      intro k hk
      have hkR : (29 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      constructor
      · have : 1 / (4 * (k : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
        linarith
      · have : 0 ≤ 1 / (4 * (k : ℝ) ^ 2) := by positivity
        linarith
    have hmono : ∏ k ∈ Icc 29 N, (1 - 1 / (4 * (k : ℝ) ^ 2)) ≤
        ∏ k ∈ S, (1 - 1 / (4 * (k : ℝ) ^ 2)) :=
      prod_subset_ge_of_le_one hsub (fun k hk ↦ (hle1 k hk).1) (fun k hk ↦ (hle1 k hk).2)
    have hstep : ∀ k : ℕ, 29 ≤ k →
        (1 - 1 / (4 * ((k : ℝ) - 1))) / (1 - 1 / (4 * (k : ℝ))) ≤
          1 - 1 / (4 * (k : ℝ) ^ 2) := by
      intro k hk
      have hkR : (29 : ℝ) ≤ k := by exact_mod_cast hk
      have hden1 : 0 < 1 - 1 / (4 * (k : ℝ)) := by
        have : 1 / (4 * (k : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith
      rw [div_le_iff₀ hden1]
      have h4k : (4 : ℝ) * (k : ℝ) ≠ 0 := by positivity
      have h4k1 : (4 : ℝ) * ((k : ℝ) - 1) ≠ 0 := by linarith
      have h4k2 : (4 : ℝ) * (k : ℝ) ^ 2 ≠ 0 := by positivity
      have h1 : 1 - 1 / (4 * ((k : ℝ) - 1)) = (4 * (k : ℝ) - 5) / (4 * ((k : ℝ) - 1)) := by
        rw [show (4 * (k : ℝ) - 5) = 4 * ((k : ℝ) - 1) - 1 by ring, sub_div, div_self h4k1]
      have h2 : 1 - 1 / (4 * (k : ℝ)) = (4 * (k : ℝ) - 1) / (4 * (k : ℝ)) := by
        rw [sub_div, div_self h4k]
      have h3 : 1 - 1 / (4 * (k : ℝ) ^ 2) = (4 * (k : ℝ) ^ 2 - 1) / (4 * (k : ℝ) ^ 2) := by
        rw [sub_div, div_self h4k2]
      rw [h1, h2, h3, div_mul_div_comm, div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith
    have htele : ∏ k ∈ Icc 29 N,
        ((1 - 1 / (4 * ((k : ℝ) - 1))) / (1 - 1 / (4 * (k : ℝ)))) =
        (1 - 1 / (4 * (28 : ℝ))) / (1 - 1 / (4 * (N : ℝ))) := by
      clear hsub hmono hle1 hS hne S
      induction N, hN using Nat.le_induction with
      | base => simp; norm_num
      | succ n hn ih =>
        rw [Finset.prod_Icc_succ_top (by omega), ih]
        have hpos : 0 < 1 - 1 / (4 * (n : ℝ)) := by
          have hnR : (29 : ℝ) ≤ n := by exact_mod_cast hn
          have : 1 / (4 * (n : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
          linarith
        have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
        rw [hcast, div_mul_div_cancel₀ hpos.ne']
    have hprod_le : (1 - 1 / (4 * (28 : ℝ))) / (1 - 1 / (4 * (N : ℝ))) ≤
        ∏ k ∈ Icc 29 N, (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
      rw [← htele]
      refine Finset.prod_le_prod (fun k hk ↦ ?_) (fun k hk ↦ hstep k (mem_Icc.mp hk).1)
      have hkR : (29 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      apply div_nonneg
      · have : 1 / (4 * ((k : ℝ) - 1)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith
      · have : 1 / (4 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        linarith
    have hN_ge : (111 : ℝ) / 112 ≤ (1 - 1 / (4 * (28 : ℝ))) / (1 - 1 / (4 * (N : ℝ))) := by
      have hNR : (29 : ℝ) ≤ N := by exact_mod_cast hN
      have hden : 0 < 1 - 1 / (4 * (N : ℝ)) := by
        have : 1 / (4 * (N : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
        linarith
      have hden_le : 1 - 1 / (4 * (N : ℝ)) ≤ 1 := by
        have : 0 ≤ 1 / (4 * (N : ℝ)) := by positivity
        linarith
      rw [le_div_iff₀ hden]
      nlinarith
    exact hN_ge.trans (hprod_le.trans hmono)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]; norm_num

/-- Telescoping upper bound for `∏_{k ∈ S} ((4 k^2 + 1) / (4 k^2 - 1))` over `k ≥ 29`. -/
lemma prod_ratio_abs_le (S : Finset ℕ) (hS : ∀ k ∈ S, 29 ≤ k) :
    ∏ k ∈ S, ((4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1)) ≤ 57 / 56 := by
  by_cases hne : S.Nonempty
  · obtain ⟨N, hN, hsub⟩ : ∃ N, 29 ≤ N ∧ S ⊆ Icc 29 N :=
      ⟨S.max' hne, hS _ (S.max'_mem hne), fun k hk ↦ mem_Icc.mpr ⟨hS k hk, S.le_max' k hk⟩⟩
    have hge1 : ∀ k ∈ Icc 29 N, 1 ≤ (4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1) := by
      intro k hk
      have hkR : (29 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      rw [one_le_div (by nlinarith)]; linarith
    have hmono : ∏ k ∈ S, ((4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1)) ≤
        ∏ k ∈ Icc 29 N, ((4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1)) :=
      prod_subset_le_of_one_le hsub hge1
    have hstep : ∀ k : ℕ, 29 ≤ k →
        (4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1) ≤
          (1 - 1 / (2 * (k : ℝ) + 1)) / (1 - 1 / (2 * (k : ℝ) - 1)) := by
      intro k hk
      have hkR : (29 : ℝ) ≤ k := by exact_mod_cast hk
      have h2k1 : (2 : ℝ) * (k : ℝ) + 1 ≠ 0 := by linarith
      have h2km1 : (2 : ℝ) * (k : ℝ) - 1 ≠ 0 := by linarith
      have hnum : 1 - 1 / (2 * (k : ℝ) + 1) = (2 * (k : ℝ)) / (2 * (k : ℝ) + 1) := by
        field_simp [h2k1]; ring
      have hden : 1 - 1 / (2 * (k : ℝ) - 1) = (2 * (k : ℝ) - 2) / (2 * (k : ℝ) - 1) := by
        field_simp [h2km1]; ring
      rw [hnum, hden, div_div_div_eq]
      rw [div_le_div_iff₀ (by nlinarith) (by nlinarith)]
      nlinarith
    have htele : ∏ k ∈ Icc 29 N,
        ((1 - 1 / (2 * (k : ℝ) + 1)) / (1 - 1 / (2 * (k : ℝ) - 1))) =
        (1 - 1 / (2 * (N : ℝ) + 1)) / (1 - 1 / (57 : ℝ)) := by
      clear hsub hmono hge1 hS hne S
      induction N, hN using Nat.le_induction with
      | base => simp; norm_num
      | succ n hn ih =>
        rw [Finset.prod_Icc_succ_top (by omega), ih]
        have hnR : (29 : ℝ) ≤ n := by exact_mod_cast hn
        have hpos : 0 < 1 - 1 / (2 * (n : ℝ) + 1) := by
          have : 1 / (2 * (n : ℝ) + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
          linarith
        have hcast : 2 * ((n + 1 : ℕ) : ℝ) - 1 = 2 * (n : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        field_simp [hpos.ne']
    have hprod_le : ∏ k ∈ Icc 29 N, ((4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1)) ≤
        (1 - 1 / (2 * (N : ℝ) + 1)) / (1 - 1 / (57 : ℝ)) := by
      rw [← htele]
      refine Finset.prod_le_prod (fun k hk ↦ ?_) (fun k hk ↦ hstep k (mem_Icc.mp hk).1)
      have hkR : (29 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      exact div_nonneg (by nlinarith) (by nlinarith)
    have hN_le : (1 - 1 / (2 * (N : ℝ) + 1)) / (1 - 1 / (57 : ℝ)) ≤ 57 / 56 := by
      have hNR : (29 : ℝ) ≤ N := by exact_mod_cast hN
      have h1 : 1 - 1 / (2 * (N : ℝ) + 1) ≤ 1 := by
        have : 0 ≤ 1 / (2 * (N : ℝ) + 1) := by positivity
        linarith
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - 1 / 57)]
      linarith
    exact hmono.trans (hprod_le.trans hN_le)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]; norm_num

/-- For `p ≥ 101`, `1 + 1 / (√p - 1) ≤ p ^ (1 / 32 : ℝ)`. -/
lemma div_factor_le_rpow {p : ℕ} (hp : 101 ≤ p) :
    1 + 1 / (Real.sqrt p - 1) ≤ (p : ℝ) ^ ((1 : ℝ) / 32) := by
  have hpR : (101 : ℝ) ≤ p := by exact_mod_cast hp
  have hsp : 10 < Real.sqrt p := Real.lt_sqrt_of_sq_lt (by linarith)
  have hlog : (4 : ℝ) ≤ Real.log p := by
    have h1 : Real.exp 4 ≤ 101 := by
      have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h4]
      calc (Real.exp 1) ^ 4 ≤ (3 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 4
        _ ≤ 101 := by norm_num
    rw [← Real.log_exp 4]
    exact Real.log_le_log (Real.exp_pos 4) (h1.trans hpR)
  have hinv : 1 / (Real.sqrt p - 1) ≤ Real.log p / 32 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith
  calc 1 + 1 / (Real.sqrt p - 1)
      ≤ Real.exp (1 / (Real.sqrt p - 1)) := by linarith [Real.add_one_le_exp (1 / (Real.sqrt p - 1))]
    _ ≤ Real.exp (Real.log p / 32) := Real.exp_le_exp.mpr hinv
    _ = (p : ℝ) ^ ((1 : ℝ) / 32) := by
        rw [Real.rpow_def_of_pos (by linarith)]; ring_nf

/-- Telescoping bound for the `p ≥ 201` (`k ≥ 100`) `p ∤ m` sqrt-ratio tail:
`∏_{k ∈ S} ((1 + 1 / (2k * (√(2k+1) - 1))) / (1 - 1 / (4k^2))) ≤ 100 / 91`. -/
lemma prod_sqrt_ndiv_tail_le (S : Finset ℕ) (hS : ∀ k ∈ S, 100 ≤ k) :
    ∏ k ∈ S, ((1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
      (1 - 1 / (4 * (k : ℝ) ^ 2))) ≤ 100 / 91 := by
  by_cases hne : S.Nonempty
  · obtain ⟨N, hN, hsub⟩ : ∃ N, 100 ≤ N ∧ S ⊆ Icc 100 N :=
      ⟨S.max' hne, hS _ (S.max'_mem hne), fun k hk ↦ mem_Icc.mpr ⟨hS k hk, S.le_max' k hk⟩⟩
    have hge1 : ∀ k ∈ Icc 100 N,
        1 ≤ (1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
          (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
      intro k hk
      have hkR : (100 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
      have hsp : 14 < Real.sqrt (2 * (k : ℝ) + 1) := Real.lt_sqrt_of_sq_lt (by linarith)
      have hden : 0 < 1 - 1 / (4 * (k : ℝ) ^ 2) := by
        have : 1 / (4 * (k : ℝ) ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
        linarith
      rw [one_le_div hden]
      have ha : 0 ≤ 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1)) := by
        apply div_nonneg zero_le_one; nlinarith
      have hb : 0 ≤ 1 / (4 * (k : ℝ) ^ 2) := by positivity
      linarith
    have hmono : ∏ k ∈ S, ((1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
          (1 - 1 / (4 * (k : ℝ) ^ 2))) ≤
        ∏ k ∈ Icc 100 N, ((1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
          (1 - 1 / (4 * (k : ℝ) ^ 2))) :=
      prod_subset_le_of_one_le hsub hge1
    have hterm_le : ∀ k : ℕ, 100 ≤ k →
        (1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
          (1 - 1 / (4 * (k : ℝ) ^ 2)) ≤
          Real.exp ((85 / 100 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ))) := by
      intro k hk
      have hkR : (100 : ℝ) ≤ k := by exact_mod_cast hk
      have hsk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
      have hsk_ge : (10 : ℝ) ≤ Real.sqrt (k : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
      have hsk1 : 0 < Real.sqrt ((k : ℝ) - 1) := Real.sqrt_pos.mpr (by linarith)
      have hsp : 14 < Real.sqrt (2 * (k : ℝ) + 1) := Real.lt_sqrt_of_sq_lt (by linarith)
      have hden : 0 < 1 - 1 / (4 * (k : ℝ) ^ 2) := by
        have : 1 / (4 * (k : ℝ) ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
        linarith
      have hdiff_ge : 1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ)) ≤
          1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ) := by
        have h1 : Real.sqrt ((k : ℝ) - 1) ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt (by linarith)
        have hsq : Real.sqrt (k : ℝ) ^ 2 - Real.sqrt ((k : ℝ) - 1) ^ 2 = 1 := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
        have hdiff_eq : 1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ) =
            1 / (Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) *
              (Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1))) := by
          field_simp [hsk.ne', hsk1.ne']
          linarith [hsq]
        rw [hdiff_eq]
        apply one_div_le_one_div_of_le (by positivity)
        have hprod1 : Real.sqrt ((k : ℝ) - 1) * Real.sqrt (k : ℝ) ≤ (k : ℝ) := by
          nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ k)]
        have hsum1 : Real.sqrt (k : ℝ) + Real.sqrt ((k : ℝ) - 1) ≤ 2 * Real.sqrt (k : ℝ) := by
          linarith
        nlinarith
      have hsqrt_cmp : (13 / 5 : ℝ) * Real.sqrt (k : ℝ) ≤ 2 * (Real.sqrt (2 * (k : ℝ) + 1) - 1) := by
        have h1 : (13 / 10 : ℝ) * Real.sqrt (k : ℝ) + 1 ≤ Real.sqrt (2 * (k : ℝ) + 1) := by
          apply Real.le_sqrt_of_sq_le
          nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ k)]
        linarith
      have hden2_pos : 0 < (2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1) := by nlinarith
      have ha_le : 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1)) ≤
          (5 / 13 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        rw [div_le_div_iff₀ hden2_pos (by positivity)]
        nlinarith
      have hb_le : 1 / (4 * (k : ℝ) ^ 2) ≤ (1 / 40 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hksq : (k : ℝ) = Real.sqrt (k : ℝ) ^ 2 := (Real.sq_sqrt (by linarith)).symm
        nlinarith [hksq]
      have hden_ge : (999 / 1000 : ℝ) ≤ 1 - 1 / (4 * (k : ℝ) ^ 2) := by
        have : 1 / (4 * (k : ℝ) ^ 2) ≤ 1 / 1000 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        linarith
      have hquot : (1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
          (1 - 1 / (4 * (k : ℝ) ^ 2)) ≤
          1 + (85 / 100 : ℝ) * (1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ))) := by
        rw [div_le_iff₀ hden]
        have hinv_pos : 0 < 1 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by positivity
        have hhalf : 1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ)) =
            (1 / 2 : ℝ) * (1 / ((k : ℝ) * Real.sqrt (k : ℝ))) := by ring
        have hsum_ab : 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1)) +
            1 / (4 * (k : ℝ) ^ 2) ≤
            (999 / 1000 : ℝ) * ((85 / 100 : ℝ) * (1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ)))) := by
          rw [hhalf]
          have h1 : (5 / 13 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) +
              (1 / 40 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) =
              (213 / 520 : ℝ) * (1 / ((k : ℝ) * Real.sqrt (k : ℝ))) := by ring
          nlinarith
        nlinarith
      calc (1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
            (1 - 1 / (4 * (k : ℝ) ^ 2))
          ≤ 1 + (85 / 100 : ℝ) * (1 / (2 * (k : ℝ) * Real.sqrt (k : ℝ))) := hquot
        _ ≤ 1 + (85 / 100 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)) := by
            linarith
        _ ≤ Real.exp ((85 / 100 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ))) := by
            linarith [Real.add_one_le_exp ((85 / 100 : ℝ) *
              (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ)))]
    have hprod_le : ∏ k ∈ Icc 100 N,
        ((1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
          (1 - 1 / (4 * (k : ℝ) ^ 2))) ≤
        Real.exp ((85 / 100 : ℝ) * (1 / Real.sqrt 99 - 1 / Real.sqrt (N : ℝ))) := by
      have htele : ∑ k ∈ Icc 100 N,
          ((85 / 100 : ℝ) * (1 / Real.sqrt ((k : ℝ) - 1) - 1 / Real.sqrt (k : ℝ))) =
          (85 / 100 : ℝ) * (1 / Real.sqrt 99 - 1 / Real.sqrt (N : ℝ)) := by
        rw [← Finset.mul_sum]
        congr 1
        clear hsub hmono hge1 hS hne S
        induction N, hN using Nat.le_induction with
        | base => simp; norm_num
        | succ n hn ih =>
          rw [Finset.sum_Icc_succ_top (by omega), ih]
          have hcast : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
          rw [hcast]; ring
      rw [← htele, Real.exp_sum]
      exact Finset.prod_le_prod (fun k hk ↦ (zero_le_one.trans (hge1 k hk)))
        (fun k hk ↦ hterm_le k (mem_Icc.mp hk).1)
    have hexp_le : Real.exp ((85 / 100 : ℝ) * (1 / Real.sqrt 99 - 1 / Real.sqrt (N : ℝ))) ≤
        100 / 91 := by
      have hs99 : (99 / 10 : ℝ) ≤ Real.sqrt 99 := Real.le_sqrt_of_sq_le (by norm_num)
      have hinv99 : 1 / Real.sqrt 99 ≤ 10 / 99 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hinvN : 0 ≤ 1 / Real.sqrt (N : ℝ) := by positivity
      have hx : (85 / 100 : ℝ) * (1 / Real.sqrt 99 - 1 / Real.sqrt (N : ℝ)) ≤ 9 / 100 := by
        nlinarith
      have h1 : Real.exp (9 / 100 : ℝ) ≤ 100 / 91 := by
        have hneg : (91 / 100 : ℝ) ≤ Real.exp (-(9 / 100 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(9 / 100 : ℝ))]
        have hmul : (91 / 100 : ℝ) * Real.exp (9 / 100 : ℝ) ≤ 1 := by
          calc (91 / 100 : ℝ) * Real.exp (9 / 100 : ℝ)
              ≤ Real.exp (-(9 / 100 : ℝ)) * Real.exp (9 / 100 : ℝ) :=
                mul_le_mul_of_nonneg_right hneg (Real.exp_pos _).le
            _ = 1 := by rw [← Real.exp_add]; simp
        linarith
      exact (Real.exp_le_exp.mpr hx).trans h1
    exact hmono.trans (hprod_le.trans hexp_le)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]; norm_num

/-- Local weight `w m p i` matching `H4` definitionally. -/
private noncomputable def wFn (m p i : ℕ) : ℝ :=
  if i = 0 then (1 : ℝ)
  else (if p ∣ 2 * m then (1 : ℝ) else -1 / ((p : ℝ) - 1)) / (p : ℝ) ^ i

private noncomputable def Sw (m p e : ℕ) : ℝ :=
  ∑ i ∈ range (e + 1), wFn m p i

private noncomputable def Sabs (m p e : ℕ) : ℝ :=
  ∑ i ∈ range (e + 1), |wFn m p i|

private noncomputable def Ssqrt (m p e : ℕ) : ℝ :=
  ∑ i ∈ range (e + 1), |wFn m p i| * Real.sqrt ((p : ℝ) ^ i)

/-- Factorial prime-power divisibility implies `k ≤ D!.factorization p`. -/
private lemma le_factorization_factorial {D p k : ℕ} (hp : p.Prime) (hk : p ^ k ≤ D) :
    k ≤ D.factorial.factorization p := by
  have hdvd : p ^ k ∣ D.factorial := Nat.dvd_factorial (pow_pos hp.pos k) hk
  exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero D)).mp hdvd

private lemma mem_primeFactors_factorial {D p : ℕ} (hp : p.Prime) (hD : p ≤ D) :
    p ∈ D.factorial.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, Nat.dvd_factorial hp.pos hD, Nat.factorial_ne_zero D⟩

/-- For `p = 2`, `wFn m 2 i = 1 / 2 ^ i`. -/
private lemma wFn_two (m i : ℕ) : wFn m 2 i = 1 / (2 : ℝ) ^ i := by
  unfold wFn
  split_ifs with hi hd
  · subst hi; norm_num
  · rfl
  · exact absurd (dvd_mul_right 2 m) hd

private lemma Sw_two_ge (m : ℕ) {e : ℕ} (he : 10 ≤ e) :
    (2047 : ℝ) / 1024 ≤ Sw m 2 e := by
  unfold Sw
  simp_rw [wFn_two]
  have h := local_two_w_ge he
  linarith

private lemma Sabs_two_eq (m e : ℕ) : Sabs m 2 e = Sw m 2 e := by
  unfold Sabs Sw
  refine sum_congr rfl fun i _ ↦ ?_
  rw [wFn_two, abs_of_nonneg (by positivity)]

private lemma Ssqrt_two_lt (m e : ℕ) : Ssqrt m 2 e < 2 + Real.sqrt 2 := by
  unfold Ssqrt
  simp only [Nat.cast_ofNat]
  have hcongr : ∑ i ∈ range (e + 1), |wFn m 2 i| * Real.sqrt ((2 : ℝ) ^ i) =
      ∑ i ∈ range (e + 1), (1 / (2 : ℝ) ^ i) * Real.sqrt ((2 : ℝ) ^ i) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [wFn_two, abs_of_nonneg (by positivity)]
  rw [hcongr]
  exact local_two_sqrt_lt e

/-- When `p ∣ 2 * m`, `wFn m p i = 1 / p ^ i`. -/
private lemma wFn_of_dvd {m p : ℕ} (hd : p ∣ 2 * m) (i : ℕ) :
    wFn m p i = 1 / (p : ℝ) ^ i := by
  unfold wFn
  split_ifs with hi
  · subst hi; simp
  · rfl

private lemma Sw_of_dvd_ge_one {m p : ℕ} (hd : p ∣ 2 * m) (e : ℕ) :
    1 ≤ Sw m p e := by
  unfold Sw
  rw [← Finset.sum_range_add_sum_Ico (f := fun i ↦ wFn m p i) (show 1 ≤ e + 1 by omega)]
  have h0 : ∑ i ∈ range 1, wFn m p i = 1 := by simp [wFn]
  have hnn : 0 ≤ ∑ i ∈ Ico 1 (e + 1), wFn m p i :=
    sum_nonneg fun i _ ↦ by rw [wFn_of_dvd hd]; positivity
  linarith

private lemma Sw_of_dvd_ge_five {m p : ℕ} (hd : p ∣ 2 * m) {e : ℕ} (he : 4 ≤ e) :
    1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4 ≤ Sw m p e := by
  unfold Sw
  have hsub : range 5 ⊆ range (e + 1) := range_mono (by omega)
  have hle : ∑ i ∈ range 5, wFn m p i ≤ ∑ i ∈ range (e + 1), wFn m p i :=
    sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ by rw [wFn_of_dvd hd]; positivity
  have h5 : ∑ i ∈ range 5, wFn m p i =
      1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4 := by
    simp_rw [wFn_of_dvd hd]
    simp [Finset.sum_range_succ]
  linarith

private lemma Sabs_of_dvd_eq {m p : ℕ} (hd : p ∣ 2 * m) (e : ℕ) :
    Sabs m p e = Sw m p e := by
  unfold Sabs Sw
  refine sum_congr rfl fun i _ ↦ ?_
  rw [wFn_of_dvd hd, abs_of_nonneg (by positivity)]

private lemma Ssqrt_of_dvd_lt {m p : ℕ} (hp : 3 ≤ p) (hd : p ∣ 2 * m) (e : ℕ) :
    Ssqrt m p e < 1 + 1 / (Real.sqrt p - 1) := by
  unfold Ssqrt
  rw [← Finset.sum_range_add_sum_Ico (f := fun i ↦ |wFn m p i| * Real.sqrt ((p : ℝ) ^ i))
    (show 1 ≤ e + 1 by omega)]
  have h0 : ∑ i ∈ range 1, |wFn m p i| * Real.sqrt ((p : ℝ) ^ i) = 1 := by simp [wFn]
  have htail : ∑ i ∈ Ico 1 (e + 1), |wFn m p i| * Real.sqrt ((p : ℝ) ^ i) =
      ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) * Real.sqrt ((p : ℝ) ^ i) := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [wFn_of_dvd hd, abs_of_nonneg (by positivity)]
  rw [h0, htail]
  linarith [sum_Ico_inv_sqrt_prime_lt hp e]

/-- When `¬ (p ∣ 2 * m)` and `i ≥ 1`, `wFn m p i = -(1 / (p - 1)) * (1 / p ^ i)`. -/
private lemma wFn_of_not_dvd {m p i : ℕ} (hnd : ¬ (p ∣ 2 * m)) (hi : i ≠ 0) :
    wFn m p i = -(1 / ((p : ℝ) - 1)) * (1 / (p : ℝ) ^ i) := by
  unfold wFn
  rw [if_neg hi, if_neg hnd]
  ring

private lemma Sw_of_not_dvd_gt {m p : ℕ} (hp : 3 ≤ p) (hnd : ¬ (p ∣ 2 * m)) (e : ℕ) :
    1 - 1 / ((p : ℝ) - 1) ^ 2 < Sw m p e := by
  unfold Sw
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  rw [← Finset.sum_range_add_sum_Ico (f := fun i ↦ wFn m p i) (show 1 ≤ e + 1 by omega)]
  have h0 : ∑ i ∈ range 1, wFn m p i = 1 := by simp [wFn]
  have htail : ∑ i ∈ Ico 1 (e + 1), wFn m p i =
      -(1 / ((p : ℝ) - 1)) * ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    exact wFn_of_not_dvd hnd (by have := (mem_Ico.mp hi).1; omega)
  rw [h0, htail]
  have hlt := sum_Ico_inv_prime_lt hp e
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hpos : (0 : ℝ) < 1 / ((p : ℝ) - 1) := div_pos zero_lt_one hp1
  have hmul : (1 / ((p : ℝ) - 1)) * ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) <
      (1 / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) := mul_lt_mul_of_pos_left hlt hpos
  have hsq : (1 / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) = 1 / ((p : ℝ) - 1) ^ 2 := by
    rw [one_div_mul_one_div, sq]
  linarith

private lemma Sabs_of_not_dvd_lt {m p : ℕ} (hp : 3 ≤ p) (hnd : ¬ (p ∣ 2 * m)) (e : ℕ) :
    Sabs m p e < 1 + 1 / ((p : ℝ) - 1) ^ 2 := by
  unfold Sabs
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [← Finset.sum_range_add_sum_Ico (f := fun i ↦ |wFn m p i|) (show 1 ≤ e + 1 by omega)]
  have h0 : ∑ i ∈ range 1, |wFn m p i| = 1 := by simp [wFn]
  have htail : ∑ i ∈ Ico 1 (e + 1), |wFn m p i| =
      (1 / ((p : ℝ) - 1)) * ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [wFn_of_not_dvd hnd (by have := (mem_Ico.mp hi).1; omega), abs_mul, abs_neg,
      abs_of_nonneg (div_nonneg zero_le_one hp1.le),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ) ^ i)]
  rw [h0, htail]
  have hlt := sum_Ico_inv_prime_lt hp e
  have hpos : (0 : ℝ) < 1 / ((p : ℝ) - 1) := div_pos zero_lt_one hp1
  have hmul : (1 / ((p : ℝ) - 1)) * ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) <
      (1 / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) := mul_lt_mul_of_pos_left hlt hpos
  have hsq : (1 / ((p : ℝ) - 1)) * (1 / ((p : ℝ) - 1)) = 1 / ((p : ℝ) - 1) ^ 2 := by
    rw [one_div_mul_one_div, sq]
  linarith

private lemma Ssqrt_of_not_dvd_lt {m p : ℕ} (hp : 3 ≤ p) (hnd : ¬ (p ∣ 2 * m)) (e : ℕ) :
    Ssqrt m p e < 1 + 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) := by
  unfold Ssqrt
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [← Finset.sum_range_add_sum_Ico (f := fun i ↦ |wFn m p i| * Real.sqrt ((p : ℝ) ^ i))
    (show 1 ≤ e + 1 by omega)]
  have h0 : ∑ i ∈ range 1, |wFn m p i| * Real.sqrt ((p : ℝ) ^ i) = 1 := by simp [wFn]
  have htail : ∑ i ∈ Ico 1 (e + 1), |wFn m p i| * Real.sqrt ((p : ℝ) ^ i) =
      (1 / ((p : ℝ) - 1)) * ∑ i ∈ Ico 1 (e + 1), (1 / (p : ℝ) ^ i) * Real.sqrt ((p : ℝ) ^ i) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [wFn_of_not_dvd hnd (by have := (mem_Ico.mp hi).1; omega), abs_mul, abs_neg,
      abs_of_nonneg (div_nonneg zero_le_one hp1.le),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ) ^ i), mul_assoc]
  rw [h0, htail]
  have hlt := sum_Ico_inv_sqrt_prime_lt hp e
  have hpos : (0 : ℝ) < 1 / ((p : ℝ) - 1) := div_pos zero_lt_one hp1
  have hmul := mul_lt_mul_of_pos_left hlt hpos
  have heq : (1 / ((p : ℝ) - 1)) * (1 / (Real.sqrt p - 1)) =
      1 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) := one_div_mul_one_div _ _
  linarith

/-- Unified lower bound `1 - 1 / (p - 1)^2 ≤ Sw m p e` for every odd `p ≥ 3`. -/
private lemma Sw_odd_ge {m p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    1 - 1 / ((p : ℝ) - 1) ^ 2 ≤ Sw m p e := by
  by_cases hd : p ∣ 2 * m
  · have h1 := Sw_of_dvd_ge_one hd e
    have hnn : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
    linarith
  · exact (Sw_of_not_dvd_gt hp hd e).le

private lemma Sw_odd_pos {m p : ℕ} (hp : 3 ≤ p) (e : ℕ) : 0 < Sw m p e := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
  linarith [Sw_odd_ge (m := m) hp e]

/-- Unified upper bound `Sabs m p e / Sw m p e ≤ ((p - 1)^2 + 1) / ((p - 1)^2 - 1)` for `p ≥ 3`. -/
private lemma Sabs_div_Sw_le {m p : ℕ} (hp : 3 ≤ p) (e : ℕ) :
    Sabs m p e / Sw m p e ≤ (((p : ℝ) - 1) ^ 2 + 1) / (((p : ℝ) - 1) ^ 2 - 1) := by
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hSw : 0 < Sw m p e := Sw_odd_pos hp e
  by_cases hd : p ∣ 2 * m
  · rw [Sabs_of_dvd_eq hd e, div_self hSw.ne']
    rw [one_le_div (by nlinarith)]; linarith
  · have hnum := (Sabs_of_not_dvd_lt hp hd e).le
    have hden := (Sw_of_not_dvd_gt hp hd e).le
    have hden_pos : (0 : ℝ) < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
      linarith
    have h1 : Sabs m p e / Sw m p e ≤ (1 + 1 / ((p : ℝ) - 1) ^ 2) / (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
      div_le_div₀ (by positivity) hnum hden_pos hden
    have heq : (1 + 1 / ((p : ℝ) - 1) ^ 2) / (1 - 1 / ((p : ℝ) - 1) ^ 2) =
        (((p : ℝ) - 1) ^ 2 + 1) / (((p : ℝ) - 1) ^ 2 - 1) := by
      have hne : ((p : ℝ) - 1) ^ 2 ≠ 0 := by nlinarith
      have h1' : 1 + 1 / ((p : ℝ) - 1) ^ 2 = (((p : ℝ) - 1) ^ 2 + 1) / ((p : ℝ) - 1) ^ 2 := by
        rw [add_div, div_self hne]
      have h2' : 1 - 1 / ((p : ℝ) - 1) ^ 2 = (((p : ℝ) - 1) ^ 2 - 1) / ((p : ℝ) - 1) ^ 2 := by
        rw [sub_div, div_self hne]
      rw [h1', h2', div_div_div_cancel_right₀ hne]
    linarith

/-- Odd prime bijection `p ↦ (p - 1) / 2`. -/
private lemma half_sub_one_inj {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) :
    Set.InjOn (fun p ↦ (p - 1) / 2) (S : Set ℕ) := by
  intro p hp q hq heq
  dsimp only at heq
  have hp_odd : p % 2 = 1 := (hS p hp).1.eq_two_or_odd.resolve_left (by have := (hS p hp).2; omega)
  have hq_odd : q % 2 = 1 := (hS q hq).1.eq_two_or_odd.resolve_left (by have := (hS q hq).2; omega)
  omega

private lemma odd_prime_sub_one_eq {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    ((p : ℝ) - 1) = 2 * (((p - 1) / 2 : ℕ) : ℝ) := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hnat : p - 1 = 2 * ((p - 1) / 2) := by omega
  have hcast : ((p - 1 : ℕ) : ℝ) = 2 * (((p - 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hcast
  exact hcast

private lemma odd_prime_eq_two_mul_add_one {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    (p : ℝ) = 2 * (((p - 1) / 2 : ℕ) : ℝ) + 1 := by
  linarith [odd_prime_sub_one_eq hp hp3]

/-- Small odd primes `3..53`. -/
private def small53Set : Finset ℕ :=
  {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53}

private lemma small53Set_eq_filter :
    small53Set = (Finset.Icc 3 58).filter Nat.Prime := by decide

private lemma small53_prod_lower :
    (2047 : ℝ) / 1024 * (∏ p ∈ small53Set, (1 - 1 / ((p : ℝ) - 1) ^ 2)) * (111 / 112) >
      131 / 100 := by
  simp only [small53Set, Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert,
    Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
  norm_num

private lemma small53_prod_abs_upper :
    (∏ p ∈ small53Set, ((((p : ℝ) - 1) ^ 2 + 1) / (((p : ℝ) - 1) ^ 2 - 1))) * (57 / 56) ≤
      217 / 100 := by
  simp only [small53Set, Finset.prod_insert, Finset.prod_singleton, Finset.mem_insert,
    Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
  norm_num

/-- Fast binary-exponentiation 32nd power in `ℕ` for kernel `decide`. -/
private def pow32 (x : ℕ) : ℕ :=
  let x2 := x * x
  let x4 := x2 * x2
  let x8 := x4 * x4
  let x16 := x8 * x8
  x16 * x16

private lemma pow32_eq (x : ℕ) : pow32 x = x ^ 32 := by
  dsimp [pow32]; ring

/-- Verified table `(p, s_num, r_num, ub_num)` for all 24 odd primes `3 ≤ p ≤ 97`. -/
private def small97Table : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (3, 1732, 1034, 22441),
    (5, 2236, 1051, 13775),
    (7, 2645, 1062, 12979),
    (11, 3316, 1077, 12086),
    (13, 3605, 1083, 11796),
    (17, 4123, 1092, 11379),
    (19, 4358, 1096, 11218),
    (23, 4795, 1102, 10968),
    (29, 5385, 1110, 10683),
    (31, 5567, 1113, 10599),
    (37, 6082, 1119, 10406),
    (41, 6403, 1123, 10296),
    (43, 6557, 1124, 10254),
    (47, 6855, 1127, 10168),
    (53, 7280, 1132, 10048),
    (59, 7681, 1135, 10029),
    (61, 7810, 1137, 10028),
    (67, 8185, 1140, 10024),
    (71, 8426, 1142, 10022),
    (73, 8544, 1143, 10021),
    (79, 8888, 1146, 10018),
    (83, 9110, 1148, 10017),
    (89, 9433, 1150, 10015),
    (97, 9848, 1153, 10013) ]

private def checkRow (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let p := t.1
  let s := t.2.1
  let r := t.2.2.1
  let ub := t.2.2.2
  let pm1 := p - 1
  let sw5_num := p ^ 4 + p ^ 3 + p ^ 2 + p + 1
  let p4 := p ^ 4
  decide (p.Prime ∧ 3 ≤ p ∧ p ≤ 97 ∧ 1000 < s ∧ 1000 < r ∧
    s * s ≤ p * 1000000 ∧
    pow32 r ≤ p * pow32 1000 ∧
    10000 * (pm1 * (s - 1000) + 1000) * pm1 ≤ ub * (s - 1000) * (pm1 * pm1 - 1) ∧
    10000 * s * p4 * 1000 ≤ ub * (s - 1000) * sw5_num * r)

private lemma small97Table_check : small97Table.all checkRow = true := by decide

private def small97Set : Finset ℕ := (small97Table.map Prod.fst).toFinset

private lemma small97Set_eq_filter :
    small97Set = (Finset.Icc 3 100).filter Nat.Prime := by decide

private lemma small97Table_nodup : (small97Table.map Prod.fst).Nodup := by decide

private def mid199Sieve : Finset ℕ :=
  (Finset.Icc 101 199).filter fun n ↦
    n % 2 ≠ 0 ∧ n % 3 ≠ 0 ∧ n % 5 ≠ 0 ∧ n % 7 ≠ 0 ∧ n % 11 ≠ 0 ∧ n % 13 ≠ 0

private lemma mid199Sieve_card : mid199Sieve.card = 21 := by decide

private lemma small97Table_prod_le :
    (small97Table.map (fun t ↦ (t.2.2.2 : ℝ) / 10000)).prod ≤ 1037 / 100 := by
  dsimp [small97Table]
  norm_num

/-- Helper: `r ^ 32 ≤ p` in `ℝ` implies `r ≤ p ^ (1 / 32 : ℝ)`. -/
private lemma le_rpow_inv32 {r p : ℝ} (hr : 0 ≤ r) (h : r ^ 32 ≤ p) :
    r ≤ p ^ ((1 : ℝ) / 32) := by
  have h1 : (r ^ (32 : ℕ)) ^ ((1 : ℝ) / 32) ≤ p ^ ((1 : ℝ) / 32) :=
    Real.rpow_le_rpow (pow_nonneg hr 32) h (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hr] at h1
  norm_num at h1
  exact h1

/-- Normalized local ratio for inequality 3. -/
private noncomputable def normRatio (m p e : ℕ) : ℝ :=
  Ssqrt m p e / (Sw m p e * (if p ∣ 2 * m then (p : ℝ) ^ ((1 : ℝ) / 32) else 1))

private lemma normRatio_nonneg {m p : ℕ} (e : ℕ) (hSw : 0 < Sw m p e) :
    0 ≤ normRatio m p e := by
  unfold normRatio Ssqrt
  apply div_nonneg
  · exact sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  · apply mul_nonneg hSw.le
    split_ifs
    · exact Real.rpow_nonneg (by positivity) _
    · norm_num

/-- Every verified row in `small97Table` bounds `normRatio m p e` when `4 ≤ e`. -/
private lemma normRatio_le_of_checkRow {t : ℕ × ℕ × ℕ × ℕ} (ht : checkRow t = true)
    (m : ℕ) {e : ℕ} (he : 4 ≤ e) :
    normRatio m t.1 e ≤ (t.2.2.2 : ℝ) / 10000 := by
  obtain ⟨p, s, r, ub⟩ := t
  simp only [checkRow, decide_eq_true_eq] at ht
  rcases ht with ⟨_, hp3, _, hs1000, hr1000, hs_sq, hr_pow, hndiv_nat, hdiv_nat⟩
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hsR : (1000 : ℝ) < s := by exact_mod_cast hs1000
  have hrR : (1000 : ℝ) < r := by exact_mod_cast hr1000
  have hs_le_sqrt : (s : ℝ) / 1000 ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    have hsqR : (s : ℝ) * (s : ℝ) ≤ (p : ℝ) * 1000000 := by exact_mod_cast hs_sq
    nlinarith only [hsqR]
  have hr_le_rpow : (r : ℝ) / 1000 ≤ (p : ℝ) ^ ((1 : ℝ) / 32) := by
    apply le_rpow_inv32 (by positivity)
    rw [pow32_eq, pow32_eq] at hr_pow
    have hrR32 : (r : ℝ) ^ 32 ≤ (p : ℝ) * (1000 : ℝ) ^ 32 := by exact_mod_cast hr_pow
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact hrR32
  clear hr_pow hs_sq
  have hs_gt1 : (1 : ℝ) < (s : ℝ) / 1000 := by linarith
  have hsqrt_sub : (s : ℝ) / 1000 - 1 ≤ Real.sqrt p - 1 := by linarith
  unfold normRatio
  by_cases hd : p ∣ 2 * m
  · rw [if_pos hd]
    have hnum : Ssqrt m p e ≤ 1 + 1 / ((s : ℝ) / 1000 - 1) := by
      have h1 := (Ssqrt_of_dvd_lt hp3 hd e).le
      have h2 : 1 / (Real.sqrt p - 1) ≤ 1 / ((s : ℝ) / 1000 - 1) :=
        one_div_le_one_div_of_le (by linarith) hsqrt_sub
      linarith
    have hsw : 1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4 ≤ Sw m p e :=
      Sw_of_dvd_ge_five hd he
    have hden : (1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4) *
        ((r : ℝ) / 1000) ≤ Sw m p e * (p : ℝ) ^ ((1 : ℝ) / 32) :=
      mul_le_mul hsw hr_le_rpow (by positivity) (by linarith [Sw_of_dvd_ge_one hd e])
    have hstep1 : Ssqrt m p e / (Sw m p e * (p : ℝ) ^ ((1 : ℝ) / 32)) ≤
        (1 + 1 / ((s : ℝ) / 1000 - 1)) /
          ((1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4) *
            ((r : ℝ) / 1000)) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    have hstep2 : (1 + 1 / ((s : ℝ) / 1000 - 1)) /
        ((1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4) *
          ((r : ℝ) / 1000)) ≤ (ub : ℝ) / 10000 := by
      have hdivR : (10000 : ℝ) * (s : ℝ) * (p : ℝ) ^ 4 * 1000 ≤
          (ub : ℝ) * ((s : ℝ) - 1000) *
            ((p : ℝ) ^ 4 + (p : ℝ) ^ 3 + (p : ℝ) ^ 2 + (p : ℝ) + 1) * (r : ℝ) := by
        have hcast : ((10000 * s * p ^ 4 * 1000 : ℕ) : ℝ) ≤
            ((ub * (s - 1000) * (p ^ 4 + p ^ 3 + p ^ 2 + p + 1) * r : ℕ) : ℝ) := by
          exact_mod_cast hdiv_nat
        push_cast [Nat.cast_sub (by omega : 1000 ≤ s)] at hcast
        linarith
      have hlhs : 1 + 1 / ((s : ℝ) / 1000 - 1) = (s : ℝ) / ((s : ℝ) - 1000) := by
        have hne : (s : ℝ) - 1000 ≠ 0 := by linarith
        field_simp [hne]; ring
      have hsw_eq : 1 + 1 / (p : ℝ) + 1 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 + 1 / (p : ℝ) ^ 4 =
          ((p : ℝ) ^ 4 + (p : ℝ) ^ 3 + (p : ℝ) ^ 2 + (p : ℝ) + 1) / (p : ℝ) ^ 4 := by
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        field_simp [hp0]
      rw [hlhs, hsw_eq, div_mul_div_comm, div_div_div_eq,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hstep1.trans hstep2
  · rw [if_neg hd, mul_one]
    clear hdiv_nat
    have hnum : Ssqrt m p e ≤ 1 + 1 / (((p : ℝ) - 1) * ((s : ℝ) / 1000 - 1)) := by
      have h1 := (Ssqrt_of_not_dvd_lt hp3 hd e).le
      have h2 : 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) ≤
          1 / (((p : ℝ) - 1) * ((s : ℝ) / 1000 - 1)) := by
        apply one_div_le_one_div_of_le (by nlinarith only [hpR, hs_gt1])
        exact mul_le_mul_of_nonneg_left hsqrt_sub (by linarith)
      linarith
    have hden_pos : (0 : ℝ) < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by nlinarith only [hpR]) (by norm_num)]; nlinarith only [hpR]
      linarith
    have hnum_nn : 0 ≤ 1 + 1 / (((p : ℝ) - 1) * ((s : ℝ) / 1000 - 1)) := by
      have : 0 ≤ 1 / (((p : ℝ) - 1) * ((s : ℝ) / 1000 - 1)) :=
        div_nonneg zero_le_one (by nlinarith only [hpR, hs_gt1])
      linarith
    have hstep1 : Ssqrt m p e / Sw m p e ≤
        (1 + 1 / (((p : ℝ) - 1) * ((s : ℝ) / 1000 - 1))) / (1 - 1 / ((p : ℝ) - 1) ^ 2) :=
      div_le_div₀ hnum_nn hnum hden_pos (Sw_of_not_dvd_gt hp3 hd e).le
    have hstep2 : (1 + 1 / (((p : ℝ) - 1) * ((s : ℝ) / 1000 - 1))) /
        (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤ (ub : ℝ) / 10000 := by
      have hndivR : (10000 : ℝ) * (((p : ℝ) - 1) * ((s : ℝ) - 1000) + 1000) * ((p : ℝ) - 1) ≤
          (ub : ℝ) * ((s : ℝ) - 1000) * (((p : ℝ) - 1) * ((p : ℝ) - 1) - 1) := by
        have hcast : ((10000 * ((p - 1) * (s - 1000) + 1000) * (p - 1) : ℕ) : ℝ) ≤
            ((ub * (s - 1000) * ((p - 1) * (p - 1) - 1) : ℕ) : ℝ) := by
          exact_mod_cast hndiv_nat
        have hpm1 : 1 ≤ (p - 1) * (p - 1) := Nat.mul_pos (by omega) (by omega)
        push_cast [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1000 ≤ s),
          Nat.cast_sub hpm1] at hcast
        linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      have hsne : (s : ℝ) - 1000 ≠ 0 := by linarith
      have hnum_eq : 1 + 1 / (((p : ℝ) - 1) * ((s : ℝ) / 1000 - 1)) =
          (((p : ℝ) - 1) * ((s : ℝ) - 1000) + 1000) / (((p : ℝ) - 1) * ((s : ℝ) - 1000)) := by
        field_simp [hp1, hsne]
      have hden_eq : 1 - 1 / ((p : ℝ) - 1) ^ 2 = (((p : ℝ) - 1) ^ 2 - 1) / ((p : ℝ) - 1) ^ 2 := by
        field_simp [hp1]
      have hden_pos2 : 0 < ((p : ℝ) - 1) * ((s : ℝ) - 1000) * (((p : ℝ) - 1) ^ 2 - 1) := by
        have ha : (0 : ℝ) < ((p : ℝ) - 1) * ((s : ℝ) - 1000) := mul_pos (by linarith) (by linarith)
        have hb : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 - 1 := by nlinarith only [hpR]
        exact mul_pos ha hb
      rw [hnum_eq, hden_eq, div_div_div_eq, div_le_div_iff₀ hden_pos2 (by norm_num)]
      have hfactor : (((p : ℝ) - 1) * ((s : ℝ) - 1000) + 1000) * ((p : ℝ) - 1) ^ 2 * 10000 =
          ((p : ℝ) - 1) * (10000 * (((p : ℝ) - 1) * ((s : ℝ) - 1000) + 1000) * ((p : ℝ) - 1)) := by
        ring
      have hfactor2 : (ub : ℝ) * (((p : ℝ) - 1) * ((s : ℝ) - 1000) * (((p : ℝ) - 1) ^ 2 - 1)) =
          ((p : ℝ) - 1) * ((ub : ℝ) * ((s : ℝ) - 1000) * (((p : ℝ) - 1) * ((p : ℝ) - 1) - 1)) := by
        ring
      rw [hfactor, hfactor2]
      exact mul_le_mul_of_nonneg_left hndivR (by linarith)
    exact hstep1.trans hstep2

/-- For `p ≥ 101`, `normRatio m p e` is bounded by the `p ∤ 2m` ratio (using `div_factor_le_rpow`). -/
private lemma normRatio_le_ndiv {m p : ℕ} (hp : 101 ≤ p) (e : ℕ) :
    normRatio m p e ≤
      (1 + 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1))) / (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
  have hp3 : 3 ≤ p := by omega
  have hpR : (101 : ℝ) ≤ p := by exact_mod_cast hp
  have hsp : 10 < Real.sqrt p := Real.lt_sqrt_of_sq_lt (by linarith)
  have hden_pos : (0 : ℝ) < 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
    linarith
  unfold normRatio
  by_cases hd : p ∣ 2 * m
  · rw [if_pos hd]
    have hdiv1 : Ssqrt m p e / (Sw m p e * (p : ℝ) ^ ((1 : ℝ) / 32)) ≤ 1 := by
      have hsw1 : 1 ≤ Sw m p e := Sw_of_dvd_ge_one hd e
      have hrp_pos : (0 : ℝ) < (p : ℝ) ^ ((1 : ℝ) / 32) := Real.rpow_pos_of_pos (by linarith) _
      rw [div_le_one (mul_pos (by linarith) hrp_pos)]
      calc Ssqrt m p e ≤ 1 + 1 / (Real.sqrt p - 1) := (Ssqrt_of_dvd_lt hp3 hd e).le
        _ ≤ (p : ℝ) ^ ((1 : ℝ) / 32) := div_factor_le_rpow hp
        _ = 1 * (p : ℝ) ^ ((1 : ℝ) / 32) := (one_mul _).symm
        _ ≤ Sw m p e * (p : ℝ) ^ ((1 : ℝ) / 32) :=
            mul_le_mul_of_nonneg_right hsw1 hrp_pos.le
    have hge1 : 1 ≤ (1 + 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1))) /
        (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      rw [one_le_div hden_pos]
      have ha : (0 : ℝ) ≤ 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) := by
        apply div_nonneg zero_le_one; nlinarith
      have hb : (0 : ℝ) ≤ 1 / ((p : ℝ) - 1) ^ 2 := by positivity
      linarith
    exact hdiv1.trans hge1
  · rw [if_neg hd, mul_one]
    have hnum_nn : 0 ≤ 1 + 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) := by
      have : 0 ≤ 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) := by
        apply div_nonneg zero_le_one; nlinarith
      linarith
    exact div_le_div₀ hnum_nn (Ssqrt_of_not_dvd_lt hp3 hd e).le hden_pos
      (Sw_of_not_dvd_gt hp3 hd e).le

/-- Uniform bound for `p ≥ 101`: `normRatio m p e ≤ (1 + 1 / 900) / (1 - 1 / 10000)`. -/
private lemma normRatio_le_uniform_101 {m p : ℕ} (hp : 101 ≤ p) (e : ℕ) :
    normRatio m p e ≤ (1 + 1 / 900 : ℝ) / (1 - 1 / 10000) := by
  have hpR : (101 : ℝ) ≤ p := by exact_mod_cast hp
  have hsp : 10 < Real.sqrt p := Real.lt_sqrt_of_sq_lt (by linarith)
  have h1 := normRatio_le_ndiv (m := m) hp e
  have hnum : 1 + 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1)) ≤ 1 + 1 / 900 := by
    have : 900 ≤ ((p : ℝ) - 1) * (Real.sqrt p - 1) := by nlinarith
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 900) this
    linarith
  have hden : 1 - 1 / 10000 ≤ 1 - 1 / ((p : ℝ) - 1) ^ 2 := by
    have : (10000 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 10000) this
    linarith
  exact h1.trans (div_le_div₀ (by norm_num) hnum (by norm_num) hden)

/-- Bound on `normRatio` at `p = 2` when `10 ≤ e`. -/
private lemma normRatio_two_le (m : ℕ) {e : ℕ} (he : 10 ≤ e) :
    normRatio m 2 e ≤ (2 + 14143 / 10000 : ℝ) / ((2047 / 1024) * (1021 / 1000)) := by
  unfold normRatio
  rw [if_pos (dvd_mul_right 2 m)]
  have hnum : Ssqrt m 2 e ≤ 2 + 14143 / 10000 := by
    have hsqrt2 : Real.sqrt 2 ≤ 14143 / 10000 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith [Ssqrt_two_lt m e]
  have hsw : (2047 : ℝ) / 1024 ≤ Sw m 2 e := Sw_two_ge m he
  have hr2 : (1021 : ℝ) / 1000 ≤ (2 : ℝ) ^ ((1 : ℝ) / 32) := by
    apply le_rpow_inv32 (by norm_num)
    norm_num
  have hden : ((2047 : ℝ) / 1024) * (1021 / 1000) ≤ Sw m 2 e * (2 : ℝ) ^ ((1 : ℝ) / 32) :=
    mul_le_mul hsw hr2 (by norm_num) (by linarith)
  exact div_le_div₀ (by norm_num) hnum (by norm_num) hden

/-- Product of `p ^ (1 / 32 : ℝ)` over prime divisors of `2 * m` in `M.primeFactors`. -/
private lemma prod_div_rpow_le {m D : ℕ} (hm : 0 < m) (hD : 1000000000 ≤ D)
    (hbound : (2 * m) ^ 3 < (D + 1) ^ 8) :
    ∏ p ∈ D.factorial.primeFactors, (if p ∣ 2 * m then (p : ℝ) ^ ((1 : ℝ) / 32) else 1) ≤
      (1 + 1 / 10 ^ 9 : ℝ) * Real.exp (Real.log D / 12) := by
  let S := D.factorial.primeFactors.filter (fun p ↦ p ∣ 2 * m)
  have hfilter : ∏ p ∈ D.factorial.primeFactors,
      (if p ∣ 2 * m then (p : ℝ) ^ ((1 : ℝ) / 32) else 1) =
      ∏ p ∈ S, (p : ℝ) ^ ((1 : ℝ) / 32) := by
    rw [Finset.prod_filter]
  rw [hfilter]
  have hprod_dvd : ∏ p ∈ S, p ∣ 2 * m := by
    refine Finset.prod_primes_dvd (2 * m) ?_ ?_
    · intro p hp; exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime
    · intro p hp; exact (Finset.mem_filter.mp hp).2
  have hprod_le_nat : ∏ p ∈ S, p ≤ 2 * m := Nat.le_of_dvd (by omega) hprod_dvd
  have hprod_eq : ∏ p ∈ S, (p : ℝ) ^ ((1 : ℝ) / 32) =
      ((∏ p ∈ S, p : ℕ) : ℝ) ^ ((1 : ℝ) / 32) := by
    rw [Nat.cast_prod, Real.finsetProd_rpow S (fun p : ℕ ↦ (p : ℝ)) (fun p _ ↦ by positivity)]
  rw [hprod_eq]
  have h1 : ((∏ p ∈ S, p : ℕ) : ℝ) ^ ((1 : ℝ) / 32) ≤ ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 32) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hprod_le_nat) (by norm_num)
  have h2 : ((2 * m : ℕ) : ℝ) ^ ((1 : ℝ) / 32) ≤ ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) := by
    have hpow : (((2 * m : ℕ) : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 96) ≤
        (((D + 1 : ℕ) : ℝ) ^ (8 : ℕ)) ^ ((1 : ℝ) / 96) := by
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      exact_mod_cast hbound.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hpow
    norm_num at hpow
    push_cast at hpow ⊢
    exact hpow
  have hDR : (1000000000 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < D := by linarith
  have h3 : ((D + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 12) ≤
      (1 + 1 / 10 ^ 9 : ℝ) * Real.exp (Real.log D / 12) := by
    have hsplit : ((D + 1 : ℕ) : ℝ) = ((D + 1 : ℝ) / D) * (D : ℝ) := by
      push_cast; field_simp [hDpos.ne']
    rw [hsplit, Real.mul_rpow (by positivity) hDpos.le]
    have hD_rpow : (D : ℝ) ^ ((1 : ℝ) / 12) = Real.exp (Real.log D / 12) := by
      rw [Real.rpow_def_of_pos hDpos]; ring_nf
    rw [hD_rpow]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    have hratio : (D + 1 : ℝ) / D ≤ 1 + 1 / 10 ^ 9 := by
      rw [add_div, div_self hDpos.ne']
      have : (1 : ℝ) / D ≤ 1 / 10 ^ 9 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    calc ((D + 1 : ℝ) / D) ^ ((1 : ℝ) / 12)
        ≤ (1 + 1 / 10 ^ 9 : ℝ) ^ ((1 : ℝ) / 12) :=
          Real.rpow_le_rpow (by positivity) hratio (by norm_num)
      _ ≤ (1 + 1 / 10 ^ 9 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 1 + 1 / 10 ^ 9 := Real.rpow_one _
  exact h1.trans (h2.trans h3)

/-- Main theorem proving `H4`. -/
theorem goldbach_euler_H4 :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3.H4 := by
  intro m D hm hD hbound
  dsimp only
  set M := D.factorial with hM_def
  have h2_mem : 2 ∈ M.primeFactors := mem_primeFactors_factorial Nat.prime_two (by omega)
  have h2_fac : 10 ≤ M.factorization 2 :=
    le_factorization_factorial Nat.prime_two (by norm_num; omega)
  -- Helper: every `p ∈ M.primeFactors` has `0 < Sw m p (M.factorization p)`.
  have hSw_pos : ∀ p ∈ M.primeFactors, 0 < Sw m p (M.factorization p) := by
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    by_cases hp2 : p = 2
    · subst hp2; linarith [Sw_two_ge m h2_fac]
    · exact Sw_odd_pos (by have := hprime.two_le; omega) _
  have hEw_pos : 0 < ∏ p ∈ M.primeFactors, Sw m p (M.factorization p) :=
    Finset.prod_pos hSw_pos
  -- Common `small53Set` subset and tail split for inequalities 1 & 2.
  have h53_sub : small53Set ⊆ M.primeFactors.erase 2 := by
    intro p hp
    rw [small53Set_eq_filter, Finset.mem_filter, Finset.mem_Icc] at hp
    exact Finset.mem_erase.mpr ⟨by omega, mem_primeFactors_factorial hp.2 (by omega)⟩
  let tail59 := (M.primeFactors.erase 2) \ small53Set
  have htail59_ge : ∀ p ∈ tail59, p.Prime ∧ 59 ≤ p := by
    intro p hp
    rcases Finset.mem_sdiff.mp hp with ⟨hmem, hnot53⟩
    rcases Finset.mem_erase.mp hmem with ⟨hne2, hfac⟩
    have hprime := Nat.prime_of_mem_primeFactors hfac
    have hp3 : 3 ≤ p := by have := hprime.two_le; omega
    refine ⟨hprime, ?_⟩
    by_contra hlt
    apply hnot53
    rw [small53Set_eq_filter, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp3, by omega⟩, hprime⟩
  -- Rewrite the three Euler products in terms of `Sw`, `Sabs`, `Ssqrt`.
  change 131 / 100 < (∏ p ∈ M.primeFactors, Sw m p (M.factorization p)) ∧
    (∏ p ∈ M.primeFactors, Sabs m p (M.factorization p)) ≤
      (217 / 100) * (∏ p ∈ M.primeFactors, Sw m p (M.factorization p)) ∧
    (∏ p ∈ M.primeFactors, Ssqrt m p (M.factorization p)) ≤
      (98 / 5 * Real.exp (Real.log D / 12)) *
        (∏ p ∈ M.primeFactors, Sw m p (M.factorization p))
  refine ⟨?_, ?_, ?_⟩
  · -- Inequality 1: `131 / 100 < E w`.
    rw [← Finset.mul_prod_erase M.primeFactors _ h2_mem,
      ← Finset.prod_sdiff h53_sub]
    have h2_ge : (2047 : ℝ) / 1024 ≤ Sw m 2 (M.factorization 2) := Sw_two_ge m h2_fac
    have h53_ge : ∏ p ∈ small53Set, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤
        ∏ p ∈ small53Set, Sw m p (M.factorization p) := by
      refine Finset.prod_le_prod (fun p hp ↦ ?_) (fun p hp ↦ ?_)
      · rw [small53Set_eq_filter, Finset.mem_filter, Finset.mem_Icc] at hp
        have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp.1.1
        have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
          rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
        linarith
      · rw [small53Set_eq_filter, Finset.mem_filter, Finset.mem_Icc] at hp
        exact Sw_odd_ge hp.1.1 _
    have htail_ge : (111 : ℝ) / 112 ≤ ∏ p ∈ tail59, Sw m p (M.factorization p) := by
      have h1 : ∏ p ∈ tail59, (1 - 1 / ((p : ℝ) - 1) ^ 2) ≤
          ∏ p ∈ tail59, Sw m p (M.factorization p) := by
        refine Finset.prod_le_prod (fun p hp ↦ ?_) (fun p hp ↦ ?_)
        · have hpR : (59 : ℝ) ≤ p := by exact_mod_cast (htail59_ge p hp).2
          have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
          linarith
        · exact Sw_odd_ge (by have := (htail59_ge p hp).2; omega) _
      have h2 : ∏ p ∈ tail59, (1 - 1 / ((p : ℝ) - 1) ^ 2) =
          ∏ k ∈ tail59.image (fun p : ℕ ↦ (p - 1) / 2), (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
        rw [Finset.prod_image (half_sub_one_inj fun p hp ↦
          ⟨(htail59_ge p hp).1, by have := (htail59_ge p hp).2; omega⟩)]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have heq := odd_prime_sub_one_eq (htail59_ge p hp).1 (by have := (htail59_ge p hp).2; omega)
        rw [heq]; ring
      have h3 : (111 : ℝ) / 112 ≤
          ∏ k ∈ tail59.image (fun p : ℕ ↦ (p - 1) / 2), (1 - 1 / (4 * (k : ℝ) ^ 2)) := by
        apply prod_one_sub_inv_four_sq_ge
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
        have := (htail59_ge p hp).2; omega
      linarith
    have h53_nn : 0 ≤ ∏ p ∈ small53Set, (1 - 1 / ((p : ℝ) - 1) ^ 2) := by
      refine Finset.prod_nonneg fun p hp ↦ ?_
      rw [small53Set_eq_filter, Finset.mem_filter, Finset.mem_Icc] at hp
      have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp.1.1
      have : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]; nlinarith
      linarith
    have hprod_mul : (2047 : ℝ) / 1024 * (∏ p ∈ small53Set, (1 - 1 / ((p : ℝ) - 1) ^ 2)) *
        (111 / 112) ≤
        Sw m 2 (M.factorization 2) *
          ((∏ p ∈ tail59, Sw m p (M.factorization p)) *
            ∏ p ∈ small53Set, Sw m p (M.factorization p)) := by
      have hm1 : (111 : ℝ) / 112 * (∏ p ∈ small53Set, (1 - 1 / ((p : ℝ) - 1) ^ 2)) ≤
          (∏ p ∈ tail59, Sw m p (M.factorization p)) *
            ∏ p ∈ small53Set, Sw m p (M.factorization p) :=
        mul_le_mul htail_ge h53_ge h53_nn (by linarith)
      have hm2 : (2047 : ℝ) / 1024 *
          ((111 : ℝ) / 112 * (∏ p ∈ small53Set, (1 - 1 / ((p : ℝ) - 1) ^ 2))) ≤
          Sw m 2 (M.factorization 2) *
            ((∏ p ∈ tail59, Sw m p (M.factorization p)) *
              ∏ p ∈ small53Set, Sw m p (M.factorization p)) :=
        mul_le_mul h2_ge hm1 (by positivity) (by linarith)
      linarith
    linarith [small53_prod_lower]
  · -- Inequality 2: `E |w| ≤ (217 / 100) * E w`.
    rw [← div_le_iff₀ hEw_pos, ← Finset.prod_div_distrib]
    rw [← Finset.mul_prod_erase M.primeFactors _ h2_mem,
      ← Finset.prod_sdiff h53_sub]
    have h2_eq : Sabs m 2 (M.factorization 2) / Sw m 2 (M.factorization 2) = 1 := by
      rw [Sabs_two_eq, div_self (hSw_pos 2 h2_mem).ne']
    rw [h2_eq, one_mul]
    have hratio_nn : ∀ p ∈ M.primeFactors,
        0 ≤ Sabs m p (M.factorization p) / Sw m p (M.factorization p) := by
      intro p hp
      exact div_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) (hSw_pos p hp).le
    have h53_le : ∏ p ∈ small53Set, (Sabs m p (M.factorization p) / Sw m p (M.factorization p)) ≤
        ∏ p ∈ small53Set, ((((p : ℝ) - 1) ^ 2 + 1) / (((p : ℝ) - 1) ^ 2 - 1)) := by
      refine Finset.prod_le_prod (fun p hp ↦ hratio_nn p (Finset.mem_of_mem_erase (h53_sub hp)))
        (fun p hp ↦ ?_)
      rw [small53Set_eq_filter, Finset.mem_filter, Finset.mem_Icc] at hp
      exact Sabs_div_Sw_le hp.1.1 _
    have htail_le : ∏ p ∈ tail59, (Sabs m p (M.factorization p) / Sw m p (M.factorization p)) ≤
        57 / 56 := by
      have h1 : ∏ p ∈ tail59, (Sabs m p (M.factorization p) / Sw m p (M.factorization p)) ≤
          ∏ p ∈ tail59, ((((p : ℝ) - 1) ^ 2 + 1) / (((p : ℝ) - 1) ^ 2 - 1)) :=
        Finset.prod_le_prod
          (fun p hp ↦ hratio_nn p (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp).1))
          (fun p hp ↦ Sabs_div_Sw_le (by have := (htail59_ge p hp).2; omega) _)
      have h2 : ∏ p ∈ tail59, ((((p : ℝ) - 1) ^ 2 + 1) / (((p : ℝ) - 1) ^ 2 - 1)) =
          ∏ k ∈ tail59.image (fun p : ℕ ↦ (p - 1) / 2),
            ((4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1)) := by
        rw [Finset.prod_image (half_sub_one_inj fun p hp ↦
          ⟨(htail59_ge p hp).1, by have := (htail59_ge p hp).2; omega⟩)]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have heq := odd_prime_sub_one_eq (htail59_ge p hp).1 (by have := (htail59_ge p hp).2; omega)
        rw [heq]; ring
      have h3 : ∏ k ∈ tail59.image (fun p : ℕ ↦ (p - 1) / 2),
            ((4 * (k : ℝ) ^ 2 + 1) / (4 * (k : ℝ) ^ 2 - 1)) ≤ 57 / 56 := by
        apply prod_ratio_abs_le
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
        have := (htail59_ge p hp).2; omega
      linarith
    have htail_nn : 0 ≤ ∏ p ∈ tail59,
        (Sabs m p (M.factorization p) / Sw m p (M.factorization p)) :=
      Finset.prod_nonneg fun p hp ↦
        hratio_nn p (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hp).1)
    have h53_nn : 0 ≤ ∏ p ∈ small53Set,
        (Sabs m p (M.factorization p) / Sw m p (M.factorization p)) :=
      Finset.prod_nonneg fun p hp ↦ hratio_nn p (Finset.mem_of_mem_erase (h53_sub hp))
    have hmul : (∏ p ∈ tail59, (Sabs m p (M.factorization p) / Sw m p (M.factorization p))) *
        (∏ p ∈ small53Set, (Sabs m p (M.factorization p) / Sw m p (M.factorization p))) ≤
        (57 / 56) * (∏ p ∈ small53Set, ((((p : ℝ) - 1) ^ 2 + 1) / (((p : ℝ) - 1) ^ 2 - 1))) :=
      mul_le_mul htail_le h53_le h53_nn (by norm_num)
    linarith [small53_prod_abs_upper]
  · -- Inequality 3: `E (|w| * √(p^i)) ≤ (98 / 5 * exp (log D / 12)) * E w`.
    rw [← div_le_iff₀ hEw_pos, ← Finset.prod_div_distrib]
    have hsplit_div : ∏ p ∈ M.primeFactors,
          (Ssqrt m p (M.factorization p) / Sw m p (M.factorization p)) =
        (∏ p ∈ M.primeFactors, normRatio m p (M.factorization p)) *
          (∏ p ∈ M.primeFactors, (if p ∣ 2 * m then (p : ℝ) ^ ((1 : ℝ) / 32) else 1)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      unfold normRatio
      have hpos : (0 : ℝ) < if p ∣ 2 * m then (p : ℝ) ^ ((1 : ℝ) / 32) else 1 := by
        split_ifs
        · exact Real.rpow_pos_of_pos
            (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _
        · norm_num
      field_simp [hpos.ne', (hSw_pos p hp).ne']
    rw [hsplit_div]
    -- Split `M.primeFactors` into `{2}`, `small97Set`, `mid199Set`, `tail201`.
    have h97_sub : small97Set ⊆ M.primeFactors.erase 2 := by
      intro p hp
      rw [small97Set_eq_filter, Finset.mem_filter, Finset.mem_Icc] at hp
      exact Finset.mem_erase.mpr ⟨by omega, mem_primeFactors_factorial hp.2 (by omega)⟩
    let rest101 := (M.primeFactors.erase 2) \ small97Set
    let mid199Set := rest101.filter (fun p ↦ p ≤ 199)
    let tail201 := rest101.filter (fun p ↦ ¬ (p ≤ 199))
    have hrest101_ge : ∀ p ∈ rest101, p.Prime ∧ 101 ≤ p := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hmem, hnot97⟩
      rcases Finset.mem_erase.mp hmem with ⟨hne2, hfac⟩
      have hprime := Nat.prime_of_mem_primeFactors hfac
      have hp3 : 3 ≤ p := by have := hprime.two_le; omega
      refine ⟨hprime, ?_⟩
      by_contra hlt
      apply hnot97
      rw [small97Set_eq_filter, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp3, by omega⟩, hprime⟩
    have htail201_ge : ∀ p ∈ tail201, p.Prime ∧ 201 ≤ p := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hmem, hgt⟩
      have hprime := (hrest101_ge p hmem).1
      have hodd : p % 2 = 1 :=
        hprime.eq_two_or_odd.resolve_left (by have := (hrest101_ge p hmem).2; omega)
      exact ⟨hprime, by omega⟩
    have hnr_nn : ∀ p ∈ M.primeFactors, 0 ≤ normRatio m p (M.factorization p) := fun p hp ↦
      normRatio_nonneg _ (hSw_pos p hp)
    -- Bound each of the 4 pieces of `∏ normRatio`.
    have hpart2 : normRatio m 2 (M.factorization 2) ≤
        (2 + 14143 / 10000 : ℝ) / ((2047 / 1024) * (1021 / 1000)) :=
      normRatio_two_le m h2_fac
    have hpart97 : ∏ p ∈ small97Set, normRatio m p (M.factorization p) ≤ 1037 / 100 := by
      have hprod_list : ∏ p ∈ small97Set, normRatio m p (M.factorization p) =
          (small97Table.map (fun t ↦ normRatio m t.1 (M.factorization t.1))).prod := by
        unfold small97Set
        rw [List.prod_toFinset _ small97Table_nodup, List.map_map]
        rfl
      rw [hprod_list]
      have hle_list : ∀ L : List (ℕ × ℕ × ℕ × ℕ),
          (∀ t ∈ L, checkRow t = true) →
          (L.map (fun t ↦ normRatio m t.1 (M.factorization t.1))).prod ≤
            (L.map (fun t ↦ (t.2.2.2 : ℝ) / 10000)).prod := by
        intro L hL
        induction L with
        | nil => simp
        | cons t ts ih =>
          simp only [List.map_cons, List.prod_cons]
          have ht := hL t (by simp)
          have ht_copy := ht
          simp only [checkRow, decide_eq_true_eq] at ht_copy
          rcases ht_copy with ⟨hprime, hp3, hp97, _⟩
          have hfac4 : 4 ≤ M.factorization t.1 := by
            apply le_factorization_factorial hprime
            have : t.1 ^ 4 ≤ 97 ^ 4 := Nat.pow_le_pow_left hp97 4
            omega
          have hhead : normRatio m t.1 (M.factorization t.1) ≤ (t.2.2.2 : ℝ) / 10000 :=
            normRatio_le_of_checkRow ht m hfac4
          have htail_nn : 0 ≤ (ts.map (fun x ↦ normRatio m x.1 (M.factorization x.1))).prod := by
            apply List.prod_nonneg
            intro y hy
            rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
            have hx' := hL x (List.mem_cons_of_mem t hx)
            simp only [checkRow, decide_eq_true_eq] at hx'
            exact normRatio_nonneg _ (Sw_odd_pos hx'.2.1 _)
          exact mul_le_mul hhead (ih fun x hx ↦ hL x (List.mem_cons_of_mem t hx)) htail_nn
            (by positivity)
      exact (hle_list small97Table (fun t ht ↦ List.all_eq_true.mp small97Table_check t ht)).trans
        small97Table_prod_le
    have hpart199 : ∏ p ∈ mid199Set, normRatio m p (M.factorization p) ≤
        ((1 + 1 / 900 : ℝ) / (1 - 1 / 10000)) ^ 21 := by
      have hsub_mid : mid199Set ⊆ mid199Sieve := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hmem, hle199⟩
        rcases hrest101_ge p hmem with ⟨hprime, hge101⟩
        unfold mid199Sieve
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hge101, hle199⟩, ?_⟩
        have hnd : ∀ q : ℕ, 2 ≤ q → q ≤ 13 → p % q ≠ 0 := by
          intro q hq2 hq13 hmod
          have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
          rcases hprime.eq_one_or_self_of_dvd q hdvd with rfl | rfl <;> omega
        exact ⟨hnd 2 (by omega) (by omega), hnd 3 (by omega) (by omega),
          hnd 5 (by omega) (by omega), hnd 7 (by omega) (by omega),
          hnd 11 (by omega) (by omega), hnd 13 (by omega) (by omega)⟩
      have hcard : mid199Set.card ≤ 21 := by
        rw [← mid199Sieve_card]
        exact Finset.card_le_card hsub_mid
      have h1 : ∏ p ∈ mid199Set, normRatio m p (M.factorization p) ≤
          ∏ _p ∈ mid199Set, ((1 + 1 / 900 : ℝ) / (1 - 1 / 10000)) := by
        refine Finset.prod_le_prod (fun p hp ↦ ?_) (fun p hp ↦ ?_)
        · exact hnr_nn p (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1)
        · exact normRatio_le_uniform_101 (hrest101_ge p (Finset.mem_filter.mp hp).1).2 _
      rw [Finset.prod_const] at h1
      have h2 : ((1 + 1 / 900 : ℝ) / (1 - 1 / 10000)) ^ mid199Set.card ≤
          ((1 + 1 / 900 : ℝ) / (1 - 1 / 10000)) ^ 21 :=
        pow_le_pow_right₀ (by norm_num) hcard
      exact h1.trans h2
    have hpart201 : ∏ p ∈ tail201, normRatio m p (M.factorization p) ≤ 100 / 91 := by
      have h1 : ∏ p ∈ tail201, normRatio m p (M.factorization p) ≤
          ∏ p ∈ tail201, ((1 + 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1))) /
            (1 - 1 / ((p : ℝ) - 1) ^ 2)) := by
        refine Finset.prod_le_prod (fun p hp ↦ ?_) (fun p hp ↦ ?_)
        · exact hnr_nn p (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1)
        · exact normRatio_le_ndiv (by have := (htail201_ge p hp).2; omega) _
      have h2 : ∏ p ∈ tail201, ((1 + 1 / (((p : ℝ) - 1) * (Real.sqrt p - 1))) /
            (1 - 1 / ((p : ℝ) - 1) ^ 2)) =
          ∏ k ∈ tail201.image (fun p : ℕ ↦ (p - 1) / 2),
            ((1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
              (1 - 1 / (4 * (k : ℝ) ^ 2))) := by
        rw [Finset.prod_image (half_sub_one_inj fun p hp ↦
          ⟨(htail201_ge p hp).1, by have := (htail201_ge p hp).2; omega⟩)]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        have hsub1 := odd_prime_sub_one_eq (htail201_ge p hp).1
          (by have := (htail201_ge p hp).2; omega)
        have hadd1 := odd_prime_eq_two_mul_add_one (htail201_ge p hp).1
          (by have := (htail201_ge p hp).2; omega)
        rw [hsub1, hadd1]
        ring_nf
      have h3 : ∏ k ∈ tail201.image (fun p : ℕ ↦ (p - 1) / 2),
            ((1 + 1 / ((2 * (k : ℝ)) * (Real.sqrt (2 * (k : ℝ) + 1) - 1))) /
              (1 - 1 / (4 * (k : ℝ) ^ 2))) ≤ 100 / 91 := by
        apply prod_sqrt_ndiv_tail_le
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨p, hp, rfl⟩
        have := (htail201_ge p hp).2; omega
      linarith
    -- Reassemble `∏ p ∈ M.primeFactors, normRatio m p (M.factorization p)`.
    have hsplit_nr : ∏ p ∈ M.primeFactors, normRatio m p (M.factorization p) =
        normRatio m 2 (M.factorization 2) *
          ((∏ p ∈ small97Set, normRatio m p (M.factorization p)) *
            ((∏ p ∈ mid199Set, normRatio m p (M.factorization p)) *
              (∏ p ∈ tail201, normRatio m p (M.factorization p)))) := by
      rw [← Finset.mul_prod_erase M.primeFactors _ h2_mem,
        ← Finset.prod_sdiff h97_sub, mul_comm (∏ p ∈ rest101, _),
        ← Finset.prod_filter_mul_prod_filter_not rest101 (fun p ↦ p ≤ 199)]
    have hnn97 : 0 ≤ ∏ p ∈ small97Set, normRatio m p (M.factorization p) :=
      Finset.prod_nonneg fun p hp ↦ hnr_nn p (Finset.mem_of_mem_erase (h97_sub hp))
    have hnn199 : 0 ≤ ∏ p ∈ mid199Set, normRatio m p (M.factorization p) :=
      Finset.prod_nonneg fun p hp ↦
        hnr_nn p (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1)
    have hnn201 : 0 ≤ ∏ p ∈ tail201, normRatio m p (M.factorization p) :=
      Finset.prod_nonneg fun p hp ↦
        hnr_nn p (Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).1)
    have hnr_prod_le : ∏ p ∈ M.primeFactors, normRatio m p (M.factorization p) ≤
        ((2 + 14143 / 10000 : ℝ) / ((2047 / 1024) * (1021 / 1000))) *
          (1037 / 100) * (((1 + 1 / 900 : ℝ) / (1 - 1 / 10000)) ^ 21) * (100 / 91) := by
      rw [hsplit_nr]
      have hm1 := mul_le_mul hpart199 hpart201 hnn201 (by positivity)
      have hm2 := mul_le_mul hpart97 hm1 (mul_nonneg hnn199 hnn201) (by positivity)
      have hm3 := mul_le_mul hpart2 hm2 (mul_nonneg hnn97 (mul_nonneg hnn199 hnn201)) (by positivity)
      linarith
    have hnr_all_nn : 0 ≤ ∏ p ∈ M.primeFactors, normRatio m p (M.factorization p) :=
      Finset.prod_nonneg hnr_nn
    have hdiv_all_nn : 0 ≤ ∏ p ∈ M.primeFactors,
        (if p ∣ 2 * m then (p : ℝ) ^ ((1 : ℝ) / 32) else 1) := by
      refine Finset.prod_nonneg fun p _ ↦ ?_
      split_ifs
      · exact Real.rpow_nonneg (by positivity) _
      · norm_num
    have hdiv_le := prod_div_rpow_le hm hD hbound
    have hfinal_mul : (∏ p ∈ M.primeFactors, normRatio m p (M.factorization p)) *
        (∏ p ∈ M.primeFactors, (if p ∣ 2 * m then (p : ℝ) ^ ((1 : ℝ) / 32) else 1)) ≤
        (((2 + 14143 / 10000 : ℝ) / ((2047 / 1024) * (1021 / 1000))) *
          (1037 / 100) * (((1 + 1 / 900 : ℝ) / (1 - 1 / 10000)) ^ 21) * (100 / 91) *
          (1 + 1 / 10 ^ 9)) * Real.exp (Real.log D / 12) := by
      have hm := mul_le_mul hnr_prod_le hdiv_le hdiv_all_nn (by positivity)
      linarith
    have hconst : ((2 + 14143 / 10000 : ℝ) / ((2047 / 1024) * (1021 / 1000))) *
        (1037 / 100) * (((1 + 1 / 900 : ℝ) / (1 - 1 / 10000)) ^ 21) * (100 / 91) *
        (1 + 1 / 10 ^ 9) ≤ 98 / 5 := by norm_num
    exact hfinal_mul.trans (mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le)

end GoldbachEuler

/-- Final solution closing `GoldbachConjecture.goldbach.R2.H2.R1.H1.R1.H2.R3.H4`. -/
theorem OMA.solution :
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R3.H4 :=
  GoldbachEuler.goldbach_euler_H4
