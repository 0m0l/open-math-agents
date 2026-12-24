import OMAReductions.R_Erdos30_erdos_30_R4
import Mathlib.NumberTheory.Bertrand

namespace OMA.R_Erdos30_erdos_30_R4_H2_R1

open Finset Filter

/-- A coarse bound for the right endpoint of a gap crossing n. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ q : ℕ, IsPrimePow q ∧ n < q ∧ q ≤ 2 * n

theorem coarse : H1 := by
  intro n hn
  obtain ⟨p, hp, hnp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul n hn.ne'
  exact ⟨p, hp.isPrimePow, hnp, hp2⟩

open scoped Classical

/-- A quadratic budget for arbitrarily high moments. The order may be sparse
and the threshold may depend on it. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ k : ℕ, B < k ∧ ∀ᶠ X : ℕ in atTop,
    let gaps := ((Icc 1 X) ×ˢ (Icc 1 X)).filter fun ab =>
    IsPrimePow ab.1 ∧ IsPrimePow ab.2 ∧ ab.1 < ab.2 ∧
      ∀ m : ℕ, ab.1 < m → m < ab.2 → ¬ IsPrimePow m
    (∑ ab ∈ gaps, ((ab.2 : ℝ) - ab.1) ^ k) ≤ (X : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R4.H2 := by
  classical
  intro hright hm δ hd hδ
  obtain ⟨B, hB⟩ := exists_nat_gt (3 / δ)
  obtain ⟨k, hk, hM⟩ := hm B
  have hexp : 3 < δ * (k : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hd).mp (hB.trans (by exact_mod_cast hk))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hM
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 5] with n hn hn5
  obtain ⟨q, hq, hnq, hq2⟩ := hright n (by omega)
  let L := (Icc 1 n).filter IsPrimePow
  let R := (Ioc n (2*n)).filter IsPrimePow
  have hl : L.Nonempty := ⟨2, mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by decide, by omega⟩, Nat.prime_two.isPrimePow⟩⟩
  have hr : R.Nonempty := ⟨q, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hnq, hq2⟩, hq⟩⟩
  let a := L.max' hl
  let b := R.min' hr
  obtain ⟨ha, hap⟩ := mem_filter.mp (show a ∈ L from max'_mem L hl)
  obtain ⟨hb, hbp⟩ := mem_filter.mp (show b ∈ R from min'_mem R hr)
  rw [mem_Icc] at ha
  rw [mem_Ioc] at hb
  let gaps := ((Icc 1 (2*n)) ×ˢ (Icc 1 (2*n))).filter fun ab =>
    IsPrimePow ab.1 ∧ IsPrimePow ab.2 ∧ ab.1 < ab.2 ∧
      ∀ m : ℕ, ab.1 < m → m < ab.2 → ¬ IsPrimePow m
  have hab : (a,b) ∈ gaps := by
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha.1, by omega⟩,
      mem_Icc.mpr ⟨by omega, hb.2⟩⟩, hap, hbp, ha.2.trans_lt hb.1, ?_⟩
    intro m ham hmb hp
    change a < m at ham
    change m < b at hmb
    by_cases h : m ≤ n
    · exact ham.not_ge (le_max' L m (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, h⟩, hp⟩))
    · exact hmb.not_ge (min'_le R m (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hp⟩))
  have bound : ((b : ℝ) - a) ^ k ≤ ((↑(2*n : ℕ) : ℝ)) ^ 2 := by
    refine le_trans (single_le_sum (f := fun ab : ℕ × ℕ => ((ab.2 : ℝ) - ab.1) ^ k)
      ?_ hab) (hN (2*n) (by omega))
    intro ab hm'
    have hlt : ab.1 < ab.2 := (mem_filter.mp hm').2.2.2.1
    exact pow_nonneg (sub_nonneg.mpr (by exact_mod_cast hlt.le)) _
  have hnR : (5 : ℝ) ≤ n := by exact_mod_cast hn5
  have small : (b : ℝ) - a < (n : ℝ) ^ δ := by
    by_contra! h
    have hh := (Real.rpow_le_rpow_of_exponent_le (x := (n : ℝ))
      (by linarith) hexp.le)
    rw [Real.rpow_mul_natCast (by positivity), show (3 : ℝ) = ↑(3 : ℕ) by norm_num,
      Real.rpow_natCast] at hh
    have bad := hh.trans ((pow_le_pow_left₀ (by positivity) h k).trans bound)
    push_cast at bad
    nlinarith [mul_nonneg (show 0 ≤ (n : ℝ) - 5 by linarith) (sq_nonneg (n : ℝ))]
  have hbn : (n : ℝ) < b := by exact_mod_cast hb.1
  have hy : (n : ℝ) - (n : ℝ) ^ δ < a := by linarith
  have hf := (Nat.floor_lt' (show a ≠ 0 by omega)).mpr hy
  unfold Chebyshev.psi
  rw [Nat.floor_natCast]
  refine sum_lt_sum_of_subset (Ioc_subset_Ioc_right ?_) (mem_Ioc.mpr ha) ?_
    (ArithmeticFunction.vonMangoldt_pos_iff.mpr hap)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  · exact hf.le.trans ha.2
  · exact fun hm' => hf.not_ge (mem_Ioc.mp hm').2

end OMA.R_Erdos30_erdos_30_R4_H2_R1
