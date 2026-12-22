import OMAStatements.S_mo_84247
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace FaulhaberRegularization

open OMA.S_mo_84247
open Filter Finset
open scoped Topology

private theorem finite_sum (k n : ℕ) :
    faulhaber k (n : ℚ) = ∑ i ∈ range n, (((i + 1 : ℕ) : ℚ)^k) := by
  have ha := Polynomial.sum_range_pow_eq_bernoulli_sub (n+1) k
  have hb := Polynomial.sum_range_pow_eq_bernoulli_sub 1 k
  rw [sum_range_succ'] at ha
  simp only [Nat.cast_add, Nat.cast_one] at ha ⊢
  simp only [sum_range_one, Nat.cast_zero, Nat.cast_one] at hb
  unfold faulhaber
  apply (div_eq_iff (by positivity : (k : ℚ) + 1 ≠ 0)).mpr
  simp only [Nat.succ_eq_add_one, Nat.cast_zero, mul_add] at ha hb
  nlinarith only [ha,hb]

private theorem cast_eval (k : ℕ) (x : ℚ) :
    (((Polynomial.bernoulli k).eval x : ℚ) : ℂ) =
      ((Polynomial.bernoulli k).map (algebraMap ℚ ℂ)).eval (x : ℂ) := by
  rw [Polynomial.eval_map]
  exact (Polynomial.eval₂_at_apply (algebraMap ℚ ℂ) x).symm

private theorem half_value (k : ℕ) :
    (((Polynomial.bernoulli (k+1)).eval (1/2) : ℚ) : ℂ) =
      ( ((2 : ℂ)^k)⁻¹ - 1) * (bernoulli (k+1) : ℂ) := by
  have h : (((Polynomial.bernoulli (k+1)).eval (1/2) : ℚ) : ℝ) =
      (((2 : ℝ)^k)⁻¹ - 1) * (bernoulli (k+1) : ℝ) := by
    have hh := bernoulliFun_eval_half (k+1)
    have hcast : bernoulliFun (k+1) (2 : ℝ)⁻¹ =
        (((Polynomial.bernoulli (k+1)).eval (1/2) : ℚ) : ℝ) := by
      rw [bernoulliFun, Polynomial.eval_map]
      simpa using (Polynomial.eval₂_at_apply (p := Polynomial.bernoulli (k+1))
        (algebraMap ℚ ℝ) (1/2))
    rw [hcast] at hh
    rw [pow_succ] at hh
    convert hh using 1
    congr 1
    field_simp
  simpa only [Complex.ofReal_ratCast, Complex.ofReal_mul, Complex.ofReal_sub,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
    using congrArg Complex.ofReal h

private theorem regularized (k : ℕ) :
    (faulhaber k (-1/2) : ℂ) =
      (2 - ((2 : ℂ)^k)⁻¹) * riemannZeta (-(k : ℂ)) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [faulhaber, Polynomial.bernoulli_def, Finset.sum_range_succ,
      riemannZeta_zero, bernoulli_one]
    norm_num
  · unfold faulhaber
    push_cast
    rw [show (-1/2 : ℚ) + 1 = 1/2 by norm_num, half_value,
      Polynomial.bernoulli_eval_one, riemannZeta_neg_nat_eq_bernoulli',
      ← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
    ring

private theorem tail_difference (k : ℕ) (hk : 0 < k) :
    (faulhaber k (-1/2) : ℂ) =
      riemannZeta (-(k : ℂ)) - HurwitzZeta.hurwitzZeta ((1/2 : ℝ) : UnitAddCircle) (-(k : ℂ)) := by
  rw [HurwitzZeta.hurwitzZeta_neg_nat (Nat.ne_of_gt hk) (by norm_num : (1/2 : ℝ) ∈ Set.Icc 0 1),
    riemannZeta_neg_nat_eq_bernoulli']
  unfold faulhaber
  push_cast
  rw [show (-1/2 : ℚ) + 1 = 1/2 by norm_num, cast_eval,
    Polynomial.bernoulli_eval_one, ← bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  norm_num
  ring

private theorem harmonic_limit :
    Tendsto (fun s : ℂ => riemannZeta s * (2 - (2 : ℂ)^s))
      (𝓝[≠] 1) (𝓝 (-2 * Complex.log 2)) := by
  have hder : HasDerivAt (fun s : ℂ => 2 - (2 : ℂ)^s) (-2 * Complex.log 2) 1 := by
    simpa only [id_eq, Complex.cpow_one, mul_one, sub_zero, neg_mul] using
      (((hasDerivAt_id (1 : ℂ)).const_cpow (c := (2 : ℂ)) (Or.inl (by norm_num))).const_sub 2)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hder)
  rw [slope_fun_def_field] at hslope
  simp only [Complex.cpow_one, sub_self, sub_zero] at hslope
  have ht := riemannZeta_residue_one.mul hslope
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs1 : s ≠ (1 : ℂ) := hs
  field_simp [sub_ne_zero.mpr hs1]

end FaulhaberRegularization

theorem OMA.solution : type_of% @OMA.S_mo_84247.main :=
  ⟨FaulhaberRegularization.finite_sum, FaulhaberRegularization.regularized,
    FaulhaberRegularization.tail_difference, FaulhaberRegularization.harmonic_limit⟩
