import OMAStatements.S_mo_84247
import Mathlib.Analysis.Calculus.Deriv.Slope

open OMA.S_mo_84247
open Filter
open scoped Topology

namespace OMA.P_mo_84247

lemma half_eval (k : ℕ) (hk : k ≠ 0) :
    (Polynomial.bernoulli (k+1)).eval (1/2) =
      (((2 : ℚ)^k)⁻¹ - 1) * bernoulli' (k+1) := by
  have h := bernoulliFun_eval_half (k+1)
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)] at h
  have he : bernoulliFun (k+1) 2⁻¹ =
      (((Polynomial.bernoulli (k+1)).eval (1/2) : ℚ) : ℝ) := by
    unfold bernoulliFun
    convert Polynomial.eval_map_apply (p := Polynomial.bernoulli (k+1))
      (algebraMap ℚ ℝ) (1/2) using 1 <;> norm_num
  rw [he, pow_succ] at h
  have h2 : (2 : ℝ) / (2^k * 2) = (2^k)⁻¹ := by
    field_simp
  rw [h2] at h
  apply (Rat.cast_injective (α := ℝ))
  push_cast
  exact h

lemma first (k n : ℕ) : faulhaber k (n : ℚ) =
    ∑ i ∈ Finset.range n, (((i+1 : ℕ) : ℚ)^k) := by
  induction n with
  | zero => simp [faulhaber]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold faulhaber
    push_cast
    have h := Polynomial.bernoulli_eval_one_add (k+1) ((n : ℚ)+1)
    rw [show (n : ℚ)+1+1 = 1+((n : ℚ)+1) by ring, h]
    simp only [Nat.add_sub_cancel]
    push_cast
    have hn : (k : ℚ)+1 ≠ 0 := by positivity
    field_simp
    <;> ring

lemma second (k : ℕ) : (faulhaber k (-1/2) : ℂ) =
    (2 - ((2 : ℂ)^k)⁻¹) * riemannZeta (-(k : ℂ)) := by
  rw [riemannZeta_neg_nat_eq_bernoulli']
  by_cases hk : k = 0
  · subst k
    norm_num [faulhaber, Polynomial.bernoulli_one, bernoulli'_one]
  · unfold faulhaber
    rw [show (-1/2 : ℚ)+1 = 1/2 by norm_num, half_eval k hk, Polynomial.bernoulli_eval_one]
    push_cast
    ring

lemma third (k : ℕ) (hk : 0 < k) : (faulhaber k (-1/2) : ℂ) =
    riemannZeta (-(k : ℂ)) - HurwitzZeta.hurwitzZeta ((1/2 : ℝ) : UnitAddCircle) (-(k : ℂ)) := by
  rw [riemannZeta_neg_nat_eq_bernoulli',
    HurwitzZeta.hurwitzZeta_neg_nat (by omega : k ≠ 0) (by norm_num : (1/2 : ℝ) ∈ Set.Icc 0 1)]
  have he : ((Polynomial.bernoulli (k+1)).map (algebraMap ℚ ℂ)).eval ((1/2 : ℝ) : ℂ) =
      (((Polynomial.bernoulli (k+1)).eval (1/2) : ℚ) : ℂ) := by
    convert Polynomial.eval_map_apply (p := Polynomial.bernoulli (k+1))
      (algebraMap ℚ ℂ) (1/2) using 1 <;> norm_num
  rw [he]
  unfold faulhaber
  rw [show (-1/2 : ℚ)+1 = 1/2 by norm_num, Polynomial.bernoulli_eval_one]
  push_cast
  ring

lemma fourth : Tendsto (fun s : ℂ => riemannZeta s * (2 - (2 : ℂ)^s))
      (𝓝[≠] 1) (𝓝 (-2 * Complex.log 2)) := by
  have h : HasDerivAt (fun s : ℂ => 2 - (2 : ℂ)^s) (-2 * Complex.log 2) 1 := by
    have hd := (hasDerivAt_id (1 : ℂ)).const_cpow (c := (2 : ℂ)) (Or.inl (by norm_num))
    have hd' : HasDerivAt (fun s : ℂ => (2 : ℂ)^s) (2 * Complex.log 2) 1 := by
      simpa only [id_eq, Complex.cpow_one, mul_one] using hd
    have hc := hd'.const_sub (2 : ℂ)
    simpa only [zero_sub, neg_mul] using hc
  have ht := h.tendsto_slope
  have hz := riemannZeta_residue_one.mul ht
  rw [one_mul] at hz
  apply hz.congr'
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hs' : s ≠ (1 : ℂ) := by simpa using hs
  simp only [slope_def_field, Complex.cpow_one, sub_self, sub_zero]
  field_simp [sub_ne_zero.mpr hs']
  <;> ring

end OMA.P_mo_84247

theorem OMA.solution : type_of% @OMA.S_mo_84247.main := by
  exact ⟨OMA.P_mo_84247.first, OMA.P_mo_84247.second,
    OMA.P_mo_84247.third, OMA.P_mo_84247.fourth⟩
