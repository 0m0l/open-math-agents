import OMAStatements.S_mo_412827
import Mathlib

open scoped Manifold ContDiff
open Filter Topology

namespace OMA.S_mo_412827

theorem lim_small (a I k : ℕ) (hk : 1 ≤ k) :
    Tendsto (fun t : ℝ => t ^ a / t ^ I * Real.exp (-(k : ℝ) * t)) atTop (𝓝 0) := by
  have hup := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero a
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have h1 : t ^ a / t ^ I ≤ t ^ a := div_le_self (by positivity) (one_le_pow₀ ht)
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : Real.exp (-(k : ℝ) * t) ≤ Real.exp (-t) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

theorem lim_pow (a I : ℕ) (h : a < I) :
    Tendsto (fun t : ℝ => t ^ a / t ^ I) atTop (𝓝 0) := by
  have := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (α := ℝ) (by omega : I - a ≠ 0))
  apply this.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Function.comp]
  rw [eq_div_iff (by positivity), ← pow_sub_mul_pow t h.le, inv_mul_cancel_left₀ (by positivity)]

end OMA.S_mo_412827

open OMA.S_mo_412827 in
theorem OMA.solution : type_of% @OMA.S_mo_412827.main := by
  intro x e hx he
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro P hP
  have key : ∀ (Q : MvPolynomial (Fin 2) ℝ) (t : ℝ),
      (MvPolynomial.aeval ![x, e] Q) t = MvPolynomial.eval ![t, Real.exp t] Q := by
    intro Q t
    induction Q using MvPolynomial.induction_on with
    | C a =>
      simp only [MvPolynomial.aeval_C, MvPolynomial.eval_C]
      rfl
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp =>
      fin_cases i <;> simp [hp, hx, he]
  have hev : ∀ t : ℝ, MvPolynomial.eval ![t, Real.exp t] P = 0 := by
    intro t
    rw [← key P t, hP]
    rfl
  by_contra hne
  have hsupp : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (fun h => hne (MvPolynomial.support_eq_empty.mp h))
  obtain ⟨m1, hm1, hmax1⟩ := P.support.exists_max_image (fun m => m 1) hsupp
  set J := m1 1 with hJ
  obtain ⟨mx, hmx, hmax0⟩ := (P.support.filter (fun m => m 1 = J)).exists_max_image
    (fun m => m 0) ⟨m1, Finset.mem_filter.mpr ⟨hm1, rfl⟩⟩
  obtain ⟨hmxs, hmxJ⟩ := Finset.mem_filter.mp hmx
  set I := mx 0 with hI
  have hcases : ∀ m ∈ P.support, m ≠ mx → m 1 < J ∨ (m 1 = J ∧ m 0 < I) := by
    intro m hm hne'
    have h1 := hmax1 m hm
    rcases lt_or_eq_of_le h1 with h | h
    · exact Or.inl h
    · right
      refine ⟨h, ?_⟩
      have h0 := hmax0 m (Finset.mem_filter.mpr ⟨hm, h⟩)
      rcases lt_or_eq_of_le h0 with h' | h'
      · exact h'
      · exfalso
        apply hne'
        ext i
        fin_cases i
        · exact h'
        · simp only [Fin.mk_one]
          rw [h, hmxJ]
  let term : (Fin 2 →₀ ℕ) → ℝ → ℝ := fun m t =>
    P.coeff m * (t ^ (m 0) / t ^ I * Real.exp (((m 1 : ℝ) - J) * t))
  have hsum : ∀ t > 0, ∑ m ∈ P.support, term m t = 0 := by
    intro t ht
    have h0 := hev t
    rw [MvPolynomial.eval_eq'] at h0
    have : ∑ m ∈ P.support, term m t =
        (∑ m ∈ P.support, P.coeff m * ∏ i, (![t, Real.exp t] i) ^ (m i)) *
          Real.exp (-(J : ℝ) * t) / t ^ I := by
      rw [Finset.sum_mul, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro m _
      simp only [term, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [← Real.exp_nat_mul, sub_mul, Real.exp_sub]
      have : Real.exp (-(J : ℝ) * t) = (Real.exp ((J : ℝ) * t))⁻¹ := by
        rw [neg_mul, Real.exp_neg]
      rw [this]
      field_simp
    rw [this, h0, zero_mul, zero_div]
  have hlim : Tendsto (fun t => ∑ m ∈ P.support, term m t) atTop (𝓝 (P.coeff mx)) := by
    have : P.coeff mx = ∑ m ∈ P.support, (if m = mx then P.coeff mx else 0) := by
      rw [Finset.sum_ite_eq' P.support mx, if_pos hmxs]
    rw [this]
    apply tendsto_finset_sum
    intro m hm
    by_cases hmm : m = mx
    · subst hmm
      rw [if_pos rfl]
      have : (fun t => term m t) =ᶠ[atTop] fun _ => P.coeff m := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        simp only [term, hmxJ, sub_self, zero_mul, Real.exp_zero, mul_one]
        rw [div_self (by positivity), mul_one]
      exact tendsto_const_nhds.congr' this.symm
    · rw [if_neg hmm]
      have h0 : P.coeff m * 0 = 0 := mul_zero _
      rw [← h0]
      apply Tendsto.const_mul
      rcases hcases m hm hmm with h | ⟨h, h'⟩
      · have hk : (m 1 : ℝ) - J = -((J - m 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub h.le]
          ring
        simp only [hk]
        exact lim_small (m 0) I (J - m 1) (by omega)
      · have : (fun t : ℝ => t ^ (m 0) / t ^ I * Real.exp (((m 1 : ℝ) - J) * t)) =
            fun t => t ^ (m 0) / t ^ I := by
          funext t
          rw [h, sub_self, zero_mul, Real.exp_zero, mul_one]
        rw [this]
        exact lim_pow (m 0) I h'
  have hzero : Tendsto (fun t => ∑ m ∈ P.support, term m t) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hsum t ht).symm
  have := tendsto_nhds_unique hlim hzero
  exact (MvPolynomial.mem_support_iff.mp hmxs) this
