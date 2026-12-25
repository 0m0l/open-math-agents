import OMAStatements.S_mo_303827
import Mathlib

open OMA.S_mo_303827

theorem OMA.solution : type_of% @OMA.S_mo_303827.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n m V R lam hn hv hl
    have hn0 : (n:ℝ) ≠ 0 := by
      have : (3:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    unfold yamabeEnergy volTotal
    unfold volTotal at hv
    have h1 : ∑ i, lam⁻¹ * R i * (lam ^ ((n:ℝ)/2) * V i) = lam⁻¹ * lam ^ ((n:ℝ)/2) * ∑ i, R i * V i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : (lam ^ ((n:ℝ)/2)) ^ (((n:ℝ)-2)/n) = lam⁻¹ * lam ^ ((n:ℝ)/2) := by
      rw [← Real.rpow_mul hl.le, ← Real.rpow_neg_one, ← Real.rpow_add hl]
      congr 1
      field_simp
      ring
    rw [h1, ← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg hl.le _) hv.le, h2]
    have h3 : lam⁻¹ * lam ^ ((n:ℝ)/2) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hl.ne') (Real.rpow_pos_of_pos hl _).ne'
    exact mul_div_mul_left _ _ h3
  · intro n m V R D t₀ hn hv hV hD hdV hdR rb diss
    have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hrb : ∑ i, R t₀ i * V t₀ i = rb * volTotal m (V t₀) := by
      simp only [rb, avgScal]
      rw [div_mul_cancel₀ _ hv.ne']
    have h0 : ∑ i, (R t₀ i - rb) * V t₀ i = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hrb]
      simp [volTotal]
    have hvol : HasDerivAt (fun t => volTotal m (V t)) 0 t₀ := by
      unfold volTotal
      have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hdV i)
      refine this.congr_deriv ?_
      have : ∑ i, -((n:ℝ)/2) * (R t₀ i - rb) * V t₀ i = -((n:ℝ)/2) * ∑ i, (R t₀ i - rb) * V t₀ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      change ∑ i, -((n:ℝ)/2) * (R t₀ i - rb) * V t₀ i = 0
      rw [this, h0, mul_zero]
    have hN : HasDerivAt (fun t => ∑ i, R t i * V t i) (-(((n:ℝ)-2)/2) * ∑ i, (R t₀ i - rb)^2 * V t₀ i) t₀ := by
      have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hdR i).mul (hdV i))
      refine this.congr_deriv ?_
      change ∑ i, ((R t₀ i * (R t₀ i - rb) + D i) * V t₀ i + R t₀ i * (-((n:ℝ)/2) * (R t₀ i - rb) * V t₀ i)) = _
      have e : ∀ i, (R t₀ i * (R t₀ i - rb) + D i) * V t₀ i + R t₀ i * (-((n:ℝ)/2) * (R t₀ i - rb) * V t₀ i)
          = -(((n:ℝ)-2)/2) * ((R t₀ i - rb)^2 * V t₀ i) + (-(((n:ℝ)-2)/2) * rb) * ((R t₀ i - rb) * V t₀ i) + V t₀ i * D i := by
        intro i; ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h0, hD]
      ring
    have hpos : 0 < (volTotal m (V t₀)) ^ (((n : ℝ) - 2) / (n : ℝ)) := Real.rpow_pos_of_pos hv _
    have hsum : 0 ≤ ∑ i, (R t₀ i - rb)^2 * V t₀ i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hV i)
    refine ⟨hvol, ?_, ?_, ?_, ?_⟩
    · unfold yamabeEnergy
      have hp := hvol.rpow_const (p := ((n : ℝ) - 2) / (n : ℝ)) (Or.inl hv.ne')
      have := hN.div hp hpos.ne'
      refine this.congr_deriv ?_
      simp only [diss, zero_mul, mul_zero, sub_zero]
      rw [sq, mul_div_mul_right _ _ hpos.ne']
    · apply div_nonpos_of_nonpos_of_nonneg _ hpos.le
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hsum
    · intro h3
      have h3' : (3:ℝ) ≤ n := by exact_mod_cast h3
      have hc : -(((n:ℝ)-2)/2) ≠ 0 := by
        intro h; linarith
      simp only [diss, div_eq_zero_iff, hpos.ne', or_false, mul_eq_zero, hc, false_or]
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (sq_nonneg _) (hV i)]
      constructor
      · intro h i hi
        have := h i (Finset.mem_univ _)
        rcases mul_eq_zero.mp this with h' | h'
        · exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h')
        · exact absurd h' hi.ne'
      · intro h i _
        rcases (hV i).lt_or_eq with h' | h'
        · rw [h i h']; ring
        · rw [← h', mul_zero]
    · intro h2
      subst h2
      simp [diss]
  · intro R0 rb t hR hrb hden y
    refine ⟨?_, ?_, ?_⟩
    · simp only [y, mul_zero, Real.exp_zero, mul_one]
      rw [add_sub_cancel, div_div_cancel₀ hrb.ne']
    · have h1 : HasDerivAt (fun s => 1 + (rb / R0 - 1) * Real.exp (rb * s)) ((rb / R0 - 1) * (Real.exp (rb * t) * (rb * 1))) t :=
        (((hasDerivAt_id t).const_mul rb).exp.const_mul _).const_add _
      have := (hasDerivAt_const t rb).div h1 hden.ne'
      refine this.congr_deriv ?_
      simp only [y]
      have h2 := hden.ne'
      generalize rb / R0 - 1 = k at h2 ⊢
      generalize Real.exp (rb * t) = e at h2 ⊢
      generalize hd : 1 + k * e = d at h2 ⊢
      have hk : k * e = d - 1 := by linarith
      have hk' : rb * (k * (e * (rb * 1))) = rb^2 * (d-1) := by rw [← hk]; ring
      rw [hk']
      field_simp
      ring
    · intro h
      subst h
      simp [y, div_self hrb.ne']
  · intro n m a w c u t hn hw ht
    have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n:ℝ) ≠ 0 := by linarith
    have hn2 : (n:ℝ) - 2 ≠ 0 := by
      intro h; linarith
    unfold yamabeQuot
    have h1 : (∑ i, a i * (t * u i) ^ 2) + ∑ i, ∑ j, c i j * (t * u i - t * u j) ^ 2
        = t^2 * ((∑ i, a i * u i ^ 2) + ∑ i, ∑ j, c i j * (u i - u j) ^ 2) := by
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i, w i * |t * u i| ^ (2 * (n : ℝ) / ((n : ℝ) - 2))
        = t ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) * ∑ i, w i * |u i| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [abs_mul, abs_of_pos ht, Real.mul_rpow ht.le (abs_nonneg _)]
      ring
    have h3 : (t ^ (2 * (n : ℝ) / ((n : ℝ) - 2))) ^ (((n : ℝ) - 2) / (n : ℝ)) = t^2 := by
      rw [← Real.rpow_mul ht.le, ← Real.rpow_two]
      congr 1
      field_simp
    have h4 : 0 ≤ ∑ i, w i * |u i| ^ (2 * (n : ℝ) / ((n : ℝ) - 2)) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (Real.rpow_nonneg (abs_nonneg _) _)
    rw [h1, h2, Real.mul_rpow (Real.rpow_nonneg ht.le _) h4, h3]
    exact mul_div_mul_left _ _ (pow_ne_zero 2 ht.ne')
