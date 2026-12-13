import OMAStatements.S_mo_331407

open OMA.S_mo_331407 Filter
open scoped Topology

namespace OMA.P_mo_331407

theorem h_one_sub (u : ℝ) : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by
  simpa using (hasDerivAt_id u).const_sub 1

theorem iter_P (n j : ℕ) :
    iteratedDeriv j (fun u : ℝ => (1 - u) ^ n) = fun u => pTerm n j u := by
  induction j with
  | zero => funext u; simp [pTerm]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext u
    unfold pTerm
    have hd : HasDerivAt
        (fun u : ℝ => (-1) ^ j * ((n.descFactorial j : ℕ) : ℝ) * (1 - u) ^ (n - j))
        ((-1) ^ j * ((n.descFactorial j : ℕ) : ℝ) *
          (((n - j : ℕ) : ℝ) * (1 - u) ^ (n - j - 1) * (-1))) u :=
      ((h_one_sub u).pow (n - j)).const_mul _
    rw [hd.deriv, Nat.descFactorial_succ, Nat.sub_sub]
    push_cast
    ring

theorem iter_L (k : ℕ) : ∀ u : ℝ, u < 1 →
    iteratedDeriv k (fun u : ℝ => Real.log (1 - u)) u = logTerm k u := by
  induction k with
  | zero => intro u _; simp [logTerm]
  | succ k ih =>
    intro u hu
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun u : ℝ => Real.log (1 - u)) =ᶠ[𝓝 u] logTerm k :=
      Filter.eventually_of_mem (Iio_mem_nhds hu) (fun v hv => ih v hv)
    rw [hev.deriv_eq]
    have hne : (1 - u) ≠ 0 := (sub_pos.mpr hu).ne'
    cases k with
    | zero =>
      have hd : HasDerivAt (logTerm 0) ((-1) / (1 - u)) u :=
        (h_one_sub u).log hne
      rw [hd.deriv]
      simp [logTerm, div_eq_mul_inv]
    | succ k =>
      have hz := (hasDerivAt_zpow (-1 - (k : ℤ)) (1 - u) (Or.inl hne)).comp u (h_one_sub u)
      have hd : HasDerivAt (logTerm (k + 1))
          ((-1 : ℝ) ^ (k + 1) * ((-1 : ℝ) ^ k * k.factorial *
            (((-1 - (k : ℤ) : ℤ) : ℝ) * (1 - u) ^ (-1 - (k : ℤ) - 1) * (-1)))) u :=
        (hz.const_mul _).const_mul _
      rw [hd.deriv]
      simp only [logTerm]
      rw [show (-1 - (k : ℤ) - 1) = -1 - ((k + 1 : ℕ) : ℤ) by push_cast; ring]
      push_cast [Nat.factorial_succ]
      ring

theorem iter_D (n : ℕ) (t : ℝ) (k : ℕ) : ∀ u : ℝ, u * t < 1 →
    iteratedDeriv k (fun u : ℝ => ((1 - u * t) ^ (n + 1))⁻¹) u = denTerm n k t u := by
  induction k with
  | zero =>
    intro u _
    simp only [iteratedDeriv_zero, denTerm, pow_zero, Finset.prod_range_zero, one_mul,
      Nat.cast_zero, sub_zero]
    rw [zpow_neg]
    norm_cast
  | succ k ih =>
    intro u hu
    rw [iteratedDeriv_succ]
    have hopen : IsOpen {v : ℝ | v * t < 1} :=
      isOpen_lt (continuous_id.mul continuous_const) continuous_const
    have hev : iteratedDeriv k (fun u : ℝ => ((1 - u * t) ^ (n + 1))⁻¹) =ᶠ[𝓝 u] denTerm n k t :=
      Filter.eventually_of_mem (hopen.mem_nhds hu) (fun v hv => ih v hv)
    rw [hev.deriv_eq]
    have hne : (1 - u * t) ≠ 0 := (sub_pos.mpr hu).ne'
    have h1 : HasDerivAt (fun u : ℝ => 1 - u * t) (-t) u := by
      simpa using ((hasDerivAt_id u).mul_const t).const_sub 1
    have hz := (hasDerivAt_zpow (-(n + 1 : ℤ) - (k : ℤ)) (1 - u * t) (Or.inl hne)).comp u h1
    have hd : HasDerivAt (denTerm n k t)
        (t ^ k * ((-1 : ℝ) ^ k * ((∏ j ∈ Finset.range k, ((-(n + 1 : ℤ) : ℝ) - j)) *
          ((((-(n + 1 : ℤ) - (k : ℤ)) : ℤ) : ℝ) * (1 - u * t) ^ (-(n + 1 : ℤ) - (k : ℤ) - 1) *
            (-t))))) u :=
      ((hz.const_mul _).const_mul _).const_mul _
    rw [hd.deriv]
    simp only [denTerm]
    rw [show (-(n + 1 : ℤ) - (k : ℤ) - 1) = -(n + 1 : ℤ) - ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      Finset.prod_range_succ]
    push_cast
    ring

end OMA.P_mo_331407

open OMA.P_mo_331407 in
theorem OMA.solution : type_of% @OMA.S_mo_331407.main := by
  intro n t u hn ht0 ht1 hu0 hu1
  have hut : u * t < 1 := by nlinarith
  have hf : f n t = fun u => ((1 - u) ^ n * Real.log (1 - u)) * ((1 - u * t) ^ (n + 1))⁻¹ := by
    funext v; simp only [f]; rw [div_eq_mul_inv]
  have hPc : ∀ m : ℕ, ContDiffAt ℝ m (fun u : ℝ => (1 - u) ^ n) u := fun m =>
    ((contDiff_const.sub contDiff_id).pow n).contDiffAt
  have hLc : ∀ m : ℕ, ContDiffAt ℝ m (fun u : ℝ => Real.log (1 - u)) u := fun m =>
    (Real.contDiffAt_log.mpr (sub_pos.mpr hu1).ne').comp u (contDiffAt_const.sub contDiffAt_id)
  have hDc : ∀ m : ℕ, ContDiffAt ℝ m (fun u : ℝ => ((1 - u * t) ^ (n + 1))⁻¹) u := fun m =>
    ((contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)).pow (n + 1)).inv
      (pow_ne_zero _ (sub_pos.mpr hut).ne')
  have hinner : ∀ i ∈ Finset.range (n + 1),
      iteratedDeriv i (fun u : ℝ => (1 - u) ^ n * Real.log (1 - u)) u =
        ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * pTerm n j u * logTerm (i - j) u := by
    intro i _
    rw [iteratedDeriv_fun_mul (hPc i) (hLc i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [iter_P n j, iter_L (i - j) u hu1]
  rw [hf, iteratedDeriv_fun_mul ((hPc n).mul (hLc n)) (hDc n)]
  unfold bound
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [hinner i hi, iter_D n t (n - i) u hut, Finset.mul_sum, Finset.sum_mul]
  exact Finset.abs_sum_le_sum_abs _ _
