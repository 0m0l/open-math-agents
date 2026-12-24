import OMAStatements.S_mo_84465

open OMA.S_mo_84465

namespace OMA.P_mo_84465

open MeasureTheory

lemma eig (h : ℝ) (hh : 0 < h) :
    IsEigenvalue (volume : Measure ℝ) (fun x : ℝ => x ^ 2) h (Real.sqrt h) := by
  set s := Real.sqrt h with hsdef
  have hs : 0 < s := Real.sqrt_pos.mpr hh
  have hss : s * s = h := Real.mul_self_sqrt hh.le
  set c : ℝ := 1 / (2 * s) with hcdef
  have hc : 0 < c := by positivity
  have hd1 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-c * x ^ 2))
      (-(2 * c) * x * Real.exp (-c * x ^ 2)) x := by
    intro x
    have := ((hasDerivAt_pow 2 x).const_mul (-c)).exp
    exact this.congr_deriv (by push_cast; ring)
  have hD1 : deriv (fun x : ℝ => Real.exp (-c * x ^ 2)) =
      fun x => -(2 * c) * x * Real.exp (-c * x ^ 2) := by
    funext x
    exact (hd1 x).deriv
  have hd2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -(2 * c) * x * Real.exp (-c * x ^ 2))
      ((-(2 * c) + 4 * c ^ 2 * x ^ 2) * Real.exp (-c * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -(2 * c) * x) (-(2 * c)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(2 * c))
    have := h1.mul (hd1 x)
    exact this.congr_deriv (by ring)
  refine ⟨fun x => Real.exp (-c * x ^ 2), ?_, ?_, ?_, ?_, ?_⟩
  · intro hu
    have := congrFun hu 0
    simp at this
  · fun_prop
  · have hb : (0 : ℝ) < 2 * c := by positivity
    convert integrable_exp_neg_mul_sq hb using 1
    funext x
    rw [sq, ← Real.exp_add]
    ring_nf
  · have hb : (0 : ℝ) < 2 * c := by positivity
    convert integrable_rpow_mul_exp_neg_mul_sq hb (s := ((4 : ℕ) : ℝ)) (by norm_num) using 1
    funext x
    rw [Real.rpow_natCast, mul_pow, sq (Real.exp _), ← Real.exp_add]
    ring_nf
  · intro x
    rw [InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one, hD1,
      (hd2 x).deriv]
    have hch : 2 * c * h = s := by
      rw [hcdef, ← hss]; field_simp
    have hc2 : 4 * c ^ 2 * h = 1 := by
      rw [hcdef, ← hss]; field_simp; ring
    linear_combination (Real.exp (-c * x ^ 2)) * hch - (x ^ 2 * Real.exp (-c * x ^ 2)) * hc2

end OMA.P_mo_84465

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84465.main) := by
  intro H
  have hbr : ∀ h : ℝ, 0 < h →
      (h : ℂ) ^ (((1 : ℝ) / 2 : ℝ) : ℂ) = ((Real.sqrt h : ℝ) : ℂ) := by
    intro h hh
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hh.le]
  obtain ⟨a, ha⟩ := H ℝ MeasureTheory.volume (fun x : ℝ => x ^ 2) Complex.slitPlane
    (fun z : ℂ => z ^ (((1 : ℝ) / 2 : ℝ) : ℂ))
    (contDiff_id.pow 2)
    (by
      intro R
      refine ⟨|R| + 1, fun x hx => ?_⟩
      rw [Real.norm_eq_abs] at hx
      have h1 := le_abs_self R
      have h2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
      nlinarith [abs_nonneg R])
    Complex.isOpen_slitPlane Complex.zero_notMem_slitPlane
    (fun h hh => Complex.ofReal_mem_slitPlane.mpr hh)
    (fun z hz => (differentiableAt_id.cpow_const hz).differentiableWithinAt)
    (fun h hh => ⟨Real.sqrt h, hbr h hh, OMA.P_mo_84465.eig h hh⟩)
  obtain ⟨C, δ, hC, hδ, hb⟩ := ha 0
  set t : ℝ := min (min (δ / 2) (1 / 2)) (1 / (4 * (C + 1))) with htdef
  have ht : 0 < t := by positivity
  have ht1 : t ≤ 1 / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have htd : t ≤ δ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
  have htC : t ≤ 1 / (4 * (C + 1)) := min_le_right _ _
  have hCt : C * t ≤ 1 / 4 := by
    rw [le_div_iff₀ (by positivity)] at htC
    nlinarith
  have e1 := hb (t ^ 2) (by positivity) (by nlinarith)
  have e2 := hb ((t / 2) ^ 2) (by positivity) (by nlinarith)
  rw [hbr _ (by positivity)] at e1 e2
  simp only [Complex.ofReal_re, Real.sqrt_sq ht.le, Real.sqrt_sq (by positivity : (0:ℝ) ≤ t / 2),
    zero_add, Finset.sum_range_one, pow_zero, mul_one] at e1 e2
  have a1 := (abs_le.mp e1).2
  have a2 := (abs_le.mp e2).1
  nlinarith [mul_le_mul_of_nonneg_left hCt ht.le]
