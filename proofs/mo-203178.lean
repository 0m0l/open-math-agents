import OMAStatements.S_mo_203178

open MeasureTheory

namespace OMA.S_mo_203178

lemma trace5 (a : ℝ) (ha : 1 ≤ a) (u : ℝ → ℝ) (hu : regular u) :
    ends a (u 0) (u 1) ≤ 5 * bulk a u := by
  have hd : Differentiable ℝ u := hu.differentiable (by norm_num)
  have hc : Continuous (deriv u) := hu.continuous_deriv (le_refl _)
  have huc : Continuous u := hd.continuous
  set g : ℝ → ℝ := fun t => (2*t-1) * u t ^ 2
  set g' : ℝ → ℝ := fun t => 2 * u t ^ 2 + (2*t-1) * (2 * u t * deriv u t)
  have hg : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt g (g' t) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => 2*t-1) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).sub_const 1
    have h2 : HasDerivAt (fun t => u t ^ 2) (2 * u t * deriv u t) t := by
      have hu' : HasDerivAt u (deriv u t) t := (hd t).hasDerivAt
      have := hu'.mul hu'
      have e : (fun t => u t ^ 2) = u * u := by funext s; simp [sq]
      rw [e]
      exact this.congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    show _ = 2 * u t ^ 2 + (2*t-1) * (2 * u t * deriv u t)
    ring
  have hgc : Continuous g' := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hg (hgc.intervalIntegrable 0 1)
  have hmono : ∫ t in (0:ℝ)..1, a * g' t ≤ ∫ t in (0:ℝ)..1, 5 * ((deriv u t)^2 + (a*u t)^2) := by
    apply intervalIntegral.integral_mono_on (by norm_num)
    · exact (by fun_prop : Continuous fun t => a * g' t).intervalIntegrable 0 1
    · exact (by fun_prop : Continuous fun t => 5 * ((deriv u t)^2 + (a*u t)^2)).intervalIntegrable 0 1
    · intro t ht
      obtain ⟨h0, h1⟩ := ht
      try simp only [g']
      have hs : (2*t-1)^2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg (a * u t - (2*t-1) * deriv u t), mul_le_mul_of_nonneg_right hs (sq_nonneg (deriv u t)),
        mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ a - 1) (by linarith : (0:ℝ) ≤ a)) (sq_nonneg (u t)),
        sq_nonneg (deriv u t), sq_nonneg (a * u t)]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hint] at hmono
  unfold ends bulk
  try simp only [g] at hmono
  convert hmono using 1
  ring

lemma ext5 (a : ℝ) (ha : 1 ≤ a) (x y : ℝ) :
    ∃ u : ℝ → ℝ, regular u ∧ u 0 = x ∧ u 1 = y ∧ bulk a u ≤ 5 * ends a x y := by
  set c := Real.exp (-a) with hcdef
  have hc0 : 0 < c := Real.exp_pos _
  have hc2 : c ≤ 1/2 := by
    have : Real.exp 1 ≤ Real.exp a := Real.exp_le_exp.mpr ha
    have h2 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have : c * Real.exp a = 1 := by rw [hcdef, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    nlinarith
  have hden : 0 < 1 - c^2 := by nlinarith
  set α := (x - c*y)/(1-c^2)
  set β := (y - c*x)/(1-c^2)
  set u : ℝ → ℝ := fun t => α * Real.exp (-a*t) + β * Real.exp (a*(t-1))
  have e1 : ∀ t, HasDerivAt (fun t => Real.exp (-a*t)) (-a * Real.exp (-a*t)) t := by
    intro t
    have := ((hasDerivAt_id' t).const_mul (-a)).exp
    convert this using 1; ring
  have e2 : ∀ t, HasDerivAt (fun t => Real.exp (a*(t-1))) (a * Real.exp (a*(t-1))) t := by
    intro t
    have := (((hasDerivAt_id' t).sub_const 1).const_mul a).exp
    convert this using 1; ring
  have hdu : ∀ t, deriv u t = -a * α * Real.exp (-a*t) + a * β * Real.exp (a*(t-1)) := by
    intro t
    have := ((e1 t).const_mul α).add ((e2 t).const_mul β)
    have h' : HasDerivAt u (α * (-a * Real.exp (-a * t)) + β * (a * Real.exp (a * (t - 1)))) t := this
    rw [h'.deriv]; ring
  have hexp0 : Real.exp (a*(0-1)) = c := by rw [hcdef]; congr 1; ring
  have hexp1 : Real.exp (-a*1) = c := by rw [hcdef]; congr 1; ring
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · unfold regular; try simp only [u]; fun_prop
  · try simp only [u]; rw [hexp0]; simp only [mul_zero, Real.exp_zero, α, β]
    field_simp; ring
  · try simp only [u]; rw [hexp1]; simp only [sub_self, mul_zero, Real.exp_zero, α, β]
    field_simp; ring
  · set G : ℝ → ℝ := fun t => a * (β^2 * Real.exp (a*(t-1))^2 - α^2 * Real.exp (-a*t)^2)
    have hG : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt G ((deriv u t)^2 + (a * u t)^2) t := by
      intro t _
      rw [hdu]
      have := ((((e2 t).fun_pow 2).const_mul (β^2)).sub (((e1 t).fun_pow 2).const_mul (α^2))).const_mul a
      refine HasDerivAt.congr_deriv this ?_
      have hut : u t = α * Real.exp (-a*t) + β * Real.exp (a*(t-1)) := rfl
      rw [hut]
      norm_num
      ring
    have hcont : Continuous fun t => (deriv u t)^2 + (a * u t)^2 := by
      simp_rw [hdu]; try simp only [u]; fun_prop
    unfold bulk
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 1)]
    try simp only [G]
    rw [hexp0, hexp1]
    simp only [sub_self, mul_zero, Real.exp_zero, α, β, ends]
    rw [div_pow, div_pow]
    have hx : 0 ≤ (x - c*y)^2 + (y - c*x)^2 := by positivity
    have key : ((x - c*y)^2 + (y - c*x)^2) / (1 - c^2) ≤ 5 * (x^2+y^2) := by
      rw [div_le_iff₀ hden]
      nlinarith [sq_nonneg (x+y), sq_nonneg (x-y), mul_pos hc0 hc0, sq_nonneg x, sq_nonneg y,
        mul_nonneg (mul_nonneg hc0.le hc0.le) (sq_nonneg x), mul_nonneg (mul_nonneg hc0.le hc0.le) (sq_nonneg y),
        mul_nonneg hc0.le (sq_nonneg (x+y)), mul_nonneg hc0.le (sq_nonneg (x-y))]
    have : a * ((y - c * x) ^ 2 / (1 - c ^ 2) ^ 2 * 1 ^ 2 - (x - c * y) ^ 2 / (1 - c ^ 2) ^ 2 * c ^ 2) -
        a * ((y - c * x) ^ 2 / (1 - c ^ 2) ^ 2 * c ^ 2 - (x - c * y) ^ 2 / (1 - c ^ 2) ^ 2 * 1 ^ 2)
        = a * (((x - c*y)^2 + (y - c*x)^2) / (1 - c^2)) := by
      field_simp; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left key (by linarith : (0:ℝ) ≤ a)
    linarith

end OMA.S_mo_203178

open OMA.S_mo_203178 in
theorem OMA.solution : type_of% @OMA.S_mo_203178.main := by
  refine ⟨5, by norm_num, fun n a ha => ⟨fun u hu => ?_, fun x y => ?_⟩⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => trace5 (a j) (ha j) (u j) (hu j)
  · choose u hu using fun j => ext5 (a j) (ha j) (x j) (y j)
    refine ⟨u, fun j => ⟨(hu j).1, (hu j).2.1, (hu j).2.2.1⟩, ?_⟩
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (hu j).2.2.2
