import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_109_R1

/-!
Expand the mixed cubic moment in Conrey and Ghosh's sixth-moment model
(arXiv:math/9807187) before integrating. The triple (a,b,c), with indices
starting at one, enters at 2π max(a,b,c). The leading Stirling phase has
stationary point 2π ab/c. This lies above the activation threshold exactly
when c ≤ min(a,b). The first sum also imposes the upper endpoint T. The
two estimates below concern disjoint families.
-/
open Complex Filter Real MeasureTheory Set RiemannZetaMoments
open scoped Classical Topology ComplexConjugate Nat
namespace OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1
noncomputable section

def H1 : Prop :=
  let line (t : ℝ) : ℂ := (1/2 : ℂ) + I*t
  let rot (t : ℝ) : ℂ := Gammaℝ (line t) / conj (Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cut (t : ℝ) : ℕ := ⌊t/(2*π)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))
  let top (x : (ℕ × ℕ × ℕ)) : ℕ := max x.1 (max x.2.1 x.2.2)
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ := ((top x + 1 : ℕ) : ℝ) * (2*π)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rot t * coef x.1 t * coef x.2.1 t * conj (coef x.2.2 t)).re
  let contribution (T : ℝ) (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ∫ t in (Ici (entry x) ∩ Ioc 0 T), term x t
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*π) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let scale (T : ℝ) : ℝ := (T * Real.log T ^ 9) * (arithmeticFactor 3 / 9!)
  Tendsto (fun T => (∑ x ∈ (box (cut T)).filter (inside T), contribution T x) / scale T)
      atTop (𝓝 7)

def H2 : Prop :=
  let line (t : ℝ) : ℂ := (1/2 : ℂ) + I*t
  let rot (t : ℝ) : ℂ := Gammaℝ (line t) / conj (Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cut (t : ℝ) : ℕ := ⌊t/(2*π)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))
  let top (x : (ℕ × ℕ × ℕ)) : ℕ := max x.1 (max x.2.1 x.2.2)
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ := ((top x + 1 : ℕ) : ℝ) * (2*π)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rot t * coef x.1 t * coef x.2.1 t * conj (coef x.2.2 t)).re
  let contribution (T : ℝ) (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ∫ t in (Ici (entry x) ∩ Ioc 0 T), term x t
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*π) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let scale (T : ℝ) : ℝ := (T * Real.log T ^ 9) * (arithmeticFactor 3 / 9!)
  Tendsto (fun T => (∑ x ∈ (box (cut T)).filter (fun x => ¬inside T x), contribution T x) / scale T)
      atTop (𝓝 0)

/-- The stationary point of the leading phase is at or after entry exactly in this range. -/
theorem lower_endpoint_test (a b c : ℕ) :
    (max (a+1) (max (b+1) (c+1))) * (c+1) ≤ (a+1)*(b+1) ↔ c ≤ min a b := by
  constructor
  · intro h
    have ha := Nat.mul_le_mul_right (c+1) (le_max_left (a+1) (max (b+1) (c+1)))
    have hb := Nat.mul_le_mul_right (c+1) ((le_max_left (b+1) (c+1)).trans
      (le_max_right (a+1) (max (b+1) (c+1))))
    have hcb : c+1 ≤ b+1 := Nat.le_of_mul_le_mul_left (ha.trans h) (by omega)
    have hc : (c+1)*(b+1) ≤ (a+1)*(b+1) := (Nat.mul_comm ..).trans_le (hb.trans h)
    have hca := Nat.le_of_mul_le_mul_right hc (by omega)
    omega
  · intro h
    by_cases hab : a ≤ b
    · rw [max_eq_left (by omega : c+1 ≤ b+1), max_eq_right (by omega : a+1 ≤ b+1),
        Nat.mul_comm (b+1)]
      exact Nat.mul_le_mul_right _ (by omega)
    · rw [max_eq_left (by omega : c+1 ≤ b+1), max_eq_left (by omega : b+1 ≤ a+1)]
      exact Nat.mul_le_mul_left _ (by omega)
theorem main : H1 → H2 → OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1.H3 := by
  intro h₁ h₂
  classical
  let line (t : ℝ) : ℂ := (1/2 : ℂ) + I*t
  let rot (t : ℝ) : ℂ := Gammaℝ (line t) / conj (Gammaℝ (line t))
  let coef (i : ℕ) (t : ℝ) : ℂ :=
    ((i+1).divisors.card : ℂ) * ((i+1 : ℕ) : ℂ) ^ (-line t)
  let cut (t : ℝ) : ℕ := ⌊t/(2*π)⌋₊
  let box (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range N) ×ˢ ((Finset.range N) ×ˢ (Finset.range N))
  let top (x : (ℕ × ℕ × ℕ)) : ℕ := max x.1 (max x.2.1 x.2.2)
  let entry (x : (ℕ × ℕ × ℕ)) : ℝ := ((top x + 1 : ℕ) : ℝ) * (2*π)
  let term (x : (ℕ × ℕ × ℕ)) (t : ℝ) : ℝ :=
    (rot t * coef x.1 t * coef x.2.1 t * conj (coef x.2.2 t)).re
  let contribution (T : ℝ) (x : (ℕ × ℕ × ℕ)) : ℝ :=
    ∫ t in (Ici (entry x) ∩ Ioc 0 T), term x t
  let inside (T : ℝ) (x : (ℕ × ℕ × ℕ)) : Prop :=
    x.2.2 ≤ min x.1 x.2.1 ∧
      (2*π) * ((x.1+1 : ℕ) : ℝ) * ((x.2.1+1 : ℕ) : ℝ) ≤ T * ((x.2.2+1 : ℕ) : ℝ)
  let scale (T : ℝ) : ℝ := (T * Real.log T ^ 9) * (arithmeticFactor 3 / 9!)
  have gamma_ne (t : ℝ) : Gammaℝ (line t) ≠ 0 :=
    Gammaℝ_ne_zero_of_re_pos (by norm_num [line])
  have contLine : Continuous line := by unfold line; fun_prop
  have contRot : Continuous rot := by
    have hi := differentiable_Gammaℝ_inv.continuous.comp contLine
    have hg := hi.inv₀ (fun t => inv_ne_zero (gamma_ne t))
    change Continuous (fun t => ((Gammaℝ (line t))⁻¹)⁻¹) at hg
    simp only [inv_inv] at hg
    exact hg.div (continuous_conj.comp hg) (fun t => by simpa using gamma_ne t)
  have contCoef (i : ℕ) : Continuous (coef i) := by
    apply continuous_const.mul
    exact contLine.neg.const_cpow (Or.inl (by exact_mod_cast Nat.succ_ne_zero i))
  have contTerm (x : (ℕ × ℕ × ℕ)) : Continuous (term x) :=
    continuous_re.comp (((contRot.mul (contCoef x.1)).mul (contCoef x.2.1)).mul
      (continuous_conj.comp (contCoef x.2.2)))

  have box_iff (x : (ℕ × ℕ × ℕ)) (t : ℝ) :
      x ∈ box (cut t) ↔ entry x ≤ t := by
    have hp : 0 < 2 * π := by positivity
    simp only [box, Finset.mem_product, Finset.mem_range]
    change _ ↔ ((top x + 1 : ℕ) : ℝ) * (2*π) ≤ t
    rw [← le_div_iff₀ hp, ← Nat.le_floor_iff' (Nat.succ_ne_zero (top x))]
    simp [cut, top]

  have expand (N : ℕ) (t : ℝ) :
      let D := ∑ i ∈ Finset.range N, coef i t
      ‖rot t * D‖ ^ 2 * (rot t * D).re = ∑ x ∈ box N, term x t := by
    intro D
    have hr : ‖rot t‖ = 1 := by
      simp [rot, norm_ne_zero_iff.mpr (gamma_ne t)]
    have hh : ((‖D‖ ^ 2 : ℝ) : ℂ) = D * conj D := by
      rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, mul_comm]
    calc
      _ = (((‖D‖ ^ 2 : ℝ) : ℂ) * (rot t * D)).re := by
        rw [norm_mul, hr, one_mul, Complex.re_ofReal_mul]
      _ = (rot t * D * D * conj D).re := by rw [hh]; congr 1; ring
      _ = _ := by
        simp only [D, map_sum, box, Finset.sum_product_right, Finset.sum_mul, Finset.mul_sum,
          Complex.re_sum, term]

  have splitIntegral (T : ℝ) (hT : 0 ≤ T) :
      (∫ t in (0:ℝ)..T, ‖rot t * (∑ i ∈ Finset.range (cut t), coef i t)‖ ^ 2 *
        (rot t * (∑ i ∈ Finset.range (cut t), coef i t)).re) =
        ∑ x ∈ box (cut T), contribution T x := by
    rw [intervalIntegral.integral_of_le hT]
    let D := Ioc (0:ℝ) T
    have hinter (x : (ℕ × ℕ × ℕ)) :
        IntegrableOn ((Ici (entry x)).indicator (term x)) D := by
      exact ((contTerm x).integrableOn_Icc.mono_set Ioc_subset_Icc_self).indicator measurableSet_Ici
    calc
      _ = ∫ t in D, ∑ x ∈ box (cut T), (Ici (entry x)).indicator (term x) t := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro t ht
        dsimp only
        rw [expand (cut t) t]
        have sub : box (cut t) ⊆ box (cut T) := by
          intro x hx
          exact (box_iff x T).2 (((box_iff x t).1 hx).trans ht.2)
        apply Finset.sum_subset_zero_on_sdiff sub
        · intro x hx
          exact Set.indicator_of_notMem (fun h => (Finset.mem_sdiff.mp hx).2 ((box_iff x t).2 h)) _
        · intro x hx
          exact (Set.indicator_of_mem ((box_iff x t).1 hx) _).symm
      _ = _ := by
        rw [MeasureTheory.integral_finsetSum _ (fun x _ => hinter x)]
        apply Finset.sum_congr rfl
        intro x _
        rw [MeasureTheory.integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]

  change Tendsto (fun T => (∑ x ∈ (box (cut T)).filter (inside T), contribution T x) / scale T) atTop (𝓝 7) at h₁
  change Tendsto (fun T => (∑ x ∈ (box (cut T)).filter (fun x => ¬inside T x), contribution T x) / scale T) atTop (𝓝 0) at h₂
  unfold OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1.H3
  have h := h₁.add h₂
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  change (_ / scale T + _ / scale T) = _ / scale T
  rw [← add_div, Finset.sum_filter_add_sum_filter_not, ← splitIntegral T hT]

end
end OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H3_R1
