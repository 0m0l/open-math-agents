import OMAStatements.S_mo_391609

open Set Filter MeasureTheory Metric OMA.S_mo_391609
open scoped Topology

noncomputable section
namespace CapPrimitive

-- Put t = 1 - ‖x‖². Only the factor t ^ (-c/2) is singular at the cap.
def weight (d : ℕ) (c t : ℝ) : ℝ :=
  (1 - t) ^ (-(d : ℝ) / 2) * t ^ (-c / 2)

def prim (d : ℕ) (c t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, weight d c u

variable {d : ℕ} {c t : ℝ}

lemma weight_int (d : ℕ) (hc : c < 2) (ht : 0 ≤ t) (ht' : t < 1) :
    IntervalIntegrable (weight d c) volume 0 t := by
  apply (intervalIntegral.intervalIntegrable_rpow' (r := -c / 2) (by linarith)).continuousOn_mul
  rw [uIcc_of_le ht]
  exact (continuousOn_const.sub continuousOn_id).rpow_const
    (fun x hx => Or.inl (sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt hx.2 ht'))))

lemma prim_pos (d : ℕ) (hc : c < 2) (ht : t ∈ Ioo (0 : ℝ) 1) :
    0 < prim d c t := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (weight_int d hc ht.1.le ht.2) _ ht.1
  intro u hu
  exact mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr (hu.2.trans ht.2)) _)
    (Real.rpow_pos_of_pos hu.1 _)

lemma weight_smooth (d : ℕ) (c : ℝ) :
    ContDiffOn ℝ 1 (weight d c) (Ioo 0 1) := by
  exact ((contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne
    (fun x hx => (sub_pos.mpr hx.2).ne')).mul
    (contDiffOn_id.rpow_const_of_ne (fun x hx => hx.1.ne'))

lemma prim_deriv (d : ℕ) (hc : c < 2) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (prim d c) (weight d c t) t := by
  apply intervalIntegral.integral_hasDerivAt_right (weight_int d hc ht.1.le ht.2)
  · exact (show StronglyMeasurable (weight d c) by unfold weight; fun_prop).stronglyMeasurableAtFilter
  · exact (weight_smooth d c).continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht)

lemma prim_smooth (d : ℕ) (hc : c < 2) :
    ContDiffOn ℝ 2 (prim d c) (Ioo 0 1) := by
  apply (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).2
  refine ⟨fun t ht => (prim_deriv d hc ht).differentiableAt.differentiableWithinAt,
    fun he => by simp at he, (weight_smooth d c).congr ?_⟩
  exact fun x hx => (prim_deriv d hc hx).deriv

def slope (d : ℕ) (c t : ℝ) :=
  weight d c t * ((d : ℝ) / (2 * (1 - t)) - c / (2 * t))

lemma weight_deriv (d : ℕ) (c : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (weight d c) (slope d c t) t := by
  have h₀ := ht.1.ne'
  have h₁ := (sub_pos.mpr ht.2).ne'
  have h := (((hasDerivAt_id' t).const_sub 1).rpow_const (p := -(d : ℝ) / 2)
      (Or.inl h₁)).mul ((hasDerivAt_id' t).rpow_const (p := -c / 2) (Or.inl h₀))
  convert h using 1 <;> try rfl
  unfold slope weight
  rw [Real.rpow_sub_one h₁, Real.rpow_sub_one h₀]
  field_simp
  ring

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def rho (x : Space d) : ℝ := 1 - ‖x‖ ^ 2

def sol (c : ℝ) (x : Space d) : ℝ := prim d c (rho x)

lemma rho_smooth : ContDiff ℝ 2 (rho (d := d)) :=
  contDiff_const.sub (contDiff_norm_sq ℝ)

lemma rho_line (x : Space d) (i : Fin d) :
    HasDerivAt (fun u : ℝ => rho (x + u • EuclideanSpace.single i (1 : ℝ))) (-2 * x i) 0 := by
  have h := ((hasDerivAt_id' (0 : ℝ)).smul_const
    (EuclideanSpace.single i (1 : ℝ))).const_add x
  simpa [rho, EuclideanSpace.inner_single_right] using h.norm_sq.const_sub 1

lemma first (hc : c < 2) {x : Space d} (hx : rho x ∈ Ioo (0 : ℝ) 1) (i : Fin d) :
    pd (sol c) i x = weight d c (rho x) * (-2 * x i) := by
  have h := rho_line x i
  have he : rho (x + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) ∈ Ioo (0 : ℝ) 1 := by
    simpa using hx
  simpa [Function.comp_def, sol, pd] using ((prim_deriv d hc he).comp 0 h).deriv

lemma second (hc : c < 2) {x : Space d} (hx : rho x ∈ Ioo (0 : ℝ) 1) (i : Fin d) :
    deriv (fun t : ℝ => pd (sol c) i (x + t • EuclideanSpace.single i (1 : ℝ))) 0 =
      4 * x i ^ 2 * slope d c (rho x) - 2 * weight d c (rho x) := by
  let y (t : ℝ) := x + t • EuclideanSpace.single i (1 : ℝ)
  have hy : y 0 = x := by simp [y]
  have he : rho (y 0) ∈ Ioo (0 : ℝ) 1 := by rwa [hy]
  have hg : HasDerivAt (fun t => rho (y t)) (-2 * x i) 0 := rho_line x i
  have eq : (fun t => pd (sol c) i (y t)) =ᶠ[𝓝 0]
      (fun t => weight d c (rho (y t)) * (-2 * (x i + t))) := by
    filter_upwards [hg.continuousAt.eventually (isOpen_Ioo.eventually_mem he)] with t ht
    rw [first hc ht]
    simp [y]
  have hw := (weight_deriv d c he).comp 0 hg
  have h := hw.mul (((hasDerivAt_id' (0 : ℝ)).const_add (x i)).const_mul (-2))
  refine eq.deriv_eq.trans (h.deriv.trans ?_)
  simp only [Function.comp_apply, hy]
  ring

lemma equation (hc : c < 2) {x : Space d} (hx : rho x ∈ Ioo (0 : ℝ) 1) :
    (1 - ‖x‖ ^ 2) * lap (sol c) x - c * ∑ i, x i * pd (sol c) i x = 0 := by
  have sq : ∑ i, (x i) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs]
  have hl : lap (sol c) x =
      4 * ‖x‖ ^ 2 * slope d c (rho x) - d * (2 * weight d c (rho x)) := by
    unfold lap
    simp_rw [second hc hx]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sq]
    simp
  have hr : ∑ i, x i * pd (sol c) i x = (-2 * weight d c (rho x)) * ‖x‖ ^ 2 := by
    conv_rhs => rhs; rw [← sq]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [first hc hx]
    ring
  rw [hl, hr]
  change rho x * _ - _ = 0
  have h₀ := hx.1.ne'
  have h₁ := (sub_pos.mpr hx.2).ne'
  have e : ‖x‖ ^ 2 = 1 - rho x := by unfold rho; ring
  rw [e]
  unfold slope
  field_simp
  ring

end CapPrimitive
end

open CapPrimitive

theorem OMA.solution : type_of% @OMA.S_mo_391609.main := by
  intro d c _ _ hc z hz r hr hr'
  have lower {x : Space d} (hx : x ∈ ball z r) : 1 - r < ‖x‖ := by
    have h := abs_le.mp (abs_norm_sub_norm_le x z)
    have hdist := mem_ball.mp hx
    rw [dist_eq_norm] at hdist
    linarith [h.1]
  have inside : MapsTo rho (ball (0 : Space d) 1 ∩ ball z r) (Ioo (0 : ℝ) 1) := by
    intro x hx
    have h₀ : 0 < ‖x‖ := lt_trans (sub_pos.mpr hr') (lower hx.2)
    have h₁ : ‖x‖ < 1 := by simpa using mem_ball.mp hx.1
    exact ⟨sub_pos.mpr (by nlinarith), sub_lt_self _ (sq_pos_of_pos h₀)⟩
  refine ⟨sol c, ?_, ?_, (prim_smooth d hc).comp rho_smooth.contDiffOn inside,
    fun x hx => equation hc (inside hx), fun x hx => prim_pos d hc (inside hx)⟩
  · -- The cap stays away from the centre. A single compact interval suffices.
    have ha : 0 ≤ 1 - (1 - r) ^ 2 := by nlinarith
    have hb : 1 - (1 - r) ^ 2 < 1 := sub_lt_self _ (sq_pos_of_pos (sub_pos.mpr hr'))
    have h := intervalIntegral.continuousOn_primitive_interval' (weight_int d hc ha hb)
      left_mem_uIcc
    refine h.comp rho_smooth.continuous.continuousOn ?_
    intro x hx
    have h₁ : ‖x‖ ≤ 1 := by simpa using mem_closedBall.mp hx.1
    have h₂ := lower hx.2
    rw [uIcc_of_le ha]
    change 0 ≤ 1 - ‖x‖ ^ 2 ∧ 1 - ‖x‖ ^ 2 ≤ 1 - (1 - r) ^ 2
    constructor <;> nlinarith [norm_nonneg x]
  · intro x hx _
    simp [sol, prim, rho, hx]
