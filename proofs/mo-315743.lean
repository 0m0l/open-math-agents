import OMAStatements.S_mo_315743

namespace OMA.S_mo_315743

section
open Set InnerProductSpace

private theorem finite_hull_iff {d : ℕ} {s : Set (Space d)} (hs : s.Finite)
    (hne : s.Nonempty) {t : ℝ} (ht : 0 ≤ t) :
    Metric.closedBall (0 : Space d) t ⊆ convexHull ℝ s ↔
      ∀ x : Space d, ∃ v ∈ s, t*‖x‖ ≤ inner ℝ x v := by
  constructor
  · intro h x
    let f := toDual ℝ (Space d) x
    obtain ⟨a,ha,hmax⟩ := s.exists_max_image f hs hne
    refine ⟨a,ha,?_⟩
    by_cases hx : x = 0
    · simp [hx]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let z := (t / ‖x‖) • x
    have hz : z ∈ Metric.closedBall (0 : Space d) t := by
      rw [Metric.mem_closedBall, dist_zero_right]
      simp [z, norm_smul, Real.norm_of_nonneg (div_nonneg ht (norm_nonneg _)), hn]
    have hbound : convexHull ℝ s ⊆ {y | f y ≤ f a} :=
      convexHull_min (fun y hy => hmax y hy) (convex_halfSpace_le f.isLinear (f a))
    have hv : f z ≤ f a := hbound (h hz)
    change inner ℝ x ((t / ‖x‖) • x) ≤ inner ℝ x a at hv
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hv
    convert hv using 1
    field_simp
  · intro h z hz
    by_contra hnot
    obtain ⟨f,c,hc,hz'⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ s)
      (hs.isClosed_convexHull ℝ) hnot
    let x := (toDual ℝ (Space d)).symm f
    obtain ⟨a,ha,hax⟩ := h x
    have hfx (y : Space d) : inner ℝ x y = f y := toDual_symm_apply
    rw [hfx] at hax
    have hza : f z ≤ t * ‖x‖ := by
      rw [← hfx, mul_comm]
      exact (real_inner_le_norm x z).trans
        (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall, dist_zero_right] using hz) (norm_nonneg _))
    exact (not_lt_of_ge (hza.trans hax)) (lt_trans (hc a (subset_convexHull ℝ s ha)) hz')

theorem ordinary_iff {d m : ℕ} (v : Fin m → Space d) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    Metric.closedBall (0 : Space d) t ⊆ convexHull ℝ (Set.range v) ↔
      ∀ x : Space d, ∃ i : Fin m, t*‖x‖ ≤ inner ℝ (v i) x := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rw [finite_hull_iff (finite_range v) (range_nonempty v) ht]
  constructor
  · intro h x
    obtain ⟨_,⟨i,rfl⟩,hi⟩ := h x
    exact ⟨i, hi.trans_eq (real_inner_comm _ _)⟩
  · intro h x
    obtain ⟨i, hi⟩ := h x
    exact ⟨v i, ⟨i,rfl⟩, hi.trans_eq (real_inner_comm _ _)⟩

theorem contains_iff {d m : ℕ} (v : Fin m → Space d) (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    ContainsBall v t ↔ ∀ x : Space d, ∃ i : Fin m, t*‖x‖ ≤ |inner ℝ (v i) x| := by
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  unfold ContainsBall symHull
  rw [finite_hull_iff ((finite_range v).union (finite_range _)) ((range_nonempty v).inl) ht]
  constructor
  · intro h x
    obtain ⟨a,ha,hax⟩ := h x
    rcases ha with ⟨i,rfl⟩ | ⟨i,rfl⟩
    · exact ⟨i, hax.trans (by rw [real_inner_comm]; exact le_abs_self _)⟩
    · rw [inner_neg_right, real_inner_comm] at hax
      exact ⟨i, hax.trans (neg_le_abs _)⟩
  · intro h x
    obtain ⟨i, hi⟩ := h x
    rw [real_inner_comm x (v i)] at hi
    rcases le_total 0 (inner ℝ x (v i)) with hp | hn
    · exact ⟨v i, Or.inl ⟨i,rfl⟩, by simpa [abs_of_nonneg hp] using hi⟩
    · exact ⟨-v i, Or.inr ⟨i,rfl⟩, by simpa [abs_of_nonpos hn] using hi⟩
end

private def polarity (b : Bool) : ℝ := if b then 1 else -1

private def signPoint {d : ℕ} (s : Fin d → Bool) : Space d :=
  WithLp.toLp 2 (fun j => polarity (s j))

private theorem signPoint_norm {d : ℕ} (s : Fin d → Bool) :
    ‖signPoint s‖ = Real.sqrt d := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  congr 1
  have each (j : Fin d) : (signPoint s j)^2 = 1 := by
    change (polarity (s j))^2 = 1
    cases s j <;> norm_num [polarity]
  simp [each]

private theorem sign_exp_sum {d : ℕ} (v : Space d) (l : ℝ) :
    (∑ s : Fin d → Bool, Real.exp (l * inner ℝ v (signPoint s))) ≤
      2^d * Real.exp (l^2 * ‖v‖^2 / 2) := by
  let f (j : Fin d) (b : Bool) := Real.exp (l * v j * polarity b)
  have hinner (s : Fin d → Bool) :
      Real.exp (l * inner ℝ v (signPoint s)) = ∏ j, f j (s j) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    apply congrArg Real.exp
    change l * (polarity (s j) * star (v j)) = l * v j * polarity (s j)
    rw [star_trivial]
    ring
  have hfactor : (∑ s : Fin d → Bool, ∏ j, f j (s j)) = ∏ j, ∑ b : Bool, f j b := by
    simpa only [Fintype.piFinset_univ] using (Finset.sum_prod_piFinset (Finset.univ : Finset Bool) f)
  have hrow (j : Fin d) : (∑ b : Bool, f j b) ≤ 2 * Real.exp ((l * v j)^2 / 2) := by
    have H := Real.cosh_le_exp_half_sq (l * v j)
    rw [Real.cosh_eq] at H
    simp [f, polarity]
    linarith
  simp_rw [hinner]
  rw [hfactor]
  calc
    _ ≤ ∏ j, 2 * Real.exp ((l * v j)^2 / 2) := by
      apply Finset.prod_le_prod _ (fun j _ => hrow j)
      intro j _
      exact Finset.sum_nonneg (fun b _ => (Real.exp_pos _).le)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.exp_sum]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [EuclideanSpace.real_norm_sq_eq]
      congr 2
      simp only [mul_pow, ← Finset.sum_div, ← Finset.mul_sum]

theorem sign_obstruction {d m : ℕ} (v : Fin m → Space d) {R t : ℝ}
    (hR : 0 < R) (ht : 0 < t) (hv : ∀ i, ‖v i‖ ≤ R)
    (hc : ∀ x : Space d, ∃ i, t * ‖x‖ ≤ |inner ℝ (v i) x|) :
    Real.exp ((d : ℝ) * t^2 / (2*R^2)) ≤ 2*(m : ℝ) := by
  let a := t * Real.sqrt d
  let l := a / R^2
  let P := fun (i : Fin m) (s : Fin d → Bool) => inner ℝ (v i) (signPoint s)
  have hl : 0 ≤ l := by dsimp [l,a]; positivity
  have hcover (s : Fin d → Bool) : Real.exp (l*a) ≤
      ∑ i, (Real.exp (l * P i s) + Real.exp ((-l) * P i s)) := by
    obtain ⟨i, hi⟩ := hc (signPoint s)
    rw [signPoint_norm] at hi
    change a ≤ |P i s| at hi
    have h : Real.exp (l*a) ≤ Real.exp (l * |P i s|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi hl)
    apply h.trans
    apply le_trans _ (Finset.single_le_sum (f := fun i => Real.exp (l * P i s) + Real.exp ((-l) * P i s))
      (fun _ _ => add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Finset.mem_univ i))
    rcases le_total 0 (P i s) with hpos | hneg
    · rw [abs_of_nonneg hpos]; linarith [Real.exp_pos ((-l) * P i s)]
    · rw [abs_of_nonpos hneg, mul_neg, neg_mul]; linarith [Real.exp_pos (l * P i s)]
  have hrow (i : Fin m) (u : ℝ) :
      (∑ s, Real.exp (u * P i s)) ≤ 2^d * Real.exp (u^2 * R^2 / 2) := by
    apply (sign_exp_sum (v i) u).trans
    gcongr
    exact hv i
  let B := (2:ℝ)^d * Real.exp (l^2 * R^2 / 2)
  have hboth (i : Fin m) : (∑ s, (Real.exp (l * P i s) + Real.exp ((-l) * P i s))) ≤ B+B := by
    rw [Finset.sum_add_distrib]
    apply add_le_add (hrow i l)
    simpa [B] using hrow i (-l)
  have H := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d → Bool))) (fun s _ => hcover s)
  rw [Finset.sum_comm] at H
  have H' := H.trans (Finset.sum_le_sum (fun i _ => hboth i))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, B] at H'
  have hcancel : Real.exp (l*a) ≤ 2*(m:ℝ) * Real.exp (l^2 * R^2 / 2) := by
    apply le_of_mul_le_mul_left (a := (2:ℝ)^d) _ (by positivity)
    linarith only [H']
  have hdiv := (div_le_iff₀ (Real.exp_pos (l^2 * R^2 / 2))).mpr hcancel
  rw [← Real.exp_sub] at hdiv
  have hs : a^2 = t^2 * (d:ℝ) := by
    simp [a, mul_pow, Real.sq_sqrt]
  have he : l*a - l^2*R^2/2 = a^2/(2*R^2) := by
    dsimp [l]
    field_simp
    ring
  rw [he, hs, mul_comm (t^2)] at hdiv
  exact hdiv

section
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

private theorem normal_sq_moment :
    ∫ x : ℝ, Real.exp (x^2/4) ∂gaussianReal 0 1 = Real.sqrt 2 := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have h (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (x^2/4) =
      Real.sqrt 2 * gaussianPDFReal 0 2 x := by
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, NNReal.coe_ofNat,
      sub_zero, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    have he : -(x^2) / 2 + x^2 / 4 = -(x^2) / (2*2) := by ring
    rw [he, ← mul_assoc, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    have hs : Real.sqrt 2 ≠ 0 := by positivity
    have hp : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp
  simp_rw [h]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ (by norm_num), mul_one]

private theorem gaussian_sq_moment (d : ℕ) :
    ∫ x : Space d, Real.exp (‖x‖^2/4) ∂stdGaussian (Space d) = (Real.sqrt 2)^d := by
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop) (by fun_prop)]
  have h (y : Fin d → ℝ) : Real.exp (‖WithLp.toLp 2 y‖^2/4) =
      ∏ i, Real.exp ((y i)^2/4) := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_div, Real.exp_sum]
  simp_rw [h]
  rw [integral_fintype_prod_eq_prod (fun (_ : Fin d) (x : ℝ) => Real.exp (x^2/4))]
  simp [normal_sq_moment]

theorem gaussian_radius_tail (d : ℕ) {R : ℝ} (hR : 0 ≤ R) :
    (stdGaussian (Space d)).real {x | R < ‖x‖} ≤
      (Real.sqrt 2)^d * Real.exp (-(R^2)/4) := by
  let μ := stdGaussian (Space d)
  have hm := gaussian_sq_moment d
  have hi : Integrable (fun x : Space d => Real.exp (‖x‖^2/4)) μ := by
    by_contra hi
    rw [integral_undef hi] at hm
    exact (ne_of_gt (by positivity : 0 < (Real.sqrt 2)^d)) hm.symm
  have hsub : {x : Space d | R < ‖x‖} ⊆ {x | Real.exp (R^2/4) ≤ Real.exp (‖x‖^2/4)} := by
    intro x hx
    exact Real.exp_le_exp.mpr (by have hz : R < ‖x‖ := hx; nlinarith [sq_nonneg (‖x‖-R)])
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all μ (fun x : Space d => (Real.exp_pos (‖x‖^2/4)).le)) hi (Real.exp (R^2/4))
  change _ ≤ (∫ x : Space d, Real.exp (‖x‖^2/4) ∂stdGaussian (Space d)) at hmark
  rw [hm] at hmark
  have hb := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) (Real.exp_pos _).le).trans hmark
  rw [show -(R^2)/4 = -(R^2/4) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr ((mul_comm _ _).trans_le hb)
end

open Set MeasureTheory ProbabilityTheory

private theorem angular_sampling : AngularSampling := by
  intro d hd
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  let μ := stdGaussian (Space d)
  let dir := fun x : Space d => ‖x‖⁻¹ • x
  have hdir : Measurable dir := by dsimp [dir]; fun_prop
  have hne : μ {0} = 0 := by
    unfold μ
    rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
    have he : (WithLp.toLp 2) ⁻¹' ({0} : Set (Space d)) = ({0} : Set (Fin d → ℝ)) := by
      ext x
      simp
    rw [he, measure_singleton]
  constructor
  · change ∀ᵐ x ∂(μ.map dir), ‖x‖ = 1
    apply (ae_map_iff hdir.aemeasurable (isClosed_eq continuous_norm continuous_const).measurableSet).mpr
    have h : ∀ᵐ x ∂μ, x ≠ 0 := by
      change ({0} : Set (Space d))ᶜ ∈ ae μ
      exact compl_mem_ae_iff.mpr hne
    filter_upwards [h] with x hx
    exact norm_smul_inv_norm (𝕜 := ℝ) hx
  constructor
  · intro U
    change (μ.map dir).map U = μ.map dir
    rw [Measure.map_map U.continuous.measurable hdir]
    have he : U ∘ dir = dir ∘ U := by
      funext x
      simp [dir]
    rw [he, ← Measure.map_map hdir U.continuous.measurable, show μ.map U = μ from stdGaussian_map U]
  · intro m
    exact Measure.pi_map_pi (μ := fun _ : Fin m => μ) (f := fun _ => dir)
      (fun _ => hdir.aemeasurable)

private instance {d m : ℕ} {R : ℝ} (ν : Measure (Shell d R)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (sphereRows ν m) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin m => ν)))

private instance {d m : ℕ} : IsProbabilityMeasure (gaussianRows d m) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin m => stdGaussian (Space d))))

private theorem sphere_estimates : SphereEstimates := by
  intro d m R t ν _ hm hR ht
  let P := sphereRows ν m
  let bad (u : Space d) (s : ℝ) : Set (Fin m → Shell d R) :=
    univ.pi fun _ => {z | inner ℝ (z : Space d) u < s}
  have hbad (u : Space d) (s : ℝ) : MeasurableSet (bad u s) :=
    MeasurableSet.univ_pi fun _ => isOpen_lt (continuous_subtype_val.inner continuous_const) continuous_const |>.measurableSet
  have prob (u : Space d) (s : ℝ) : P.real (bad u s) = (miss ν u s)^m := by
    simp [P, sphereRows, bad, miss, measureReal_def, Measure.pi_pi, ENNReal.toReal_pow]
  have hmiss (z : Fin m → Shell d R) (u : Space d) (s : ℝ) :
      z ∈ bad u s ↔ ∀ i, inner ℝ (z i : Space d) u < s := by simp [bad]
  constructor
  · intro u hu
    have sub : {z : Fin m → Shell d R | OrdinaryBall (fun i => (z i : Space d)) t} ⊆
        (bad u t)ᶜ := by
      intro z hz hh
      obtain ⟨i,hi⟩ := (ordinary_iff _ hm ht).mp hz u
      rw [hu, mul_one] at hi
      exact (not_lt_of_ge hi) ((hmiss z u t).mp hh i)
    have h := measureReal_mono (μ := P) sub
    simpa [measureReal_compl (hbad u t), prob] using h
  · intro k a ε hε hnet
    let B := ⋃ j, bad (a j) (t + R*ε)
    have hb : MeasurableSet B := MeasurableSet.iUnion fun j => hbad _ _
    have sub : Bᶜ ⊆ {z : Fin m → Shell d R | OrdinaryBall (fun i => (z i : Space d)) t} := by
      intro z hz
      apply (ordinary_iff _ hm ht).mpr
      intro x
      by_cases hx : x = 0
      · exact ⟨⟨0,hm⟩, by simp [hx]⟩
      let u := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
      obtain ⟨j,hj⟩ := hnet u hu
      have hnot : ¬ ∀ i, inner ℝ (z i : Space d) (a j) < t + R*ε :=
        fun h => hz (mem_iUnion.mpr ⟨j, (hmiss z _ _).mpr h⟩)
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      have hrow : ‖(z i : Space d)‖ = R := by simp
      have hdiff := real_inner_le_norm (z i : Space d) (a j - u)
      rw [inner_sub_right, hrow] at hdiff
      have htproj : t ≤ inner ℝ (z i : Space d) u := by
        linarith [mul_le_mul_of_nonneg_left hj hR.le]
      have he : ‖x‖ • u = x := by simp [u, smul_smul, norm_ne_zero_iff.mpr hx]
      refine ⟨i, ?_⟩
      calc
        t * ‖x‖ ≤ ‖x‖ * inner ℝ (z i : Space d) u := by
          simpa only [mul_comm t] using mul_le_mul_of_nonneg_left htproj (norm_nonneg x)
        _ = _ := by rw [← real_inner_smul_right, he]
    have hu := measureReal_iUnion_fintype_le (μ := P) (fun j => bad (a j) (t + R*ε))
    change P.real B ≤ _ at hu
    simp_rw [prob] at hu
    have hs := measureReal_mono (μ := P) sub
    rw [measureReal_compl hb, probReal_univ] at hs
    exact (sub_le_sub_left hu 1).trans hs

private theorem normalized_contains {d m : ℕ} (v : Fin m → Space d) (hm : 0 < m)
    {R t : ℝ} (hR : 0 < R) (ht : 0 ≤ t)
    (hn : ∀ i, ‖v i‖ ≤ R) (hv : ContainsBall v t) : ContainsBall (unitRows v) (t/R) := by
  apply (contains_iff _ hm (div_nonneg ht hR.le)).mpr
  intro x
  obtain ⟨i,hi⟩ := (contains_iff _ hm ht).mp hv x
  refine ⟨i, ?_⟩
  have he : v i = ‖v i‖ • unitRows v i := by
    by_cases hz : v i = 0
    · simp [unitRows, hz]
    · simp [unitRows, smul_smul, norm_ne_zero_iff.mpr hz]
  have hi' : t * ‖x‖ ≤ ‖v i‖ * |inner ℝ (unitRows v i) x| := by
    calc
      _ ≤ |inner ℝ (v i) x| := hi
      _ = _ := by conv_lhs => rw [he, real_inner_smul_left, abs_mul, abs_of_nonneg (norm_nonneg _)]
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hR).mpr
  simpa only [mul_comm R] using hi'.trans (mul_le_mul_of_nonneg_right (hn i) (abs_nonneg _))

private theorem cutoff_tail {d m : ℕ} {δ : ℝ} (hd : 0 < d) (hm : 0 < m)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    0 < normalCutoff d m δ ∧
    (m : ℝ) * ((Real.sqrt 2)^d * Real.exp (-(normalCutoff d m δ)^2 / 4)) = δ := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hmd : 1 ≤ (m : ℝ) / δ := (one_le_div hδ).mpr (hδ'.le.trans (by exact_mod_cast hm))
  have hlog := Real.log_nonneg hmd
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp : 0 < 2 * (d : ℝ) * Real.log 2 + 4 * Real.log (m / δ) := by positivity
  have hr : (normalCutoff d m δ)^2 = _ := Real.sq_sqrt hp.le
  refine ⟨Real.sqrt_pos.2 hp, ?_⟩
  have hmom : (Real.sqrt 2)^d = Real.exp ((d : ℝ) * (Real.log 2 / 2)) := by
    rw [Real.exp_nat_mul, ← Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.exp_log (by positivity)]
  rw [hr, hmom, ← Real.exp_add]
  rw [show (d : ℝ) * (Real.log 2/2) + -(2*d*Real.log 2 + 4*Real.log (m/δ))/4 =
    -Real.log (m/δ) by ring, Real.exp_neg, Real.exp_log (div_pos hm' hδ)]
  field_simp

private theorem measurable_contains {d m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet {v : Fin m → Space d | ContainsBall v t} := by
  have he : {v : Fin m → Space d | ContainsBall v t} =
      ⋂ x : Space d, ⋃ i : Fin m, {v | t * ‖x‖ ≤ |inner ℝ (v i) x|} := by
    ext v
    simp only [Set.mem_ofPred_eq, mem_iInter, mem_iUnion]
    exact contains_iff v hm ht
  rw [he]
  apply IsClosed.measurableSet
  apply isClosed_iInter
  intro x
  apply isClosed_iUnion_of_finite
  intro i
  exact isClosed_le continuous_const (((continuous_apply i).inner continuous_const).abs)

private theorem gaussian_transfer : GaussianEstimate := by
  intro d m t δ hd hm ht hδ hδ'
  let R := normalCutoff d m δ
  obtain ⟨hR, htail⟩ := cutoff_tail hd hm hδ hδ'
  refine ⟨hR, ?_⟩
  let μ := gaussianRows d m
  let S : Set (Space d) := {x | R < ‖x‖}
  let B (i : Fin m) : Set (Fin m → Space d) := Function.eval i ⁻¹' S
  have hb (i : Fin m) : μ.real (B i) ≤ (Real.sqrt 2)^d * Real.exp (-(R^2)/4) := by
    have hS : MeasurableSet S := (isOpen_lt continuous_const continuous_norm).measurableSet
    have h := (measurePreserving_eval (fun _ : Fin m => stdGaussian (Space d)) i).measure_preimage hS.nullMeasurableSet
    change (μ (B i)).toReal ≤ _
    rw [show μ (B i) = (stdGaussian (Space d)) S from h]
    exact gaussian_radius_tail d hR.le
  have hu := (measureReal_iUnion_fintype_le (μ := μ) B).trans (Finset.sum_le_sum fun i _ => hb i)
  have hδbound : μ.real (⋃ i, B i) ≤ δ := by simpa [R, htail] using hu
  let target : Set (Fin m → Space d) := {v | ContainsBall (unitRows v) (t/R)}
  have sub : {v | ContainsBall v t} ⊆ target ∪ (⋃ i, B i) := by
    intro v hv
    by_cases h : ∀ i, ‖v i‖ ≤ R
    · exact Or.inl (normalized_contains v hm hR ht h hv)
    · push Not at h
      obtain ⟨i,hi⟩ := h
      exact Or.inr (mem_iUnion.mpr ⟨i,hi⟩)
  have h := (measureReal_mono (μ := μ) sub).trans (measureReal_union_le _ _)
  have hr : μ.real {v | ContainsBall v t} - δ ≤ μ.real target :=
    sub_le_iff_le_add.mpr (h.trans (add_le_add (le_refl _) hδbound))
  have hmap := (angular_sampling d hd).2.2 m
  rw [← hmap, map_measureReal_apply (show Measurable (unitRows (d := d) (m := m)) by
    unfold unitRows; fun_prop) (measurable_contains hm (div_nonneg ht hR.le))]
  exact hr

end OMA.S_mo_315743

open OMA.S_mo_315743

theorem OMA.solution : type_of% @OMA.S_mo_315743.main := by
  refine ⟨fun _ _ v _ hm ht => ⟨ordinary_iff v hm ht, contains_iff v hm ht⟩, ?_,
    sphere_estimates, gaussian_transfer, angular_sampling⟩
  intro d m v R t hm hR ht hn h
  exact sign_obstruction v hR ht hn ((contains_iff v hm ht.le).mp h)
