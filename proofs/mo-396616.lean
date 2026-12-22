import OMAStatements.S_mo_396616
import Mathlib

/-!
The Newton potential of a compactly supported Hölder extension gives a
particular solution on the unit ball. Cancellation on spheres and a split
into nearby and distant integration regions bound its Hessian in Hölder norm.
The Poisson representation gives the harmonic correction with zero residual
boundary values. Subtracting the quadratic Taylor polynomial at the nearby
boundary point gives the weighted third-derivative bound. Both constants grow
polynomially in the dimension and hence are bounded by each prescribed
exponential after scaling the constant.
-/

section

namespace OMA.R_mo_396616_R1

open OMA.S_mo_396616
open Set Filter Laplacian

private theorem polynomial_absorb (k : ℕ) {b : ℝ} (hb : 1 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, (d : ℝ)^k ≤ C * b^d := by
  obtain ⟨C, hC⟩ := (tendsto_pow_const_div_const_pow_of_one_lt k hb).bddAbove_range
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun d => ?_⟩
  apply (div_le_iff₀ (pow_pos (lt_trans zero_lt_one hb) d)).mp
  exact (hC (mem_range_self d)).trans (le_max_left _ _)

private theorem bound_norm {d : ℕ} {α K : ℝ} {u : Space d → ℝ}
    {B : Set (Space d)} (hne : B.Nonempty) (hK : 0 ≤ K)
    (hu : ∀ x ∈ B, ‖u x‖ ≤ K ∧ ‖fderiv ℝ u x‖ ≤ K ∧
      ‖iteratedFDeriv ℝ 2 u x‖ ≤ K)
    (hholder : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
        K * Real.rpow (dist x y) α) :
    schauderNorm α B u ≤ 4*K := by
  obtain ⟨z, hz⟩ := hne
  let _ : Nonempty B := ⟨⟨z, hz⟩⟩
  have h0 : supNorm B u ≤ K := ciSup_le fun x => (hu x x.2).1
  have h1 : supNorm B (fderiv ℝ u) ≤ K := ciSup_le fun x => (hu x x.2).2.1
  have h2 : supNorm B (iteratedFDeriv ℝ 2 u) ≤ K := ciSup_le fun x => (hu x x.2).2.2
  have hh : holderSeminorm α B (iteratedFDeriv ℝ 2 u) ≤ K := by
    apply csSup_le
    · exact ⟨0, Or.inl rfl⟩
    · rintro a (ha | ⟨x, hx, y, hy, hxy, rfl⟩)
      · simpa only [mem_singleton_iff.mp ha] using hK
      · exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) α)).mpr
          (hholder x hx y hy hxy)
  simpa only [schauderNorm] using (show supNorm B u + supNorm B (fderiv ℝ u) +
      supNorm B (iteratedFDeriv ℝ 2 u) + holderSeminorm α B (iteratedFDeriv ℝ 2 u) ≤ 4*K by
    linarith)

/-- Newtonian-potential estimate, with pointwise bounds for both derivatives
and a Hölder bound for the second derivative. -/
def H1 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ f : Space d → ℝ,
      ContDiff ℝ ⊤ f →
      let B := Metric.closedBall (0 : Space d) 1
      ∃ (v : Space d → ℝ) (A : ℝ), 0 ≤ A ∧
        A ≤ C * (d : ℝ)^2 * (supNorm B f + holderSeminorm α B f) ∧
        ContDiff ℝ 2 v ∧ (∀ x ∈ Metric.ball (0 : Space d) 1, Δ v x = f x) ∧
        (∀ x ∈ B, ‖v x‖ ≤ A ∧ ‖fderiv ℝ v x‖ ≤ A ∧
          ‖iteratedFDeriv ℝ 2 v x‖ ≤ A) ∧
        (∀ x ∈ B, ∀ y ∈ B, x ≠ y →
          ‖iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 v y‖ ≤
            A * Real.rpow (dist x y) α)

/-- Poisson boundary estimate for the harmonic function with the same trace
as a given bounded C² function with Hölder Hessian. -/
def H2 : Prop :=
  ∀ α : ℝ, 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (v h : Space d → ℝ) (A : ℝ),
      ContDiff ℝ 2 v → ContDiff ℝ 2 h → 0 ≤ A →
      (∀ x ∈ Metric.sphere (0 : Space d) 1, h x = v x) →
      (∀ x ∈ Metric.ball (0 : Space d) 1, Δ h x = 0) →
      let B := Metric.closedBall (0 : Space d) 1
      (∀ x ∈ B, ‖v x‖ ≤ A ∧ ‖fderiv ℝ v x‖ ≤ A ∧
        ‖iteratedFDeriv ℝ 2 v x‖ ≤ A) →
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y →
        ‖iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 v y‖ ≤
          A * Real.rpow (dist x y) α) →
      (∀ x ∈ B, ‖h x‖ ≤ C * (d : ℝ)^6 * A ∧
        ‖fderiv ℝ h x‖ ≤ C * (d : ℝ)^6 * A ∧
        ‖iteratedFDeriv ℝ 2 h x‖ ≤ C * (d : ℝ)^6 * A) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y →
        ‖iteratedFDeriv ℝ 2 h x - iteratedFDeriv ℝ 2 h y‖ ≤
          (C * (d : ℝ)^6 * A) * Real.rpow (dist x y) α)

theorem main : H1 → H2 → type_of% @OMA.S_mo_396616.main := by
  intro hNewton hPoisson α b hα hα' hb
  obtain ⟨Cn, hCn, hN⟩ := hNewton α hα hα'
  obtain ⟨Cp, hCp, hP⟩ := hPoisson α hα hα'
  obtain ⟨E, hE, hExp⟩ := polynomial_absorb 8 hb
  refine ⟨4 * (1 + Cp) * Cn * E, by positivity, ?_⟩
  intro d hd u f hu hf hu_zero hu_eq
  let B := Metric.closedBall (0 : Space d) 1
  let D := (d : ℝ)
  let F := supNorm B f + holderSeminorm α B f
  have hD : 0 < D := by
    dsimp [D]
    exact Nat.cast_pos.mpr hd
  have hD' : 1 ≤ D := by
    dsimp [D]
    exact_mod_cast hd
  have hu2 : ContDiff ℝ 2 u := hu.of_le le_top
  obtain ⟨v, A, hA, hA_bound, hv, hv_eq, hv_norm, hv_holder⟩ := hN d hd f hf
  change A ≤ Cn * D^2 * F at hA_bound
  have hF : 0 ≤ F := (mul_nonneg_iff_of_pos_left (by positivity : 0 < Cn * D^2)).mp
    (hA.trans hA_bound)
  let h := v-u
  have hh : ContDiff ℝ 2 h := hv.sub hu2
  have hh_zero (x : Space d) (hx : x ∈ Metric.sphere (0 : Space d) 1) : h x = v x := by
    simp [h, hu_zero x hx]
  have hh_eq (x : Space d) (hx : x ∈ Metric.ball (0 : Space d) 1) : Δ h x = 0 := by
    change Δ (v - u) x = 0
    rw [hv.contDiffAt.laplacian_sub hu2.contDiffAt, hv_eq x hx, hu_eq x hx]
    exact sub_self _
  obtain ⟨hh_norm, hh_holder⟩ := hP d hd v h A hv hh hA hh_zero hh_eq hv_norm hv_holder
  let P := Cp * D^6 * A
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hu_eq' : v-h = u := by
    funext x
    simp [h, sub_sub_cancel]
  have hD1 (x : Space d) : fderiv ℝ u x = fderiv ℝ v x - fderiv ℝ h x := by
    rw [← hu_eq', fderiv_sub (hv.differentiable (by decide) x)
      (hh.differentiable (by decide) x)]
  have hD2 (x : Space d) : iteratedFDeriv ℝ 2 u x =
      iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 h x := by
    rw [← hu_eq', iteratedFDeriv_sub_apply hv.contDiffAt hh.contDiffAt]
  have hnorm (x : Space d) (hx : x ∈ B) :
      ‖u x‖ ≤ A+P ∧ ‖fderiv ℝ u x‖ ≤ A+P ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ A+P := by
    obtain ⟨hv0, hv1, hv2⟩ := hv_norm x hx
    obtain ⟨hh0, hh1, hh2⟩ := hh_norm x hx
    refine ⟨?_, ?_, ?_⟩
    · rw [← hu_eq']
      exact (norm_sub_le _ _).trans (add_le_add hv0 hh0)
    · rw [hD1]
      exact (norm_sub_le _ _).trans (add_le_add hv1 hh1)
    · rw [hD2]
      exact (norm_sub_le _ _).trans (add_le_add hv2 hh2)
  have hholder (x : Space d) (hx : x ∈ B) (y : Space d) (hy : y ∈ B) (hxy : x ≠ y) :
      ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
        (A+P) * Real.rpow (dist x y) α := by
    rw [hD2, hD2, sub_sub_sub_comm, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hv_holder x hx y hy hxy)
      (hh_holder x hx y hy hxy))
  have hbound : schauderNorm α B u ≤ 4*(A+P) :=
    bound_norm ⟨0, Metric.mem_closedBall_self (by norm_num)⟩ (add_nonneg hA hP0) hnorm hholder
  have hD6 : (1 : ℝ) ≤ D^6 := one_le_pow₀ hD'
  have hA6 : A ≤ D^6*A := by
    simpa using mul_le_mul_of_nonneg_right hD6 hA
  calc
    schauderNorm α B u ≤ 4*(A+P) := hbound
    _ ≤ 4*((1+Cp)*D^6*A) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        A+P ≤ D^6*A+P := add_le_add_left hA6 _
        _ = _ := by dsimp [P]; ring
    _ ≤ 4*((1+Cp)*D^6*(Cn*D^2*F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA_bound (by positivity))
        (by norm_num)
    _ = 4*(1+Cp)*Cn*D^8*F := by ring
    _ ≤ 4*(1+Cp)*Cn*(E*b^d)*F :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hExp d) (by positivity)) hF
    _ = _ := by ring

end OMA.R_mo_396616_R1

end

section

open MeasureTheory Metric Set
open scoped Pointwise ENNReal Interval

namespace SchauderSphereCaps

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]


noncomputable def north : sphere (0 : (WithLp 2 (ℝ × E))) 1 :=
  ⟨WithLp.toLp 2 (1, 0), by
    rw [mem_sphere, dist_zero_right]
    have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 ((1 : ℝ), (0 : E)))
    simp only [WithLp.fst, WithLp.snd, norm_one, norm_zero,
      one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
    nlinarith [norm_nonneg (WithLp.toLp 2 ((1 : ℝ), (0 : E)))]⟩

theorem volume_rect (a s : ℝ) (ha : 0 ≤ a) (hs : 0 < s) :
    (volume : Measure (WithLp 2 (ℝ × E))).real
      ((@WithLp.ofLp 2 (ℝ × E)) ⁻¹' (ball (0 : ℝ) a ×ˢ ball (0 : E) s)) =
      (2 * a) * s ^ Module.finrank ℝ E * (volume : Measure E).real (ball 0 1) := by
  rw [(WithLp.volume_preserving_ofLp ℝ E).measureReal_preimage
    (measurableSet_ball.prod measurableSet_ball).nullMeasurableSet]
  change ((volume : Measure ℝ).prod (volume : Measure E)).real _ = _
  rw [measureReal_prod_prod, Real.volume_real_ball ha, Measure.real,
    Measure.addHaar_ball_of_pos volume (0 : E) hs, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hs.le _)]
  simp only [Measure.real]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The radial cone over a spherical cap fits in a cylinder with the same
transverse radius and length two. -/
theorem cap_cone_subset_rect {s : ℝ} :
    Ioo (0 : ℝ) 1 • ((fun ζ : sphere (0 : (WithLp 2 (ℝ × E))) 1 => (ζ : (WithLp 2 (ℝ × E)))) '' ball (north E) s) ⊆
      (@WithLp.ofLp 2 (ℝ × E)) ⁻¹' (ball (0 : ℝ) 1 ×ˢ ball (0 : E) s) := by
  intro x hx
  rcases hx with ⟨r, hr, z, ⟨ζ, hζ, rfl⟩, rfl⟩
  have hζnorm : ‖(ζ : (WithLp 2 (ℝ × E)))‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using ζ.property
  have htrans : ‖(ζ : (WithLp 2 (ℝ × E))).snd‖ < s := by
    calc
      _ = ‖((ζ : (WithLp 2 (ℝ × E))) - (north E : (WithLp 2 (ℝ × E)))).snd‖ := by
        change ‖(ζ : (WithLp 2 (ℝ × E))).snd‖ = ‖(ζ : (WithLp 2 (ℝ × E))).snd - (0 : E)‖
        rw [sub_zero]
      _ ≤ ‖(ζ : (WithLp 2 (ℝ × E))) - (north E : (WithLp 2 (ℝ × E)))‖ := WithLp.norm_snd_le ℝ _
      _ < s := by simpa [dist_eq_norm] using (mem_ball.mp hζ : dist (ζ : (WithLp 2 (ℝ × E))) (north E : (WithLp 2 (ℝ × E))) < s)
  simp only [mem_preimage, mem_prod, mem_ball, dist_zero_right]
  change ‖r • (ζ : (WithLp 2 (ℝ × E))).fst‖ < 1 ∧ ‖r • (ζ : (WithLp 2 (ℝ × E))).snd‖ < s
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1.le]
  have hfst := (WithLp.norm_fst_le ℝ (ζ : (WithLp 2 (ℝ × E)))).trans_eq hζnorm
  refine ⟨(mul_le_mul_of_nonneg_left hfst hr.1.le).trans_lt (by simpa using hr.2), ?_⟩
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.2.le).trans_lt htrans

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A central short cylinder fits inside the ball. -/
theorem small_rect_subset_ball {a : ℝ} :
    (@WithLp.ofLp 2 (ℝ × E)) ⁻¹' (ball (0 : ℝ) a ×ˢ ball (0 : E) (1 - a)) ⊆
      ball (0 : (WithLp 2 (ℝ × E))) 1 := by
  intro x hx
  have h1 : ‖x.fst‖ < a := by simpa [mem_ball, dist_zero_right] using hx.1
  have h2 : ‖x.snd‖ < 1 - a := by simpa [mem_ball, dist_zero_right] using hx.2
  have hsum : ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [mul_nonneg (norm_nonneg x.fst) (norm_nonneg x.snd)]
  simpa [mem_ball, dist_zero_right] using (show ‖x‖ < 1 from by linarith)

theorem sphere_cap_bound {s : ℝ} (hs : 0 < s) :
    (volume : Measure (WithLp 2 (ℝ × E))).toSphere.real (ball (north E) s) ≤
      (4 * (Module.finrank ℝ E + 1 : ℕ) * s ^ Module.finrank ℝ E) *
        (volume : Measure (WithLp 2 (ℝ × E))).toSphere.real univ := by
  let n := Module.finrank ℝ E
  let a : ℝ := 1 / (2 * ((n : ℝ) + 1))
  let v := (volume : Measure E).real (ball 0 1)
  have hn : (0 : ℝ) ≤ n := by positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hhalf : a ≤ 1 / 2 := by
    dsimp [a]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith
  have hra : 0 < 1 - a := by linarith
  have hab : 1 / 2 ≤ (1 - a) ^ n := by
    calc
      1 / 2 ≤ 1 + (n : ℝ) * (-a) := by
        have hprod : (n : ℝ) * a ≤ 1 / 2 := by
          have ht : (n : ℝ) + 1 > 0 := by positivity
          dsimp [a]
          rw [mul_one_div]
          apply (div_le_iff₀ (by positivity : 0 < 2 * ((n : ℝ) + 1))).2
          linarith
        linarith
      _ ≤ (1 - a) ^ n := by simpa [sub_eq_add_neg] using
        (one_add_mul_le_pow (show -2 ≤ -a by linarith) n)
  have hv : 0 ≤ v := ENNReal.toReal_nonneg
  have hvol : a * v ≤ (volume : Measure (WithLp 2 (ℝ × E))).real (ball 0 1) := by
    have hr := measureReal_mono (μ := (volume : Measure (WithLp 2 (ℝ × E)))) (small_rect_subset_ball E (a := a))
    rw [volume_rect E a (1 - a) ha.le hra] at hr
    change (2 * a) * (1 - a) ^ n * v ≤ _ at hr
    refine le_trans ?_ hr
    apply mul_le_mul_of_nonneg_right _ hv
    nlinarith [mul_le_mul_of_nonneg_left hab (show 0 ≤ 2 * a by positivity)]
  have hc := measureReal_mono (μ := (volume : Measure (WithLp 2 (ℝ × E)))) (cap_cone_subset_rect E (s := s))
    (by
      rw [(WithLp.volume_preserving_ofLp ℝ E).measure_preimage
        (measurableSet_ball.prod measurableSet_ball).nullMeasurableSet]
      change ((volume : Measure ℝ).prod (volume : Measure E))
        (ball (0 : ℝ) 1 ×ˢ ball (0 : E) s) ≠ ∞
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (by finiteness) (by finiteness))
  rw [volume_rect E 1 s (by norm_num) hs, mul_one] at hc
  have hratio : 2 * s ^ n * v ≤
      (4 * ((n : ℝ) + 1) * s ^ n) * (volume : Measure (WithLp 2 (ℝ × E))).real (ball 0 1) := by
    calc
      _ = (4 * ((n : ℝ) + 1) * s ^ n) * (a * v) := by
        dsimp [a]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hvol (by positivity)
  rw [Measure.real, Measure.toSphere_apply' _ measurableSet_ball, ENNReal.toReal_mul,
    Measure.toSphere_real_apply_univ]
  change (Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) * (volume : Measure (WithLp 2 (ℝ × E))).real
      (Ioo (0 : ℝ) 1 • ((fun ζ : sphere (0 : (WithLp 2 (ℝ × E))) 1 => (ζ : (WithLp 2 (ℝ × E)))) '' ball (north E) s)) ≤ _
  push_cast
  change _ ≤ (4 * ((n : ℝ) + 1) * s ^ n) *
      ((Module.finrank ℝ (WithLp 2 (ℝ × E)) : ℝ) * (volume : Measure (WithLp 2 (ℝ × E))).real (ball 0 1))
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hc.trans hratio) (by positivity)

section Isometry

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem capMeasure_isometry (f : E ≃ₗᵢ[ℝ] F)
    (ξ : sphere (0 : E) 1) (η : sphere (0 : F) 1) (h : f (ξ : E) = (η : F)) (s : ℝ) :
    (volume : Measure E).toSphere.real (ball ξ s) =
      (volume : Measure F).toSphere.real (ball η s) := by
  let V (y : F) := Ioo (0 : ℝ) 1 • (ball y s ∩ sphere (0 : F) 1)
  let U (x : E) := Ioo (0 : ℝ) 1 • (ball x s ∩ sphere (0 : E) 1)
  have hUV : f ⁻¹' (V (η : F)) = U (ξ : E) := by
    ext x
    change f x ∈ V (η : F) ↔ x ∈ U (ξ : E)
    constructor
    · rintro ⟨r, hr, z, ⟨hb, hz⟩, heq⟩
      refine ⟨r, hr, f.symm z, ⟨?_, ?_⟩, ?_⟩
      · rw [mem_ball, ← f.dist_map, f.apply_symm_apply, h]
        exact hb
      · rw [mem_sphere, ← f.dist_map, f.apply_symm_apply, f.map_zero]
        exact hz
      · apply f.injective
        simpa only [map_smul, f.apply_symm_apply] using heq
    · rintro ⟨r, hr, z, ⟨hb, hz⟩, rfl⟩
      refine ⟨r, hr, f z, ⟨?_, ?_⟩, (map_smul f r z).symm⟩
      · rwa [mem_ball, ← h, f.dist_map]
      · rwa [mem_sphere, ← f.map_zero, f.dist_map]
  rw [Measure.real, Measure.toSphere_apply' _ measurableSet_ball, Subtype.image_ball,
    Measure.real, Measure.toSphere_apply' _ measurableSet_ball, Subtype.image_ball]
  change ((Module.finrank ℝ E : ℝ≥0∞) * volume (U (ξ : E))).toReal =
    ((Module.finrank ℝ F : ℝ≥0∞) * volume (V (η : F))).toReal
  rw [f.toLinearEquiv.finrank_eq, ← hUV,
    f.measurePreserving.measure_preimage_emb f.toMeasurableEquiv.measurableEmbedding]

theorem sphereMass_isometry (f : E ≃ₗᵢ[ℝ] F) :
    (volume : Measure E).toSphere.real univ = (volume : Measure F).toSphere.real univ := by
  have hball : f ⁻¹' ball (0 : F) 1 = ball (0 : E) 1 := by
    ext x
    simp only [mem_preimage, mem_ball, dist_zero_right, f.norm_map]
  rw [Measure.toSphere_real_apply_univ, Measure.toSphere_real_apply_univ,
    f.toLinearEquiv.finrank_eq, ← hball,
    f.measurePreserving.measureReal_preimage measurableSet_ball.nullMeasurableSet]

end Isometry

/-- A polynomial spherical cap bound valid at every center, including in dimension two. -/
theorem sphere_cap_bound_any_center (E' : Type*) [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    {n : ℕ} (hd : Module.finrank ℝ E' = n + 1) (ξ : sphere (0 : E') 1)
    {s : ℝ} (hs : 0 < s) :
    (volume : Measure E').toSphere.real (ball ξ s) ≤
      (4 * (n + 1 : ℕ) * s ^ n) * (volume : Measure E').toSphere.real univ := by
  let T := EuclideanSpace ℝ (Fin n)
  let Y := WithLp 2 (ℝ × T)
  have hT : Module.finrank ℝ T = n := finrank_euclideanSpace_fin
  have hY : Module.finrank ℝ Y = n + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × T)).finrank_eq, Module.finrank_prod,
      Module.finrank_self, hT, add_comm]
  let e : E' ≃ₗᵢ[ℝ] Y :=
    (stdOrthonormalBasis ℝ E').equiv (stdOrthonormalBasis ℝ Y) (finCongr (hd.trans hY.symm))
  have hnorm : ‖e (ξ : E')‖ = ‖(north T : Y)‖ := by
    rw [e.norm_map]
    have hξ := ξ.property
    have hη := (north T).property
    rw [mem_sphere, dist_zero_right] at hξ hη
    exact hξ.trans hη.symm
  let U := Submodule.span ℝ {e (ξ : E') - (north T : Y)}
  let f := e.trans Uᗮ.reflection
  have hf : f (ξ : E') = (north T : Y) := Submodule.reflection_sub hnorm
  rw [capMeasure_isometry E' f ξ (north T) hf s, sphereMass_isometry E' f]
  simpa only [hT] using sphere_cap_bound T hs
/-- A cap growth bound controls the boundary-layer integral without an explicit
spherical density. The exponent reflects the one dimension lost at the boundary. -/
theorem cap_profile_integral_le {S : Type*} [PseudoMetricSpace S] [MeasurableSpace S]
    [BorelSpace S] (μ : Measure S) [IsFiniteMeasure μ] (ξ : S) (n : ℕ)
    {C α δ : ℝ} (hα : α < 1) (hδ : 0 < δ)
    (hcap : ∀ s : ℝ, 0 < s → μ.real (ball ξ s) ≤ C * s ^ n) :
    (∫ x, (max δ (dist x ξ)) ^ (α - ((n : ℝ) + 1)) ∂μ) ≤
      C * (((n : ℝ) + 1 - α) / (1 - α)) * δ ^ (α - 1) := by
  let p := (n : ℝ) + 1 - α
  let L := δ ^ (-p)
  let r := (n : ℝ) * (-p)⁻¹
  let f (x : S) := (max δ (dist x ξ)) ^ (-p)
  let g (t : ℝ) := C * t ^ r
  let tail (t : ℝ) := μ.real {x | t < f x}
  have hn : (0 : ℝ) ≤ n := by positivity
  have hp : 0 < p := by dsimp [p]; linarith
  have hL : 0 < L := Real.rpow_pos_of_pos hδ _
  have hden : r + 1 = (1 - α) / p := by
    dsimp [r]
    rw [inv_neg]
    field_simp [hp.ne']
    dsimp [p]
    ring
  have hr : -1 < r := by
    have : 0 < r + 1 := by rw [hden]; positivity
    linarith
  have hf_nn (x : S) : 0 ≤ f x := Real.rpow_nonneg (hδ.le.trans (le_max_left _ _)) _
  have hf_L (x : S) : f x ≤ L := Real.rpow_le_rpow_of_nonpos hδ (le_max_left _ _) (neg_nonpos.mpr hp.le)
  have hf : Continuous f := by
    apply (continuous_const.max (continuous_id.dist continuous_const)).rpow_const
    intro x
    exact Or.inl (ne_of_gt (hδ.trans_le (le_max_left _ _)))
  have hfInt : Integrable f μ :=
    (integrable_const L).mono' hf.aestronglyMeasurable
      (.of_forall fun x => by simpa [abs_of_nonneg (hf_nn x)] using hf_L x)
  have htail_lt (t : ℝ) (ht : 0 < t) : tail t ≤ g t := by
    have hpos : 0 < t ^ (-p)⁻¹ := Real.rpow_pos_of_pos ht _
    have hsub : {x | t < f x} ⊆ ball ξ (t ^ (-p)⁻¹) := by
      intro x hx
      rw [mem_ball]
      have hmax := (Real.lt_rpow_inv_iff_of_neg (hδ.trans_le (le_max_left _ _)) ht
        (neg_lt_zero.mpr hp)).2 hx
      exact (le_max_right _ _).trans_lt hmax
    refine (measureReal_mono hsub).trans ((hcap _ hpos).trans ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, mul_comm ((-p)⁻¹) (n : ℝ)]
  have htail_large (t : ℝ) (ht : L ≤ t) : tail t = 0 := by
    have hempty : {x | t < f x} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun x => not_lt_of_ge ((hf_L x).trans ht)
    simp [tail, hempty]
  let B := (Iic L).indicator g
  have hpoint (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : tail t ≤ B t := by
    by_cases htL : t ≤ L
    · simpa only [B, indicator_of_mem (mem_Iic.mpr htL)] using htail_lt t ht
    · simp [B, htL, htail_large _ (le_of_not_ge htL)]
  have hμrestrict : ((volume : Measure ℝ).restrict (Ioi 0)).restrict (Iic L) =
      volume.restrict (Ioc 0 L) := by
    rw [Measure.restrict_restrict measurableSet_Iic]
    congr 1
    ext x
    simp [and_comm]
  have hgInt : IntervalIntegrable g volume 0 L :=
    (intervalIntegral.intervalIntegrable_rpow' hr).const_mul C
  have hBInt : IntegrableOn B (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic]
    change Integrable g ((volume.restrict (Ioi 0)).restrict (Iic L))
    rw [hμrestrict]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp hgInt
  have htailM : Measurable tail := by
    apply Antitone.measurable
    intro t u htu
    exact measureReal_mono fun x hx => htu.trans_lt hx
  have htailInt : IntegrableOn tail (Ioi 0) := by
    apply hBInt.mono' htailM.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ tail t)]
    exact hpoint t ht
  have hLpow : L ^ (r + 1) = δ ^ (α - 1) := by
    dsimp [L]
    rw [← Real.rpow_mul hδ.le, hden]
    congr 1
    field_simp [hp.ne']
    ring
  have heq : (fun x : S => max δ (dist x ξ) ^ (α - ((n : ℝ) + 1))) = f := by
    funext x
    change _ = (max δ (dist x ξ)) ^ (-p)
    congr 1
    dsimp [p]
    ring
  rw [heq, hfInt.integral_eq_integral_meas_lt (.of_forall hf_nn)]
  calc
    (∫ t in Ioi (0 : ℝ), tail t) ≤ ∫ t in Ioi (0 : ℝ), B t :=
      setIntegral_mono_on htailInt hBInt measurableSet_Ioi hpoint
    _ = ∫ t in (0 : ℝ)..L, g t := by
      change (∫ t, (Iic L).indicator g t ∂(volume.restrict (Ioi 0))) = _
      rw [integral_indicator measurableSet_Iic, hμrestrict,
        intervalIntegral.integral_of_le hL.le]
    _ = C * (p / (1 - α)) * δ ^ (α - 1) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr),
        Real.zero_rpow (by linarith : r + 1 ≠ 0), sub_zero, hLpow, hden]
      field_simp [hp.ne', sub_ne_zero.mpr hα.ne']
/-- The boundary Taylor remainder and the model chord denominator are bounded
by a decreasing profile at the larger of the chord length and the depth. -/
theorem chord_weight_le_profile {d α δ s : ℝ} (hd : 0 ≤ d) (hα : 0 ≤ α)
    (hδ : 0 < δ) (hs : 0 ≤ s) :
    s ^ (2 + α) * (δ ^ 2 + s ^ 2) ^ (-((d + 2) / 2)) ≤
      (max δ s) ^ (α - d) := by
  let m := max δ s
  have hm : 0 < m := hδ.trans_le (le_max_left _ _)
  have hsq : m ^ 2 ≤ δ ^ 2 + s ^ 2 := by
    dsimp [m]
    rcases le_total δ s with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg δ)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg s)
  have hpow : (δ ^ 2 + s ^ 2) ^ (-((d + 2) / 2)) ≤ m ^ (-d - 2) := by
    calc
      _ ≤ (m ^ 2) ^ (-((d + 2) / 2)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
      _ = _ := by
        rw [← Real.rpow_natCast m 2, ← Real.rpow_mul hm.le]
        congr 1
        ring
  calc
    _ ≤ m ^ (2 + α) * m ^ (-d - 2) :=
      mul_le_mul (Real.rpow_le_rpow hs (le_max_right _ _) (by positivity)) hpow
        (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add hm]; congr 1; ring
/-- The spherical integral that remains after subtracting a harmonic quadratic
has polynomial dependence on the dimension, uniformly down to dimension one. -/
theorem sphere_chord_integral_le {n : ℕ} (hd : Module.finrank ℝ E = n + 1)
    (ξ : sphere (0 : E) 1) {α δ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hδ : 0 < δ) :
    (∫ ζ : sphere (0 : E) 1,
      dist ζ ξ ^ (2 + α) * (δ ^ 2 + dist ζ ξ ^ 2) ^ (-(((n : ℝ) + 1 + 2) / 2))
        ∂(volume : Measure E).toSphere) ≤
      (4 * ((n : ℝ) + 1) * (((n : ℝ) + 1 - α) / (1 - α))) *
        (volume : Measure E).toSphere.real univ * δ ^ (α - 1) := by
  let d := (n : ℝ) + 1
  let μ := (volume : Measure E).toSphere
  let g (ζ : sphere (0 : E) 1) :=
    dist ζ ξ ^ (2 + α) * (δ ^ 2 + dist ζ ξ ^ 2) ^ (-((d + 2) / 2))
  let f (ζ : sphere (0 : E) 1) := (max δ (dist ζ ξ)) ^ (α - d)
  have hd' : α - d < 0 := by dsimp [d]; linarith [show (0 : ℝ) ≤ n by positivity]
  have hfg (ζ : sphere (0 : E) 1) : g ζ ≤ f ζ :=
    chord_weight_le_profile (by dsimp [d]; positivity) hα₀ hδ dist_nonneg
  have hf : Continuous f := by
    apply (continuous_const.max (continuous_id.dist continuous_const)).rpow_const
    intro x
    exact Or.inl (ne_of_gt (hδ.trans_le (le_max_left _ _)))
  have hg : Continuous g := by
    have ht : Continuous (fun ζ : sphere (0 : E) 1 => dist ζ ξ) :=
      continuous_id.dist continuous_const
    exact (ht.rpow_const fun _ => Or.inr (by positivity)).mul
      ((continuous_const.add (ht.pow 2)).rpow_const fun ζ =>
        Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg (dist ζ ξ)))))
  have hfInt : Integrable f μ :=
    (integrable_const (δ ^ (α - d))).mono' hf.aestronglyMeasurable (.of_forall fun ζ => by
      change |f ζ| ≤ _
      rw [abs_of_nonneg (Real.rpow_nonneg (le_trans hδ.le (le_max_left _ _)) _)]
      exact Real.rpow_le_rpow_of_nonpos hδ (le_max_left _ _) hd'.le)
  have hgInt : Integrable g μ :=
    hfInt.mono' hg.aestronglyMeasurable (.of_forall fun ζ => by
      change |g ζ| ≤ _
      rw [abs_of_nonneg (by dsimp [g]; positivity)]
      exact hfg ζ)
  have hcap (s : ℝ) (hs : 0 < s) : μ.real (ball ξ s) ≤
      (4 * d * μ.real univ) * s ^ n := by
    have h := sphere_cap_bound_any_center E hd ξ hs
    push_cast at h
    change _ ≤ (4 * d * s ^ n) * μ.real univ at h
    rw [mul_right_comm] at h
    exact h
  calc
    _ ≤ ∫ ζ, f ζ ∂μ := integral_mono hgInt hfInt hfg
    _ ≤ (4 * d * μ.real univ) * ((d - α) / (1 - α)) * δ ^ (α - 1) :=
      cap_profile_integral_le μ ξ n hα₁ hδ hcap
    _ = _ := by dsimp [d, μ]; ring
end SchauderSphereCaps

end

section

open MeasureTheory Metric Set
open scoped Pointwise ENNReal

namespace SchauderSphereMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An orthogonal map induces a homeomorphism of the unit sphere. -/
def sphereMap (f : E ≃ₗᵢ[ℝ] E) : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
  f.toHomeomorph.subtype (fun x => by
    change x ∈ sphere (0 : E) 1 ↔ f x ∈ sphere (0 : E) 1
    simp only [mem_sphere, dist_zero_right, f.norm_map])

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[simp] theorem sphereMap_coe (f : E ≃ₗᵢ[ℝ] E) (ζ : sphere (0 : E) 1) :
    (sphereMap f ζ : E) = f (ζ : E) := rfl

/-- The cone description of spherical measure makes orthogonal maps measure preserving. -/
theorem sphereVolume_preserving (f : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereMap f) (volume : Measure E).toSphere (volume : Measure E).toSphere := by
  refine ⟨(sphereMap f).continuous.measurable, ?_⟩
  ext A hA
  rw [Measure.map_apply (sphereMap f).continuous.measurable hA,
    Measure.toSphere_apply' _ ((sphereMap f).continuous.measurable hA),
    Measure.toSphere_apply' _ hA]
  congr 1
  let cone (s : Set (sphere (0 : E) 1)) : Set E :=
    Ioo (0 : ℝ) 1 • (Subtype.val '' s)
  have hcone : f ⁻¹' cone A = cone ((sphereMap f) ⁻¹' A) := by
    ext x
    change f x ∈ cone A ↔ x ∈ cone ((sphereMap f) ⁻¹' A)
    constructor
    · rintro ⟨r, hr, _, ⟨ζ, hζ, rfl⟩, heq⟩
      let η := (sphereMap f).symm ζ
      have hη : sphereMap f η = ζ := (sphereMap f).apply_symm_apply ζ
      refine ⟨r, hr, (η : E), ⟨η, ?_, rfl⟩, ?_⟩
      · change sphereMap f η ∈ A
        rwa [hη]
      · apply f.injective
        rw [map_smul, ← sphereMap_coe f η, hη]
        exact heq
    · rintro ⟨r, hr, _, ⟨ζ, hζ, rfl⟩, rfl⟩
      exact ⟨r, hr, (sphereMap f ζ : E), ⟨sphereMap f ζ, hζ, rfl⟩, by simp⟩
  change volume (cone ((sphereMap f) ⁻¹' A)) = volume (cone A)
  rw [← hcone, f.measurePreserving.measure_preimage_emb f.toMeasurableEquiv.measurableEmbedding]

/-- Normalized cone measure on the unit sphere. -/
noncomputable def probabilitySphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure (sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

instance [Nontrivial E] : IsProbabilityMeasure (probabilitySphere E) where
  measure_univ := by
    rw [probabilitySphere, Measure.smul_apply, smul_eq_mul]
    apply ENNReal.inv_mul_cancel
    · rw [ne_eq, Measure.measure_univ_eq_zero]
      exact Measure.toSphere_ne_zero _
    · finiteness

theorem sphereProbability_preserving (f : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereMap f) (probabilitySphere E) (probabilitySphere E) :=
  (sphereVolume_preserving f).smul_measure _

/-- The integral of the Poisson kernel is invariant under every orthogonal map. -/
theorem poissonMass_rotation (f : E ≃ₗᵢ[ℝ] E) (d : ℝ) (x : E) :
    (∫ ζ : sphere (0 : E) 1,
      (1 - ‖f x‖ ^ 2) * ‖f x - (ζ : E)‖ ^ (-d) ∂probabilitySphere E) =
    (∫ ζ : sphere (0 : E) 1,
      (1 - ‖x‖ ^ 2) * ‖x - (ζ : E)‖ ^ (-d) ∂probabilitySphere E) := by
  have h := (sphereProbability_preserving f).integral_comp (sphereMap f).measurableEmbedding
    (fun ζ : sphere (0 : E) 1 => (1 - ‖f x‖ ^ 2) * ‖f x - (ζ : E)‖ ^ (-d))
  simpa only [Function.comp_def, sphereMap_coe, f.norm_map, ← map_sub] using h.symm

theorem poissonMass_radial (d : ℝ) {x y : E} (h : ‖x‖ = ‖y‖) :
    (∫ ζ : sphere (0 : E) 1,
      (1 - ‖x‖ ^ 2) * ‖x - (ζ : E)‖ ^ (-d) ∂probabilitySphere E) =
    (∫ ζ : sphere (0 : E) 1,
      (1 - ‖y‖ ^ 2) * ‖y - (ζ : E)‖ ^ (-d) ∂probabilitySphere E) := by
  let f := (Submodule.span ℝ {x - y})ᗮ.reflection
  have hf : f x = y := Submodule.reflection_sub h
  rw [← hf]
  exact (poissonMass_rotation f d x).symm

end SchauderSphereMeasure

end

section

open MeasureTheory Set
open scoped Interval RealInnerProductSpace

namespace SchauderPoisson

/-- After cancellation of the surface density against the third derivative of the
Poisson kernel, the remaining chord integral has a dimension-free estimate. -/
theorem chord_integral_le {d α δ : ℝ} (hd : 0 ≤ d) (hα : 0 < α) (hα' : α < 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    (∫ s in (0 : ℝ)..2, s ^ (d + α) / (δ ^ 2 + s ^ 2) ^ ((d + 2) / 2)) ≤
      (1 + 1 / (1 - α)) * δ ^ (α - 1) := by
  let p := (d + 2) / 2
  let f (s : ℝ) := s ^ (d + α) / (δ ^ 2 + s ^ 2) ^ p
  let g (s : ℝ) := s ^ (α - 2)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hpositive (s : ℝ) : 0 < δ ^ 2 + s ^ 2 := by positivity
  have hf : Continuous f := by
    exact (continuous_id.rpow_const fun _ => Or.inr (by positivity)).div
      ((continuous_const.add (continuous_id.pow 2)).rpow_const fun _ => Or.inr hp)
      (fun s => (Real.rpow_pos_of_pos (hpositive s) p).ne')
  have hd2 : δ ≤ 2 := hδ'.trans (by norm_num)
  have hδ_pow : 0 < δ ^ (d + 2) := Real.rpow_pos_of_pos hδ _
  have hdim (s : ℝ) (hs : 0 < s) : (s ^ 2) ^ p = s ^ (d + 2) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
    congr 1
    dsimp [p]
    ring
  have hinner_point (s : ℝ) (hs : s ∈ Icc 0 δ) : f s ≤ δ ^ (α - 2) := by
    have hnum : s ^ (d + α) ≤ δ ^ (d + α) := Real.rpow_le_rpow hs.1 hs.2 (by positivity)
    have hden : δ ^ (d + 2) ≤ (δ ^ 2 + s ^ 2) ^ p := by
      rw [← hdim δ hδ]
      exact Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg s]) hp
    calc
      f s ≤ δ ^ (d + α) / δ ^ (d + 2) :=
        div_le_div₀ (by positivity) hnum hδ_pow hden
      _ = δ ^ (α - 2) := by
        rw [← Real.rpow_sub hδ]
        congr 1
        ring
  have hin : (∫ s in (0 : ℝ)..δ, f s) ≤ δ ^ (α - 1) := by
    calc
      (∫ s in (0 : ℝ)..δ, f s) ≤ ∫ _ in (0 : ℝ)..δ, δ ^ (α - 2) :=
        intervalIntegral.integral_mono_on hδ.le (hf.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) hinner_point
      _ = δ ^ (α - 1) := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm,
          ← Real.rpow_add_one hδ.ne']
        congr 1
        ring
  have hout_point (s : ℝ) (hs : s ∈ Icc δ 2) : f s ≤ g s := by
    have h_s : 0 < s := hδ.trans_le hs.1
    have hden : s ^ (d + 2) ≤ (δ ^ 2 + s ^ 2) ^ p := by
      rw [← hdim s h_s]
      exact Real.rpow_le_rpow (by positivity) (by linarith [sq_nonneg δ]) hp
    calc
      f s ≤ s ^ (d + α) / s ^ (d + 2) :=
        div_le_div₀ (by positivity) le_rfl (Real.rpow_pos_of_pos h_s _) hden
      _ = g s := by
        rw [← Real.rpow_sub h_s]
        change s ^ (d + α - (d + 2)) = s ^ (α - 2)
        congr 1
        ring
  have hg : IntervalIntegrable g volume δ 2 := by
    have hcg : ContinuousOn g (Icc δ 2) :=
      continuous_id.continuousOn.rpow_const fun s hs => Or.inl (hδ.trans_le hs.1).ne'
    exact hcg.intervalIntegrable_of_Icc hd2
  have hie : (0 : ℝ) ∉ [[δ, 2]] := by
    rw [uIcc_of_le hd2]
    exact fun h => hδ.not_ge h.1
  have hout : (∫ s in δ..2, f s) ≤ δ ^ (α - 1) / (1 - α) := by
    calc
      (∫ s in δ..2, f s) ≤ ∫ s in δ..2, g s :=
        intervalIntegral.integral_mono_on hd2 (hf.intervalIntegrable _ _) hg hout_point
      _ = (δ ^ (α - 1) - (2 : ℝ) ^ (α - 1)) / (1 - α) := by
        dsimp [g]
        rw [integral_rpow (Or.inr ⟨by linarith, hie⟩)]
        rw [show α - 2 + 1 = α - 1 by ring]
        field_simp [show α - 1 ≠ 0 by linarith, show 1 - α ≠ 0 by linarith]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)
  change (∫ s in (0 : ℝ)..2, f s) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 δ) (hf.intervalIntegrable δ 2)]
  calc
    _ ≤ δ ^ (α - 1) + δ ^ (α - 1) / (1 - α) := add_le_add hin hout
    _ = _ := by ring

/-- The reciprocal of the spherical latitude normalization grows at most linearly. -/
theorem latitude_normalization_le (n : ℕ) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ n)⁻¹ ≤ (n : ℝ) + 1 := by
  have hlow (m : ℕ) : 1 ≤ ((m : ℝ) + 1) * (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ m) := by
    induction m using Nat.twoStepInduction with
    | zero =>
        simpa using (show 1 ≤ Real.pi from by linarith [Real.pi_gt_three])
    | one => norm_num [integral_sin, Real.cos_pi]
    | more k ih _ =>
        have hrec : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (k + 2)) =
            ((k : ℝ) + 1) / ((k : ℝ) + 2) *
              (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k) := by
          rw [integral_sin_pow]
          simp [Real.sin_pi]
        let I := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k
        have hI : 0 < I := integral_sin_pow_pos k
        have hk : (0 : ℝ) ≤ k := by positivity
        have hbig : 1 ≤ ((k : ℝ) + 3) / ((k : ℝ) + 2) :=
          (le_div_iff₀ (by positivity)).2 (by linarith)
        rw [hrec]
        push_cast
        calc
          1 ≤ ((k : ℝ) + 1) * I := ih
          _ ≤ (((k : ℝ) + 1) * I) * (((k : ℝ) + 3) / ((k : ℝ) + 2)) :=
            le_mul_of_one_le_right (by positivity) hbig
          _ = _ := by ring
  rw [inv_eq_one_div, div_le_iff₀ (integral_sin_pow_pos n)]
  exact hlow n

/-- The chord distance formula for two unit vectors. -/
theorem chord_distance_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ξ ζ : E} (hξ : ‖ξ‖ = 1) (hζ : ‖ζ‖ = 1) (δ : ℝ) :
    ‖(1 - δ) • ξ - ζ‖ ^ 2 = δ ^ 2 + (1 - δ) * ‖ξ - ζ‖ ^ 2 := by
  rw [norm_sub_sq_real ((1 - δ) • ξ) ζ, norm_sub_sq_real ξ ζ,
    norm_smul, Real.norm_eq_abs, hξ, hζ, real_inner_smul_left]
  rw [mul_one, sq_abs]
  ring

/-- Inside a layer of depth at most one over the dimension, replacing the true
chord denominator by `δ²+s²` costs only an absolute factor. -/
theorem chord_weight_le {d δ s : ℝ} (hd : 2 ≤ d) (hδ : 0 < δ) (hsmall : δ ≤ 1 / d) :
    (δ ^ 2 + (1 - δ) * s ^ 2) ^ (-((d + 2) / 2)) ≤
      Real.exp 2 * (δ ^ 2 + s ^ 2) ^ (-((d + 2) / 2)) := by
  let p := (d + 2) / 2
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hδd : δ * d ≤ 1 := (le_div_iff₀ (by linarith)).mp hsmall
  have hδhalf : δ ≤ 1 / 2 := by
    nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hd)]
  have hbase : 0 < 1 - δ := by linarith
  have hlog : -Real.log (1 - δ) ≤ δ / (1 - δ) := by
    have hz := Real.log_le_sub_one_of_pos (inv_pos.mpr hbase)
    rw [Real.log_inv] at hz
    calc
      _ ≤ (1 - δ)⁻¹ - 1 := hz
      _ = _ := by
        rw [inv_eq_one_div, div_sub_one hbase.ne', sub_sub_cancel]
  have hprod : p * (δ / (1 - δ)) ≤ 2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hbase).2
    dsimp [p]
    nlinarith
  have hscale : (1 - δ) ^ (-p) ≤ Real.exp 2 := by
    rw [Real.rpow_def_of_pos hbase]
    apply Real.exp_le_exp.mpr
    calc
      Real.log (1 - δ) * -p = p * -Real.log (1 - δ) := by ring
      _ ≤ p * (δ / (1 - δ)) := mul_le_mul_of_nonneg_left hlog hp
      _ ≤ _ := hprod
  have hu : 0 < δ ^ 2 + s ^ 2 := by positivity
  change (δ ^ 2 + (1 - δ) * s ^ 2) ^ (-p) ≤ Real.exp 2 * (δ ^ 2 + s ^ 2) ^ (-p)
  calc
    _ ≤ ((1 - δ) * (δ ^ 2 + s ^ 2)) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hbase hu)
        (by nlinarith [mul_nonneg hδ.le (sq_nonneg δ)]) (neg_nonpos.mpr hp)
    _ = (1 - δ) ^ (-p) * (δ ^ 2 + s ^ 2) ^ (-p) := Real.mul_rpow hbase.le hu.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hscale (by positivity)

/-- The normalized scalar integral for the boundary layer in dimensions at least
three. The density is written in the chord variable. -/
theorem normalized_chord_integral_le {d : ℕ} (hd : 3 ≤ d) {α δ : ℝ}
    (hα : 0 < α) (hα' : α < 1) (hδ : 0 < δ) (hsmall : δ ≤ 1 / (d : ℝ)) :
    (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 2))⁻¹ *
        (∫ s in (0 : ℝ)..2,
          s ^ ((d : ℝ) + α) * (1 - s ^ 2 / 4) ^ (((d : ℝ) - 3) / 2) *
            (δ ^ 2 + (1 - δ) * s ^ 2) ^ (-(((d : ℝ) + 2) / 2))) ≤
      (d : ℝ) * (Real.exp 2 * ((1 + 1 / (1 - α)) * δ ^ (α - 1))) := by
  let D := (d : ℝ)
  let p := (D + 2) / 2
  let q := (D - 3) / 2
  let A := (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (d - 2))⁻¹
  let f (s : ℝ) := s ^ (D + α) * (1 - s ^ 2 / 4) ^ q *
    (δ ^ 2 + (1 - δ) * s ^ 2) ^ (-p)
  let g (s : ℝ) := s ^ (D + α) / (δ ^ 2 + s ^ 2) ^ p
  have hD : 3 ≤ D := by dsimp [D]; exact_mod_cast hd
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hδone : δ ≤ 1 := hsmall.trans (div_le_one_of_le₀ (by linarith) (by linarith))
  have hf : Continuous f := by
    apply ((continuous_id.rpow_const fun _ => Or.inr (by positivity)).mul
      ((continuous_const.sub ((continuous_id.pow 2).div_const 4)).rpow_const fun _ => Or.inr hq)).mul
    exact (continuous_const.add (continuous_const.mul (continuous_id.pow 2))).rpow_const
      fun s => Or.inl (show 0 < δ ^ 2 + (1 - δ) * s ^ 2 from by positivity).ne'
  have hg : Continuous g :=
    (continuous_id.rpow_const fun _ => Or.inr (by positivity)).div
      ((continuous_const.add (continuous_id.pow 2)).rpow_const fun _ => Or.inr hp)
      fun s => (Real.rpow_pos_of_pos (show 0 < δ ^ 2 + s ^ 2 from by positivity) p).ne'
  have hfpoint (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 2) : f s ≤ Real.exp 2 * g s := by
    have hs2 : 0 ≤ 1 - s ^ 2 / 4 := by nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr hs.2)]
    have hcap : (1 - s ^ 2 / 4) ^ q ≤ 1 := Real.rpow_le_one hs2 (by linarith [sq_nonneg s]) hq
    have hsval := Real.rpow_nonneg hs.1 (D + α)
    have hden : 0 ≤ δ ^ 2 + (1 - δ) * s ^ 2 := by positivity
    calc
      f s ≤ s ^ (D + α) * (δ ^ 2 + (1 - δ) * s ^ 2) ^ (-p) :=
        mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hsval hcap) (Real.rpow_nonneg hden _)
      _ ≤ s ^ (D + α) * (Real.exp 2 * (δ ^ 2 + s ^ 2) ^ (-p)) :=
        mul_le_mul_of_nonneg_left (chord_weight_le (by linarith) hδ hsmall) hsval
      _ = _ := by dsimp [g]; rw [Real.rpow_neg (by positivity), div_eq_mul_inv]; ring
  have hfg : (∫ s in (0 : ℝ)..2, f s) ≤ Real.exp 2 * ∫ s in (0 : ℝ)..2, g s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num) (hf.intervalIntegrable _ _)
      ((continuous_const.mul hg).intervalIntegrable _ _) hfpoint
  have hA : 0 ≤ A := (inv_pos.mpr (integral_sin_pow_pos (d - 2))).le
  have hAd : A ≤ D := (latitude_normalization_le (d - 2)).trans (by
    rw [Nat.cast_sub (by omega : 2 ≤ d)]
    dsimp [D]
    linarith)
  have hG : (∫ s in (0 : ℝ)..2, g s) ≤ (1 + 1 / (1 - α)) * δ ^ (α - 1) :=
    chord_integral_le (by linarith) hα hα' hδ hδone
  change A * (∫ s in (0 : ℝ)..2, f s) ≤ _
  refine (mul_le_mul_of_nonneg_left hfg hA).trans (mul_le_mul hAd ?_ ?_ (by linarith))
  · exact mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le
  · apply mul_nonneg (Real.exp_pos _).le
    exact intervalIntegral.integral_nonneg (by norm_num) fun s hs => by
      dsimp [g]
      exact div_nonneg (Real.rpow_nonneg hs.1 _) (by positivity)

end SchauderPoisson

end

section

open MeasureTheory Metric Set

namespace SchauderNearBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The near-boundary integral of the singularity times the boundary Taylor
remainder scales polynomially in the ambient dimension. -/
theorem sphere_singularity_integral_le {n : ℕ} (hn : 1 ≤ n)
    (hd : Module.finrank ℝ E = n + 1) (ξ : sphere (0 : E) 1)
    {α δ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hδ : 0 < δ)
    (hsmall : δ ≤ 1 / ((n : ℝ) + 1)) :
    (∫ ζ : sphere (0 : E) 1,
      dist ζ ξ ^ (2 + α) *
        ‖(1 - δ) • (ξ : E) - ζ‖ ^ (-((n : ℝ) + 1) - 2) ∂(volume : Measure E).toSphere) ≤
      (Real.exp 2 * (4 * ((n : ℝ) + 1) * (((n : ℝ) + 1 - α) / (1 - α)))) *
        (volume : Measure E).toSphere.real univ * δ ^ (α - 1) := by
  let d := (n : ℝ) + 1
  let x := (1 - δ) • (ξ : E)
  let μ := (volume : Measure E).toSphere
  let f (ζ : sphere (0 : E) 1) := dist ζ ξ ^ (2 + α) * ‖x - ζ‖ ^ (-d - 2)
  let g (ζ : sphere (0 : E) 1) :=
    dist ζ ξ ^ (2 + α) * (δ ^ 2 + dist ζ ξ ^ 2) ^ (-((d + 2) / 2))
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd2 : 2 ≤ d := by dsimp [d]; linarith
  have hδle : δ ≤ 1 := hsmall.trans ((div_le_iff₀ (show 0 < d by linarith)).2 (by linarith))
  have hξ : ‖(ξ : E)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using ξ.property
  have hx : ‖x‖ = 1 - δ := by
    dsimp [x]
    rw [norm_smul, hξ, mul_one, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hδle)]
  have hpos (ζ : sphere (0 : E) 1) : 0 < ‖x - (ζ : E)‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hζ : ‖(ζ : E)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using ζ.property
    have he' := congrArg (fun u : E => ‖u‖) (sub_eq_zero.mp he)
    linarith
  have hpoint (ζ : sphere (0 : E) 1) : f ζ ≤ Real.exp 2 * g ζ := by
    have hζ : ‖(ζ : E)‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using ζ.property
    have hch : ‖x - (ζ : E)‖ ^ 2 = δ ^ 2 + (1 - δ) * dist ζ ξ ^ 2 := by
      rw [show dist ζ ξ = ‖(ξ : E) - (ζ : E)‖ from by
        change dist (ζ : E) (ξ : E) = _
        rw [dist_comm, dist_eq_norm]]
      exact SchauderPoisson.chord_distance_sq hξ hζ δ
    have hpow : ‖x - (ζ : E)‖ ^ (-d - 2) ≤
        Real.exp 2 * (δ ^ 2 + dist ζ ξ ^ 2) ^ (-((d + 2) / 2)) := by
      calc
        _ = (‖x - (ζ : E)‖ ^ 2) ^ (-((d + 2) / 2)) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hpos ζ).le]
          congr 1
          ring
        _ ≤ _ := by
          rw [hch]
          exact SchauderPoisson.chord_weight_le hd2 hδ hsmall
    calc
      f ζ ≤ dist ζ ξ ^ (2 + α) *
          (Real.exp 2 * (δ ^ 2 + dist ζ ξ ^ 2) ^ (-((d + 2) / 2))) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg dist_nonneg _)
      _ = _ := by dsimp [g]; ring
  have hdist : Continuous (fun ζ : sphere (0 : E) 1 => dist ζ ξ) :=
    continuous_id.dist continuous_const
  have hnum := hdist.rpow_const (fun _ => Or.inr (show 0 ≤ 2 + α by positivity))
  have hf : Continuous f := by
    have hu : Continuous (fun ζ : sphere (0 : E) 1 => ‖x - (ζ : E)‖) :=
      (continuous_const.sub continuous_subtype_val).norm
    exact hnum.mul (hu.rpow_const (fun ζ => Or.inl (hpos ζ).ne'))
  have hg : Continuous g := hnum.mul ((continuous_const.add (hdist.pow 2)).rpow_const fun ζ =>
    Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (sq_nonneg (dist ζ ξ)))))
  let : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hfInt : Integrable f μ := by
    simpa only [integrableOn_univ] using hf.continuousOn.integrableOn_compact
      (μ := μ) isCompact_univ
  have hgInt : Integrable g μ := by
    simpa only [integrableOn_univ] using hg.continuousOn.integrableOn_compact
      (μ := μ) isCompact_univ
  calc
    _ ≤ ∫ ζ, Real.exp 2 * g ζ ∂μ := integral_mono hfInt (hgInt.const_mul _) hpoint
    _ = Real.exp 2 * (∫ ζ, g ζ ∂μ) := integral_const_mul _ _
    _ ≤ Real.exp 2 *
        ((4 * d * ((d - α) / (1 - α))) * μ.real univ * δ ^ (α - 1)) :=
      mul_le_mul_of_nonneg_left
        (SchauderSphereCaps.sphere_chord_integral_le E hd ξ hα₀ hα₁ hδ) (by positivity)
    _ = _ := by dsimp [d, μ]; ring

/-- The same estimate for normalized spherical probability measure. -/
theorem probability_sphere_singularity_integral_le [Nontrivial E] {n : ℕ} (hn : 1 ≤ n)
    (hd : Module.finrank ℝ E = n + 1) (ξ : sphere (0 : E) 1)
    {α δ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hδ : 0 < δ)
    (hsmall : δ ≤ 1 / ((n : ℝ) + 1)) :
    (∫ ζ : sphere (0 : E) 1,
      dist ζ ξ ^ (2 + α) * ‖(1 - δ) • (ξ : E) - ζ‖ ^ (-((n : ℝ) + 1) - 2)
      ∂SchauderSphereMeasure.probabilitySphere E) ≤
      (Real.exp 2 * (4 * ((n : ℝ) + 1) * (((n : ℝ) + 1 - α) / (1 - α)))) * δ ^ (α - 1) := by
  let mass := (volume : Measure E).toSphere.real univ
  have hp : 0 < mass := by
    apply ENNReal.toReal_pos
    · rw [ne_eq, Measure.measure_univ_eq_zero]
      exact Measure.toSphere_ne_zero _
    · finiteness
  rw [SchauderSphereMeasure.probabilitySphere, integral_smul_measure,
    ENNReal.toReal_inv, smul_eq_mul]
  have h := sphere_singularity_integral_le hn hd ξ hα₀ hα₁ hδ hsmall
  have hscaled := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp.le)
  refine hscaled.trans_eq ?_
  change mass⁻¹ *
      ((Real.exp 2 * (4 * ((n : ℝ) + 1) * (((n : ℝ) + 1 - α) / (1 - α)))) *
        mass * δ ^ (α - 1)) = _
  field_simp [hp.ne']
end SchauderNearBoundary

end

section

open MeasureTheory Set
open scoped Interval RealInnerProductSpace
open InnerProductSpace Laplacian

namespace SchauderHarmonicJet

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The second-order Taylor polynomial using the ambient derivatives at `a`. -/
noncomputable def taylorTwo (f : E → ℝ) (a z : E) : ℝ :=
  f a + fderiv ℝ f a (z - a) +
    (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f a (fun _ => z - a)

/-- The usual quadratic Taylor error from a Hölder Hessian on a convex set. -/
theorem taylorTwo_remainder_le {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    {S : Set E} (hS : Convex ℝ S) {A α : ℝ} (hA : 0 ≤ A) (hα : 0 < α)
    (hholder : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ ≤ A * (dist x y) ^ α)
    {a b : E} (ha : a ∈ S) (hb : b ∈ S) :
    ‖f b - taylorTwo f a b‖ ≤ A * ‖b - a‖ ^ (2 + α) := by
  by_cases hab : b = a
  · subst b
    have hzero : iteratedFDeriv ℝ 2 f a (fun _ => (0 : E)) = 0 :=
      (iteratedFDeriv ℝ 2 f a).map_coord_zero 0 rfl
    simp [taylorTwo, hzero, Real.zero_rpow (show (2 : ℝ) + α ≠ 0 by positivity)]
  let v := b - a
  let p (t : ℝ) := a + t • v
  let H := iteratedFDeriv ℝ 2 f a (fun _ => v)
  let u (t : ℝ) := (1 - t) * iteratedFDeriv ℝ 2 f (p t) (fun _ => v)
  let w (t : ℝ) := (1 - t) * H
  let C := A * ‖v‖ ^ (2 + α)
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p t ∈ S := by
    have hp' : p t = (1 - t) • a + t • b := by
      dsimp [p, v]
      module
    rw [hp']
    exact hS ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hpc : Continuous p := by dsimp [p]; fun_prop
  have hHp : Continuous (fun t => iteratedFDeriv ℝ 2 f (p t)) :=
    (hf.continuous_iteratedFDeriv (m := 2) (by decide)).comp hpc
  have huc : Continuous u := (continuous_const.sub continuous_id).mul
    (hHp.eval_const (fun _ => v))
  have hwc : Continuous w := by dsimp [w]; fun_prop
  have hTaylor : f b = f a + fderiv ℝ f a v + ∫ t in (0 : ℝ)..1, u t := by
    have h := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (n := 1) (x := a) (y := v)
      (fun _ _ => hf.contDiffAt)
    have hab' : a + v = b := by dsimp [v]; abel
    simp only [hab', Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one, iteratedFDeriv_zero_apply,
      iteratedFDeriv_one_apply] at h
    exact h
  have hwform : (∫ t in (0 : ℝ)..1, w t) = (1 / 2 : ℝ) * H := by
    change (∫ t in (0 : ℝ)..1, (1 - t) * H) = _
    rw [intervalIntegral.integral_mul_const]
    change (∫ t in (0 : ℝ)..1, (fun _ : ℝ => (1 : ℝ)) t - id t) * H = _
    rw [intervalIntegral.integral_sub
      (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _),
      intervalIntegral.integral_const]
    change ((1 - 0) • (1 : ℝ) - ∫ t in (0 : ℝ)..1, t) * H = _
    rw [integral_id]
    norm_num
  have herror : f b - taylorTwo f a b = ∫ t in (0 : ℝ)..1, (u t - w t) := by
    rw [intervalIntegral.integral_sub (huc.intervalIntegrable _ _) (hwc.intervalIntegrable _ _),
      hwform, hTaylor]
    change (f a + fderiv ℝ f a v + (∫ t in (0 : ℝ)..1, u t)) -
        (f a + fderiv ℝ f a v + (1 / 2 : ℝ) * H) = _
    ring
  have hdist (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : dist (p t) a ≤ ‖v‖ := by
    rw [dist_eq_norm]
    have hsub : p t - a = t • v := by dsimp [p]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have hPoint (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖u t - w t‖ ≤ C := by
    let M := iteratedFDeriv ℝ 2 f (p t) - iteratedFDeriv ℝ 2 f a
    have hM : ‖M‖ ≤ A * ‖v‖ ^ α := by
      by_cases h : p t = a
      · simp [M, h, mul_nonneg hA (Real.rpow_nonneg (norm_nonneg v) α)]
      exact (hholder (p t) (hp t ht) a ha h).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (hdist t ht) hα.le) hA)
    have huv : u t - w t = (1 - t) * M (fun _ => v) := by
      simp only [u, w, H, M, sub_apply]
      ring
    rw [huv, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    calc
      _ ≤ ‖M (fun _ => v)‖ := mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
      _ ≤ ‖M‖ * ‖v‖ ^ 2 := by simpa using M.le_opNorm (fun _ => v)
      _ ≤ (A * ‖v‖ ^ α) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hM (by positivity)
      _ = C := by
        dsimp [C]
        rw [mul_assoc, ← Real.rpow_natCast ‖v‖ 2, ← Real.rpow_add hv]
        push_cast
        congr 2
        ring
  rw [herror]
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 1) (C := C) (f := fun t => u t - w t) fun t ht =>
      hPoint t (by rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht)
  simpa [C] using hnorm

private theorem quadratic_derivatives (c : ℝ) (L : E →L[ℝ] ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (a : E) :
    let q (z : E) := c + L (z - a) + B (z - a) (z - a)
    ContDiff ℝ 3 q ∧
      (∀ (z : E) (m : Fin 2 → E), iteratedFDeriv ℝ 2 q z m =
        B (m 0) (m 1) + B (m 1) (m 0)) ∧
      ∀ z : E, iteratedFDeriv ℝ 3 q z = 0 := by
  let Q (z : E) := c + (L z + B z z)
  let C : E →L[ℝ] E →L[ℝ] ℝ := B + B.flip
  have hQ : ContDiff ℝ 3 Q := contDiff_const.add
    (L.contDiff.add (B.contDiff.clm_apply contDiff_id))
  have hfirst : fderiv ℝ Q = fun z => L + C z := by
    funext z
    have h : HasFDerivAt Q (L + C z) z := by
      have hB := (B.hasFDerivAt (x := z)).clm_apply (hasFDerivAt_id z)
      have hL := L.hasFDerivAt (x := z)
      simpa [Q, C, ContinuousLinearMap.comp_id] using (hL.add hB).const_add c
    exact h.fderiv
  have hsecond (z : E) : fderiv ℝ (fderiv ℝ Q) z = C := by
    rw [hfirst]
    exact ((C.hasFDerivAt (x := z)).const_add L).fderiv
  have htwo (z : E) (m : Fin 2 → E) : iteratedFDeriv ℝ 2 Q z m =
      B (m 0) (m 1) + B (m 1) (m 0) := by
    rw [iteratedFDeriv_two_apply, hsecond]
    simp [C, ContinuousLinearMap.flip_apply]
  have hthree (z : E) : iteratedFDeriv ℝ 3 Q z = 0 := by
    have hconst : iteratedFDeriv ℝ 2 Q = Function.const E (iteratedFDeriv ℝ 2 Q z) := by
      funext y
      ext m : 1
      exact (htwo y m).trans (htwo z m).symm
    ext m : 1
    rw [iteratedFDeriv_succ_apply_left, hconst, fderiv_const]
    rfl
  have heq : (fun z : E => c + L (z - a) + B (z - a) (z - a)) = fun z => Q (z - a) := by
    funext z
    exact add_assoc _ _ _
  simp only [heq]
  refine ⟨hQ.comp (contDiff_id.sub contDiff_const), ?_, ?_⟩
  · intro z m
    rw [iteratedFDeriv_comp_sub (f := Q)]
    exact htwo (z - a) m
  · intro z
    rw [iteratedFDeriv_comp_sub (f := Q)]
    exact hthree (z - a)

private theorem taylorTwo_derivatives [FiniteDimensional ℝ E] (f : E → ℝ) (a : E) :
    ContDiff ℝ 3 (taylorTwo f a) ∧
      (∀ z : E, Δ (taylorTwo f a) z = Δ f a) ∧
      ∀ z : E, iteratedFDeriv ℝ 3 (taylorTwo f a) z = 0 := by
  let B := fderiv ℝ (fderiv ℝ f) a
  have heq : taylorTwo f a =
      (fun z : E => f a + fderiv ℝ f a (z - a) + ((1 / 2 : ℝ) • B) (z - a) (z - a)) := by
    funext z
    rw [taylorTwo, iteratedFDeriv_two_apply]
    rfl
  rw [heq]
  obtain ⟨hQ, htwo, hthree⟩ := quadratic_derivatives (f a) (fderiv ℝ f a) ((1 / 2 : ℝ) • B) a
  refine ⟨hQ, ?_, hthree⟩
  intro z
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_congr rfl
  intro i _
  rw [htwo, iteratedFDeriv_two_apply]
  simp [B, smul_eq_mul]
  ring

/-- The quadratic barrier has constant Laplacian and vanishing third derivative. -/
theorem norm_square_minus_one_derivatives [FiniteDimensional ℝ E] :
    let N (z : E) : ℝ := ‖z‖ ^ 2 - 1
    ContDiff ℝ 3 N ∧ (∀ z : E, Δ N z = 2 * (Module.finrank ℝ E : ℝ)) ∧
      ∀ z : E, iteratedFDeriv ℝ 3 N z = 0 := by
  have heq : (fun z : E => ‖z‖ ^ 2 - 1) =
      (fun z : E => (-1 : ℝ) + (0 : E →L[ℝ] ℝ) (z - 0) + innerSL ℝ (z - 0) (z - 0)) := by
    funext z
    simp [add_comm, sub_eq_add_neg]
  simp only [heq]
  obtain ⟨hN, htwo, hthree⟩ := quadratic_derivatives (-1) (0 : E →L[ℝ] ℝ) (innerSL ℝ) 0
  refine ⟨hN, ?_, hthree⟩
  intro z
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  calc
    _ = ∑ _i : Fin (Module.finrank ℝ E), (2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [htwo]
      let e := (stdOrthonormalBasis ℝ E) i
      change innerSL ℝ e e + innerSL ℝ e e = 2
      have hne : ‖e‖ = 1 := (stdOrthonormalBasis ℝ E).norm_eq_one i
      have he : innerSL ℝ e e = 1 := calc
        _ = ‖e‖ ^ 2 := real_inner_self_eq_norm_sq e
        _ = 1 := by rw [hne]; norm_num
      rw [he]
      norm_num
    _ = _ := by simp [nsmul_eq_mul, mul_comm]

/-- Subtract a multiple of `‖z‖² - 1` from the Taylor polynomial to make it
harmonic. The Taylor error is unchanged on the sphere. -/
theorem exists_harmonic_quadratic [FiniteDimensional ℝ E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) {A α : ℝ} (hA : 0 ≤ A) (hα : 0 < α)
    (hholder : ∀ x ∈ Metric.closedBall (0 : E) 1, ∀ y ∈ Metric.closedBall (0 : E) 1,
      x ≠ y → ‖iteratedFDeriv ℝ 2 f x - iteratedFDeriv ℝ 2 f y‖ ≤ A * (dist x y) ^ α)
    {a : E} (ha : ‖a‖ = 1) :
    ∃ P : E → ℝ, ContDiff ℝ 3 P ∧ (∀ z : E, Δ P z = 0) ∧
      (∀ z : E, iteratedFDeriv ℝ 3 P z = 0) ∧
      ∀ ζ : E, ‖ζ‖ = 1 → ‖f ζ - P ζ‖ ≤ A * ‖ζ - a‖ ^ (2 + α) := by
  let d := (Module.finrank ℝ E : ℝ)
  let c := Δ f a / (2 * d)
  let N (z : E) := ‖z‖ ^ 2 - 1
  obtain ⟨hT, hTlap, hTthree⟩ := taylorTwo_derivatives f a
  obtain ⟨hN, hNlap, hNthree⟩ := norm_square_minus_one_derivatives (E := E)
  have hd : 0 < d := by dsimp [d]; exact Nat.cast_pos.mpr Module.finrank_pos
  have hT₂ : ContDiff ℝ 2 (taylorTwo f a) := hT.of_le (by decide)
  have hN₂ : ContDiff ℝ 2 N := hN.of_le (by decide)
  refine ⟨taylorTwo f a - c • N, hT.sub (hN.const_smul c), ?_, ?_, ?_⟩
  · intro z
    have hNs : ContDiffAt ℝ 2 (c • N) z := (hN₂.const_smul c).contDiffAt
    rw [hT₂.contDiffAt.laplacian_sub hNs, hTlap,
      laplacian_smul c hN₂.contDiffAt, hNlap, smul_eq_mul]
    change Δ f a - (Δ f a / (2 * d)) * (2 * d) = 0
    rw [div_mul_cancel₀ _ (by positivity), sub_self]
  · intro z
    have hNs : ContDiffAt ℝ 3 (c • N) z := (hN.const_smul c).contDiffAt
    rw [iteratedFDeriv_sub_apply hT.contDiffAt hNs, hTthree,
      iteratedFDeriv_const_smul_apply hN.contDiffAt, hNthree, smul_zero, sub_zero]
  · intro ζ hζ
    have ha' : a ∈ Metric.closedBall (0 : E) 1 := mem_closedBall_zero_iff.mpr ha.le
    have hζ' : ζ ∈ Metric.closedBall (0 : E) 1 := mem_closedBall_zero_iff.mpr hζ.le
    have hP : (taylorTwo f a - c • N) ζ = taylorTwo f a ζ := by simp [N, hζ]
    rw [hP]
    exact taylorTwo_remainder_le hf (convex_closedBall 0 1) hA hα hholder ha' hζ'

end SchauderHarmonicJet

end

section

open Filter InnerProductSpace Laplacian Metric Set
open scoped Interval Topology

namespace SchauderMaximum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- At a local maximum, the quadratic form of the Hessian is nonpositive. -/
theorem hessian_nonpos_of_localMax {f : E → ℝ} {S : Set E} (hS : IsOpen S)
    (hf : ContDiffOn ℝ 2 f S) {x : E} (hx : x ∈ S) (hm : IsLocalMax f x) (v : E) :
    iteratedFDeriv ℝ 2 f x (fun _ => v) ≤ 0 := by
  by_contra! hpos
  let H (y : E) := iteratedFDeriv ℝ 2 f y (fun _ => v)
  let c := H x / 2
  have hc : 0 < c := by exact half_pos hpos
  have hcx : c < H x := half_lt_self hpos
  have hD : ContinuousOn (iteratedFDeriv ℝ 2 f) S :=
    ContinuousOn.continuousOn_iteratedFDeriv hf hS (by norm_num)
  have hEval (a : E) : Continuous (fun T : E [×2]→L[ℝ] ℝ => T (fun _ => a)) :=
    continuous_id.eval_const (fun _ : Fin 2 => a)
  have hH : ContinuousOn H S := (hEval v).comp_continuousOn hD
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ S ∧ f y ≤ f x ∧ c < H y := by
    have hSoon : ∀ᶠ y in 𝓝 x, c < H y :=
      (hH.continuousAt (hS.mem_nhds hx)).tendsto.eventually (Ioi_mem_nhds hcx)
    filter_upwards [hS.mem_nhds hx, (show ∀ᶠ y in 𝓝 x, f y ≤ f x from hm), hSoon]
      with y hy hyMax hyH
    exact ⟨hy, hyMax, hyH⟩
  obtain ⟨r, hr, hrball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  let q := r / (2 * (‖v‖ + 1))
  let w := q • v
  let p (t : ℝ) := x + t • w
  have hq : 0 < q := by dsimp [q]; positivity
  have hw : ‖w‖ < r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq]
    dsimp [q]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))).2
    nlinarith [mul_nonneg hr.le (norm_nonneg v)]
  have hpball (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p t ∈ ball x r := by
    rw [mem_ball, dist_eq_norm]
    dsimp [p]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt hw
  have hpS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : p t ∈ S := (hrball _ (hpball t ht)).1
  let u (t : ℝ) := (1 - t) * iteratedFDeriv ℝ 2 f (p t) (fun _ => w)
  let l (t : ℝ) := (1 - t) * (q ^ 2 * c)
  have hu : ContinuousOn u (Icc 0 1) := by
    have hp : Continuous p := by dsimp [p]; fun_prop
    exact (continuous_const.sub continuous_id).continuousOn.mul
      ((hEval w).comp_continuousOn
        (hD.comp hp.continuousOn hpS))
  have hl : Continuous l := by dsimp [l]; fun_prop
  have hlu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : l t ≤ u t := by
    have hscale : iteratedFDeriv ℝ 2 f (p t) (fun _ => w) = q ^ 2 * H (p t) := by
      simpa [H, w, smul_eq_mul] using
        (iteratedFDeriv ℝ 2 f (p t)).map_smul_univ
          (fun _ : Fin 2 => q) (fun _ => v)
    dsimp [l, u]
    rw [hscale]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hrball _ (hpball t ht)).2.2.le (sq_nonneg q))
        (sub_nonneg.mpr ht.2)
  have hlInt : (∫ t in (0 : ℝ)..1, l t) = q ^ 2 * c / 2 := by
    change (∫ t in (0 : ℝ)..1, (1 - t) * (q ^ 2 * c)) = _
    rw [intervalIntegral.integral_mul_const]
    change ((∫ t in (0 : ℝ)..1, (fun _ : ℝ => (1 : ℝ)) t - id t) * (q ^ 2 * c)) = _
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _), intervalIntegral.integral_const]
    change ((1 - 0) • (1 : ℝ) - (∫ t in (0 : ℝ)..1, t)) * (q ^ 2 * c) = _
    rw [integral_id]
    ring
  have hInt : 0 < ∫ t in (0 : ℝ)..1, u t := by
    have hle := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      (hl.intervalIntegrable 0 1) (hu.intervalIntegrable_of_Icc zero_le_one) hlu
    rw [hlInt] at hle
    exact lt_of_lt_of_le (by positivity) hle
  have hTaylor : f (x + w) = f x + ∫ t in (0 : ℝ)..1, u t := by
    have ht := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (n := 1) (x := x) (y := w)
      (fun t h => hf.contDiffAt (hS.mem_nhds (hpS t h)))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
      Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_one, iteratedFDeriv_zero_apply,
      iteratedFDeriv_one_apply, hm.fderiv_eq_zero, zero_apply, add_zero] at ht
    exact ht
  have hfw : f (x + w) ≤ f x := by
    simpa only [p, one_smul] using (hrball _ (hpball 1 (by simp))).2.1
  linarith

/-- The Laplacian is the sum of the nonpositive directional second derivatives. -/
theorem laplacian_nonpos_of_localMax [FiniteDimensional ℝ E] {f : E → ℝ} {S : Set E}
    (hS : IsOpen S) (hf : ContDiffOn ℝ 2 f S) {x : E} (hx : x ∈ S) (hm : IsLocalMax f x) :
    Δ f x ≤ 0 := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  apply Finset.sum_nonpos
  intro i _
  let e := (stdOrthonormalBasis ℝ E) i
  have he : (![e, e] : Fin 2 → E) = fun _ => e := by
    funext j
    fin_cases j <;> rfl
  change iteratedFDeriv ℝ 2 f x ![e, e] ≤ 0
  rw [he]
  exact hessian_nonpos_of_localMax hS hf hx hm e

/-- A subharmonic function continuous up to the sphere is bounded on the
closed ball by any upper bound for its boundary values. -/
theorem maximum_principle_unit_ball [FiniteDimensional ℝ E] [Nontrivial E]
    {f : E → ℝ} (hfc : ContinuousOn f (closedBall 0 1))
    (hf : ContDiffOn ℝ 2 f (ball 0 1)) (hsub : ∀ y ∈ ball (0 : E) 1, 0 ≤ Δ f y)
    (M : ℝ) (hB : ∀ y ∈ sphere (0 : E) 1, f y ≤ M) {x : E} (hx : x ∈ closedBall 0 1) :
    f x ≤ M := by
  by_contra! hbad
  let ε := (f x - M) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let N (y : E) := ‖y‖ ^ 2 - 1
  let g := f + ε • N
  obtain ⟨hN₃, hNL, _⟩ := SchauderHarmonicJet.norm_square_minus_one_derivatives (E := E)
  have hN : ContDiff ℝ 2 N := hN₃.of_le (by decide)
  have hgC : ContinuousOn g (closedBall 0 1) :=
    hfc.add (hN.continuous.const_smul ε).continuousOn
  have hgX : M < g x := by
    have hstep : f x - ε ≤ g x := by
      change f x - ε ≤ f x + ε * (‖x‖ ^ 2 - 1)
      nlinarith [mul_nonneg hε.le (sq_nonneg ‖x‖)]
    exact (show M < f x - ε by dsimp [ε]; linarith).trans_le hstep
  obtain ⟨y, hy, hmax⟩ := (isCompact_closedBall (0 : E) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self (by norm_num)⟩ hgC
  have hgY : M < g y := hgX.trans_le (hmax hx)
  have hy' : y ∈ ball (0 : E) 1 := by
    rw [mem_ball, dist_zero_right]
    by_contra! hge
    have hY : ‖y‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hy
    have hYs : ‖y‖ = 1 := hY.antisymm hge
    have hfY := hB y (by simp only [mem_sphere, dist_zero_right, hYs])
    have hgYeq : g y = f y := by
      change f y + ε * (‖y‖ ^ 2 - 1) = f y
      rw [hYs]
      ring
    rw [hgYeq] at hgY
    exact hgY.not_ge hfY
  have hgy : Δ g y ≤ 0 :=
    laplacian_nonpos_of_localMax isOpen_ball (hf.add (hN.const_smul ε).contDiffOn) hy'
      (hmax.isLocalMax (mem_of_superset (isOpen_ball.mem_nhds hy') ball_subset_closedBall))
  have hΔ : Δ g y = Δ f y + ε * (2 * (Module.finrank ℝ E : ℝ)) := by
    change Δ (f + ε • N) y = _
    have hscaled : ContDiffAt ℝ 2 (ε • N) y := (hN.const_smul ε).contDiffAt
    have hΔN : Δ N y = 2 * (Module.finrank ℝ E : ℝ) := hNL y
    rw [(hf.contDiffAt (isOpen_ball.mem_nhds hy')).laplacian_add hscaled,
      laplacian_smul ε hN.contDiffAt, hΔN, smul_eq_mul]
  have hdim : 0 < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  rw [hΔ] at hgy
  have := hsub y hy'
  linarith [mul_pos hε (mul_pos (by norm_num : (0 : ℝ) < 2) hdim)]

/-- Continuous Dirichlet solutions agreeing on the sphere agree on the closed ball. -/
theorem harmonic_eq_of_eq_boundary [FiniteDimensional ℝ E] [Nontrivial E]
    {f g : E → ℝ} (hfc : ContinuousOn f (closedBall 0 1))
    (hgc : ContinuousOn g (closedBall 0 1)) (hf : ContDiffOn ℝ 2 f (ball 0 1))
    (hg : ContDiffOn ℝ 2 g (ball 0 1))
    (hF : ∀ y ∈ ball (0 : E) 1, Δ f y = 0) (hG : ∀ y ∈ ball (0 : E) 1, Δ g y = 0)
    (hboundary : EqOn f g (sphere 0 1)) : EqOn f g (closedBall 0 1) := by
  intro x hx
  have hle1 := maximum_principle_unit_ball (hfc.sub hgc) (hf.sub hg)
    (fun y hy => by
      rw [(hf.contDiffAt (isOpen_ball.mem_nhds hy)).laplacian_sub
        (hg.contDiffAt (isOpen_ball.mem_nhds hy)), hF y hy, hG y hy, sub_zero])
    0 (fun y hy => by simp [hboundary hy]) hx
  have hle2 := maximum_principle_unit_ball (hgc.sub hfc) (hg.sub hf)
    (fun y hy => by
      rw [(hg.contDiffAt (isOpen_ball.mem_nhds hy)).laplacian_sub
        (hf.contDiffAt (isOpen_ball.mem_nhds hy)), hG y hy, hF y hy, sub_zero])
    0 (fun y hy => by simp [hboundary hy]) hx
  exact (sub_nonpos.mp hle1).antisymm (sub_nonpos.mp hle2)
/-- Dilation of the argument scales the trace of the Hessian by the square of
the dilation factor. -/
theorem laplacian_comp_dilation [FiniteDimensional ℝ E] {f : E → ℝ} {S : Set E}
    (hS : IsOpen S) (hf : ContDiffOn ℝ 2 f S) (r : ℝ) {x : E} (hx : r • x ∈ S) :
    Δ (fun y : E => f (r • y)) x = r ^ 2 * Δ f (r • x) := by
  let L : E →L[ℝ] E := r • ContinuousLinearMap.id ℝ E
  have hL (y : E) : L y = r • y := rfl
  have hxL : L x ∈ S := hx
  have hxs : x ∈ L ⁻¹' S := hxL
  have ho : IsOpen (L ⁻¹' S) := hS.preimage L.continuous
  have h := L.iteratedFDerivWithin_comp_right (i := 2) hf hS.uniqueDiffOn ho.uniqueDiffOn
    hxL (by decide)
  rw [iteratedFDerivWithin_of_isOpen 2 ho hxs,
    iteratedFDerivWithin_of_isOpen 2 hS hxL] at h
  change Δ (f ∘ L) x = r ^ 2 * Δ f (L x)
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  dsimp only
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL]
  simpa [smul_eq_mul, hL] using (iteratedFDeriv ℝ 2 f (L x)).map_smul_univ
    (fun _ : Fin 2 => r) (![ (stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i])

/-- A radial harmonic function on the open unit ball is constant there. It is
enough to use Dirichlet uniqueness on a smaller ball contained in the domain. -/
theorem radial_harmonic_constant [FiniteDimensional ℝ E] [Nontrivial E]
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f (ball 0 1))
    (hH : ∀ y ∈ ball (0 : E) 1, Δ f y = 0)
    (hR : ∀ y z : E, ‖y‖ = ‖z‖ → f y = f z)
    {x : E} (hx : x ∈ ball 0 1) : f x = f 0 := by
  let r := ‖x‖
  have hr : 0 ≤ r := norm_nonneg x
  have hr1 : r < 1 := mem_ball_zero_iff.mp hx
  let g (y : E) := f (r • y)
  have hmaps : MapsTo (fun y : E => r • y) (closedBall 0 1) (ball 0 1) := by
    intro y hy
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]
    have hy' : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
    exact (mul_le_of_le_one_right hr hy').trans_lt hr1
  have hmaps' : MapsTo (fun y : E => r • y) (ball 0 1) (ball 0 1) :=
    fun _ hy => hmaps (ball_subset_closedBall hy)
  have hgC : ContinuousOn g (closedBall 0 1) :=
    hf.continuousOn.comp (continuous_const.smul continuous_id).continuousOn hmaps
  have hg : ContDiffOn ℝ 2 g (ball 0 1) :=
    hf.comp (contDiff_id.const_smul r).contDiffOn hmaps'
  have hG (y : E) (hy : y ∈ ball 0 1) : Δ g y = 0 := by
    change Δ (fun t : E => f (r • t)) y = 0
    rw [laplacian_comp_dilation isOpen_ball hf r (hmaps' hy), hH _ (hmaps' hy), mul_zero]
  have hbc : EqOn g (fun _ : E => f x) (sphere 0 1) := by
    intro y hy
    have hy' : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    exact hR _ _ (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hy', mul_one])
  have heq := harmonic_eq_of_eq_boundary hgC continuousOn_const hg contDiffOn_const hG
    (fun y _ => by simp) hbc
  have h0 := heq (mem_closedBall_self (by norm_num) : (0 : E) ∈ closedBall 0 1)
  simpa [g] using h0.symm
end SchauderMaximum

end

section

open Filter Metric MeasureTheory Set
open scoped Topology

namespace SchauderIntegralDeriv

section Compact

variable {E Ω F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [TopologicalSpace Ω]

private theorem continuous_slice {K : E → Ω → F} {S : Set E}
    (hK : ContinuousOn (fun p : E × Ω => K p.1 p.2) (S ×ˢ univ))
    {x : E} (hx : x ∈ S) : Continuous (K x) := by
  rw [← continuousOn_univ]
  exact hK.comp (continuous_const.prodMk continuous_id).continuousOn fun a _ =>
    ⟨hx, mem_univ a⟩

variable [ProperSpace E] [CompactSpace Ω]

private theorem local_bound {K : E → Ω → F} {S : Set E} (hS : IsOpen S)
    (hK : ContinuousOn (fun p : E × Ω => K p.1 p.2) (S ×ˢ univ))
    {x : E} (hx : x ∈ S) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ S ∧ ∃ C : ℝ, ∀ y ∈ ball x r, ∀ a, ‖K y a‖ ≤ C := by
  obtain ⟨ε, hε, hle⟩ := Metric.mem_nhds_iff.1 (hS.mem_nhds hx)
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hB : closedBall x r ⊆ S := fun y hy =>
    hle (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt (by dsimp [r]; linarith)))
  have hComp : IsCompact (closedBall x r ×ˢ (univ : Set Ω)) :=
    (isCompact_closedBall x r).prod isCompact_univ
  obtain ⟨C, hC⟩ := hComp.exists_bound_of_continuousOn
    (hK.mono fun p hp => ⟨hB hp.1, hp.2⟩)
  exact ⟨r, hr, ball_subset_closedBall.trans hB, C, fun y hy a =>
    hC (y, a) ⟨ball_subset_closedBall hy, mem_univ a⟩⟩

variable [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω] [NormedSpace ℝ F]

private theorem continuousAt_integral {K : E → Ω → F} {S : Set E} (hS : IsOpen S)
    (hK : ContinuousOn (fun p : E × Ω => K p.1 p.2) (S ×ˢ univ))
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : E} (hx : x ∈ S) :
    ContinuousAt (fun y => ∫ a, K y a ∂μ) x := by
  obtain ⟨r, hr, hB, C, hC⟩ := local_bound hS hK hx
  refine continuousAt_of_dominated ?_ ?_ (integrable_const C) ?_
  · filter_upwards [hS.mem_nhds hx] with y hy
    exact (continuous_slice hK hy).aestronglyMeasurable
  · filter_upwards [ball_mem_nhds x hr] with y hy
    exact ae_of_all _ (hC y hy)
  · refine ae_of_all _ fun a => ?_
    have hSlice : ContinuousOn (fun y => K y a) S :=
      hK.comp (continuous_id.prodMk continuous_const).continuousOn fun y hy =>
        ⟨hy, mem_univ a⟩
    exact (hSlice x hx).continuousAt (hS.mem_nhds hx)

variable [NormedSpace ℝ E]

private theorem hasFDerivAt_integral {K : E → Ω → F} {K' : E → Ω → E →L[ℝ] F}
    {S : Set E} (hS : IsOpen S)
    (hK : ContinuousOn (fun p : E × Ω => K p.1 p.2) (S ×ˢ univ))
    (hK' : ContinuousOn (fun p : E × Ω => K' p.1 p.2) (S ×ˢ univ))
    (hd : ∀ y ∈ S, ∀ a, HasFDerivAt (fun z => K z a) (K' y a) y)
    {μ : Measure Ω} [IsFiniteMeasure μ] {x : E} (hx : x ∈ S) :
    HasFDerivAt (fun y => ∫ a, K y a ∂μ) (∫ a, K' x a ∂μ) x := by
  obtain ⟨r, hr, hB, C, hC⟩ := local_bound hS hK' hx
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds x hr) ?_
    ((continuous_slice hK hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (continuous_slice hK' hx).aestronglyMeasurable
    (ae_of_all _ fun a y hy => hC y hy a) (integrable_const C)
    (ae_of_all _ fun a y hy => hd y (hB hy) a)
  filter_upwards [hS.mem_nhds hx] with y hy
  exact (continuous_slice hK hy).aestronglyMeasurable

/-- For an integrand with jointly continuous derivatives and a finite measure
on a compact parameter space, the integral has the same ambient derivatives,
obtained by integrating the derivative of the integrand. -/
theorem iteratedFDeriv_integral_compact {K : E → Ω → ℝ} {S : Set E}
    {N : ℕ} (hS : IsOpen S) {μ : Measure Ω} [IsFiniteMeasure μ]
    (hK : ∀ a : Ω, ContDiffOn ℝ N (fun y => K y a) S)
    (hJoint : ∀ n : ℕ, n ≤ N → ContinuousOn
      (fun p : E × Ω => iteratedFDeriv ℝ n (fun y => K y p.2) p.1) (S ×ˢ univ)) :
    ContDiffOn ℝ N (fun x => ∫ a, K x a ∂μ) S ∧
    ∀ n : ℕ, n ≤ N → ∀ x ∈ S,
      iteratedFDeriv ℝ n (fun y => ∫ a, K y a ∂μ) x =
        ∫ a, iteratedFDeriv ℝ n (fun y => K y a) x ∂μ := by
  let J (n : ℕ) (x : E) (a : Ω) := iteratedFDeriv ℝ n (fun y => K y a) x
  let H (x : E) := ∫ a, K x a ∂μ
  let F (n : ℕ) (x : E) := ∫ a, J n x a ∂μ
  let α (n : ℕ) := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ
  have hderiv (n : ℕ) (hn : n < N) (x : E) (hx : x ∈ S) :
      HasFDerivAt (F n) (∫ a, α n (J (n + 1) x a) ∂μ) x := by
    apply hasFDerivAt_integral hS (hJoint n hn.le) _ _ hx
    · exact (α n).continuous.comp_continuousOn (hJoint (n + 1) hn)
    · intro y hy a
      have hkd := ((hK a y hy).contDiffAt (hS.mem_nhds hy)).differentiableAt_iteratedFDeriv
        (m := n) (Nat.cast_lt.mpr hn)
      have hd := hkd.hasFDerivAt
      rw [fderiv_iteratedFDeriv] at hd
      exact hd
  have heq (n : ℕ) (hn : n ≤ N) : EqOn (iteratedFDeriv ℝ n H) (F n) S := by
    induction n with
    | zero =>
        intro x _
        simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, F, J, H]
        exact ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.toLinearIsometry.integral_comp_comm _).symm
    | succ n ih =>
        intro x hx
        have hloc : iteratedFDeriv ℝ n H =ᶠ[𝓝 x] F n := by
          filter_upwards [hS.mem_nhds hx] with y hy
          exact ih ((Nat.le_succ n).trans hn) hy
        rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hloc.fderiv_eq,
          (hderiv n hn x hx).fderiv]
        change (α n).symm (∫ a, α n (J (n + 1) x a) ∂μ) = F (n + 1) x
        let L : (E [×(n + 1)]→L[ℝ] ℝ) ≃L[ℝ] (E →L[ℝ] E [×n]→L[ℝ] ℝ) :=
          (α n).toContinuousLinearEquiv
        have hComm : (∫ a, α n (J (n + 1) x a) ∂μ) = α n (F (n + 1) x) := by
          change (∫ a, L (J (n + 1) x a) ∂μ) = L (∫ a, J (n + 1) x a ∂μ)
          exact ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ)
            (E := E [×(n + 1)]→L[ℝ] ℝ) (F := E →L[ℝ] E [×n]→L[ℝ] ℝ)
            (μ := μ) L (J (n + 1) x)
        rw [hComm]
        exact (α n).symm_apply_apply _
  refine ⟨?_, heq⟩
  apply (contDiffOn_nat_iff_continuousOn_differentiableOn hS.uniqueDiffOn).2
  constructor
  · intro n hn
    have hc : ContinuousOn (F n) S := fun x hx =>
      (continuousAt_integral hS (hJoint n hn) hx).continuousWithinAt
    apply hc.congr
    intro x hx
    change iteratedFDerivWithin ℝ n H S x = F n x
    rw [iteratedFDerivWithin_of_isOpen n hS hx]
    exact heq n hn hx
  · intro n hn
    have hd : DifferentiableOn ℝ (F n) S := fun x hx =>
      (hderiv n hn x hx).differentiableAt.differentiableWithinAt
    apply hd.congr
    intro x hx
    change iteratedFDerivWithin ℝ n H S x = F n x
    rw [iteratedFDerivWithin_of_isOpen n hS hx]
    exact heq n hn.le hx

omit [ProperSpace E] in
private theorem continuousOn_left_derivatives {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {K : E × Y → ℝ} {U : Set (E × Y)} {n : ℕ}
    (hU : IsOpen U) (hK : ContDiffOn ℝ n K U) :
    ContinuousOn (fun p : E × Y => iteratedFDeriv ℝ n (fun z => K (z, p.2)) p.1) U := by
  let ι : E →L[ℝ] E × Y := ContinuousLinearMap.inl ℝ E Y
  let L := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ) (fun _ : Fin n => ι)
  have hcont : ContinuousOn (fun p => iteratedFDeriv ℝ n K p) U := by
    apply (hK.continuousOn_iteratedFDerivWithin (m := n) le_rfl hU.uniqueDiffOn).congr
    intro p hp
    exact (iteratedFDerivWithin_of_isOpen n hU hp).symm
  apply (L.continuous.comp_continuousOn hcont).congr
  intro p hp
  let b : E × Y := (0, p.2)
  let V := (fun q : E × Y => q + b) ⁻¹' U
  have hV : IsOpen V := hU.preimage (by fun_prop)
  have hPre : IsOpen (ι ⁻¹' V) := hV.preimage ι.continuous
  have hp' : ι p.1 ∈ V := by
    change (p.1 + 0, 0 + p.2) ∈ U
    simpa using hp
  have hTrans : ContDiffOn ℝ n (fun q : E × Y => K (q + b)) V :=
    hK.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ h => h)
  have heq := ι.iteratedFDerivWithin_comp_right hTrans hV.uniqueDiffOn hPre.uniqueDiffOn hp'
    (show (n : ℕ) ≤ (n : WithTop ℕ∞) from le_rfl)
  rw [iteratedFDerivWithin_of_isOpen n hPre hp', iteratedFDerivWithin_of_isOpen n hV hp',
    iteratedFDeriv_comp_add_right (f := K)] at heq
  have hadd : ι p.1 + b = p := by ext <;> simp [ι, b]
  rw [hadd] at heq
  have hslice : (fun q : E × Y => K (q + b)) ∘ ι = fun z => K (z, p.2) := by
    funext z
    simp [ι, b]
  rw [hslice] at heq
  exact heq

end Compact

section Poisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 500000 in
/-- The Poisson integral with continuous boundary data is differentiable under
any finite boundary measure. This theorem gives both its interior smoothness
and the formula for every finite-order ambient derivative. -/
theorem poisson_integral_differentiation {ν : Measure (sphere (0 : E) 1)} [IsFiniteMeasure ν]
    {v : E → ℝ} (hv : ContinuousOn v (sphere (0 : E) 1)) (d : ℝ) (N : ℕ) :
    let K (x : E) (ζ : sphere (0 : E) 1) :=
      v ζ * ((1 - ‖x‖ ^ 2) * ‖x - (ζ : E)‖ ^ (-d))
    ContDiffOn ℝ N (fun x => ∫ ζ, K x ζ ∂ν) (ball (0 : E) 1) ∧
      ∀ n : ℕ, n ≤ N → ∀ x ∈ ball (0 : E) 1,
        Integrable (fun ζ : sphere (0 : E) 1 =>
          v ζ • iteratedFDeriv ℝ n (fun y => (1 - ‖y‖ ^ 2) * ‖y - (ζ : E)‖ ^ (-d)) x) ν ∧
        iteratedFDeriv ℝ n (fun y => ∫ ζ, K y ζ ∂ν) x =
          ∫ ζ, v ζ • iteratedFDeriv ℝ n (fun y => (1 - ‖y‖ ^ 2) * ‖y - (ζ : E)‖ ^ (-d)) x ∂ν := by
  let S := ball (0 : E) 1
  let U := {p : E × E | p.1 - p.2 ≠ 0}
  let K₀ (p : E × E) := (1 - ‖p.1‖ ^ 2) * ‖p.1 - p.2‖ ^ (-d)
  let K (x : E) (ζ : sphere (0 : E) 1) := v ζ * K₀ (x, ζ)
  let _ : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hU : IsOpen U := isClosed_singleton.isOpen_compl.preimage (continuous_fst.sub continuous_snd)
  have hK₀ : ContDiffOn ℝ N K₀ U := by
    have hfst : ContDiff ℝ N (fun p : E × E => p.1) := contDiff_fst
    have hsnd : ContDiff ℝ N (fun p : E × E => p.2) := contDiff_snd
    have hsq : ContDiffOn ℝ N (fun p : E × E => ‖p.1 - p.2‖ ^ 2) U :=
      (hfst.sub hsnd).contDiffOn.norm_sq ℝ
    have hpow := hsq.rpow_const_of_ne (p := -d / 2) fun p hp => by
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
    have hrew : (fun p : E × E => (‖p.1 - p.2‖ ^ (2 : ℕ)) ^ (-d / 2 : ℝ)) =
        (fun p : E × E => ‖p.1 - p.2‖ ^ (-d)) := by
      funext p
      rw [← Real.rpow_natCast ‖p.1 - p.2‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      push_cast
      rw [show (2 : ℝ) * (-d / 2) = -d by ring]
    rw [hrew] at hpow
    exact (contDiffOn_const.sub (hfst.contDiffOn.norm_sq ℝ)).mul hpow
  have hPair {x : E} (hx : x ∈ S) (ζ : sphere (0 : E) 1) : (x, (ζ : E)) ∈ U := by
    have hlt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hζ : ‖(ζ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ζ.2
    change x - (ζ : E) ≠ 0
    exact sub_ne_zero.mpr (fun h => hlt.not_ge (by rw [h, hζ]))
  have hKSlice (ζ : sphere (0 : E) 1) : ContDiffOn ℝ N (fun x => K₀ (x, ζ)) S :=
    hK₀.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx => hPair hx ζ)
  have hK (ζ : sphere (0 : E) 1) : ContDiffOn ℝ N (fun x => K x ζ) S :=
    contDiffOn_const.mul (hKSlice ζ)
  have hFactor (n : ℕ) (hn : n ≤ N) {x : E} (hx : x ∈ S) (ζ : sphere (0 : E) 1) :
      iteratedFDeriv ℝ n (fun y => K y ζ) x =
        v ζ • iteratedFDeriv ℝ n (fun y : E => K₀ (y, ζ)) x := by
    have hs := ((hKSlice ζ x hx).contDiffAt (isOpen_ball.mem_nhds hx)).of_le (Nat.cast_le.mpr hn)
    change iteratedFDeriv ℝ n (fun y : E => v ζ • K₀ (y, ζ)) x = _
    exact iteratedFDeriv_const_smul_apply' (a := v ζ) hs
  have hJoint (n : ℕ) (hn : n ≤ N) : ContinuousOn
      (fun p : E × sphere (0 : E) 1 => iteratedFDeriv ℝ n (fun z => K z p.2) p.1) (S ×ˢ univ) := by
    have hPart := continuousOn_left_derivatives hU (hK₀.of_le (Nat.cast_le.mpr hn))
    have hJoint₀ : ContinuousOn (fun p : E × sphere (0 : E) 1 =>
        iteratedFDeriv ℝ n (fun z => K₀ (z, p.2)) p.1) (S ×ˢ univ) :=
      hPart.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
        (fun p hp => hPair hp.1 p.2)
    have hWeight : ContinuousOn (fun p : E × sphere (0 : E) 1 => v p.2) (S ×ˢ univ) :=
      hv.comp (continuous_subtype_val.comp continuous_snd).continuousOn (fun p _ => p.2.2)
    exact (hWeight.smul hJoint₀).congr (fun p hp => hFactor n hn hp.1 p.2)
  obtain ⟨hSmooth, hDeriv⟩ := iteratedFDeriv_integral_compact isOpen_ball hK hJoint (μ := ν)
  refine ⟨hSmooth, ?_⟩
  intro n hn x hx
  have hCont := continuous_slice (S := S) (K := fun y (ζ : sphere (0 : E) 1) =>
    iteratedFDeriv ℝ n (fun z => K z ζ) y) (hJoint n hn) hx
  have hI := hCont.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  refine ⟨hI.congr (ae_of_all _ (hFactor n hn hx)), ?_⟩
  change iteratedFDeriv ℝ n (fun y => ∫ ζ, K y ζ ∂ν) x = _
  rw [hDeriv n hn x hx]
  exact integral_congr_ae (ae_of_all _ (hFactor n hn hx))

/-- Ambient derivatives of the Poisson integral over any finite sphere measure. -/
theorem poisson_integral_derivatives {ν : Measure (sphere (0 : E) 1)} [IsFiniteMeasure ν]
    {v : E → ℝ} (hv : ContinuousOn v (sphere (0 : E) 1)) (d : ℝ) (N : ℕ) :
    let K (x : E) (ζ : sphere (0 : E) 1) :=
      v ζ * ((1 - ‖x‖ ^ 2) * ‖x - (ζ : E)‖ ^ (-d))
    ContDiffOn ℝ N (fun x => ∫ ζ, K x ζ ∂ν) (ball (0 : E) 1) ∧
      ∀ n : ℕ, n ≤ N → ∀ x ∈ ball (0 : E) 1,
        iteratedFDeriv ℝ n (fun y => ∫ ζ, K y ζ ∂ν) x =
          ∫ ζ, v ζ • iteratedFDeriv ℝ n (fun y => (1 - ‖y‖ ^ 2) * ‖y - (ζ : E)‖ ^ (-d)) x ∂ν := by
  obtain ⟨hsmooth, hderiv⟩ := poisson_integral_differentiation (ν := ν) hv d N
  exact ⟨hsmooth, fun n hn x hx => (hderiv n hn x hx).2⟩

end Poisson

end SchauderIntegralDeriv

end

section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace SchauderPoissonHarmonic

private theorem quadratic_times_power_deriv_two {r : ℝ} (hr : 0 < r)
    (a b c s u p : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => (a + b * t + c * t ^ 2) * (r + s * t + u * t ^ 2) ^ p) 0 =
      (2 * c) * r ^ p + 2 * b * s * p * r ^ (p - 1) +
        a * ((2 * u) * p * r ^ (p - 1) + s ^ 2 * p * (p - 1) * r ^ (p - 2)) := by
  let P (t : ℝ) := a + b * t + c * t ^ 2
  let R (t : ℝ) := r + s * t + u * t ^ 2
  let P' (t : ℝ) := b + 2 * c * t
  let R' (t : ℝ) := s + 2 * u * t
  let F (t : ℝ) := P t * R t ^ p
  let G (t : ℝ) := P' t * R t ^ p + P t * (R' t * p * R t ^ (p - 1))
  have hquad (A B C t : ℝ) : HasDerivAt (fun t : ℝ => A + B * t + C * t ^ 2) (B + 2 * C * t) t := by
    have h := (((hasDerivAt_id t).const_mul B).const_add A).add
      (((hasDerivAt_id t).pow 2).const_mul C)
    have hcalc : B * 1 + C * (((2 : ℕ) : ℝ) * id t ^ (2 - 1) * 1) = B + 2 * C * t := by
      simp only [id_eq, mul_one, Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one]
      ring
    rw [← hcalc]
    exact h
  have hP (t : ℝ) : HasDerivAt P (P' t) t := hquad a b c t
  have hR (t : ℝ) : HasDerivAt R (R' t) t := hquad r s u t
  have hR0 : R 0 = r := by simp [R]
  have hRpos : 0 < R 0 := hR0.symm ▸ hr
  have hRevent : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < R t :=
    ((hR 0).continuousAt.tendsto.eventually_mem (Ioi_mem_nhds hRpos))
  have heq : deriv F =ᶠ[𝓝 (0 : ℝ)] G := by
    filter_upwards [hRevent] with t ht
    exact ((hP t).mul ((hR t).rpow_const (p := p) (Or.inl ht.ne'))).deriv
  have hP' : HasDerivAt P' (2 * c) 0 := by
    simpa [P'] using (((hasDerivAt_id (0 : ℝ)).const_mul (2 * c)).const_add b)
  have hR' : HasDerivAt R' (2 * u) 0 := by
    simpa [R'] using (((hasDerivAt_id (0 : ℝ)).const_mul (2 * u)).const_add s)
  have hp₀ := (hR 0).rpow_const (p := p) (Or.inl hRpos.ne')
  have hp₁ := (hR 0).rpow_const (p := p - 1) (Or.inl hRpos.ne')
  have hG := (hP'.mul hp₀).add ((hP 0).mul ((hR'.mul_const p).mul hp₁))
  change iteratedDeriv 2 F 0 = _
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
  change deriv G 0 = _
  have hG' : HasDerivAt G _ 0 := hG
  rw [hG'.deriv]
  simp only [P, R, P', R', Pi.mul_apply, mul_zero, add_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  rw [show p - 1 - 1 = p - 2 by ring]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem norm_sq_line (x e : E) (t : ℝ) :
    ‖x + t • e‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, e⟫_ℝ * t + ‖e‖ ^ 2 * t ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right, mul_pow, sq_abs]
  ring

private theorem line_second_eq {f : E → ℝ} {x e : E}
    (hLoc : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f (x + t • e)) :
    iteratedDeriv 2 (fun t : ℝ => f (x + t • e)) 0 = iteratedFDeriv ℝ 2 f x ![e, e] := by
  let H (t : ℝ) := iteratedFDeriv ℝ 1 f (x + t • e) (fun _ => e)
  have heq : deriv (fun t : ℝ => f (x + t • e)) =ᶠ[𝓝 (0 : ℝ)] H := by
    filter_upwards [hLoc] with t ht
    rw [(ht.differentiableAt (by decide)).deriv_comp_add_smul]
    change fderiv ℝ f (x + t • e) e = iteratedFDeriv ℝ 1 f (x + t • e) (fun _ => e)
    rw [iteratedFDeriv_one_apply]
  change iteratedDeriv (1 + 1) (fun t : ℝ => f (x + t • e)) 0 = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, heq.deriv_eq]
  have h := (hLoc.self_of_nhds).deriv_fderiv_add_smul (n := 1)
  have hvec : (fun _ : Fin 2 => e) = ![e, e] := by funext i; fin_cases i <;> rfl
  simpa [H, hvec] using h

private theorem poisson_contDiffAt (d : ℝ) {x ζ : E} (hx : x ≠ ζ) :
    ContDiffAt ℝ 2 (fun y : E => (1 - ‖y‖ ^ 2) * ‖y - ζ‖ ^ (-d)) x := by
  have hg : ContDiffAt ℝ 2 (fun y : E => (‖y - ζ‖ ^ (2 : ℕ)) ^ (-d / 2 : ℝ)) x :=
    (((contDiffAt_id.sub contDiffAt_const).norm_sq ℝ).rpow_const_of_ne
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))))
  have heq (y : E) : (‖y - ζ‖ ^ (2 : ℕ)) ^ (-d / 2 : ℝ) = ‖y - ζ‖ ^ (-d) := by
    rw [← Real.rpow_natCast ‖y - ζ‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    push_cast
    rw [show (2 : ℝ) * (-d / 2) = -d by ring]
  simp_rw [heq] at hg
  exact (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).mul hg

set_option maxHeartbeats 600000 in
/-- The Poisson kernel of the real Euclidean unit ball is harmonic in its
interior variable, in every finite dimension. -/
theorem poisson_kernel_laplacian_eq_zero [FiniteDimensional ℝ E] {x ζ : E}
    (hx : x ≠ ζ) (hζ : ‖ζ‖ = 1) :
    Δ (fun y : E => ((1 - ‖y‖ ^ 2) * ‖y - ζ‖ ^ (-(Module.finrank ℝ E : ℝ)) : ℝ)) x = 0 := by
  let d := (Module.finrank ℝ E : ℝ)
  let p := -d / 2
  let w := x - ζ
  let r := ‖w‖ ^ 2
  let m := 1 - ‖x‖ ^ 2
  let F (y : E) := (1 - ‖y‖ ^ 2) * ‖y - ζ‖ ^ (-d)
  let B := stdOrthonormalBasis ℝ E
  have hr : 0 < r := by
    have hw : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    dsimp [r]
    positivity
  have hStep (e : E) (he : ‖e‖ = 1) : iteratedFDeriv ℝ 2 F x ![e, e] =
      -2 * r ^ p - 8 * ⟪x, e⟫_ℝ * ⟪w, e⟫_ℝ * p * r ^ (p - 1) +
        m * (2 * p * r ^ (p - 1) + 4 * ⟪w, e⟫_ℝ ^ 2 * p * (p - 1) * r ^ (p - 2)) := by
    have hLoc : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • e ≠ ζ := by
      have hc : Continuous (fun t : ℝ => x + t • e) := by fun_prop
      have hp : x + (0 : ℝ) • e ∈ ({ζ}ᶜ : Set E) := by simpa using hx
      exact hc.continuousAt.tendsto.eventually_mem (isClosed_singleton.isOpen_compl.mem_nhds hp)
    rw [← line_second_eq (f := F) (x := x) (e := e) (hLoc.mono fun _ ht => poisson_contDiffAt d ht)]
    have hLine : (fun t : ℝ => F (x + t • e)) =
        fun t => (m + (-2 * ⟪x, e⟫_ℝ) * t + (-1) * t ^ 2) *
          (r + (2 * ⟪w, e⟫_ℝ) * t + 1 * t ^ 2) ^ p := by
      funext t
      have hw : x + t • e - ζ = w + t • e := by dsimp [w]; abel
      have hpow : ‖w + t • e‖ ^ (-d) = (‖w + t • e‖ ^ (2 : ℕ)) ^ p := by
        rw [← Real.rpow_natCast ‖w + t • e‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        push_cast
        rw [show (2 : ℝ) * p = -d by dsimp [p]; ring]
      change (1 - ‖x + t • e‖ ^ 2) * ‖x + t • e - ζ‖ ^ (-d) = _
      rw [hw, hpow, norm_sq_line x, norm_sq_line w, he, one_pow]
      dsimp [m, r]
      ring
    rw [hLine, quadratic_times_power_deriv_two hr]
    ring
  have hSumX : (∑ i, ⟪x, B i⟫_ℝ * ⟪w, B i⟫_ℝ) = ⟪x, w⟫_ℝ := by
    simpa only [real_inner_comm w] using B.sum_inner_mul_inner x w
  have hSumW : (∑ i, ⟪w, B i⟫_ℝ ^ 2) = r := B.sum_sq_inner_left w
  have hGeom : r = 2 * ⟪x, w⟫_ℝ + m := by
    dsimp [r, w, m]
    rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hζ]
    ring
  have hPow₁ : r ^ (p - 1) = r * r ^ (p - 2) := by
    calc
      _ = r ^ (1 + (p - 2)) := by congr 1; ring
      _ = r ^ (1 : ℝ) * r ^ (p - 2) := Real.rpow_add hr _ _
      _ = _ := by rw [Real.rpow_one]
  have hPow₂ : r ^ p = r ^ 2 * r ^ (p - 2) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]
    push_cast
    rw [show (2 : ℝ) + (p - 2) = p by ring]
  change Δ F x = 0
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis F B]
  calc
    _ = ∑ i, ((-2 * r ^ p) + (-8 * p * r ^ (p - 1)) * (⟪x, B i⟫_ℝ * ⟪w, B i⟫_ℝ) +
        m * (2 * p * r ^ (p - 1)) + (m * 4 * p * (p - 1) * r ^ (p - 2)) * ⟪w, B i⟫_ℝ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hStep (B i) (B.norm_eq_one i)]
      ring
    _ = d * (-2 * r ^ p) + (-8 * p * r ^ (p - 1)) * ⟪x, w⟫_ℝ +
        d * (m * (2 * p * r ^ (p - 1))) + (m * 4 * p * (p - 1) * r ^ (p - 2)) * r := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hSumX, hSumW, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d]
      ring
    _ = 0 := by
      rw [hPow₂, hPow₁]
      have hCalc : d * (-2 * (r ^ 2 * r ^ (p - 2))) +
          (-8 * p * (r * r ^ (p - 2))) * ⟪x, w⟫_ℝ + d * (m * (2 * p * (r * r ^ (p - 2)))) +
          (m * 4 * p * (p - 1) * r ^ (p - 2)) * r =
          2 * d * r * r ^ (p - 2) * (2 * ⟪x, w⟫_ℝ + m - r) := by
        dsimp [p]
        ring
      rw [hCalc, ← hGeom, sub_self, mul_zero]

set_option maxHeartbeats 500000 in
/-- Every Poisson integral of continuous sphere data against a finite measure
is harmonic in the ball. The representation and normalization use a separate
choice of measure. -/
theorem poisson_integral_laplacian_eq_zero [FiniteDimensional ℝ E] [ProperSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {ν : Measure (sphere (0 : E) 1)} [IsFiniteMeasure ν] {v : E → ℝ}
    (hv : ContinuousOn v (sphere (0 : E) 1)) {x : E} (hx : x ∈ ball (0 : E) 1) :
    Δ (fun y : E => ∫ ζ : sphere (0 : E) 1,
      (v ζ * ((1 - ‖y‖ ^ 2) * ‖y - (ζ : E)‖ ^ (-(Module.finrank ℝ E : ℝ))) : ℝ) ∂ν) x = 0 := by
  let d := (Module.finrank ℝ E : ℝ)
  let K (ζ : sphere (0 : E) 1) (y : E) := (1 - ‖y‖ ^ 2) * ‖y - (ζ : E)‖ ^ (-d)
  let H (y : E) := ∫ ζ : sphere (0 : E) 1, v ζ * K ζ y ∂ν
  let F (ζ : sphere (0 : E) 1) := v ζ • iteratedFDeriv ℝ 2 (K ζ) x
  let B := stdOrthonormalBasis ℝ E
  let L : (E [×2]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ ![B i, B i]
  have hTrace (g : E → ℝ) : Δ g x = L (iteratedFDeriv ℝ 2 g x) := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g B]
    simp [L]
  have hI := (SchauderIntegralDeriv.poisson_integral_differentiation (ν := ν) hv d 2).2 2 le_rfl x hx
  have hInt : Integrable F ν := hI.1
  have hDeriv : iteratedFDeriv ℝ 2 H x = ∫ ζ, F ζ ∂ν := hI.2
  have hZero (ζ : sphere (0 : E) 1) : L (F ζ) = 0 := by
    have hζ : ‖(ζ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ζ.2
    have hne : x ≠ (ζ : E) := fun h => (mem_ball_zero_iff.mp hx).not_ge (by rw [h, hζ])
    have hLap : Δ (K ζ) x = 0 := poisson_kernel_laplacian_eq_zero hne hζ
    change L (v ζ • iteratedFDeriv ℝ 2 (K ζ) x) = 0
    rw [map_smul, ← hTrace, hLap, smul_zero]
  change Δ H x = 0
  rw [hTrace, hDeriv, ← L.integral_comp_comm hInt]
  simp [hZero]

end SchauderPoissonHarmonic

end

section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Topology

namespace SchauderPoissonBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Kernel on the unit sphere with exponent equal to the ambient dimension. -/
noncomputable def kernel (d : ℝ) (x : E) (ζ : sphere (0 : E) 1) : ℝ :=
  (1 - ‖x‖ ^ 2) * ‖x - (ζ : E)‖ ^ (-d)

/-- Once the positive Poisson kernel has mass one, its integrals converge to
the boundary datum along the entire interior of the ball. -/
theorem tendsto_poisson_at_boundary [Nontrivial E]
    {v : E → ℝ} (hv : ContinuousOn v (sphere 0 1)) {d : ℝ} (hd : 0 ≤ d)
    (hMass : ∀ x ∈ ball (0 : E) 1,
      (∫ ζ, kernel d x ζ ∂ SchauderSphereMeasure.probabilitySphere E) = 1)
    (ξ : sphere (0 : E) 1) :
    Tendsto (fun x => ∫ ζ, kernel d x ζ * v ζ ∂ SchauderSphereMeasure.probabilitySphere E)
      (𝓝[ball (0 : E) 1] (ξ : E)) (𝓝 (v ξ)) := by
  let μ := SchauderSphereMeasure.probabilitySphere E
  let V (ζ : sphere (0 : E) 1) := v ζ
  let _ : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hVc : Continuous V := continuousOn_iff_continuous_domRestrict.mp hv
  obtain ⟨B, hB⟩ := (isCompact_range ((hVc.sub continuous_const).norm)).bddAbove
  let C := max 1 B
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hbound (ζ : sphere (0 : E) 1) : ‖V ζ - V ξ‖ ≤ C :=
    (hB (mem_range_self ζ)).trans (le_max_right _ _)
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp hVc.continuousAt (ε / 2) (half_pos hε)
  let loss (x : E) := C * ((1 - ‖x‖ ^ 2) * (r / 2) ^ (-d))
  have hLc : Continuous loss := by dsimp [loss]; fun_prop
  have hξ : ‖(ξ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  have hLzero : loss (ξ : E) = 0 := by simp [loss, hξ]
  have hLt : Tendsto loss (𝓝[ball (0 : E) 1] (ξ : E)) (𝓝 0) :=
    hLzero ▸ hLc.continuousAt.continuousWithinAt
  have hDepth : ∀ᶠ x in 𝓝[ball (0 : E) 1] (ξ : E), loss x < ε / 2 :=
    hLt.eventually (Iio_mem_nhds (half_pos hε))
  have hnear : ∀ᶠ x in 𝓝[ball (0 : E) 1] (ξ : E), dist x (ξ : E) < r / 2 :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (ξ : E) (half_pos hr))
  filter_upwards [self_mem_nhdsWithin, hDepth, hnear] with x hx hLoss hxnear
  have hxnorm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hnumer : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hP (ζ : sphere (0 : E) 1) : 0 ≤ kernel d x ζ := by
    exact mul_nonneg hnumer (Real.rpow_nonneg (norm_nonneg _) _)
  have hPc : Continuous (kernel d x) := by
    have hnorm : Continuous (fun ζ : sphere (0 : E) 1 => ‖x - (ζ : E)‖) :=
      (continuous_const.sub continuous_subtype_val).norm
    exact continuous_const.mul (hnorm.rpow_const fun ζ => Or.inl (by
      rw [norm_ne_zero_iff, sub_ne_zero]
      intro heq
      exact hxnorm.not_ge (by rw [heq, mem_sphere_zero_iff_norm.mp ζ.2])))
  have hInt {g : sphere (0 : E) 1 → ℝ} (hc : Continuous g) : Integrable g μ := by
    simpa only [integrableOn_univ] using hc.continuousOn.integrableOn_compact
      (μ := μ) isCompact_univ
  have hPInt : Integrable (kernel d x) μ := hInt hPc
  have hpoint (ζ : sphere (0 : E) 1) :
      ‖kernel d x ζ * (V ζ - V ξ)‖ ≤ (ε / 2) * kernel d x ζ + loss x := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hP ζ)]
    have hloss : 0 ≤ loss x :=
      mul_nonneg hC (mul_nonneg hnumer (Real.rpow_nonneg (half_pos hr).le _))
    by_cases hζ : dist ζ ξ < r
    · have hV : ‖V ζ - V ξ‖ ≤ ε / 2 := by
        rw [← dist_eq_norm]
        exact (hclose hζ).le
      calc
        _ ≤ kernel d x ζ * (ε / 2) := mul_le_mul_of_nonneg_left hV (hP ζ)
        _ ≤ _ := by rw [mul_comm (kernel d x ζ)]; exact le_add_of_nonneg_right hloss
    · have hsep : r / 2 ≤ ‖x - (ζ : E)‖ := by
        have hab := dist_triangle (ζ : E) x (ξ : E)
        have hrad : r ≤ dist (ζ : E) (ξ : E) := le_of_not_gt hζ
        rw [dist_comm (ζ : E) x, dist_eq_norm x (ζ : E)] at hab
        linarith
      have hpbound : kernel d x ζ ≤ (1 - ‖x‖ ^ 2) * (r / 2) ^ (-d) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (half_pos hr) hsep (neg_nonpos.mpr hd)) hnumer
      calc
        _ ≤ kernel d x ζ * C := mul_le_mul_of_nonneg_left (hbound ζ) (hP ζ)
        _ ≤ ((1 - ‖x‖ ^ 2) * (r / 2) ^ (-d)) * C := mul_le_mul_of_nonneg_right hpbound hC
        _ ≤ _ := by
          rw [mul_comm _ C]
          exact le_add_of_nonneg_left (mul_nonneg (half_pos hε).le (hP ζ))
  have hmass : (∫ ζ, kernel d x ζ ∂μ) = 1 := hMass x hx
  have hdiff : (∫ ζ, kernel d x ζ * V ζ ∂μ) - V ξ =
      ∫ ζ, kernel d x ζ * (V ζ - V ξ) ∂μ := by
    have hPV : Integrable (fun ζ => kernel d x ζ * V ζ) μ := hInt (hPc.mul hVc)
    have hPX : Integrable (fun ζ => kernel d x ζ * V ξ) μ := hPInt.mul_const _
    calc
      _ = (∫ ζ, kernel d x ζ * V ζ ∂μ) - ∫ ζ, kernel d x ζ * V ξ ∂μ := by
        rw [integral_mul_const, hmass, one_mul]
      _ = ∫ ζ, kernel d x ζ * V ζ - kernel d x ζ * V ξ ∂μ :=
        (integral_sub hPV hPX).symm
      _ = _ := by simp_rw [mul_sub]
  change dist (∫ ζ, kernel d x ζ * V ζ ∂μ) (V ξ) < ε
  rw [dist_eq_norm, hdiff]
  calc
    _ ≤ ∫ ζ, (ε / 2) * kernel d x ζ + loss x ∂μ :=
      norm_integral_le_of_norm_le ((hPInt.const_mul _).add (integrable_const _))
        (.of_forall hpoint)
    _ = ε / 2 + loss x := by
      rw [integral_add (hPInt.const_mul _) (integrable_const _), integral_const_mul,
        hmass, mul_one]
      simp
    _ < ε := by linarith

/-- A harmonic normalized-sphere integral of the Poisson kernel has mass one.
The normalization follows from rotational symmetry and its value at the origin. -/
theorem poisson_mass_one_of_harmonic [Nontrivial E] {d : ℝ}
    (hC : ContDiffOn ℝ 2 (fun y => ∫ ζ, kernel d y ζ ∂SchauderSphereMeasure.probabilitySphere E)
      (ball (0 : E) 1))
    (hH : ∀ y ∈ ball (0 : E) 1,
      Δ (fun z => ∫ ζ, kernel d z ζ ∂SchauderSphereMeasure.probabilitySphere E) y = 0)
    {x : E} (hx : x ∈ ball (0 : E) 1) :
    (∫ ζ, kernel d x ζ ∂SchauderSphereMeasure.probabilitySphere E) = 1 := by
  have hRad (a b : E) (h : ‖a‖ = ‖b‖) :
      (∫ ζ, kernel d a ζ ∂SchauderSphereMeasure.probabilitySphere E) =
        (∫ ζ, kernel d b ζ ∂SchauderSphereMeasure.probabilitySphere E) :=
    SchauderSphereMeasure.poissonMass_radial d h
  rw [SchauderMaximum.radial_harmonic_constant hC hH hRad hx]
  have hzero (ζ : sphere (0 : E) 1) : kernel d 0 ζ = 1 := by
    simp [kernel, mem_sphere_zero_iff_norm.mp ζ.2]
  simp_rw [hzero]
  simp
theorem poisson_smooth_and_harmonic [ProperSpace E] [SecondCountableTopology E] [Nontrivial E]
    {v : E → ℝ} (hv : ContinuousOn v (sphere 0 1)) :
    let P (y : E) := ∫ ζ, kernel (Module.finrank ℝ E : ℝ) y ζ * v ζ
      ∂SchauderSphereMeasure.probabilitySphere E
    ContDiffOn ℝ 2 P (ball 0 1) ∧ ∀ y ∈ ball 0 1, Δ P y = 0 := by
  let ν := SchauderSphereMeasure.probabilitySphere E
  refine ⟨?_, ?_⟩
  · have hs := (SchauderIntegralDeriv.poisson_integral_derivatives (ν := ν) hv
        (Module.finrank ℝ E : ℝ) 2).1
    norm_num only [Nat.cast_ofNat] at hs
    simpa only [kernel, mul_comm, ν] using hs
  · intro y hy
    simpa only [kernel, mul_comm] using
      (SchauderPoissonHarmonic.poisson_integral_laplacian_eq_zero (ν := ν) hv hy)

theorem poisson_mass_one [ProperSpace E] [SecondCountableTopology E] [Nontrivial E]
    {x : E} (hx : x ∈ ball (0 : E) 1) :
    (∫ ζ, kernel (Module.finrank ℝ E : ℝ) x ζ ∂SchauderSphereMeasure.probabilitySphere E) = 1 := by
  have h := poisson_smooth_and_harmonic (continuousOn_const : ContinuousOn (fun _ : E => (1 : ℝ))
    (sphere 0 1))
  apply poisson_mass_one_of_harmonic _ _ hx
  · simpa only [mul_one] using h.1
  · simpa only [mul_one] using h.2

/-- The Poisson integral represents every harmonic function on the open unit
ball that is continuous on its closure. -/
theorem poisson_representation [ProperSpace E] [SecondCountableTopology E] [Nontrivial E]
    {v : E → ℝ} (hvC : ContinuousOn v (closedBall 0 1)) (hv : ContDiffOn ℝ 2 v (ball 0 1))
    (hvH : ∀ y ∈ ball (0 : E) 1, Δ v y = 0)
    {x : E} (hx : x ∈ ball 0 1) :
    v x = ∫ ζ, kernel (Module.finrank ℝ E : ℝ) x ζ * v ζ
      ∂SchauderSphereMeasure.probabilitySphere E := by
  classical
  let d : ℝ := Module.finrank ℝ E
  let P (y : E) := ∫ ζ, kernel d y ζ * v ζ ∂SchauderSphereMeasure.probabilitySphere E
  let W (y : E) := if y ∈ ball (0 : E) 1 then P y else v y
  have hV : ContinuousOn v (sphere 0 1) := hvC.mono sphere_subset_closedBall
  have hP := poisson_smooth_and_harmonic hV
  have hPW (y : E) (hy : y ∈ ball 0 1) : W y = P y := if_pos hy
  have hWV (y : E) (hy : y ∈ sphere 0 1) : W y = v y := by
    apply if_neg
    intro hball
    exact (mem_ball.mp hball).ne (mem_sphere.mp hy)
  have hWD : ContDiffOn ℝ 2 W (ball 0 1) := hP.1.congr hPW
  have hWC : ContinuousOn W (closedBall 0 1) := by
    intro y hy
    rw [← ball_union_sphere] at hy
    rcases hy with hball | hsphere
    · exact ((hWD.continuousOn y hball).continuousAt (isOpen_ball.mem_nhds hball)).continuousWithinAt
    · rw [← ball_union_sphere, continuousWithinAt_union]
      refine ⟨?_, (hV.congr hWV) y hsphere⟩
      let ξ : sphere (0 : E) 1 := ⟨y, hsphere⟩
      have hT := tendsto_poisson_at_boundary hV (show 0 ≤ d by dsimp [d]; positivity)
        (fun _ hz => poisson_mass_one hz) ξ
      have hEq : P =ᶠ[𝓝[ball (0 : E) 1] y] W := by
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (hPW z hz).symm
      change Tendsto W (𝓝[ball (0 : E) 1] y) (𝓝 (W y))
      rw [hWV y hsphere]
      exact hT.congr' hEq
  have hWH (y : E) (hy : y ∈ ball (0 : E) 1) : Δ W y = 0 := by
    have hEq : W =ᶠ[𝓝 y] P := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact hPW z hz
    have hL : Δ W y = Δ P y := by
      simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
        (hEq.iteratedFDeriv ℝ 2).eq_of_nhds]
    exact hL.trans (hP.2 y hy)
  have heq := SchauderMaximum.harmonic_eq_of_eq_boundary hvC hWC hv hWD hvH hWH
    (fun y hy => (hWV y hy).symm)
  exact (heq (ball_subset_closedBall hx)).trans (hPW x hx)
end SchauderPoissonBoundary

end

section

open Filter Set
open scoped BigOperators Nat Real Topology

namespace SchauderRadialKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem iteratedDeriv_rpow_pos (p : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv n (fun s : ℝ => s ^ p) t =
      (∏ j ∈ Finset.range n, (p - (j : ℝ))) * t ^ (p - (n : ℝ)) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
      let C := ∏ j ∈ Finset.range n, (p - (j : ℝ))
      have heq : iteratedDeriv n (fun s : ℝ => s ^ p) =ᶠ[𝓝 t]
          fun s => C * s ^ (p - (n : ℝ)) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        exact ih hs
      rw [iteratedDeriv_succ, ← heq.deriv_eq.symm]
      have h := ((hasDerivAt_id t).rpow_const (p := p - (n : ℝ))
        (Or.inl ht.ne')).const_mul C
      have h' : HasDerivAt (fun s : ℝ => C * s ^ (p - (n : ℝ)))
          (C * ((p - (n : ℝ)) * t ^ (p - (n : ℝ) - 1))) t := by
        simpa only [id_eq, one_mul] using h
      rw [h'.deriv]
      rw [Finset.prod_range_succ, Nat.cast_succ]
      rw [show p - ((n : ℝ) + 1) = p - (n : ℝ) - 1 by ring]
      ring

private theorem norm_sq_deriv_one (x : E) :
    ‖iteratedFDeriv ℝ 1 (fun y : E => ‖y‖ ^ 2) x‖ = 2 * ‖x‖ := by
  rw [norm_iteratedFDeriv_one, fderiv_norm_sq_apply, ← Nat.cast_smul_eq_nsmul ℝ,
    norm_smul, innerSL_apply_norm]
  norm_num

private theorem norm_sq_deriv_two (x : E) :
    ‖iteratedFDeriv ℝ 2 (fun y : E => ‖y‖ ^ 2) x‖ ≤ 2 := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, fderiv_norm_sq,
    ← Nat.cast_smul_eq_nsmul ℝ]
  change ‖fderiv ℝ (⇑((2 : ℝ) • innerSL ℝ (E := E))) x‖ ≤ 2
  rw [ContinuousLinearMap.fderiv]
  exact (ContinuousLinearMap.opNorm_smul_le (2 : ℝ) (innerSL ℝ (E := E))).trans
    ((mul_le_mul_of_nonneg_left (norm_innerSL_le ℝ) (norm_nonneg (2 : ℝ))).trans_eq (by norm_num))

private theorem norm_sq_deriv_three (x : E) :
    ‖iteratedFDeriv ℝ 3 (fun y : E => ‖y‖ ^ 2) x‖ = 0 := by
  have hconst : iteratedFDeriv ℝ 2 (fun y : E => ‖y‖ ^ 2) =
      fun _ : E => iteratedFDeriv ℝ 2 (fun y : E => ‖y‖ ^ 2) x := by
    funext y
    ext m : 1
    rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, fderiv_norm_sq,
      ← Nat.cast_smul_eq_nsmul ℝ]
    change (fderiv ℝ (⇑((2 : ℝ) • innerSL ℝ (E := E))) y (m 0)) (m 1) =
      (fderiv ℝ (⇑((2 : ℝ) • innerSL ℝ (E := E))) x (m 0)) (m 1)
    rw [ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  rw [← norm_fderiv_iteratedFDeriv (n := 2), hconst]
  change ‖fderiv ℝ (Function.const E (iteratedFDeriv ℝ 2 (fun y : E => ‖y‖ ^ 2) x)) x‖ = 0
  rw [fderiv_const]
  rw [Pi.zero_apply]
  exact ContinuousLinearMap.opNorm_zero

/-- The singular factor in the Poisson kernel, through its third derivative.
The denominator gains one inverse radius per derivative. -/
theorem radial_weight_deriv_le {d : ℝ} (hd : 0 ≤ d) (n : ℕ) (hn : n ≤ 3)
    {x : E} (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ n (fun z : E => ‖z‖ ^ (-d)) x‖ ≤
      (n.factorial : ℝ) * ((d + 6) ^ 3 * ‖x‖ ^ (-d)) * (2 / ‖x‖) ^ n := by
  let r := ‖x‖
  let c := (r ^ 2)⁻¹
  let f (z : E) := c • ‖z‖ ^ 2
  let p := -d / 2
  let g (t : ℝ) := r ^ (-d) • t ^ p
  let S : Set E := {0}ᶜ
  let T : Set ℝ := Ioi 0
  have hr : 0 < r := norm_pos_iff.mpr hx
  have hc : 0 < c := by dsimp [c]; positivity
  have hS : IsOpen S := isClosed_singleton.isOpen_compl
  have hT : IsOpen T := isOpen_Ioi
  have hxS : x ∈ S := hx
  have hfx : f x = 1 := by
    change (r ^ 2)⁻¹ * r ^ 2 = 1
    exact inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')
  have hST : MapsTo f S T := by
    intro z hz
    change 0 < c * ‖z‖ ^ 2
    have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
    positivity
  have hf : ContDiff ℝ 3 f := (contDiff_norm_sq ℝ).const_smul c
  have hg0 : ContDiffOn ℝ 3 (fun t : ℝ => t ^ p) T := by
    apply contDiffOn_id.rpow_const_of_ne
    intro t ht
    exact (show 0 < t from ht).ne'
  have hg : ContDiffOn ℝ 3 g T := hg0.const_smul _
  have hD (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ 3) :
      ‖iteratedFDerivWithin ℝ i f S x‖ ≤ (2 / r) ^ i := by
    rw [iteratedFDerivWithin_of_isOpen i hS hxS]
    change ‖iteratedFDeriv ℝ i (fun z : E => c • ‖z‖ ^ 2) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (contDiff_norm_sq ℝ).contDiffAt, norm_smul,
      Real.norm_of_nonneg hc.le]
    interval_cases i
    · rw [norm_sq_deriv_one, pow_one]
      change (r ^ 2)⁻¹ * (2 * r) ≤ 2 / r
      apply le_of_eq
      field_simp
    · refine (mul_le_mul_of_nonneg_left (norm_sq_deriv_two x) hc.le).trans ?_
      change (r ^ 2)⁻¹ * 2 ≤ (2 / r) ^ 2
      rw [← div_eq_inv_mul, div_pow]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · rw [norm_sq_deriv_three, mul_zero]
      positivity
  have hC (i : ℕ) (hi : i ≤ 3) :
      ‖iteratedFDerivWithin ℝ i g T (f x)‖ ≤ (d + 6) ^ 3 * r ^ (-d) := by
    have h1 : (1 : ℝ) ∈ T := mem_Ioi.mpr zero_lt_one
    rw [hfx, iteratedFDerivWithin_of_isOpen i hT h1]
    have hpow : ContDiffAt ℝ i (fun t : ℝ => t ^ p) 1 := Real.contDiffAt_rpow_const_of_ne one_ne_zero
    change ‖iteratedFDeriv ℝ i (fun t : ℝ => r ^ (-d) • t ^ p) 1‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' hpow, norm_smul, Real.norm_of_nonneg (by positivity),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_rpow_pos p i zero_lt_one,
      Real.one_rpow, mul_one, Real.norm_eq_abs, Finset.abs_prod]
    rw [mul_comm ((d + 6) ^ 3) (r ^ (-d))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      _ ≤ ∏ _j ∈ Finset.range i, (d + 6) := by
        apply Finset.prod_le_prod (fun _ _ => abs_nonneg _)
        intro j hj
        have hj' : (j : ℝ) ≤ 3 := by exact_mod_cast (Finset.mem_range.mp hj).le.trans hi
        have hnonpos : p - (j : ℝ) ≤ 0 := by
          dsimp [p]
          linarith [show 0 ≤ (j : ℝ) from by positivity]
        rw [abs_of_nonpos hnonpos]
        dsimp [p]
        linarith
      _ = (d + 6) ^ i := by simp
      _ ≤ (d + 6) ^ 3 := pow_le_pow_right₀ (by linarith) hi
  have hkernel : (g ∘ f) =ᶠ[𝓝 x] (fun z : E => ‖z‖ ^ (-d)) := by
    filter_upwards [hS.mem_nhds hxS] with z hz
    have hz' : 0 < ‖z‖ := norm_pos_iff.mpr hz
    change r ^ (-d) * ((r ^ 2)⁻¹ * ‖z‖ ^ 2) ^ p = _
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_natCast r 2, ← Real.rpow_natCast ‖z‖ 2,
      ← Real.rpow_mul hr.le, ← Real.rpow_mul hz'.le]
    push_cast
    rw [show (2 : ℝ) * p = -d by dsimp [p]; ring, ← mul_assoc, mul_inv_cancel₀ (by positivity),
      one_mul]
  have hb := norm_iteratedFDerivWithin_comp_le hg hf.contDiffOn
    (Nat.cast_le.mpr hn) hT.uniqueDiffOn hS.uniqueDiffOn hST hxS
    (fun i hi => hC i (hi.trans hn)) (fun i hi hi' => hD i hi (hi'.trans hn))
  rw [iteratedFDerivWithin_of_isOpen n hS hxS, (hkernel.iteratedFDeriv ℝ n).eq_of_nhds] at hb
  exact hb

/-- Third derivative of the Poisson kernel with surface measure normalized to
one. The positive distance to the sphere lets the numerator gain one power
of the chord length for the most singular term. -/
theorem poisson_third_deriv_le {d : ℝ} (hd : 0 ≤ d) {x ζ : E} (hx : ‖x‖ < 1)
    (hζ : ‖ζ‖ = 1) :
    ‖iteratedFDeriv ℝ 3 (fun z : E => (1 - ‖z‖ ^ 2) * ‖z - ζ‖ ^ (-d)) x‖ ≤
      200 * (d + 6) ^ 3 * ‖x - ζ‖ ^ (-d - 2) := by
  let r := ‖x - ζ‖
  let f (z : E) := 1 - ‖z‖ ^ 2
  let g (z : E) := ‖z - ζ‖ ^ (-d)
  let S : Set E := {ζ}ᶜ
  let C := (d + 6) ^ 3 * r ^ (-d)
  have hne : x ≠ ζ := fun h => hx.not_ge (by rw [h, hζ])
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hr' : r ≤ 2 := by
    exact (norm_sub_le x ζ).trans (by linarith)
  have hdepth : 1 - ‖x‖ ≤ r := by
    have ht : ‖ζ‖ ≤ r + ‖x‖ := by
      simpa only [dist_eq_norm_sub, sub_zero, norm_sub_rev ζ x]
        using dist_triangle ζ x (0 : E)
    linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hS : IsOpen S := isClosed_singleton.isOpen_compl
  have hxS : x ∈ S := hne
  have hf : ContDiff ℝ 3 f := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hgsq : (fun z : E => (‖z - ζ‖ ^ (2 : ℕ)) ^ (-d / 2 : ℝ)) = g := by
    funext z
    change (‖z - ζ‖ ^ (2 : ℕ)) ^ (-d / 2) = ‖z - ζ‖ ^ (-d)
    rw [← Real.rpow_natCast ‖z - ζ‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    push_cast
    rw [show (2 : ℝ) * (-d / 2) = -d by ring]
  have hbase : ContDiff ℝ 3 (fun z : E => ‖z - ζ‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hg : ContDiffOn ℝ 3 g S := by
    rw [← hgsq]
    exact hbase.contDiffOn.rpow_const_of_ne fun z hz => pow_ne_zero 2
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
  have hgBound (i : ℕ) (hi : i ≤ 3) :
      ‖iteratedFDeriv ℝ i g x‖ ≤ (i.factorial : ℝ) * C * (2 / r) ^ i := by
    change ‖iteratedFDeriv ℝ i (fun z : E => ‖z - ζ‖ ^ (-d)) x‖ ≤ _
    rw [iteratedFDeriv_comp_sub (f := fun z : E => ‖z‖ ^ (-d))]
    exact radial_weight_deriv_le hd i hi (sub_ne_zero.mpr hne)
  have hfBound (i : ℕ) (hi : i ≠ 0) :
      ‖iteratedFDeriv ℝ i f x‖ = ‖iteratedFDeriv ℝ i (fun z : E => ‖z‖ ^ 2) x‖ := by
    change ‖iteratedFDeriv ℝ i ((fun _ : E => (1 : ℝ)) - fun z : E => ‖z‖ ^ 2) x‖ = _
    rw [iteratedFDeriv_sub_apply contDiffAt_const (contDiff_norm_sq ℝ).contDiffAt,
      iteratedFDeriv_const_of_ne hi]
    simp only [Pi.zero_apply, zero_sub, norm_neg]
  have hf0 : ‖iteratedFDeriv ℝ 0 f x‖ ≤ 2 * r := by
    rw [norm_iteratedFDeriv_zero]
    change ‖1 - ‖x‖ ^ 2‖ ≤ 2 * r
    rw [Real.norm_of_nonneg (by nlinarith [norm_nonneg x])]
    have hstep : 1 - ‖x‖ ^ 2 ≤ 2 * (1 - ‖x‖) := by nlinarith [sq_nonneg (1 - ‖x‖)]
    linarith
  have hf1 : ‖iteratedFDeriv ℝ 1 f x‖ ≤ 2 := by
    rw [hfBound 1 (by decide), norm_sq_deriv_one]
    linarith
  have hf2 : ‖iteratedFDeriv ℝ 2 f x‖ ≤ 2 := by
    rw [hfBound 2 (by decide)]
    exact norm_sq_deriv_two x
  have hf3 : ‖iteratedFDeriv ℝ 3 f x‖ = 0 := by
    rw [hfBound 3 (by decide), norm_sq_deriv_three]
  have hprod := norm_iteratedFDerivWithin_mul_le hf.contDiffOn hg hS.uniqueDiffOn hxS
    (n := 3) (by decide)
  simp only [iteratedFDerivWithin_of_isOpen _ hS hxS] at hprod
  norm_num [Finset.sum_range_succ, Nat.choose, hf3] at hprod
  have h0 : ‖iteratedFDeriv ℝ 0 f x‖ * ‖iteratedFDeriv ℝ 3 g x‖ ≤
      (2 * r) * (6 * C * (2 / r) ^ 3) :=
    mul_le_mul hf0 (by simpa [Nat.factorial] using hgBound 3 (by decide)) (norm_nonneg _) (by positivity)
  have h1 : 3 * ‖iteratedFDeriv ℝ 1 f x‖ * ‖iteratedFDeriv ℝ 2 g x‖ ≤
      3 * 2 * (2 * C * (2 / r) ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hf1 (by norm_num))
      (by simpa using hgBound 2 (by decide)) (norm_nonneg _) (by norm_num)
  have h2 : 3 * ‖iteratedFDeriv ℝ 2 f x‖ * ‖iteratedFDeriv ℝ 1 g x‖ ≤
      3 * 2 * (C * (2 / r)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hf2 (by norm_num))
      (by simpa only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one]
        using hgBound 1 (by decide)) (norm_nonneg _) (by norm_num)
  change ‖iteratedFDeriv ℝ 3 (fun z : E => f z * g z) x‖ ≤ _
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, norm_iteratedFDeriv_one] at h0 h1 h2
  change ‖iteratedFDeriv ℝ 3 (fun z : E => f z * g z) x‖ ≤
    |f x| * ‖iteratedFDeriv ℝ 3 g x‖ + 3 * ‖fderiv ℝ f x‖ * ‖iteratedFDeriv ℝ 2 g x‖ +
      3 * ‖iteratedFDeriv ℝ 2 f x‖ * ‖iteratedFDeriv ℝ 1 g x‖ at hprod
  rw [norm_iteratedFDeriv_one] at hprod
  apply hprod.trans
  calc
    _ ≤ (2 * r) * (6 * C * (2 / r) ^ 3) + 3 * 2 * (2 * C * (2 / r) ^ 2) +
        3 * 2 * (C * (2 / r)) := by linarith
    _ = (144 + 12 * r) * C / r ^ 2 := by field_simp; ring
    _ ≤ 200 * C / r ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) hC
    _ = _ := by
      change 200 * ((d + 6) ^ 3 * r ^ (-d)) / r ^ 2 = 200 * (d + 6) ^ 3 * r ^ (-d - 2)
      calc
        _ = 200 * (d + 6) ^ 3 * (r ^ (-d) / r ^ 2) := by ring
        _ = _ := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hr]
          push_cast
          rfl

set_option maxHeartbeats 500000 in
/-- Relative derivative estimate for the positive Poisson kernel. Away from
the sphere by depth `δ`, the `n`-th derivative costs at most `δ⁻ⁿ`. -/
theorem poisson_deriv_le_relative {d : ℝ} (hd : 0 ≤ d) (n : ℕ) (hn : n ≤ 3)
    {x ζ : E} (hx : ‖x‖ < 1) (hζ : ‖ζ‖ = 1) :
    ‖iteratedFDeriv ℝ n (fun z : E => (1 - ‖z‖ ^ 2) * ‖z - ζ‖ ^ (-d)) x‖ ≤
      324 * (d + 6) ^ 3 * ((1 - ‖x‖)⁻¹) ^ n * ((1 - ‖x‖ ^ 2) * ‖x - ζ‖ ^ (-d)) := by
  let r := ‖x - ζ‖
  let δ := 1 - ‖x‖
  let D := δ⁻¹
  let f (z : E) := 1 - ‖z‖ ^ 2
  let g (z : E) := ‖z - ζ‖ ^ (-d)
  let S : Set E := {ζ}ᶜ
  let C := (d + 6) ^ 3 * g x
  have hne : x ≠ ζ := fun h => hx.not_ge (by rw [h, hζ])
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hδ : 0 < δ := sub_pos.mpr hx
  have hδ1 : δ ≤ 1 := sub_le_self _ (norm_nonneg x)
  have hD0 : 0 ≤ D := inv_nonneg.mpr hδ.le
  have hD : 1 ≤ D := (one_le_inv₀ hδ).2 hδ1
  have hδr : δ ≤ r := by
    have ht : ‖ζ‖ ≤ r + ‖x‖ := by
      simpa only [dist_eq_norm_sub, sub_zero, norm_sub_rev ζ x] using dist_triangle ζ x (0 : E)
    dsimp [δ]
    linarith
  have hδf : δ ≤ f x := by
    dsimp [δ, f]
    nlinarith [norm_nonneg x, mul_nonneg (norm_nonneg x) (sub_nonneg.mpr hx.le)]
  have hf0 : 0 ≤ f x := hδ.le.trans hδf
  have hC : 0 ≤ C := by dsimp [C, g]; positivity
  have hS : IsOpen S := isClosed_singleton.isOpen_compl
  have hxS : x ∈ S := hne
  have hf : ContDiff ℝ 3 f := contDiff_const.sub (contDiff_norm_sq ℝ)
  have hg : ContDiffOn ℝ 3 g S := by
    have hsq : ContDiff ℝ 3 (fun z : E => ‖z - ζ‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
    have hpow := hsq.contDiffOn.rpow_const_of_ne (s := S) (p := -d / 2)
      fun _ hz => pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hz))
    have heq (z : E) : (‖z - ζ‖ ^ (2 : ℕ)) ^ (-d / 2 : ℝ) = ‖z - ζ‖ ^ (-d) := by
      rw [← Real.rpow_natCast ‖z - ζ‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      push_cast
      rw [show (2 : ℝ) * (-d / 2) = -d by ring]
    simp_rw [heq] at hpow
    exact hpow
  have hgBound (i : ℕ) (hi : i ≤ 3) :
      ‖iteratedFDeriv ℝ i g x‖ ≤ 6 * C * (2 * D) ^ i := by
    have hshift : ‖iteratedFDeriv ℝ i g x‖ ≤ (i.factorial : ℝ) * C * (2 / r) ^ i := by
      change ‖iteratedFDeriv ℝ i (fun z : E => ‖z - ζ‖ ^ (-d)) x‖ ≤ _
      rw [iteratedFDeriv_comp_sub (f := fun z : E => ‖z‖ ^ (-d))]
      exact radial_weight_deriv_le hd i hi (sub_ne_zero.mpr hne)
    have hFac : (i.factorial : ℝ) ≤ 6 := by interval_cases i <;> norm_num [Nat.factorial]
    have hInv : 2 / r ≤ 2 * D := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ hδ hδr) (by norm_num)
    exact hshift.trans (mul_le_mul (mul_le_mul_of_nonneg_right hFac hC)
      (pow_le_pow_left₀ (by positivity) hInv _) (by positivity) (by positivity))
  have hfEq (i : ℕ) (hi : i ≠ 0) :
      ‖iteratedFDeriv ℝ i f x‖ = ‖iteratedFDeriv ℝ i (fun z : E => ‖z‖ ^ 2) x‖ := by
    change ‖iteratedFDeriv ℝ i ((fun _ : E => (1 : ℝ)) - fun z : E => ‖z‖ ^ 2) x‖ = _
    rw [iteratedFDeriv_sub_apply contDiffAt_const (contDiff_norm_sq ℝ).contDiffAt,
      iteratedFDeriv_const_of_ne hi]
    simp only [Pi.zero_apply, zero_sub, norm_neg]
  have hfBound (i : ℕ) (hi : i ≤ 3) : ‖iteratedFDeriv ℝ i f x‖ ≤ 2 * f x * D ^ i := by
    by_cases hi0 : i = 0
    · subst i
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hf0, pow_zero, mul_one]
      linarith
    have hPos : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hFDi : 1 ≤ f x * D ^ i := by
      calc
        1 = δ * D := (mul_inv_cancel₀ hδ.ne').symm
        _ ≤ f x * D := mul_le_mul_of_nonneg_right hδf hD0
        _ ≤ f x * D ^ i := mul_le_mul_of_nonneg_left
          (by simpa only [pow_one] using pow_le_pow_right₀ hD hPos) hf0
    have hFin : ‖iteratedFDeriv ℝ i f x‖ ≤ 2 := by
      rw [hfEq i hi0]
      interval_cases i
      · rw [norm_sq_deriv_one]
        linarith
      · exact norm_sq_deriv_two x
      · rw [norm_sq_deriv_three]
        norm_num
    exact hFin.trans (by linarith)
  have hProd := norm_iteratedFDerivWithin_mul_le hf.contDiffOn hg hS.uniqueDiffOn hxS
    (n := n) (Nat.cast_le.mpr hn)
  simp only [iteratedFDerivWithin_of_isOpen _ hS hxS] at hProd
  have hMain : ‖iteratedFDeriv ℝ n (fun z : E => f z * g z) x‖ ≤
      12 * f x * C * D ^ n * (3 : ℝ) ^ n := by
    apply hProd.trans
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 * f x * D ^ i) *
          (6 * C * (2 * D) ^ (n - i)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        apply mul_le_mul _ (hgBound _ ((Nat.sub_le _ _).trans hn)) (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (hfBound i (hin.trans hn)) (by positivity)
      _ = ∑ i ∈ Finset.range (n + 1), (12 * f x * C * D ^ n) *
          ((n.choose i : ℝ) * (2 : ℝ) ^ (n - i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have he : D ^ n = D ^ i * D ^ (n - i) := by
          rw [← pow_add, Nat.add_sub_of_le hin]
        rw [mul_pow, he]
        ring
      _ = _ := by
        rw [← Finset.mul_sum]
        have hbinom : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (2 : ℝ) ^ (n - i)) = 3 ^ n := by
          simpa [mul_comm, show (1 : ℝ) + 2 = 3 by norm_num] using (add_pow (1 : ℝ) 2 n).symm
        rw [hbinom]
  change ‖iteratedFDeriv ℝ n (fun z : E => f z * g z) x‖ ≤
    324 * (d + 6) ^ 3 * D ^ n * (f x * g x)
  refine hMain.trans ?_
  have hpow : (3 : ℝ) ^ n ≤ 27 := by interval_cases n <;> norm_num
  calc
    _ ≤ 12 * f x * C * D ^ n * 27 := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by dsimp [C]; ring

end SchauderRadialKernel

end

section

open MeasureTheory Metric Set

namespace SchauderPoissonEstimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [ProperSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_sphere_distance_power {x : E} (hx : ‖x‖ < 1) (p : ℝ) :
    Continuous (fun ζ : sphere (0 : E) 1 => ‖x - (ζ : E)‖ ^ p) := by
  apply (continuous_const.sub continuous_subtype_val).norm.rpow_const
  intro ζ
  left
  apply norm_ne_zero_iff.mpr
  apply sub_ne_zero.mpr
  intro h
  change x = (ζ : E) at h
  have hζ : ‖(ζ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ζ.2
  exact hx.not_ge (by rw [h, hζ])

/-- Estimate all first three derivatives of the Poisson integral using only the
mass of the positive kernel at the point of evaluation. -/
theorem poisson_integral_deriv_le {ν : Measure (sphere (0 : E) 1)} [IsFiniteMeasure ν]
    {v : E → ℝ} (hv : ContinuousOn v (sphere (0 : E) 1)) {d A : ℝ} (hd : 0 ≤ d)
    (hA : 0 ≤ A) (hvA : ∀ ζ : sphere (0 : E) 1, ‖v ζ‖ ≤ A) (n : ℕ) (hn : n ≤ 3)
    {x : E} (hx : x ∈ ball (0 : E) 1) :
    ‖iteratedFDeriv ℝ n (fun y : E => ∫ ζ : sphere (0 : E) 1,
      v ζ * ((1 - ‖y‖ ^ 2) * ‖y - (ζ : E)‖ ^ (-d)) ∂ν) x‖ ≤
      324 * (d + 6) ^ 3 * ((1 - ‖x‖)⁻¹) ^ n *
        (A * ∫ ζ : sphere (0 : E) 1, (1 - ‖x‖ ^ 2) * ‖x - (ζ : E)‖ ^ (-d) ∂ν) := by
  let W (y : E) (ζ : sphere (0 : E) 1) := (1 - ‖y‖ ^ 2) * ‖y - (ζ : E)‖ ^ (-d)
  let F (ζ : sphere (0 : E) 1) := v ζ • iteratedFDeriv ℝ n (fun y : E => W y ζ) x
  let C := 324 * (d + 6) ^ 3 * ((1 - ‖x‖)⁻¹) ^ n
  have hlt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hζ (ζ : sphere (0 : E) 1) : ‖(ζ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ζ.2
  have hcW : Continuous (W x) := continuous_const.mul (continuous_sphere_distance_power hlt (-d))
  let _ : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hWi : Integrable (W x) ν := hcW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD := (SchauderIntegralDeriv.poisson_integral_differentiation (ν := ν) hv d 3).2 n hn x hx
  have hI : Integrable F ν := hD.1
  have hPoint (ζ : sphere (0 : E) 1) : ‖F ζ‖ ≤ (C * A) * W x ζ := by
    change ‖v ζ • iteratedFDeriv ℝ n (fun y : E => W y ζ) x‖ ≤ _
    rw [norm_smul]
    calc
      _ ≤ A * (C * W x ζ) := mul_le_mul (hvA ζ)
        (SchauderRadialKernel.poisson_deriv_le_relative hd n hn hlt (hζ ζ)) (norm_nonneg _) hA
      _ = _ := by ring
  change ‖iteratedFDeriv ℝ n (fun y : E => ∫ ζ, v ζ * W y ζ ∂ν) x‖ ≤ C * (A * ∫ ζ, W x ζ ∂ν)
  have hEq : iteratedFDeriv ℝ n (fun y : E => ∫ ζ, v ζ * W y ζ ∂ν) x = ∫ ζ, F ζ ∂ν := hD.2
  rw [hEq]
  calc
    _ ≤ ∫ ζ, ‖F ζ‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ ζ, (C * A) * W x ζ ∂ν := integral_mono hI.norm (hWi.const_mul _) hPoint
    _ = _ := by rw [integral_const_mul]; ring

/-- Boundary residual vanishing to order `2+α` supplies the canceled integrand
needed to estimate the third derivative of the Poisson integral. -/
theorem poisson_residual_third_deriv_le {ν : Measure (sphere (0 : E) 1)} [IsFiniteMeasure ν]
    {v : E → ℝ} (hv : ContinuousOn v (sphere (0 : E) 1)) {d A α : ℝ} (hd : 0 ≤ d)
    (hA : 0 ≤ A) (hα : 0 ≤ α) (ξ : sphere (0 : E) 1)
    (hvA : ∀ ζ : sphere (0 : E) 1, ‖v ζ‖ ≤ A * dist ζ ξ ^ (2 + α))
    {x : E} (hx : x ∈ ball (0 : E) 1) :
    ‖iteratedFDeriv ℝ 3 (fun y : E => ∫ ζ : sphere (0 : E) 1,
      v ζ * ((1 - ‖y‖ ^ 2) * ‖y - (ζ : E)‖ ^ (-d)) ∂ν) x‖ ≤
      (200 * (d + 6) ^ 3 * A) * (∫ ζ : sphere (0 : E) 1,
        dist ζ ξ ^ (2 + α) * ‖x - (ζ : E)‖ ^ (-d - 2) ∂ν) := by
  let W (y : E) (ζ : sphere (0 : E) 1) := (1 - ‖y‖ ^ 2) * ‖y - (ζ : E)‖ ^ (-d)
  let F (ζ : sphere (0 : E) 1) := v ζ • iteratedFDeriv ℝ 3 (fun y : E => W y ζ) x
  let C := 200 * (d + 6) ^ 3
  let G (ζ : sphere (0 : E) 1) := dist ζ ξ ^ (2 + α) * ‖x - (ζ : E)‖ ^ (-d - 2)
  have hlt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hGc : Continuous G := ((continuous_id.dist continuous_const).rpow_const
    fun _ => Or.inr (by positivity)).mul (continuous_sphere_distance_power hlt (-d - 2))
  let _ : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hGi : Integrable G ν := hGc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hD := (SchauderIntegralDeriv.poisson_integral_differentiation (ν := ν) hv d 3).2 3 le_rfl x hx
  have hI : Integrable F ν := hD.1
  have hPoint (ζ : sphere (0 : E) 1) : ‖F ζ‖ ≤ (C * A) * G ζ := by
    change ‖v ζ • iteratedFDeriv ℝ 3 (fun y : E => W y ζ) x‖ ≤ _
    rw [norm_smul]
    have hζ : ‖(ζ : E)‖ = 1 := mem_sphere_zero_iff_norm.mp ζ.2
    calc
      _ ≤ (A * dist ζ ξ ^ (2 + α)) * (C * ‖x - (ζ : E)‖ ^ (-d - 2)) :=
        mul_le_mul (hvA ζ) (SchauderRadialKernel.poisson_third_deriv_le hd hlt hζ)
          (norm_nonneg _) (mul_nonneg hA (Real.rpow_nonneg dist_nonneg _))
      _ = _ := by dsimp [G]; ring
  change ‖iteratedFDeriv ℝ 3 (fun y : E => ∫ ζ, v ζ * W y ζ ∂ν) x‖ ≤ C * A * ∫ ζ, G ζ ∂ν
  have hEq : iteratedFDeriv ℝ 3 (fun y : E => ∫ ζ, v ζ * W y ζ ∂ν) x = ∫ ζ, F ζ ∂ν := hD.2
  rw [hEq, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (integral_mono hI.norm (hGi.const_mul _) hPoint)

end SchauderPoissonEstimate

end

section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Topology

namespace SchauderHarmonicEstimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [ProperSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Interior regularity for a harmonic function continuous to the sphere,
obtained from the normalized Poisson representation. -/
theorem harmonic_contDiffAt {h : E → ℝ} (hh : ContDiff ℝ 2 h)
    (hH : ∀ y ∈ ball (0 : E) 1, Δ h y = 0) {x : E} (hx : x ∈ ball 0 1) (k : ℕ) :
    ContDiffAt ℝ k h x := by
  let d := (Module.finrank ℝ E : ℝ)
  let ν := SchauderSphereMeasure.probabilitySphere E
  let P (y : E) := ∫ ζ : sphere (0 : E) 1,
    h ζ * SchauderPoissonBoundary.kernel d y ζ ∂ν
  have hP : ContDiffOn ℝ k P (ball 0 1) :=
    (SchauderIntegralDeriv.poisson_integral_derivatives (ν := ν) hh.continuous.continuousOn d k).1
  have hEq : h =ᶠ[𝓝 x] P := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    simpa only [P, d, mul_comm] using
      SchauderPoissonBoundary.poisson_representation hh.continuous.continuousOn
        hh.contDiffOn hH hy
  exact (hP.contDiffAt (isOpen_ball.mem_nhds hx)).congr_of_eventuallyEq hEq

/-- The weighted third-derivative estimate on the thin boundary layer. -/
theorem harmonic_near_third_deriv_le {n : ℕ} (hn : 1 ≤ n)
    (hd : Module.finrank ℝ E = n + 1)
    {v h : E → ℝ} (hv : ContDiff ℝ 2 v) (hh : ContDiff ℝ 2 h)
    (hH : ∀ y ∈ ball (0 : E) 1, Δ h y = 0) (hT : EqOn h v (sphere 0 1))
    {A α : ℝ} (hA : 0 ≤ A) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hHolder : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      x ≠ y → ‖iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 v y‖ ≤ A * dist x y ^ α)
    {x : E} (hx : x ∈ ball 0 1) (hxnear : 1 - ‖x‖ ≤ 1 / ((n : ℝ) + 1)) :
    let d := (n : ℝ) + 1
    ‖iteratedFDeriv ℝ 3 h x‖ ≤
      (200 * (d + 6) ^ 3 * A) * ((Real.exp 2 * (4 * d * ((d - α) / (1 - α)))) *
        (1 - ‖x‖) ^ (α - 1)) := by
  let d := (n : ℝ) + 1
  let δ := 1 - ‖x‖
  let ν := SchauderSphereMeasure.probabilitySphere E
  have hxlt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hδ : 0 < δ := sub_pos.mpr hxlt
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd2 : 2 ≤ d := by dsimp [d]; linarith
  have hhalf : δ ≤ 1 / 2 := hxnear.trans (one_div_le_one_div_of_le (by norm_num) hd2)
  have hxn : 0 < ‖x‖ := by dsimp [δ] at hhalf; linarith
  let ξ : sphere (0 : E) 1 := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxn),
      inv_mul_cancel₀ hxn.ne']⟩
  have hxξ : (1 - δ) • (ξ : E) = x := by
    change (1 - (1 - ‖x‖)) • (‖x‖⁻¹ • x) = x
    rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
  have hdV : (Module.finrank ℝ E : ℝ) = d := by dsimp [d]; exact_mod_cast hd
  obtain ⟨q, hq, hqL, hq3, hApprox⟩ :=
    SchauderHarmonicJet.exists_harmonic_quadratic hv hA hα₀ hHolder
      (mem_sphere_zero_iff_norm.mp ξ.2)
  let u := h - q
  let w := v - q
  have hq2 : ContDiff ℝ 2 q := hq.of_le (by decide)
  have hu : ContDiff ℝ 2 u := hh.sub hq2
  have hw : ContDiff ℝ 2 w := hv.sub hq2
  have huL (y : E) (hy : y ∈ ball 0 1) : Δ u y = 0 := by
    change Δ (h - q) y = 0
    rw [hh.contDiffAt.laplacian_sub hq2.contDiffAt, hH y hy, hqL, sub_zero]
  have hUW (ζ : sphere (0 : E) 1) : u ζ = w ζ := by
    change h ζ - q ζ = v ζ - q ζ
    rw [hT ζ.2]
  have hwA (ζ : sphere (0 : E) 1) : ‖w ζ‖ ≤ A * dist ζ ξ ^ (2 + α) := by
    change ‖v ζ - q ζ‖ ≤ A * dist (ζ : E) (ξ : E) ^ (2 + α)
    rw [dist_eq_norm]
    exact hApprox ζ (mem_sphere_zero_iff_norm.mp ζ.2)
  let P (y : E) := ∫ ζ : sphere (0 : E) 1,
    w ζ * ((1 - ‖y‖ ^ 2) * ‖y - (ζ : E)‖ ^ (-d)) ∂ν
  have hUP : u =ᶠ[𝓝 x] P := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [SchauderPoissonBoundary.poisson_representation hu.continuous.continuousOn hu.contDiffOn huL hy]
    apply integral_congr_ae
    exact .of_forall fun ζ => by
      simp only [hUW, SchauderPoissonBoundary.kernel, hdV, mul_comm]
  have hh3 := harmonic_contDiffAt hh hH hx 3
  have hder : iteratedFDeriv ℝ 3 u x = iteratedFDeriv ℝ 3 h x := by
    change iteratedFDeriv ℝ 3 (h - q) x = _
    rw [iteratedFDeriv_sub_apply hh3 hq.contDiffAt, hq3, sub_zero]
  have hP := SchauderPoissonEstimate.poisson_residual_third_deriv_le (ν := ν)
    hw.continuous.continuousOn (show 0 ≤ d by linarith) hA hα₀.le ξ hwA hx
  have hsing := SchauderNearBoundary.probability_sphere_singularity_integral_le
    hn hd ξ hα₀.le hα₁ hδ hxnear
  rw [hxξ] at hsing
  change ‖iteratedFDeriv ℝ 3 h x‖ ≤ _
  rw [← hder, (hUP.iteratedFDeriv ℝ 3).eq_of_nhds]
  exact hP.trans (mul_le_mul_of_nonneg_left hsing (by positivity))

/-- A single polynomial constant for the interior and boundary-layer estimates. -/
noncomputable def derivativeConstant (α : ℝ) : ℝ :=
  111132 + 274400 * Real.exp 2 / (1 - α)

theorem derivativeConstant_pos {α : ℝ} (hα : α < 1) :
    0 < derivativeConstant α := by
  unfold derivativeConstant
  exact add_pos_of_pos_of_nonneg (by norm_num)
    (div_nonneg (by positivity) (sub_nonneg.mpr hα.le))

/-- Join the third-derivative bounds from the deep interior and the thin
boundary layer with a uniform sixth-power dimension dependence. -/
theorem harmonic_third_deriv_weighted {n : ℕ} (hn : 1 ≤ n)
    (hd : Module.finrank ℝ E = n + 1)
    {v h : E → ℝ} (hv : ContDiff ℝ 2 v) (hh : ContDiff ℝ 2 h)
    (hH : ∀ y ∈ ball (0 : E) 1, Δ h y = 0) (hT : EqOn h v (sphere 0 1))
    {A α : ℝ} (hA : 0 ≤ A) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hHolder : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      x ≠ y → ‖iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 v y‖ ≤ A * dist x y ^ α)
    (hDeep : ∀ x ∈ ball (0 : E) 1, 1 / ((n : ℝ) + 1) ≤ 1 - ‖x‖ →
      ‖iteratedFDeriv ℝ 3 h x‖ ≤ 111132 * ((n : ℝ) + 1) ^ 6 * A)
    {x : E} (hx : x ∈ ball 0 1) :
    ‖iteratedFDeriv ℝ 3 h x‖ ≤
      (derivativeConstant α * ((n : ℝ) + 1) ^ 6 * A) * (1 - ‖x‖) ^ (α - 1) := by
  let d := (n : ℝ) + 1
  let δ := 1 - ‖x‖
  let K := 274400 * Real.exp 2 / (1 - α)
  have hd1 : 1 ≤ d := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hd₀ : 0 ≤ d := zero_le_one.trans hd1
  have hb : 0 < 1 - α := sub_pos.mpr hα₁
  have hδ : 0 < δ := sub_pos.mpr (mem_ball_zero_iff.mp hx)
  have hδ₁ : δ ≤ 1 := sub_le_self _ (norm_nonneg x)
  have hγ : 0 ≤ δ ^ (α - 1) := Real.rpow_nonneg hδ.le _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  change ‖iteratedFDeriv ℝ 3 h x‖ ≤ ((111132 + K) * d ^ 6 * A) * δ ^ (α - 1)
  by_cases hthin : δ ≤ 1 / d
  · have hbare := harmonic_near_third_deriv_le hn hd hv hh hH hT hA hα₀ hα₁ hHolder hx hthin
    have hd_plus : (d + 6) ^ 3 ≤ 343 * d ^ 3 := by
      calc
        _ ≤ (7 * d) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = _ := by ring
    have hfirst : 200 * (d + 6) ^ 3 * A ≤ 68600 * d ^ 3 * A := by
      calc
        _ ≤ 200 * (343 * d ^ 3) * A := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd_plus (by norm_num)) hA
        _ = _ := by ring
    have hsecond : Real.exp 2 * (4 * d * ((d - α) / (1 - α))) ≤
        (4 * Real.exp 2 / (1 - α)) * d ^ 2 := by
      calc
        _ ≤ Real.exp 2 * (4 * d * (d / (1 - α))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) hb.le)
              (by positivity)) (by positivity)
        _ = _ := by ring
    have hcoeff : (200 * (d + 6) ^ 3 * A) * (Real.exp 2 * (4 * d * ((d - α) / (1 - α)))) ≤
        (111132 + K) * d ^ 6 * A := by
      calc
        _ ≤ (68600 * d ^ 3 * A) * ((4 * Real.exp 2 / (1 - α)) * d ^ 2) :=
          mul_le_mul hfirst hsecond (by
            have hda : 0 ≤ d - α := by linarith
            positivity) (by positivity)
        _ = K * d ^ 5 * A := by dsimp [K]; ring
        _ ≤ K * d ^ 6 * A := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd1 (by decide)) hK) hA
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith : K ≤ 111132 + K) (by positivity)) hA
    exact hbare.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoeff hγ)
  · have hbare := hDeep x hx (le_of_lt (lt_of_not_ge hthin))
    have hγ₁ : 1 ≤ δ ^ (α - 1) := by
      simpa only [Real.one_rpow] using
        (Real.rpow_le_rpow_of_nonpos hδ hδ₁ (sub_nonpos.mpr hα₁.le))
    calc
      _ ≤ 111132 * d ^ 6 * A := hbare
      _ ≤ (111132 + K) * d ^ 6 * A := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) (by positivity)) hA
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hγ₁
end SchauderHarmonicEstimate

end

section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Topology

namespace SchauderHarmonicInterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [ProperSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

private theorem harmonic_eqOn_integral {h : E → ℝ}
    (hhC : ContinuousOn h (closedBall 0 1)) (hh : ContDiffOn ℝ 2 h (ball 0 1))
    (hhH : ∀ z ∈ ball (0 : E) 1, Δ h z = 0) :
    EqOn h (fun y : E => ∫ ζ : sphere (0 : E) 1,
      h ζ * ((1 - ‖y‖ ^ 2) * ‖y - (ζ : E)‖ ^ (-(Module.finrank ℝ E : ℝ)))
      ∂SchauderSphereMeasure.probabilitySphere E) (ball 0 1) := by
  intro y hy
  rw [SchauderPoissonBoundary.poisson_representation hhC hh hhH hy]
  apply integral_congr_ae
  exact ae_of_all _ fun ζ => mul_comm _ _

/-- A harmonic function with continuous data on the closed ball is smooth
inside, as follows directly from its Poisson representation. -/
theorem harmonic_contDiffOn {h : E → ℝ} (hhC : ContinuousOn h (closedBall 0 1))
    (hh : ContDiffOn ℝ 2 h (ball 0 1)) (hhH : ∀ z ∈ ball (0 : E) 1, Δ h z = 0) (n : ℕ) :
    ContDiffOn ℝ n h (ball 0 1) := by
  have hD := (SchauderIntegralDeriv.poisson_integral_derivatives
    (ν := SchauderSphereMeasure.probabilitySphere E) (hhC.mono sphere_subset_closedBall)
    (Module.finrank ℝ E : ℝ) n).1
  exact hD.congr (harmonic_eqOn_integral hhC hh hhH)

/-- The derivative through order three at depth at least `1/d` is at most
`111132*d^6` times the supremum of the boundary data. -/
theorem harmonic_deep_deriv_le {h : E → ℝ} (hhC : ContinuousOn h (closedBall 0 1))
    (hh : ContDiffOn ℝ 2 h (ball 0 1)) (hhH : ∀ z ∈ ball (0 : E) 1, Δ h z = 0)
    {A : ℝ} (hA : 0 ≤ A) (hhA : ∀ ζ ∈ sphere (0 : E) 1, ‖h ζ‖ ≤ A)
    (n : ℕ) (hn : n ≤ 3) {x : E} (hx : x ∈ ball 0 1)
    (hdeep : 1 / (Module.finrank ℝ E : ℝ) ≤ 1 - ‖x‖) :
    ‖iteratedFDeriv ℝ n h x‖ ≤ 111132 * (Module.finrank ℝ E : ℝ) ^ 6 * A := by
  let d := (Module.finrank ℝ E : ℝ)
  let δ := 1 - ‖x‖
  let ν := SchauderSphereMeasure.probabilitySphere E
  let K (y : E) (ζ : sphere (0 : E) 1) := (1 - ‖y‖ ^ 2) * ‖y - (ζ : E)‖ ^ (-d)
  have hd : 1 ≤ d := by
    dsimp [d]
    exact_mod_cast (Nat.succ_le_of_lt (Module.finrank_pos : 0 < Module.finrank ℝ E))
  have hδ : 0 < δ := sub_pos.mpr (mem_ball_zero_iff.mp hx)
  have hδi : δ⁻¹ ≤ d := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hδ).2
    have h := (div_le_iff₀ (zero_lt_one.trans_le hd)).mp hdeep
    simpa only [mul_comm] using h
  have hP : h =ᶠ[𝓝 x] (fun y : E => ∫ ζ, h ζ * K y ζ ∂ν) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact harmonic_eqOn_integral hhC hh hhH hy
  have hMass : (∫ ζ, K x ζ ∂ν) = 1 := SchauderPoissonBoundary.poisson_mass_one hx
  have hDeriv := SchauderPoissonEstimate.poisson_integral_deriv_le (ν := ν)
    (hhC.mono sphere_subset_closedBall) (zero_le_one.trans hd) hA (fun ζ => hhA ζ ζ.2) n hn hx
  change ‖iteratedFDeriv ℝ n (fun y : E => ∫ ζ, h ζ * K y ζ ∂ν) x‖ ≤
      324 * (d + 6) ^ 3 * δ⁻¹ ^ n * (A * ∫ ζ, K x ζ ∂ν) at hDeriv
  rw [hMass, mul_one] at hDeriv
  rw [(hP.iteratedFDeriv ℝ n).eq_of_nhds]
  change ‖iteratedFDeriv ℝ n (fun y : E => ∫ ζ, h ζ * K y ζ ∂ν) x‖ ≤ 111132 * d ^ 6 * A
  have hPow : δ⁻¹ ^ n ≤ d ^ 3 :=
    (pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hδi n).trans (pow_le_pow_right₀ hd hn)
  have hDim : (d + 6) ^ 3 ≤ 343 * d ^ 3 := calc
    _ ≤ (7 * d) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
    _ = _ := by ring
  calc
    _ ≤ 324 * (d + 6) ^ 3 * δ⁻¹ ^ n * A := hDeriv
    _ ≤ 324 * (343 * d ^ 3) * d ^ 3 * A := by gcongr
    _ = _ := by ring

/-- All center values through order two obey the same bound, since the center
lies at depth one. -/
theorem harmonic_center_deriv_le {h : E → ℝ} (hhC : ContinuousOn h (closedBall 0 1))
    (hh : ContDiffOn ℝ 2 h (ball 0 1)) (hhH : ∀ z ∈ ball (0 : E) 1, Δ h z = 0)
    {A : ℝ} (hA : 0 ≤ A) (hhA : ∀ ζ ∈ sphere (0 : E) 1, ‖h ζ‖ ≤ A)
    (n : ℕ) (hn : n ≤ 2) :
    ‖iteratedFDeriv ℝ n h 0‖ ≤ 111132 * (Module.finrank ℝ E : ℝ) ^ 6 * A := by
  apply harmonic_deep_deriv_le hhC hh hhH hA hhA n (hn.trans (by decide)) (mem_ball_self zero_lt_one)
  have hd : (1 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (Module.finrank_pos : 0 < Module.finrank ℝ E))
  simp only [norm_zero, sub_zero]
  exact div_le_one_of_le₀ hd (zero_le_one.trans hd)

end SchauderHarmonicInterior

end

section

open Set

namespace SchauderBoundary

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem radial_holder {g : E → F} {M α q : ℝ}
    (hM : 0 ≤ M) (hα : 0 < α) (hα' : α < 1)
    (hcont : ContinuousOn g (Metric.closedBall 0 1))
    (hdiff : ∀ z : E, ‖z‖ < 1 → DifferentiableAt ℝ g z)
    (hbound : ∀ z : E, ‖z‖ < 1 → ‖fderiv ℝ g z‖ ≤ M * (1 - ‖z‖) ^ (α - 1))
    {x : E} (hx : ‖x‖ ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    ‖g x - g ((1 - q) • x)‖ ≤ M / α * q ^ α := by
  let p (s : ℝ) := (1 - q + s) • x
  let f (s : ℝ) := g (p s) - g (p 0)
  let B (s : ℝ) := M / α * (q ^ α - (q - s) ^ α)
  have hcoeff (s : ℝ) (hs : s ∈ Icc 0 q) : 0 ≤ 1 - q + s := by linarith [hs.1]
  have hnorm (s : ℝ) (hs : s ∈ Icc 0 q) : ‖p s‖ ≤ 1 - q + s := by
    change ‖(1 - q + s) • x‖ ≤ 1 - q + s
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hcoeff s hs)]
    exact mul_le_of_le_one_right (hcoeff s hs) hx
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hf : ContinuousOn f (Icc 0 q) := by
    apply (hcont.comp hp.continuousOn ?_).sub continuousOn_const
    intro s hs
    exact mem_closedBall_zero_iff.mpr ((hnorm s hs).trans (by linarith [hs.2]))
  have hB : Continuous B := by
    dsimp [B]
    exact continuous_const.mul (continuous_const.sub
      ((continuous_const.sub continuous_id).rpow_const fun _ => Or.inr hα.le))
  have hinner (s : ℝ) (hs : s ∈ Ico 0 q) : ‖p s‖ < 1 :=
    (hnorm s ⟨hs.1, hs.2.le⟩).trans_lt (by linarith [hs.2])
  have had (s : ℝ) : HasDerivAt p x s := by
    have hs := ((hasDerivAt_const s (1 - q)).add (hasDerivAt_id s)).smul_const x
    simpa [p] using hs
  have hf' (s : ℝ) (hs : s ∈ Ico 0 q) :
      HasDerivWithinAt f (fderiv ℝ g (p s) x) (Ici s) s := by
    exact (((hdiff (p s) (hinner s hs)).hasFDerivAt.comp_hasDerivAt s (had s)).sub_const
      (g (p 0))).hasDerivWithinAt
  have hb' (s : ℝ) (hs : s ∈ Ico 0 q) :
      HasDerivWithinAt B (M * (q - s) ^ (α - 1)) (Ici s) s := by
    have hqs : 0 < q - s := sub_pos.mpr hs.2
    have h := ((hasDerivAt_const s q).sub (hasDerivAt_id s)).rpow_const
      (p := α) (Or.inl hqs.ne')
    have h' := ((hasDerivAt_const s (q ^ α)).sub h).const_mul (M / α)
    have heq : M / α * (0 - (0 - 1) * α * (q - s) ^ (α - 1)) =
        M * (q - s) ^ (α - 1) := by
      calc
        _ = (M / α * α) * (q - s) ^ (α - 1) := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hα.ne']
    rw [← heq]
    exact h'.hasDerivWithinAt
  have hbnd (s : ℝ) (hs : s ∈ Ico 0 q) :
      ‖fderiv ℝ g (p s) x‖ ≤ M * (q - s) ^ (α - 1) := by
    calc
      ‖fderiv ℝ g (p s) x‖ ≤ ‖fderiv ℝ g (p s)‖ * ‖x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖fderiv ℝ g (p s)‖ := mul_le_of_le_one_right (norm_nonneg _) hx
      _ ≤ M * (1 - ‖p s‖) ^ (α - 1) := hbound (p s) (hinner s hs)
      _ ≤ M * (q - s) ^ (α - 1) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hs.2)
          (by linarith [hnorm s ⟨hs.1, hs.2.le⟩]) (by linarith)) hM
  have h0 : ‖f 0‖ ≤ B 0 := by simp [f, B]
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary' hf hf' h0
    hB.continuousOn hb' hbnd ⟨hq, le_rfl⟩
  simpa [f, p, B, show 1 - q + q = 1 from sub_add_cancel 1 q,
    Real.zero_rpow hα.ne'] using h

/-- A power singularity of order less than one in the derivative at the boundary
gives the same Hölder exponent on the closed unit ball. -/
theorem holder_of_boundary_fderiv {g : E → F} {M α : ℝ}
    (hM : 0 ≤ M) (hα : 0 < α) (hα' : α < 1)
    (hcont : ContinuousOn g (Metric.closedBall 0 1))
    (hdiff : ∀ z : E, ‖z‖ < 1 → DifferentiableAt ℝ g z)
    (hbound : ∀ z : E, ‖z‖ < 1 → ‖fderiv ℝ g z‖ ≤ M * (1 - ‖z‖) ^ (α - 1))
    {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖g x - g y‖ ≤ (2 * (M / α) + M) * (dist x y) ^ α := by
  let q := dist x y
  by_cases hxy : x = y
  · simp [hxy, Real.zero_rpow hα.ne']
  have hq : 0 < q := dist_pos.mpr hxy
  have hrad {z : E} {r : ℝ} (hz : ‖z‖ ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :=
    radial_holder hM hα hα' hcont hdiff hbound hz hr hr'
  have hMa : 0 ≤ M / α := div_nonneg hM hα.le
  by_cases hq' : q ≤ 1
  · let x' := (1 - q) • x
    let y' := (1 - q) • y
    let A : Set E := Metric.closedBall 0 (1 - q)
    have hmem {z : E} (hz : ‖z‖ ≤ 1) : (1 - q) • z ∈ A := by
      change (1 - q) • z ∈ Metric.closedBall 0 (1 - q)
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hq')]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hq') hz
    have hdepth (z : E) (hz : z ∈ A) : q ≤ 1 - ‖z‖ := by
      have hz' : ‖z‖ ≤ 1 - q := mem_closedBall_zero_iff.mp hz
      linarith
    have hlt (z : E) (hz : z ∈ A) : ‖z‖ < 1 := by linarith [hdepth z hz]
    have hmid := (convex_closedBall (0 : E) (1 - q)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hdiff z (hlt z hz)) (C := M * q ^ (α - 1)) (fun z hz =>
        (hbound z (hlt z hz)).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hq (hdepth z hz) (by linarith)) hM))
      (hmem hy) (hmem hx)
    have hdist : ‖x' - y'‖ ≤ q := by
      change ‖(1 - q) • x - (1 - q) • y‖ ≤ q
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq')]
      change (1 - q) * ‖x - y‖ ≤ dist x y
      rw [dist_eq_norm]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have hmid' : ‖g x' - g y'‖ ≤ M * q ^ α := by
      refine hmid.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq ?_)
      rw [mul_assoc, ← Real.rpow_add_one hq.ne', sub_add_cancel]
    have hleft := hrad hx hq.le hq'
    have hright := hrad hy hq.le hq'
    calc
      ‖g x - g y‖ ≤ ‖g x - g x'‖ + ‖g x' - g y'‖ + ‖g y' - g y‖ := by
        calc
          ‖g x - g y‖ ≤ ‖g x - g y'‖ + ‖g y' - g y‖ := norm_sub_le_norm_sub_add_norm_sub ..
          _ ≤ _ := add_le_add_left (norm_sub_le_norm_sub_add_norm_sub ..) _
      _ ≤ _ := by rw [norm_sub_rev (g y')]; linarith
  · have hrleft : ‖g x - g 0‖ ≤ M / α := by simpa using hrad hx zero_le_one le_rfl
    have hrright : ‖g y - g 0‖ ≤ M / α := by simpa using hrad hy zero_le_one le_rfl
    have hpow : 1 ≤ q ^ α := Real.one_le_rpow (le_of_not_ge hq') hα.le
    calc
      ‖g x - g y‖ ≤ ‖g x - g 0‖ + ‖g 0 - g y‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ 2 * (M / α) + M := by rw [norm_sub_rev (g 0)]; linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpow

/-- A weighted third-derivative estimate and the first three center values bound
the full second-order Hölder data of a smooth function on the ball. -/
theorem second_order_data_of_boundary_third_deriv {g : E → F} {M α : ℝ}
    (hM : 0 ≤ M) (hα : 0 < α) (hα' : α < 1)
    (h2 : ContDiff ℝ 2 g) (h3 : ∀ z : E, ‖z‖ < 1 → ContDiffAt ℝ 3 g z)
    (hcenter : ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n g 0‖ ≤ M)
    (hbound : ∀ z : E, ‖z‖ < 1 → ‖iteratedFDeriv ℝ 3 g z‖ ≤
      M * (1 - ‖z‖) ^ (α - 1)) :
    let C := 4 * M + 2 * (M / α)
    (∀ n : ℕ, n ≤ 2 → ∀ x : E, ‖x‖ ≤ 1 → ‖iteratedFDeriv ℝ n g x‖ ≤ C) ∧
    (∀ x y : E, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ ≤
      C * (dist x y) ^ α) := by
  let B : Set E := Metric.closedBall 0 1
  let K := 2 * (M / α) + M
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hh (x y : E) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
      ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g y‖ ≤ K * (dist x y) ^ α := by
    apply holder_of_boundary_fderiv hM hα hα'
      (h2.continuous_iteratedFDeriv (by decide)).continuousOn
      (fun z hz => (h3 z hz).differentiableAt_iteratedFDeriv (by decide)) _ hx hy
    intro z hz
    rw [norm_fderiv_iteratedFDeriv]
    exact hbound z hz
  have htop (x : E) (hx : ‖x‖ ≤ 1) : ‖iteratedFDeriv ℝ 2 g x‖ ≤ M + K := by
    have hdist : (dist x 0) ^ α ≤ 1 := Real.rpow_le_one (dist_nonneg) (by simpa using hx) hα.le
    calc
      ‖iteratedFDeriv ℝ 2 g x‖ ≤ ‖iteratedFDeriv ℝ 2 g x - iteratedFDeriv ℝ 2 g 0‖ +
          ‖iteratedFDeriv ℝ 2 g 0‖ := norm_le_norm_sub_add _ _
      _ ≤ K * (dist x 0) ^ α + M := add_le_add (hh x 0 hx (by simp)) (hcenter 2 le_rfl)
      _ ≤ M + K := by linarith [mul_le_of_le_one_right hK hdist]
  have hdescend (n : ℕ) (hn : n < 2) {L : ℝ} (hL : 0 ≤ L)
      (hs : ∀ x : E, ‖x‖ ≤ 1 → ‖iteratedFDeriv ℝ (n + 1) g x‖ ≤ L)
      (x : E) (hx : ‖x‖ ≤ 1) : ‖iteratedFDeriv ℝ n g x‖ ≤ M + L := by
    have h0 : (0 : E) ∈ B := mem_closedBall_zero_iff.mpr (by simp)
    have hx' : x ∈ B := mem_closedBall_zero_iff.mpr hx
    have hseg := (convex_closedBall (0 : E) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => h2.contDiffAt.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr hn))
      (C := L) (fun z hz => by rw [norm_fderiv_iteratedFDeriv]; exact hs z (mem_closedBall_zero_iff.mp hz))
      h0 hx'
    calc
      ‖iteratedFDeriv ℝ n g x‖ ≤ ‖iteratedFDeriv ℝ n g x - iteratedFDeriv ℝ n g 0‖ +
          ‖iteratedFDeriv ℝ n g 0‖ := norm_le_norm_sub_add _ _
      _ ≤ L * ‖x - 0‖ + M := add_le_add hseg (hcenter n hn.le)
      _ ≤ M + L := by simpa [add_comm] using add_le_add_right (mul_le_of_le_one_right hL hx) M
  have hmid := hdescend 1 (by decide) (add_nonneg hM hK) htop
  have hbottom := hdescend 0 (by decide) (add_nonneg hM (add_nonneg hM hK)) hmid
  refine ⟨?_, fun x y hx hy => (hh x y hx hy).trans ?_⟩
  · intro n hn x hx
    interval_cases n
    · have hs := hbottom x hx
      dsimp [K] at hs
      linarith
    · have hs := hmid x hx
      dsimp [K] at hs
      linarith
    · have hs := htop x hx
      dsimp [K] at hs
      linarith
  · apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg dist_nonneg α)
    dsimp [K]
    linarith

end SchauderBoundary

end

section

open InnerProductSpace Laplacian Metric Set

namespace SchauderOneDimensional

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a one-dimensional ball the harmonic correction is affine. Boundary
values bound both the affine function and its first derivative, and its
ambient Hessian is zero up to the boundary. -/
theorem harmonic_data_one_dimensional (hd : Module.finrank ℝ E = 1)
    {h : E → ℝ} (hh : ContDiff ℝ 2 h) {A : ℝ} (hA : 0 ≤ A)
    (hBoundary : ∀ x ∈ sphere (0 : E) 1, ‖h x‖ ≤ A)
    (hHarmonic : ∀ x ∈ ball (0 : E) 1, Δ h x = 0) :
    ∀ x ∈ closedBall (0 : E) 1, ‖h x‖ ≤ 2 * A ∧ ‖fderiv ℝ h x‖ ≤ A ∧
      iteratedFDeriv ℝ 2 h x = 0 := by
  let T := closedBall (0 : E) 1
  let B := (stdOrthonormalBasis ℝ E).reindex (finCongr hd)
  let e := B 0
  let L := fderiv ℝ h 0
  have he : ‖e‖ = 1 := B.norm_eq_one 0
  have hrepr (y : E) : y = B.repr y 0 • e := by
    simpa only [e, Fin.sum_univ_one] using (B.sum_repr y).symm
  have hD2open : EqOn (iteratedFDeriv ℝ 2 h) (fun _ : E => 0) (ball 0 1) := by
    intro z hz
    have htrace := congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis h B) z
    rw [hHarmonic z hz] at htrace
    have hee : iteratedFDeriv ℝ 2 h z ![e, e] = 0 := by
      simpa [Fin.sum_univ_one, e] using htrace.symm
    ext m : 1
    let c (i : Fin 2) := B.repr (m i) 0
    have hm : m = fun i => c i • e := funext (fun i => hrepr (m i))
    have hvec : (fun _ : Fin 2 => e) = ![e, e] := by funext i; fin_cases i <;> rfl
    rw [hm, ContinuousMultilinearMap.map_smul_univ, hvec, hee, smul_zero]
    rfl
  have hD2 : EqOn (iteratedFDeriv ℝ 2 h) (fun _ : E => 0) T := by
    have hcl := hD2open.closure (hh.continuous_iteratedFDeriv (by decide : (2 : ℕ) ≤ (2 : WithTop ℕ∞)))
      continuous_const
    simpa [T, closure_ball (0 : E) (by norm_num : (1 : ℝ) ≠ 0)] using hcl
  have h0 : (0 : E) ∈ T := mem_closedBall_zero_iff.mpr (by simp)
  have hT : Convex ℝ T := convex_closedBall 0 1
  have hdiff₁ : Differentiable ℝ h := hh.differentiable (by decide)
  have hdiff₂ : Differentiable ℝ (fderiv ℝ h) := (hh.fderiv_right (m := 1) (by decide)).differentiable one_ne_zero
  have hL (x : E) (hx : x ∈ T) : fderiv ℝ h x = L := by
    have hbound (z : E) (hz : z ∈ T) : ‖fderiv ℝ (fderiv ℝ h) z‖ ≤ (0 : ℝ) := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, hD2 hz]
      exact norm_zero.le
    have hseg := hT.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff₂ z) hbound h0 hx
    have hzero : ‖fderiv ℝ h x - L‖ ≤ 0 := by simpa using hseg
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
  have hAffine (x : E) (hx : x ∈ T) : h x = h 0 + L x := by
    let f (y : E) := h y - L y
    have hdiff (z : E) : DifferentiableAt ℝ f z := (hdiff₁ z).sub L.differentiableAt
    have hbound (z : E) (hz : z ∈ T) : ‖fderiv ℝ f z‖ ≤ (0 : ℝ) := by
      change ‖fderiv ℝ (fun y : E => h y - L y) z‖ ≤ _
      rw [fderiv_fun_sub (hdiff₁ z) L.differentiableAt, ContinuousLinearMap.fderiv,
        hL z hz, sub_self, norm_zero]
    have hseg := hT.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff z) hbound h0 hx
    have hzero : ‖f x - f 0‖ ≤ 0 := by simpa using hseg
    have heq := sub_eq_zero.mp (norm_le_zero_iff.mp hzero)
    change h x - L x = h 0 - L 0 at heq
    rw [map_zero, sub_zero] at heq
    exact sub_eq_iff_eq_add.mp heq
  have hne : ‖-e‖ = 1 := by simpa only [norm_neg] using he
  have heT : e ∈ T := mem_closedBall_zero_iff.mpr he.le
  have hneT : -e ∈ T := mem_closedBall_zero_iff.mpr hne.le
  have hep := hAffine e heT
  have hen : h (-e) = h 0 - L e := by simpa [sub_eq_add_neg] using hAffine (-e) hneT
  have hBplus := hBoundary e (mem_sphere_zero_iff_norm.mpr he)
  have hBminus := hBoundary (-e) (mem_sphere_zero_iff_norm.mpr hne)
  have hAvg : h 0 = (h e + h (-e)) / 2 := by linarith
  have hSlope : L e = (h e - h (-e)) / 2 := by linarith
  have hBase : ‖h 0‖ ≤ A := by
    rw [hAvg, norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [norm_add_le (h e) (h (-e))]
  have hRate : ‖L e‖ ≤ A := by
    rw [hSlope, norm_div, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [norm_sub_le (h e) (h (-e))]
  have hLn : ‖L‖ ≤ A := by
    apply L.opNorm_le_bound hA
    intro y
    rw [hrepr y, map_smul, norm_smul, norm_smul, he, mul_one]
    exact (mul_le_mul_of_nonneg_left hRate (norm_nonneg _)).trans_eq (mul_comm _ _)
  intro x hx
  refine ⟨?_, ?_, hD2 hx⟩
  · rw [hAffine x hx]
    calc
      _ ≤ ‖h 0‖ + ‖L x‖ := norm_add_le _ _
      _ ≤ A + A := by
        apply add_le_add hBase
        exact (L.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hLn (norm_nonneg _)).trans
          (mul_le_of_le_one_right hA (mem_closedBall_zero_iff.mp hx)))
      _ = _ := by ring
  · exact (congrArg norm (hL x hx)).le.trans hLn

/-- The dimension-one branch in the pointwise form used by the harmonic
child of the Schauder estimate. -/
theorem harmonic_schauder_one_dimensional (hd : Module.finrank ℝ E = 1)
    {h : E → ℝ} (hh : ContDiff ℝ 2 h) {A : ℝ} (hA : 0 ≤ A) (α : ℝ)
    (hBoundary : ∀ x ∈ sphere (0 : E) 1, ‖h x‖ ≤ A)
    (hHarmonic : ∀ x ∈ ball (0 : E) 1, Δ h x = 0) :
    (∀ x ∈ closedBall (0 : E) 1, ‖h x‖ ≤ 2 * A ∧ ‖fderiv ℝ h x‖ ≤ 2 * A ∧
      ‖iteratedFDeriv ℝ 2 h x‖ ≤ 2 * A) ∧
    (∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1, x ≠ y →
      ‖iteratedFDeriv ℝ 2 h x - iteratedFDeriv ℝ 2 h y‖ ≤ (2 * A) * dist x y ^ α) := by
  have h := harmonic_data_one_dimensional hd hh hA hBoundary hHarmonic
  constructor
  · intro x hx
    obtain ⟨hx0, hx1, hx2⟩ := h x hx
    exact ⟨hx0, hx1.trans (by linarith), by rw [hx2, norm_zero]; positivity⟩
  · intro x hx y hy _
    rw [(h x hx).2.2, (h y hy).2.2, sub_self, norm_zero]
    positivity

end SchauderOneDimensional

end

section

open Set Metric Laplacian
open OMA.S_mo_396616

namespace SchauderH2

/-- Quantitative boundary estimate for the harmonic correction in MO 396616. -/
theorem harmonic_correction : OMA.R_mo_396616_R1.H2 := by
  intro α hα hα'
  let Cbase := (4 + 2 / α) * SchauderHarmonicEstimate.derivativeConstant α
  let C := max 2 Cbase
  have hC : 2 ≤ C := le_max_left _ _
  refine ⟨C, lt_of_lt_of_le (by norm_num) hC, ?_⟩
  intro d hd v h A hv hh hA hTrace hH B hnorm hHolder
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let _ : Nontrivial (Space d) := inferInstance
  have hfin : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have htrace (z : Space d) (hz : z ∈ sphere 0 1) : ‖h z‖ ≤ A := by
    rw [hTrace z hz]
    exact (hnorm z (sphere_subset_closedBall hz)).1
  by_cases h1 : d = 1
  · have hdata := SchauderOneDimensional.harmonic_schauder_one_dimensional
      (hfin.trans h1) hh hA α htrace hH
    have hscale : 2 * A ≤ C * (d : ℝ) ^ 6 * A := by
      rw [h1, Nat.cast_one, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_right hC hA
    refine ⟨fun z hz => ?_, fun x hx y hy hxy => ?_⟩
    · obtain ⟨h0, h1, h2⟩ := hdata.1 z hz
      exact ⟨h0.trans hscale, h1.trans hscale, h2.trans hscale⟩
    · exact (hdata.2 x hx y hy hxy).trans
        (mul_le_mul_of_nonneg_right hscale (Real.rpow_nonneg dist_nonneg _))
  let n := d - 1
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hnd : n + 1 = d := by dsimp [n]; omega
  have hncast : (n : ℝ) + 1 = (d : ℝ) := by exact_mod_cast hnd
  let M := SchauderHarmonicEstimate.derivativeConstant α * (d : ℝ) ^ 6 * A
  have hMinor : 111132 ≤ SchauderHarmonicEstimate.derivativeConstant α :=
    le_add_of_nonneg_right (div_nonneg (by positivity) (sub_nonneg.mpr hα'.le))
  have hM : 0 ≤ M := by
    dsimp [M]
    have := SchauderHarmonicEstimate.derivativeConstant_pos hα'
    positivity
  have hCenter (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k h 0‖ ≤ M := by
    have hb := SchauderHarmonicInterior.harmonic_center_deriv_le
      hh.continuous.continuousOn hh.contDiffOn hH hA htrace k hk
    rw [hfin] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMinor (by positivity)) hA)
  have hDeep (z : Space d) (hz : z ∈ ball 0 1) (hdepth : 1 / ((n : ℝ) + 1) ≤ 1 - ‖z‖) :
      ‖iteratedFDeriv ℝ 3 h z‖ ≤ 111132 * ((n : ℝ) + 1) ^ 6 * A := by
    have ht : 1 / (Module.finrank ℝ (Space d) : ℝ) ≤ 1 - ‖z‖ := by simpa only [hfin, hncast] using hdepth
    simpa only [hfin, hncast] using SchauderHarmonicInterior.harmonic_deep_deriv_le
      hh.continuous.continuousOn hh.contDiffOn hH hA htrace 3 (by decide) hz ht
  have hSmooth (z : Space d) (hz : ‖z‖ < 1) : ContDiffAt ℝ 3 h z := by
    have hs := SchauderHarmonicEstimate.harmonic_contDiffAt hh hH (mem_ball_zero_iff.mpr hz) 3
    norm_num only [Nat.cast_ofNat] at hs
    exact hs
  have hWeighted (z : Space d) (hz : ‖z‖ < 1) :
      ‖iteratedFDeriv ℝ 3 h z‖ ≤ M * (1 - ‖z‖) ^ (α - 1) := by
    simpa only [M, hncast] using SchauderHarmonicEstimate.harmonic_third_deriv_weighted
      hn (hfin.trans hnd.symm) hv hh hH hTrace hA hα hα' hHolder hDeep
      (mem_ball_zero_iff.mpr hz)
  have hData := SchauderBoundary.second_order_data_of_boundary_third_deriv
    hM hα hα' hh hSmooth hCenter hWeighted
  have hScale : 4 * M + 2 * (M / α) ≤ C * (d : ℝ) ^ 6 * A := by
    calc
      _ = Cbase * (d : ℝ) ^ 6 * A := by dsimp [M, Cbase]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hA
  refine ⟨fun z hz => ?_, fun x hx y hy _ => ?_⟩
  · have hz' := mem_closedBall_zero_iff.mp hz
    have h0 := (hData.1 0 (by decide) z hz').trans hScale
    have h1 := (hData.1 1 (by decide) z hz').trans hScale
    exact ⟨by simpa only [norm_iteratedFDeriv_zero] using h0,
      by simpa only [norm_iteratedFDeriv_one] using h1,
      (hData.1 2 (by decide) z hz').trans hScale⟩
  · exact (hData.2 x y (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy)).trans
      (mul_le_mul_of_nonneg_right hScale (Real.rpow_nonneg dist_nonneg _))

end SchauderH2

end

section

open InnerProductSpace Laplacian MeasureTheory Set
open scoped Interval RealInnerProductSpace Topology

namespace SchauderNewtonKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unnormalized regularized Newtonian kernel, using one primitive in
the squared radius so the logarithmic two-dimensional case needs no branch. -/
noncomputable def softenedKernel (d ε : ℝ) (z : E) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (16 : ℝ)..(ε ^ 2 + ‖z‖ ^ 2), t ^ (-d / 2)

/-- The power primitive is differentiable at each positive upper endpoint. -/
theorem primitive_power_deriv (p : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun b : ℝ => ∫ t in (16 : ℝ)..b, t ^ p) (s ^ p) s := by
  apply intervalIntegral.integral_hasDerivAt_right
  · apply intervalIntegral.intervalIntegrable_rpow
    right
    change (0 : ℝ) ∉ Icc (min 16 s) (max 16 s)
    exact fun h => (lt_min (by norm_num) hs).not_ge h.1
  · exact ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun t ht => Real.continuousAt_rpow_const t p (Or.inl (mem_Ioi.mp ht).ne')) s hs
  · exact Real.continuousAt_rpow_const _ _ (Or.inl hs.ne')

private theorem radius_sq_hasFDerivAt (ε : ℝ) (x : E) :
    HasFDerivAt (fun z : E => ε ^ 2 + ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add (ε ^ 2)
  simpa only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] using h

/-- The gradient of the softened Newtonian kernel. -/
theorem softenedKernel_fderiv (d : ℝ) {ε : ℝ} (hε : 0 < ε) (x : E) :
    fderiv ℝ (softenedKernel d ε) x =
      (ε ^ 2 + ‖x‖ ^ 2) ^ (-d / 2) • innerSL ℝ x := by
  have hs : 0 < ε ^ 2 + ‖x‖ ^ 2 := by positivity
  have hP := (primitive_power_deriv (-d / 2) hs).const_mul (1 / 2 : ℝ)
  have h := hP.comp_hasFDerivAt x (radius_sq_hasFDerivAt ε x)
  have h' : HasFDerivAt (softenedKernel d ε)
      (((1 / 2 : ℝ) * (ε ^ 2 + ‖x‖ ^ 2) ^ (-d / 2)) • ((2 : ℝ) • innerSL ℝ x)) x := h
  rw [smul_smul, show (1 / 2 : ℝ) * (ε ^ 2 + ‖x‖ ^ 2) ^ (-d / 2) * 2 =
    (ε ^ 2 + ‖x‖ ^ 2) ^ (-d / 2) by ring] at h'
  exact h'.fderiv

/-- Positive softening makes the whole-space kernel globally smooth. -/
theorem softenedKernel_contDiff (d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (softenedKernel d ε : E → ℝ) := by
  have hP (x : E) : DifferentiableAt ℝ (softenedKernel d ε) x := by
    have hs : 0 < ε ^ 2 + ‖x‖ ^ 2 := by positivity
    have h := ((primitive_power_deriv (-d / 2) hs).const_mul (1 / 2 : ℝ)).comp_hasFDerivAt x
      (radius_sq_hasFDerivAt ε x)
    exact h.differentiableAt
  apply contDiff_infty_iff_fderiv.2
  refine ⟨hP, ?_⟩
  have hgrad : fderiv ℝ (softenedKernel d ε : E → ℝ) =
      fun z => (ε ^ 2 + ‖z‖ ^ 2) ^ (-d / 2) • innerSL ℝ z :=
    funext (softenedKernel_fderiv d hε)
  rw [hgrad]
  have hS : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z : E => ε ^ 2 + ‖z‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  exact (hS.rpow_const_of_ne (p := -d / 2) fun z => (show 0 < ε ^ 2 + ‖z‖ ^ 2 by positivity).ne').smul
    (innerSL ℝ).contDiff

/-- The gradient norm, with the radial prefactor left explicit. -/
theorem softenedKernel_fderiv_norm (d : ℝ) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖fderiv ℝ (softenedKernel d ε) x‖ =
      (ε ^ 2 + ‖x‖ ^ 2) ^ (-d / 2) * ‖x‖ := by
  rw [softenedKernel_fderiv d hε, norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity)]

/-- Hessian evaluated on an arbitrary pair of directions. -/
theorem softenedKernel_hessian_apply (d : ℝ) {ε : ℝ} (hε : 0 < ε) (x u v : E) :
    iteratedFDeriv ℝ 2 (softenedKernel d ε) x ![u, v] =
      (ε ^ 2 + ‖x‖ ^ 2) ^ (-d / 2) * ⟪u, v⟫_ℝ -
        d * (ε ^ 2 + ‖x‖ ^ 2) ^ (-d / 2 - 1) * ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ := by
  let s (z : E) := ε ^ 2 + ‖z‖ ^ 2
  let p := -d / 2
  have hs : 0 < s x := by dsimp [s]; positivity
  have hG : fderiv ℝ (softenedKernel d ε) = fun z : E => s z ^ p • innerSL ℝ z := by
    funext z
    exact softenedKernel_fderiv d hε z
  have h₁ : HasFDerivAt s ((2 : ℝ) • innerSL ℝ x) x := radius_sq_hasFDerivAt ε x
  have h := (h₁.rpow_const (p := p) (Or.inl hs.ne')).fun_smul
    ((innerSL ℝ (E := E)).hasFDerivAt (x := x))
  rw [iteratedFDeriv_two_apply, hG, h.fderiv]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    smul_eq_mul]
  change s x ^ p * ⟪u, v⟫_ℝ + (p * s x ^ (p - 1) * (2 * ⟪x, u⟫_ℝ)) * ⟪x, v⟫_ℝ =
    s x ^ p * ⟪u, v⟫_ℝ - d * s x ^ (p - 1) * ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ
  have hp : 2 * p = -d := by dsimp [p]; ring
  linear_combination (s x ^ (p - 1) * ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ) * hp

private theorem power_shift {s : ℝ} (hs : 0 < s) (p : ℝ) : s ^ p = s ^ (p - 1) * s := by
  rw [← Real.rpow_add_one hs.ne', sub_add_cancel]

/-- The Laplacian is the positive radial approximate identity before
normalization by the area of the sphere. -/
theorem softenedKernel_laplacian [FiniteDimensional ℝ E] {ε : ℝ} (hε : 0 < ε) (x : E) :
    Δ (softenedKernel (Module.finrank ℝ E : ℝ) ε : E → ℝ) x =
      (Module.finrank ℝ E : ℝ) * ε ^ 2 *
        (ε ^ 2 + ‖x‖ ^ 2) ^ (-(Module.finrank ℝ E : ℝ) / 2 - 1) := by
  let d := (Module.finrank ℝ E : ℝ)
  let s := ε ^ 2 + ‖x‖ ^ 2
  let p := -d / 2
  let B := stdOrthonormalBasis ℝ E
  have hs : 0 < s := by dsimp [s]; positivity
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ B]
  change (∑ i, iteratedFDeriv ℝ 2 (softenedKernel d ε) x ![B i, B i]) = d * ε ^ 2 * s ^ (p - 1)
  calc
    _ = ∑ i, (s ^ p - (d * s ^ (p - 1)) * ⟪x, B i⟫_ℝ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [softenedKernel_hessian_apply d hε, real_inner_self_eq_norm_sq, B.norm_eq_one i]
      change s ^ p * (1 : ℝ) ^ 2 - d * s ^ (p - 1) * ⟪x, B i⟫_ℝ * ⟪x, B i⟫_ℝ = _
      ring
    _ = d * s ^ p - (d * s ^ (p - 1)) * ‖x‖ ^ 2 := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, B.sum_sq_inner_left, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, d]
    _ = _ := by rw [power_shift hs]; dsimp [s]; ring

/-- Norm of the Hessian with a bound polynomial in the dimension parameter. -/
theorem softenedKernel_hessian_norm_le {d : ℝ} (hd : 0 ≤ d) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖iteratedFDeriv ℝ 2 (softenedKernel d ε) x‖ ≤
      (d + 1) * (ε ^ 2 + ‖x‖ ^ 2) ^ (-d / 2) := by
  let s := ε ^ 2 + ‖x‖ ^ 2
  let p := -d / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hp₀ : 0 ≤ s ^ p := Real.rpow_nonneg hs.le _
  have hp₁ : 0 ≤ d * s ^ (p - 1) := mul_nonneg hd (Real.rpow_nonneg hs.le _)
  have hRad : d * s ^ (p - 1) * ‖x‖ ^ 2 ≤ d * s ^ p := by
    rw [power_shift hs p, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg ε)) hp₁
  change ‖iteratedFDeriv ℝ 2 (softenedKernel d ε) x‖ ≤ (d + 1) * s ^ p
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  let u := m 0
  let v := m 1
  have hm : m = ![u, v] := by funext i; fin_cases i <;> rfl
  rw [hm, softenedKernel_hessian_apply d hε, Fin.prod_univ_two]
  change ‖s ^ p * ⟪u, v⟫_ℝ - d * s ^ (p - 1) * ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ‖ ≤
    (d + 1) * s ^ p * (‖u‖ * ‖v‖)
  calc
    _ ≤ ‖s ^ p * ⟪u, v⟫_ℝ‖ + ‖d * s ^ (p - 1) * ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ‖ := norm_sub_le _ _
    _ ≤ s ^ p * (‖u‖ * ‖v‖) + (d * s ^ (p - 1) * ‖x‖ ^ 2) * (‖u‖ * ‖v‖) := by
      simp only [norm_mul, Real.norm_of_nonneg hp₀, Real.norm_of_nonneg hd,
        Real.norm_of_nonneg (Real.rpow_nonneg hs.le _), Real.norm_eq_abs]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hp₀
      · calc
          _ ≤ d * s ^ (p - 1) * (‖x‖ * ‖u‖) * (‖x‖ * ‖v‖) := by
            gcongr <;> exact abs_real_inner_le_norm _ _
          _ = _ := by ring
    _ ≤ s ^ p * (‖u‖ * ‖v‖) + (d * s ^ p) * (‖u‖ * ‖v‖) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hRad (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ = _ := by ring

set_option maxHeartbeats 500000 in
/-- Third derivative evaluated along three directions. -/
theorem softenedKernel_third_apply (d : ℝ) {ε : ℝ} (hε : 0 < ε) (x u v w : E) :
    let s := ε ^ 2 + ‖x‖ ^ 2
    let p := -d / 2
    iteratedFDeriv ℝ 3 (softenedKernel d ε) x ![u, v, w] =
      -(d * s ^ (p - 1)) *
        (⟪x, u⟫_ℝ * ⟪v, w⟫_ℝ + ⟪u, v⟫_ℝ * ⟪x, w⟫_ℝ + ⟪x, v⟫_ℝ * ⟪u, w⟫_ℝ) +
      (d * (d + 2) * s ^ (p - 2)) * (⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ) := by
  let s (z : E) := ε ^ 2 + ‖z‖ ^ 2
  let p := -d / 2
  have hs : 0 < s x := by dsimp [s]; positivity
  let L (y : E) : E →L[ℝ] ℝ := innerSL ℝ y
  let G (z : E) := s z ^ p * ⟪v, w⟫_ℝ - (d * s z ^ (p - 1)) * L v z * L w z
  have hBase : HasFDerivAt s ((2 : ℝ) • innerSL ℝ x) x := radius_sq_hasFDerivAt ε x
  have h0 := hBase.rpow_const (p := p) (Or.inl hs.ne')
  have h1 := hBase.rpow_const (p := p - 1) (Or.inl hs.ne')
  have hG := (h0.mul_const ⟪v, w⟫_ℝ).sub
    (((h1.const_mul d).mul ((L v).hasFDerivAt (x := x))).mul ((L w).hasFDerivAt (x := x)))
  have hG' : HasFDerivAt G _ x := hG
  have hSmooth := (softenedKernel_contDiff d hε (E := E)).contDiffAt (x := x)
  have hDiff : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (softenedKernel d ε)) x := by
    apply hSmooth.differentiableAt_iteratedFDeriv
    rw [← WithTop.coe_natCast]
    exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)
  have hTail : Fin.tail (![u, v, w] : Fin 3 → E) = ![v, w] := by
    funext i
    fin_cases i <;> rfl
  have hEq : (fun z : E => iteratedFDeriv ℝ 2 (softenedKernel d ε) z ![v, w]) = G := by
    funext z
    rw [softenedKernel_hessian_apply d hε]
    simp only [G, L, innerSL_apply_apply, real_inner_comm v z, real_inner_comm w z]
    rfl
  rw [hDiff.iteratedFDeriv_succ_apply_left', hTail, hEq, hG'.fderiv]
  change _ = -(d * s x ^ (p - 1)) *
      (⟪x, u⟫_ℝ * ⟪v, w⟫_ℝ + ⟪u, v⟫_ℝ * ⟪x, w⟫_ℝ + ⟪x, v⟫_ℝ * ⟪u, w⟫_ℝ) +
    (d * (d + 2) * s x ^ (p - 2)) * (⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ)
  simp only [Matrix.cons_val_zero, add_apply, sub_apply, smul_apply, L,
    Pi.mul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [real_inner_comm w u, real_inner_comm v u, real_inner_comm w x, real_inner_comm v x]
  rw [show p - 1 - 1 = p - 2 by ring]
  dsimp [p]
  ring

set_option maxHeartbeats 500000 in
/-- The third derivative grows quadratically in the dimension parameter;
this bound controls the Hessian kernel variation away from the origin. -/
theorem softenedKernel_third_norm_le {d : ℝ} (hd : 0 ≤ d) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖iteratedFDeriv ℝ 3 (softenedKernel d ε) x‖ ≤
      d * (d + 5) * (ε ^ 2 + ‖x‖ ^ 2) ^ (-d / 2 - 1) * ‖x‖ := by
  let s := ε ^ 2 + ‖x‖ ^ 2
  let p := -d / 2
  let a := ‖x‖
  have hs : 0 < s := by dsimp [s]; positivity
  have ha : 0 ≤ a := norm_nonneg _
  have hRad : s ^ (p - 2) * a ^ 3 ≤ s ^ (p - 1) * a := by
    rw [power_shift hs (p - 1), mul_assoc, show p - 1 - 1 = p - 2 by ring]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hs.le _)
    calc
      _ = a ^ 2 * a := by ring
      _ ≤ s * a := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg ε)) ha
  change ‖iteratedFDeriv ℝ 3 (softenedKernel d ε) x‖ ≤ d * (d + 5) * s ^ (p - 1) * a
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  let u := m 0
  let v := m 1
  let w := m 2
  let K := ‖u‖ * ‖v‖ * ‖w‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hm : m = ![u, v, w] := by funext i; fin_cases i <;> rfl
  rw [hm, softenedKernel_third_apply d hε, Fin.prod_univ_three]
  let A := ⟪x, u⟫_ℝ * ⟪v, w⟫_ℝ + ⟪u, v⟫_ℝ * ⟪x, w⟫_ℝ + ⟪x, v⟫_ℝ * ⟪u, w⟫_ℝ
  let B := ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ * ⟪x, w⟫_ℝ
  have hA₁ : ‖⟪x, u⟫_ℝ * ⟪v, w⟫_ℝ‖ ≤ a * K := by
    rw [norm_mul]
    calc
      _ ≤ (a * ‖u‖) * (‖v‖ * ‖w‖) := mul_le_mul (abs_real_inner_le_norm _ _)
        (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
      _ = _ := by dsimp [K]; ring
  have hA₂ : ‖⟪u, v⟫_ℝ * ⟪x, w⟫_ℝ‖ ≤ a * K := by
    rw [norm_mul]
    calc
      _ ≤ (‖u‖ * ‖v‖) * (a * ‖w‖) := mul_le_mul (abs_real_inner_le_norm _ _)
        (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
      _ = _ := by dsimp [K]; ring
  have hA₃ : ‖⟪x, v⟫_ℝ * ⟪u, w⟫_ℝ‖ ≤ a * K := by
    rw [norm_mul]
    calc
      _ ≤ (a * ‖v‖) * (‖u‖ * ‖w‖) := mul_le_mul (abs_real_inner_le_norm _ _)
        (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
      _ = _ := by dsimp [K]; ring
  have hA : ‖A‖ ≤ 3 * a * K := calc
    _ ≤ (‖⟪x, u⟫_ℝ * ⟪v, w⟫_ℝ‖ + ‖⟪u, v⟫_ℝ * ⟪x, w⟫_ℝ‖) +
        ‖⟪x, v⟫_ℝ * ⟪u, w⟫_ℝ‖ := (norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by linarith
  have hB : ‖B‖ ≤ a ^ 3 * K := by
    dsimp [B]
    rw [abs_mul, abs_mul]
    calc
      _ ≤ (a * ‖u‖) * (a * ‖v‖) * (a * ‖w‖) := mul_le_mul
        (mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (by positivity)) (abs_real_inner_le_norm _ _) (abs_nonneg _) (by positivity)
      _ = _ := by dsimp [K]; ring
  change ‖-(d * s ^ (p - 1)) * A + (d * (d + 2) * s ^ (p - 2)) * B‖ ≤
    d * (d + 5) * s ^ (p - 1) * a * K
  calc
    _ ≤ ‖-(d * s ^ (p - 1)) * A‖ + ‖(d * (d + 2) * s ^ (p - 2)) * B‖ := norm_add_le _ _
    _ ≤ (d * s ^ (p - 1)) * (3 * a * K) + (d * (d + 2) * s ^ (p - 2)) * (a ^ 3 * K) := by
      simp only [norm_mul, norm_neg, Real.norm_of_nonneg (show 0 ≤ d * s ^ (p - 1) from by positivity),
        Real.norm_of_nonneg (show 0 ≤ d * (d + 2) * s ^ (p - 2) from by positivity)]
      exact add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
        (mul_le_mul_of_nonneg_left hB (by positivity))
    _ = (d * s ^ (p - 1)) * (3 * a * K) + (d * (d + 2)) * (s ^ (p - 2) * a ^ 3) * K := by ring
    _ ≤ (d * s ^ (p - 1)) * (3 * a * K) + (d * (d + 2)) * (s ^ (p - 1) * a) * K := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRad (by positivity)) hK)
    _ = _ := by ring

omit [InnerProductSpace ℝ E] in
private theorem softened_power_le_radius {p : ℝ} (hp : p ≤ 0) (ε : ℝ) {x : E} (hx : x ≠ 0) :
    (ε ^ 2 + ‖x‖ ^ 2) ^ p ≤ ‖x‖ ^ (2 * p) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  calc
    _ ≤ (‖x‖ ^ 2) ^ p := Real.rpow_le_rpow_of_nonpos (by positivity)
      (le_add_of_nonneg_left (sq_nonneg ε)) hp
    _ = _ := by rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hn.le]; push_cast; rfl

/-- The first derivative is bounded uniformly in the softening parameter
away from the singularity. -/
theorem softenedKernel_fderiv_norm_le {d : ℝ} (hd : 0 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {x : E} (hx : x ≠ 0) :
    ‖fderiv ℝ (softenedKernel d ε) x‖ ≤ ‖x‖ ^ (1 - d) := by
  rw [softenedKernel_fderiv_norm d hε]
  calc
    _ ≤ ‖x‖ ^ (2 * (-d / 2)) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (softened_power_le_radius (by linarith : -d / 2 ≤ 0) ε hx)
        (norm_nonneg _)
    _ = _ := by rw [← Real.rpow_add_one (norm_ne_zero_iff.mpr hx)]; congr 1; ring

/-- The uniform exterior Hessian bound. -/
theorem softenedKernel_hessian_norm_le_exterior {d : ℝ} (hd : 0 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {x : E} (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ 2 (softenedKernel d ε) x‖ ≤ (d + 1) * ‖x‖ ^ (-d) := by
  refine (softenedKernel_hessian_norm_le hd hε x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h := softened_power_le_radius (by linarith : -d / 2 ≤ 0) ε hx
  simpa only [show 2 * (-d / 2) = -d by ring] using h

/-- The uniform exterior bound used to compare the Hessian kernel at two
nearby points. -/
theorem softenedKernel_third_norm_le_exterior {d : ℝ} (hd : 0 ≤ d) {ε : ℝ} (hε : 0 < ε)
    {x : E} (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ 3 (softenedKernel d ε) x‖ ≤ d * (d + 5) * ‖x‖ ^ (-d - 1) := by
  refine (softenedKernel_third_norm_le hd hε x).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ‖x‖ ^ (2 * (-d / 2 - 1)) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (softened_power_le_radius (by linarith : -d / 2 - 1 ≤ 0) ε hx)
        (norm_nonneg _)
    _ = _ := by rw [← Real.rpow_add_one (norm_ne_zero_iff.mpr hx)]; congr 1; ring

omit [InnerProductSpace ℝ E] in
/-- Uniform lower-order value estimate in dimensions strictly above two. -/
theorem softenedKernel_value_norm_le {d : ℝ} (hd : 2 < d) {ε : ℝ} (hε : 0 < ε)
    (x : E) (hR : ε ^ 2 + ‖x‖ ^ 2 ≤ 16) :
    ‖softenedKernel d ε x‖ ≤ (ε ^ 2 + ‖x‖ ^ 2) ^ (1 - d / 2) / (d - 2) := by
  let s := ε ^ 2 + ‖x‖ ^ 2
  let q := -d / 2 + 1
  have hs : 0 < s := by dsimp [s]; positivity
  have hq : q < 0 := by dsimp [q]; linarith
  have hI : (0 : ℝ) ∉ [[16, s]] := fun h => (lt_min (by norm_num) hs).not_ge h.1
  have hform : softenedKernel d ε x = (s ^ q - (16 : ℝ) ^ q) / (2 - d) := by
    change (1 / 2 : ℝ) * (∫ t in 16..s, t ^ (-d / 2)) = _
    rw [integral_rpow (Or.inr ⟨by linarith, hI⟩)]
    change (1 / 2 : ℝ) * ((s ^ q - (16 : ℝ) ^ q) / q) = _
    have hscale : 2 * q = 2 - d := by dsimp [q]; ring
    rw [← hscale]
    field_simp
  have hmono : (16 : ℝ) ^ q ≤ s ^ q := Real.rpow_le_rpow_of_nonpos hs hR hq.le
  rw [hform, Real.norm_eq_abs, abs_div, abs_of_nonneg (sub_nonneg.mpr hmono),
    abs_of_neg (sub_neg.mpr hd), neg_sub]
  rw [show 1 - d / 2 = q by dsimp [q]; ring]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (sub_nonneg.mpr hd.le)

omit [InnerProductSpace ℝ E] in
/-- The logarithmic formula in dimension two. -/
theorem softenedKernel_value_dim_two {ε : ℝ} (hε : 0 < ε) (x : E) :
    softenedKernel 2 ε x = (1 / 2 : ℝ) * Real.log ((ε ^ 2 + ‖x‖ ^ 2) / 16) := by
  let s := ε ^ 2 + ‖x‖ ^ 2
  have hs : 0 < s := by dsimp [s]; positivity
  change (1 / 2 : ℝ) * (∫ t in 16..s, t ^ (-(2 : ℝ) / 2)) = _
  rw [show -(2 : ℝ) / 2 = -1 by norm_num]
  simp_rw [Real.rpow_neg_one]
  rw [integral_inv_of_pos (by norm_num) hs]

end SchauderNewtonKernel

end

section

open Filter MeasureTheory Metric Set
open scoped ENNReal Interval Topology

namespace SchauderNewtonMass

/-- Smooth radial mass profile for the regularized Newton potential. -/
noncomputable def massProfile (d : ℕ) (ε r : ℝ) : ℝ :=
  r ^ d * (ε ^ 2 + r ^ 2) ^ (-(d : ℝ) / 2)

/-- Unnormalized Laplacian of the regularized fundamental solution. -/
noncomputable def radialDensity (d : ℕ) (ε r : ℝ) : ℝ :=
  (d : ℝ) * ε ^ 2 * (ε ^ 2 + r ^ 2) ^ (-(d : ℝ) / 2 - 1)

theorem massProfile_derivative {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (r : ℝ) :
    HasDerivAt (massProfile d ε) (r ^ (d - 1) * radialDensity d ε r) r := by
  let A := ε ^ 2 + r ^ 2
  let p := -(d : ℝ) / 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hbase : HasDerivAt (fun t : ℝ => ε ^ 2 + t ^ 2) (2 * r) r := by
    simpa using (((hasDerivAt_id r).pow 2).const_add (ε ^ 2))
  have hh := ((hasDerivAt_id r).pow d).mul (hbase.rpow_const (p := p) (Or.inl hA.ne'))
  refine (hh.congr_deriv ?_)
  have hp : A ^ p = A ^ (p - 1) * A := by
    rw [← Real.rpow_add_one hA.ne', sub_add_cancel]
  have hrd : r ^ d = r ^ (d - 1) * r := by
    conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ]
  change (d : ℝ) * r ^ (d - 1) * 1 * A ^ p +
    r ^ d * (2 * r * p * A ^ (p - 1)) = _
  rw [hp, hrd]
  change (d : ℝ) * r ^ (d - 1) * 1 * (A ^ (p - 1) * A) +
    r ^ (d - 1) * r * (2 * r * p * A ^ (p - 1)) =
    r ^ (d - 1) * ((d : ℝ) * ε ^ 2 * A ^ (p - 1))
  dsimp [A, p]
  ring

theorem radialDensity_nonneg (d : ℕ) (ε r : ℝ) : 0 ≤ radialDensity d ε r := by
  unfold radialDensity
  positivity

theorem radialDensity_continuous (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (radialDensity d ε) := by
  exact continuous_const.mul
    ((continuous_const.add (continuous_id.pow 2)).rpow_const
      (fun r => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (sq_nonneg r)))))

theorem radialDensity_integral_eq {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    (∫ r in (0 : ℝ)..R, r ^ (d - 1) * radialDensity d ε r) = massProfile d ε R := by
  have hint := ((continuous_id.pow (d - 1)).mul (radialDensity_continuous d hε)).intervalIntegrable (μ := volume) 0 R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => massProfile_derivative hd hε r) hint]
  simp [massProfile, ne_of_gt hd]

theorem massProfile_at_zero_regularization {d : ℕ} {R : ℝ} (hR : 0 < R) :
    massProfile d 0 R = 1 := by
  unfold massProfile
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, ← Real.rpow_natCast R d,
    ← Real.rpow_natCast R 2, ← Real.rpow_mul hR.le, ← Real.rpow_add hR]
  rw [show (d : ℝ) + (↑(2 : ℕ) : ℝ) * (-(d : ℝ) / 2) = 0 by push_cast; ring]
  exact Real.rpow_zero _

section Volume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- Polar integration on a centered open ball, in terms of ordinary volume. -/
theorem integral_radial_on_ball (f : ℝ → ℝ) (R : ℝ) :
    (∫ x in ball (0 : E) R, f ‖x‖ ∂volume) =
      (Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball 0 1) *
        (∫ r in Ioo (0 : ℝ) R, r ^ (Module.finrank ℝ E - 1) * f r ∂volume) := by
  let μ : Measure E := volume
  have heq :
      (ball (0 : E) R).indicator (fun x => f ‖x‖) = fun x : E => (Iio R).indicator f ‖x‖ := by
    funext x
    by_cases hx : ‖x‖ < R <;> simp [hx]
  have heq' :
      (fun r : ℝ => r ^ (Module.finrank ℝ E - 1) * (Iio R).indicator f r) =
        (Iio R).indicator (fun r => r ^ (Module.finrank ℝ E - 1) * f r) := by
    funext r
    by_cases hr : r < R <;> simp [hr]
  rw [← integral_indicator measurableSet_ball, heq, integral_fun_norm_addHaar μ]
  simp only [nsmul_eq_mul, smul_eq_mul]
  rw [heq', integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have hsets : Iio R ∩ Ioi (0 : ℝ) = Ioo 0 R := by ext r; simp [and_comm]
  rw [hsets]
  ring

/-- Surface normalization used by the Laplacian of the Newtonian kernel. -/
noncomputable def surfaceArea (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  (Module.finrank ℝ E : ℝ) * (volume : Measure E).real (ball 0 1)

theorem surfaceArea_pos : (0 : ℝ) < surfaceArea E := by
  have h := measure_ball_pos (volume : Measure E) (0 : E) (r := 1) zero_lt_one
  have hd : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  exact mul_pos hd (ENNReal.toReal_pos h.ne' (by finiteness))

/-- The smooth Laplacian kernel, divided by the area of the unit sphere. -/
noncomputable def density (ε : ℝ) (x : E) : ℝ :=
  (surfaceArea E)⁻¹ * radialDensity (Module.finrank ℝ E) ε ‖x‖

theorem density_nonneg (ε : ℝ) (x : E) : 0 ≤ density ε x :=
  mul_nonneg (inv_nonneg.mpr (surfaceArea_pos (E := E)).le) (radialDensity_nonneg _ _ _)

theorem integral_density_ball {ε : ℝ} (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in ball (0 : E) R, density ε x ∂volume) = massProfile (Module.finrank ℝ E) ε R := by
  let d := Module.finrank ℝ E
  let σ := surfaceArea E
  have hσ : 0 < σ := surfaceArea_pos
  have hd : 0 < d := Module.finrank_pos
  change (∫ x in ball (0 : E) R, σ⁻¹ * radialDensity d ε ‖x‖ ∂volume) = _
  rw [integral_const_mul, integral_radial_on_ball]
  change σ⁻¹ * (σ * (∫ r in Ioo (0 : ℝ) R, r ^ (d - 1) * radialDensity d ε r)) = _
  rw [← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR, radialDensity_integral_eq hd hε]

/-- The smooth Laplacian kernel has asymptotic unit mass inside any fixed
positive radius as the regularization parameter tends to zero. -/
theorem tendsto_integral_density_ball {R : ℝ} (hR : 0 < R) :
    Tendsto (fun ε => ∫ x in ball (0 : E) R, density ε x ∂volume)
      (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 1) := by
  let d := Module.finrank ℝ E
  have hc : Continuous (fun ε => massProfile d ε R) := by
    exact continuous_const.mul
      (((continuous_id.pow 2).add continuous_const).rpow_const fun ε =>
        Or.inl (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg ε) (sq_pos_of_pos hR))))
  have ht : Tendsto (fun ε => massProfile d ε R) (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 1) := by
    rw [← massProfile_at_zero_regularization (d := d) hR]
    exact hc.continuousAt.continuousWithinAt
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (integral_density_ball (E := E) hε hR.le).symm

theorem massProfile_le_one {d : ℕ} (ε : ℝ) {R : ℝ} (hR : 0 < R) :
    massProfile d ε R ≤ 1 := by
  rw [← massProfile_at_zero_regularization (d := d) hR]
  unfold massProfile
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hR) (le_add_of_nonneg_left (sq_nonneg ε))
      (by have hn : (0 : ℝ) ≤ d := Nat.cast_nonneg _; linarith))
    (pow_nonneg hR.le _)

/-- Approximation to the identity on a fixed ball. Only the mass in fixed
balls and positivity are needed, so no integral over all radii is required. -/
theorem tendsto_density_mul_on_ball {g : E → ℝ} (hg : Continuous g)
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun ε => ∫ z in ball (0 : E) R, density ε z * g z ∂volume)
      (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 (g 0)) := by
  let mass (r ε : ℝ) := ∫ z in ball (0 : E) r, density ε z ∂volume
  have htR : Tendsto (mass R) (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 1) := tendsto_integral_density_ball hR
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : E) R).image ((hg.sub continuous_const).norm)).bddAbove
  let B := max C 0
  have hB : 0 ≤ B := le_max_right _ _
  have hBound (z : E) (hz : z ∈ ball (0 : E) R) : ‖g z - g 0‖ ≤ B :=
    (hC ⟨z, ball_subset_closedBall hz, rfl⟩).trans (le_max_left _ _)
  apply Metric.tendsto_nhds.2
  intro η hη
  obtain ⟨r₀, hr₀, hclose⟩ := Metric.continuousAt_iff.mp (hg.continuousAt : ContinuousAt g (0 : E)) (η / 2) (half_pos hη)
  let r := min r₀ (R / 2)
  have hr : 0 < r := lt_min hr₀ (half_pos hR)
  have hrR : r ≤ R := (min_le_right _ _).trans (by linarith)
  have htr : Tendsto (mass r) (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 1) := tendsto_integral_density_ball hr
  let loss (ε : ℝ) := B * (mass R ε - mass r ε) + ‖mass R ε - 1‖ * ‖g 0‖
  have hLoss : Tendsto loss (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 0) := by
    have hConst : Tendsto (fun _ : ℝ => (1 : ℝ)) (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 1) := tendsto_const_nhds
    have h := ((htR.sub htr).const_mul B).add
      ((htR.sub hConst).norm.mul_const ‖g 0‖)
    simpa only [sub_self, mul_zero, norm_zero, zero_mul, add_zero] using h
  have hSmall : ∀ᶠ ε in 𝓝[Set.Ioi 0] (0 : ℝ), loss ε < η / 2 :=
    hLoss.eventually (Iio_mem_nhds (half_pos hη))
  filter_upwards [self_mem_nhdsWithin, hSmall] with ε hε hεLoss
  let μ := (volume : Measure E).restrict (ball 0 R)
  let ρ : E → ℝ := density ε
  have hρ : Continuous ρ :=
    continuous_const.mul ((radialDensity_continuous _ hε).comp continuous_norm)
  have hInt {u : E → ℝ} (hu : Continuous u) : Integrable u μ :=
    (hu.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hIntρ : Integrable ρ μ := hInt hρ
  have hIntg : Integrable (fun z => ρ z * g z) μ := hInt (hρ.mul hg)
  have hIntI : Integrable ((ball (0 : E) r).indicator ρ) μ :=
    hIntρ.indicator measurableSet_ball
  have hm_r : (∫ z, (ball (0 : E) r).indicator ρ z ∂μ) = mass r ε := by
    rw [integral_indicator measurableSet_ball]
    change (∫ z, ρ z ∂((volume.restrict (ball (0 : E) R)).restrict (ball (0 : E) r))) = _
    rw [Measure.restrict_restrict measurableSet_ball, inter_eq_left.mpr (ball_subset_ball hrR)]
  let W (z : E) := (η / 2 + B) * ρ z - B * (ball (0 : E) r).indicator ρ z
  have hW : Integrable W μ := (hIntρ.const_mul _).sub (hIntI.const_mul _)
  have hPoint : ∀ᵐ z ∂μ, ‖ρ z * (g z - g 0)‖ ≤ W z := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hp : 0 ≤ ρ z := density_nonneg _ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hp]
    by_cases hz' : z ∈ ball (0 : E) r
    · have hlocal : ‖g z - g 0‖ ≤ η / 2 := by
        rw [← dist_eq_norm]
        exact (hclose ((mem_ball.mp hz').trans_le (min_le_left _ _))).le
      change ρ z * ‖g z - g 0‖ ≤ (η / 2 + B) * ρ z - B * (ball (0 : E) r).indicator ρ z
      rw [indicator_of_mem hz', show (η / 2 + B) * ρ z - B * ρ z = ρ z * (η / 2) by ring]
      exact mul_le_mul_of_nonneg_left hlocal hp
    · change ρ z * ‖g z - g 0‖ ≤ (η / 2 + B) * ρ z - B * (ball (0 : E) r).indicator ρ z
      rw [indicator_of_notMem hz', mul_zero, sub_zero, mul_comm (η / 2 + B)]
      have hlocal : ‖g z - g 0‖ ≤ η / 2 + B :=
        (hBound z hz).trans (by linarith)
      exact mul_le_mul_of_nonneg_left hlocal hp
  have hWeighted : ‖∫ z, ρ z * (g z - g 0) ∂μ‖ ≤
      (η / 2) * mass R ε + B * (mass R ε - mass r ε) := by
    refine (norm_integral_le_of_norm_le hW hPoint).trans_eq ?_
    change (∫ z, (η / 2 + B) * ρ z - B * (ball (0 : E) r).indicator ρ z ∂μ) = _
    have hmR : (∫ z, ρ z ∂μ) = mass R ε := rfl
    rw [integral_sub (hIntρ.const_mul _) (hIntI.const_mul _), integral_const_mul,
      integral_const_mul, hmR, hm_r]
    ring
  have hEq : (∫ z, ρ z * g z ∂μ) - g 0 =
      (∫ z, ρ z * (g z - g 0) ∂μ) + (mass R ε - 1) * g 0 := by
    have hSub : (∫ z, ρ z * (g z - g 0) ∂μ) =
        (∫ z, ρ z * g z ∂μ) - mass R ε * g 0 := by
      have hI : Integrable (fun z => ρ z * g 0) μ := hIntρ.mul_const _
      simp_rw [mul_sub]
      rw [integral_sub hIntg hI, integral_mul_const]
    rw [hSub]
    ring
  have hm_le : mass R ε ≤ 1 :=
    (integral_density_ball (E := E) hε hR.le).le.trans (massProfile_le_one ε hR)
  change dist (∫ z, ρ z * g z ∂μ) (g 0) < η
  rw [dist_eq_norm, hEq]
  calc
    _ ≤ ‖∫ z, ρ z * (g z - g 0) ∂μ‖ + ‖(mass R ε - 1) * g 0‖ := norm_add_le _ _
    _ ≤ (η / 2) * mass R ε + loss ε := by
      rw [norm_mul]
      unfold loss
      linarith
    _ ≤ η / 2 + loss ε :=
      add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hm_le (half_pos hη).le) le_rfl
    _ < η := by linarith
/-- The Laplacian convolution of the compactly supported extension converges
at every point to the original extension. -/
theorem tendsto_translated_density {F : E → ℝ} (hF : Continuous F)
    (hsupp : Function.support F ⊆ closedBall (0 : E) 2) (x : E) :
    Tendsto (fun ε => ∫ y : E, density ε (x - y) * F y ∂volume)
      (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 (F x)) := by
  let _ : (volume : Measure E).IsNegInvariant :=
    ⟨(LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).measurePreserving.map_eq⟩
  let R := ‖x‖ + 3
  have hR : 0 < R := by dsimp [R]; positivity
  let g (z : E) := F (x - z)
  have hg : Continuous g := hF.comp (continuous_const.sub continuous_id)
  have heq (ε : ℝ) :
      (∫ y : E, density ε (x - y) * F y ∂volume) =
        ∫ z in ball (0 : E) R, density ε z * g z ∂volume := by
    calc
      _ = ∫ z : E, density ε z * g z ∂volume := by
        simpa only [g, sub_sub_cancel] using
          (integral_sub_left_eq_self (fun z : E => density ε z * g z) volume x)
      _ = _ := by
        rw [← integral_indicator measurableSet_ball]
        apply integral_congr_ae
        exact .of_forall fun z => by
          by_cases hz : z ∈ ball (0 : E) R
          · rw [indicator_of_mem hz]
          · have hzL : R ≤ ‖z‖ := le_of_not_gt (fun h => hz (mem_ball_zero_iff.mpr h))
            have htri : ‖z‖ ≤ ‖x - z‖ + ‖x‖ := by
              simpa only [dist_zero_right, dist_eq_norm, sub_zero, norm_sub_rev] using
                dist_triangle z x (0 : E)
            have hzero : g z = 0 := by
              by_contra hne
              have hb : ‖x - z‖ ≤ 2 := mem_closedBall_zero_iff.mp (hsupp hne)
              dsimp [R] at hzL
              linarith
            simp only [indicator_of_notMem hz, hzero, mul_zero]
  simpa only [g, sub_zero] using
    ((tendsto_density_mul_on_ball hg hR).congr' (.of_forall fun ε => (heq ε).symm))
end Volume

end SchauderNewtonMass

end

section

open MeasureTheory Metric Set
open scoped BigOperators ENNReal InnerProductSpace

namespace SchauderSphereMoments

open SchauderSphereMeasure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private noncomputable def squareMoment (u : E) : ℝ :=
  ∫ ζ : sphere (0 : E) 1, ⟪(ζ : E), u⟫_ℝ ^ 2 ∂probabilitySphere E

private theorem squareMoment_rotation (f : E ≃ₗᵢ[ℝ] E) (u : E) :
    squareMoment (f u) = squareMoment u := by
  have h := (sphereProbability_preserving f).integral_comp (sphereMap f).measurableEmbedding
    (fun ζ : sphere (0 : E) 1 => ⟪(ζ : E), f u⟫_ℝ ^ 2)
  simpa only [squareMoment, Function.comp_def, sphereMap_coe, f.inner_map_map] using h.symm

private theorem squareMoment_radial {u v : E} (h : ‖u‖ = ‖v‖) :
    squareMoment u = squareMoment v := by
  let f := (Submodule.span ℝ {u - v})ᗮ.reflection
  have hf : f u = v := Submodule.reflection_sub h
  rw [← hf, squareMoment_rotation]

private theorem squareMoment_smul (c : ℝ) (u : E) :
    squareMoment (c • u) = c ^ 2 * squareMoment u := by
  simp only [squareMoment, real_inner_smul_right, mul_pow, integral_const_mul]

private theorem integrable_inner_sq [Nontrivial E] (u : E) :
    Integrable (fun ζ : sphere (0 : E) 1 => ⟪(ζ : E), u⟫_ℝ ^ 2) (probabilitySphere E) := by
  have h : Continuous (fun ζ : sphere (0 : E) 1 => ⟪(ζ : E), u⟫_ℝ ^ 2) := by fun_prop
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable_inner_mul [Nontrivial E] (u v : E) :
    Integrable (fun ζ : sphere (0 : E) 1 => ⟪(ζ : E), u⟫_ℝ * ⟪(ζ : E), v⟫_ℝ)
      (probabilitySphere E) := by
  have h : Continuous
      (fun ζ : sphere (0 : E) 1 => ⟪(ζ : E), u⟫_ℝ * ⟪(ζ : E), v⟫_ℝ) := by fun_prop
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem squareMoment_eq [Nontrivial E] (u : E) :
    squareMoment u = ‖u‖ ^ 2 / (Module.finrank ℝ E : ℝ) := by
  let d := Module.finrank ℝ E
  have hd : 0 < d := Module.finrank_pos
  let b := stdOrthonormalBasis ℝ E
  let i₀ : Fin d := ⟨0, hd⟩
  have hb (i : Fin d) : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
  have hsame (i : Fin d) : squareMoment (b i) = squareMoment (b i₀) :=
    squareMoment_radial ((hb i).trans (hb i₀).symm)
  have hsum : (∑ i : Fin d, squareMoment (b i)) = 1 := by
    simp only [squareMoment]
    rw [← integral_finsetSum _ (fun i _ => integrable_inner_sq (b i))]
    calc
      (∫ ζ : sphere (0 : E) 1, ∑ i : Fin d, ⟪(ζ : E), b i⟫_ℝ ^ 2 ∂probabilitySphere E) =
          ∫ _ζ : sphere (0 : E) 1, (1 : ℝ) ∂probabilitySphere E := by
        apply integral_congr_ae
        filter_upwards [] with ζ
        have hζ : ‖(ζ : E)‖ = 1 := by
          simpa only [mem_sphere, dist_zero_right] using ζ.property
        rw [b.sum_sq_inner_left, hζ, one_pow]
      _ = 1 := by simp
  have htrace : (d : ℝ) * squareMoment (b i₀) = 1 := by
    simpa only [hsame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  have hbase : squareMoment (b i₀) = 1 / (d : ℝ) := by
    apply (eq_div_iff (by exact_mod_cast hd.ne' : (d : ℝ) ≠ 0)).2
    rwa [mul_comm]
  have hnorm : ‖u‖ = ‖‖u‖ • b i₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg u), hb, mul_one]
  calc
    squareMoment u = squareMoment (‖u‖ • b i₀) := squareMoment_radial hnorm
    _ = ‖u‖ ^ 2 * squareMoment (b i₀) := squareMoment_smul _ _
    _ = ‖u‖ ^ 2 / (d : ℝ) := by rw [hbase, mul_one_div]

/-- Orthogonal invariance and Parseval determine the second moment of cone measure. -/
theorem integral_inner_mul [Nontrivial E] (u v : E) :
    (∫ ζ : sphere (0 : E) 1, ⟪(ζ : E), u⟫_ℝ * ⟪(ζ : E), v⟫_ℝ ∂probabilitySphere E) =
      ⟪u, v⟫_ℝ / (Module.finrank ℝ E : ℝ) := by
  let m : ℝ := ∫ ζ : sphere (0 : E) 1, ⟪(ζ : E), u⟫_ℝ * ⟪(ζ : E), v⟫_ℝ ∂probabilitySphere E
  have hm : squareMoment (u + v) = squareMoment u + 2 * m + squareMoment v := by
    have hcross := (integrable_inner_mul u v).const_mul 2
    calc
      squareMoment (u + v) = ∫ ζ : sphere (0 : E) 1,
          ⟪(ζ : E), u⟫_ℝ ^ 2 + 2 * (⟪(ζ : E), u⟫_ℝ * ⟪(ζ : E), v⟫_ℝ) +
            ⟪(ζ : E), v⟫_ℝ ^ 2 ∂probabilitySphere E := by
        apply integral_congr_ae
        filter_upwards [] with ζ
        rw [inner_add_right]
        ring
      _ = squareMoment u + 2 * m + squareMoment v := by
        have hsum := integral_add ((integrable_inner_sq u).add hcross) (integrable_inner_sq v)
        have hleft := integral_add (integrable_inner_sq u) hcross
        simp only [Pi.add_apply] at hsum
        rw [hsum, hleft, integral_const_mul]
        rfl
  have hnorm : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := by
    simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, real_inner_comm v u]
    ring
  rw [squareMoment_eq, squareMoment_eq, squareMoment_eq, hnorm, add_div, add_div, mul_div_assoc] at hm
  change m = _
  linarith

/-- The angular factor in the Hessian of the fundamental solution has zero mean. -/
theorem integral_hessian_factor [Nontrivial E] (u v : E) :
    (∫ ζ : sphere (0 : E) 1,
      (Module.finrank ℝ E : ℝ) * (⟪(ζ : E), u⟫_ℝ * ⟪(ζ : E), v⟫_ℝ) - ⟪u, v⟫_ℝ
      ∂probabilitySphere E) = 0 := by
  have hd : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E)).ne'
  rw [integral_sub ((integrable_inner_mul u v).const_mul _) (integrable_const _),
    integral_const_mul, integral_inner_mul]
  simp [integral_const, measureReal_def]
  field_simp
  ring


/-- Angular cancellation for the unnormalized measure used in polar integration. -/
theorem integral_hessian_factor_toSphere [Nontrivial E] (u v : E) :
    (∫ ζ : sphere (0 : E) 1,
      (Module.finrank ℝ E : ℝ) * (⟪(ζ : E), u⟫_ℝ * ⟪(ζ : E), v⟫_ℝ) - ⟪u, v⟫_ℝ
      ∂(volume : Measure E).toSphere) = 0 := by
  let μ := (volume : Measure E).toSphere
  have h0 : μ univ ≠ 0 := by
    rw [ne_eq, Measure.measure_univ_eq_zero]
    exact Measure.toSphere_ne_zero _
  have htop : μ univ ≠ ∞ := by finiteness
  have hμ : μ univ • probabilitySphere E = μ := by
    change μ univ • (μ univ)⁻¹ • μ = μ
    rw [smul_smul, ENNReal.mul_inv_cancel h0 htop, one_smul]
  change (∫ ζ : sphere (0 : E) 1,
    (Module.finrank ℝ E : ℝ) * (⟪(ζ : E), u⟫_ℝ * ⟪(ζ : E), v⟫_ℝ) - ⟪u, v⟫_ℝ ∂μ) = 0
  rw [← hμ, integral_smul_measure, integral_hessian_factor, smul_zero]


/-- The Hessian angular factor cancels against every radial weight, including a
cutoff to an annulus. This uses the polar decomposition of additive Haar measure. -/
theorem integral_radial_hessian_factor [Nontrivial E] (u v : E) (g : ℝ → ℝ) :
    (∫ x : E,
      ((Module.finrank ℝ E : ℝ) *
        (⟪‖x‖⁻¹ • x, u⟫_ℝ * ⟪‖x‖⁻¹ • x, v⟫_ℝ) - ⟪u, v⟫_ℝ) * g ‖x‖) = 0 := by
  let A : sphere (0 : E) 1 → ℝ := fun ζ =>
    (Module.finrank ℝ E : ℝ) * (⟪(ζ : E), u⟫_ℝ * ⟪(ζ : E), v⟫_ℝ) - ⟪u, v⟫_ℝ
  let L : E → ℝ := fun x =>
    ((Module.finrank ℝ E : ℝ) *
      (⟪‖x‖⁻¹ • x, u⟫_ℝ * ⟪‖x‖⁻¹ • x, v⟫_ℝ) - ⟪u, v⟫_ℝ) * g ‖x‖
  let μ := (volume : Measure E)
  calc
    (∫ x : E, L x ∂μ) = ∫ x : ({(0 : E)}ᶜ : Set E), L (x : E) ∂μ.comap Subtype.val := by
      rw [integral_subtype_comap (measurableSet_singleton _).compl L, restrict_compl_singleton]
    _ = ∫ z : sphere (0 : E) 1 × Ioi (0 : ℝ), A z.1 * g z.2
        ∂μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1)) := by
      have h := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
        (Homeomorph.measurableEmbedding _)
        (fun z : sphere (0 : E) 1 × Ioi (0 : ℝ) => A z.1 * g z.2)
      simpa only [Function.comp_def, A, L, homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe] using h
    _ = 0 := by
      rw [integral_prod_mul A (fun r : Ioi (0 : ℝ) => g r)]
      have hA : (∫ ζ, A ζ ∂μ.toSphere) = 0 := integral_hessian_factor_toSphere u v
      rw [hA, zero_mul]

end SchauderSphereMoments

end

section

open InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace

namespace SchauderNewtonHessianMean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The regularized Hessian has a centered mean equal to the identity
divided by the dimension, times the mass of its regularized Laplacian.
This isolates the point term in the Newtonian Hessian formula. -/
theorem integral_softened_hessian_ball {ε : ℝ} (hε : 0 < ε) {R : ℝ} (hR : 0 ≤ R) (u v : E) :
    (∫ z in ball (0 : E) R,
      (SchauderNewtonMass.surfaceArea E)⁻¹ *
        iteratedFDeriv ℝ 2 (SchauderNewtonKernel.softenedKernel (Module.finrank ℝ E : ℝ) ε) z ![u, v]
      ∂volume) =
      (⟪u, v⟫_ℝ / (Module.finrank ℝ E : ℝ)) *
        SchauderNewtonMass.massProfile (Module.finrank ℝ E) ε R := by
  let d : ℝ := Module.finrank ℝ E
  let σ := SchauderNewtonMass.surfaceArea E
  let c := ⟪u, v⟫_ℝ
  let a (r : ℝ) := (ε ^ 2 + r ^ 2) ^ (-d / 2 - 1)
  let A (z : E) := (d * (⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ) - ‖z‖ ^ 2 * c) * a ‖z‖
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hG (z : E) :
      ((d * (⟪‖z‖⁻¹ • z, u⟫_ℝ * ⟪‖z‖⁻¹ • z, v⟫_ℝ) - c) *
        (‖z‖ ^ 2 * a ‖z‖)) = A z := by
    by_cases hz : z = 0
    · subst z
      simp [A]
    · have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      rw [real_inner_smul_left, real_inner_smul_left]
      change (d * ((‖z‖⁻¹ * ⟪z, u⟫_ℝ) * (‖z‖⁻¹ * ⟪z, v⟫_ℝ)) - c) *
        (‖z‖ ^ 2 * a ‖z‖) = (d * (⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ) - ‖z‖ ^ 2 * c) * a ‖z‖
      field_simp [hnorm]
  have hzero : (∫ z in ball (0 : E) R, A z ∂volume) = 0 := by
    rw [← integral_indicator measurableSet_ball]
    have heq : (ball (0 : E) R).indicator A = fun z : E =>
        (d * (⟪‖z‖⁻¹ • z, u⟫_ℝ * ⟪‖z‖⁻¹ • z, v⟫_ℝ) - c) *
          (Iio R).indicator (fun r => r ^ 2 * a r) ‖z‖ := by
      funext z
      by_cases h : ‖z‖ < R
      · rw [indicator_of_mem (mem_ball_zero_iff.mpr h), indicator_of_mem (mem_Iio.mpr h), hG]
      · have hb : z ∉ ball (0 : E) R := fun hz => h (mem_ball_zero_iff.mp hz)
        rw [indicator_of_notMem hb, indicator_of_notMem (show ‖z‖ ∉ Iio R from h), mul_zero]
    rw [heq]
    exact SchauderSphereMoments.integral_radial_hessian_factor u v
      ((Iio R).indicator (fun r => r ^ 2 * a r))
  have hb : Continuous a := by
    exact ((continuous_const.add (continuous_id.pow 2)).rpow_const
      (fun r => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hε) (sq_nonneg r)))))
  have hA : Continuous A := by
    have hu : Continuous (fun z : E => ⟪z, u⟫_ℝ) := continuous_id.inner continuous_const
    have hv : Continuous (fun z : E => ⟪z, v⟫_ℝ) := continuous_id.inner continuous_const
    exact ((continuous_const.mul (hu.mul hv)).sub
      ((continuous_norm.pow 2).mul continuous_const)).mul (hb.comp continuous_norm)
  have hAI : IntegrableOn A (ball (0 : E) R) :=
    (hA.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hD : Continuous (SchauderNewtonMass.density ε : E → ℝ) :=
    continuous_const.mul ((SchauderNewtonMass.radialDensity_continuous _ hε).comp continuous_norm)
  have hDI : IntegrableOn (SchauderNewtonMass.density ε) (ball (0 : E) R) :=
    (hD.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hsplit (z : E) :
      σ⁻¹ * iteratedFDeriv ℝ 2 (SchauderNewtonKernel.softenedKernel d ε) z ![u, v] =
        (c / d) * SchauderNewtonMass.density ε z - σ⁻¹ * A z := by
    have hpow : (ε ^ 2 + ‖z‖ ^ 2) ^ (-d / 2) = a ‖z‖ * (ε ^ 2 + ‖z‖ ^ 2) := by
      dsimp [a]
      rw [← Real.rpow_add_one (by positivity), sub_add_cancel]
    rw [SchauderNewtonKernel.softenedKernel_hessian_apply d hε, hpow]
    change σ⁻¹ * (a ‖z‖ * (ε ^ 2 + ‖z‖ ^ 2) * c -
      d * a ‖z‖ * ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ) =
      (c / d) * (σ⁻¹ * (d * ε ^ 2 * a ‖z‖)) -
        σ⁻¹ * ((d * (⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ) - ‖z‖ ^ 2 * c) * a ‖z‖)
    field_simp [hd.ne']
    ring
  calc
    _ = ∫ z in ball (0 : E) R, (c / d) * SchauderNewtonMass.density ε z - σ⁻¹ * A z ∂volume :=
      setIntegral_congr_fun measurableSet_ball fun z _ => hsplit z
    _ = _ := by
      rw [integral_sub (hDI.const_mul _) (hAI.const_mul _), integral_const_mul, integral_const_mul,
        hzero, mul_zero, sub_zero, SchauderNewtonMass.integral_density_ball hε hR]

end SchauderNewtonHessianMean

end

section

open MeasureTheory Metric Set

namespace SchauderNewtonAnnuli

/-- A shift by at most one over four times the dimension changes the inverse
power used in the far region by at most an absolute factor. -/
theorem far_inverse_power_le {d s q t : ℝ} (hd : 1 ≤ d) (hs : 0 < s)
    (hq : 0 ≤ q) (hscale : 4 * d * q ≤ s) (ht : s - q ≤ t) :
    t ^ (-d - 1) ≤ Real.exp 1 * s ^ (-d - 1) := by
  let δ := q / s
  let p := d + 1
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hδ : 0 ≤ δ := div_nonneg hq hs.le
  have hδd : 4 * d * δ ≤ 1 := by
    dsimp [δ]
    rw [← mul_div_assoc]
    exact (div_le_one hs).2 hscale
  have hδquarter : δ ≤ 1 / 4 := by
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr hd)]
  have hbase : 0 < 1 - δ := by linarith
  have hlog : -Real.log (1 - δ) ≤ δ / (1 - δ) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hbase)
    rw [Real.log_inv] at h
    calc
      _ ≤ (1 - δ)⁻¹ - 1 := h
      _ = _ := by rw [inv_eq_one_div, div_sub_one hbase.ne', sub_sub_cancel]
  have hprod : p * (δ / (1 - δ)) ≤ 1 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hbase).2
    dsimp [p]
    nlinarith [mul_nonneg hδ (sub_nonneg.mpr hd)]
  have hexp : (1 - δ) ^ (-p) ≤ Real.exp 1 := by
    rw [Real.rpow_def_of_pos hbase]
    apply Real.exp_le_exp.mpr
    calc
      Real.log (1 - δ) * -p = p * -Real.log (1 - δ) := by ring
      _ ≤ p * (δ / (1 - δ)) := mul_le_mul_of_nonneg_left hlog hp
      _ ≤ _ := hprod
  have hfactor : (1 - δ) * s = s - q := by
    dsimp [δ]
    field_simp
  rw [show -d - 1 = -p by dsimp [p]; ring]
  calc
    _ ≤ ((1 - δ) * s) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hbase hs) (hfactor ▸ ht) (neg_nonpos.mpr hp)
    _ = (1 - δ) ^ (-p) * s ^ (-p) := Real.mul_rpow hbase.le hs.le
    _ ≤ _ := mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg hs.le _)

section Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A derivative bound with the Newton kernel exponent gives the needed
pointwise comparison at translated arguments in the far region. -/
theorem far_kernel_sub_le (K : E → F) {d C : ℝ} (hd : 1 ≤ d) (hC : 0 ≤ C)
    (hK : ∀ u ≠ 0, DifferentiableAt ℝ K u)
    (hD : ∀ u ≠ 0, ‖fderiv ℝ K u‖ ≤ C * ‖u‖ ^ (-d - 1))
    {a b : E} (ha : a ≠ 0) (hfar : 4 * d * ‖b - a‖ ≤ ‖a‖) :
    ‖K b - K a‖ ≤ (C * Real.exp 1 * ‖a‖ ^ (-d - 1)) * ‖b - a‖ := by
  let q := ‖b - a‖
  have hs : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hq : 0 ≤ q := norm_nonneg _
  have hsmall : q ≤ ‖a‖ / 4 := by
    dsimp [q]
    linarith [mul_nonneg (sub_nonneg.mpr hd) (norm_nonneg (b - a))]
  have hlower (u : E) (hu : u ∈ closedBall a q) : ‖a‖ - q ≤ ‖u‖ := by
    have hu' : ‖u - a‖ ≤ q := by simpa only [mem_closedBall, dist_eq_norm] using hu
    have hn := norm_add_le (-(u - a)) u
    rw [norm_neg, show -(u - a) + u = a by abel] at hn
    linarith
  have hnonzero (u : E) (hu : u ∈ closedBall a q) : u ≠ 0 := by
    have hpos : 0 < ‖u‖ := by linarith [hlower u hu]
    exact norm_pos_iff.mp hpos
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := closedBall a q)
    (fun u hu => hK u (hnonzero u hu)) ?_ (convex_closedBall a q)
    (mem_closedBall_self hq) ?_
  · intro u hu
    calc
      ‖fderiv ℝ K u‖ ≤ C * ‖u‖ ^ (-d - 1) := hD u (hnonzero u hu)
      _ ≤ C * (Real.exp 1 * ‖a‖ ^ (-d - 1)) :=
        mul_le_mul_of_nonneg_left (far_inverse_power_le hd hs hq hfar (hlower u hu)) hC
      _ = _ := by ring
  · exact le_of_eq (dist_eq_norm b a)

end Geometry

section Shells

variable {E : Type*} [MetricSpace E]

def annulus (x : E) (r R : ℝ) : Set E := {z | r < dist z x ∧ dist z x < R}

def shell (x : E) (r R : ℝ) : Set E := {z | dist z x ∈ Icc r R}

theorem measurableSet_shell [MeasurableSpace E] [BorelSpace E] (x : E) (r R : ℝ) :
    MeasurableSet (shell x r R) := (continuous_id.dist continuous_const).measurable
      measurableSet_Icc

theorem measurableSet_annulus [MeasurableSpace E] [BorelSpace E] (x : E) (r R : ℝ) :
    MeasurableSet (annulus x r R) := (continuous_id.dist continuous_const).measurable
      measurableSet_Ioo

/-- A point lost on translating an annulus lies in an inner or outer shell
of width at most the translation distance, measured from the original center. -/
theorem annulus_sdiff_subset_shells {x y : E} {r R q : ℝ} (hxy : dist x y ≤ q) :
    annulus x r R \ annulus y r R ⊆ shell x r (r + q) ∪ shell x (R - q) R := by
  rintro z ⟨hx, hy⟩
  change r < dist z x ∧ dist z x < R at hx
  change ¬ (r < dist z y ∧ dist z y < R) at hy
  have hu := dist_triangle z y x
  have hv := dist_triangle z x y
  rw [dist_comm y x] at hu
  by_cases h : dist z y ≤ r
  · exact Or.inl ⟨hx.1.le, by linarith⟩
  · have hR : R ≤ dist z y := le_of_not_gt (fun hh => hy ⟨lt_of_not_ge h, hh⟩)
    exact Or.inr ⟨by linarith, hx.2.le⟩

end Shells

/-- Bounding a decreasing power by its value at the inner radius. -/
theorem shell_power_integral_le {a b γ : ℝ} (ha : 0 < a) (hab : a ≤ b) (hγ : γ ≤ 0) :
    (∫ t in Icc a b, t ^ γ) ≤ (b - a) * a ^ γ := by
  have hcont : ContinuousOn (fun t : ℝ => t ^ γ) (Icc a b) :=
    continuousOn_id.rpow_const fun t ht => Or.inl (ha.trans_le ht.1).ne'
  have hInt : IntegrableOn (fun t : ℝ => t ^ γ) (Icc a b) :=
    hcont.integrableOn_compact isCompact_Icc
  calc
    _ ≤ ∫ _ : ℝ in Icc a b, a ^ γ := by
      apply setIntegral_mono_on hInt (continuousOn_const.integrableOn_compact isCompact_Icc)
        measurableSet_Icc
      intro t ht
      exact Real.rpow_le_rpow_of_nonpos ha ht.1 hγ
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_const, smul_eq_mul]

section Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The radial integration of a power over a set of radii, with the
dimension-dependent exponent canceled against the polar Jacobian. -/
theorem radial_power_eq (x : E) {A : Set ℝ} (hA : MeasurableSet A) (β : ℝ) :
    (∫ z in {z : E | dist z x ∈ A}, (dist z x) ^ (β - (Module.finrank ℝ E : ℝ)) ∂μ) =
      μ.toSphere.real univ * ∫ t in Ioi (0 : ℝ) ∩ A, t ^ (β - 1) := by
  let n := Module.finrank ℝ E
  let f : ℝ → ℝ := A.indicator (fun t => t ^ (β - (n : ℝ)))
  have hn : 1 ≤ n := Module.finrank_pos
  have hleft :
      (∫ z in {z : E | dist z x ∈ A}, (dist z x) ^ (β - (n : ℝ)) ∂μ) = ∫ z, f ‖z - x‖ ∂μ := by
    have hm : MeasurableSet {z : E | dist z x ∈ A} :=
      (continuous_id.dist continuous_const).measurable hA
    rw [← integral_indicator hm]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : dist z x ∈ A
    · have hzm : z ∈ {z : E | dist z x ∈ A} := hz
      have hz' : ‖z - x‖ ∈ A := by simpa only [dist_eq_norm] using hz
      rw [indicator_of_mem hzm, show f ‖z - x‖ = ‖z - x‖ ^ (β - (n : ℝ)) from indicator_of_mem hz' _,
        dist_eq_norm]
    · have hzm : z ∉ {z : E | dist z x ∈ A} := hz
      have hz' : ‖z - x‖ ∉ A := by simpa only [dist_eq_norm] using hz
      rw [indicator_of_notMem hzm, show f ‖z - x‖ = 0 from indicator_of_notMem hz' _]
  have hright : (∫ t in Ioi (0 : ℝ), t ^ (n - 1) • f t) = ∫ t in Ioi (0 : ℝ) ∩ A, t ^ (β - 1) := by
    have heq (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        t ^ (n - 1) • f t = A.indicator (fun z : ℝ => z ^ (β - 1)) t := by
      by_cases hmem : t ∈ A
      · rw [indicator_of_mem hmem, show f t = t ^ (β - (n : ℝ)) from indicator_of_mem hmem _,
          smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add ht]
        congr 1
        rw [Nat.cast_sub hn, Nat.cast_one]
        ring
      · rw [indicator_of_notMem hmem, show f t = 0 from indicator_of_notMem hmem _, smul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi heq, setIntegral_indicator hA]
  change (∫ z in {z : E | dist z x ∈ A}, (dist z x) ^ (β - (n : ℝ)) ∂μ) = _
  rw [hleft, integral_sub_right_eq_self (fun z : E => f ‖z‖) x, integral_fun_norm_addHaar]
  simp only [nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, ← μ.toSphere_real_apply_univ]
  simpa only [smul_eq_mul] using congrArg (μ.toSphere.real univ * ·) hright

theorem shell_radial_power_eq (x : E) {a b β : ℝ} (ha : 0 < a) :
    (∫ z in shell x a b, (dist z x) ^ (β - (Module.finrank ℝ E : ℝ)) ∂μ) =
      μ.toSphere.real univ * ∫ t in Icc a b, t ^ (β - 1) := by
  have hsubset : Icc a b ⊆ Ioi (0 : ℝ) := fun _ ht => ha.trans_le ht.1
  simpa only [shell, inter_eq_right.mpr hsubset] using
    radial_power_eq μ x (A := Icc a b) measurableSet_Icc β

/-- The integrable radial powers used at the near-center singularity and
for the lower derivatives of the potential. -/
theorem ball_radial_power_eq (x : E) {r β : ℝ} (hr : 0 ≤ r) (hβ : 0 < β) :
    (∫ z in ball x r, (dist z x) ^ (β - (Module.finrank ℝ E : ℝ)) ∂μ) =
      μ.toSphere.real univ * (r ^ β / β) := by
  have hpolar := radial_power_eq μ x (A := Iio r) measurableSet_Iio β
  have hset : Ioi (0 : ℝ) ∩ Iio r = Ioo 0 r := rfl
  rw [hset, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr,
    integral_rpow (Or.inl (by linarith)), sub_add_cancel, Real.zero_rpow hβ.ne', sub_zero] at hpolar
  exact hpolar

theorem integrableOn_ball_radial_power (x : E) {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) :
    IntegrableOn (fun z : E => (dist z x) ^ (β - (Module.finrank ℝ E : ℝ))) (ball x r) μ := by
  have hball : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hmass : 0 < μ.toSphere.real univ := by
    rw [μ.toSphere_real_apply_univ]
    exact mul_pos (Nat.cast_pos.mpr Module.finrank_pos) hball
  have hright : 0 < μ.toSphere.real univ * (r ^ β / β) :=
    mul_pos hmass (div_pos (Real.rpow_pos_of_pos hr β) hβ)
  by_contra h
  have hpolar := ball_radial_power_eq μ x hr.le hβ
  rw [integral_undef h] at hpolar
  exact (ne_of_gt hright) hpolar.symm

theorem shell_radial_power_le (x : E) {a b β : ℝ} (ha : 0 < a) (hab : a ≤ b) (hβ : β ≤ 1) :
    (∫ z in shell x a b, (dist z x) ^ (β - (Module.finrank ℝ E : ℝ)) ∂μ) ≤
      μ.toSphere.real univ * ((b - a) * a ^ (β - 1)) := by
  rw [shell_radial_power_eq μ x ha]
  exact mul_le_mul_of_nonneg_left (shell_power_integral_le ha hab (sub_nonpos.mpr hβ))
    ENNReal.toReal_nonneg

theorem shell_radial_power_tail_le (x : E) {a b β : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hβ : β < 0) :
    (∫ z in shell x a b, (dist z x) ^ (β - (Module.finrank ℝ E : ℝ)) ∂μ) ≤
      μ.toSphere.real univ * (a ^ β / (-β)) := by
  have hout : (0 : ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    intro h
    exact ha.not_ge h.1
  rw [shell_radial_power_eq μ x ha, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab,
    integral_rpow (Or.inr ⟨by linarith, hout⟩), sub_add_cancel]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  rw [show (b ^ β - a ^ β) / β = (a ^ β - b ^ β) / (-β) by
    field_simp [hβ.ne']
    ring]
  exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (ha.le.trans hab) β))
    (neg_nonneg.mpr hβ.le)

omit [Nontrivial E] in
private theorem integrableOn_shell_power (x : E) {a b p : ℝ} (ha : 0 < a) :
    IntegrableOn (fun z : E => (dist z x) ^ p) (shell x a b) μ := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have hcompact : IsCompact (shell x a b) :=
    (isCompact_closedBall x b).of_isClosed_subset
      (isClosed_Icc.preimage (continuous_id.dist continuous_const))
      (fun _ hz => hz.2)
  have hc : ContinuousOn (fun z : E => (dist z x) ^ p) (shell x a b) :=
    (continuous_id.dist continuous_const).continuousOn.rpow_const fun _ hz =>
      Or.inl (ha.trans_le hz.1).ne'
  exact hc.integrableOn_compact hcompact

/-- The weighted measure of the part lost on translating an annulus. Set
`β = 0` for the absolute Hessian kernel or use the Hölder exponent for the
kernel times the canceled data increment. -/
theorem annulus_sdiff_radial_power_le {x y : E} {r R q β : ℝ} (hx : dist x y ≤ q)
    (hr : 0 < r) (hsep : r + q < R - q) (hβ : β ≤ 1) :
    (∫ z in annulus x r R \ annulus y r R,
      (dist z x) ^ (β - (Module.finrank ℝ E : ℝ)) ∂μ) ≤
      μ.toSphere.real univ * (q * (r ^ (β - 1) + (R - q) ^ (β - 1))) := by
  let f (z : E) := (dist z x) ^ (β - (Module.finrank ℝ E : ℝ))
  have hq : 0 ≤ q := dist_nonneg.trans hx
  have hR : 0 < R - q := by linarith
  have hinner : IntegrableOn f (shell x r (r + q)) μ := integrableOn_shell_power μ x hr
  have houter : IntegrableOn f (shell x (R - q) R) μ := integrableOn_shell_power μ x hR
  have hdisj : Disjoint (shell x r (r + q)) (shell x (R - q) R) := by
    refine disjoint_left.2 fun z hi ho => ?_
    exact hsep.not_ge (ho.1.trans hi.2)
  have hmono := setIntegral_mono_set (hinner.union houter)
    (Filter.Eventually.of_forall (fun z : E => Real.rpow_nonneg (dist_nonneg : 0 ≤ dist z x) _))
    (Filter.Eventually.of_forall (annulus_sdiff_subset_shells (r := r) (R := R) hx))
  calc
    _ ≤ ∫ z in shell x r (r + q) ∪ shell x (R - q) R, f z ∂μ := hmono
    _ = (∫ z in shell x r (r + q), f z ∂μ) + ∫ z in shell x (R - q) R, f z ∂μ :=
      setIntegral_union hdisj (measurableSet_shell x (R - q) R) hinner houter
    _ ≤ μ.toSphere.real univ * ((r + q - r) * r ^ (β - 1)) +
        μ.toSphere.real univ * ((R - (R - q)) * (R - q) ^ (β - 1)) :=
      add_le_add (shell_radial_power_le μ x hr (le_add_of_nonneg_right hq) hβ)
        (shell_radial_power_le μ x hR (sub_le_self _ hq) hβ)
    _ = _ := by ring

end Polar

end SchauderNewtonAnnuli

end

section

open InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace SchauderNewtonHessianBound

open SchauderNewtonMass SchauderNewtonKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The Hessian of the softened kernel divided by the surface area. -/
noncomputable def normalizedHessian (ε : ℝ) (z : E) : E [×2]→L[ℝ] ℝ :=
  (surfaceArea E)⁻¹ • iteratedFDeriv ℝ 2 (softenedKernel (Module.finrank ℝ E : ℝ) ε) z

omit [Nontrivial E] in
theorem continuous_normalizedHessian {ε : ℝ} (hε : 0 < ε) :
    Continuous (normalizedHessian ε : E → E [×2]→L[ℝ] ℝ) := by
  let d := (Module.finrank ℝ E : ℝ)
  have hK : ContDiff ℝ 2 (softenedKernel d ε : E → ℝ) :=
    (contDiff_infty.mp (softenedKernel_contDiff d hε)) 2
  change Continuous (fun z : E => (surfaceArea E)⁻¹ • iteratedFDeriv ℝ 2 (softenedKernel d ε) z)
  exact (continuous_const : Continuous (fun _ : E => (surfaceArea E)⁻¹)).smul
    (hK.continuous_iteratedFDeriv (m := 2) le_rfl)

/-- Removing the datum at the center makes the Hessian integrable with a
uniform bound as the softening parameter tends to zero. -/
theorem residual_hessian_integral_le {F : E → ℝ} {α L : ℝ}
    (hα : 0 < α) (hL : 0 ≤ L)
    (hHolder : ∀ x y : E, ‖F x - F y‖ ≤ L * dist x y ^ α)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) (x : E) :
    ‖∫ z in ball (0 : E) R, (F (x - z) - F x) • normalizedHessian ε z ∂volume‖ ≤
      L * ((Module.finrank ℝ E : ℝ) + 1) * (R ^ α / α) := by
  let d := (Module.finrank ℝ E : ℝ)
  let σ := surfaceArea E
  let μ := (volume : Measure E).restrict (ball 0 R)
  let C := L * (d + 1) * σ⁻¹
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hσ : 0 < σ := surfaceArea_pos
  have htI : Integrable (fun z : E => ‖z‖ ^ (α - d)) μ := by
    simpa only [d, μ, IntegrableOn, dist_zero_right] using
      SchauderNewtonAnnuli.integrableOn_ball_radial_power (volume : Measure E)
        (0 : E) hR hα
  have htEq : (∫ z : E, ‖z‖ ^ (α - d) ∂μ) = σ * (R ^ α / α) := by
    simpa only [μ, d, dist_zero_right, Measure.toSphere_real_apply_univ, σ, surfaceArea] using
      SchauderNewtonAnnuli.ball_radial_power_eq (volume : Measure E) (0 : E) hR.le hα
  have ha : ∀ᵐ z : E ∂μ, z ≠ 0 :=
    ((volume : Measure E).ae_ne (0 : E)).filter_mono (ae_mono Measure.restrict_le_self)
  have hbound : ∀ᵐ z : E ∂μ, ‖(F (x - z) - F x) • normalizedHessian ε z‖ ≤
        C * ‖z‖ ^ (α - d) := by
    filter_upwards [ha] with z hz
    have hdata := hHolder (x - z) x
    rw [dist_eq_norm, show x - z - x = -z by abel, norm_neg] at hdata
    have hk : ‖normalizedHessian ε z‖ ≤ σ⁻¹ * ((d + 1) * ‖z‖ ^ (-d)) := by
      change ‖σ⁻¹ • iteratedFDeriv ℝ 2 (softenedKernel d ε) z‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ]
      exact mul_le_mul_of_nonneg_left
        (softenedKernel_hessian_norm_le_exterior hd hε hz) (inv_nonneg.mpr hσ.le)
    rw [norm_smul]
    calc
      _ ≤ (L * ‖z‖ ^ α) * (σ⁻¹ * ((d + 1) * ‖z‖ ^ (-d))) :=
        mul_le_mul hdata hk (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [sub_eq_add_neg, Real.rpow_add (norm_pos_iff.mpr hz)]
        dsimp [C]
        ring
  calc
    _ ≤ ∫ z : E, C * ‖z‖ ^ (α - d) ∂μ :=
      norm_integral_le_of_norm_le (htI.const_mul C) hbound
    _ = _ := by
      rw [integral_const_mul, htEq]
      dsimp [C, d]
      field_simp [hσ.ne']

/-- The norm of the centered mean is at most the reciprocal dimension. -/
theorem normalized_hessian_mean_norm_le {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    ‖∫ z in ball (0 : E) R, normalizedHessian ε z ∂volume‖ ≤
      1 / (Module.finrank ℝ E : ℝ) := by
  let d : ℝ := Module.finrank ℝ E
  let σ := surfaceArea E
  let μ := (volume : Measure E).restrict (ball 0 R)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hI : Integrable (normalizedHessian ε : E → E [×2]→L[ℝ] ℝ) μ :=
    ((continuous_normalizedHessian hε).continuousOn.integrableOn_compact
      (μ := volume) (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ m
  have hL : (∫ z, L (normalizedHessian ε z) ∂μ) =
      L (∫ z, normalizedHessian ε z ∂μ) := L.integral_comp_comm hI
  change ‖L (∫ z, normalizedHessian ε z ∂μ)‖ ≤ _
  rw [← hL]
  have hm : (![m 0, m 1] : Fin 2 → E) = m := by
    funext i
    fin_cases i <;> rfl
  change ‖∫ z in ball (0 : E) R, (normalizedHessian ε z) m ∂volume‖ ≤ _
  rw [← hm]
  simp only [normalizedHessian, smul_apply, smul_eq_mul]
  rw [SchauderNewtonHessianMean.integral_softened_hessian_ball hε hR.le]
  let P := massProfile (Module.finrank ℝ E) ε R
  have hP : 0 ≤ P := by dsimp [P, massProfile]; positivity
  change ‖(⟪m 0, m 1⟫_ℝ / d) * P‖ ≤ _
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hP,
    abs_div, abs_of_pos hd]
  calc
    _ ≤ ((‖m 0‖ * ‖m 1‖) / d) * P :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) hd.le) hP
    _ ≤ (‖m 0‖ * ‖m 1‖) / d :=
      mul_le_of_le_one_right (by positivity) (massProfile_le_one ε hR)
    _ = _ := by simp [Fin.prod_univ_two]; ring

end SchauderNewtonHessianBound

end

section

open Filter InnerProductSpace Set
open scoped Interval RealInnerProductSpace Topology
open SchauderNewtonKernel

namespace SchauderNewtonLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def uncurryBi (L : E →L[ℝ] E →L[ℝ] ℝ) : E [×2]→L[ℝ] ℝ :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) ℝ).symm
    ((continuousMultilinearCurryFin1 ℝ E ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp L)

private theorem uncurryBi_apply (L : E →L[ℝ] E →L[ℝ] ℝ) (m : Fin 2 → E) :
    uncurryBi L m = L (m 0) (m 1) := rfl

/-- The Hessian tensor as a function of a substituted squared radius. -/
noncomputable def radiusHessian (d s : ℝ) (x : E) : E [×2]→L[ℝ] ℝ :=
  s ^ (-d / 2) • uncurryBi (innerSL ℝ) -
    (d * s ^ (-d / 2 - 1)) • uncurryBi ((innerSL ℝ x).smulRight (innerSL ℝ x))

/-- The unsoftened Newtonian gradient away from the origin. -/
noncomputable def newtonGradient (d : ℝ) (x : E) : E →L[ℝ] ℝ :=
  (‖x‖ ^ (2 : ℕ)) ^ (-d / 2) • innerSL ℝ x

/-- The unsoftened Newtonian Hessian as an operator-valued function. -/
noncomputable def newtonHessian (d : ℝ) (x : E) : E [×2]→L[ℝ] ℝ :=
  radiusHessian d (‖x‖ ^ 2) x

/-- Evaluation of the Hessian tensor on a pair of directions. -/
theorem radiusHessian_apply (d s : ℝ) (x u v : E) :
    radiusHessian d s x ![u, v] = s ^ (-d / 2) * ⟪u, v⟫_ℝ -
      d * s ^ (-d / 2 - 1) * ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ := by
  simp only [radiusHessian, sub_apply, smul_apply, uncurryBi_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, innerSL_apply_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  change s ^ (-d / 2) * ⟪u, v⟫_ℝ -
    (d * s ^ (-d / 2 - 1)) * (⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ) = _
  ring

/-- The softened Hessian is the same tensor at the softened squared radius. -/
theorem softenedKernel_hessian_eq_tensor (d : ℝ) {ε : ℝ} (hε : 0 < ε) (x : E) :
    iteratedFDeriv ℝ 2 (softenedKernel d ε) x = radiusHessian d (ε ^ 2 + ‖x‖ ^ 2) x := by
  ext m : 1
  have hm : m = ![m 0, m 1] := by funext i; fin_cases i <;> rfl
  rw [hm, softenedKernel_hessian_apply d hε, radiusHessian_apply]

omit [InnerProductSpace ℝ E] in
private theorem radius_tendsto_zero (x : E) :
    Tendsto (fun ε : ℝ => ε ^ 2 + ‖x‖ ^ 2) (𝓝[>] 0) (𝓝 (‖x‖ ^ (2 : ℕ))) := by
  have hC : Continuous (fun ε : ℝ => ε ^ 2 + ‖x‖ ^ 2) := by fun_prop
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using
    (hC.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

omit [InnerProductSpace ℝ E] in
/-- The softened kernel converges in value at every nonzero point. -/
theorem softenedKernel_tendsto_value (d : ℝ) {x : E} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ => softenedKernel d ε x) (𝓝[>] 0) (𝓝 (softenedKernel d 0 x)) := by
  have hs : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
  have hP := (primitive_power_deriv (-d / 2) hs).continuousAt.tendsto.comp (radius_tendsto_zero x)
  have h := tendsto_const_nhds (x := (1 / 2 : ℝ)) |>.mul hP
  simpa only [softenedKernel, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, Function.comp_apply] using h

/-- The softened gradient converges in operator norm at every nonzero point. -/
theorem softenedKernel_tendsto_gradient (d : ℝ) {x : E} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ => fderiv ℝ (softenedKernel d ε) x) (𝓝[>] 0)
      (𝓝 (newtonGradient d x)) := by
  have hs : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
  have hC := (Real.continuousAt_rpow_const (‖x‖ ^ 2) (-d / 2) (Or.inl hs.ne')).tendsto
    |>.comp (radius_tendsto_zero x)
  have hE : (fun ε : ℝ => fderiv ℝ (softenedKernel d ε) x) =ᶠ[𝓝[>] 0]
      fun ε : ℝ => (ε ^ 2 + ‖x‖ ^ 2) ^ (-d / 2) • innerSL ℝ x := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact softenedKernel_fderiv d hε x
  exact (tendsto_congr' hE).mpr (hC.smul tendsto_const_nhds)

private theorem continuousAt_radiusHessian (d : ℝ) (x : E) {s : ℝ} (hs : 0 < s) :
    ContinuousAt (fun r : ℝ => radiusHessian d r x) s := by
  change ContinuousAt (fun r : ℝ => r ^ (-d / 2) • uncurryBi (innerSL ℝ) -
    (d * r ^ (-d / 2 - 1)) • uncurryBi ((innerSL ℝ x).smulRight (innerSL ℝ x))) s
  refine ((Real.continuousAt_rpow_const _ _ (Or.inl hs.ne')).smul continuousAt_const).sub ?_
  exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inl hs.ne'))).smul continuousAt_const

/-- At every nonzero point the softened Hessian converges in multilinear
operator norm, to the explicit unsoftened tensor. -/
theorem softenedKernel_tendsto_hessian (d : ℝ) {x : E} (hx : x ≠ 0) :
    Tendsto (fun ε : ℝ => iteratedFDeriv ℝ 2 (softenedKernel d ε) x) (𝓝[>] 0)
      (𝓝 (newtonHessian d x)) := by
  have hs : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
  have hC := (continuousAt_radiusHessian d x hs).tendsto.comp (radius_tendsto_zero x)
  have hE : (fun ε : ℝ => iteratedFDeriv ℝ 2 (softenedKernel d ε) x) =ᶠ[𝓝[>] 0]
      fun ε : ℝ => radiusHessian d (ε ^ 2 + ‖x‖ ^ 2) x := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact softenedKernel_hessian_eq_tensor d hε x
  exact (tendsto_congr' hE).mpr hC

/-- Uniform exterior norm of the unsoftened gradient. -/
theorem newtonGradient_norm_le {d : ℝ} (hd : 0 ≤ d) {x : E} (hx : x ≠ 0) :
    ‖newtonGradient d x‖ ≤ ‖x‖ ^ (1 - d) := by
  apply le_of_tendsto (softenedKernel_tendsto_gradient d hx).norm
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact softenedKernel_fderiv_norm_le hd hε hx

/-- Uniform exterior norm of the unsoftened Hessian. -/
theorem newtonHessian_norm_le {d : ℝ} (hd : 0 ≤ d) {x : E} (hx : x ≠ 0) :
    ‖newtonHessian d x‖ ≤ (d + 1) * ‖x‖ ^ (-d) := by
  apply le_of_tendsto (softenedKernel_tendsto_hessian d hx).norm
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact softenedKernel_hessian_norm_le_exterior hd hε hx

omit [InnerProductSpace ℝ E] in
/-- The unsoftened value is dominated by the Newtonian power on the cutoff
ball. The two-dimensional logarithmic case is treated separately. -/
theorem newtonValue_norm_le {d : ℝ} (hd : 2 < d) {x : E}
    (hx : x ≠ 0) (hR : ‖x‖ < 4) :
    ‖softenedKernel d 0 x‖ ≤ ‖x‖ ^ (2 - d) / (d - 2) := by
  have hs : 0 < ‖x‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx) _
  have hq : 0 < (4 - ‖x‖) * (4 + ‖x‖) := mul_pos (sub_pos.mpr hR) (by positivity)
  have hsmall : ‖x‖ ^ 2 < 16 := by nlinarith
  have hLimit := (Real.continuousAt_rpow_const (‖x‖ ^ 2) (1 - d / 2) (Or.inl hs.ne')).tendsto
    |>.comp (radius_tendsto_zero x)
  have hPower : (‖x‖ ^ (2 : ℕ)) ^ (1 - d / 2) = ‖x‖ ^ (2 - d) := by
    rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
    push_cast
    rw [show (2 : ℝ) * (1 - d / 2) = 2 - d by ring]
  have hRight : Tendsto (fun ε : ℝ => (ε ^ 2 + ‖x‖ ^ 2) ^ (1 - d / 2) / (d - 2))
      (𝓝[>] 0) (𝓝 (‖x‖ ^ (2 - d) / (d - 2))) := by
    rw [← hPower]
    exact hLimit.div_const _
  apply le_of_tendsto_of_tendsto (softenedKernel_tendsto_value d hx).norm hRight
  have hR' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 + ‖x‖ ^ 2 < 16 :=
    (radius_tendsto_zero x).eventually_mem (Iio_mem_nhds hsmall)
  filter_upwards [self_mem_nhdsWithin, hR'] with ε hε heR
  exact softenedKernel_value_norm_le hd hε x heR.le

omit [InnerProductSpace ℝ E] in
/-- Both the softened and unsoftened logarithmic kernels are dominated by
`4 / ‖x‖` on the cutoff ball. -/
theorem logarithmicValue_norm_le (ε : ℝ) {x : E} (hx : x ≠ 0) (hR : ε ^ 2 + ‖x‖ ^ 2 ≤ 16) :
    ‖softenedKernel 2 ε x‖ ≤ 4 / ‖x‖ := by
  let s := ε ^ 2 + ‖x‖ ^ 2
  let a := Real.sqrt s
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs : 0 < s := by dsimp [s]; positivity
  have ha : 0 < a := Real.sqrt_pos.2 hs
  have hsa : a ^ 2 = s := Real.sq_sqrt hs.le
  have hxa : ‖x‖ ≤ a := by
    rw [← Real.sqrt_sq (norm_nonneg x)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg ε))
  have ha4 : a ≤ 4 := by nlinarith [hsa]
  have hform : softenedKernel 2 ε x = Real.log (a / 4) := by
    change (1 / 2 : ℝ) * (∫ t in 16..s, t ^ (-(2 : ℝ) / 2)) = _
    rw [show -(2 : ℝ) / 2 = -1 by norm_num]
    simp_rw [Real.rpow_neg_one]
    rw [integral_inv_of_pos (by norm_num) hs, ← hsa, show (16 : ℝ) = 4 ^ 2 by norm_num,
      ← div_pow, Real.log_pow]
    ring
  have hq : 0 < a / 4 := by positivity
  have hq1 : a / 4 ≤ 1 := div_le_one_of_le₀ ha4 (by norm_num)
  rw [hform, Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos hq.le hq1), ← Real.log_inv,
    inv_div]
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans
    ((sub_le_self _ zero_le_one).trans (div_le_div_of_nonneg_left (by norm_num) hxnorm hxa))

/-- A convex region separated from the singularity inherits the uniform
third-derivative Lipschitz estimate for the limiting Hessian. -/
theorem newtonHessian_sub_le {d r : ℝ} (hd : 0 ≤ d) (hr : 0 < r)
    {S : Set E} (hS : Convex ℝ S) (hAway : ∀ z ∈ S, r ≤ ‖z‖)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    ‖newtonHessian d x - newtonHessian d y‖ ≤ d * (d + 5) * r ^ (-d - 1) * dist x y := by
  have hne (z : E) (hz : z ∈ S) : z ≠ 0 := norm_pos_iff.mp (hr.trans_le (hAway z hz))
  have ht := ((softenedKernel_tendsto_hessian d (hne x hx)).sub
    (softenedKernel_tendsto_hessian d (hne y hy))).norm
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hDifferentiable (z : E) : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 (softenedKernel d ε)) z := by
    apply (softenedKernel_contDiff d hε).contDiffAt.differentiableAt_iteratedFDeriv
    rw [← WithTop.coe_natCast]
    exact WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 2)
  have hNorm (z : E) (hz : z ∈ S) : ‖fderiv ℝ (iteratedFDeriv ℝ 2 (softenedKernel d ε)) z‖ ≤
      d * (d + 5) * r ^ (-d - 1) := by
    rw [norm_fderiv_iteratedFDeriv]
    exact (softenedKernel_third_norm_le_exterior hd hε (hne z hz)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr (hAway z hz) (by linarith)) (by positivity))
  rw [dist_eq_norm]
  exact hS.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hDifferentiable z) hNorm hy hx

end SchauderNewtonLimit

end

section

open Filter MeasureTheory
open scoped Topology

namespace SchauderNewtonLimits

variable {E V : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If the kernels converge under an integrable Hölder-weighted envelope, the
residual convolutions converge uniformly in their centers. The envelope is
applied after subtraction of the value at the center. -/
theorem tendstoUniformly_residual
    {μ : Measure E} {l : Filter ℝ} [l.IsCountablyGenerated]
    {α L : ℝ} (hα : 0 ≤ α) (hL : 0 ≤ L) {F : E → ℝ} (hF : Continuous F)
    (hHolder : ∀ x y : E, ‖F x - F y‖ ≤ L * dist x y ^ α)
    {K : ℝ → E → V} {k : E → V} {bound : E → ℝ} (hInt : Integrable bound μ)
    (hKm : ∀ᶠ ε in l, AEStronglyMeasurable (K ε) μ) (hkm : AEStronglyMeasurable k μ)
    (hDom : ∀ᶠ ε in l, ∀ᵐ z ∂μ, ‖K ε z‖ * ‖z‖ ^ α ≤ bound z)
    (hdom : ∀ᵐ z ∂μ, ‖k z‖ * ‖z‖ ^ α ≤ bound z)
    (hConv : ∀ᵐ z ∂μ, Tendsto (fun ε => K ε z) l (𝓝 (k z))) :
    TendstoUniformly (fun ε x => ∫ z, (F (x - z) - F x) • K ε z ∂μ)
      (fun x => ∫ z, (F (x - z) - F x) • k z ∂μ) l := by
  let weight (z : E) := ‖z‖ ^ α
  let residual (x z : E) := F (x - z) - F x
  let rate (ε : ℝ) := ∫ z, ‖K ε z - k z‖ * weight z ∂μ
  have hweight : Continuous weight := continuous_norm.rpow_const (fun _ => Or.inr hα)
  have hweight_nonneg (z : E) : 0 ≤ weight z := Real.rpow_nonneg (norm_nonneg _) _
  have hRes (x z : E) : ‖residual x z‖ ≤ L * weight z := by
    have h := hHolder (x - z) x
    rw [dist_eq_norm, show x - z - x = -z by abel, norm_neg] at h
    exact h
  have hResC (x : E) : Continuous (residual x) :=
    (hF.comp (continuous_const.sub continuous_id)).sub continuous_const
  have hErrM : ∀ᶠ ε in l, AEStronglyMeasurable (fun z => ‖K ε z - k z‖ * weight z) μ :=
    hKm.mono fun ε hmeas => (hmeas.sub hkm).norm.mul hweight.aestronglyMeasurable
  have hErrDom : ∀ᶠ ε in l, ∀ᵐ z ∂μ, ‖K ε z - k z‖ * weight z ≤ bound z + bound z := by
    filter_upwards [hDom] with ε hε
    filter_upwards [hε, hdom] with z hz hz'
    calc
      _ ≤ (‖K ε z‖ + ‖k z‖) * weight z :=
        mul_le_mul_of_nonneg_right (norm_sub_le _ _) (hweight_nonneg z)
      _ = ‖K ε z‖ * weight z + ‖k z‖ * weight z := add_mul _ _ _
      _ ≤ _ := add_le_add hz hz'
  have hRate : Tendsto rate l (𝓝 0) := by
    have hlim : ∀ᵐ z ∂μ, Tendsto (fun ε => ‖K ε z - k z‖ * weight z) l (𝓝 0) := by
      filter_upwards [hConv] with z hz
      have hconst : Tendsto (fun _ : ℝ => k z) l (𝓝 (k z)) := tendsto_const_nhds
      simpa only [sub_self, norm_zero, zero_mul] using ((hz.sub hconst).norm.mul_const (weight z))
    have hb : ∀ᶠ ε in l, ∀ᵐ z ∂μ, ‖‖K ε z - k z‖ * weight z‖ ≤ bound z + bound z := by
      filter_upwards [hErrDom] with ε hε
      filter_upwards [hε] with z hz
      rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hweight_nonneg z))]
    have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun z => bound z + bound z) hErrM hb (hInt.add hInt) hlim
    simpa only [integral_zero] using h
  apply Metric.tendstoUniformly_iff.2
  intro η hη
  have hT : Tendsto (fun ε => L * rate ε) l (𝓝 0) := by simpa using hRate.const_mul L
  have hsmall : ∀ᶠ ε in l, L * rate ε < η := hT.eventually (Iio_mem_nhds hη)
  filter_upwards [hKm, hDom, hErrM, hErrDom, hsmall] with ε hεM hεD hεErrM hεErrD hεSmall
  intro x
  have hIntegrable {H : E → V} (hHm : AEStronglyMeasurable H μ)
      (hHd : ∀ᵐ z ∂μ, ‖H z‖ * weight z ≤ bound z) :
      Integrable (fun z => residual x z • H z) μ := by
    apply (hInt.const_mul L).mono' ((hResC x).aestronglyMeasurable.smul hHm)
    filter_upwards [hHd] with z hz
    change ‖residual x z • H z‖ ≤ L * bound z
    rw [norm_smul]
    calc
      _ ≤ (L * weight z) * ‖H z‖ := mul_le_mul_of_nonneg_right (hRes x z) (norm_nonneg _)
      _ = L * (‖H z‖ * weight z) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hz hL
  have hErrInt : Integrable (fun z => ‖K ε z - k z‖ * weight z) μ := by
    apply (hInt.add hInt).mono' hεErrM
    filter_upwards [hεErrD] with z hz
    rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hweight_nonneg z))]
  have hbound : ‖(∫ z, residual x z • K ε z ∂μ) - ∫ z, residual x z • k z ∂μ‖ ≤ L * rate ε := by
    rw [← integral_sub (hIntegrable hεM hεD) (hIntegrable hkm hdom)]
    simp_rw [← smul_sub]
    refine (norm_integral_le_of_norm_le (hErrInt.const_mul L) (.of_forall fun z => ?_)).trans_eq ?_
    · rw [norm_smul]
      calc
        _ ≤ (L * weight z) * ‖K ε z - k z‖ := mul_le_mul_of_nonneg_right (hRes x z) (norm_nonneg _)
        _ = _ := by ring
    · exact integral_const_mul _ _
  rw [dist_comm, dist_eq_norm]
  exact hbound.trans_lt hεSmall

end SchauderNewtonLimits

end

section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace SchauderNewtonHessianLimit

open SchauderNewtonHessianBound SchauderNewtonMass SchauderNewtonLimit SchauderNewtonKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The normalized unsoftened Hessian. -/
noncomputable def normalizedLimitHessian (z : E) : E [×2]→L[ℝ] ℝ :=
  (surfaceArea E)⁻¹ • newtonHessian (Module.finrank ℝ E : ℝ) z

/-- The actual regularized Hessian residual converges in operator norm,
uniformly in the center for each fixed integration radius. -/
theorem tendstoUniformly_hessian_residual
    {F : E → ℝ} (hF : Continuous F) {α L R : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    (hR : 0 < R) (hHolder : ∀ x y : E, ‖F x - F y‖ ≤ L * dist x y ^ α) :
    TendstoUniformly
      (fun ε x => ∫ z in ball (0 : E) R, (F (x - z) - F x) • normalizedHessian ε z ∂volume)
      (fun x => ∫ z in ball (0 : E) R, (F (x - z) - F x) • normalizedLimitHessian z ∂volume)
      (𝓝[Set.Ioi 0] (0 : ℝ)) := by
  classical
  let μ := (volume : Measure E).restrict (ball 0 R)
  let σ := surfaceArea E
  let d : ℝ := Module.finrank ℝ E
  let b (z : E) := (σ⁻¹ * (d + 1)) * ‖z‖ ^ (α - d)
  let K : ℝ → E → E [×2]→L[ℝ] ℝ := normalizedHessian
  let k : E → E [×2]→L[ℝ] ℝ := normalizedLimitHessian
  have hσ : 0 < σ := surfaceArea_pos
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hAvoid : ∀ᵐ z : E ∂μ, z ≠ 0 :=
    ((volume : Measure E).ae_ne (0 : E)).filter_mono (ae_mono Measure.restrict_le_self)
  have hb : Integrable b μ := by
    have h : Integrable (fun z : E => ‖z‖ ^ (α - d)) μ := by
      simpa only [μ, d, IntegrableOn, dist_zero_right] using
        SchauderNewtonAnnuli.integrableOn_ball_radial_power (volume : Measure E) (0 : E) hR hα
    exact h.const_mul _
  have hKc : ∀ᶠ ε in 𝓝[Set.Ioi 0] (0 : ℝ), AEStronglyMeasurable (K ε) μ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (continuous_normalizedHessian hε).aestronglyMeasurable
  have hConv : ∀ᵐ z ∂μ, Tendsto (fun ε => K ε z) (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 (k z)) := by
    filter_upwards [hAvoid] with z hz
    exact (softenedKernel_tendsto_hessian d hz).const_smul σ⁻¹
  let Kpos (ε : ℝ) := if 0 < ε then K ε else K 1
  have hPos (ε : ℝ) : AEStronglyMeasurable (Kpos ε) μ := by
    by_cases hε : 0 < ε
    · simpa only [Kpos, if_pos hε] using
        ((continuous_normalizedHessian (E := E) hε).aestronglyMeasurable (μ := μ))
    · simpa only [Kpos, if_neg hε] using
        ((continuous_normalizedHessian (E := E) zero_lt_one).aestronglyMeasurable (μ := μ))
  have hkc : AEStronglyMeasurable k μ := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[Set.Ioi 0] (0 : ℝ)) hPos
    filter_upwards [hConv] with z hz
    apply hz.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    change K ε z = (if 0 < ε then K ε else K 1) z
    rw [if_pos hε']
  have hdomK : ∀ᶠ ε in 𝓝[Set.Ioi 0] (0 : ℝ), ∀ᵐ z ∂μ, ‖K ε z‖ * ‖z‖ ^ α ≤ b z := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [hAvoid] with z hz
    change ‖σ⁻¹ • iteratedFDeriv ℝ 2 (softenedKernel d ε) z‖ * ‖z‖ ^ α ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hσ.le]
    calc
      _ ≤ (σ⁻¹ * ((d + 1) * ‖z‖ ^ (-d))) * ‖z‖ ^ α :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (softenedKernel_hessian_norm_le_exterior hd hε hz)
            (inv_nonneg.mpr hσ.le)) (by positivity)
      _ = _ := by
        dsimp [b]
        rw [sub_eq_add_neg, Real.rpow_add (norm_pos_iff.mpr hz)]
        ring
  have hdomk : ∀ᵐ z ∂μ, ‖k z‖ * ‖z‖ ^ α ≤ b z := by
    filter_upwards [hAvoid] with z hz
    change ‖σ⁻¹ • newtonHessian d z‖ * ‖z‖ ^ α ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg hσ.le]
    calc
      _ ≤ (σ⁻¹ * ((d + 1) * ‖z‖ ^ (-d))) * ‖z‖ ^ α :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (newtonHessian_norm_le hd hz)
            (inv_nonneg.mpr hσ.le)) (by positivity)
      _ = _ := by
        dsimp [b]
        rw [sub_eq_add_neg, Real.rpow_add (norm_pos_iff.mpr hz)]
        ring
  exact SchauderNewtonLimits.tendstoUniformly_residual hα.le hL hF hHolder hb hKc hkc
    hdomK hdomk hConv

end SchauderNewtonHessianLimit

end

section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

namespace SchauderNewtonConvolution

section Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Scalar convolution with the kernel in the displacement variable. -/
noncomputable def convolution (F K : E → ℝ) (x : E) : ℝ :=
  ∫ y : E, F y * K (x - y) ∂volume

private theorem integral_subtype_eq_full {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {S : Set E} (hS : MeasurableSet S) (g : E → G)
    (hg : ∀ y ∉ S, g y = 0) :
    (∫ y : S, g (y : E) ∂(volume : Measure E).comap Subtype.val) =
      ∫ y : E, g y ∂volume := by
  rw [integral_subtype_comap hS g]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero hg

private theorem integrable_smul_compact {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {F : E → ℝ} (hF : Continuous F) (hSupp : HasCompactSupport F)
    {g : E → G} (hg : Continuous g) :
    Integrable (fun y => F y • g y) (volume : Measure E) := by
  apply (hF.smul hg).integrable_of_hasCompactSupport
  apply hSupp.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closure
  intro y hy
  by_contra h
  apply hy
  change F y • g y = 0
  rw [image_eq_zero_of_notMem_tsupport h, zero_smul]

/-- A continuous compactly supported weight permits differentiation of scalar
convolution through every order for which the kernel is continuously differentiable. -/
theorem convolution_differentiation {F K : E → ℝ} (hF : Continuous F)
    (hSupp : HasCompactSupport F) {N : ℕ} (hK : ContDiff ℝ N K) :
    ContDiff ℝ N (convolution F K) ∧
      ∀ n : ℕ, n ≤ N → ∀ x : E,
        Integrable (fun y => F y • iteratedFDeriv ℝ n K (x - y)) (volume : Measure E) ∧
        iteratedFDeriv ℝ n (convolution F K) x =
          ∫ y : E, F y • iteratedFDeriv ℝ n K (x - y) ∂volume := by
  let S := tsupport F
  let μ := (volume : Measure E).comap (Subtype.val : S → E)
  let G (x : E) (y : S) := F (y : E) * K (x - (y : E))
  have hS : MeasurableSet S := isClosed_closure.measurableSet
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hSupp
  have : IsFiniteMeasure μ := by
    constructor
    change (volume : Measure E).comap (Subtype.val : S → E) univ < ∞
    rw [(MeasurableEmbedding.subtype_coe hS).comap_apply, image_univ, Subtype.range_coe]
    exact hSupp.measure_lt_top
  have hTrans (y : S) : ContDiff ℝ N (fun x : E => K (x - (y : E))) :=
    hK.comp (contDiff_id.sub contDiff_const)
  have hSlice (y : S) : ContDiffOn ℝ N (fun x => G x y) (univ : Set E) :=
    (contDiff_const.mul (hTrans y)).contDiffOn
  have hFactor (n : ℕ) (hn : n ≤ N) (x : E) (y : S) :
      iteratedFDeriv ℝ n (fun z => G z y) x =
        F (y : E) • iteratedFDeriv ℝ n K (x - (y : E)) := by
    have ht := ((hTrans y).contDiffAt (x := x)).of_le (Nat.cast_le.mpr hn)
    change iteratedFDeriv ℝ n (fun z : E => F (y : E) • K (z - (y : E))) x = _
    rw [iteratedFDeriv_const_smul_apply' ht, iteratedFDeriv_comp_sub]
  have hJoint (n : ℕ) (hn : n ≤ N) :
      ContinuousOn (fun p : E × S => iteratedFDeriv ℝ n (fun z => G z p.2) p.1)
        ((univ : Set E) ×ˢ (univ : Set S)) := by
    have hWeight : Continuous (fun p : E × S => F (p.2 : E)) :=
      hF.comp (continuous_subtype_val.comp continuous_snd)
    have hShift : Continuous (fun p : E × S => p.1 - (p.2 : E)) :=
      continuous_fst.sub (continuous_subtype_val.comp continuous_snd)
    have hCore := (hK.continuous_iteratedFDeriv (Nat.cast_le.mpr hn)).comp hShift
    exact (hWeight.smul hCore).continuousOn.congr (fun p _ => hFactor n hn p.1 p.2)
  obtain ⟨hSmooth, hDeriv⟩ := SchauderIntegralDeriv.iteratedFDeriv_integral_compact
    isOpen_univ hSlice hJoint (μ := μ)
  have hConv : convolution F K = fun x => ∫ y : S, G x y ∂μ := by
    funext x
    exact (integral_subtype_eq_full hS (fun y => F y * K (x - y))
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_mul])).symm
  refine ⟨?_, ?_⟩
  · rw [hConv]
    exact contDiffOn_univ.mp hSmooth
  · intro n hn x
    have hC : Continuous (fun y : E => iteratedFDeriv ℝ n K (x - y)) :=
      (hK.continuous_iteratedFDeriv (Nat.cast_le.mpr hn)).comp
        (show Continuous (fun y : E => x - y) from continuous_const.sub continuous_id)
    refine ⟨integrable_smul_compact hF hSupp hC, ?_⟩
    rw [hConv, hDeriv n hn x (mem_univ x)]
    calc
      _ = ∫ y : S, F (y : E) • iteratedFDeriv ℝ n K (x - (y : E)) ∂μ :=
        integral_congr_ae (ae_of_all _ (hFactor n hn x))
      _ = _ := integral_subtype_eq_full hS
        (fun y => F y • iteratedFDeriv ℝ n K (x - y))
        (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy, zero_smul])

/-- A smooth kernel gives a smooth convolution with a continuous compactly
supported weight, with an integral formula for every finite-order derivative. -/
theorem convolution_smooth {F K : E → ℝ} (hF : Continuous F)
    (hSupp : HasCompactSupport F) (hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (convolution F K) ∧
      ∀ n : ℕ, ∀ x : E,
        Integrable (fun y => F y • iteratedFDeriv ℝ n K (x - y)) (volume : Measure E) ∧
        iteratedFDeriv ℝ n (convolution F K) x =
          ∫ y : E, F y • iteratedFDeriv ℝ n K (x - y) ∂volume := by
  have h (n : ℕ) := convolution_differentiation hF hSupp ((contDiff_infty.mp hK) n)
  exact ⟨contDiff_infty.mpr (fun n => (h n).1), fun n x => (h n).2 n le_rfl x⟩

/-- The Laplacian acts on the smooth factor of a compactly supported convolution. -/
theorem laplacian_convolution {F K : E → ℝ} (hF : Continuous F)
    (hSupp : HasCompactSupport F) (hK : ContDiff ℝ 2 K) (x : E) :
    Δ (convolution F K) x = ∫ y : E, F y * Δ K (x - y) ∂volume := by
  obtain ⟨hI, hD⟩ := (convolution_differentiation hF hSupp hK).2 2 le_rfl x
  let B := stdOrthonormalBasis ℝ E
  let H (i : Fin (Module.finrank ℝ E)) (y : E) :=
    F y * iteratedFDeriv ℝ 2 K (x - y) ![B i, B i]
  have hHI (i : Fin (Module.finrank ℝ E)) : Integrable (H i) (volume : Measure E) := by
    have he := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ ![B i, B i]).integrable_comp hI
    simpa only [H, ContinuousMultilinearMap.apply_apply, smul_apply,
      smul_eq_mul] using he
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ B]
  calc
    _ = ∑ i, ∫ y : E, H i y ∂volume := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hD, ContinuousMultilinearMap.integral_apply hI]
      simp only [H, smul_apply, smul_eq_mul]
    _ = ∫ y : E, ∑ i, H i y ∂volume :=
      (integral_finsetSum _ (fun i _ => hHI i)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [H, ← Finset.mul_sum, laplacian_eq_iteratedFDeriv_orthonormalBasis _ B]

end Convolution

section Newton

open SchauderNewtonKernel SchauderNewtonMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The regularized Newtonian kernel normalized by the unit sphere's area. -/
noncomputable def regularizedKernel (ε : ℝ) : E → ℝ :=
  (surfaceArea E)⁻¹ • softenedKernel (Module.finrank ℝ E : ℝ) ε

/-- The regularized Newtonian potential of a compactly supported weight. -/
noncomputable def regularizedPotential (F : E → ℝ) (ε : ℝ) : E → ℝ :=
  convolution F (regularizedKernel ε)

theorem regularizedKernel_smooth {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (regularizedKernel (E := E) ε) := by
  unfold regularizedKernel
  exact (softenedKernel_contDiff (Module.finrank ℝ E : ℝ) hε (E := E)).const_smul
    (surfaceArea E)⁻¹

theorem regularizedPotential_smooth {F : E → ℝ} (hF : Continuous F)
    (hSupp : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (regularizedPotential F ε) ∧
      ∀ n : ℕ, ∀ x : E,
        Integrable (fun y => F y • iteratedFDeriv ℝ n (regularizedKernel ε) (x - y))
          (volume : Measure E) ∧
        iteratedFDeriv ℝ n (regularizedPotential F ε) x =
          ∫ y : E, F y • iteratedFDeriv ℝ n (regularizedKernel ε) (x - y) ∂volume :=
  convolution_smooth hF hSupp (regularizedKernel_smooth hε)


/-- The same derivative formula in the displacement variable. -/
theorem regularizedPotential_derivative_displacement {F : E → ℝ} (hF : Continuous F)
    (hSupp : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (regularizedPotential F ε) x =
      ∫ z : E, F (x - z) • iteratedFDeriv ℝ n (regularizedKernel ε) z ∂volume := by
  let _ : (volume : Measure E).IsNegInvariant :=
    ⟨(LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).measurePreserving.map_eq⟩
  rw [((regularizedPotential_smooth hF hSupp hε).2 n x).2]
  simpa only [sub_sub_cancel] using
    (integral_sub_left_eq_self
      (fun z : E => F (x - z) • iteratedFDeriv ℝ n (regularizedKernel ε) z) volume x)

/-- Evaluating the derivative on fixed directions commutes with integration. -/
theorem regularizedPotential_derivative_apply {F : E → ℝ} (hF : Continuous F)
    (hSupp : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x : E) (m : Fin n → E) :
    iteratedFDeriv ℝ n (regularizedPotential F ε) x m =
      ∫ y : E, F y * iteratedFDeriv ℝ n (regularizedKernel ε) (x - y) m ∂volume := by
  obtain ⟨hI, hD⟩ := (regularizedPotential_smooth hF hSupp hε).2 n x
  rw [hD, ContinuousMultilinearMap.integral_apply hI]
  simp only [smul_apply, smul_eq_mul]

/-- At positive regularization the normalization is a constant multiplier of
every derivative of the softened kernel. -/
theorem regularizedKernel_derivative {ε : ℝ} (hε : 0 < ε) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (regularizedKernel ε) x =
      (surfaceArea E)⁻¹ • iteratedFDeriv ℝ n (softenedKernel (Module.finrank ℝ E : ℝ) ε) x := by
  unfold regularizedKernel
  exact iteratedFDeriv_const_smul_apply
    (((contDiff_infty.mp (softenedKernel_contDiff _ hε (E := E))) n).contDiffAt)

theorem laplacian_regularizedKernel {ε : ℝ} (hε : 0 < ε) (x : E) :
    Δ (regularizedKernel (E := E) ε) x = density ε x := by
  unfold regularizedKernel
  rw [laplacian_smul, softenedKernel_laplacian hε]
  · rfl
  · exact ((contDiff_infty.mp (softenedKernel_contDiff _ hε (E := E))) 2).contDiffAt

/-- The Laplacian of the regularized potential is convolution with the
normalized positive radial approximate identity. -/
theorem laplacian_regularizedPotential {F : E → ℝ} (hF : Continuous F)
    (hSupp : HasCompactSupport F) {ε : ℝ} (hε : 0 < ε) (x : E) :
    Δ (regularizedPotential F ε) x = ∫ y : E, F y * density ε (x - y) ∂volume := by
  rw [regularizedPotential, laplacian_convolution hF hSupp
    ((contDiff_infty.mp (regularizedKernel_smooth hε)) 2)]
  simp only [laplacian_regularizedKernel hε]


/-- The Laplacians converge pointwise to the compactly supported extension. -/
theorem tendsto_laplacian_regularizedPotential [Nontrivial E] {F : E → ℝ}
    (hF : Continuous F) (hSupp : HasCompactSupport F)
    (hBall : Function.support F ⊆ closedBall (0 : E) 2) (x : E) :
    Tendsto (fun ε => Δ (regularizedPotential F ε) x)
      (𝓝[Ioi 0] (0 : ℝ)) (𝓝 (F x)) := by
  apply (tendsto_translated_density hF hBall x).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  change 0 < ε at hε
  rw [laplacian_regularizedPotential hF hSupp hε]
  exact integral_congr_ae (ae_of_all _ (fun y => mul_comm _ _))

end Newton

end SchauderNewtonConvolution

end

section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace SchauderNewtonHessianAssembly

open SchauderNewtonConvolution SchauderNewtonMass SchauderNewtonHessianMean
open SchauderNewtonHessianBound SchauderNewtonHessianLimit SchauderNewtonLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The identity bilinear form as a continuous multilinear map. -/
noncomputable def metricHessian : E [×2]→L[ℝ] ℝ := radiusHessian 0 1 (0 : E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem metricHessian_apply (u v : E) : metricHessian ![u, v] = ⟪u, v⟫_ℝ := by
  rw [metricHessian, radiusHessian_apply]
  simp

/-- The centered integral identity in the normed space of Hessian tensors. -/
theorem integral_normalizedHessian_eq {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R) :
    (∫ z in ball (0 : E) R, normalizedHessian ε z ∂volume) =
      (massProfile (Module.finrank ℝ E) ε R / (Module.finrank ℝ E : ℝ)) • metricHessian := by
  have hI : IntegrableOn (normalizedHessian ε : E → E [×2]→L[ℝ] ℝ) (ball 0 R) volume :=
    ((continuous_normalizedHessian hε).continuousOn.integrableOn_compact
      (μ := volume) (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  ext m : 1
  have hm : (![m 0, m 1] : Fin 2 → E) = m := by
    funext i
    fin_cases i <;> rfl
  rw [← hm, ContinuousMultilinearMap.integral_apply hI]
  simp only [normalizedHessian, smul_apply, smul_eq_mul]
  rw [integral_softened_hessian_ball hε hR, metricHessian_apply]
  ring

/-- Hessian given by the unsoftened residual and the point mass term. -/
noncomputable def boundedRadiusHessian (R : ℝ) (F : E → ℝ) (x : E) : E [×2]→L[ℝ] ℝ :=
  (∫ z in ball (0 : E) R, (F (x - z) - F x) • normalizedLimitHessian z ∂volume) +
    (F x / (Module.finrank ℝ E : ℝ)) • metricHessian

omit [Nontrivial E] in
/-- Restrict a displacement integral to any radius containing the shifted
support. The equality is valid for vector-valued kernels as well. -/
theorem integral_displacement_on_ball_of_support
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : E → ℝ}
    (hsupp : Function.support F ⊆ closedBall (0 : E) 2) (K : E → V)
    {x : E} {R : ℝ} (hR : ‖x‖ + 2 < R) :
    (∫ z, F (x - z) • K z ∂volume) = ∫ z in ball (0 : E) R, F (x - z) • K z ∂volume := by
  rw [← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  exact .of_forall fun z => by
    by_cases hz : z ∈ ball (0 : E) R
    · rw [indicator_of_mem hz]
    · have hzL : R ≤ ‖z‖ := le_of_not_gt (fun h => hz (mem_ball_zero_iff.mpr h))
      have htri : ‖z‖ ≤ ‖x - z‖ + ‖x‖ := by
        simpa only [dist_zero_right, dist_eq_norm, sub_zero, norm_sub_rev] using dist_triangle z x (0 : E)
      have hzero : F (x - z) = 0 := by
        by_contra hne
        have hb : ‖x - z‖ ≤ 2 := mem_closedBall_zero_iff.mp (hsupp hne)
        linarith
      simp only [indicator_of_notMem hz, hzero, zero_smul]

/-- Exact decomposition of a softened Hessian in displacement variables. -/
theorem regularizedPotential_hessian_eq
    {F : E → ℝ} (hF : Continuous F) (hCS : HasCompactSupport F)
    (hsupp : Function.support F ⊆ closedBall (0 : E) 2)
    {ε R : ℝ} (hε : 0 < ε) {x : E} (hR : ‖x‖ + 2 < R) :
    iteratedFDeriv ℝ 2 (regularizedPotential F ε) x =
      (∫ z in ball (0 : E) R, (F (x - z) - F x) • normalizedHessian ε z ∂volume) +
        (F x * (massProfile (Module.finrank ℝ E) ε R / (Module.finrank ℝ E : ℝ))) • metricHessian := by
  let μ : Measure E := (volume : Measure E).restrict (ball 0 R)
  let K : E → E [×2]→L[ℝ] ℝ := normalizedHessian ε
  have hRK (z : E) : iteratedFDeriv ℝ 2 (regularizedKernel ε) z = K z :=
    regularizedKernel_derivative hε 2 z
  have hG : Continuous (fun z : E => F (x - z) - F x) :=
    (hF.comp (continuous_const.sub continuous_id)).sub continuous_const
  have hK := continuous_normalizedHessian (E := E) hε
  have hI {g : E → E [×2]→L[ℝ] ℝ} (hg : Continuous g) : Integrable g μ :=
    (hg.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_closedBall (0 : E) R)).mono_set ball_subset_closedBall
  have hRes : Integrable (fun z => (F (x - z) - F x) • K z) μ :=
    hI (hG.smul hK)
  have hPoint : Integrable (fun z => F x • K z) μ :=
    hI ((continuous_const : Continuous (fun _ : E => F x)).smul hK)
  rw [regularizedPotential_derivative_displacement hF hCS hε 2 x]
  simp_rw [hRK]
  calc
    (∫ z, F (x - z) • K z ∂volume) = ∫ z in ball (0 : E) R, F (x - z) • K z ∂volume :=
      integral_displacement_on_ball_of_support hsupp K hR
    _ = ∫ z in ball (0 : E) R, ((F (x - z) - F x) • K z + F x • K z) ∂volume :=
      setIntegral_congr_fun measurableSet_ball fun z _ => by rw [← add_smul, sub_add_cancel]
    _ = _ := by
      have hR' : 0 ≤ R := by linarith [norm_nonneg x]
      rw [integral_add hRes hPoint, integral_smul, integral_normalizedHessian_eq hε hR', smul_smul]

/-- The full Hessians converge uniformly on any ball of centers whose shifted
support lies in the chosen integration ball. -/
theorem tendstoUniformlyOn_regularized_hessian
    {F : E → ℝ} (hF : Continuous F) (hCS : HasCompactSupport F)
    (hsupp : Function.support F ⊆ closedBall (0 : E) 2)
    {α L M S R : ℝ} (hα : 0 < α) (hL : 0 ≤ L) (hR : 0 < R)
    (hSR : S + 2 < R) (hBound : ∀ x, ‖F x‖ ≤ M)
    (hHolder : ∀ x y : E, ‖F x - F y‖ ≤ L * dist x y ^ α) :
    TendstoUniformlyOn (fun ε => iteratedFDeriv ℝ 2 (regularizedPotential F ε))
      (boundedRadiusHessian R F) (𝓝[Set.Ioi 0] (0 : ℝ)) (closedBall 0 S) := by
  let d : ℝ := Module.finrank ℝ E
  let m (ε : ℝ) := massProfile (Module.finrank ℝ E) ε R
  have ht : Tendsto m (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 1) := by
    apply (tendsto_integral_density_ball (E := E) hR).congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact integral_density_ball hε hR.le
  have hCorr : TendstoUniformly
      (fun ε x => (F x * (m ε / d)) • (metricHessian : E [×2]→L[ℝ] ℝ))
      (fun x => (F x / d) • (metricHessian : E [×2]→L[ℝ] ℝ)) (𝓝[Set.Ioi 0] (0 : ℝ)) := by
    let I : E [×2]→L[ℝ] ℝ := metricHessian
    have hc : Tendsto (fun _ : ℝ => 1 / d) (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 (1 / d)) :=
      tendsto_const_nhds
    have hRate : Tendsto (fun ε => M * (‖m ε / d - 1 / d‖ * ‖I‖))
        (𝓝[Set.Ioi 0] (0 : ℝ)) (𝓝 0) := by
      have h := (((ht.div_const d).sub hc).norm.mul_const ‖I‖).const_mul M
      simpa only [sub_self, norm_zero, zero_mul, mul_zero] using h
    apply Metric.tendstoUniformly_iff.2
    intro η hη
    filter_upwards [hRate.eventually (Iio_mem_nhds hη)] with ε he
    intro x
    rw [dist_comm, dist_eq_norm]
    change ‖(F x * (m ε / d)) • I - (F x / d) • I‖ < η
    have hFact : (F x * (m ε / d)) • I - (F x / d) • I = (F x * (m ε / d - 1 / d)) • I := by
      have hs := sub_smul (F x * (m ε / d)) (F x / d) I
      rw [show F x * (m ε / d) - F x / d = F x * (m ε / d - 1 / d) by ring] at hs
      exact hs.symm
    rw [hFact, norm_smul, norm_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_right (hBound x) (by positivity)).trans_lt he
  have hRes := tendstoUniformly_hessian_residual hF hα hL hR hHolder
  have hTotal := (hRes.add hCorr).tendstoUniformlyOn (s := closedBall (0 : E) S)
  apply hTotal.congr
  filter_upwards [self_mem_nhdsWithin] with ε hε
  intro x hx
  have hxr : ‖x‖ + 2 < R := (add_le_add (mem_closedBall_zero_iff.mp hx) le_rfl).trans_lt hSR
  exact (regularizedPotential_hessian_eq hF hCS hsupp hε hxr).symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem metricHessian_norm_le : ‖(metricHessian : E [×2]→L[ℝ] ℝ)‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro m
  have hm : (![m 0, m 1] : Fin 2 → E) = m := by
    funext i
    fin_cases i <;> rfl
  calc
    ‖metricHessian m‖ = |⟪m 0, m 1⟫_ℝ| := by rw [← hm, metricHessian_apply]; rfl
    _ ≤ ‖m 0‖ * ‖m 1‖ := abs_real_inner_le_norm _ _
    _ = _ := by simp [Fin.prod_univ_two]

/-- Supremum estimate for the unsoftened Hessian, from the uniform residual
bound and the mean correction. -/
theorem boundedRadiusHessian_norm_le
    {F : E → ℝ} (hF : Continuous F) {α L M R : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    (hR : 0 < R) (hBound : ∀ x, ‖F x‖ ≤ M)
    (hHolder : ∀ x y : E, ‖F x - F y‖ ≤ L * dist x y ^ α) (x : E) :
    ‖boundedRadiusHessian R F x‖ ≤
      L * ((Module.finrank ℝ E : ℝ) + 1) * (R ^ α / α) + M / (Module.finrank ℝ E : ℝ) := by
  let d : ℝ := Module.finrank ℝ E
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hT := (tendstoUniformly_hessian_residual hF hα hL hR hHolder).tendsto_at x
  have hRes : ‖∫ z in ball (0 : E) R, (F (x - z) - F x) • normalizedLimitHessian z ∂volume‖ ≤
      L * (d + 1) * (R ^ α / α) := by
    apply le_of_tendsto hT.norm
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact residual_hessian_integral_le hα hL hHolder hε hR x
  have hCent : ‖(F x / d) • (metricHessian : E [×2]→L[ℝ] ℝ)‖ ≤ M / d := by
    rw [norm_smul, norm_div, Real.norm_eq_abs d, abs_of_pos hd]
    exact (mul_le_of_le_one_right (by positivity) metricHessian_norm_le).trans
      (div_le_div_of_nonneg_right (hBound x) hd.le)
  exact (norm_add_le _ _).trans (add_le_add hRes hCent)

/-- The global Hessian obtained from the pointwise limits of the
regularized potentials. -/
noncomputable def newtonPotentialHessian (F : E → ℝ) (x : E) : E [×2]→L[ℝ] ℝ :=
  limUnder (𝓝[Set.Ioi 0] (0 : ℝ)) (fun ε => iteratedFDeriv ℝ 2 (regularizedPotential F ε) x)

/-- On every admissible displacement radius, the global Hessian has the
explicit finite-ball representation. -/
theorem newtonPotentialHessian_eq_boundedRadius
    {F : E → ℝ} (hF : Continuous F) (hCS : HasCompactSupport F)
    (hsupp : Function.support F ⊆ closedBall (0 : E) 2)
    {α L M R : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    (hBound : ∀ x, ‖F x‖ ≤ M)
    (hHolder : ∀ x y : E, ‖F x - F y‖ ≤ L * dist x y ^ α)
    {x : E} (hR : ‖x‖ + 2 < R) :
    newtonPotentialHessian F x = boundedRadiusHessian R F x := by
  have hR' : 0 < R := by linarith [norm_nonneg x]
  have ht := tendstoUniformlyOn_regularized_hessian hF hCS hsupp
    hα hL hR' hR hBound hHolder
  exact (ht.tendsto_at (mem_closedBall_zero_iff.mpr le_rfl)).limUnder_eq

/-- The Hessians of the regularized potentials converge locally uniformly
throughout the ambient space. -/
theorem tendstoLocallyUniformly_regularized_hessian
    {F : E → ℝ} (hF : Continuous F) (hCS : HasCompactSupport F)
    (hsupp : Function.support F ⊆ closedBall (0 : E) 2)
    {α L M : ℝ} (hα : 0 < α) (hL : 0 ≤ L)
    (hBound : ∀ x, ‖F x‖ ≤ M)
    (hHolder : ∀ x y : E, ‖F x - F y‖ ≤ L * dist x y ^ α) :
    TendstoLocallyUniformly (fun ε => iteratedFDeriv ℝ 2 (regularizedPotential F ε))
      (newtonPotentialHessian F) (𝓝[Set.Ioi 0] (0 : ℝ)) := by
  apply tendstoLocallyUniformly_of_forall_exists_nhds
  intro x
  let S := ‖x‖ + 1
  let R := S + 3
  have hR : 0 < R := by dsimp [R, S]; positivity
  have hSR : S + 2 < R := by dsimp [R]; linarith
  have hx : x ∈ ball (0 : E) S := mem_ball_zero_iff.mpr (lt_add_one _)
  refine ⟨closedBall 0 S, mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall, ?_⟩
  apply (tendstoUniformlyOn_regularized_hessian hF hCS hsupp
    hα hL hR hSR hBound hHolder).congr_right
  intro z hz
  have hZR : ‖z‖ + 2 < R := (add_le_add (mem_closedBall_zero_iff.mp hz) le_rfl).trans_lt hSR
  exact (newtonPotentialHessian_eq_boundedRadius hF hCS hsupp hα hL hBound hHolder hZR).symm

end SchauderNewtonHessianAssembly

end

section

open Filter MeasureTheory Metric Set
open scoped Interval Topology

namespace SchauderNewtonLower

open SchauderNewtonKernel SchauderNewtonLimit SchauderNewtonMass

section Pointwise

variable {E : Type*} [NormedAddCommGroup E]

/-- Inside the reference radius the softened power kernel has the usual Newtonian bound. -/
theorem value_power_norm_le {d ε : ℝ} (hd : 2 < d) (hε : 0 < ε) {z : E}
    (hz : z ≠ 0) (hsmall : ε ^ 2 + ‖z‖ ^ 2 ≤ 16) :
    ‖softenedKernel d ε z‖ ≤ ‖z‖ ^ (2 - d) / (d - 2) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hmono := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr)
    (le_add_of_nonneg_left (sq_nonneg ε)) (show 1 - d / 2 ≤ 0 by linarith)
  have hp : (‖z‖ ^ (2 : ℕ)) ^ (1 - d / 2) = ‖z‖ ^ (2 - d) := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hr.le]
    push_cast
    rw [show (2 : ℝ) * (1 - d / 2) = 2 - d by ring]
  exact (softenedKernel_value_norm_le hd hε z hsmall).trans
    (div_le_div_of_nonneg_right (hmono.trans_eq hp) (by linarith))

private theorem upper_radial_norm_le {d ε : ℝ} (hd : 0 ≤ d) (z : E)
    (hlarge : 16 ≤ ε ^ 2 + ‖z‖ ^ 2) :
    ‖softenedKernel d ε z‖ ≤ ε ^ 2 + ‖z‖ ^ 2 := by
  let s := ε ^ 2 + ‖z‖ ^ 2
  have hbound : ‖∫ t in 16..s, t ^ (-d / 2)‖ ≤ 1 * |s - 16| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hlarge] at ht
    have ht' : 1 ≤ t := by linarith [ht.1]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
    exact Real.rpow_le_one_of_one_le_of_nonpos ht' (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr hlarge), one_mul] at hbound
  change ‖(1 / 2 : ℝ) * (∫ t in 16..s, t ^ (-d / 2))‖ ≤ s
  rw [norm_mul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
  linarith

/-- Within the reference radius the weaker radial power is integrable with a
dimension-independent normalized constant, including in dimension two. -/
theorem value_cutoff_norm_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) {z : E}
    (hz : z ≠ 0) (hsmall : ε ^ 2 + ‖z‖ ^ 2 ≤ 16) :
    ‖softenedKernel (d : ℝ) ε z‖ ≤ 4 * ‖z‖ ^ (1 - (d : ℝ)) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rcases eq_or_lt_of_le hd with rfl | hd'
  · have h := logarithmicValue_norm_le ε hz hsmall
    norm_num [Real.rpow_neg_one, div_eq_mul_inv] at h ⊢
    exact h
  · have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd'
    have hnorm4 : ‖z‖ ≤ 4 := by nlinarith [sq_nonneg ε]
    have hpow : ‖z‖ ^ (2 - (d : ℝ)) = ‖z‖ ^ (1 - (d : ℝ)) * ‖z‖ := by
      rw [show (2 - (d : ℝ)) = (1 - (d : ℝ)) + 1 by ring,
        Real.rpow_add_one hr.ne']
    calc
      _ ≤ ‖z‖ ^ (2 - (d : ℝ)) / ((d : ℝ) - 2) :=
        value_power_norm_le (by linarith) hε hz hsmall
      _ ≤ ‖z‖ ^ (2 - (d : ℝ)) := div_le_self (by positivity) (by linarith)
      _ ≤ _ := by
        rw [hpow, mul_comm 4]
        exact mul_le_mul_of_nonneg_left hnorm4 (by positivity)

/-- A common local envelope for every natural dimension at least two, including
the logarithmic kernel, on a ball of arbitrary positive radius. -/
theorem value_envelope {d : ℕ} (hd : 2 ≤ d) {ε R : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hR : 0 < R) {z : E} (hz : z ≠ 0) (hzR : ‖z‖ ≤ R) :
    ‖softenedKernel (d : ℝ) ε z‖ ≤ 1 + R ^ 2 + 4 * ‖z‖ ^ (1 - (d : ℝ)) := by
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  by_cases hsmall : ε ^ 2 + ‖z‖ ^ 2 ≤ 16
  · exact (value_cutoff_norm_le hd hε hz hsmall).trans (le_add_of_nonneg_left (by positivity))
  · have h₁ : ε ^ 2 ≤ 1 := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
    have h₂ : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hzR)]
    exact (upper_radial_norm_le (by positivity) z (le_of_not_ge hsmall)).trans
      (by linarith [show 0 ≤ 4 * ‖z‖ ^ (1 - (d : ℝ)) by positivity])

end Pointwise

section Convergence

variable {E V : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Kernel convergence in a common integrable envelope gives uniform convergence
of all center translates against a fixed bounded continuous datum. -/
theorem tendstoUniformly_bounded_convolution
    {μ : Measure E} {F : E → ℝ} (hF : Continuous F) {M : ℝ} (hM : 0 ≤ M)
    (hFbound : ∀ x, ‖F x‖ ≤ M)
    {K : ℝ → E → V} {k : E → V} {bound : E → ℝ} (hInt : Integrable bound μ)
    (hKcont : ∀ ε > 0, Continuous (K ε))
    (hDom : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂μ, ‖K ε z‖ ≤ bound z)
    (hdom : ∀ᵐ z ∂μ, ‖k z‖ ≤ bound z)
    (hConv : ∀ᵐ z ∂μ, Tendsto (fun ε => K ε z) (𝓝[>] 0) (𝓝 (k z))) :
    TendstoUniformly (fun ε x => ∫ z, F (x - z) • K ε z ∂μ)
      (fun x => ∫ z, F (x - z) • k z ∂μ) (𝓝[>] 0) := by
  let l := 𝓝[>] (0 : ℝ)
  let rate (ε : ℝ) := ∫ z, ‖K ε z - k z‖ ∂μ
  let Kpos (ε : ℝ) := if 0 < ε then K ε else K 1
  have hPos (ε : ℝ) : AEStronglyMeasurable (Kpos ε) μ := by
    by_cases hε : 0 < ε
    · simpa only [Kpos, if_pos hε] using ((hKcont ε hε).aestronglyMeasurable (μ := μ))
    · simpa only [Kpos, if_neg hε] using ((hKcont 1 zero_lt_one).aestronglyMeasurable (μ := μ))
  have hkc : AEStronglyMeasurable k μ := by
    apply aestronglyMeasurable_of_tendsto_ae l hPos
    filter_upwards [hConv] with z hz
    apply hz.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    show K ε z = Kpos ε z
    simp only [Kpos, if_pos (show 0 < ε from hε)]
  have hKm : ∀ᶠ ε in l, AEStronglyMeasurable (K ε) μ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε using (hKcont ε hε).aestronglyMeasurable
  have hErrM : ∀ᶠ ε in l, AEStronglyMeasurable (fun z => ‖K ε z - k z‖) μ :=
    hKm.mono fun ε hmeas => (hmeas.sub hkc).norm
  have hErrDom : ∀ᶠ ε in l, ∀ᵐ z ∂μ, ‖‖K ε z - k z‖‖ ≤ bound z + bound z := by
    filter_upwards [hDom] with ε hε
    filter_upwards [hε, hdom] with z hz hz'
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add hz hz')
  have hRate : Tendsto rate l (𝓝 0) := by
    have hlim : ∀ᵐ z ∂μ, Tendsto (fun ε => ‖K ε z - k z‖) l (𝓝 0) := by
      filter_upwards [hConv] with z hz
      have hconst : Tendsto (fun _ : ℝ => k z) l (𝓝 (k z)) := tendsto_const_nhds
      simpa only [sub_self, norm_zero] using (hz.sub hconst).norm
    have h := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun z => bound z + bound z) hErrM hErrDom (hInt.add hInt) hlim
    simpa only [integral_zero] using h
  apply Metric.tendstoUniformly_iff.2
  intro η hη
  have hT : Tendsto (fun ε => M * rate ε) l (𝓝 0) := by simpa using hRate.const_mul M
  have hsmall : ∀ᶠ ε in l, M * rate ε < η := hT.eventually (Iio_mem_nhds hη)
  filter_upwards [hKm, hDom, hErrM, hErrDom, hsmall] with ε hεM hεD hεErrM hεErrD hεSmall
  intro x
  have hFshift : Continuous (fun z => F (x - z)) :=
    hF.comp (continuous_const.sub continuous_id)
  have hIntegrable {H : E → V} (hHm : AEStronglyMeasurable H μ)
      (hHd : ∀ᵐ z ∂μ, ‖H z‖ ≤ bound z) :
      Integrable (fun z => F (x - z) • H z) μ := by
    apply (hInt.const_mul M).mono' (hFshift.aestronglyMeasurable.smul hHm)
    filter_upwards [hHd] with z hz
    change ‖F (x - z) • H z‖ ≤ M * bound z
    rw [norm_smul]
    exact mul_le_mul (hFbound _) hz (norm_nonneg _) hM
  have hErrInt : Integrable (fun z => ‖K ε z - k z‖) μ :=
    (hInt.add hInt).mono' hεErrM hεErrD
  have hbound : ‖(∫ z, F (x - z) • K ε z ∂μ) - ∫ z, F (x - z) • k z ∂μ‖ ≤ M * rate ε := by
    rw [← integral_sub (hIntegrable hεM hεD) (hIntegrable hkc hdom)]
    simp_rw [← smul_sub]
    refine (norm_integral_le_of_norm_le (hErrInt.const_mul M) (.of_forall fun z => ?_)).trans_eq ?_
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hFbound _) (norm_nonneg _)
    · exact integral_const_mul _ _
  rw [dist_comm, dist_eq_norm]
  exact hbound.trans_lt hεSmall

end Convergence


section Ball

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem eventually_positive_small :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 := by
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin, hsmall] with ε hε hε₁
  exact ⟨hε, hε₁.le⟩

private theorem integrable_radial_one {R : ℝ} (hR : 0 < R) :
    Integrable (fun z : E => ‖z‖ ^ (1 - (Module.finrank ℝ E : ℝ)))
      ((volume : Measure E).restrict (ball 0 R)) := by
  simpa only [IntegrableOn, dist_zero_right] using
    SchauderNewtonAnnuli.integrableOn_ball_radial_power (volume : Measure E)
      (0 : E) hR (show (0 : ℝ) < 1 by norm_num)

private theorem ball_envelope_uniform
    {F : E → ℝ} (hF : Continuous F) {M : ℝ} (hM : 0 ≤ M)
    (hFbound : ∀ x, ‖F x‖ ≤ M) {R : ℝ}
    {K : ℝ → E → V} {k : E → V} {bound : E → ℝ}
    (hInt : IntegrableOn bound (ball 0 R) volume)
    (hKcont : ∀ ε > 0, Continuous (K ε))
    (hDom : ∀ ε, 0 < ε → ε ≤ 1 → ∀ z, z ≠ 0 → ‖z‖ < R → ‖K ε z‖ ≤ bound z)
    (hConv : ∀ z, z ≠ 0 → Tendsto (fun ε => K ε z) (𝓝[>] 0) (𝓝 (k z))) :
    TendstoUniformly (fun ε x => ∫ z in ball (0 : E) R, F (x - z) • K ε z ∂volume)
      (fun x => ∫ z in ball (0 : E) R, F (x - z) • k z ∂volume) (𝓝[>] 0) := by
  let μ := (volume : Measure E).restrict (ball 0 R)
  have hAvoid : ∀ᵐ z : E ∂μ, z ≠ 0 :=
    ((volume : Measure E).ae_ne (0 : E)).filter_mono (ae_mono Measure.restrict_le_self)
  have hInside : ∀ᵐ z : E ∂μ, ‖z‖ < R := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) (measurableSet_ball (x := (0 : E))
      (ε := R))] with z hz
    simpa only [mem_ball, dist_zero_right] using hz
  have hK : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ z ∂μ, ‖K ε z‖ ≤ bound z := by
    filter_upwards [eventually_positive_small] with ε hε
    filter_upwards [hAvoid, hInside] with z hz hzR using hDom ε hε.1 hε.2 z hz hzR
  have hk : ∀ᵐ z ∂μ, ‖k z‖ ≤ bound z := by
    filter_upwards [hAvoid, hInside] with z hz hzR
    apply le_of_tendsto (hConv z hz).norm
    filter_upwards [eventually_positive_small] with ε hε using hDom ε hε.1 hε.2 z hz hzR
  exact tendstoUniformly_bounded_convolution hF hM hFbound hInt hKcont hK hk
    (hAvoid.mono hConv)

/-- The normalized regularized potentials converge uniformly for each fixed
displacement radius. This holds also for the logarithmic kernel. -/
theorem tendstoUniformly_value_ball
    {F : E → ℝ} (hF : Continuous F) {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ x, ‖F x‖ ≤ M)
    {R : ℝ} (hR : 0 < R) (hd : 2 ≤ Module.finrank ℝ E) :
    TendstoUniformly
      (fun ε x => ∫ z in ball (0 : E) R,
        F (x - z) • ((surfaceArea E)⁻¹ • softenedKernel (Module.finrank ℝ E : ℝ) ε z) ∂volume)
      (fun x => ∫ z in ball (0 : E) R,
        F (x - z) • ((surfaceArea E)⁻¹ • softenedKernel (Module.finrank ℝ E : ℝ) 0 z) ∂volume)
      (𝓝[>] 0) := by
  let d : ℝ := Module.finrank ℝ E
  let σ := surfaceArea E
  let μ := (volume : Measure E).restrict (ball 0 R)
  apply ball_envelope_uniform (V := ℝ) hF hM hFbound (bound := fun z : E =>
    σ⁻¹ * (1 + R ^ 2 + 4 * ‖z‖ ^ (1 - d)))
  · have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 (measure_ball_lt_top (μ := volume)).ne
    have hC : Integrable (fun _ : E => 1 + R ^ 2) μ := integrable_const _
    exact (hC.add ((integrable_radial_one (E := E) hR).const_mul 4)).const_mul _
  · intro ε hε
    exact (softenedKernel_contDiff (E := E) d hε).continuous.const_smul σ⁻¹
  · intro ε hε hε₁ z hz hzR
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr surfaceArea_pos.le)]
    exact mul_le_mul_of_nonneg_left (value_envelope hd hε hε₁ hR hz hzR.le)
      (inv_nonneg.mpr surfaceArea_pos.le)
  · intro z hz
    exact (softenedKernel_tendsto_value d hz).const_smul σ⁻¹

/-- The normalized regularized gradients converge uniformly for each fixed
displacement radius, in continuous-linear-operator norm. -/
theorem tendstoUniformly_gradient_ball
    {F : E → ℝ} (hF : Continuous F) {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ x, ‖F x‖ ≤ M)
    {R : ℝ} (hR : 0 < R) :
    TendstoUniformly
      (fun ε x => ∫ z in ball (0 : E) R, F (x - z) •
        ((surfaceArea E)⁻¹ • fderiv ℝ (softenedKernel (Module.finrank ℝ E : ℝ) ε) z) ∂volume)
      (fun x => ∫ z in ball (0 : E) R, F (x - z) •
        ((surfaceArea E)⁻¹ • newtonGradient (Module.finrank ℝ E : ℝ) z) ∂volume)
      (𝓝[>] 0) := by
  let d : ℝ := Module.finrank ℝ E
  let σ := surfaceArea E
  apply ball_envelope_uniform hF hM hFbound (bound := fun z : E => σ⁻¹ * ‖z‖ ^ (1 - d))
  · exact (integrable_radial_one (E := E) hR).const_mul _
  · intro ε hε
    have hK : ContDiff ℝ 1 (softenedKernel d ε : E → ℝ) :=
      (contDiff_infty.mp (softenedKernel_contDiff d hε)) 1
    exact (hK.continuous_fderiv one_ne_zero).const_smul σ⁻¹
  · intro ε hε _ z hz _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr surfaceArea_pos.le)]
    exact mul_le_mul_of_nonneg_left (softenedKernel_fderiv_norm_le (d := d)
      (by dsimp [d]; positivity) hε hz) (inv_nonneg.mpr surfaceArea_pos.le)
  · intro z hz
    exact (softenedKernel_tendsto_gradient d hz).const_smul σ⁻¹


private theorem normalized_weighted_norm_le
    {F : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ x, ‖F x‖ ≤ M)
    {R C : ℝ} (hR : 0 < R) {K : E → V}
    (hK : ∀ z, z ≠ 0 → ‖z‖ < R →
      ‖K z‖ ≤ C * ‖z‖ ^ (1 - (Module.finrank ℝ E : ℝ))) (x : E) :
    ‖∫ z in ball (0 : E) R, F (x - z) • ((surfaceArea E)⁻¹ • K z) ∂volume‖ ≤ M * C * R := by
  let d : ℝ := Module.finrank ℝ E
  let σ := surfaceArea E
  let μ := (volume : Measure E).restrict (ball 0 R)
  let B := M * C * σ⁻¹
  have hσ : 0 < σ := surfaceArea_pos
  have hAvoid : ∀ᵐ z : E ∂μ, z ≠ 0 :=
    ((volume : Measure E).ae_ne (0 : E)).filter_mono (ae_mono Measure.restrict_le_self)
  have hInside : ∀ᵐ z : E ∂μ, ‖z‖ < R := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure E)) (measurableSet_ball (x := (0 : E))
      (ε := R))] with z hz
    simpa only [mem_ball, dist_zero_right] using hz
  have hradial : (∫ z : E, ‖z‖ ^ (1 - d) ∂μ) = σ * R := by
    simpa only [μ, d, σ, surfaceArea, dist_zero_right, Measure.toSphere_real_apply_univ,
      Real.rpow_one, div_one] using
      SchauderNewtonAnnuli.ball_radial_power_eq (volume : Measure E) (0 : E) hR.le
        (show (0 : ℝ) < 1 by norm_num)
  have hInt : Integrable (fun z : E => B * ‖z‖ ^ (1 - d)) μ :=
    (integrable_radial_one (E := E) hR).const_mul _
  calc
    _ ≤ ∫ z : E, B * ‖z‖ ^ (1 - d) ∂μ := by
      apply norm_integral_le_of_norm_le hInt
      filter_upwards [hAvoid, hInside] with z hz hzR
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hσ.le)]
      calc
        _ ≤ M * (σ⁻¹ * (C * ‖z‖ ^ (1 - d))) := by
          exact mul_le_mul (hFbound _)
            (mul_le_mul_of_nonneg_left (hK z hz hzR) (inv_nonneg.mpr hσ.le))
            (mul_nonneg (inv_nonneg.mpr hσ.le) (norm_nonneg _)) hM
        _ = _ := by dsimp [B]; ring
    _ = _ := by
      rw [integral_const_mul, hradial]
      dsimp [B]
      field_simp [hσ.ne']

/-- The regularized potential on a displacement ball of radius at most three
has a dimension-independent bound, valid also in dimension two. -/
theorem value_ball_norm_le {F : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ x, ‖F x‖ ≤ M)
    {R : ℝ} (hR : 0 < R) (hR₃ : R ≤ 3) (hd : 2 ≤ Module.finrank ℝ E)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (x : E) :
    ‖∫ z in ball (0 : E) R,
      F (x - z) • ((surfaceArea E)⁻¹ • softenedKernel (Module.finrank ℝ E : ℝ) ε z) ∂volume‖ ≤
      4 * M * R := by
  rw [mul_comm 4 M]
  apply normalized_weighted_norm_le hM hFbound hR
  intro z hz hzR
  have hz₃ : ‖z‖ ≤ 3 := hzR.le.trans hR₃
  have hqε : ε ^ 2 ≤ 1 := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
  have hqz : ‖z‖ ^ 2 ≤ 9 := by nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz₃)]
  exact value_cutoff_norm_le hd hε hz (by linarith)

/-- The normalized regularized gradient has norm at most datum bound times radius. -/
theorem gradient_ball_norm_le {F : E → ℝ} {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ x, ‖F x‖ ≤ M)
    {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) (x : E) :
    ‖∫ z in ball (0 : E) R, F (x - z) •
      ((surfaceArea E)⁻¹ • fderiv ℝ (softenedKernel (Module.finrank ℝ E : ℝ) ε) z) ∂volume‖ ≤ M * R := by
  rw [← mul_one M]
  apply normalized_weighted_norm_le hM hFbound hR
  intro z hz _
  rw [one_mul]
  exact softenedKernel_fderiv_norm_le (by positivity) hε hz

/-- The same dimension-independent bound holds for the limiting potential. -/
theorem limit_value_ball_norm_le {F : E → ℝ} (hF : Continuous F)
    {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ x, ‖F x‖ ≤ M)
    {R : ℝ} (hR : 0 < R) (hR₃ : R ≤ 3) (hd : 2 ≤ Module.finrank ℝ E) (x : E) :
    ‖∫ z in ball (0 : E) R,
      F (x - z) • ((surfaceArea E)⁻¹ • softenedKernel (Module.finrank ℝ E : ℝ) 0 z) ∂volume‖ ≤
      4 * M * R := by
  apply le_of_tendsto ((tendstoUniformly_value_ball hF hM hFbound hR hd).tendsto_at x).norm
  filter_upwards [eventually_positive_small] with ε hε using
    value_ball_norm_le hM hFbound hR hR₃ hd hε.1 hε.2 x

/-- The same gradient bound holds for the limiting convolution in operator norm. -/
theorem limit_gradient_ball_norm_le {F : E → ℝ} (hF : Continuous F)
    {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ x, ‖F x‖ ≤ M)
    {R : ℝ} (hR : 0 < R) (x : E) :
    ‖∫ z in ball (0 : E) R, F (x - z) •
      ((surfaceArea E)⁻¹ • newtonGradient (Module.finrank ℝ E : ℝ) z) ∂volume‖ ≤ M * R := by
  apply le_of_tendsto ((tendstoUniformly_gradient_ball hF hM hFbound hR).tendsto_at x).norm
  filter_upwards [self_mem_nhdsWithin] with ε hε using
    gradient_ball_norm_le hM hFbound hR (show 0 < ε from hε) x

end Ball

end SchauderNewtonLower

end

section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace SchauderNewtonLowerAssembly

open SchauderNewtonConvolution SchauderNewtonKernel SchauderNewtonLimit
  SchauderNewtonLower SchauderNewtonMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The globally defined limiting potential as a displacement integral. -/
noncomputable def limitPotential (F : E → ℝ) (x : E) : ℝ :=
  ∫ z, F (x - z) • regularizedKernel 0 z ∂volume

/-- The globally defined limiting gradient in continuous-linear-operator norm. -/
noncomputable def limitGradient (F : E → ℝ) (x : E) : E →L[ℝ] ℝ :=
  ∫ z, F (x - z) • ((surfaceArea E)⁻¹ • newtonGradient (Module.finrank ℝ E : ℝ) z) ∂volume

/-- A displacement integral over a translated compact support may be cut off at
the sum of the center radius and source radius, since the sphere is null. -/
theorem displacement_eq_ball
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : E → ℝ} {ρ : ℝ} (hF : Function.support F ⊆ closedBall 0 ρ)
    (K : E → V) {x : E} {R : ℝ} (hR : ‖x‖ + ρ ≤ R) :
    (∫ z, F (x - z) • K z ∂volume) = ∫ z in ball (0 : E) R, F (x - z) • K z ∂volume := by
  have hSphere : ∀ᵐ z : E ∂volume, z ∉ sphere 0 R := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using Measure.addHaar_sphere (volume : Measure E) (0 : E) R
  have hBall : closedBall (0 : E) R =ᵐ[volume] ball 0 R := by
    filter_upwards [hSphere] with z hz
    apply propext
    change dist z (0 : E) ≠ R at hz
    change dist z (0 : E) ≤ R ↔ dist z (0 : E) < R
    exact ⟨fun h => lt_of_le_of_ne h hz, le_of_lt⟩
  calc
    _ = ∫ z in closedBall (0 : E) R, F (x - z) • K z ∂volume := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      by_contra hne
      have hsource : x - z ∈ Function.support F := by
        exact fun hz' => hne (by rw [hz', zero_smul])
      have hsource' : ‖x - z‖ ≤ ρ := by
        simpa only [mem_closedBall, dist_zero_right] using hF hsource
      have htri : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le x (x - z)
      have hle : ‖z‖ ≤ R := by linarith
      exact hz (mem_closedBall_zero_iff.mpr hle)
    _ = _ := setIntegral_congr_set hBall

omit [Nontrivial E] in
private theorem regularizedPotential_displacement (F : E → ℝ) (ε : ℝ) (x : E) :
    regularizedPotential F ε x = ∫ z, F (x - z) • regularizedKernel ε z ∂volume := by
  let _ : (volume : Measure E).IsNegInvariant :=
    ⟨(LinearIsometryEquiv.neg ℝ : E ≃ₗᵢ[ℝ] E).measurePreserving.map_eq⟩
  unfold regularizedPotential SchauderNewtonConvolution.convolution
  simpa only [sub_sub_cancel, smul_eq_mul] using
    (integral_sub_left_eq_self (fun z : E => F (x - z) • regularizedKernel ε z) volume x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem curry_iteratedOne (f : E → ℝ) (x : E) :
    continuousMultilinearCurryFin1 ℝ E ℝ (iteratedFDeriv ℝ 1 f x) = fderiv ℝ f x := by
  ext u
  simp only [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply, Fin.snoc_zero]

omit [Nontrivial E] in
/-- Gradient formula for the actual regularized potential in displacement form. -/
theorem regularizedPotential_gradient_displacement
    {F : E → ℝ} (hF : Continuous F) (hSupp : HasCompactSupport F)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    fderiv ℝ (regularizedPotential F ε) x =
      ∫ z, F (x - z) • ((surfaceArea E)⁻¹ •
        fderiv ℝ (softenedKernel (Module.finrank ℝ E : ℝ) ε) z) ∂volume := by
  let e := continuousMultilinearCurryFin1 ℝ E ℝ
  have h := congrArg e (regularizedPotential_derivative_displacement hF hSupp hε 1 x)
  change e (iteratedFDeriv ℝ 1 (regularizedPotential F ε) x) =
    e (∫ z, F (x - z) • iteratedFDeriv ℝ 1 (regularizedKernel ε) z ∂volume) at h
  let g (z : E) := F (x - z) • iteratedFDeriv ℝ 1 (regularizedKernel ε) z
  have hComm : (∫ z, e (g z) ∂volume) = e (∫ z, g z ∂volume) :=
    e.toLinearIsometry.integral_comp_comm g
  change e (iteratedFDeriv ℝ 1 (regularizedPotential F ε) x) = e (∫ z, g z ∂volume) at h
  rw [← hComm] at h
  dsimp only [e, g] at h
  simp_rw [regularizedKernel_derivative hε, map_smul, curry_iteratedOne] at h
  exact h

/-- On bounded sets of centers the actual regularized potentials converge
uniformly to the global displacement integral. -/
theorem tendstoUniformlyOn_regularizedPotential
    {F : E → ℝ} (hF : Continuous F) (hSupport : Function.support F ⊆ closedBall 0 2)
    {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ x, ‖F x‖ ≤ M)
    (hd : 2 ≤ Module.finrank ℝ E) {S : ℝ} (hS : 0 ≤ S) :
    TendstoUniformlyOn (regularizedPotential F) (limitPotential F) (𝓝[>] 0)
      (closedBall (0 : E) S) := by
  have hR : 0 < S + 2 := by linarith
  have h := (tendstoUniformly_value_ball hF hM hFbound hR hd).tendstoUniformlyOn
    (s := closedBall (0 : E) S)
  refine (h.congr (.of_forall ?_)).congr_right ?_
  · intro ε x hx
    have hx' : ‖x‖ ≤ S := by simpa only [mem_closedBall, dist_zero_right] using hx
    rw [regularizedPotential_displacement F ε x]
    exact (displacement_eq_ball hSupport (regularizedKernel ε) (add_le_add_left hx' 2)).symm
  · intro x hx
    have hx' : ‖x‖ ≤ S := by simpa only [mem_closedBall, dist_zero_right] using hx
    exact (displacement_eq_ball hSupport (regularizedKernel 0) (add_le_add_left hx' 2)).symm

/-- On bounded sets of centers the actual regularized gradients converge
uniformly to the global gradient integral. -/
theorem tendstoUniformlyOn_regularizedGradient
    {F : E → ℝ} (hF : Continuous F) (hSupp : HasCompactSupport F)
    (hSupport : Function.support F ⊆ closedBall 0 2)
    {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ x, ‖F x‖ ≤ M)
    {S : ℝ} (hS : 0 ≤ S) :
    TendstoUniformlyOn (fun ε => fderiv ℝ (regularizedPotential F ε)) (limitGradient F)
      (𝓝[>] 0) (closedBall (0 : E) S) := by
  have hR : 0 < S + 2 := by linarith
  have h := (tendstoUniformly_gradient_ball hF hM hFbound hR).tendstoUniformlyOn
    (s := closedBall (0 : E) S)
  refine (h.congr ?_).congr_right ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    intro x hx
    have hx' : ‖x‖ ≤ S := by simpa only [mem_closedBall, dist_zero_right] using hx
    rw [regularizedPotential_gradient_displacement hF hSupp (show 0 < ε from hε)]
    exact (displacement_eq_ball hSupport (fun z =>
      (surfaceArea E)⁻¹ • fderiv ℝ (softenedKernel (Module.finrank ℝ E : ℝ) ε) z)
      (add_le_add_left hx' 2)).symm
  · intro x hx
    have hx' : ‖x‖ ≤ S := by simpa only [mem_closedBall, dist_zero_right] using hx
    exact (displacement_eq_ball hSupport (fun z =>
      (surfaceArea E)⁻¹ • newtonGradient (Module.finrank ℝ E : ℝ) z)
      (add_le_add_left hx' 2)).symm

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem locallyUniformly_of_closedBalls {V : Type*} [PseudoMetricSpace V]
    {G : ℝ → E → V} {g : E → V}
    (h : ∀ S : ℝ, 0 ≤ S → TendstoUniformlyOn G g (𝓝[>] 0) (closedBall (0 : E) S)) :
    TendstoLocallyUniformly G g (𝓝[>] 0) := by
  apply Metric.tendstoLocallyUniformly_iff.2
  intro η hη x
  let S := ‖x‖ + 1
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hx : x ∈ ball (0 : E) S := by simp [S, mem_ball, dist_zero_right]
  exact ⟨closedBall 0 S, closedBall_mem_nhds_of_mem hx,
    Metric.tendstoUniformlyOn_iff.1 (h S hS) η hη⟩

/-- The actual potentials converge locally uniformly throughout the ambient space. -/
theorem tendstoLocallyUniformly_regularizedPotential
    {F : E → ℝ} (hF : Continuous F) (hSupport : Function.support F ⊆ closedBall 0 2)
    {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ x, ‖F x‖ ≤ M)
    (hd : 2 ≤ Module.finrank ℝ E) :
    TendstoLocallyUniformly (regularizedPotential F) (limitPotential F) (𝓝[>] 0) :=
  locallyUniformly_of_closedBalls (fun _ => tendstoUniformlyOn_regularizedPotential
    hF hSupport hM hFbound hd)

/-- The actual gradients converge locally uniformly throughout the ambient space. -/
theorem tendstoLocallyUniformly_regularizedGradient
    {F : E → ℝ} (hF : Continuous F) (hSupp : HasCompactSupport F)
    (hSupport : Function.support F ⊆ closedBall 0 2)
    {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ x, ‖F x‖ ≤ M) :
    TendstoLocallyUniformly (fun ε => fderiv ℝ (regularizedPotential F ε)) (limitGradient F) (𝓝[>] 0) :=
  locallyUniformly_of_closedBalls (fun _ => tendstoUniformlyOn_regularizedGradient
    hF hSupp hSupport hM hFbound)

/-- The global limiting potential has norm at most twelve times the datum bound
on the closed unit ball. -/
theorem limitPotential_unit_norm_le
    {F : E → ℝ} (hF : Continuous F) (hSupport : Function.support F ⊆ closedBall 0 2)
    {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ x, ‖F x‖ ≤ M)
    (hd : 2 ≤ Module.finrank ℝ E) {x : E} (hx : ‖x‖ ≤ 1) :
    ‖limitPotential F x‖ ≤ 12 * M := by
  unfold limitPotential
  rw [displacement_eq_ball hSupport (regularizedKernel 0) (R := 3) (by linarith)]
  rw [show 12 * M = 4 * M * 3 by ring]
  exact limit_value_ball_norm_le hF hM hFbound (R := 3) (by norm_num) le_rfl hd x

/-- The global limiting gradient has norm at most three times the datum bound
on the closed unit ball. -/
theorem limitGradient_unit_norm_le
    {F : E → ℝ} (hF : Continuous F) (hSupport : Function.support F ⊆ closedBall 0 2)
    {M : ℝ} (hM : 0 ≤ M) (hFbound : ∀ x, ‖F x‖ ≤ M)
    {x : E} (hx : ‖x‖ ≤ 1) :
    ‖limitGradient F x‖ ≤ 3 * M := by
  unfold limitGradient
  rw [displacement_eq_ball hSupport _ (R := 3) (by linarith), mul_comm 3 M]
  exact limit_gradient_ball_norm_le hF hM hFbound (R := 3) (by norm_num) x

end SchauderNewtonLowerAssembly

end

section

open Filter Function Set
open scoped BigOperators Topology

namespace SchauderC2Limit

section Curried

variable (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- View a bilinear second derivative as a derivative of an operator-valued
first derivative. -/
noncomputable def currySecond : (E [×2]→L[ℝ] F) →ₗᵢ[ℝ] E →L[ℝ] E →L[ℝ] F :=
  let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) F).toLinearIsometry
  let C := (continuousMultilinearCurryFin1 ℝ E F).toLinearIsometry
  C.postcomp.comp L

variable {E F}

theorem currySecond_apply (A : E [×2]→L[ℝ] F) (x y : E) :
    currySecond E F A x y = A ![x, y] := by
  change continuousMultilinearCurryFin1 ℝ E F
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E) F A x) y = _
  rw [continuousMultilinearCurryFin1_apply, continuousMultilinearCurryLeftEquiv_apply]
  congr 1
  funext i
  fin_cases i <;> simp [Fin.snoc_zero]

theorem currySecond_injective : Injective (currySecond E F) :=
  (currySecond E F).injective

theorem currySecond_iteratedFDeriv (f : E → F) (x : E) :
    currySecond E F (iteratedFDeriv ℝ 2 f x) = fderiv ℝ (fderiv ℝ f) x := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [currySecond_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]

end Curried

section Recovery

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {l : Filter ι} [NeBot l] {U : Set E}

private theorem hasFDerivAt_of_locallyUniform_derivatives {f : ι → E → F} {g : E → F}
    {df : ι → E → E →L[ℝ] F} {dg : E → E →L[ℝ] F}
    (hU : IsOpen U) (hderiv : TendstoLocallyUniformlyOn df dg l U)
    (hd : ∀ᶠ i in l, ∀ x ∈ U, HasFDerivAt (f i) (df i x) x)
    (hval : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (g x)))
    {x : E} (hx : x ∈ U) : HasFDerivAt g (dg x) x := by
  have hnhds := hU.mem_nhds hx
  have hp : ∀ᶠ p : ι × E in l ×ˢ 𝓝 x, HasFDerivAt (f p.1) (df p.1 p.2) p.2 :=
    (hd.prod_mk (eventually_mem_set.mpr hnhds)).mono fun p hp => hp.1 p.2 hp.2
  refine hasFDerivAt_of_tendstoUniformlyOnFilter ?_ hp (eventually_of_mem hnhds hval)
  simpa only [IsOpen.nhdsWithin_eq hU hx] using
    tendstoLocallyUniformlyOn_iff_filter.mp hderiv x hx

/-- Locally uniform convergence of first and second derivatives identifies both
derivatives of a pointwise limit and makes it twice continuously differentiable.
The approximants need only be twice continuously differentiable eventually. -/
theorem contDiffOn_two_of_locallyUniform_derivatives
    {f : ι → E → F} {g : E → F} {D : E → E →L[ℝ] F} {H : E → E [×2]→L[ℝ] F}
    (hU : IsOpen U) (hSmooth : ∀ᶠ i in l, ContDiffOn ℝ 2 (f i) U)
    (h0 : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (h1 : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (f i)) D l U)
    (h2 : TendstoLocallyUniformlyOn (fun i => iteratedFDeriv ℝ 2 (f i)) H l U) :
    ContDiffOn ℝ 2 g U ∧ EqOn (fderiv ℝ g) D U ∧ EqOn (iteratedFDeriv ℝ 2 g) H U := by
  have hd0 : ∀ᶠ i in l, ∀ x ∈ U, HasFDerivAt (f i) (fderiv ℝ (f i) x) x := by
    filter_upwards [hSmooth] with i hi
    exact fun x hx =>
      (((hi x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  have hD (x : E) (hx : x ∈ U) : HasFDerivAt g (D x) x :=
    hasFDerivAt_of_locallyUniform_derivatives hU h1 hd0 h0 hx
  have hEqD : EqOn (fderiv ℝ g) D U := fun x hx => (hD x hx).fderiv
  have h2c : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (fderiv ℝ (f i)))
      (fun x => currySecond E F (H x)) l U := by
    simpa only [Function.comp_def, currySecond_iteratedFDeriv] using
      (currySecond E F).isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn h2
  have hd1 : ∀ᶠ i in l, ∀ x ∈ U,
      HasFDerivAt (fderiv ℝ (f i)) (fderiv ℝ (fderiv ℝ (f i)) x) x := by
    filter_upwards [hSmooth] with i hi
    have hc : ContDiffOn ℝ 1 (fderiv ℝ (f i)) U := hi.fderiv_of_isOpen hU (by norm_num)
    exact fun x hx => ((hc.differentiableOn (by norm_num) x hx).differentiableAt
      (hU.mem_nhds hx)).hasFDerivAt
  have hH (x : E) (hx : x ∈ U) : HasFDerivAt (fderiv ℝ g) (currySecond E F (H x)) x := by
    have h := hasFDerivAt_of_locallyUniform_derivatives hU h2c hd1
      (fun y hy => h1.tendsto_at hy) hx
    exact h.congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hx) hEqD)
  have hEqH : EqOn (iteratedFDeriv ℝ 2 g) H U := by
    intro x hx
    apply currySecond_injective
    rw [currySecond_iteratedFDeriv, (hH x hx).fderiv]
  have hHc : ContinuousOn H U := by
    apply h2.continuousOn
    apply hSmooth.frequently.mono
    intro i hi
    exact (hi.continuousOn_iteratedFDerivWithin (m := 2) le_rfl hU.uniqueDiffOn).congr
      (fun x hx => (iteratedFDerivWithin_of_isOpen 2 hU hx).symm)
  have hdfc : ContinuousOn (fderiv ℝ (fderiv ℝ g)) U :=
    ((currySecond E F).continuous.comp_continuousOn hHc).congr
      (fun x hx => (hH x hx).fderiv)
  have hc1 : ContDiffOn ℝ 1 (fderiv ℝ g) U := by
    change ContDiffOn ℝ (0 + 1) (fderiv ℝ g) U
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
    exact ⟨fun x hx => (hH x hx).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr hdfc⟩
  refine ⟨?_, hEqD, hEqH⟩
  change ContDiffOn ℝ (1 + 1) g U
  rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
  exact ⟨fun x hx => (hD x hx).differentiableAt.differentiableWithinAt, by simp, hc1⟩

end Recovery

section Trace

open InnerProductSpace Laplacian

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private noncomputable def traceSecond : (E [×2]→L[ℝ] F) →L[ℝ] F :=
  ∑ i, ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) F
    ![(stdOrthonormalBasis ℝ E) i, (stdOrthonormalBasis ℝ E) i]

private theorem traceSecond_iteratedFDeriv (f : E → F) (x : E) :
    traceSecond (iteratedFDeriv ℝ 2 f x) = Δ f x := by
  simp only [traceSecond, _root_.sum_apply, ContinuousMultilinearMap.apply_apply,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]

/-- The Laplacians converge locally uniformly when the second derivatives do,
because the basis trace is continuous and linear. -/
theorem tendstoLocallyUniformlyOn_laplacian {ι : Type*} {l : Filter ι} {U : Set E}
    {f : ι → E → F} {g : E → F}
    (h2 : TendstoLocallyUniformlyOn (fun i => iteratedFDeriv ℝ 2 (f i))
      (iteratedFDeriv ℝ 2 g) l U) :
    TendstoLocallyUniformlyOn (fun i => Δ (f i)) (Δ g) l U := by
  simpa only [Function.comp_def, traceSecond_iteratedFDeriv] using
    (traceSecond (E := E) (F := F)).uniformContinuous.comp_tendstoLocallyUniformlyOn h2


/-- Recover both derivatives and the limiting Laplacian on the same open set. -/
theorem contDiffOn_two_and_eq_laplacian_of_locallyUniform_derivatives
    {ι : Type*} {l : Filter ι} [NeBot l] {U : Set E}
    {f : ι → E → F} {g L : E → F} {D : E → E →L[ℝ] F} {H : E → E [×2]→L[ℝ] F}
    (hU : IsOpen U) (hSmooth : ∀ᶠ i in l, ContDiffOn ℝ 2 (f i) U)
    (h0 : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (g x)))
    (h1 : TendstoLocallyUniformlyOn (fun i => fderiv ℝ (f i)) D l U)
    (h2 : TendstoLocallyUniformlyOn (fun i => iteratedFDeriv ℝ 2 (f i)) H l U)
    (hL : ∀ x ∈ U, Tendsto (fun i => Δ (f i) x) l (𝓝 (L x))) :
    ContDiffOn ℝ 2 g U ∧ EqOn (fderiv ℝ g) D U ∧
      EqOn (iteratedFDeriv ℝ 2 g) H U ∧ EqOn (Δ g) L U := by
  obtain ⟨hC, hD, hH⟩ := contDiffOn_two_of_locallyUniform_derivatives hU hSmooth h0 h1 h2
  have hT := tendstoLocallyUniformlyOn_laplacian (h2.congr_right hH.symm)
  exact ⟨hC, hD, hH, fun x hx => tendsto_nhds_unique (hT.tendsto_at hx) (hL x hx)⟩

end Trace

end SchauderC2Limit

end

section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Topology

namespace SchauderNewtonPotential

open SchauderNewtonConvolution SchauderNewtonHessianAssembly SchauderNewtonLowerAssembly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The global C² Newton potential of compactly supported Hölder data in
dimension at least two, with exact Laplacian and the Hessian formula on the
closed unit ball. -/
theorem newton_potential_data
    (hd : 2 ≤ Module.finrank ℝ E)
    {F : E → ℝ} (hF : Continuous F) (hCS : HasCompactSupport F)
    (hsupp : Function.support F ⊆ closedBall (0 : E) 2)
    {α M L : ℝ} (hα : 0 < α) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hBound : ∀ x, ‖F x‖ ≤ M)
    (hHolder : ∀ x y : E, ‖F x - F y‖ ≤ L * dist x y ^ α) :
    ∃ v : E → ℝ, ContDiff ℝ 2 v ∧ (∀ x : E, Δ v x = F x) ∧
      (∀ x ∈ closedBall (0 : E) 1, ‖v x‖ ≤ 12 * M ∧ ‖fderiv ℝ v x‖ ≤ 3 * M) ∧
      EqOn (iteratedFDeriv ℝ 2 v) (boundedRadiusHessian 4 F) (closedBall 0 1) := by
  let l : Filter ℝ := 𝓝[Set.Ioi 0] 0
  let v : E → ℝ := limitPotential F
  have h0 : TendstoLocallyUniformly (regularizedPotential F) v l :=
    tendstoLocallyUniformly_regularizedPotential hF hsupp hM hBound hd
  have h1 : TendstoLocallyUniformly (fun ε => fderiv ℝ (regularizedPotential F ε))
      (limitGradient F) l :=
    tendstoLocallyUniformly_regularizedGradient hF hCS hsupp hM hBound
  have h2 : TendstoLocallyUniformly (fun ε => iteratedFDeriv ℝ 2 (regularizedPotential F ε))
      (newtonPotentialHessian F) l :=
    tendstoLocallyUniformly_regularized_hessian hF hCS hsupp hα hL hBound hHolder
  have hSmooth : ∀ᶠ ε in l, ContDiffOn ℝ 2 (regularizedPotential F ε) univ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((contDiff_infty.mp (regularizedPotential_smooth hF hCS hε).1) 2).contDiffOn
  obtain ⟨hC, hG, hH, hLap⟩ :=
    SchauderC2Limit.contDiffOn_two_and_eq_laplacian_of_locallyUniform_derivatives
      isOpen_univ hSmooth (fun _ hx => (tendstoLocallyUniformlyOn_univ.mpr h0).tendsto_at hx)
      (tendstoLocallyUniformlyOn_univ.mpr h1) (tendstoLocallyUniformlyOn_univ.mpr h2)
      (fun x _ => tendsto_laplacian_regularizedPotential hF hCS hsupp x)
  refine ⟨v, contDiffOn_univ.mp hC, fun x => hLap (mem_univ x), ?_, ?_⟩
  · intro x hx
    have hx' := mem_closedBall_zero_iff.mp hx
    have h0b := limitPotential_unit_norm_le hF hsupp hM hBound hd hx'
    have h1b := limitGradient_unit_norm_le hF hsupp hM hBound hx'
    exact ⟨h0b, (congrArg norm (hG (mem_univ x))).le.trans h1b⟩
  · intro x hx
    have hx' := mem_closedBall_zero_iff.mp hx
    exact (hH (mem_univ x)).trans
      (newtonPotentialHessian_eq_boundedRadius hF hCS hsupp hα hL hBound hHolder (by linarith))

end SchauderNewtonPotential

end

section

open Metric Set

namespace SchauderNewtonExtension

variable {E : Type*} [NormedAddCommGroup E]

section Radial

variable [NormedSpace ℝ E]

/-- The radial retraction onto the closed unit ball. -/
noncomputable def radialProjection (x : E) : E :=
  (max 1 ‖x‖)⁻¹ • x

theorem radial_mem_closedBall (x : E) :
    radialProjection x ∈ closedBall (0 : E) 1 := by
  have h : 0 < max (1 : ℝ) ‖x‖ := zero_lt_one.trans_le (le_max_left _ _)
  rw [mem_closedBall_zero_iff, radialProjection, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr h.le), ← div_eq_inv_mul]
  exact (div_le_iff₀ h).mpr (by simpa only [one_mul] using le_max_right (1 : ℝ) ‖x‖)

theorem radial_eq_self {x : E} (hx : x ∈ closedBall (0 : E) 1) : radialProjection x = x := by
  rw [radialProjection, max_eq_left (mem_closedBall_zero_iff.mp hx), inv_one, one_smul]

private theorem radial_dist_of_norm_le {x y : E} (hxy : ‖x‖ ≤ ‖y‖) :
    dist (radialProjection x) (radialProjection y) ≤ 2 * dist x y := by
  let a := max (1 : ℝ) ‖x‖
  let b := max (1 : ℝ) ‖y‖
  have ha : 0 < a := zero_lt_one.trans_le (le_max_left _ _)
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb : 0 < b := zero_lt_one.trans_le hb1
  have hab : a ≤ b := max_le_max_left _ hxy
  have hba : b - a ≤ ‖x - y‖ := by
    have hh := abs_max_sub_max_le_abs ‖y‖ ‖x‖ (1 : ℝ)
    rw [max_comm ‖y‖ 1, max_comm ‖x‖ 1] at hh
    exact (le_abs_self _).trans (hh.trans (by simpa only [norm_sub_rev] using abs_norm_sub_norm_le y x))
  have hdiff : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by
    field_simp [ha.ne', hb.ne']
  have hdiff_nn : 0 ≤ a⁻¹ - b⁻¹ := by
    rw [hdiff]
    positivity
  have hfact : (a⁻¹ - b⁻¹) * a = (b - a) * b⁻¹ := by
    rw [hdiff]
    field_simp [ha.ne', hb.ne']
  have hb_inv : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
  rw [dist_eq_norm, dist_eq_norm]
  change ‖a⁻¹ • x - b⁻¹ • y‖ ≤ _
  have hsplit : a⁻¹ • x - b⁻¹ • y = b⁻¹ • (x - y) + (a⁻¹ - b⁻¹) • x := by module
  rw [hsplit]
  calc
    _ ≤ ‖b⁻¹ • (x - y)‖ + ‖(a⁻¹ - b⁻¹) • x‖ := norm_add_le _ _
    _ = b⁻¹ * ‖x - y‖ + (a⁻¹ - b⁻¹) * ‖x‖ := by
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hb.le), abs_of_nonneg hdiff_nn]
    _ ≤ ‖x - y‖ + (a⁻¹ - b⁻¹) * a :=
      add_le_add (mul_le_of_le_one_left (norm_nonneg _) hb_inv)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hdiff_nn)
    _ = ‖x - y‖ + (b - a) * b⁻¹ := by rw [hfact]
    _ ≤ ‖x - y‖ + (b - a) :=
      add_le_add (le_refl _) (mul_le_of_le_one_right (sub_nonneg.mpr hab) hb_inv)
    _ ≤ 2 * ‖x - y‖ := by linarith

theorem radial_lipschitz : LipschitzWith 2 (radialProjection : E → E) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (radialProjection x) (radialProjection y) ≤ (2 : ℝ) * dist x y
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact radial_dist_of_norm_le h
  · rw [dist_comm (radialProjection x), dist_comm x]
    exact radial_dist_of_norm_le h

end Radial

/-- A cutoff equal to one on the unit ball and zero beyond radius two. -/
noncomputable def cutoff (x : E) : ℝ :=
  max 0 (min 1 (2 - ‖x‖))

theorem cutoff_mem_Icc (x : E) : cutoff x ∈ Icc (0 : ℝ) 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem cutoff_eq_one {x : E} (hx : x ∈ closedBall (0 : E) 1) : cutoff x = 1 := by
  unfold cutoff
  rw [min_eq_left (by linarith [mem_closedBall_zero_iff.mp hx]), max_eq_right zero_le_one]

theorem cutoff_eq_zero {x : E} (hx : 2 ≤ ‖x‖) : cutoff x = 0 := by
  unfold cutoff
  rw [min_eq_right (by linarith : 2 - ‖x‖ ≤ 1), max_eq_left (sub_nonpos.mpr hx)]

theorem cutoff_lipschitz : LipschitzWith 1 (cutoff : E → ℝ) := by
  have hsub : LipschitzWith 1 (fun u : ℝ => 2 - u) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simp only [Real.dist_eq, NNReal.coe_one, one_mul]
    rw [show (2 - a) - (2 - b) = -(a - b) by ring, abs_neg]
  have h := hsub.comp (lipschitzWith_one_norm : LipschitzWith 1 (norm : E → ℝ))
  rw [one_mul] at h
  exact (h.const_min 1).const_max 0

theorem cutoff_holder {α : ℝ} (hα : 0 ≤ α) (hα' : α ≤ 1) (x y : E) :
    ‖cutoff x - cutoff y‖ ≤ dist x y ^ α := by
  by_cases h : dist x y ≤ 1
  · have hL := cutoff_lipschitz.dist_le_mul x y
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hL
    exact hL.trans (by simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h hα hα'))
  · have h1 : ‖cutoff x - cutoff y‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      have hx := cutoff_mem_Icc x
      have hy := cutoff_mem_Icc y
      exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    exact h1.trans (Real.one_le_rpow (le_of_lt (lt_of_not_ge h)) hα)

/-- A compactly supported Hölder extension with constants independent of the
ambient normed space. The input bounds are required only on the unit ball. -/
theorem exists_compact_holder_extension [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : ContinuousOn f (closedBall 0 1))
    {M L α : ℝ} (hL : 0 ≤ L) (hα : 0 < α) (hα' : α ≤ 1)
    (hBound : ∀ x ∈ closedBall (0 : E) 1, ‖f x‖ ≤ M)
    (hHolder : ∀ x ∈ closedBall (0 : E) 1, ∀ y ∈ closedBall (0 : E) 1,
      x ≠ y → ‖f x - f y‖ ≤ L * dist x y ^ α) :
    ∃ F : E → ℝ, Continuous F ∧ HasCompactSupport F ∧
      Function.support F ⊆ closedBall 0 2 ∧ EqOn F f (closedBall 0 1) ∧
      (∀ x, ‖F x‖ ≤ M) ∧
      ∀ x y, ‖F x - F y‖ ≤ (M + 2 * L) * dist x y ^ α := by
  let g (x : E) := f (radialProjection x)
  let F (x : E) := cutoff x * g x
  have hg : Continuous g := continuousOn_univ.1
    (hf.comp radial_lipschitz.continuous.continuousOn (fun x _ => radial_mem_closedBall x))
  have hgB (x : E) : ‖g x‖ ≤ M := hBound _ (radial_mem_closedBall x)
  have hgH (x y : E) : ‖g x - g y‖ ≤ (2 * L) * dist x y ^ α := by
    by_cases heq : radialProjection x = radialProjection y
    · simp only [g, heq, sub_self, norm_zero]
      positivity
    · have hdata := hHolder _ (radial_mem_closedBall x) _ (radial_mem_closedBall y) heq
      have hpdist : dist (radialProjection x) (radialProjection y) ≤ (2 : ℝ) * dist x y := by
        exact radial_lipschitz.dist_le_mul x y
      have h2 : (2 : ℝ) ^ α ≤ 2 := by
        simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hα')
      calc
        _ ≤ L * dist (radialProjection x) (radialProjection y) ^ α := hdata
        _ ≤ L * (2 * dist x y) ^ α :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hpdist hα.le) hL
        _ ≤ _ := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) dist_nonneg]
          calc
            _ ≤ L * (2 * dist x y ^ α) := by
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (by positivity)) hL
            _ = _ := by ring
  have hsupp : Function.support F ⊆ closedBall 0 2 := by
    intro x hx
    by_contra! hx'
    have hnorm : 2 ≤ ‖x‖ := by
      rw [mem_closedBall_zero_iff] at hx'
      exact (lt_of_not_ge hx').le
    exact hx (by dsimp [F]; rw [cutoff_eq_zero hnorm, zero_mul])
  have hcomp : HasCompactSupport F :=
    (isCompact_closedBall (0 : E) 2).of_isClosed_subset isClosed_closure
      (closure_minimal hsupp isClosed_closedBall)
  refine ⟨F, cutoff_lipschitz.continuous.mul hg, hcomp, hsupp, ?_, ?_, ?_⟩
  · intro x hx
    dsimp [F, g]
    rw [cutoff_eq_one hx, radial_eq_self hx, one_mul]
  · intro x
    have hcut := cutoff_mem_Icc x
    change ‖cutoff x * g x‖ ≤ M
    rw [norm_mul, Real.norm_eq_abs (cutoff x), abs_of_nonneg hcut.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hcut.2).trans (hgB x)
  · intro x y
    have heq : F x - F y =
        cutoff x * (g x - g y) + (cutoff x - cutoff y) * g y := by dsimp [F]; ring
    have hx := cutoff_mem_Icc x
    rw [heq]
    calc
      _ ≤ ‖cutoff x * (g x - g y)‖ + ‖(cutoff x - cutoff y) * g y‖ := norm_add_le _ _
      _ ≤ 2 * L * dist x y ^ α + dist x y ^ α * M := by
        rw [norm_mul, norm_mul, Real.norm_eq_abs (cutoff x), abs_of_nonneg hx.1]
        exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hx.2).trans (hgH x y))
          (mul_le_mul (cutoff_holder hα.le hα' x y) (hgB y) (norm_nonneg _) (by positivity))
      _ = _ := by ring

end SchauderNewtonExtension

end

section

open InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped Interval Topology
open OMA.S_mo_396616

namespace SchauderNewtonOne

/-- Supremum and Hölder norms in the registered statement bound the pointwise
data of every smooth function on the closed unit ball. -/
theorem input_data_bounds {d : ℕ} {f : Space d → ℝ} (hf : ContDiff ℝ ⊤ f)
    {α : ℝ} (hα' : α < 1) :
    let B := closedBall (0 : Space d) 1
    let M := supNorm B f
    let H := holderSeminorm α B f
    0 ≤ M ∧ 0 ≤ H ∧ (∀ x ∈ B, ‖f x‖ ≤ M) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ‖f x - f y‖ ≤ H * dist x y ^ α) := by
  let B := closedBall (0 : Space d) 1
  let M := supNorm B f
  let H := holderSeminorm α B f
  have h0 : (0 : Space d) ∈ B := mem_closedBall_zero_iff.mpr (by simp)
  have hcompact : IsCompact B := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn hf.continuous.continuousOn
  have hMbd : BddAbove (range fun x : B => ‖f x‖) := by
    exact ⟨C, fun r ⟨x, hx⟩ => hx ▸ hC x x.2⟩
  have hM (x : Space d) (hx : x ∈ B) : ‖f x‖ ≤ M :=
    le_ciSup hMbd (⟨x, hx⟩ : B)
  obtain ⟨D, hD⟩ := hcompact.exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  let L := max D 0
  have hL : 0 ≤ L := le_max_right _ _
  have hLip (x y : Space d) (hx : x ∈ B) (hy : y ∈ B) : ‖f x - f y‖ ≤ L * dist x y := by
    rw [dist_eq_norm]
    exact (convex_closedBall (0 : Space d) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hf.differentiable (by simp) z) (fun z hz => (hD z hz).trans (le_max_left _ _)) hy hx
  have h2 (x y : Space d) (hx : x ∈ B) (hy : y ∈ B) : dist x y ≤ 2 := by
    have hxx : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have hyy : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
    rw [dist_eq_norm]
    exact (norm_sub_le x y).trans (by linarith)
  let T := ({0} ∪ {r : ℝ | ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ r = ‖f x - f y‖ / (dist x y) ^ α})
  have hT : BddAbove T := by
    refine ⟨L * (2 : ℝ) ^ (1 - α), ?_⟩
    rintro r (hr | ⟨x, hx, y, hy, hxy, rfl⟩)
    · have he : r = 0 := mem_singleton_iff.mp hr
      rw [he]
      positivity
    · have hdist : 0 < dist x y := dist_pos.mpr hxy
      calc
        _ ≤ (L * dist x y) / (dist x y) ^ α :=
          div_le_div_of_nonneg_right (hLip x y hx hy) (Real.rpow_nonneg hdist.le _)
        _ = L * (dist x y) ^ (1 - α) := by
          rw [mul_div_assoc]
          congr 1
          calc
            dist x y / (dist x y) ^ α = (dist x y) ^ (1 : ℝ) / (dist x y) ^ α := by rw [Real.rpow_one]
            _ = _ := (Real.rpow_sub hdist _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hdist.le (h2 x y hx hy) (by linarith)) hL
  refine ⟨(norm_nonneg _).trans (hM 0 h0), le_csSup hT (Or.inl rfl), hM, ?_⟩
  intro x hx y hy hxy
  have hdist : 0 < dist x y := dist_pos.mpr hxy
  have h := le_csSup hT (show ‖f x - f y‖ / (dist x y) ^ α ∈ T from
    Or.inr ⟨x, hx, y, hy, hxy, rfl⟩)
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hdist _)).mp h

/-- The single coordinate is a linear isometry from `Space 1` to `ℝ`. -/
noncomputable def scalarCoordinate : Space 1 ≃ₗᵢ[ℝ] ℝ := by
  let q : Space 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  refine { q.toLinearEquiv with norm_map' := ?_ }
  intro z
  change ‖z 0‖ = ‖z‖
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]

/-- One-dimensional H1 with prefactor one, by integrating the source twice. -/
theorem newtonian_one_dimensional {f : Space 1 → ℝ} (hf : ContDiff ℝ ⊤ f)
    {α : ℝ} (_hα : 0 < α) (hα' : α < 1) :
    let B := closedBall (0 : Space 1) 1
    ∃ (v : Space 1 → ℝ) (A : ℝ), 0 ≤ A ∧ A ≤ supNorm B f + holderSeminorm α B f ∧
      ContDiff ℝ 2 v ∧ (∀ x : Space 1, Δ v x = f x) ∧
      (∀ x ∈ B, ‖v x‖ ≤ A ∧ ‖fderiv ℝ v x‖ ≤ A ∧ ‖iteratedFDeriv ℝ 2 v x‖ ≤ A) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y →
        ‖iteratedFDeriv ℝ 2 v x - iteratedFDeriv ℝ 2 v y‖ ≤ A * dist x y ^ α) := by
  let e := scalarCoordinate
  let B := closedBall (0 : Space 1) 1
  let M := supNorm B f
  let H := holderSeminorm α B f
  let F (t : ℝ) := f (e.symm t)
  let w (t : ℝ) := ∫ s in (0 : ℝ)..t, F s
  let V (t : ℝ) := ∫ s in (0 : ℝ)..t, w s
  let v := V ∘ e
  obtain ⟨hM0, hH0, hM, hH⟩ := input_data_bounds hf hα'
  have hF : Continuous F := hf.continuous.comp e.symm.continuous
  have hw' (t : ℝ) : HasDerivAt w (F t) t := intervalIntegral.integral_hasDerivAt_right
    (hF.intervalIntegrable _ _) (hF.stronglyMeasurableAtFilter _ _) hF.continuousAt
  have hw : Continuous w := continuous_iff_continuousAt.2 fun t => (hw' t).continuousAt
  have hV' (t : ℝ) : HasDerivAt V (w t) t := intervalIntegral.integral_hasDerivAt_right
    (hw.intervalIntegrable _ _) (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
  have hwd : deriv w = F := funext fun t => (hw' t).deriv
  have hVd : deriv V = w := funext fun t => (hV' t).deriv
  have hwC : ContDiff ℝ 1 w := contDiff_one_iff_deriv.2
    ⟨fun t => (hw' t).differentiableAt, by rw [hwd]; exact hF⟩
  have hVC : ContDiff ℝ 2 V := by
    change ContDiff ℝ (1 + 1) V
    refine contDiff_succ_iff_deriv.2 ⟨fun t => (hV' t).differentiableAt, ?_, ?_⟩
    · simp
    · rw [hVd]
      exact hwC
  have hVtwo : iteratedDeriv 2 V = F := by
    change iteratedDeriv (1 + 1) V = F
    rw [iteratedDeriv_succ, iteratedDeriv_one, hVd, hwd]
  have hFball {s : ℝ} (hs : |s| ≤ 1) : ‖F s‖ ≤ M :=
    hM (e.symm s) (mem_closedBall_zero_iff.mpr (by simpa only [e.symm.norm_map, Real.norm_eq_abs] using hs))
  have hsegment {t s : ℝ} (ht : |t| ≤ 1) (hs : s ∈ uIoc 0 t) : |s| ≤ 1 :=
    abs_le.mpr (uIcc_subset_Icc (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) (abs_le.mp ht)
      (uIoc_subset_uIcc hs))
  have hwball {t : ℝ} (ht : |t| ≤ 1) : ‖w t‖ ≤ M := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (f := F) (fun s hs => hFball (hsegment ht hs))
    simpa [w] using h.trans (mul_le_of_le_one_right hM0 (by simpa using ht))
  have hVball {t : ℝ} (ht : |t| ≤ 1) : ‖V t‖ ≤ M := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := t) (f := w) (fun s hs => hwball (hsegment ht hs))
    simpa [V] using h.trans (mul_le_of_le_one_right hM0 (by simpa using ht))
  let U := ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ
  let T := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin 2 => (e : Space 1 →L[ℝ] ℝ))
  have htwo (x : Space 1) : iteratedFDeriv ℝ 2 v x = T (U (f x)) := by
    have hcomp := (e : Space 1 →L[ℝ] ℝ).iteratedFDeriv_comp_right hVC x (i := 2) le_rfl
    change iteratedFDeriv ℝ 2 v x = _ at hcomp
    rw [hcomp, iteratedFDeriv_eq_equiv_comp, Function.comp_apply, hVtwo]
    change T (U (f (e.symm (e x)))) = _
    rw [e.symm_apply_apply]
  have hNormT (z : ℝ) : ‖T (U z)‖ = ‖z‖ := by
    change ‖(U z).compContinuousLinearMap (fun _ : Fin 2 => (e : Space 1 →L[ℝ] ℝ))‖ = _
    rw [ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv (U z) (fun _ => e), U.norm_map]
  have hFirst (x : Space 1) : ‖fderiv ℝ v x‖ = ‖w (e x)‖ := by
    rw [← norm_iteratedFDeriv_one v]
    change ‖iteratedFDeriv ℝ 1 (V ∘ e) x‖ = _
    rw [e.norm_iteratedFDeriv_comp_right V x 1, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_one, hVd]
  have hLap (x : Space 1) : Δ v x = f x := by
    let b := EuclideanSpace.basisFun (Fin 1) ℝ
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v b]
    simp only [Fin.sum_univ_one]
    have hcomp := (e : Space 1 →L[ℝ] ℝ).iteratedFDeriv_comp_right hVC x (i := 2) le_rfl
    change iteratedFDeriv ℝ 2 v x = _ at hcomp
    rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, hVtwo]
    have hb : ‖e (b 0)‖ = 1 := (e.norm_map _).trans (b.norm_eq_one 0)
    have hs : (e (b 0)) ^ 2 = 1 := by
      rw [← sq_abs, ← Real.norm_eq_abs, hb]
      norm_num
    change (∏ i : Fin 2, e (![b 0, b 0] i)) • f (e.symm (e x)) = _
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← pow_two, hs, one_smul, e.symm_apply_apply]
  refine ⟨v, M + H, add_nonneg hM0 hH0, le_rfl, hVC.comp e.contDiff, hLap, ?_, ?_⟩
  · intro x hx
    have hex : |e x| ≤ 1 := by
      rw [← Real.norm_eq_abs, e.norm_map]
      exact mem_closedBall_zero_iff.mp hx
    have hle : M ≤ M + H := le_add_of_nonneg_right hH0
    refine ⟨(hVball hex).trans hle, ?_, ?_⟩
    · rw [hFirst]
      exact (hwball hex).trans hle
    · rw [htwo, hNormT]
      exact (hM x hx).trans hle
  · intro x hx y hy hxy
    rw [htwo, htwo, ← map_sub, ← map_sub, hNormT]
    refine (hH x hx y hy hxy).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM0) (Real.rpow_nonneg dist_nonneg _)

end SchauderNewtonOne

end

section

open Filter Set

namespace SchauderDimension

theorem polynomial_absorb (k : ℕ) {b : ℝ} (hb : 1 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, (d : ℝ)^k ≤ C * b^d := by
  obtain ⟨C, hC⟩ := (tendsto_pow_const_div_const_pow_of_one_lt k hb).bddAbove_range
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun d => ?_⟩
  apply (div_le_iff₀ (pow_pos (lt_trans zero_lt_one hb) d)).mp
  exact (hC (mem_range_self d)).trans (le_max_left _ _)

theorem shifted_shell_pow (d : ℕ) (hd : 0 < d) {s q : ℝ}
    (hs : 0 < s) (hq : 0 ≤ q) (hsmall : q ≤ s / (4 * d)) :
    s^(d+1) / 2 ≤ (s-q)^(d+1) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd'' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hn : 0 < 4 * (d : ℝ) := by positivity
  have hratio : q / s ≤ 1 / (4 * d) := (div_le_iff₀ hs).mpr (by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using hsmall)
  have hl : ((d:ℝ)+1)*(q/s) ≤ 1/2 := calc
    _ ≤ (2*(d:ℝ))*(1/(4*d)) := mul_le_mul (by linarith) hratio
      (div_nonneg hq hs.le) (by positivity)
    _ = _ := by field_simp; norm_num
  have hr : -2 ≤ -(q/s) := by
    have hp : 1 / (4 * (d : ℝ)) ≤ 1 := (div_le_iff₀ hn).mpr (by linarith)
    linarith
  have hb := one_add_mul_le_pow hr (d+1)
  have he : (1/2 : ℝ) ≤ (1 - q / s)^(d+1) := by
    simpa only [sub_eq_add_neg] using (show (1/2 : ℝ) ≤ (1 + -(q/s))^(d+1) from
      (show (1/2 : ℝ) ≤ 1 + (((d+1 : ℕ) : ℝ)) * -(q/s) by
        push_cast
        linarith).trans hb)
  have hprod : (1-q/s)*s = s-q := by field_simp
  calc
    s^(d+1)/2 = (1/2 : ℝ)*s^(d+1) := by ring
    _ ≤ (1-q/s)^(d+1)*s^(d+1) := mul_le_mul_of_nonneg_right he (pow_nonneg hs.le _)
    _ = (s-q)^(d+1) := by rw [← mul_pow, hprod]

end SchauderDimension

end

section

open Metric Set

namespace SchauderNewtonTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
private theorem shifted_inverse_power_le {d : ℕ} (hd : 0 < d) {s q : ℝ}
    (hs : 0 < s) (hq : 0 ≤ q) (hsmall : q ≤ s / (4 * d)) :
    0 < s - q ∧ (s - q) ^ (-(d : ℝ) - 1) ≤ 2 * s ^ (-(d : ℝ) - 1) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq4 : q ≤ s / 4 := hsmall.trans
    (div_le_div_of_nonneg_left hs.le (by norm_num) (by linarith))
  have hsQ : 0 < s - q := by linarith
  refine ⟨hsQ, ?_⟩
  have he : -(d : ℝ) - 1 = -((d + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [he, Real.rpow_neg hsQ.le, Real.rpow_neg hs.le,
    Real.rpow_natCast, Real.rpow_natCast]
  calc
    _ ≤ (s ^ (d + 1) / 2)⁻¹ :=
      inv_anti₀ (by positivity) (SchauderDimension.shifted_shell_pow d hd hs hq hsmall)
    _ = _ := by rw [inv_div, div_eq_mul_inv]

/-- Comparing kernel arguments at relative separation at most `1/(4d)`
preserves the original exterior power with an absolute loss of at most two. -/
theorem newtonHessian_shifted_shell {d : ℕ} (hd : 0 < d) {x y : E} (hx : x ≠ 0)
    (hsmall : dist x y ≤ ‖x‖ / (4 * (d : ℝ))) :
    ‖SchauderNewtonLimit.newtonHessian d x - SchauderNewtonLimit.newtonHessian d y‖ ≤
      2 * (d : ℝ) * ((d : ℝ) + 5) * ‖x‖ ^ (-(d : ℝ) - 1) * dist x y := by
  let s := ‖x‖
  let q := dist x y
  let T := closedBall x q
  have hs : 0 < s := norm_pos_iff.mpr hx
  have hq : 0 ≤ q := dist_nonneg
  obtain ⟨hsQ, hPow⟩ := shifted_inverse_power_le hd hs hq hsmall
  have hxT : x ∈ T := mem_closedBall_self hq
  have hyT : y ∈ T := mem_closedBall.mpr (le_of_eq (dist_comm y x))
  have hAway (z : E) (hz : z ∈ T) : s - q ≤ ‖z‖ := by
    have hdist : dist z x ≤ q := mem_closedBall.mp hz
    have hTri : ‖x‖ ≤ dist z x + ‖z‖ := by
      simpa only [dist_zero_right, dist_comm x z] using dist_triangle x z (0 : E)
    dsimp [s]
    linarith
  have he := SchauderNewtonLimit.newtonHessian_sub_le (Nat.cast_nonneg d) hsQ
    (convex_closedBall x q) hAway hxT hyT
  refine he.trans ?_
  change (d : ℝ) * ((d : ℝ) + 5) * (s - q) ^ (-(d : ℝ) - 1) * q ≤
    2 * (d : ℝ) * ((d : ℝ) + 5) * s ^ (-(d : ℝ) - 1) * q
  calc
    _ ≤ (d : ℝ) * ((d : ℝ) + 5) * (2 * s ^ (-(d : ℝ) - 1)) * q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by positivity)) hq
    _ = _ := by ring

end SchauderNewtonTail

end

section

open Filter InnerProductSpace MeasureTheory Metric Set
open scoped RealInnerProductSpace Topology

namespace SchauderNewtonHolder

open SchauderNewtonAnnuli SchauderNewtonHessianLimit SchauderNewtonLimit SchauderNewtonMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem angular (z u v : E) (hz : z ≠ 0) :
    newtonHessian ((Module.finrank ℝ E : ℝ)) z ![u, v] =
      (⟪u, v⟫_ℝ - ((Module.finrank ℝ E : ℝ)) * (⟪‖z‖⁻¹ • z, u⟫_ℝ * ⟪‖z‖⁻¹ • z, v⟫_ℝ)) * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ))) := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [newtonHessian, radiusHessian_apply, real_inner_smul_left, real_inner_smul_left,
    ← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le]
  push_cast
  rw [show 2 * (-((Module.finrank ℝ E : ℝ)) / 2) = -((Module.finrank ℝ E : ℝ)) by ring, show 2 * (-((Module.finrank ℝ E : ℝ)) / 2 - 1) = -((Module.finrank ℝ E : ℝ)) + (-2) by ring,
    Real.rpow_add hp]
  simp only [Real.rpow_neg hp.le, Real.rpow_two]
  field_simp [hp.ne']

private theorem aesmK : AEStronglyMeasurable (normalizedLimitHessian : E → (E [×2]→L[ℝ] ℝ)) (volume : Measure E) := by
  let K (ε : ℝ) := SchauderNewtonHessianBound.normalizedHessian (E := E) (if 0 < ε then ε else 1)
  apply aestronglyMeasurable_of_tendsto_ae (𝓝[Ioi 0] (0 : ℝ)) (f := K)
  · intro ε
    exact (SchauderNewtonHessianBound.continuous_normalizedHessian (by split <;> positivity)).aestronglyMeasurable
  · filter_upwards [(volume : Measure E).ae_ne (0 : E)] with z hz
    refine ((softenedKernel_tendsto_hessian ((Module.finrank ℝ E : ℝ)) hz).const_smul ((surfaceArea E))⁻¹).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    simp only [K, if_pos (show 0 < ε from hε), SchauderNewtonHessianBound.normalizedHessian]

private theorem K_norm {z : E} (hz : z ≠ 0) :
    ‖normalizedLimitHessian z‖ ≤ (((surfaceArea E))⁻¹ * (((Module.finrank ℝ E : ℝ)) + 1)) * ‖z‖ ^ (-((Module.finrank ℝ E : ℝ))) := by
  have hσ : 0 < ((surfaceArea E)) := surfaceArea_pos
  rw [normalizedLimitHessian, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hσ.le), mul_assoc]
  exact mul_le_mul_of_nonneg_left (newtonHessian_norm_le (by positivity) hz) (by positivity)

private theorem K_integrable_away {S : Set E} (hS : MeasurableSet S) {r R : ℝ} (hr : 0 < r)
    (hSlo : ∀ z ∈ S, r ≤ ‖z‖) (hShi : S ⊆ closedBall 0 R) :
    IntegrableOn (normalizedLimitHessian : E → (E [×2]→L[ℝ] ℝ)) S := by
  have hC : IntegrableOn (fun _ : E => (((surfaceArea E))⁻¹ * (((Module.finrank ℝ E : ℝ)) + 1)) * r ^ (-((Module.finrank ℝ E : ℝ)))) S :=
    integrableOn_const (lt_of_le_of_lt (measure_mono hShi) (isCompact_closedBall _ _).measure_lt_top).ne
  refine hC.mono' (aesmK.mono_measure Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem hS] with z hz
  have hlo := hSlo z hz
  exact (K_norm (norm_pos_iff.mp (hr.trans_le hlo))).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hr hlo (neg_nonpos.mpr (Nat.cast_nonneg _)))
    (mul_nonneg (inv_nonneg.mpr surfaceArea_pos.le) (by positivity)))

private theorem polar_annulus_cancel {r R : ℝ} (hr : 0 < r) :
    (∫ z in annulus (0 : E) r R, normalizedLimitHessian z) = 0 := by
  let μ := (volume : Measure E).restrict (annulus 0 r R)
  have hI : Integrable (normalizedLimitHessian : E → (E [×2]→L[ℝ] ℝ)) μ := by
    refine K_integrable_away (R := R) (measurableSet_annulus (0 : E) r R) hr ?_ ?_
    · intro z hz
      simpa only [dist_zero_right] using hz.1.le
    · exact fun _ hz => hz.2.le
  ext m : 1
  let e := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) ℝ m
  change e (∫ z, normalizedLimitHessian z ∂μ) = 0
  rw [← e.integral_comp_comm hI]
  let g : ℝ → ℝ := (Ioo r R).indicator (fun t => -((surfaceArea E))⁻¹ * t ^ (-((Module.finrank ℝ E : ℝ))))
  have heq : (∫ z, e (normalizedLimitHessian z) ∂μ) =
      ∫ z : E, (((Module.finrank ℝ E : ℝ)) * (⟪‖z‖⁻¹ • z, m 0⟫_ℝ * ⟪‖z‖⁻¹ • z, m 1⟫_ℝ) -
        ⟪m 0, m 1⟫_ℝ) * g ‖z‖ := by
    change (∫ z in annulus (0 : E) r R, e (normalizedLimitHessian z)) = _
    rw [← integral_indicator (measurableSet_annulus (0 : E) r R)]
    apply integral_congr_ae
    filter_upwards [(volume : Measure E).ae_ne (0 : E)] with z hz
    have hm : (![m 0, m 1] : Fin 2 → E) = m := by funext i; fin_cases i <;> rfl
    by_cases ha : z ∈ annulus (0 : E) r R
    · have ha' : ‖z‖ ∈ Ioo r R := by simpa only [annulus, mem_ofPred_eq, dist_zero_right, mem_Ioo] using ha
      rw [indicator_of_mem ha, show g ‖z‖ = _ by exact indicator_of_mem ha' _]
      change ((surfaceArea E))⁻¹ * newtonHessian ((Module.finrank ℝ E : ℝ)) z m = _
      rw [← hm, angular z (m 0) (m 1) hz]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · have ha' : ‖z‖ ∉ Ioo r R := by simpa only [annulus, mem_ofPred_eq, dist_zero_right, mem_Ioo] using ha
      rw [indicator_of_notMem ha, show g ‖z‖ = 0 from indicator_of_notMem ha' _, mul_zero]
  exact heq.trans (SchauderSphereMoments.integral_radial_hessian_factor (m 0) (m 1) g)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
private theorem norm_centered_sub (x z : E) : ‖x - z‖ = dist z x := by
  rw [dist_eq_norm, norm_sub_rev]

omit [Nontrivial E] in
private theorem translate_integral {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (x : E) (A : Set ℝ) (hA : MeasurableSet A) (g : E → W) :
    (∫ z in {z : E | dist z x ∈ A}, g (x - z)) =
      ∫ z in {z : E | ‖z‖ ∈ A}, g z := by
  have hmx : MeasurableSet {z : E | dist z x ∈ A} :=
    (continuous_id.dist continuous_const).measurable hA
  have hm0 : MeasurableSet {z : E | ‖z‖ ∈ A} := continuous_norm.measurable hA
  rw [← integral_indicator hmx, ← integral_indicator hm0]
  calc
    _ = ∫ z : E, {z : E | ‖z‖ ∈ A}.indicator g (x - z) := by
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ {z : E | dist z x ∈ A}
      · have ht : x - z ∈ {z : E | ‖z‖ ∈ A} := by
          change ‖x - z‖ ∈ A
          rwa [norm_centered_sub]
        rw [indicator_of_mem hz, indicator_of_mem ht]
      · have ht : x - z ∉ {z : E | ‖z‖ ∈ A} := by
          change ‖x - z‖ ∉ A
          rwa [norm_centered_sub]
        rw [indicator_of_notMem hz, indicator_of_notMem ht]
    _ = _ := integral_sub_left_eq_self _ volume x

private theorem annulus_cancel (x : E) {r R : ℝ} (hr : 0 < r) :
    (∫ z in annulus x r R, normalizedLimitHessian (x - z)) = 0 := by
  rw [show (∫ z in annulus x r R, normalizedLimitHessian (x - z)) =
      ∫ z in annulus (0 : E) r R, normalizedLimitHessian z by
        simpa only [annulus, mem_Ioo, ← dist_zero_right] using
          translate_integral x (Ioo r R) measurableSet_Ioo (normalizedLimitHessian : E → (E [×2]→L[ℝ] ℝ))]
  exact polar_annulus_cancel hr

private noncomputable def residual (F : E → ℝ) (x z : E) : (E [×2]→L[ℝ] ℝ) :=
  (F z - F x) • normalizedLimitHessian (x - z)

/-- The centered representation used in the regularization limit. -/
noncomputable def hessianResidual (F : E → ℝ) (x : E) : (E [×2]→L[ℝ] ℝ) :=
  ∫ z in ball (0 : E) 4, (F (x - z) - F x) • normalizedLimitHessian z

omit [Nontrivial E] in
theorem hessianResidual_eq_translate (F : E → ℝ) (x : E) :
    hessianResidual F x = ∫ z in ball x 4, residual F x z := by
  symm
  simpa only [hessianResidual, residual, sub_sub_cancel, mem_Iio, ball, ← dist_zero_right] using
    translate_integral x (Iio 4) measurableSet_Iio
      (fun z => (F (x - z) - F x) • normalizedLimitHessian z)

private theorem shiftedK_meas (x : E) :
    AEStronglyMeasurable (fun z => normalizedLimitHessian (x - z) : E → (E [×2]→L[ℝ] ℝ)) volume :=
  aesmK.comp_measurePreserving ((volume : Measure E).measurePreserving_sub_left x)

private theorem residual_bound {F : E → ℝ} {α L : ℝ}
    (hHold : ∀ x z, ‖F z - F x‖ ≤ L * dist z x ^ α) {x z : E} (hz : z ≠ x) :
    ‖residual F x z‖ ≤ (((surfaceArea E))⁻¹ * (((Module.finrank ℝ E : ℝ)) + 1) * L) * dist z x ^ (α - ((Module.finrank ℝ E : ℝ))) := by
  have hp : 0 < dist z x := dist_pos.mpr hz
  have hK := K_norm (sub_ne_zero.mpr hz.symm)
  rw [norm_centered_sub] at hK
  rw [residual, norm_smul]
  calc
    _ ≤ (L * dist z x ^ α) * ((((surfaceArea E))⁻¹ * (((Module.finrank ℝ E : ℝ)) + 1)) * dist z x ^ (-((Module.finrank ℝ E : ℝ)))) :=
      mul_le_mul (hHold x z) hK (norm_nonneg _) ((norm_nonneg _).trans (hHold x z))
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hp]; ring

private theorem residual_integrable {F : E → ℝ} (hF : Continuous F) {α L : ℝ} (hα : 0 < α)
    (hHold : ∀ x z, ‖F z - F x‖ ≤ L * dist z x ^ α) (x : E) {R : ℝ} (hR : 0 < R) :
    IntegrableOn (residual F x) (ball x R) := by
  have ht := integrableOn_ball_radial_power (volume : Measure E) x hR hα
  refine (ht.const_mul (((surfaceArea E))⁻¹ * (((Module.finrank ℝ E : ℝ)) + 1) * L)).mono' ?_ ?_
  · exact (((hF.sub continuous_const).aestronglyMeasurable.smul (shiftedK_meas x)).mono_measure
      Measure.restrict_le_self)
  · filter_upwards [((volume : Measure E).ae_ne x).filter_mono (ae_mono Measure.restrict_le_self)]
      with z hz
    exact residual_bound hHold hz

private theorem near_bound {F : E → ℝ} {α L : ℝ} (hα : 0 < α)
    (hHold : ∀ x z, ‖F z - F x‖ ≤ L * dist z x ^ α) (x : E) {R : ℝ} (hR : 0 < R) :
    ‖∫ z in ball x R, residual F x z‖ ≤ (((Module.finrank ℝ E : ℝ)) + 1) * L * (R ^ α / α) := by
  have hσ : 0 < ((surfaceArea E)) := surfaceArea_pos
  have ht := integrableOn_ball_radial_power (volume : Measure E) x hR hα
  calc
    _ ≤ ∫ z in ball x R, (((surfaceArea E))⁻¹ * (((Module.finrank ℝ E : ℝ)) + 1) * L) * dist z x ^ (α - ((Module.finrank ℝ E : ℝ))) :=
      norm_integral_le_of_norm_le (ht.const_mul _) (by
        filter_upwards [((volume : Measure E).ae_ne x).filter_mono (ae_mono Measure.restrict_le_self)]
          with z hz
        exact residual_bound hHold hz)
    _ = _ := by
      rw [integral_const_mul, ball_radial_power_eq volume x hR.le hα,
        Measure.toSphere_real_apply_univ, ← surfaceArea]
      field_simp [hσ.ne']

omit [Nontrivial E] in
private theorem radial_integrable_annulus (x : E) {r R p : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z : E => dist z x ^ p) (annulus x r R) := by
  have hcompact : IsCompact (shell x r R) :=
    (isCompact_closedBall x R).of_isClosed_subset
      (isClosed_Icc.preimage (continuous_id.dist continuous_const)) (fun _ hz => hz.2)
  have hc : ContinuousOn (fun z : E => (dist z x) ^ p) (shell x r R) :=
    (continuous_id.dist continuous_const).continuousOn.rpow_const fun _ hz =>
      Or.inl (hr.trans_le hz.1).ne'
  exact (hc.integrableOn_compact hcompact).mono_set (fun _ hz => ⟨hz.1.le, hz.2.le⟩)

private theorem shiftedK_integrable (x : E) {r R : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z => normalizedLimitHessian (x - z)) (annulus x r R) := by
  have ht := radial_integrable_annulus x (R := R) (p := -((Module.finrank ℝ E : ℝ))) hr
  refine (ht.const_mul (((surfaceArea E))⁻¹ * (((Module.finrank ℝ E : ℝ)) + 1))).mono'
    ((shiftedK_meas x).mono_measure Measure.restrict_le_self) ?_
  filter_upwards [ae_restrict_mem (measurableSet_annulus x r R)] with z hz
  have hK := K_norm (sub_ne_zero.mpr (dist_pos.mp (hr.trans hz.1)).symm)
  simpa only [norm_centered_sub] using hK

private theorem near_far_split {F : E → ℝ} {x : E} {r R : ℝ} (hr : r ≤ R)
    (hI : IntegrableOn (residual F x) (ball x R)) :
    (∫ z in ball x R, residual F x z) =
      (∫ z in ball x r, residual F x z) + (∫ z in annulus x r R, residual F x z) := by
  have havoid : ∀ᵐ z : E ∂volume, z ∉ sphere x r := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq] using ((volume : Measure E).addHaar_sphere x r)
  have hs : ball x R \ ball x r =ᵐ[(volume : Measure E)] annulus x r R := by
    filter_upwards [havoid] with z hz
    have hne : dist z x ≠ r := hz
    change (dist z x < R ∧ ¬ dist z x < r) = (r < dist z x ∧ dist z x < R)
    simp only [not_lt]
    rw [and_comm, le_iff_lt_or_eq]
    simp [hne.symm]
  have hsplit := setIntegral_sdiff (s := ball x R) (t := ball x r) measurableSet_ball hI
    (ball_subset_ball hr)
  calc
    _ = (∫ z in ball x r, residual F x z) +
        ((∫ z in ball x R, residual F x z) - (∫ z in ball x r, residual F x z)) := by abel
    _ = _ := congrArg _ (hsplit.symm.trans (setIntegral_congr_set (f := residual F x) hs))

private theorem mismatch_radial_bound (G : E → (E [×2]→L[ℝ] ℝ)) {x y : E} {r R q β C : ℝ}
    (hxy : dist x y ≤ q) (hr : 0 < r) (hsep : r + q < R - q) (hβ : β ≤ 1) (hC : 0 ≤ C)
    (hG : ∀ z ∈ annulus x r R \ annulus y r R, ‖G z‖ ≤ C * dist z x ^ (β - ((Module.finrank ℝ E : ℝ)))) :
    ‖∫ z in annulus x r R \ annulus y r R, G z‖ ≤
      C * ((surfaceArea E)) * (q * (r ^ (β - 1) + (R - q) ^ (β - 1))) := by
  let A := annulus x r R \ annulus y r R
  have hA : MeasurableSet A := (measurableSet_annulus x r R).diff (measurableSet_annulus y r R)
  have ht : IntegrableOn (fun z => dist z x ^ (β - ((Module.finrank ℝ E : ℝ)))) A :=
    (radial_integrable_annulus x hr).mono_set sdiff_subset
  calc
    _ ≤ ∫ z in A, C * dist z x ^ (β - ((Module.finrank ℝ E : ℝ))) :=
      norm_integral_le_of_norm_le (ht.const_mul C)
        (by filter_upwards [ae_restrict_mem hA] with z hz; exact hG z hz)
    _ ≤ C * (((surfaceArea E)) * (q * (r ^ (β - 1) + (R - q) ^ (β - 1)))) := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ hC
      simpa only [Measure.toSphere_real_apply_univ, surfaceArea] using
        annulus_sdiff_radial_power_le volume hxy hr hsep hβ
    _ = _ := by ring

private theorem mismatch_residual {F : E → ℝ} {x y : E} {r R q α L : ℝ}
    (hxy : dist x y ≤ q) (hr : 0 < r) (hsep : r + q < R - q) (hα : α ≤ 1) (hL : 0 ≤ L)
    (hHold : ∀ x z, ‖F z - F x‖ ≤ L * dist z x ^ α) :
    ‖∫ z in annulus x r R \ annulus y r R, residual F x z‖ ≤
      (((Module.finrank ℝ E : ℝ)) + 1) * L * (q * (r ^ (α - 1) + (R - q) ^ (α - 1))) := by
  have hσ : 0 < ((surfaceArea E)) := surfaceArea_pos
  have hbound := mismatch_radial_bound (residual F x) hxy hr hsep hα
    (C := ((surfaceArea E))⁻¹ * (((Module.finrank ℝ E : ℝ)) + 1) * L) (by positivity)
    (fun z hz => residual_bound hHold (dist_pos.mp (hr.trans hz.1.1)))
  have heq : ((surfaceArea E))⁻¹ * (((Module.finrank ℝ E : ℝ)) + 1) * L * ((surfaceArea E)) = (((Module.finrank ℝ E : ℝ)) + 1) * L := by field_simp [hσ.ne']
  rwa [heq] at hbound

private theorem mismatch_K {x y : E} {r R q : ℝ}
    (hxy : dist x y ≤ q) (hr : 0 < r) (hsep : r + q < R - q) :
    ‖∫ z in annulus x r R \ annulus y r R, normalizedLimitHessian (x - z)‖ ≤
      (((Module.finrank ℝ E : ℝ)) + 1) * (q * (r ^ (-1 : ℝ) + (R - q) ^ (-1 : ℝ))) := by
  have hσ : 0 < ((surfaceArea E)) := surfaceArea_pos
  have h := mismatch_radial_bound (fun z => normalizedLimitHessian (x - z)) hxy hr hsep
      (β := 0) (C := ((surfaceArea E))⁻¹ * (((Module.finrank ℝ E : ℝ)) + 1)) (by norm_num) (by positivity) (fun z hz => by
        have hK := K_norm (sub_ne_zero.mpr (dist_pos.mp (hr.trans hz.1.1)).symm)
        simpa only [norm_centered_sub, zero_sub] using hK)
  have heq : ((surfaceArea E))⁻¹ * (((Module.finrank ℝ E : ℝ)) + 1) * ((surfaceArea E)) = (((Module.finrank ℝ E : ℝ)) + 1) := by field_simp [hσ.ne']
  rwa [heq, zero_sub] at h

private theorem common_shift_bound {F : E → ℝ} {x y : E} {r R α L : ℝ}
    (hr : 0 < r) (hrr : r ≤ R) (hsmall : 4 * ((Module.finrank ℝ E : ℝ)) * dist x y ≤ r)
    (hα : α < 1) (hL : 0 ≤ L)
    (hHold : ∀ x z, ‖F z - F x‖ ≤ L * dist z x ^ α) :
    ‖∫ z in annulus x r R ∩ annulus y r R,
      (F z - F x) • (normalizedLimitHessian (x - z) - normalizedLimitHessian (y - z))‖ ≤
      (2 * ((Module.finrank ℝ E : ℝ)) * (((Module.finrank ℝ E : ℝ)) + 5) * L * dist x y) * (r ^ (α - 1) / (1 - α)) := by
  let A := annulus x r R ∩ annulus y r R
  let C := ((surfaceArea E))⁻¹ * (2 * ((Module.finrank ℝ E : ℝ)) * (((Module.finrank ℝ E : ℝ)) + 5) * L * dist x y)
  have hσ : 0 < ((surfaceArea E)) := surfaceArea_pos
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
  have hd' : 0 < ((Module.finrank ℝ E : ℝ)) := Nat.cast_pos.mpr hd
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : MeasurableSet A := (measurableSet_annulus x r R).inter (measurableSet_annulus y r R)
  have ht : IntegrableOn (fun z => dist z x ^ (α - 1 - ((Module.finrank ℝ E : ℝ)))) (shell x r R) := by
    have hcompact : IsCompact (shell x r R) := (isCompact_closedBall x R).of_isClosed_subset
      (isClosed_Icc.preimage (continuous_id.dist continuous_const)) (fun _ hz => hz.2)
    exact ((continuous_id.dist continuous_const).continuousOn.rpow_const (p := α - 1 - ((Module.finrank ℝ E : ℝ)))
      (fun _ hz => Or.inl (hr.trans_le hz.1).ne')).integrableOn_compact hcompact
  have hAS : A ⊆ shell x r R := fun _ hz => ⟨hz.1.1.le, hz.1.2.le⟩
  have hpoint (z : E) (hz : z ∈ A) :
      ‖(F z - F x) • (normalizedLimitHessian (x - z) - normalizedLimitHessian (y - z))‖ ≤
        C * dist z x ^ (α - 1 - ((Module.finrank ℝ E : ℝ))) := by
    have hp : 0 < dist z x := hr.trans hz.1.1
    have harg : ‖x - z‖ = dist z x := norm_centered_sub x z
    have hdx : dist (x - z) (y - z) = dist x y := by
      simp only [dist_eq_norm, sub_sub_sub_cancel_right]
    have hrel : dist (x - z) (y - z) ≤ ‖x - z‖ / (4 * ((Module.finrank ℝ E : ℝ))) := by
      rw [harg, hdx, le_div_iff₀ (by positivity)]
      exact (mul_comm (dist x y) (4 * ((Module.finrank ℝ E : ℝ))) ▸ hsmall).trans hz.1.1.le
    have hk := SchauderNewtonTail.newtonHessian_shifted_shell hd
      (sub_ne_zero.mpr (dist_pos.mp hp).symm) hrel
    rw [harg, hdx] at hk
    have hk' : ‖normalizedLimitHessian (x - z) - normalizedLimitHessian (y - z)‖ ≤
        ((surfaceArea E))⁻¹ * (2 * ((Module.finrank ℝ E : ℝ)) * (((Module.finrank ℝ E : ℝ)) + 5) * dist z x ^ (-((Module.finrank ℝ E : ℝ)) - 1) * dist x y) := by
      unfold normalizedLimitHessian
      rw [← smul_sub (((surfaceArea E))⁻¹) (newtonHessian ((Module.finrank ℝ E : ℝ)) (x - z)) (newtonHessian ((Module.finrank ℝ E : ℝ)) (y - z)), norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hσ.le)]
      exact mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr hσ.le)
    rw [norm_smul]
    calc
      _ ≤ (L * dist z x ^ α) * (((surfaceArea E))⁻¹ * (2 * ((Module.finrank ℝ E : ℝ)) * (((Module.finrank ℝ E : ℝ)) + 5) * dist z x ^ (-((Module.finrank ℝ E : ℝ)) - 1) * dist x y)) :=
        mul_le_mul (hHold x z) hk' (norm_nonneg _) ((norm_nonneg _).trans (hHold x z))
      _ = _ := by
        rw [show α - 1 - ((Module.finrank ℝ E : ℝ)) = α + (-((Module.finrank ℝ E : ℝ)) - 1) by ring, Real.rpow_add hp]
        dsimp [C]
        ring
  calc
    _ ≤ ∫ z in A, C * dist z x ^ (α - 1 - ((Module.finrank ℝ E : ℝ))) :=
      norm_integral_le_of_norm_le ((ht.mono_set hAS).const_mul C)
        (by filter_upwards [ae_restrict_mem hA] with z hz; exact hpoint z hz)
    _ ≤ C * (((surfaceArea E)) * (r ^ (α - 1) / (1 - α))) := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ hC
      refine (setIntegral_mono_set ht (Filter.Eventually.of_forall fun z =>
        Real.rpow_nonneg (dist_nonneg : 0 ≤ dist z x) _) (Filter.Eventually.of_forall hAS)).trans ?_
      simpa only [Measure.toSphere_real_apply_univ, surfaceArea, neg_sub] using
        shell_radial_power_tail_le volume x hr hrr (show α - 1 < 0 by linarith)
    _ = _ := by dsimp [C]; field_simp [hσ.ne']

private theorem common_K_bound {x y : E} {r R q : ℝ}
    (hxy : dist y x ≤ q) (hr : 0 < r) (hsep : r + q < R - q) :
    ‖∫ z in annulus x r R ∩ annulus y r R, normalizedLimitHessian (y - z)‖ ≤
      (((Module.finrank ℝ E : ℝ)) + 1) * (q * (r ^ (-1 : ℝ) + (R - q) ^ (-1 : ℝ))) := by
  have hs := integral_inter_add_sdiff (measurableSet_annulus x r R)
    (shiftedK_integrable y (R := R) hr)
  rw [inter_comm, annulus_cancel y hr] at hs
  calc
    _ = ‖-(∫ z in annulus y r R \ annulus x r R, normalizedLimitHessian (y - z))‖ :=
      congrArg norm (eq_neg_of_add_eq_zero_left hs)
    _ ≤ _ := by rw [norm_neg]; exact mismatch_K hxy hr hsep

private theorem small_distance_decomposition {F : E → ℝ} (hF : Continuous F) {α L : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hL : 0 ≤ L)
    (hHold : ∀ x z, ‖F z - F x‖ ≤ L * dist z x ^ α)
    {x y : E} {r : ℝ} (hr : 0 < r) (hsep : r + dist x y < 4 - dist x y)
    (hsmall : 4 * ((Module.finrank ℝ E : ℝ)) * dist x y ≤ r) :
    let q := dist x y
    ‖hessianResidual F x - hessianResidual F y‖ ≤
      2 * ((((Module.finrank ℝ E : ℝ)) + 1) * L * (r ^ α / α)) +
      2 * ((((Module.finrank ℝ E : ℝ)) + 1) * L * (q * (r ^ (α - 1) + (4 - q) ^ (α - 1)))) +
      ((2 * ((Module.finrank ℝ E : ℝ)) * (((Module.finrank ℝ E : ℝ)) + 5) * L * q) * (r ^ (α - 1) / (1 - α)) +
        (L * q ^ α) * ((((Module.finrank ℝ E : ℝ)) + 1) * (q * (r ^ (-1 : ℝ) + (4 - q) ^ (-1 : ℝ))))) := by
  let q := dist x y
  let Ax := annulus x r 4
  let Ay := annulus y r 4
  let S := Ax ∩ Ay
  let Kx (z : E) := normalizedLimitHessian (x - z)
  let Ky (z : E) := normalizedLimitHessian (y - z)
  let Gx := residual F x
  let Gy := residual F y
  let U (z : E) : (E [×2]→L[ℝ] ℝ) := (F z - F x) • (Kx z - Ky z)
  let W (z : E) : (E [×2]→L[ℝ] ℝ) := (F y - F x) • Ky z
  have hq : 0 ≤ q := dist_nonneg
  have hrR : r ≤ 4 := by linarith
  have hrq : r + q < 4 - q := hsep
  have hl : dist y x ≤ q := le_of_eq (dist_comm y x)
  have hAx : MeasurableSet Ax := measurableSet_annulus x r 4
  have hAy : MeasurableSet Ay := measurableSet_annulus y r 4
  have hS := hAx.inter hAy
  have hIx := residual_integrable hF hα hHold x (R := 4) (by norm_num)
  have hIy := residual_integrable hF hα hHold y (R := 4) (by norm_num)
  have hGx : IntegrableOn Gx Ax := hIx.mono_set (fun _ hz => hz.2)
  have hGy : IntegrableOn Gy Ay := hIy.mono_set (fun _ hz => hz.2)
  have hGxS : IntegrableOn Gx S := hGx.mono_set inter_subset_left
  have hGyS : IntegrableOn Gy S := hGy.mono_set inter_subset_right
  have hKyS : IntegrableOn Ky S := (shiftedK_integrable y hr).mono_set inter_subset_right
  have hWI : IntegrableOn W S := Integrable.smul (F y - F x) hKyS
  have hpoint (z : E) : Gx z - Gy z = U z + W z := by
    dsimp [Gx, Gy, residual, U, W, Kx, Ky]
    module
  have hUI : IntegrableOn U S := by
    have hV := (hGxS.sub hGyS).sub hWI
    refine hV.congr_fun (fun z _ => ?_) hS
    change Gx z - Gy z - W z = U z
    rw [hpoint, add_sub_cancel_right]
  have hcommon : (∫ z in S, Gx z) - (∫ z in S, Gy z) =
      (∫ z in S, U z) + ∫ z in S, W z := by
    rw [← integral_sub hGxS hGyS]
    exact (setIntegral_congr_fun hS (fun z _ => hpoint z)).trans (integral_add hUI hWI)
  have hW : ‖∫ z in S, W z‖ ≤
      (L * q ^ α) * ((((Module.finrank ℝ E : ℝ)) + 1) * (q * (r ^ (-1 : ℝ) + (4 - q) ^ (-1 : ℝ)))) := by
    simp only [W, integral_smul, norm_smul]
    have hFy : ‖F y - F x‖ ≤ L * q ^ α := by simpa only [q, dist_comm y x] using hHold x y
    exact mul_le_mul hFy (common_K_bound hl hr hrq) (norm_nonneg _) ((norm_nonneg _).trans hFy)
  have hU := common_shift_bound (F := F) (x := x) (y := y) hr hrR hsmall hα₁ hL hHold
  have ha := near_far_split hrR hIx
  have hb := near_far_split hrR hIy
  have hc := (integral_inter_add_sdiff hAy hGx).symm
  have he := (integral_inter_add_sdiff hAx hGy).symm
  rw [inter_comm Ay Ax] at he
  have hexpand : hessianResidual F x - hessianResidual F y =
        ((∫ z in ball x r, Gx z) - (∫ z in ball y r, Gy z)) +
        ((∫ z in Ax \ Ay, Gx z) - (∫ z in Ay \ Ax, Gy z)) +
        ((∫ z in S, U z) + (∫ z in S, W z)) := by
    rw [hessianResidual_eq_translate, hessianResidual_eq_translate, ha, hb]
    change ((∫ z in ball x r, Gx z) + (∫ z in Ax, Gx z)) -
        ((∫ z in ball y r, Gy z) + (∫ z in Ay, Gy z)) = _
    rw [hc, he, ← hcommon]
    abel
  rw [hexpand]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)))
    (norm_add_le _ _)) |>.trans ?_
  have hNearX := near_bound hα hHold x hr
  have hNearY := near_bound hα hHold y hr
  have hLostX := mismatch_residual (x := x) (y := y) (R := 4) le_rfl hr hrq hα₁.le hL hHold
  have hLostY' := mismatch_residual (x := y) (y := x) (R := 4) hl hr hrq hα₁.le hL hHold
  calc
    _ ≤ _ + _ + (_ + _) :=
      add_le_add (add_le_add (add_le_add hNearX hNearY) (add_le_add hLostX hLostY'))
        (add_le_add hU hW)
    _ = _ := by dsimp [q]; ring

private theorem scale_power_le {d q α : ℝ} (hd : 1 ≤ d) (hq : 0 ≤ q) (hα : α ≤ 1) :
    (4 * d * q) ^ α ≤ 4 * d * q ^ α := by
  have h4d : 1 ≤ 4 * d := by linarith
  rw [Real.mul_rpow (by positivity) hq]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hq α)
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h4d hα

private theorem scale_shell_le {q r R β : ℝ} (hq : 0 < q) (hqr : q ≤ r)
    (hrR : r ≤ R) (hβ : β ≤ 1) :
    q * (r ^ (β - 1) + R ^ (β - 1)) ≤ 2 * q ^ β := by
  have h₁ := Real.rpow_le_rpow_of_nonpos hq hqr (sub_nonpos.mpr hβ)
  have h₂ := Real.rpow_le_rpow_of_nonpos hq (hqr.trans hrR) (sub_nonpos.mpr hβ)
  have hqpow : q ^ β = q * q ^ (β - 1) := by
    conv_lhs => rw [show β = 1 + (β - 1) by ring, Real.rpow_add hq, Real.rpow_one]
  calc
    _ ≤ q * (q ^ (β - 1) + q ^ (β - 1)) := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hq.le
    _ = _ := by rw [hqpow]; ring

private theorem scale_tail_le {q r α : ℝ} (hq : 0 < q) (hqr : q ≤ r) (hα : α < 1) :
    q * (r ^ (α - 1) / (1 - α)) ≤ q ^ α / (1 - α) := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by linarith)
  calc
    _ ≤ q * q ^ (α - 1) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hq hqr (sub_nonpos.mpr hα.le)) hq.le
    _ = _ := by conv_rhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hq, Real.rpow_one]

/-- Hölder estimate for the canceled Newtonian Hessian integral at radius four. -/
theorem hessianResidual_holder {F : E → ℝ} (hF : Continuous F) {α L : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hL : 0 ≤ L)
    (hHold : ∀ x z, ‖F z - F x‖ ≤ L * dist z x ^ α) (x y : E) :
    ‖hessianResidual F x - hessianResidual F y‖ ≤
      (64 / α + 12 / (1 - α) + 12) * ((Module.finrank ℝ E : ℝ))^2 * L * dist x y ^ α := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, norm_zero, dist_self, Real.zero_rpow hα.ne', mul_zero, le_refl]
  let q := dist x y
  let r := 4 * ((Module.finrank ℝ E : ℝ)) * q
  let A := ((Module.finrank ℝ E : ℝ))^2 * L * q ^ α
  have hd : 1 ≤ ((Module.finrank ℝ E : ℝ)) := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hd' : 0 < ((Module.finrank ℝ E : ℝ)) := zero_lt_one.trans_le hd
  have hDsq : ((Module.finrank ℝ E : ℝ)) ≤ ((Module.finrank ℝ E : ℝ))^2 := by nlinarith
  have hDplus : ((Module.finrank ℝ E : ℝ)) + 1 ≤ 2 * ((Module.finrank ℝ E : ℝ)) := by linarith
  have hDplus2 : ((Module.finrank ℝ E : ℝ)) + 1 ≤ 2 * ((Module.finrank ℝ E : ℝ))^2 := by linarith
  have hDtail : 2 * ((Module.finrank ℝ E : ℝ)) * (((Module.finrank ℝ E : ℝ)) + 5) ≤ 12 * ((Module.finrank ℝ E : ℝ))^2 := by nlinarith
  have hq : 0 < q := dist_pos.mpr hxy
  have hr : 0 < r := by dsimp [r]; positivity
  have hqr : q ≤ r := by dsimp [r]; nlinarith [mul_nonneg (sub_nonneg.mpr hd) hq.le]
  have hqa : 0 ≤ q ^ α := Real.rpow_nonneg hq.le _
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hrpow : r ^ α ≤ 4 * ((Module.finrank ℝ E : ℝ)) * q ^ α := scale_power_le hd hq.le hα₁.le
  have hAbsorbSmall : (16 / α + 12 / (1 - α) + 12) * A ≤
      (64 / α + 12 / (1 - α) + 12) * A := by
    apply mul_le_mul_of_nonneg_right _ hA
    linarith [div_le_div_of_nonneg_right (by norm_num : (16 : ℝ) ≤ 64) hα.le]
  change _ ≤ (64 / α + 12 / (1 - α) + 12) * ((Module.finrank ℝ E : ℝ))^2 * L * q ^ α
  rw [show (64 / α + 12 / (1 - α) + 12) * ((Module.finrank ℝ E : ℝ))^2 * L * q ^ α =
    (64 / α + 12 / (1 - α) + 12) * A by dsimp [A]; ring]
  by_cases hcut : r < 1
  · have hsep : r + q < 4 - q := by linarith
    have hrR : r ≤ 4 - q := by linarith
    have hShellNonneg (γ : ℝ) : 0 ≤ q * (r ^ γ + (4 - q) ^ γ) :=
      mul_nonneg hq.le (add_nonneg (Real.rpow_nonneg hr.le γ) (Real.rpow_nonneg (hr.le.trans hrR) γ))
    have hShell := scale_shell_le hq hqr hrR hα₁.le
    have hShellZero : q * (r ^ (-1 : ℝ) + (4 - q) ^ (-1 : ℝ)) ≤ 2 := by
      simpa only [zero_sub, Real.rpow_zero, mul_one] using
        scale_shell_le (β := 0) hq hqr hrR zero_le_one
    have hTail := scale_tail_le hq hqr hα₁
    have hnear : 2 * ((((Module.finrank ℝ E : ℝ)) + 1) * L * (r ^ α / α)) ≤ (16 / α) * A := by
      calc
        _ ≤ 2 * ((2 * ((Module.finrank ℝ E : ℝ))) * L * ((4 * ((Module.finrank ℝ E : ℝ)) * q ^ α) / α)) := by gcongr
        _ = _ := by dsimp [A]; ring
    have hshell : 2 * ((((Module.finrank ℝ E : ℝ)) + 1) * L * (q * (r ^ (α - 1) + (4 - q) ^ (α - 1)))) ≤ 8 * A := by
      calc
        _ ≤ 2 * ((2 * ((Module.finrank ℝ E : ℝ))^2) * L * (2 * q ^ α)) := by
          gcongr
          exact hShellNonneg _
        _ = _ := by dsimp [A]; ring
    have htail : (2 * ((Module.finrank ℝ E : ℝ)) * (((Module.finrank ℝ E : ℝ)) + 5) * L * q) * (r ^ (α - 1) / (1 - α)) ≤
        (12 / (1 - α)) * A := by
      rw [mul_assoc]
      calc
        _ ≤ (12 * ((Module.finrank ℝ E : ℝ))^2 * L) * (q ^ α / (1 - α)) := by gcongr
        _ = _ := by dsimp [A]; ring
    have hmass : (L * q ^ α) * ((((Module.finrank ℝ E : ℝ)) + 1) * (q * (r ^ (-1 : ℝ) + (4 - q) ^ (-1 : ℝ)))) ≤
        4 * A := by
      calc
        _ ≤ (L * q ^ α) * ((2 * ((Module.finrank ℝ E : ℝ))^2) * 2) := by
          gcongr
          exact hShellNonneg _
        _ = _ := by dsimp [A]; ring
    apply le_trans _ hAbsorbSmall
    refine (small_distance_decomposition hF hα hα₁ hL hHold hr hsep le_rfl).trans ?_
    exact (add_le_add (add_le_add hnear hshell) (add_le_add htail hmass)).trans_eq (by ring)
  · have hrone : 1 ≤ r := le_of_not_gt hcut
    have hOne : 1 ≤ 4 * ((Module.finrank ℝ E : ℝ)) * q ^ α := (Real.one_le_rpow hrone hα.le).trans hrpow
    have hFour : (4 : ℝ) ^ α ≤ 4 := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hα₁.le
    have hNearX := near_bound hα hHold x (R := 4) (by norm_num)
    have hNearY := near_bound hα hHold y (R := 4) (by norm_num)
    rw [hessianResidual_eq_translate, hessianResidual_eq_translate]
    refine (norm_sub_le _ _).trans ((add_le_add hNearX hNearY).trans ?_)
    calc
      _ = 2 * ((((Module.finrank ℝ E : ℝ)) + 1) * L * ((4 : ℝ) ^ α / α)) := by ring
      _ ≤ 2 * ((2 * ((Module.finrank ℝ E : ℝ))) * L * (4 / α)) := by gcongr
      _ = (16 * ((Module.finrank ℝ E : ℝ)) * L / α) * 1 := by ring
      _ ≤ (16 * ((Module.finrank ℝ E : ℝ)) * L / α) * (4 * ((Module.finrank ℝ E : ℝ)) * q ^ α) := by gcongr
      _ = (64 / α) * A := by dsimp [A]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hA
        linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 12) (sub_nonneg.mpr hα₁.le)]

/-- Adding the local point-mass term preserves the same quadratic dimension bound. -/
theorem full_hessian_holder {F : E → ℝ} (hF : Continuous F) {α L : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hL : 0 ≤ L)
    (hHold : ∀ x z, ‖F z - F x‖ ≤ L * dist z x ^ α) (T : (E [×2]→L[ℝ] ℝ)) (hT : ‖T‖ ≤ 1)
    (x y : E) :
    ‖((F x / ((Module.finrank ℝ E : ℝ))) • T + hessianResidual F x) - ((F y / ((Module.finrank ℝ E : ℝ))) • T + hessianResidual F y)‖ ≤
      (64 / α + 12 / (1 - α) + 13) * ((Module.finrank ℝ E : ℝ))^2 * L * dist x y ^ α := by
  have hd : 1 ≤ ((Module.finrank ℝ E : ℝ)) := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hd' : 0 < ((Module.finrank ℝ E : ℝ)) := zero_lt_one.trans_le hd
  have hDsq : 1 ≤ ((Module.finrank ℝ E : ℝ))^2 := one_le_pow₀ hd
  have hLq : 0 ≤ L * dist x y ^ α := by positivity
  have hMass : ‖(F x / ((Module.finrank ℝ E : ℝ))) • T - (F y / ((Module.finrank ℝ E : ℝ))) • T‖ ≤ ((Module.finrank ℝ E : ℝ))^2 * L * dist x y ^ α := by
    rw [← sub_smul (F x / ((Module.finrank ℝ E : ℝ))) (F y / ((Module.finrank ℝ E : ℝ))) T, ← sub_div, norm_smul, norm_div, Real.norm_of_nonneg hd'.le,
      norm_sub_rev (F x) (F y)]
    calc
      _ ≤ ((L * dist x y ^ α) / ((Module.finrank ℝ E : ℝ))) * 1 :=
        mul_le_mul (div_le_div_of_nonneg_right (by simpa only [dist_comm y x] using hHold x y) hd'.le)
          hT (norm_nonneg _) (div_nonneg hLq hd'.le)
      _ ≤ (L * dist x y ^ α) * ((Module.finrank ℝ E : ℝ))^2 := by
        rw [mul_one]
        refine (div_le_self hLq hd).trans ?_
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hDsq hLq
      _ = _ := by ring
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add hMass
    (hessianResidual_holder hF hα hα₁ hL hHold x y)).trans_eq ?_)
  ring

end SchauderNewtonHolder

end

section

open InnerProductSpace Laplacian Metric Set
open OMA.S_mo_396616

namespace SchauderH1

/-- The Newtonian-potential estimate in the exact reduction of MO 396616. -/
theorem newtonian_potential : OMA.R_mo_396616_R1.H1 := by
  intro α hα hα₁
  let K : ℝ := 64 / α + 12 / (1 - α) + 13
  let C : ℝ := 2 * K + 20 / α + 13
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h20 : 0 ≤ 20 / α := by positivity
  have hC₁₂ : 12 ≤ C := by dsimp [C]; linarith
  have hC : 0 < C := lt_of_lt_of_le (by norm_num) hC₁₂
  have hCK : 2 * K ≤ C := by dsimp [C]; linarith
  have hC8 : 16 / α + 1 ≤ C := by
    have hFrac : 16 / α ≤ 20 / α := div_le_div_of_nonneg_right (by norm_num) hα.le
    dsimp [C]
    linarith
  refine ⟨C, hC, ?_⟩
  intro d hd f hf B
  let M := supNorm B f
  let H := holderSeminorm α B f
  let U := M + H
  let D := (d : ℝ)
  have hdata := SchauderNewtonOne.input_data_bounds hf hα₁
  change 0 ≤ M ∧ 0 ≤ H ∧ (∀ x ∈ B, ‖f x‖ ≤ M) ∧
    (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ‖f x - f y‖ ≤ H * dist x y ^ α) at hdata
  obtain ⟨hM, hH, hSup, hHold⟩ := hdata
  have hU : 0 ≤ U := add_nonneg hM hH
  by_cases h₁ : d = 1
  · subst d
    obtain ⟨v, A, hA, hA₁, hv, hΔ, hSupv, hHoldv⟩ :=
      SchauderNewtonOne.newtonian_one_dimensional hf hα hα₁
    have hscale : U ≤ C * (1 : ℝ)^2 * U := by
      rw [one_pow, mul_one]
      exact le_mul_of_one_le_left hU (le_trans (by norm_num) hC₁₂)
    refine ⟨v, A, hA, ?_, hv, fun x _ => hΔ x, hSupv, hHoldv⟩
    simpa only [Nat.cast_one] using hA₁.trans hscale
  have hd₂ : 2 ≤ d := by omega
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let _ : Nontrivial (Space d) := inferInstance
  have hfin : Module.finrank ℝ (Space d) = d := finrank_euclideanSpace_fin
  have hfin₂ : 2 ≤ Module.finrank ℝ (Space d) := by simpa only [hfin] using hd₂
  obtain ⟨F, hF, hCS, hsupp, hext, hFBound, hFHold⟩ :=
    SchauderNewtonExtension.exists_compact_holder_extension hf.continuous.continuousOn
      hH hα hα₁.le hSup hHold
  let L := M + 2 * H
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLU : L ≤ 2 * U := by dsimp [L, U]; linarith
  have hMU : M ≤ U := by dsimp [U]; linarith
  obtain ⟨v, hv, hΔ, hLow, hRep⟩ :=
    SchauderNewtonPotential.newton_potential_data hfin₂ hF hCS hsupp hα hM hL hFBound hFHold
  have hD : 1 ≤ D := by dsimp [D]; exact_mod_cast hd
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hDsq : 1 ≤ D^2 := one_le_pow₀ hD
  have hDadd : D + 1 ≤ 2 * D^2 := by nlinarith
  have hDU : 0 ≤ D^2 * U := by positivity
  have hDU' : U ≤ D^2 * U := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hDsq hU
  let A := C * D^2 * U
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA₁ : A ≤ C * (d : ℝ)^2 * (supNorm B f + holderSeminorm α B f) := le_rfl
  have hLow_bound : 12 * M ≤ A := by
    calc
      _ ≤ 12 * (D^2 * U) := mul_le_mul_of_nonneg_left (hMU.trans hDU') (by norm_num)
      _ ≤ C * (D^2 * U) := mul_le_mul_of_nonneg_right hC₁₂ hDU
      _ = _ := by dsimp [A]; ring
  have hFour : (4 : ℝ) ^ α ≤ 4 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hα₁.le
  have hHigh_bound (x : Space d) (hx : x ∈ B) : ‖iteratedFDeriv ℝ 2 v x‖ ≤ A := by
    rw [hRep hx]
    have hHigh := SchauderNewtonHessianAssembly.boundedRadiusHessian_norm_le
      hF hα hL (R := 4) (by norm_num) hFBound hFHold x
    rw [hfin] at hHigh
    change ‖SchauderNewtonHessianAssembly.boundedRadiusHessian 4 F x‖ ≤
      L * (D + 1) * ((4 : ℝ)^α / α) + M / D at hHigh
    refine hHigh.trans ?_
    calc
      _ ≤ (2 * U) * (2 * D^2) * (4 / α) + D^2 * U := by
        have hm : M / D ≤ D^2 * U := (div_le_self hM hD).trans (hMU.trans hDU')
        gcongr
      _ = (16 / α + 1) * (D^2 * U) := by ring
      _ ≤ C * (D^2 * U) := mul_le_mul_of_nonneg_right hC8 hDU
      _ = _ := by dsimp [A]; ring
  have hEq (x : Space d) : SchauderNewtonHessianAssembly.boundedRadiusHessian 4 F x =
      (F x / (Module.finrank ℝ (Space d) : ℝ)) • SchauderNewtonHessianAssembly.metricHessian +
        SchauderNewtonHolder.hessianResidual F x := by
    unfold SchauderNewtonHessianAssembly.boundedRadiusHessian SchauderNewtonHolder.hessianResidual
    exact add_comm _ _
  refine ⟨v, A, hA, hA₁, hv, ?_, ?_, ?_⟩
  · intro x hx
    exact (hΔ x).trans (hext (ball_subset_closedBall hx))
  · intro x hx
    obtain ⟨hx₀, hx₁⟩ := hLow x hx
    exact ⟨hx₀.trans hLow_bound, hx₁.trans (by linarith), hHigh_bound x hx⟩
  · intro x hx y hy _
    rw [hRep hx, hRep hy, hEq, hEq]
    have hh := SchauderNewtonHolder.full_hessian_holder hF hα hα₁ hL
      (fun u z => hFHold z u) SchauderNewtonHessianAssembly.metricHessian
      SchauderNewtonHessianAssembly.metricHessian_norm_le x y
    rw [hfin] at hh
    rw [hfin]
    refine hh.trans ?_
    have hKL : K * D^2 * L ≤ A := by
      calc
        _ ≤ K * D^2 * (2 * U) := mul_le_mul_of_nonneg_left hLU (by positivity)
        _ = (2 * K) * (D^2 * U) := by ring
        _ ≤ C * (D^2 * U) := mul_le_mul_of_nonneg_right hCK hDU
        _ = _ := by dsimp [A]; ring
    exact mul_le_mul_of_nonneg_right hKL (Real.rpow_nonneg dist_nonneg _)

end SchauderH1

end

theorem OMA.solution : type_of% @OMA.S_mo_396616.main :=
  OMA.R_mo_396616_R1.main SchauderH1.newtonian_potential
    SchauderH2.harmonic_correction
