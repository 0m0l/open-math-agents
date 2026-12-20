import OMAStatements.S_mo_115689

open OMA.S_mo_115689
open Set

namespace OMA.P_mo_115689

lemma chart_lift (h : FiberCoordinate) (x p : ℝ) :
    planeChart h (↑x, p) = Complex.exp (-(h.coord p : ℂ) + (x : ℂ) * Complex.I) := by
  simp [planeChart, Complex.exp_add, Circle.coe_exp, Complex.ofReal_exp]

lemma norm_chart (h : FiberCoordinate) (q : Tube) :
    ‖planeChart h q‖ = Real.exp (-h.coord q.2) := by
  rw [planeChart, norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
    Real.norm_of_nonneg (Real.exp_pos _).le]

lemma chart_injective (h : FiberCoordinate) : Function.Injective (planeChart h) := by
  rintro ⟨x, p⟩ ⟨y, q⟩ he
  have hn := congrArg norm he
  simp only [norm_chart] at hn
  have hp : p = q := h.injective (neg_injective (Real.exp_injective hn))
  subst q
  have hx : (x.toCircle : ℂ) = (y.toCircle : ℂ) := mul_left_cancel₀
    (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) he
  exact Prod.ext (by simpa using congrArg (fun z : ℂ => (z.arg : Base)) hx) rfl

lemma chart_range (h : FiberCoordinate) :
    range (planeChart h) = Complex.exp '' {z : ℂ | -z.re ∈ range h.coord} := by
  ext w
  constructor
  · rintro ⟨⟨x, p⟩, rfl⟩
    induction x using Real.Angle.induction_on with
    | h x =>
      refine ⟨-(h.coord p : ℂ) + (x : ℂ) * Complex.I, ?_, (chart_lift h x p).symm⟩
      simp
  · rintro ⟨z, hz, rfl⟩
    change -z.re ∈ range h.coord at hz
    obtain ⟨p, hp⟩ := hz
    refine ⟨(↑z.im, p), ?_⟩
    rw [chart_lift, hp]
    congr 1
    apply Complex.ext <;> simp

lemma chart_open (h : FiberCoordinate) : IsOpen (range (planeChart h)) := by
  rw [chart_range]
  exact Complex.isOpenMap_exp _ (h.openRange.preimage Complex.continuous_re.neg)

lemma kahler (h : FiberCoordinate) (hn : deriv h.coord 0 = 1) : KahlerCylinder h := by
  refine ⟨chart_injective h, chart_open h, ?_, ?_, ?_, ?_⟩
  · rintro p ⟨x, y⟩
    have ha := (h.deriv_pos p).ne'
    apply Prod.ext <;> dsimp [OMA.S_mo_115689.rotation] <;> field_simp <;> ring
  · intro p u v
    simp only [symplecticForm, OMA.S_mo_115689.rotation, metric]
    ring
  · rintro p ⟨x, y⟩ hu
    have ha := h.deriv_pos p
    change 0 < x * x / deriv h.coord p + deriv h.coord p * y * y
    by_cases hx : x = 0
    · have hy : y ≠ 0 := fun hy => hu (by simp [hx, hy])
      have hpos := mul_pos ha (mul_self_pos.mpr hy)
      rw [mul_assoc]
      simpa [hx] using hpos
    · rw [mul_assoc]
      exact add_pos_of_pos_of_nonneg (div_pos (mul_self_pos.mpr hx) ha)
        (mul_nonneg ha.le (mul_self_nonneg y))
  · intro x y
    simp [symplecticForm, metric, hn]

lemma standard_adapted : IsAdapted standard := by
  intro c v
  have he : (fun z : ℂ => planeChart standard (↑(c + v * z.re), v * z.im)) =
      fun z : ℂ => Complex.exp (((c : ℂ) + (v : ℂ) * z) * Complex.I) := by
    funext z
    rw [chart_lift]
    congr 1
    apply Complex.ext <;>
      simp [standard, Complex.mul_re, Complex.mul_im]
  rw [he]
  fun_prop

noncomputable def compressed : FiberCoordinate where
  coord := Real.arctan
  smooth := Real.contDiff_arctan
  injective := Real.arctan_injective
  openRange := Real.range_arctan ▸ isOpen_Ioo
  deriv_pos p := by
    rw [Real.deriv_arctan]
    positivity

lemma exp_mem_standard (z : ℂ) : Complex.exp z ∈ range (planeChart standard) := by
  rw [chart_range]
  exact ⟨z, by simp [standard], rfl⟩

lemma compressed_bounded (z : ℂ) (hz : z ∈ range (planeChart compressed)) :
    ‖z‖ ≤ Real.exp (Real.pi / 2) := by
  obtain ⟨q, rfl⟩ := hz
  rw [norm_chart]
  apply Real.exp_le_exp.mpr
  change -Real.arctan q.2 ≤ Real.pi / 2
  linarith [Real.neg_pi_div_two_lt_arctan q.2]

lemma no_biholomorphism :
    ¬ Biholomorphic (range (planeChart standard)) (range (planeChart compressed)) := by
  rintro ⟨f, g, hmap, _, hleft, _, hf, _⟩
  have hdiff : Differentiable ℂ (f ∘ Complex.exp) :=
    differentiableOn_univ.mp
      (hf.comp Complex.differentiable_exp.differentiableOn (fun z _ => exp_mem_standard z))
  have hb : Bornology.IsBounded (range (f ∘ Complex.exp)) :=
    (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := Real.exp (Real.pi / 2))).subset (by
      rintro _ ⟨z, rfl⟩
      simpa [Function.comp_def, Metric.mem_closedBall, dist_zero_right] using
        compressed_bounded _ (hmap (exp_mem_standard z)))
  have hconst := hdiff.apply_eq_apply_of_bounded hb (0 : ℂ) 1
  have he : Complex.exp 0 = Complex.exp 1 :=
    hleft.injOn (exp_mem_standard 0) (exp_mem_standard 1) hconst
  have hn := congrArg norm he
  rw [Complex.norm_exp, Complex.norm_exp, Complex.zero_re, Complex.one_re] at hn
  exact zero_ne_one (Real.exp_injective hn)

end OMA.P_mo_115689

open OMA.P_mo_115689

theorem OMA.solution : type_of% @OMA.S_mo_115689.main := by
  letI : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  letI : CompactSpace Base := by
    change CompactSpace (AddCircle (2 * Real.pi))
    infer_instance
  have hcontinuous : Continuous zeroSection := continuous_id.prodMk continuous_const
  refine ⟨isEmbedding_graph continuous_const, isCompact_range hcontinuous,
    kahler standard (by simp [standard]), standard_adapted, compressed, ?_,
    no_biholomorphism⟩
  apply kahler
  simp [compressed, Real.deriv_arctan]
