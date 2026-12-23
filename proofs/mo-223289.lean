import OMAStatements.S_mo_223289

open MeasureTheory Real Set
open scoped ENNReal Topology

namespace OMA.P_mo_223289

open OMA.S_mo_223289

lemma Ioo_ae_union (a c b : ℝ) (hac : a < c) (hcb : c < b) :
    Ioo a b =ᵐ[volume] (Ioo a c ∪ Ioo c b : Set ℝ) := by
  have hsub : Ioo a b \ {c} = Ioo a c ∪ Ioo c b := by
    ext x; simp only [mem_sdiff, mem_Ioo, mem_singleton_iff, mem_union]
    refine ⟨fun ⟨⟨h1, h2⟩, hne⟩ => ?_, fun h => ?_⟩
    · rcases lt_trichotomy x c with h | rfl | h
      · exact Or.inl ⟨h1, h⟩
      · exact absurd rfl hne
      · exact Or.inr ⟨h, h2⟩
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨⟨h1, h2.trans hcb⟩, h2.ne⟩
      · exact ⟨⟨hac.trans h1, h2⟩, h1.ne'⟩
  rw [ae_eq_set, ← hsub]; constructor
  · exact measure_mono_null (fun x hx => by simp only [mem_sdiff, mem_singleton_iff] at hx ⊢; by_contra hne; exact hx.2 ⟨hx.1, hne⟩) (measure_singleton c)
  · simp

lemma lintegral_Ioc_add_eq (f : ℝ → ℝ≥0∞) (a b c : ℝ) :
    (∫⁻ x in Ioc a b, f (x + c)) = ∫⁻ y in Ioc (a + c) (b + c), f y := by
  have hp : (fun x => x + c) ⁻¹' Ioc (a + c) (b + c) = Ioc a b := by
    ext x; simp only [mem_preimage, mem_Ioc]; exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩
  rw [← hp]
  exact (measurePreserving_add_right volume c).setLIntegral_comp_preimage_emb (measurableEmbedding_addRight c) f (Ioc (a + c) (b + c))

lemma lintegral_Ioc_periodic_add (f : ℝ → ℝ≥0∞)
    (hf : Function.Periodic f (2 * π)) (c : ℝ) :
    (∫⁻ x in Ioc 0 (2 * π), f (x + c)) = ∫⁻ x in Ioc 0 (2 * π), f x := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  have hrel : ∀ a b : ℝ, QuotientAddGroup.leftRel (AddSubgroup.zmultiples (2 * π)) a b → f a = f b := by
    intro a b hab
    rw [QuotientAddGroup.leftRel_apply] at hab
    rcases AddSubgroup.mem_zmultiples_iff.mp hab with ⟨k, hk⟩
    rw [show b = a + k • (2 * π) by rw [hk]; abel]
    exact (hf.zsmul k a).symm
  let g : AddCircle (2 * π) → ℝ≥0∞ := Quotient.lift f hrel
  rw [lintegral_Ioc_add_eq f 0 (2 * π) c, zero_add, add_comm (2 * π) c]
  have hg : ∀ x : ℝ, g (x : AddCircle (2 * π)) = f x := fun _ => rfl
  simp_rw [← hg]
  rw [AddCircle.lintegral_preimage (2 * π) c g, ← AddCircle.lintegral_preimage (2 * π) 0 g, zero_add]

lemma lintegral_sin_symm_beta (F : ℝ → ℝ≥0∞) :
    (∫⁻ β in Ioc 0 (2 * π), F (Real.sin β)) = 2 * ∫⁻ β in Ioo (-(π / 2)) (π / 2), F (Real.sin β) := by
  have hp : Function.Periodic (fun β => F (Real.sin β)) (2 * π) := fun β => by simp [Real.sin_add_two_pi]
  have h1 := lintegral_Ioc_periodic_add (fun β => F (Real.sin β)) hp (-(π / 2))
  rw [lintegral_Ioc_add_eq (fun β => F (Real.sin β)) 0 (2 * π) (-(π / 2)), zero_add, show 2 * π + -(π / 2) = 3 * π / 2 by ring] at h1
  rw [← h1, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Measure.restrict_congr_set (Ioo_ae_union (-(π / 2)) (π / 2) (3 * π / 2) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])),
    lintegral_union measurableSet_Ioo (by rw [disjoint_iff_inter_eq_empty]; ext x; simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false]; rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith)]
  have hsym : (∫⁻ β in Ioo (π / 2) (3 * π / 2), F (Real.sin β)) = ∫⁻ β in Ioo (-(π / 2)) (π / 2), F (Real.sin β) := by
    have himg : (fun β => π - β) '' Ioo (-(π / 2)) (π / 2) = Ioo (π / 2) (3 * π / 2) := by
      ext y; simp only [mem_image, mem_Ioo]
      exact ⟨by rintro ⟨β, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith,
        by rintro ⟨h1, h2⟩; exact ⟨π - y, ⟨by linarith, by linarith⟩, by ring⟩⟩
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (f' := fun _ => -1)
      (fun x _ => HasDerivAt.hasDerivWithinAt (by convert (hasDerivAt_const x π).sub (hasDerivAt_id x) using 1 <;> first | (funext _; rfl) | ring)) (fun x _ y _ h => by linarith)]
    congr 1; ext β; simp [Real.sin_pi_sub]
  rw [hsym, two_mul]

lemma lintegral_sin_half_symm (F : ℝ → ℝ≥0∞) :
    (∫⁻ ψ in Ioc 0 (2 * π), F (Real.sin (ψ / 2))) = 4 * ∫⁻ α in Ioo 0 (π / 2), F (Real.sin α) := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have himg1 : (fun α : ℝ => 2 * α) '' Ioo 0 π = Ioo 0 (2 * π) := by
    ext y; simp only [mem_image, mem_Ioo]
    exact ⟨by rintro ⟨α, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith,
      by rintro ⟨h1, h2⟩; exact ⟨y / 2, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rw [← himg1, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (f' := fun _ => 2)
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).hasDerivWithinAt) (fun x _ y _ h => by linarith)]
  have h2 : (∫⁻ α in Ioo 0 π, ENNReal.ofReal |(2 : ℝ)| * F (Real.sin ((2 * α) / 2))) =
      2 * ∫⁻ α in Ioo 0 π, F (Real.sin α) := by
    rw [← lintegral_const_mul' 2 _ (by simp)]; congr 1; ext α; simp
  rw [h2, Measure.restrict_congr_set (Ioo_ae_union 0 (π / 2) π (by positivity) (by linarith [Real.pi_pos])),
    lintegral_union measurableSet_Ioo (by rw [disjoint_iff_inter_eq_empty]; ext x; simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false]; rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith)]
  have hsym : (∫⁻ α in Ioo (π / 2) π, F (Real.sin α)) = ∫⁻ α in Ioo 0 (π / 2), F (Real.sin α) := by
    have himg2 : (fun α => π - α) '' Ioo 0 (π / 2) = Ioo (π / 2) π := by
      ext y; simp only [mem_image, mem_Ioo]
      exact ⟨by rintro ⟨α, ⟨h1, h2⟩, rfl⟩; constructor <;> linarith,
        by rintro ⟨h1, h2⟩; exact ⟨π - y, ⟨by linarith, by linarith⟩, by ring⟩⟩
    rw [← himg2, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo (f' := fun _ => -1)
      (fun x _ => HasDerivAt.hasDerivWithinAt (by convert (hasDerivAt_const x π).sub (hasDerivAt_id x) using 1 <;> first | (funext _; rfl) | ring)) (fun x _ y _ h => by linarith)]
    congr 1; ext α; simp [Real.sin_pi_sub]
  rw [hsym, ← two_mul, ← mul_assoc]; norm_num

lemma dist_reduction (a b : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (s : Set ℝ) (hs : MeasurableSet s) :
    (circleUniformMeasure.prod circleUniformMeasure)
        {p : ℝ × ℝ |
          dist (a + WithLp.toLp 2 ![r * Real.cos p.1, r * Real.sin p.1])
               (b + WithLp.toLp 2 ![r * Real.cos p.2, r * Real.sin p.2]) ∈ s} =
      (ENNReal.ofReal (π ^ 2))⁻¹ * (2 * ∫⁻ α in Ioo 0 (π / 2),
        ∫⁻ β in Ioo (-(π / 2)) (π / 2),
          s.indicator 1 (Real.sqrt ((dist a b) ^ 2 + 4 * r ^ 2 * (Real.sin α) ^ 2 +
            4 * dist a b * r * Real.sin α * Real.sin β))) := by
  let L := dist a b
  let z₀ : ℂ := Complex.orthonormalBasisOneI.repr.symm (b - a)
  have hz₀_norm : ‖z₀‖ = L := by rw [LinearIsometryEquiv.norm_map, ← dist_eq_norm, dist_comm]
  let γ := Complex.arg z₀
  let X_rot : ℝ → ℝ → ℝ := fun θ φ => ‖(r : ℂ) * Complex.exp (θ * Complex.I) - r * Complex.exp (φ * Complex.I) - L‖
  have hpt : ∀ t : ℝ, WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t] =
      Complex.orthonormalBasisOneI.repr (r * Complex.exp (t * Complex.I)) := by
    intro t; ext i; fin_cases i <;> simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hdist_eq : ∀ θ φ : ℝ,
      dist (a + WithLp.toLp 2 ![r * Real.cos (θ + γ), r * Real.sin (θ + γ)])
           (b + WithLp.toLp 2 ![r * Real.cos (φ + γ), r * Real.sin (φ + γ)]) = X_rot θ φ := by
    intro θ φ; rw [hpt, hpt, dist_eq_norm]
    let u := Complex.exp (↑(θ + γ) * Complex.I)
    let v := Complex.exp (↑(φ + γ) * Complex.I)
    have hsub : b - a = Complex.orthonormalBasisOneI.repr z₀ := (Complex.orthonormalBasisOneI.repr.apply_symm_apply (b - a)).symm
    have hz₀_eq : z₀ = (L : ℂ) * Complex.exp (γ * Complex.I) := by rw [← hz₀_norm]; exact (Complex.norm_mul_exp_arg_mul_I z₀).symm
    have hdiff : (a + Complex.orthonormalBasisOneI.repr (r * u)) - (b + Complex.orthonormalBasisOneI.repr (r * v)) =
        Complex.orthonormalBasisOneI.repr (Complex.exp (γ * Complex.I) *
          ((r : ℂ) * Complex.exp (θ * Complex.I) - r * Complex.exp (φ * Complex.I) - L)) := by
      rw [show (a + Complex.orthonormalBasisOneI.repr (r * u)) - (b + Complex.orthonormalBasisOneI.repr (r * v)) =
          (Complex.orthonormalBasisOneI.repr (r * u) - Complex.orthonormalBasisOneI.repr (r * v)) - (b - a) by abel,
        hsub, hz₀_eq, ← map_sub, ← map_sub]
      congr 1; simp only [u, v, Complex.ofReal_add, add_mul, Complex.exp_add]; ring
    rw [hdiff, LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let E := {p : ℝ × ℝ |
    dist (a + WithLp.toLp 2 ![r * Real.cos p.1, r * Real.sin p.1])
         (b + WithLp.toLp 2 ![r * Real.cos p.2, r * Real.sin p.2]) ∈ s}
  have hEm : MeasurableSet E := by
    refine measurableSet_preimage (Continuous.measurable ?_) hs
    have hc : Continuous (fun t : ℝ => WithLp.toLp 2 ![r * Real.cos t, r * Real.sin t]) := by
      simp_rw [hpt]; exact Complex.orthonormalBasisOneI.repr.continuous.comp (by continuity)
    exact Continuous.dist (continuous_const.add (hc.comp continuous_fst)) (continuous_const.add (hc.comp continuous_snd))
  have hpi : 0 < 2 * π := by linarith [Real.pi_pos]
  rw [circleUniformMeasure, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← ENNReal.mul_inv (Or.inl (by simp [Real.pi_pos])) (Or.inl ENNReal.ofReal_ne_top),
    ← ENNReal.ofReal_mul hpi.le, ← sq, Measure.prod_apply hEm]
  have hinner : ∀ θ : ℝ, (volume.restrict (Ioc 0 (2 * π))) (Prod.mk θ ⁻¹' E) =
      ∫⁻ φ in Ioc 0 (2 * π), s.indicator 1
        (dist (a + WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])
              (b + WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ])) := fun θ => by
    have hEmθ : MeasurableSet (Prod.mk θ ⁻¹' E) := measurableSet_preimage (measurable_const.prodMk measurable_id) hEm
    rw [← lintegral_indicator_one hEmθ]
    exact lintegral_congr fun φ => by by_cases h : dist (a + WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]) (b + WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ]) ∈ s <;> simp [E, h]
  simp_rw [hinner]
  have hshift1 : (∫⁻ θ in Ioc 0 (2 * π), ∫⁻ φ in Ioc 0 (2 * π),
      s.indicator 1 (dist (a + WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])
                          (b + WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ]))) =
      ∫⁻ θ in Ioc 0 (2 * π), ∫⁻ φ in Ioc 0 (2 * π), s.indicator 1 (X_rot θ φ) := by
    have hp1 : Function.Periodic (fun θ => ∫⁻ φ in Ioc 0 (2 * π),
        s.indicator 1 (dist (a + WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])
                            (b + WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ]))) (2 * π) :=
      fun θ => by simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [← lintegral_Ioc_periodic_add _ hp1 γ]
    congr 1; ext θ
    have hp2 : Function.Periodic (fun φ =>
        s.indicator (1 : ℝ → ℝ≥0∞) (dist (a + WithLp.toLp 2 ![r * Real.cos (θ + γ), r * Real.sin (θ + γ)])
                            (b + WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ]))) (2 * π) :=
      fun φ => by dsimp only; rw [Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [← lintegral_Ioc_periodic_add _ hp2 γ]
    congr 1; ext φ; rw [hdist_eq]
  rw [hshift1]
  have hshift2 : (∫⁻ θ in Ioc 0 (2 * π), ∫⁻ φ in Ioc 0 (2 * π), s.indicator 1 (X_rot θ φ)) =
      ∫⁻ ψ in Ioc 0 (2 * π), ∫⁻ β in Ioc 0 (2 * π),
        s.indicator 1 (Real.sqrt (L ^ 2 + 4 * r ^ 2 * (Real.sin (ψ / 2)) ^ 2 +
          4 * L * r * Real.sin (ψ / 2) * Real.sin β)) := by
    have hexp : ∀ t : ℝ, Complex.exp (↑(t + 2 * π) * Complex.I) = Complex.exp (↑t * Complex.I) := fun t => by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.exp_two_pi_mul_I, mul_one]
    have hφ : ∀ θ : ℝ, (∫⁻ φ in Ioc 0 (2 * π), s.indicator 1 (X_rot θ φ)) =
        ∫⁻ ψ in Ioc 0 (2 * π), s.indicator 1 (X_rot θ (ψ + θ)) := fun θ => by
      have hp : Function.Periodic (fun φ => s.indicator (1 : ℝ → ℝ≥0∞) (X_rot θ φ)) (2 * π) := fun φ => by
        change s.indicator 1 (X_rot θ (φ + 2 * π)) = s.indicator 1 (X_rot θ φ)
        dsimp only [X_rot]; rw [hexp]
      exact (lintegral_Ioc_periodic_add (fun φ => s.indicator 1 (X_rot θ φ)) hp θ).symm
    simp_rw [hφ]; rw [lintegral_lintegral_swap]
    · congr 1; ext ψ
      have hpβ : Function.Periodic (fun θ => s.indicator (1 : ℝ → ℝ≥0∞) (X_rot θ (ψ + θ))) (2 * π) := fun θ => by
        dsimp only [X_rot]; rw [hexp, ← add_assoc, hexp]
      rw [← lintegral_Ioc_periodic_add _ hpβ (-ψ / 2 + π)]
      congr 1; ext β
      have hnorm : X_rot (β + (-ψ / 2 + π)) (ψ + (β + (-ψ / 2 + π))) =
          Real.sqrt (L ^ 2 + 4 * r ^ 2 * (Real.sin (ψ / 2)) ^ 2 +
            4 * L * r * Real.sin (ψ / 2) * Real.sin β) := by
        simp only [X_rot, Complex.norm_eq_sqrt_sq_add_sq]; congr 1
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, zero_mul, sub_zero, add_zero]
        rw [show β + (-ψ / 2 + π) = (β + π) - ψ / 2 by ring,
          show ψ + (β + π - ψ / 2) = (β + π) + ψ / 2 by ring]
        simp only [Real.cos_sub, Real.cos_add, Real.sin_sub, Real.sin_add, Real.sin_pi, Real.cos_pi]
        linear_combination (4 * r ^ 2 * (Real.sin (ψ / 2)) ^ 2) * (Real.sin_sq_add_cos_sq β)
      rw [hnorm]
    · exact ((Measurable.indicator measurable_const hs).comp (Continuous.measurable (by continuity))).aemeasurable
  rw [hshift2]
  have hβ : ∀ ψ : ℝ, (∫⁻ β in Ioc 0 (2 * π),
        s.indicator 1 (Real.sqrt (L ^ 2 + 4 * r ^ 2 * (Real.sin (ψ / 2)) ^ 2 +
          4 * L * r * Real.sin (ψ / 2) * Real.sin β))) =
      2 * ∫⁻ β in Ioo (-(π / 2)) (π / 2),
        s.indicator 1 (Real.sqrt (L ^ 2 + 4 * r ^ 2 * (Real.sin (ψ / 2)) ^ 2 +
          4 * L * r * Real.sin (ψ / 2) * Real.sin β)) := fun ψ =>
    lintegral_sin_symm_beta (fun u => s.indicator 1
      (Real.sqrt (L ^ 2 + 4 * r ^ 2 * (Real.sin (ψ / 2)) ^ 2 + 4 * L * r * Real.sin (ψ / 2) * u)))
  simp_rw [hβ, lintegral_const_mul' 2 _ (by simp)]
  have hhalf := lintegral_sin_half_symm (fun u => ∫⁻ β in Ioo (-(π / 2)) (π / 2),
    s.indicator 1 (Real.sqrt (L ^ 2 + 4 * r ^ 2 * u ^ 2 + 4 * L * r * u * Real.sin β)))
  rw [hhalf, ← mul_assoc (ENNReal.ofReal ((2 * π) ^ 2))⁻¹ 2 _,
    ← mul_assoc ((ENNReal.ofReal ((2 * π) ^ 2))⁻¹ * 2) 4 _,
    mul_assoc (ENNReal.ofReal ((2 * π) ^ 2))⁻¹ 2 4,
    show (2 : ℝ≥0∞) * 4 = ENNReal.ofReal 4 * 2 by norm_num,
    ← mul_assoc (ENNReal.ofReal ((2 * π) ^ 2))⁻¹ (ENNReal.ofReal 4) 2,
    mul_assoc ((ENNReal.ofReal ((2 * π) ^ 2))⁻¹ * ENNReal.ofReal 4) 2 _]
  congr 1
  rw [show (2 * π) ^ 2 = 4 * π ^ 2 by ring, ENNReal.ofReal_mul (by norm_num),
    ENNReal.mul_inv (Or.inl (by simp)) (Or.inl ENNReal.ofReal_ne_top),
    mul_right_comm (ENNReal.ofReal 4)⁻¹ (ENNReal.ofReal (π ^ 2))⁻¹ (ENNReal.ofReal 4),
    ENNReal.inv_mul_cancel (by simp) ENNReal.ofReal_ne_top, one_mul]

lemma inner_beta_subst (L R B : ℝ) (hL : 0 < L) (hR : 0 < R) (hRB : R ≤ B) (s : Set ℝ) :
    (∫⁻ β in Ioo (-(π / 2)) (π / 2), s.indicator 1 (Real.sqrt (L ^ 2 + R ^ 2 + 2 * L * R * Real.sin β))) =
      ∫⁻ x in Ioo 0 (L + B), s.indicator 1 x * (if |x - L| < R ∧ R < x + L then
        ENNReal.ofReal (2 * x / Real.sqrt (((x + L) ^ 2 - R ^ 2) * (R ^ 2 - (x - L) ^ 2))) else 0) := by
  let Φ : ℝ → ℝ := fun β => Real.sqrt (L ^ 2 + R ^ 2 + 2 * L * R * Real.sin β)
  have hpi : 0 ≤ π / 2 := by linarith [Real.pi_pos]
  have hsin_gt : ∀ β ∈ Ioo (-(π / 2)) (π / 2), -1 < Real.sin β := fun β hβ => by
    rw [← show Real.sin (-(π / 2)) = -1 by simp]
    exact Real.strictMonoOn_sin (by constructor <;> linarith) (by constructor <;> linarith [hβ.1, hβ.2]) hβ.1
  have hsin_lt : ∀ β ∈ Ioo (-(π / 2)) (π / 2), Real.sin β < 1 := fun β hβ => by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin (by constructor <;> linarith [hβ.1, hβ.2]) (by constructor <;> linarith) hβ.2
  have hpos_rad : ∀ β ∈ Ioo (-(π / 2)) (π / 2), 0 < L ^ 2 + R ^ 2 + 2 * L * R * Real.sin β := fun β hβ => by
    have := mul_lt_mul_of_pos_left (hsin_gt β hβ) (mul_pos (mul_pos zero_lt_two hL) hR); nlinarith [sq_nonneg (L - R)]
  have hderiv : ∀ β ∈ Ioo (-(π / 2)) (π / 2),
      HasDerivWithinAt Φ (L * R * Real.cos β / Φ β) (Ioo (-(π / 2)) (π / 2)) β := fun β hβ => by
    have hd : HasDerivAt (fun t => L ^ 2 + R ^ 2 + 2 * L * R * Real.sin t) (2 * L * R * Real.cos β) β := by
      simpa using ((hasDerivAt_sin β).const_mul (2 * L * R)).const_add (L ^ 2 + R ^ 2)
    exact ((hd.sqrt (ne_of_gt (hpos_rad β hβ))).congr_deriv (by
      dsimp only [Φ]; field_simp [(Real.sqrt_pos.mpr (hpos_rad β hβ)).ne'])).hasDerivWithinAt
  have hmono : StrictMonoOn Φ (Ioo (-(π / 2)) (π / 2)) := fun x hx y hy hxy => by
    apply Real.sqrt_lt_sqrt (le_of_lt (hpos_rad x hx))
    have := mul_lt_mul_of_pos_left (Real.strictMonoOn_sin (by constructor <;> linarith [hx.1, hx.2])
      (by constructor <;> linarith [hy.1, hy.2]) hxy) (mul_pos (mul_pos zero_lt_two hL) hR)
    linarith
  have himg : Φ '' Ioo (-(π / 2)) (π / 2) = Ioo |L - R| (L + R) := by
    ext x; simp only [mem_image, mem_Ioo]; constructor
    · rintro ⟨β, hβ, rfl⟩
      have h1 := mul_lt_mul_of_pos_left (hsin_gt β hβ) (mul_pos (mul_pos zero_lt_two hL) hR)
      have h2 := mul_lt_mul_of_pos_left (hsin_lt β hβ) (mul_pos (mul_pos zero_lt_two hL) hR)
      exact ⟨by rw [← Real.sqrt_sq (abs_nonneg (L - R)), sq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith),
        by rw [← Real.sqrt_sq (by linarith : 0 ≤ L + R)]; exact Real.sqrt_lt_sqrt (le_of_lt (hpos_rad β hβ)) (by nlinarith)⟩
    · intro ⟨hx1, hx2⟩
      have hx_pos : 0 < x := lt_of_le_of_lt (abs_nonneg _) hx1
      let t := (x ^ 2 - L ^ 2 - R ^ 2) / (2 * L * R)
      have hsq_lo : (L - R) ^ 2 < x ^ 2 := by rw [← sq_abs (L - R)]; nlinarith [abs_nonneg (L - R)]
      have ht_lo : -1 < t := by rw [lt_div_iff₀ (by positivity)]; nlinarith
      have ht_hi : t < 1 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
      refine ⟨Real.arcsin t, ⟨Real.neg_pi_div_two_lt_arcsin.mpr ht_lo, Real.arcsin_lt_pi_div_two.mpr ht_hi⟩, ?_⟩
      simp only [Φ, Real.sin_arcsin ht_lo.le ht_hi.le]
      rw [show L ^ 2 + R ^ 2 + 2 * L * R * t = x ^ 2 by dsimp [t]; field_simp; ring, Real.sqrt_sq hx_pos.le]
  let g : ℝ → ℝ≥0∞ := fun x => s.indicator 1 x *
    ENNReal.ofReal (2 * x / Real.sqrt (((x + L) ^ 2 - R ^ 2) * (R ^ 2 - (x - L) ^ 2)))
  have hsub : (∫⁻ β in Ioo (-(π / 2)) (π / 2), s.indicator 1 (Φ β)) = ∫⁻ x in Φ '' Ioo (-(π / 2)) (π / 2), g x := by
    rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hmono.injOn g]
    refine setLIntegral_congr_fun measurableSet_Ioo fun β hβ => ?_
    have hcos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo hβ
    have hΦ : 0 < Φ β := Real.sqrt_pos.mpr (hpos_rad β hβ)
    have hsq : ((Φ β + L) ^ 2 - R ^ 2) * (R ^ 2 - (Φ β - L) ^ 2) = (2 * L * R * Real.cos β) ^ 2 := by
      rw [show ((Φ β + L) ^ 2 - R ^ 2) * (R ^ 2 - (Φ β - L) ^ 2) =
          -(Φ β ^ 2) ^ 2 + 2 * (L ^ 2 + R ^ 2) * Φ β ^ 2 - (L ^ 2 - R ^ 2) ^ 2 by ring,
        Real.sq_sqrt (le_of_lt (hpos_rad β hβ)),
        mul_pow, show (Real.cos β) ^ 2 = 1 - (Real.sin β) ^ 2 by linear_combination Real.sin_sq_add_cos_sq β]; ring
    have hmul : |L * R * Real.cos β / Φ β| *
        (2 * Φ β / Real.sqrt (((Φ β + L) ^ 2 - R ^ 2) * (R ^ 2 - (Φ β - L) ^ 2))) = 1 := by
      rw [abs_of_pos (by positivity), hsq, Real.sqrt_sq (by positivity)]; field_simp [hΦ.ne', hcos.ne', hL.ne', hR.ne']
    dsimp [g]; rw [← mul_assoc, mul_comm (ENNReal.ofReal _) (s.indicator 1 (Φ β)), mul_assoc,
      ← ENNReal.ofReal_mul (abs_nonneg _), hmul, ENNReal.ofReal_one, mul_one]
  rw [hsub, himg, ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  congr 1; ext x; simp only [indicator_apply, mem_Ioo]
  have hiff : (|L - R| < x ∧ x < L + R) ↔ ((|x - L| < R ∧ R < x + L) ∧ (0 < x ∧ x < L + B)) := by
    rw [abs_sub_lt_iff, abs_sub_lt_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨⟨by linarith, by linarith⟩, by linarith⟩, by linarith, by linarith⟩,
      fun ⟨⟨⟨h1, h2⟩, h3⟩, _, _⟩ => ⟨⟨by linarith, by linarith⟩, by linarith⟩⟩
  by_cases h : |L - R| < x ∧ x < L + R
  · have hr := hiff.mp h; rw [if_pos h, if_pos hr.2, if_pos hr.1]
  · rw [if_neg h]; by_cases hx0 : 0 < x ∧ x < L + B
    · rw [if_pos hx0, if_neg (fun hxR => h (hiff.mpr ⟨hxR, hx0⟩)), mul_zero]
    · rw [if_neg hx0]

lemma quartic_elliptic (u₁ u₂ u₃ : ℝ) (hu₁ : 0 < u₁) (hu₁₂ : u₁ < u₂) (hu₂₃ : u₂ < u₃) :
    (∫⁻ u in Ioo u₁ u₂, ENNReal.ofReal (1 / Real.sqrt (u * (u₃ - u) * (u₂ - u) * (u - u₁)))) =
      ENNReal.ofReal (2 / Real.sqrt (u₂ * (u₃ - u₁)) *
        completeEllipticK (Real.sqrt (u₃ * (u₂ - u₁) / (u₂ * (u₃ - u₁))))) := by
  let D : ℝ → ℝ := fun t => u₂ - (u₂ - u₁) * (Real.sin t) ^ 2
  let ψ : ℝ → ℝ := fun t => u₂ * u₁ / D t
  have hpi : 0 ≤ π / 2 := by linarith [Real.pi_pos]
  have hD_bounds : ∀ t ∈ Ioo 0 (π / 2), u₁ < D t ∧ D t < u₂ := fun t ht => by
    have hs0 : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have hs1 : Real.sin t < 1 := Real.sin_pi_div_two ▸ Real.strictMonoOn_sin (by constructor <;> linarith [ht.1, ht.2])
      (by constructor <;> linarith) ht.2
    have hsq : 0 < (Real.sin t) ^ 2 ∧ (Real.sin t) ^ 2 < 1 := ⟨sq_pos_of_pos hs0, by nlinarith⟩
    dsimp [D]; constructor <;> nlinarith
  have hderiv : ∀ t ∈ Ioo 0 (π / 2),
      HasDerivWithinAt ψ (2 * u₂ * u₁ * (u₂ - u₁) * Real.sin t * Real.cos t / (D t) ^ 2) (Ioo 0 (π / 2)) t := fun t ht => by
    have hDpos : 0 < D t := lt_trans hu₁ (hD_bounds t ht).1
    have h1 : HasDerivAt (fun x => Real.sin x ^ 2) (2 * Real.sin t * Real.cos t) t :=
      ((hasDerivAt_sin t).fun_pow 2).congr_deriv (by simp)
    have hDd : HasDerivAt D (-2 * (u₂ - u₁) * Real.sin t * Real.cos t) t :=
      ((hasDerivAt_const t u₂).fun_sub (h1.const_mul (u₂ - u₁))).congr_deriv (by ring)
    exact (((hasDerivAt_const t (u₂ * u₁)).fun_div hDd hDpos.ne').congr_deriv (by ring)).hasDerivWithinAt
  have hmono : StrictMonoOn ψ (Ioo 0 (π / 2)) := fun x hx y hy hxy => by
    have hDy := lt_trans hu₁ (hD_bounds y hy).1
    have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, Real.pi_pos])
    have hsin : Real.sin x < Real.sin y := Real.strictMonoOn_sin (by constructor <;> linarith [hx.1, hx.2, Real.pi_pos])
      (by constructor <;> linarith [hy.1, hy.2, Real.pi_pos]) hxy
    have hsq : (Real.sin x) ^ 2 < (Real.sin y) ^ 2 := by nlinarith
    exact div_lt_div_of_pos_left (mul_pos (lt_trans hu₁ hu₁₂) hu₁) hDy (by dsimp [D]; nlinarith)
  have himg : ψ '' Ioo 0 (π / 2) = Ioo u₁ u₂ := by
    ext u; simp only [mem_image, mem_Ioo]; constructor
    · rintro ⟨t, ht, rfl⟩
      have hDp : 0 < D t := lt_trans hu₁ (hD_bounds t ht).1
      exact ⟨(lt_div_iff₀ hDp).mpr (by have := (hD_bounds t ht).2; nlinarith),
        (div_lt_iff₀ hDp).mpr (by have := (hD_bounds t ht).1; nlinarith)⟩
    · intro ⟨hu1, hu2⟩
      have hup : 0 < u := lt_trans hu₁ hu1
      let w := u₂ * (u - u₁) / ((u₂ - u₁) * u)
      have hw0 : 0 < w := div_pos (mul_pos (lt_trans hu₁ hu₁₂) (by linarith)) (mul_pos (by linarith) hup)
      have hw1 : w < 1 := (div_lt_one (mul_pos (by linarith) hup)).mpr (by nlinarith)
      have hsw1 : Real.sqrt w < 1 := (Real.sqrt_lt hw0.le zero_le_one).mpr (by simpa using hw1)
      refine ⟨Real.arcsin (Real.sqrt w), ⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hw0),
        Real.arcsin_lt_pi_div_two.mpr hsw1⟩, ?_⟩
      have hsin2 : (Real.sin (Real.arcsin (Real.sqrt w))) ^ 2 = w := by
        rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg w]) hsw1.le, Real.sq_sqrt hw0.le]
      dsimp only [ψ, D]; rw [hsin2]
      have hDeq : u₂ - (u₂ - u₁) * w = u₂ * u₁ / u := by
        dsimp only [w]; field_simp [hup.ne', (show u₂ - u₁ ≠ 0 by linarith)]; ring
      rw [hDeq]; have hu₂ : 0 < u₂ := lt_trans hu₁ hu₁₂
      field_simp [hu₂.ne', hu₁.ne', hup.ne']
  let k := Real.sqrt (u₃ * (u₂ - u₁) / (u₂ * (u₃ - u₁)))
  have hk2 : k ^ 2 = u₃ * (u₂ - u₁) / (u₂ * (u₃ - u₁)) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith)))
  rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hmono.injOn]
  have hcongr : (∫⁻ t in Ioo 0 (π / 2),
      ENNReal.ofReal |2 * u₂ * u₁ * (u₂ - u₁) * Real.sin t * Real.cos t / (D t) ^ 2| *
        ENNReal.ofReal (1 / Real.sqrt (ψ t * (u₃ - ψ t) * (u₂ - ψ t) * (ψ t - u₁)))) =
      ENNReal.ofReal (2 / Real.sqrt (u₂ * (u₃ - u₁))) *
        ∫⁻ t in Ioo 0 (π / 2), ENNReal.ofReal ((Real.sqrt (1 - k ^ 2 * (Real.sin t) ^ 2))⁻¹) := by
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    have hDpos : 0 < D t := lt_trans hu₁ (hD_bounds t ht).1
    have hDne : u₂ - (u₂ - u₁) * (Real.sin t) ^ 2 ≠ 0 := hDpos.ne'
    have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
    have hc : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have h1mk : 0 < 1 - k ^ 2 * (Real.sin t) ^ 2 := by
      have hk_lt : k ^ 2 < 1 := (hk2 ▸ div_lt_one (mul_pos (by linarith) (by linarith))).mpr (by nlinarith)
      have hs1 : (Real.sin t) ^ 2 ≤ 1 := by nlinarith [Real.sin_le_one t]
      nlinarith [sq_nonneg k]
    have hcos2 : (Real.cos t) ^ 2 = 1 - (Real.sin t) ^ 2 := by linear_combination Real.sin_sq_add_cos_sq t
    have hf1 : u₂ - ψ t = u₂ * (u₂ - u₁) * (Real.cos t) ^ 2 / D t := by
      dsimp only [ψ, D]; rw [hcos2]; field_simp [hDne]; ring
    have hf2 : ψ t - u₁ = u₁ * (u₂ - u₁) * (Real.sin t) ^ 2 / D t := by
      dsimp only [ψ, D]; field_simp [hDne]; ring
    have hf3 : u₃ - ψ t = u₂ * (u₃ - u₁) * (1 - k ^ 2 * (Real.sin t) ^ 2) / D t := by
      dsimp only [ψ, D]; rw [hk2]; field_simp [hDne, (show u₂ ≠ 0 by linarith), (show u₃ - u₁ ≠ 0 by linarith)]; ring
    have hpoly : ψ t * (u₃ - ψ t) * (u₂ - ψ t) * (ψ t - u₁) =
        (u₂ * u₁ * (u₂ - u₁) * Real.sin t * Real.cos t / (D t) ^ 2) ^ 2 *
          ((u₂ * (u₃ - u₁)) * (1 - k ^ 2 * (Real.sin t) ^ 2)) := by rw [hf1, hf2, hf3]; dsimp only [ψ]; ring
    have hpos1 : 0 < u₂ * (u₃ - u₁) := mul_pos (by linarith) (by linarith)
    have hu₂ : 0 < u₂ := lt_trans hu₁ hu₁₂
    have hu₂₁ : 0 < u₂ - u₁ := sub_pos.mpr hu₁₂
    have hpos_num : 0 ≤ 2 * u₂ * u₁ * (u₂ - u₁) * Real.sin t * Real.cos t / (D t) ^ 2 := by positivity
    rw [abs_of_nonneg hpos_num, ← ENNReal.ofReal_mul hpos_num,
      ← ENNReal.ofReal_mul (div_nonneg zero_le_two (Real.sqrt_nonneg _))]
    congr 1
    rw [hpoly, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_mul hpos1.le]
    have hp1 : Real.sqrt (u₂ * (u₃ - u₁)) ≠ 0 := (Real.sqrt_pos.mpr hpos1).ne'
    have hp2 : Real.sqrt (1 - k ^ 2 * (Real.sin t) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mk).ne'
    field_simp [hDpos.ne', hs.ne', hc.ne', hp1, hp2, hu₁.ne', (show u₂ ≠ 0 by linarith),
      (show u₂ - u₁ ≠ 0 by linarith)]
  rw [hcongr]
  have hK : (∫⁻ t in Ioo 0 (π / 2), ENNReal.ofReal ((Real.sqrt (1 - k ^ 2 * (Real.sin t) ^ 2))⁻¹)) =
      ENNReal.ofReal (completeEllipticK k) := by
    have hcont : ContinuousOn (fun t => (Real.sqrt (1 - k ^ 2 * (Real.sin t) ^ 2))⁻¹) (Icc 0 (π / 2)) := by
      refine ContinuousOn.inv₀ (ContinuousOn.sqrt (by fun_prop)) fun t _ => ?_
      have hk_lt : k ^ 2 < 1 := (hk2 ▸ div_lt_one (mul_pos (by linarith) (by linarith))).mpr (by nlinarith)
      have hsin2 : (Real.sin t) ^ 2 ≤ 1 := by nlinarith [Real.sin_le_one t, Real.neg_one_le_sin t]
      exact (Real.sqrt_pos.mpr (by nlinarith [sq_nonneg k])).ne'
    rw [← ofReal_integral_eq_lintegral_ofReal ((hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
      (ae_of_all _ fun _ => by positivity), ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi]
    rfl
  rw [hK, ← ENNReal.ofReal_mul (div_nonneg zero_le_two (Real.sqrt_nonneg _))]

lemma completeEllipticK_nonneg (k : ℝ) : 0 ≤ completeEllipticK k :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity

lemma outer_u_pointwise (r L x : ℝ) (hr : 0 < r) (hL : 0 < L)
    (hx0 : 0 < x) (_hx_hi : x < L + 2 * r) (hxL : x ≠ L) (hx2r : x ≠ 2 * r - L) :
    (ENNReal.ofReal (π ^ 2))⁻¹ * (2 * ∫⁻ α in Ioo 0 (π / 2),
      if |x - L| < 2 * r * Real.sin α ∧ 2 * r * Real.sin α < x + L then
        ENNReal.ofReal (2 * x / Real.sqrt (((x + L) ^ 2 - (2 * r * Real.sin α) ^ 2) *
          ((2 * r * Real.sin α) ^ 2 - (x - L) ^ 2))) else 0) = ENNReal.ofReal (circleDistancePDF r L x) := by
  let u : ℝ → ℝ := fun α => 4 * r ^ 2 * (Real.sin α) ^ 2
  have hpi : 0 ≤ π / 2 := by linarith [Real.pi_pos]
  have hderiv : ∀ α ∈ Ioo 0 (π / 2), HasDerivWithinAt u (8 * r ^ 2 * Real.sin α * Real.cos α) (Ioo 0 (π / 2)) α :=
    fun α _ => ((((hasDerivAt_sin α).fun_pow 2).const_mul (4 * r ^ 2)).congr_deriv (by simp; ring)).hasDerivWithinAt
  have hmono : StrictMonoOn u (Ioo 0 (π / 2)) := fun x₁ hx₁ x₂ hx₂ hxy => by
    have hs1 : 0 < Real.sin x₁ := Real.sin_pos_of_pos_of_lt_pi hx₁.1 (by linarith [hx₁.2, Real.pi_pos])
    have hsin : Real.sin x₁ < Real.sin x₂ := Real.strictMonoOn_sin
      (by constructor <;> linarith [hx₁.1, hx₁.2, Real.pi_pos]) (by constructor <;> linarith [hx₂.1, hx₂.2, Real.pi_pos]) hxy
    exact mul_lt_mul_of_pos_left (by nlinarith) (by positivity)
  have himg : u '' Ioo 0 (π / 2) = Ioo 0 (4 * r ^ 2) := by
    ext v; simp only [mem_image, mem_Ioo]; constructor
    · rintro ⟨α, hα, rfl⟩
      have hs0 : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
      have hs1 : Real.sin α < 1 := Real.sin_pi_div_two ▸ Real.strictMonoOn_sin
        (by constructor <;> linarith [hα.1, hα.2]) (by constructor <;> linarith) hα.2
      have hsq : (Real.sin α) ^ 2 < 1 := by nlinarith
      exact ⟨by positivity, by dsimp only [u]; nlinarith [sq_pos_of_pos hr]⟩
    · intro ⟨hv0, hv1⟩
      let w := v / (4 * r ^ 2)
      have hw0 : 0 < w := div_pos hv0 (by positivity)
      have hsw1 : Real.sqrt w < 1 := (Real.sqrt_lt hw0.le zero_le_one).mpr (by simpa using (div_lt_one (by positivity)).mpr hv1)
      refine ⟨Real.arcsin (Real.sqrt w), ⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr hw0),
        Real.arcsin_lt_pi_div_two.mpr hsw1⟩, ?_⟩
      dsimp only [u]; rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg w]) hsw1.le, Real.sq_sqrt hw0.le]; dsimp only [w]; field_simp [hr.ne']
  let g : ℝ → ℝ≥0∞ := fun v => if (x - L) ^ 2 < v ∧ v < (x + L) ^ 2 then
    ENNReal.ofReal (x / Real.sqrt (v * (4 * r ^ 2 - v) * ((x + L) ^ 2 - v) * (v - (x - L) ^ 2))) else 0
  have hu_sub : (∫⁻ α in Ioo 0 (π / 2),
      if |x - L| < 2 * r * Real.sin α ∧ 2 * r * Real.sin α < x + L then
        ENNReal.ofReal (2 * x / Real.sqrt (((x + L) ^ 2 - (2 * r * Real.sin α) ^ 2) *
          ((2 * r * Real.sin α) ^ 2 - (x - L) ^ 2))) else 0) = ∫⁻ v in Ioo 0 (4 * r ^ 2), g v := by
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hmono.injOn g]
    refine setLIntegral_congr_fun measurableSet_Ioo fun α hα => ?_
    have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
    have hc : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith [hα.1, Real.pi_pos], hα.2⟩
    have hcond : (|x - L| < 2 * r * Real.sin α ∧ 2 * r * Real.sin α < x + L) ↔
        ((x - L) ^ 2 < u α ∧ u α < (x + L) ^ 2) := by
      rw [show u α = (2 * r * Real.sin α) ^ 2 by dsimp only [u]; ring, ← sq_abs (x - L),
        sq_lt_sq₀ (abs_nonneg _) (by positivity), sq_lt_sq₀ (by positivity) (by positivity)]
    by_cases h : |x - L| < 2 * r * Real.sin α ∧ 2 * r * Real.sin α < x + L
    · have hu_c := hcond.mp h; dsimp only [g]; rw [if_pos h, if_pos hu_c]
      have hd_pos : 0 ≤ 8 * r ^ 2 * Real.sin α * Real.cos α := by positivity
      rw [abs_of_nonneg hd_pos, ← ENNReal.ofReal_mul hd_pos]; congr 1
      have h4u : 4 * r ^ 2 - u α = (2 * r * Real.cos α) ^ 2 := by
        dsimp only [u]; linear_combination -(4 * r ^ 2) * (Real.sin_sq_add_cos_sq α)
      have hprod : u α * (4 * r ^ 2 - u α) * ((x + L) ^ 2 - u α) * (u α - (x - L) ^ 2) =
          (4 * r ^ 2 * Real.sin α * Real.cos α) ^ 2 *
            (((x + L) ^ 2 - (2 * r * Real.sin α) ^ 2) * ((2 * r * Real.sin α) ^ 2 - (x - L) ^ 2)) := by
        rw [h4u]; dsimp only [u]; ring
      have ha : 0 < ((x + L) ^ 2 - (2 * r * Real.sin α) ^ 2) * ((2 * r * Real.sin α) ^ 2 - (x - L) ^ 2) := by
        rw [show (2 * r * Real.sin α) ^ 2 = u α by dsimp only [u]; ring]; exact mul_pos (sub_pos.mpr hu_c.2) (sub_pos.mpr hu_c.1)
      rw [hprod, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      field_simp [hr.ne', hs.ne', hc.ne', (Real.sqrt_pos.mpr ha).ne']; ring
    · dsimp only [g]; rw [if_neg h, if_neg (fun hc => h (hcond.mpr hc)), mul_zero]
  rw [hu_sub]
  have hu1_pos : 0 < (x - L) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxL)
  have hu2_gt : (x - L) ^ 2 < (x + L) ^ 2 := by nlinarith
  have hpull_eq : ∀ b c : ℝ, (∫⁻ v in Ioo b c, ENNReal.ofReal (x / Real.sqrt (v * (4 * r ^ 2 - v) * ((x + L) ^ 2 - v) * (v - (x - L) ^ 2)))) =
      ENNReal.ofReal x * ∫⁻ v in Ioo b c, ENNReal.ofReal (1 / Real.sqrt (v * (4 * r ^ 2 - v) * ((x + L) ^ 2 - v) * (v - (x - L) ^ 2))) := fun b c => by
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun v _ => ?_
    rw [← ENNReal.ofReal_mul hx0.le, div_eq_mul_one_div]
  have hdiff : (x + L) ^ 2 - (x - L) ^ 2 = 4 * L * x := by ring
  have h4r : 4 * r ^ 2 * (4 * L * x) = (4 * r * Real.sqrt (L * x)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hL hx0).le]; ring
  have hpref : ∀ y : ℝ, 0 ≤ y → (ENNReal.ofReal (π ^ 2))⁻¹ * (2 * (ENNReal.ofReal x * ENNReal.ofReal y)) =
      ENNReal.ofReal ((π ^ 2)⁻¹ * (2 * (x * y))) := fun y hy => by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul hx0.le,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (ENNReal.ofReal (π ^ 2))⁻¹ = ENNReal.ofReal (π ^ 2)⁻¹ by rw [ENNReal.ofReal_inv_of_pos (sq_pos_of_pos Real.pi_pos)],
      ← ENNReal.ofReal_mul (by positivity)]
  by_cases hc1 : |x - L| < 2 * r ∧ 2 * r < x + L
  · have hlt1 : (x - L) ^ 2 < 4 * r ^ 2 := by rw [← sq_abs (x - L)]; nlinarith [abs_nonneg (x - L)]
    have hlt2 : 4 * r ^ 2 < (x + L) ^ 2 := by nlinarith
    have hdom : (∫⁻ v in Ioo 0 (4 * r ^ 2), g v) = ∫⁻ v in Ioo ((x - L) ^ 2) (4 * r ^ 2),
        ENNReal.ofReal (x / Real.sqrt (v * (4 * r ^ 2 - v) * ((x + L) ^ 2 - v) * (v - (x - L) ^ 2))) := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext v; simp only [indicator_apply, mem_Ioo, g]
      by_cases hv : (x - L) ^ 2 < v ∧ v < 4 * r ^ 2
      · rw [if_pos hv, if_pos ⟨lt_trans hu1_pos hv.1, hv.2⟩, if_pos ⟨hv.1, lt_trans hv.2 hlt2⟩]
      · rw [if_neg hv]; by_cases hv0 : 0 < v ∧ v < 4 * r ^ 2
        · rw [if_pos hv0, if_neg (fun h => hv ⟨h.1, hv0.2⟩)]
        · rw [if_neg hv0]
    rw [hdom, hpull_eq]
    have hswap : (∫⁻ v in Ioo ((x - L) ^ 2) (4 * r ^ 2),
        ENNReal.ofReal (1 / Real.sqrt (v * (4 * r ^ 2 - v) * ((x + L) ^ 2 - v) * (v - (x - L) ^ 2)))) =
        ∫⁻ v in Ioo ((x - L) ^ 2) (4 * r ^ 2),
        ENNReal.ofReal (1 / Real.sqrt (v * ((x + L) ^ 2 - v) * (4 * r ^ 2 - v) * (v - (x - L) ^ 2))) := by
      congr 1; ext v; congr 2; ring
    rw [hswap, quartic_elliptic _ _ _ hu1_pos hlt1 hlt2, hpref _ (mul_nonneg (by positivity) (completeEllipticK_nonneg _))]
    dsimp only [circleDistancePDF]; rw [if_pos hc1]; congr 1
    have hk_eq : Real.sqrt ((x + L) ^ 2 * (4 * r ^ 2 - (x - L) ^ 2) / (4 * r ^ 2 * ((x + L) ^ 2 - (x - L) ^ 2))) =
        (x + L) * Real.sqrt (4 * r ^ 2 - (x - L) ^ 2) / (4 * r * Real.sqrt (L * x)) := by
      rw [hdiff, h4r, Real.sqrt_div (mul_nonneg (sq_nonneg _) (by linarith)),
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith), Real.sqrt_sq (by positivity)]
    rw [hk_eq, hdiff, h4r, Real.sqrt_sq (by positivity), Real.sqrt_mul hL.le x]
    field_simp [hr.ne', (Real.sqrt_pos.mpr hL).ne', (Real.sqrt_pos.mpr hx0).ne', Real.pi_pos.ne']
    rw [Real.sq_sqrt hx0.le]; ring
  · by_cases hc2 : L < 2 * r ∧ 0 < x ∧ x < 2 * r - L
    · have hlt2 : (x + L) ^ 2 < 4 * r ^ 2 := by nlinarith [hc2.2.2]
      have hdom : (∫⁻ v in Ioo 0 (4 * r ^ 2), g v) = ∫⁻ v in Ioo ((x - L) ^ 2) ((x + L) ^ 2),
          ENNReal.ofReal (x / Real.sqrt (v * (4 * r ^ 2 - v) * ((x + L) ^ 2 - v) * (v - (x - L) ^ 2))) := by
        rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
        congr 1; ext v; simp only [indicator_apply, mem_Ioo, g]
        by_cases hv : (x - L) ^ 2 < v ∧ v < (x + L) ^ 2
        · rw [if_pos hv, if_pos ⟨lt_trans hu1_pos hv.1, lt_trans hv.2 hlt2⟩]
        · rw [if_neg hv]; by_cases hv0 : 0 < v ∧ v < 4 * r ^ 2
          · rw [if_pos hv0]
          · rw [if_neg hv0]
      rw [hdom, hpull_eq, quartic_elliptic _ _ _ hu1_pos hu2_gt hlt2, hpref _ (mul_nonneg (by positivity) (completeEllipticK_nonneg _))]
      dsimp only [circleDistancePDF]; rw [if_neg hc1, if_pos hc2]; congr 1
      have hk_eq : Real.sqrt (4 * r ^ 2 * ((x + L) ^ 2 - (x - L) ^ 2) / ((x + L) ^ 2 * (4 * r ^ 2 - (x - L) ^ 2))) =
          4 * r * Real.sqrt (L * x) / ((x + L) * Real.sqrt (4 * r ^ 2 - (x - L) ^ 2)) := by
        rw [hdiff, h4r, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity),
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith), hk_eq]
      have hsq4r : Real.sqrt (4 * r ^ 2 - (x - L) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
      field_simp [(by linarith : x + L ≠ 0), hsq4r, Real.pi_pos.ne']; ring
    · have hge : 4 * r ^ 2 ≤ (x - L) ^ 2 := by
        have : 2 * r ≤ |x - L| := by
          by_contra hlt; push Not at hlt
          have h2rx : x + L ≤ 2 * r := by by_contra hgt; push Not at hgt; exact hc1 ⟨hlt, hgt⟩
          exact hc2 ⟨by linarith, hx0, lt_of_le_of_ne (by linarith) hx2r⟩
        rw [← sq_abs (x - L)]; nlinarith [sq_nonneg (2 * r)]
      have hzero : (∫⁻ v in Ioo 0 (4 * r ^ 2), g v) = 0 := by
        have hg0 : ∀ v ∈ Ioo 0 (4 * r ^ 2), g v = 0 := fun v hv => by dsimp only [g]; rw [if_neg (fun h => by linarith [hv.2])]
        rw [setLIntegral_congr_fun measurableSet_Ioo hg0, lintegral_zero]
      rw [hzero, mul_zero, mul_zero]; dsimp only [circleDistancePDF]; rw [if_neg hc1, if_neg hc2, ENNReal.ofReal_zero]

end OMA.P_mo_223289

theorem OMA.solution : type_of% @OMA.S_mo_223289.main := by
  intro a b hab r hr s hs
  open OMA.S_mo_223289 OMA.P_mo_223289 in
  rw [dist_reduction a b r s hs]
  let L := dist a b
  have hL : 0 < L := dist_pos.mpr hab
  let K : ℝ → ℝ → ℝ≥0∞ := fun α x => if |x - L| < 2 * r * Real.sin α ∧ 2 * r * Real.sin α < x + L then
    ENNReal.ofReal (2 * x / Real.sqrt (((x + L) ^ 2 - (2 * r * Real.sin α) ^ 2) *
      ((2 * r * Real.sin α) ^ 2 - (x - L) ^ 2))) else 0
  have hinner : ∀ α ∈ Ioo 0 (π / 2), (∫⁻ β in Ioo (-(π / 2)) (π / 2),
      s.indicator 1 (Real.sqrt (L ^ 2 + 4 * r ^ 2 * (Real.sin α) ^ 2 + 4 * L * r * Real.sin α * Real.sin β))) =
      ∫⁻ x in Ioo 0 (L + 2 * r), s.indicator 1 x * K α x := fun α hα => by
    have hs_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα.1 (by linarith [hα.2, Real.pi_pos])
    have hR : 0 < 2 * r * Real.sin α := by positivity
    have hRB : 2 * r * Real.sin α ≤ 2 * r := mul_le_of_le_one_right (by positivity) (Real.sin_le_one α)
    have hid := inner_beta_subst L (2 * r * Real.sin α) (2 * r) hL hR hRB s
    have hfn : (fun β => s.indicator (1 : ℝ → ℝ≥0∞) (Real.sqrt (L ^ 2 + 4 * r ^ 2 * (Real.sin α) ^ 2 + 4 * L * r * Real.sin α * Real.sin β))) =
        (fun β => s.indicator (1 : ℝ → ℝ≥0∞) (Real.sqrt (L ^ 2 + (2 * r * Real.sin α) ^ 2 + 2 * L * (2 * r * Real.sin α) * Real.sin β))) := by
      ext β; congr 2; ring
    rw [hfn, hid]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner]
  have hKm : Measurable (Function.uncurry K) := by
    refine Measurable.ite ?_ (ENNReal.measurable_ofReal.comp ?_) measurable_const
    · have hc1 : Continuous (fun p : ℝ × ℝ => |p.2 - L|) := continuous_abs.comp (continuous_snd.sub continuous_const)
      have hc2 : Continuous (fun p : ℝ × ℝ => 2 * r * Real.sin p.1) := continuous_const.mul (continuous_sin.comp continuous_fst)
      have hc3 : Continuous (fun p : ℝ × ℝ => p.2 + L) := continuous_snd.add continuous_const
      exact (isOpen_lt hc1 hc2).inter (isOpen_lt hc2 hc3) |>.measurableSet
    · exact Continuous.measurable (continuous_const.mul continuous_snd) |>.div
        (Continuous.measurable (by continuity))
  have hprod_m : AEMeasurable (Function.uncurry fun α x => s.indicator 1 x * K α x)
      ((volume.restrict (Ioo 0 (π / 2))).prod (volume.restrict (Ioo 0 (L + 2 * r)))) :=
    (((Measurable.indicator measurable_const hs).comp measurable_snd).mul hKm).aemeasurable
  rw [lintegral_lintegral_swap hprod_m]
  have hpull : ∀ x : ℝ, (∫⁻ α in Ioo 0 (π / 2), s.indicator 1 x * K α x) =
      s.indicator 1 x * ∫⁻ α in Ioo 0 (π / 2), K α x := fun x =>
    lintegral_const_mul' (s.indicator 1 x) _ (by by_cases hx : x ∈ s <;> simp [hx])
  simp_rw [hpull]
  rw [← lintegral_const_mul' 2 _ (by simp), ← lintegral_const_mul' (ENNReal.ofReal (π ^ 2))⁻¹ _ (by simp)]
  have hae : ∀ᵐ x ∂(volume.restrict (Ioo 0 (L + 2 * r))),
      (ENNReal.ofReal (π ^ 2))⁻¹ * (2 * (s.indicator 1 x * ∫⁻ α in Ioo 0 (π / 2), K α x)) =
      s.indicator 1 x * ENNReal.ofReal (circleDistancePDF r L x) := by
    have haeL : ∀ᵐ x ∂volume, x ≠ L := ae_iff.mpr (by simp [measure_singleton])
    have hae2r : ∀ᵐ x ∂volume, x ≠ 2 * r - L := ae_iff.mpr (by simp [measure_singleton])
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae haeL,
      ae_restrict_of_ae hae2r] with x hx hxL hx2r
    have hmul : (ENNReal.ofReal (π ^ 2))⁻¹ * (2 * (s.indicator 1 x * ∫⁻ α in Ioo 0 (π / 2), K α x)) =
        s.indicator 1 x * ((ENNReal.ofReal (π ^ 2))⁻¹ * (2 * ∫⁻ α in Ioo 0 (π / 2), K α x)) := by ring
    rw [hmul, outer_u_pointwise r L x hr hL hx.1 hx.2 hxL hx2r]
  rw [lintegral_congr_ae hae, ← lintegral_indicator measurableSet_Ioo]
  have hzero : ∀ x ∉ Ioo 0 (L + 2 * r), ENNReal.ofReal (circleDistancePDF r L x) = 0 := fun x hx => by
    simp only [circleDistancePDF, mem_Ioo, not_and, not_lt] at hx ⊢
    by_cases hc1 : |x - L| < 2 * r ∧ 2 * r < x + L
    · exfalso; have := hx (by by_contra hx0; push Not at hx0; rw [abs_of_nonpos (by linarith)] at hc1; linarith)
      rw [abs_sub_lt_iff] at hc1; linarith
    · rw [if_neg hc1]
      by_cases hc2 : L < 2 * r ∧ 0 < x ∧ x < 2 * r - L
      · exfalso; linarith [hx hc2.2.1]
      · rw [if_neg hc2, ENNReal.ofReal_zero]
  rw [← lintegral_indicator hs]
  congr 1; ext x; by_cases hx : x ∈ Ioo 0 (L + 2 * r)
  · simp only [indicator_apply, hx, ↓reduceIte]; by_cases hxs : x ∈ s <;> simp [hxs, L]
  · have h0 : ENNReal.ofReal (circleDistancePDF r (dist a b) x) = 0 := hzero x hx
    simp only [indicator_apply, hx, ↓reduceIte]; by_cases hxs : x ∈ s <;> simp [hxs, h0]
