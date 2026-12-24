import OMAStatements.S_mo_201596
import Mathlib

namespace Mo201596Proof

open MeasureTheory Set Filter Real
open scoped Topology Interval Real

private lemma q0 {a b : ℝ} {u : ℝ → ℝ} (hu : Continuous u) :
    IntervalIntegrable u volume a b :=
  hu.intervalIntegrable a b

private lemma q3 {a b : ℝ} {g : ℝ → ℂ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict (Ioc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b) hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Ioc_subset_Icc_self hx)

private lemma q12 (n : ℤ) (x : ℝ) :
    fourier (-n) (x : AddCircle (2 * π - 0)) =
      Complex.exp (-(n : ℂ) * Complex.I * (x : ℂ)) := by
  rw [fourier_coe_apply]
  congr 1
  have hpi : (2 * π : ℂ) ≠ 0 := by
    have h0 : (2 * π : ℝ) ≠ 0 := by positivity
    exact_mod_cast h0
  push_cast
  field_simp [hpi]
  ring

private lemma q8 (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g)
    (hg_per : Function.Periodic g (2 * π)) (n : ℤ) :
    let hT : (0 : ℝ) < 2 * π := by positivity
    fourierCoeffOn hT (fun x : ℝ => ((deriv g x : ℝ) : ℂ)) n =
      (n : ℂ) * Complex.I * fourierCoeffOn hT (fun x : ℝ => (g x : ℂ)) n := by
  intro hT
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  simp only [smul_eq_mul, q12]
  set u : ℝ → ℂ := fun x => Complex.exp (-(n : ℂ) * Complex.I * (x : ℂ))
  set u' : ℝ → ℂ := fun x => -(n : ℂ) * Complex.I * u x
  set v : ℝ → ℂ := fun x => (g x : ℂ)
  set v' : ℝ → ℂ := fun x => ((deriv g x : ℝ) : ℂ)
  have hu : ∀ x ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt u (u' x) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ => -(n : ℂ) * Complex.I * (t : ℂ))
        (-(n : ℂ) * Complex.I * 1) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-(n : ℂ) * Complex.I)
    have hexp := hlin.cexp
    simpa [u, u', mul_comm, mul_left_comm, mul_assoc] using hexp
  have hv : ∀ x ∈ uIcc (0 : ℝ) (2 * π), HasDerivAt v (v' x) x := by
    intro x _
    have hdg : HasDerivAt g (deriv g x) x := (hg.differentiable one_ne_zero x).hasDerivAt
    exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hdg
  have hu'_cont : Continuous u' := by
    refine continuous_const.mul (Complex.continuous_exp.comp ?_)
    exact continuous_const.mul Complex.continuous_ofReal
  have hv'_cont : Continuous v' :=
    Complex.continuous_ofReal.comp (hg.continuous_deriv le_rfl)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (hu'_cont.intervalIntegrable _ _) (hv'_cont.intervalIntegrable _ _)
  have hu2pi : u (2 * π) = 1 := by
    dsimp [u]
    have harg : -(n : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ) =
        ((-n : ℤ) : ℂ) * (2 * π * Complex.I) := by
      push_cast
      ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (-n)
  have hu0 : u 0 = 1 := by
    simp [u]
  have hv2pi : v (2 * π) = v 0 := by
    dsimp [v]
    congr 1
    simpa using hg_per 0
  have hbdry : u (2 * π) * v (2 * π) - u 0 * v 0 = 0 := by
    rw [hu2pi, hu0, hv2pi, sub_self]
  rw [hbdry, zero_sub] at hibp
  have hint_eq : (∫ x in (0 : ℝ)..(2 * π), u' x * v x) =
      (-(n : ℂ) * Complex.I) * ∫ x in (0 : ℝ)..(2 * π), u x * v x := by
    have hmul : (fun x : ℝ => u' x * v x) =
        fun x : ℝ => (-(n : ℂ) * Complex.I) * (u x * v x) := by
      ext x
      dsimp [u']
      ring
    rw [hmul, intervalIntegral.integral_const_mul]
  change (1 / (2 * π - 0)) • (∫ x in (0 : ℝ)..(2 * π), u x * v' x) =
    (n : ℂ) * Complex.I * ((1 / (2 * π - 0)) • ∫ x in (0 : ℝ)..(2 * π), u x * v x)
  rw [hibp, hint_eq, Complex.real_smul, Complex.real_smul]
  ring

private lemma q13 (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g)
    (hg_per : Function.Periodic g (2 * π))
    (hg_mean : ∫ x in (0 : ℝ)..(2 * π), g x = 0) :
    ∫ x in (0 : ℝ)..(2 * π), (g x) ^ 2 ≤
      ∫ x in (0 : ℝ)..(2 * π), (deriv g x) ^ 2 := by
  have hT : (0 : ℝ) < 2 * π := by positivity
  set gc : ℝ → ℂ := fun x => (g x : ℂ)
  set g'c : ℝ → ℂ := fun x => ((deriv g x : ℝ) : ℂ)
  have hgc_cont : Continuous gc := Complex.continuous_ofReal.comp hg.continuous
  have hg'c_cont : Continuous g'c := Complex.continuous_ofReal.comp (hg.continuous_deriv le_rfl)
  have hsum_g := hasSum_sq_fourierCoeffOn hT (q3 hgc_cont)
  have hsum_g' := hasSum_sq_fourierCoeffOn hT (q3 hg'c_cont)
  have hcoeff0 : fourierCoeffOn hT gc 0 = 0 := by
    rw [fourierCoeffOn_eq_integral]
    simp only [neg_zero, fourier_zero, one_smul, gc]
    have hofReal : (∫ x in (0 : ℝ)..(2 * π), (g x : ℂ)) =
        ((∫ x in (0 : ℝ)..(2 * π), g x : ℝ) : ℂ) := by
      simpa using (Complex.ofRealCLM.intervalIntegral_comp_comm
        (hg.continuous.intervalIntegrable 0 (2 * π)))
    rw [hofReal, hg_mean]
    simp
  have hterm : ∀ n : ℤ, ‖fourierCoeffOn hT gc n‖ ^ 2 ≤ ‖fourierCoeffOn hT g'c n‖ ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn
      rw [hcoeff0, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
    · have hrel := q8 g hg hg_per n
      dsimp only at hrel
      rw [show (fun x : ℝ => ((deriv g x : ℝ) : ℂ)) = g'c from rfl,
        show (fun x : ℝ => (g x : ℂ)) = gc from rfl] at hrel
      rw [hrel, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one, mul_pow]
      have h1 : (1 : ℝ) ≤ (|(n : ℝ)|) ^ 2 := by
        have hnz : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
        have hnr : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hnz
        nlinarith
      nlinarith [sq_nonneg ‖fourierCoeffOn hT gc n‖]
  have hle := hasSum_le hterm hsum_g hsum_g'
  simp only [sub_zero, smul_eq_mul, gc, g'c, Complex.norm_real, norm_eq_abs, sq_abs] at hle
  have hinv_pos : (0 : ℝ) < (2 * π)⁻¹ := inv_pos.mpr hT
  exact le_of_mul_le_mul_left hle hinv_pos

private noncomputable def q2 (t : ℝ) : ℝ := (π - t) * sin t

private noncomputable def q1 (t : ℝ) : ℝ := -sin t + (π - t) * cos t

private noncomputable def q5 (t : ℝ) : ℝ := -2 * cos t - q2 t

private lemma q4 : Continuous q2 :=
  (continuous_const.sub continuous_id).mul continuous_sin

private lemma q7 : Continuous q1 :=
  continuous_sin.neg.add ((continuous_const.sub continuous_id).mul continuous_cos)

private lemma q11 (t : ℝ) : HasDerivAt q2 (q1 t) t := by
  have h1 : HasDerivAt (fun s : ℝ => π - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub π
  have h2 := h1.mul (hasDerivAt_sin t)
  have hval : -1 * sin t + (π - t) * cos t = q1 t := by
    unfold q1
    ring
  rw [← hval]
  exact h2

private lemma q10 (t : ℝ) : HasDerivAt q1 (q5 t) t := by
  have h1 : HasDerivAt (fun s : ℝ => -sin s) (-cos t) t :=
    (hasDerivAt_sin t).neg
  have h2 : HasDerivAt (fun s : ℝ => π - s) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub π
  have h3 := h1.add (h2.mul (hasDerivAt_cos t))
  have hval : -cos t + (-1 * cos t + (π - t) * -sin t) = q5 t := by
    unfold q5 q2
    ring
  rw [← hval]
  exact h3

private lemma q14 {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 2 * π) : 0 ≤ q2 t := by
  unfold q2
  by_cases hpi : t ≤ π
  · exact mul_nonneg (sub_nonneg.mpr hpi) (sin_nonneg_of_nonneg_of_le_pi ht0 hpi)
  · push Not at hpi
    have hsin : sin t ≤ 0 := by
      have hsub : sin (t - π) = -sin t := sin_sub_pi t
      have hnn : 0 ≤ sin (t - π) :=
        sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hsin

private lemma q9 (K : ℝ → ℝ) (hK : Continuous K) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (θ : ℝ) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..(2 * π), K t * f (x - t))
      (∫ t in (0 : ℝ)..(2 * π), K t * deriv f (θ - t)) θ := by
  have hT : (0 : ℝ) ≤ 2 * π := by positivity
  set s : Set ℝ := Ioo (θ - 1) (θ + 1)
  have hs : s ∈ 𝓝 θ := Ioo_mem_nhds (by linarith) (by linarith)
  have hcont_prod : Continuous (fun p : ℝ × ℝ => K p.2 * deriv f (p.1 - p.2)) :=
    (hK.comp continuous_snd).mul
      ((hf.continuous_deriv le_rfl).comp (continuous_fst.sub continuous_snd))
  have hcomp : IsCompact (Icc (θ - 1) (θ + 1) ×ˢ Icc (0 : ℝ) (2 * π)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hcont_prod.continuousOn
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 2 * π)
    (F := fun x t => K t * f (x - t))
    (F' := fun x t => K t * deriv f (x - t))
    (bound := fun _ => B)
    (x₀ := θ) (s := s) hs
    (Eventually.of_forall fun x =>
      (hK.mul (hf.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    ((hK.mul (hf.continuous.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _)
    ((hK.mul ((hf.continuous_deriv le_rfl).comp
      (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun t ht x hx => by
      rw [uIoc_of_le hT] at ht
      exact hB (x, t) ⟨Ioo_subset_Icc_self hx, Ioc_subset_Icc_self ht⟩)
    (continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun t _ x _ => by
      have hsub : HasDerivAt (fun y : ℝ => y - t) 1 x := (hasDerivAt_id x).sub_const t
      have hf' : HasDerivAt f (deriv f (x - t)) (x - t) :=
        (hf.differentiable one_ne_zero (x - t)).hasDerivAt
      simpa using (hf'.comp x hsub).const_mul (K t))
  exact hres.2

private lemma q6 (f : ℝ → ℝ) (hf_per : Function.Periodic f (2 * π))
    (hf_cont : Continuous f)
    (hf_cos : (∫ t in (0 : ℝ)..(2 * π), f t * cos t) = 0)
    (hf_sin : (∫ t in (0 : ℝ)..(2 * π), f t * sin t) = 0) (θ : ℝ) :
    ∫ t in (0 : ℝ)..(2 * π), cos t * f (θ - t) = 0 := by
  have hsub : (∫ t in (0 : ℝ)..(2 * π), cos t * f (θ - t)) =
      ∫ u in (θ - 2 * π)..θ, cos (θ - u) * f u := by
    have h := intervalIntegral.integral_comp_sub_left (fun u => cos (θ - u) * f u) θ
      (a := (0 : ℝ)) (b := 2 * π)
    simpa [sub_sub_cancel, sub_zero] using h
  rw [hsub]
  have hper_g : Function.Periodic (fun u => cos (θ - u) * f u) (2 * π) := by
    intro u
    dsimp only
    have hcos : cos (θ - (u + 2 * π)) = cos (θ - u) := by
      rw [show θ - (u + 2 * π) = (θ - u) - 2 * π by ring, cos_sub_two_pi]
    rw [hcos, hf_per u]
  have hshift := hper_g.intervalIntegral_add_eq (θ - 2 * π) 0
  rw [sub_add_cancel, zero_add] at hshift
  rw [hshift]
  have hexp : (fun u => cos (θ - u) * f u) =
      fun u => cos θ * (f u * cos u) + sin θ * (f u * sin u) := by
    ext u
    rw [cos_sub]
    ring
  rw [hexp, intervalIntegral.integral_add (q0 (by fun_prop)) (q0 (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hf_cos, hf_sin]
  ring

private lemma main_proof :
    ∀ (f φ : ℝ → ℝ),
      ContDiff ℝ 1 f →
      Function.Periodic f (2 * π) →
      (∀ θ : ℝ, 0 < f θ) →
      (∫ θ in (0 : ℝ)..(2 * π), f θ * cos θ) = 0 →
      (∫ θ in (0 : ℝ)..(2 * π), f θ * sin θ) = 0 →
      ContDiff ℝ 1 φ →
      Function.Periodic φ (2 * π) →
      (∫ θ in (0 : ℝ)..(2 * π), f θ * φ θ) = 0 →
      (∫ θ in (0 : ℝ)..(2 * π), (φ θ) ^ 2) ≤
        (∫ θ in (0 : ℝ)..(2 * π), (deriv φ θ) ^ 2) := by
  intro f φ hf_diff hf_per hf_pos hf_cos hf_sin hφ_diff hφ_per hφ_orth
  have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
  have h2pi_ne : (2 * π : ℝ) ≠ 0 := h2pi_pos.ne'
  have hf_cont : Continuous f := hf_diff.continuous
  have hf'_cont : Continuous (deriv f) := hf_diff.continuous_deriv le_rfl
  set h : ℝ → ℝ := fun θ =>
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), q2 t * f (θ - t)
  set h₁ : ℝ → ℝ := fun θ =>
    (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), q1 t * f (θ - t)
  have hh_nonneg : ∀ θ : ℝ, 0 ≤ h θ := by
    intro θ
    refine mul_nonneg (inv_nonneg.mpr h2pi_pos.le) ?_
    refine intervalIntegral.integral_nonneg h2pi_pos.le ?_
    intro t ht
    exact mul_nonneg (q14 ht.1 ht.2) (hf_pos (θ - t)).le
  have hh_per : Function.Periodic h (2 * π) := by
    intro θ
    dsimp [h]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show θ + 2 * π - t = (θ - t) + 2 * π by ring, hf_per]
  have hh₁_per : Function.Periodic h₁ (2 * π) := by
    intro θ
    dsimp [h₁]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show θ + 2 * π - t = (θ - t) + 2 * π by ring, hf_per]
  have hh_deriv : ∀ θ : ℝ, HasDerivAt h (h₁ θ) θ := by
    intro θ
    have hd := (q9 q2 q4 f hf_diff θ).const_mul (2 * π)⁻¹
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 2 * π)
      (u := q2) (u' := q1)
      (v := fun t => f (θ - t)) (v' := fun t => -deriv f (θ - t))
      (fun t _ => q11 t)
      (fun t _ => by
        have hsub : HasDerivAt (fun s : ℝ => θ - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub θ
        have hfv : HasDerivAt f (deriv f (θ - t)) (θ - t) :=
          (hf_diff.differentiable one_ne_zero (θ - t)).hasDerivAt
        have hcomp : HasDerivAt (fun s : ℝ => f (θ - s)) (deriv f (θ - t) * (-1)) t :=
          hfv.comp t hsub
        rwa [mul_neg_one] at hcomp)
      (q7.intervalIntegrable _ _)
      (q0 (by fun_prop))
    have hF0 : q2 0 = 0 := by simp [q2]
    have hF2 : q2 (2 * π) = 0 := by simp [q2]
    have hneg : (∫ t in (0 : ℝ)..(2 * π), q2 t * -deriv f (θ - t)) =
        -(∫ t in (0 : ℝ)..(2 * π), q2 t * deriv f (θ - t)) := by
      simp_rw [mul_neg]
      exact intervalIntegral.integral_neg
    rw [hF0, hF2, hneg] at hibp
    have heq : (2 * π)⁻¹ * (∫ t in (0 : ℝ)..(2 * π), q2 t * deriv f (θ - t)) =
        h₁ θ := by
      dsimp [h₁]
      congr 1
      linarith
    rw [← heq]
    exact hd
  have hh₁_deriv : ∀ θ : ℝ, HasDerivAt h₁ (f θ - h θ) θ := by
    intro θ
    have hd := (q9 q1 q7 f hf_diff θ).const_mul (2 * π)⁻¹
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 2 * π)
      (u := q1) (u' := q5)
      (v := fun t => f (θ - t)) (v' := fun t => -deriv f (θ - t))
      (fun t _ => q10 t)
      (fun t _ => by
        have hsub : HasDerivAt (fun s : ℝ => θ - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub θ
        have hfv : HasDerivAt f (deriv f (θ - t)) (θ - t) :=
          (hf_diff.differentiable one_ne_zero (θ - t)).hasDerivAt
        have hcomp : HasDerivAt (fun s : ℝ => f (θ - s)) (deriv f (θ - t) * (-1)) t :=
          hfv.comp t hsub
        rwa [mul_neg_one] at hcomp)
      (q0 (by unfold q5; have := q4; fun_prop))
      (q0 (by fun_prop))
    have hF'0 : q1 0 = π := by simp [q1]
    have hF'2 : q1 (2 * π) = -π := by
      simp [q1]
      ring
    have hf2 : f (θ - 2 * π) = f θ := by
      have := hf_per (θ - 2 * π)
      rw [sub_add_cancel] at this
      exact this.symm
    have hneg : (∫ t in (0 : ℝ)..(2 * π), q1 t * -deriv f (θ - t)) =
        -(∫ t in (0 : ℝ)..(2 * π), q1 t * deriv f (θ - t)) := by
      simp_rw [mul_neg]
      exact intervalIntegral.integral_neg
    have hsplit : (∫ t in (0 : ℝ)..(2 * π), q5 t * f (θ - t)) =
        -2 * (∫ t in (0 : ℝ)..(2 * π), cos t * f (θ - t)) -
          ∫ t in (0 : ℝ)..(2 * π), q2 t * f (θ - t) := by
      have hfun : (fun t => q5 t * f (θ - t)) =
          fun t => (-2) * (cos t * f (θ - t)) - q2 t * f (θ - t) := by
        ext t
        unfold q5
        ring
      have hkf : Continuous q2 := q4
      rw [hfun, intervalIntegral.integral_sub (q0 (by fun_prop)) (q0 (by fun_prop)),
        intervalIntegral.integral_const_mul]
    have hcos0 := q6 f hf_per hf_cont hf_cos hf_sin θ
    rw [hF'0, hF'2, hf2, sub_zero, hneg, hsplit, hcos0] at hibp
    have heq : (2 * π)⁻¹ * ∫ t in (0 : ℝ)..(2 * π), q1 t * deriv f (θ - t) =
        f θ - h θ := by
      dsimp [h]
      have h1 : (∫ t in (0 : ℝ)..(2 * π), q1 t * deriv f (θ - t)) =
          2 * π * f θ - ∫ t in (0 : ℝ)..(2 * π), q2 t * f (θ - t) := by
        linarith
      rw [h1]
      field_simp [h2pi_ne]
    rw [← heq]
    exact hd
  have hh₁_cont : Continuous h₁ :=
    continuous_iff_continuousAt.mpr fun θ => (hh₁_deriv θ).continuousAt
  have hh_cont : Continuous h :=
    continuous_iff_continuousAt.mpr fun θ => (hh_deriv θ).continuousAt
  have hh_diff : ContDiff ℝ 1 h := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun θ => (hh_deriv θ).differentiableAt, ?_⟩
    have hdh : deriv h = h₁ := funext fun θ => (hh_deriv θ).deriv
    rwa [hdh]
  have hweak : ∀ (u : ℝ → ℝ), ContDiff ℝ 1 u → Function.Periodic u (2 * π) →
      (∫ θ in (0 : ℝ)..(2 * π), h₁ θ * deriv u θ) -
        (∫ θ in (0 : ℝ)..(2 * π), h θ * u θ) =
      -(∫ θ in (0 : ℝ)..(2 * π), f θ * u θ) := by
    intro u hu_diff hu_per
    have hu_cont : Continuous u := hu_diff.continuous
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 2 * π)
      (u := h₁) (u' := fun θ => f θ - h θ)
      (v := u) (v' := deriv u)
      (fun θ _ => hh₁_deriv θ)
      (fun θ _ => (hu_diff.differentiable one_ne_zero θ).hasDerivAt)
      (q0 (by fun_prop))
      ((hu_diff.continuous_deriv le_rfl).intervalIntegrable _ _)
    have hbdry : h₁ (2 * π) * u (2 * π) - h₁ 0 * u 0 = 0 := by
      have h1 : h₁ (2 * π) = h₁ 0 := by simpa using hh₁_per 0
      have h2 : u (2 * π) = u 0 := by simpa using hu_per 0
      rw [h1, h2, sub_self]
    have hsplit : (∫ θ in (0 : ℝ)..(2 * π), (f θ - h θ) * u θ) =
        (∫ θ in (0 : ℝ)..(2 * π), f θ * u θ) -
          (∫ θ in (0 : ℝ)..(2 * π), h θ * u θ) := by
      have hfun : (fun θ => (f θ - h θ) * u θ) = fun θ => f θ * u θ - h θ * u θ := by
        ext θ; ring
      rw [hfun, intervalIntegral.integral_sub (q0 (by fun_prop)) (q0 (by fun_prop))]
    rw [hbdry, zero_sub, hsplit] at hibp
    linarith
  have hint_h : (∫ θ in (0 : ℝ)..(2 * π), h θ) =
      ∫ θ in (0 : ℝ)..(2 * π), f θ := by
    have h1 := hweak (fun _ => 1) contDiff_const (fun _ => rfl)
    simp only [deriv_const', mul_zero, mul_one, intervalIntegral.integral_zero] at h1
    linarith
  have hIf_pos : 0 < ∫ θ in (0 : ℝ)..(2 * π), f θ := by
    obtain ⟨θm, _, hθm_min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr h2pi_pos.le) hf_cont.continuousOn
    have hm_pos : 0 < f θm := hf_pos θm
    have hle : (∫ _ in (0 : ℝ)..(2 * π), f θm) ≤ ∫ θ in (0 : ℝ)..(2 * π), f θ :=
      intervalIntegral.integral_mono_on h2pi_pos.le
        (continuous_const.intervalIntegrable _ _)
        (hf_cont.intervalIntegrable _ _)
        (fun θ hθ => hθm_min hθ)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    have : 0 < 2 * π * f θm := mul_pos h2pi_pos hm_pos
    linarith
  set If : ℝ := ∫ θ in (0 : ℝ)..(2 * π), f θ
  set c : ℝ := If / (2 * π)
  have hc_pos : 0 < c := div_pos hIf_pos h2pi_pos
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have h2pic : 2 * π * c = If := by
    dsimp [c]
    field_simp [h2pi_ne]
  set Iφ : ℝ := ∫ θ in (0 : ℝ)..(2 * π), φ θ
  set c₀ : ℝ := Iφ / (2 * π)
  have h2pic0 : 2 * π * c₀ = Iφ := by
    dsimp [c₀]
    field_simp [h2pi_ne]
  set w : ℝ → ℝ := fun θ => φ θ - c₀
  set ht : ℝ → ℝ := fun θ => h θ - c
  set α : ℝ := -c₀ / c
  set g : ℝ → ℝ := fun θ => w θ + α * ht θ
  have hw_diff : ContDiff ℝ 1 w := hφ_diff.sub contDiff_const
  have hht_diff : ContDiff ℝ 1 ht := hh_diff.sub contDiff_const
  have hg_diff : ContDiff ℝ 1 g := hw_diff.add (contDiff_const.mul hht_diff)
  have hw_per : Function.Periodic w (2 * π) := fun θ => by
    dsimp [w]; rw [hφ_per θ]
  have hht_per : Function.Periodic ht (2 * π) := fun θ => by
    dsimp [ht]; rw [hh_per θ]
  have hg_per : Function.Periodic g (2 * π) := fun θ => by
    dsimp [g]; rw [hw_per θ, hht_per θ]
  have hφ_cont : Continuous φ := hφ_diff.continuous
  have hφ'_cont : Continuous (deriv φ) := hφ_diff.continuous_deriv le_rfl
  have hw_cont : Continuous w := hw_diff.continuous
  have hht_cont : Continuous ht := hht_diff.continuous
  have hw_mean : (∫ θ in (0 : ℝ)..(2 * π), w θ) = 0 := by
    dsimp [w]
    rw [intervalIntegral.integral_sub (q0 (by fun_prop)) (q0 (by fun_prop)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, h2pic0]
    exact sub_self Iφ
  have hht_mean : (∫ θ in (0 : ℝ)..(2 * π), ht θ) = 0 := by
    dsimp [ht]
    rw [intervalIntegral.integral_sub (q0 (by fun_prop)) (q0 (by fun_prop)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, h2pic, hint_h]
    exact sub_self If
  have hg_mean : (∫ θ in (0 : ℝ)..(2 * π), g θ) = 0 := by
    dsimp [g]
    rw [intervalIntegral.integral_add (q0 (by fun_prop)) (q0 (by fun_prop)),
      intervalIntegral.integral_const_mul, hw_mean, hht_mean]
    ring
  have hw_hasDeriv : ∀ θ, HasDerivAt w (deriv φ θ) θ := fun θ =>
    (hφ_diff.differentiable one_ne_zero θ).hasDerivAt.sub_const c₀
  have hht_hasDeriv : ∀ θ, HasDerivAt ht (h₁ θ) θ := fun θ =>
    (hh_deriv θ).sub_const c
  have hw_deriv : ∀ θ, deriv w θ = deriv φ θ := fun θ => (hw_hasDeriv θ).deriv
  have hht_deriv : ∀ θ, deriv ht θ = h₁ θ := fun θ => (hht_hasDeriv θ).deriv
  have hg_deriv : ∀ θ, deriv g θ = deriv φ θ + α * h₁ θ := fun θ =>
    ((hw_hasDeriv θ).add ((hht_hasDeriv θ).const_mul α)).deriv
  have hwirt := q13 g hg_diff hg_per hg_mean
  have hint_g2 : (∫ θ in (0 : ℝ)..(2 * π), (g θ) ^ 2) =
      (∫ θ in (0 : ℝ)..(2 * π), (w θ) ^ 2) +
        2 * α * (∫ θ in (0 : ℝ)..(2 * π), w θ * ht θ) +
        α ^ 2 * (∫ θ in (0 : ℝ)..(2 * π), (ht θ) ^ 2) := by
    have hfun : (fun θ => (g θ) ^ 2) =
        fun θ => ((w θ) ^ 2 + (2 * α) * (w θ * ht θ)) + α ^ 2 * (ht θ) ^ 2 := by
      ext θ; dsimp [g]; ring
    rw [hfun,
      intervalIntegral.integral_add (q0 (by fun_prop)) (q0 (by fun_prop)),
      intervalIntegral.integral_add (q0 (by fun_prop)) (q0 (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hint_g'2 : (∫ θ in (0 : ℝ)..(2 * π), (deriv g θ) ^ 2) =
      (∫ θ in (0 : ℝ)..(2 * π), (deriv φ θ) ^ 2) +
        2 * α * (∫ θ in (0 : ℝ)..(2 * π), h₁ θ * deriv φ θ) +
        α ^ 2 * (∫ θ in (0 : ℝ)..(2 * π), (h₁ θ) ^ 2) := by
    have hfun : (fun θ => (deriv g θ) ^ 2) =
        fun θ => ((deriv φ θ) ^ 2 + (2 * α) * (h₁ θ * deriv φ θ)) + α ^ 2 * (h₁ θ) ^ 2 := by
      ext θ; rw [hg_deriv θ]; ring
    rw [hfun,
      intervalIntegral.integral_add (q0 (by fun_prop)) (q0 (by fun_prop)),
      intervalIntegral.integral_add (q0 (by fun_prop)) (q0 (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hint_w2 : (∫ θ in (0 : ℝ)..(2 * π), (w θ) ^ 2) =
      (∫ θ in (0 : ℝ)..(2 * π), (φ θ) ^ 2) - 2 * π * c₀ ^ 2 := by
    have hfun : (fun θ => (w θ) ^ 2) =
        fun θ => ((φ θ) ^ 2 - (2 * c₀) * φ θ) + c₀ ^ 2 := by
      ext θ; dsimp [w]; ring
    rw [hfun,
      intervalIntegral.integral_add (q0 (by fun_prop)) (q0 (by fun_prop)),
      intervalIntegral.integral_sub (q0 (by fun_prop)) (q0 (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have : (∫ θ in (0 : ℝ)..(2 * π), φ θ) = 2 * π * c₀ := h2pic0.symm
    rw [this]
    ring
  have hpiece2 : (∫ θ in (0 : ℝ)..(2 * π), h₁ θ * deriv φ θ) -
      (∫ θ in (0 : ℝ)..(2 * π), w θ * ht θ) = 2 * π * c * c₀ := by
    have hw_weak := hweak w hw_diff hw_per
    simp_rw [hw_deriv] at hw_weak
    have hfw : (∫ θ in (0 : ℝ)..(2 * π), f θ * w θ) = -c₀ * If := by
      have hfun : (fun θ => f θ * w θ) = fun θ => f θ * φ θ - c₀ * f θ := by
        ext θ; dsimp [w]; ring
      rw [hfun, intervalIntegral.integral_sub (q0 (by fun_prop)) (q0 (by fun_prop)),
        intervalIntegral.integral_const_mul, hφ_orth]
      dsimp [If]
      ring
    have hwh : (∫ θ in (0 : ℝ)..(2 * π), w θ * ht θ) =
        ∫ θ in (0 : ℝ)..(2 * π), h θ * w θ := by
      have hfun : (fun θ => w θ * ht θ) = fun θ => h θ * w θ - c * w θ := by
        ext θ; dsimp [ht]; ring
      rw [hfun, intervalIntegral.integral_sub (q0 (by fun_prop)) (q0 (by fun_prop)),
        intervalIntegral.integral_const_mul, hw_mean]
      ring
    rw [hwh, hw_weak, hfw, ← h2pic]
    ring
  have hpiece3 : (∫ θ in (0 : ℝ)..(2 * π), (h₁ θ) ^ 2) -
      (∫ θ in (0 : ℝ)..(2 * π), (ht θ) ^ 2) =
      2 * π * c ^ 2 - ∫ θ in (0 : ℝ)..(2 * π), f θ * h θ := by
    have hht_weak := hweak ht hht_diff hht_per
    simp_rw [hht_deriv] at hht_weak
    have hh1sq : (fun θ => h₁ θ * h₁ θ) = fun θ => (h₁ θ) ^ 2 := by ext θ; ring
    rw [hh1sq] at hht_weak
    have hfht : (∫ θ in (0 : ℝ)..(2 * π), f θ * ht θ) =
        (∫ θ in (0 : ℝ)..(2 * π), f θ * h θ) - c * If := by
      have hfun : (fun θ => f θ * ht θ) = fun θ => f θ * h θ - c * f θ := by
        ext θ; dsimp [ht]; ring
      rw [hfun, intervalIntegral.integral_sub (q0 (by fun_prop)) (q0 (by fun_prop)),
        intervalIntegral.integral_const_mul]
    have hht2 : (∫ θ in (0 : ℝ)..(2 * π), (ht θ) ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * π), h θ * ht θ := by
      have hfun : (fun θ => (ht θ) ^ 2) = fun θ => h θ * ht θ - c * ht θ := by
        ext θ; dsimp [ht]; ring
      rw [hfun, intervalIntegral.integral_sub (q0 (by fun_prop)) (q0 (by fun_prop)),
        intervalIntegral.integral_const_mul, hht_mean]
      ring
    rw [hht2, hht_weak, hfht, ← h2pic]
    ring
  have hfh_nonneg : 0 ≤ ∫ θ in (0 : ℝ)..(2 * π), f θ * h θ := by
    refine intervalIntegral.integral_nonneg h2pi_pos.le fun θ _ => ?_
    exact mul_nonneg (hf_pos θ).le (hh_nonneg θ)
  have hα_mul : α * c = -c₀ := by
    dsimp [α]
    field_simp [hc_ne]
  have hα2_mul : α ^ 2 * c ^ 2 = c₀ ^ 2 := by
    have : (α * c) ^ 2 = (-c₀) ^ 2 := congrArg (· ^ 2) hα_mul
    linarith
  have hcomb : 0 ≤ (∫ θ in (0 : ℝ)..(2 * π), (deriv φ θ) ^ 2) -
      (∫ θ in (0 : ℝ)..(2 * π), (φ θ) ^ 2) -
      α ^ 2 * (∫ θ in (0 : ℝ)..(2 * π), f θ * h θ) := by
    have hdiff : 0 ≤ (∫ θ in (0 : ℝ)..(2 * π), (deriv g θ) ^ 2) -
        (∫ θ in (0 : ℝ)..(2 * π), (g θ) ^ 2) := sub_nonneg.mpr hwirt
    rw [hint_g'2, hint_g2, hint_w2] at hdiff
    have hlin : ((∫ θ in (0 : ℝ)..(2 * π), (deriv φ θ) ^ 2) +
          2 * α * (∫ θ in (0 : ℝ)..(2 * π), h₁ θ * deriv φ θ) +
          α ^ 2 * (∫ θ in (0 : ℝ)..(2 * π), (h₁ θ) ^ 2)) -
        ((∫ θ in (0 : ℝ)..(2 * π), (φ θ) ^ 2) - 2 * π * c₀ ^ 2 +
          2 * α * (∫ θ in (0 : ℝ)..(2 * π), w θ * ht θ) +
          α ^ 2 * (∫ θ in (0 : ℝ)..(2 * π), (ht θ) ^ 2)) =
        ((∫ θ in (0 : ℝ)..(2 * π), (deriv φ θ) ^ 2) -
          (∫ θ in (0 : ℝ)..(2 * π), (φ θ) ^ 2)) +
        2 * π * c₀ ^ 2 +
        2 * α * ((∫ θ in (0 : ℝ)..(2 * π), h₁ θ * deriv φ θ) -
          (∫ θ in (0 : ℝ)..(2 * π), w θ * ht θ)) +
        α ^ 2 * ((∫ θ in (0 : ℝ)..(2 * π), (h₁ θ) ^ 2) -
          (∫ θ in (0 : ℝ)..(2 * π), (ht θ) ^ 2)) := by
      ring
    rw [hlin, hpiece2, hpiece3] at hdiff
    have hsimp : 2 * π * c₀ ^ 2 + 2 * α * (2 * π * c * c₀) +
        α ^ 2 * (2 * π * c ^ 2 - ∫ θ in (0 : ℝ)..(2 * π), f θ * h θ) =
        -(α ^ 2 * ∫ θ in (0 : ℝ)..(2 * π), f θ * h θ) := by
      have h1 : 2 * α * (2 * π * c * c₀) = 4 * π * (α * c) * c₀ := by ring
      have h2 : α ^ 2 * (2 * π * c ^ 2) = 2 * π * (α ^ 2 * c ^ 2) := by ring
      rw [mul_sub, h1, h2, hα_mul, hα2_mul]
      ring
    linarith
  have hterm_nn : 0 ≤ α ^ 2 * ∫ θ in (0 : ℝ)..(2 * π), f θ * h θ :=
    mul_nonneg (sq_nonneg α) hfh_nonneg
  linarith

end Mo201596Proof

theorem OMA.solution : type_of% @OMA.S_mo_201596.main :=
  Mo201596Proof.main_proof
