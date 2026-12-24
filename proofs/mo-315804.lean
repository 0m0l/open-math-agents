import OMAStatements.S_mo_315804

/-!
# Disproof of MO 315804: Local planar sections are circles does not force a sphere

We construct a smooth (`C^∞`) compact connected embedded surface `S ⊆ ℝ³` of revolution around the
first coordinate axis, `x₁² + x₂² = prof(x₀)`, coinciding with the round sphere of radius `10`
centred at `(-5, 0, 0)` for `x₀ ≤ -1`, coinciding with the round sphere of radius `10` centred at
`(5, 0, 0)` for `x₀ ≥ 1`, and smoothly interpolating on `[-1, 1]` via `Real.smoothTransition` with
`64 ≤ prof(t) ≤ 84`. Every `2`-plane `P` whose entire intersection `P ∩ S` lies in `B(p, 1/2)` is
barred from meeting the neck `|x₀| ≤ 3/2`, so any nontrivial section `P ∩ S ⊆ B(p, 1/2)` lies
wholly in one spherical cap and equals the full round circle `P ∩ S(±5, 10)`. Yet `S` is not a
round sphere, as witnessed by `(±15, 0, 0)` and `(-5, ±10, 0)`.
-/

namespace MO315804Proof

open scoped ContDiff Topology RealInnerProductSpace

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def mk3 (a b c : ℝ) : E3 :=
  WithLp.toLp 2 ![a, b, c]

lemma mk3_0 (a b c : ℝ) : mk3 a b c 0 = a := rfl
lemma mk3_1 (a b c : ℝ) : mk3 a b c 1 = b := rfl
lemma mk3_2 (a b c : ℝ) : mk3 a b c 2 = c := rfl

lemma ext3 {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma norm_sq_eq (x : E3) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

lemma dist_sq_eq (x y : E3) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  rfl

lemma inner_eq (x y : E3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, mul_comm]

noncomputable def psi (t : ℝ) : ℝ :=
  Real.smoothTransition ((t + 1) / 2)

def f1 (t : ℝ) : ℝ := 100 - (t + 5) ^ 2
def f2 (t : ℝ) : ℝ := 100 - (t - 5) ^ 2

noncomputable def prof (t : ℝ) : ℝ :=
  (1 - psi t) * f1 t + psi t * f2 t

noncomputable def F (x : E3) : ℝ :=
  (x 1) ^ 2 + (x 2) ^ 2 - prof (x 0)

def S : Set E3 := {x : E3 | F x = 0}

lemma psi_nonneg (t : ℝ) : 0 ≤ psi t :=
  Real.smoothTransition.nonneg _

lemma psi_le_one (t : ℝ) : psi t ≤ 1 :=
  Real.smoothTransition.le_one _

lemma psi_eq_zero {t : ℝ} (ht : t ≤ -1) : psi t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma psi_eq_one {t : ℝ} (ht : 1 ≤ t) : psi t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma prof_eq_f1 {t : ℝ} (ht : t ≤ -1) : prof t = 100 - (t + 5) ^ 2 := by
  simp [prof, psi_eq_zero ht, f1]

lemma prof_eq_f2 {t : ℝ} (ht : 1 ≤ t) : prof t = 100 - (t - 5) ^ 2 := by
  simp [prof, psi_eq_one ht, f2]

lemma prof_contDiff : ContDiff ℝ ∞ prof := by
  have hpsi : ContDiff ℝ ∞ psi :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 2)
  have hf1 : ContDiff ℝ ∞ f1 :=
    contDiff_const.sub ((contDiff_id.add contDiff_const).pow 2)
  have hf2 : ContDiff ℝ ∞ f2 :=
    contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)
  exact ((contDiff_const.sub hpsi).mul hf1).add (hpsi.mul hf2)

lemma prof_continuous : Continuous prof :=
  prof_contDiff.continuous

lemma prof_le_100 (t : ℝ) : prof t ≤ 100 := by
  have h0 : 0 ≤ psi t := psi_nonneg t
  have h1 : 0 ≤ 1 - psi t := by linarith [psi_le_one t]
  have hf1 : f1 t ≤ 100 := by unfold f1; nlinarith
  have hf2 : f2 t ≤ 100 := by unfold f2; nlinarith
  unfold prof
  nlinarith

lemma prof_ge_64 {t : ℝ} (hl : -7 ≤ t) (hr : t ≤ 7) : 64 ≤ prof t := by
  by_cases h1 : t ≤ -1
  · rw [prof_eq_f1 h1]; nlinarith
  · by_cases h2 : 1 ≤ t
    · rw [prof_eq_f2 h2]; nlinarith
    · push Not at h1 h2
      have h0 : 0 ≤ psi t := psi_nonneg t
      have hm : 0 ≤ 1 - psi t := by linarith [psi_le_one t]
      have ha : 64 ≤ f1 t := by unfold f1; nlinarith
      have hb : 64 ≤ f2 t := by unfold f2; nlinarith
      unfold prof
      nlinarith

lemma prof_le_88 {t : ℝ} (hl : -(3 / 2 : ℝ) ≤ t) (hr : t ≤ 3 / 2) : prof t ≤ 88 := by
  by_cases h1 : t ≤ -1
  · rw [prof_eq_f1 h1]; nlinarith
  · by_cases h2 : 1 ≤ t
    · rw [prof_eq_f2 h2]; nlinarith
    · push Not at h1 h2
      have h0 : 0 ≤ psi t := psi_nonneg t
      have hm : 0 ≤ 1 - psi t := by linarith [psi_le_one t]
      have ha : f1 t ≤ 88 := by unfold f1; nlinarith
      have hb : f2 t ≤ 88 := by unfold f2; nlinarith
      unfold prof
      nlinarith

lemma prof_pos_of_Ioo {t : ℝ} (hl : -15 < t) (hr : t < 15) : 0 < prof t := by
  by_cases h1 : t ≤ -1
  · rw [prof_eq_f1 h1]; nlinarith
  · by_cases h2 : 1 ≤ t
    · rw [prof_eq_f2 h2]; nlinarith
    · push Not at h1 h2
      have := prof_ge_64 (by linarith) (by linarith)
      linarith

lemma prof_nonneg_of_Icc {t : ℝ} (hl : -15 ≤ t) (hr : t ≤ 15) : 0 ≤ prof t := by
  by_cases h1 : t ≤ -1
  · rw [prof_eq_f1 h1]; nlinarith
  · by_cases h2 : 1 ≤ t
    · rw [prof_eq_f2 h2]; nlinarith
    · push Not at h1 h2
      have := prof_ge_64 (by linarith) (by linarith)
      linarith

lemma mem_Icc_of_prof_nonneg {t : ℝ} (ht : 0 ≤ prof t) : -15 ≤ t ∧ t ≤ 15 := by
  constructor
  · by_contra h
    push Not at h
    have : prof t = 100 - (t + 5) ^ 2 := prof_eq_f1 (by linarith)
    nlinarith
  · by_contra h
    push Not at h
    have : prof t = 100 - (t - 5) ^ 2 := prof_eq_f2 (by linarith)
    nlinarith

lemma mem_S_iff {x : E3} : x ∈ S ↔ (x 1) ^ 2 + (x 2) ^ 2 = prof (x 0) := by
  simp [S, F, sub_eq_zero]

lemma coord_contDiff (i : Fin 3) : ContDiff ℝ ∞ (fun x : E3 => x i) := by
  exact (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff

lemma F_contDiff : ContDiff ℝ ∞ F :=
  (((coord_contDiff 1).pow 2).add ((coord_contDiff 2).pow 2)).sub
    (prof_contDiff.comp (coord_contDiff 0))

lemma F_continuous : Continuous F :=
  F_contDiff.continuous

lemma S_isCompact : IsCompact S := by
  have hclosed : IsClosed S := isClosed_eq F_continuous continuous_const
  have hsub : S ⊆ Metric.closedBall (0 : E3) 20 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hEq : (x 1) ^ 2 + (x 2) ^ 2 = prof (x 0) := mem_S_iff.mp hx
    have hnn : 0 ≤ prof (x 0) := by nlinarith
    have ⟨hl, hr⟩ := mem_Icc_of_prof_nonneg hnn
    have hle : prof (x 0) ≤ 100 := prof_le_100 (x 0)
    have hnsq : ‖x‖ ^ 2 ≤ 20 ^ 2 := by
      rw [norm_sq_eq]; nlinarith
    nlinarith [norm_nonneg x]
  exact (isCompact_closedBall (0 : E3) 20).of_isClosed_subset hclosed hsub

noncomputable def Phi (p : ℝ × ℝ) : E3 :=
  mk3 p.1 (Real.sqrt (prof p.1) * Real.cos p.2) (Real.sqrt (prof p.1) * Real.sin p.2)

lemma Phi_continuous : Continuous Phi := by
  have h1 : Continuous (fun p : ℝ × ℝ => p.1) := continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ => Real.sqrt (prof p.1) * Real.cos p.2) :=
    (Real.continuous_sqrt.comp (prof_continuous.comp continuous_fst)).mul
      (Real.continuous_cos.comp continuous_snd)
  have h3 : Continuous (fun p : ℝ × ℝ => Real.sqrt (prof p.1) * Real.sin p.2) :=
    (Real.continuous_sqrt.comp (prof_continuous.comp continuous_fst)).mul
      (Real.continuous_sin.comp continuous_snd)
  have hpi : Continuous (fun p : ℝ × ℝ =>
      ![p.1, Real.sqrt (prof p.1) * Real.cos p.2, Real.sqrt (prof p.1) * Real.sin p.2]) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact h1
    · exact h2
    · exact h3
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp hpi

lemma S_isConnected : IsConnected S := by
  let D : Set (ℝ × ℝ) := Set.Icc (-15 : ℝ) 15 ×ˢ Set.Icc (-Real.pi) Real.pi
  have hD : IsConnected D :=
    (isConnected_Icc (by norm_num : (-15 : ℝ) ≤ 15)).prod
      (isConnected_Icc (by linarith [Real.pi_pos]))
  have hEq : Phi '' D = S := by
    ext x
    constructor
    · rintro ⟨⟨t, θ⟩, ⟨⟨hl, hr⟩, _⟩, rfl⟩
      rw [mem_S_iff]
      simp only [Phi, mk3_0, mk3_1, mk3_2]
      have hnn : 0 ≤ prof t := prof_nonneg_of_Icc hl hr
      have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hsq : Real.sqrt (prof t) ^ 2 = prof t := Real.sq_sqrt hnn
      nlinarith
    · intro hx
      have hEqx : (x 1) ^ 2 + (x 2) ^ 2 = prof (x 0) := mem_S_iff.mp hx
      have hnn : 0 ≤ prof (x 0) := by nlinarith
      have hIcc : x 0 ∈ Set.Icc (-15 : ℝ) 15 := mem_Icc_of_prof_nonneg hnn
      by_cases h0 : prof (x 0) = 0
      · refine ⟨(x 0, 0), ⟨hIcc, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩⟩, ?_⟩
        apply ext3
        · rfl
        · simp only [Phi, mk3_1, h0, Real.sqrt_zero, zero_mul]; nlinarith
        · simp only [Phi, mk3_2, h0, Real.sqrt_zero, zero_mul]; nlinarith
      · let z : ℂ := ⟨x 1, x 2⟩
        have harg : z.arg ∈ Set.Icc (-Real.pi) Real.pi :=
          ⟨le_of_lt (Complex.neg_pi_lt_arg z), Complex.arg_le_pi z⟩
        have hnorm : ‖z‖ = Real.sqrt (prof (x 0)) := by
          rw [Complex.norm_def, Complex.normSq_apply]
          simp [z, ← sq, hEqx]
        refine ⟨(x 0, z.arg), ⟨hIcc, harg⟩, ?_⟩
        apply ext3
        · rfl
        · simp only [Phi, mk3_1, ← hnorm, Complex.norm_mul_cos_arg]; rfl
        · simp only [Phi, mk3_2, ← hnorm, Complex.norm_mul_sin_arg]; rfl
  rw [← hEq]
  exact hD.image Phi Phi_continuous.continuousOn

lemma F_hasFDerivAt (p : E3) :
    HasFDerivAt F
      ((2 * p 1) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) +
       (2 * p 2) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) -
       (deriv prof (p 0)) • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)) p := by
  have hd0 : HasFDerivAt (fun x : E3 => x 0)
      (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  have hd1 : HasFDerivAt (fun x : E3 => x 1)
      (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  have hd2 : HasFDerivAt (fun x : E3 => x 2)
      (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt
  have hsq1 : HasFDerivAt (fun x : E3 => (x 1) ^ 2)
      ((2 * p 1) • (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ)) p := by
    have h := hd1.pow 2
    simpa [pow_one, mul_comm, mul_smul] using h
  have hsq2 : HasFDerivAt (fun x : E3 => (x 2) ^ 2)
      ((2 * p 2) • (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ)) p := by
    have h := hd2.pow 2
    simpa [pow_one, mul_comm, mul_smul] using h
  have hprof : DifferentiableAt ℝ prof (p 0) :=
    (prof_contDiff.differentiable (by simp)).differentiableAt
  have hdp : HasFDerivAt (fun x : E3 => prof (x 0))
      ((deriv prof (p 0)) • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ)) p := by
    simpa [Function.comp_def] using hprof.hasDerivAt.comp_hasFDerivAt p hd0
  exact (hsq1.add hsq2).sub hdp

lemma deriv_prof_neg15 : deriv prof (-15) = 20 := by
  have hev : prof =ᶠ[𝓝 (-15 : ℝ)] f1 := by
    filter_upwards [Iio_mem_nhds (by norm_num : (-15 : ℝ) < -1)] with t ht
    exact prof_eq_f1 (le_of_lt ht)
  rw [hev.deriv_eq]
  have hd : HasDerivAt f1 (0 - 2 * ((-15 : ℝ) + 5) ^ 1 * (1 + 0)) (-15) := by
    unfold f1
    exact (hasDerivAt_const (-15 : ℝ) (100 : ℝ)).sub
      (((hasDerivAt_id (-15 : ℝ)).add (hasDerivAt_const _ _)).pow 2)
  rw [hd.deriv]
  norm_num

lemma deriv_prof_pos15 : deriv prof 15 = -20 := by
  have hev : prof =ᶠ[𝓝 (15 : ℝ)] f2 := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 15)] with t ht
    exact prof_eq_f2 (le_of_lt ht)
  rw [hev.deriv_eq]
  have hd : HasDerivAt f2 (0 - 2 * ((15 : ℝ) - 5) ^ 1 * (1 - 0)) 15 := by
    unfold f2
    exact (hasDerivAt_const (15 : ℝ) (100 : ℝ)).sub
      (((hasDerivAt_id (15 : ℝ)).sub (hasDerivAt_const _ _)).pow 2)
  rw [hd.deriv]
  norm_num

lemma S_isSmoothHypersurface : OMA.S_mo_315804.IsSmoothHypersurface S := by
  intro p hp
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ p, F, F_contDiff, ?_, ?_⟩
  · have hfd := (F_hasFDerivAt p).fderiv
    have hEq : (p 1) ^ 2 + (p 2) ^ 2 = prof (p 0) := mem_S_iff.mp hp
    have hnn : 0 ≤ prof (p 0) := by nlinarith
    have ⟨hl, hr⟩ := mem_Icc_of_prof_nonneg hnn
    intro hzero
    by_cases hneg : p 0 = -15
    · have hval := congrArg (fun L : E3 →L[ℝ] ℝ => L (mk3 1 0 0)) hzero
      rw [hfd] at hval
      simp [mk3_0, mk3_1, mk3_2, hneg, deriv_prof_neg15] at hval
    · by_cases hpos : p 0 = 15
      · have hval := congrArg (fun L : E3 →L[ℝ] ℝ => L (mk3 1 0 0)) hzero
        rw [hfd] at hval
        simp [mk3_0, mk3_1, mk3_2, hpos, deriv_prof_pos15] at hval
      · have hposP : 0 < prof (p 0) :=
          prof_pos_of_Ioo (lt_of_le_of_ne hl (Ne.symm hneg)) (lt_of_le_of_ne hr hpos)
        have h1 := congrArg (fun L : E3 →L[ℝ] ℝ => L (mk3 0 1 0)) hzero
        have h2 := congrArg (fun L : E3 →L[ℝ] ℝ => L (mk3 0 0 1)) hzero
        rw [hfd] at h1 h2
        simp [mk3_0, mk3_1, mk3_2] at h1 h2
        nlinarith
  · ext x; simp [S]

lemma plane_unit_normal (P : AffineSubspace ℝ E3) (hdim : Module.finrank ℝ P.direction = 2)
    {q : E3} (hq : q ∈ P) :
    ∃ w : E3, ‖w‖ = 1 ∧ ∀ x : E3, x ∈ P ↔ inner ℝ w x = inner ℝ w q := by
  have hsum := Submodule.finrank_add_finrank_orthogonal P.direction
  have hE3 : Module.finrank ℝ E3 = 3 := by simp [E3]
  have horth1 : Module.finrank ℝ P.directionᗮ = 1 := by omega
  obtain ⟨w0, hw0_ne, hw0_span⟩ := finrank_eq_one_iff'.mp horth1
  have hnw0 : ‖(w0 : E3)‖ ≠ 0 := norm_ne_zero_iff.mpr (by simpa using hw0_ne)
  let w : E3 := ‖(w0 : E3)‖⁻¹ • (w0 : E3)
  have hnw : ‖w‖ = 1 := by
    simp [w, norm_smul, inv_mul_cancel₀ hnw0]
  have hw_mem : w ∈ P.directionᗮ := P.directionᗮ.smul_mem _ w0.2
  refine ⟨w, hnw, fun x => ?_⟩
  rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hq x, vsub_eq_sub,
    ← Submodule.orthogonal_orthogonal P.direction, Submodule.mem_orthogonal]
  constructor
  · intro h
    have := h w hw_mem
    rw [inner_sub_right, sub_eq_zero] at this
    exact this
  · intro h u hu
    obtain ⟨a, ha⟩ := hw0_span ⟨u, hu⟩
    have hu_eq : u = (a * ‖(w0 : E3)‖) • w := by
      have ha' : a • (w0 : E3) = u := congrArg Subtype.val ha
      rw [← ha', mul_smul]
      simp [w, smul_smul, mul_inv_cancel₀ hnw0]
    rw [hu_eq, inner_smul_left, inner_sub_right, h, sub_self, mul_zero]

lemma abs_sub_five_signed (c w0 : ℝ) :
    let s : ℝ := if 0 ≤ c * w0 then 5 else -5
    |c - s * w0| = |(|c| - 5 * |w0|)| := by
  intro s
  by_cases h : 0 ≤ c * w0
  · simp only [s, h, ↓reduceIte]
    have hcw : c * w0 = |c| * |w0| := by rw [← abs_mul, abs_of_nonneg h]
    have hsq : (c - 5 * w0) ^ 2 = (|c| - 5 * |w0|) ^ 2 := by
      nlinarith [sq_abs c, sq_abs w0, hcw]
    nlinarith [sq_abs (c - 5 * w0), sq_abs (|c| - 5 * |w0|),
      abs_nonneg (c - 5 * w0), abs_nonneg (|c| - 5 * |w0|)]
  · push Not at h
    simp only [s, not_le.mpr h, ↓reduceIte]
    have hcw : c * w0 = -(|c| * |w0|) := by rw [← abs_mul, abs_of_neg h]; ring
    have hsq : (c - -5 * w0) ^ 2 = (|c| - 5 * |w0|) ^ 2 := by
      nlinarith [sq_abs c, sq_abs w0, hcw]
    nlinarith [sq_abs (c - -5 * w0), sq_abs (|c| - 5 * |w0|),
      abs_nonneg (c - -5 * w0), abs_nonneg (|c| - 5 * |w0|)]

lemma no_neck_case2 {w q : E3} {c rp : ℝ}
    (hdiam : ∀ x ∈ S, inner ℝ w x = c → ∀ y ∈ S, inner ℝ w y = c → dist x y < 1)
    (hqS : q ∈ S) (hqP : inner ℝ w q = c)
    (hql : -(3 / 2 : ℝ) ≤ q 0) (hqr : q 0 ≤ 3 / 2)
    (hrp_sq : rp ^ 2 = (w 1) ^ 2 + (w 2) ^ 2)
    (hc_abs : |c| ≤ 3 / 2 * |w 0| + 19 / 2 * rp)
    (hcase : 1 / 2 * |w 0| < rp) : False := by
  have hrp_pos : 0 < rp := lt_of_le_of_lt (by positivity) hcase
  have hrp_ne : rp ≠ 0 := ne_of_gt hrp_pos
  let s : ℝ := if 0 ≤ c * w 0 then 5 else -5
  have hs_abs : |s| = 5 := by by_cases h : 0 ≤ c * w 0 <;> simp [s, h]
  have hs_prof : prof s = 100 := by
    by_cases h : 0 ≤ c * w 0
    · simp only [s, h, ↓reduceIte]; rw [prof_eq_f2 (by norm_num)]; norm_num
    · simp only [s, h, ↓reduceIte]; rw [prof_eq_f1 (by norm_num)]; norm_num
  have hdiff_abs : |c - s * w 0| < 10 * rp := by
    rw [abs_sub_five_signed c (w 0), abs_lt]
    constructor <;> linarith [abs_nonneg c, abs_nonneg (w 0)]
  let lam : ℝ := (c - s * w 0) / rp ^ 2
  have hlam_sq : (lam * rp) ^ 2 < 100 := by
    have h1 : |lam * rp| < 10 := by
      have : lam * rp = (c - s * w 0) / rp := by simp only [lam]; field_simp
      rw [this, abs_div, abs_of_pos hrp_pos, div_lt_iff₀ hrp_pos]
      exact hdiff_abs
    rw [← sq_abs]
    nlinarith [abs_nonneg (lam * rp)]
  let mu : ℝ := Real.sqrt (100 - (lam * rp) ^ 2)
  have hmu_sq : mu ^ 2 = 100 - (lam * rp) ^ 2 := Real.sq_sqrt (by linarith)
  let u1 : ℝ := -w 2 / rp
  let u2 : ℝ := w 1 / rp
  have hu_sq : u1 ^ 2 + u2 ^ 2 = 1 := by
    have hr2 : rp ^ 2 ≠ 0 := pow_ne_zero 2 hrp_ne
    simp only [u1, u2]; field_simp; linarith
  have hu_orth : w 1 * u1 + w 2 * u2 = 0 := by simp only [u1, u2]; ring
  let y : E3 := mk3 s (lam * w 1 + mu * u1) (lam * w 2 + mu * u2)
  have hyS : y ∈ S := by
    rw [mem_S_iff]; simp only [y, mk3_0, mk3_1, mk3_2, hs_prof]
    calc (lam * w 1 + mu * u1) ^ 2 + (lam * w 2 + mu * u2) ^ 2
        = lam ^ 2 * ((w 1) ^ 2 + (w 2) ^ 2) + 2 * lam * mu * (w 1 * u1 + w 2 * u2) +
            mu ^ 2 * (u1 ^ 2 + u2 ^ 2) := by ring
      _ = (lam * rp) ^ 2 + 0 + (100 - (lam * rp) ^ 2) * 1 := by
          rw [← hrp_sq, hu_orth, hmu_sq, hu_sq]; ring
      _ = 100 := by ring
  have hyP : inner ℝ w y = c := by
    rw [inner_eq]; simp only [y, mk3_0, mk3_1, mk3_2]
    calc w 0 * s + w 1 * (lam * w 1 + mu * u1) + w 2 * (lam * w 2 + mu * u2)
        = s * w 0 + lam * ((w 1) ^ 2 + (w 2) ^ 2) + mu * (w 1 * u1 + w 2 * u2) := by ring
      _ = s * w 0 + (c - s * w 0) / rp ^ 2 * rp ^ 2 + 0 := by
          rw [← hrp_sq, hu_orth, mul_zero]
      _ = c := by
          have hr2 : rp ^ 2 ≠ 0 := pow_ne_zero 2 hrp_ne
          rw [div_mul_cancel₀ _ hr2]; ring
  have hd_lt : dist y q < 1 := hdiam y hyS hyP q hqS hqP
  have hd_ge : (7 / 2 : ℝ) ^ 2 ≤ dist y q ^ 2 := by
    rw [dist_sq_eq]; simp only [y, mk3_0]
    have hsq : |s - q 0| ≥ 7 / 2 := by
      have h1 : |s| - |q 0| ≤ |s - q 0| := abs_sub_abs_le_abs_sub s (q 0)
      have h2 : |q 0| ≤ 3 / 2 := abs_le.mpr ⟨hql, hqr⟩
      linarith
    have hsq2 : (7 / 2 : ℝ) ^ 2 ≤ (s - q 0) ^ 2 := by
      rw [← sq_abs (s - q 0)]; nlinarith
    nlinarith [sq_nonneg (y 1 - q 1), sq_nonneg (y 2 - q 2)]
  have h1 : dist y q ^ 2 < 1 := by nlinarith [hd_lt, dist_nonneg (x := y) (y := q)]
  linarith

lemma no_neck_case1 {w : E3} {c rp : ℝ}
    (hdiam : ∀ x ∈ S, inner ℝ w x = c → ∀ y ∈ S, inner ℝ w y = c → dist x y < 1)
    (hw_sq : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 1)
    (hrp_nn : 0 ≤ rp) (hrp_sq : rp ^ 2 = (w 1) ^ 2 + (w 2) ^ 2)
    (hc_abs : |c| ≤ 3 / 2 * |w 0| + 19 / 2 * rp)
    (hcase : rp ≤ 1 / 2 * |w 0|) : False := by
  have hw0_ne : w 0 ≠ 0 := by
    intro h0
    have hrp0 : rp = 0 := by rw [h0, abs_zero] at hcase; linarith
    nlinarith
  have hw0_pos : 0 < |w 0| := abs_pos.mpr hw0_ne
  let t0 : ℝ := c / w 0
  have ht0_abs : |t0| ≤ 7 := by
    have : |t0| = |c| / |w 0| := abs_div c (w 0)
    rw [this, div_le_iff₀ hw0_pos]
    nlinarith
  have ht0_bounds := abs_le.mp ht0_abs
  have hprof_ge : 64 ≤ prof t0 := prof_ge_64 ht0_bounds.1 ht0_bounds.2
  let u1 : ℝ := if rp = 0 then 1 else -w 2 / rp
  let u2 : ℝ := if rp = 0 then 0 else w 1 / rp
  have hu_sq : u1 ^ 2 + u2 ^ 2 = 1 := by
    by_cases hr0 : rp = 0
    · simp [u1, u2, hr0]
    · simp only [u1, u2, hr0, ↓reduceIte]
      have hr2 : rp ^ 2 ≠ 0 := pow_ne_zero 2 hr0
      field_simp
      linarith
  have hu_orth : w 1 * u1 + w 2 * u2 = 0 := by
    by_cases hr0 : rp = 0
    · have hw12 : (w 1) ^ 2 + (w 2) ^ 2 = 0 := by rw [← hrp_sq, hr0]; norm_num
      have hw1 : w 1 = 0 := by nlinarith
      have hw2 : w 2 = 0 := by nlinarith
      simp [hw1, hw2]
    · simp only [u1, u2, hr0, ↓reduceIte]; ring
  let rad : ℝ := Real.sqrt (prof t0)
  have hrad_sq : rad ^ 2 = prof t0 := Real.sq_sqrt (by linarith)
  let xP : E3 := mk3 t0 (rad * u1) (rad * u2)
  let xM : E3 := mk3 t0 (-rad * u1) (-rad * u2)
  have hxPS : xP ∈ S := by
    rw [mem_S_iff]; simp only [xP, mk3_0, mk3_1, mk3_2]
    calc (rad * u1) ^ 2 + (rad * u2) ^ 2 = rad ^ 2 * (u1 ^ 2 + u2 ^ 2) := by ring
      _ = prof t0 := by rw [hrad_sq, hu_sq, mul_one]
  have hxMS : xM ∈ S := by
    rw [mem_S_iff]; simp only [xM, mk3_0, mk3_1, mk3_2]
    calc (-rad * u1) ^ 2 + (-rad * u2) ^ 2 = rad ^ 2 * (u1 ^ 2 + u2 ^ 2) := by ring
      _ = prof t0 := by rw [hrad_sq, hu_sq, mul_one]
  have hxPP : inner ℝ w xP = c := by
    rw [inner_eq]; simp only [xP, mk3_0, mk3_1, mk3_2]
    calc w 0 * t0 + w 1 * (rad * u1) + w 2 * (rad * u2)
        = w 0 * (c / w 0) + rad * (w 1 * u1 + w 2 * u2) := by ring
      _ = c := by rw [mul_div_cancel₀ _ hw0_ne, hu_orth, mul_zero, add_zero]
  have hxMP : inner ℝ w xM = c := by
    rw [inner_eq]; simp only [xM, mk3_0, mk3_1, mk3_2]
    calc w 0 * t0 + w 1 * (-rad * u1) + w 2 * (-rad * u2)
        = w 0 * (c / w 0) - rad * (w 1 * u1 + w 2 * u2) := by ring
      _ = c := by rw [mul_div_cancel₀ _ hw0_ne, hu_orth, mul_zero, sub_zero]
  have hd_lt : dist xP xM < 1 := hdiam xP hxPS hxPP xM hxMS hxMP
  have hd_sq : dist xP xM ^ 2 = 4 * prof t0 := by
    rw [dist_sq_eq]; simp only [xP, xM, mk3_0, mk3_1, mk3_2]
    calc (t0 - t0) ^ 2 + (rad * u1 - -rad * u1) ^ 2 + (rad * u2 - -rad * u2) ^ 2
        = 4 * rad ^ 2 * (u1 ^ 2 + u2 ^ 2) := by ring
      _ = 4 * prof t0 := by rw [hrad_sq, hu_sq, mul_one]
  have h1 : dist xP xM ^ 2 < 1 := by nlinarith [hd_lt, dist_nonneg (x := xP) (y := xM)]
  linarith

lemma no_neck_lemma {w p q : E3} {c : ℝ} (hnw : ‖w‖ = 1)
    (hsub : ∀ x ∈ S, inner ℝ w x = c → dist x p < 1 / 2)
    (hqS : q ∈ S) (hqP : inner ℝ w q = c) :
    ¬ (-(3 / 2 : ℝ) ≤ q 0 ∧ q 0 ≤ 3 / 2) := by
  rintro ⟨hql, hqr⟩
  have hdiam : ∀ x ∈ S, inner ℝ w x = c → ∀ y ∈ S, inner ℝ w y = c → dist x y < 1 := by
    intro x hxS hxP y hyS hyP
    have h1 := hsub x hxS hxP
    have h2 := hsub y hyS hyP
    calc dist x y ≤ dist x p + dist p y := dist_triangle x p y
      _ = dist x p + dist y p := by rw [dist_comm p y]
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
  have hw_sq : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 1 := by
    have := norm_sq_eq w
    rw [hnw] at this
    linarith
  let rp : ℝ := Real.sqrt ((w 1) ^ 2 + (w 2) ^ 2)
  have hrp_nn : 0 ≤ rp := Real.sqrt_nonneg _
  have hrp_sq : rp ^ 2 = (w 1) ^ 2 + (w 2) ^ 2 := Real.sq_sqrt (by positivity)
  have hq_eq : (q 1) ^ 2 + (q 2) ^ 2 = prof (q 0) := mem_S_iff.mp hqS
  have hq_le : (q 1) ^ 2 + (q 2) ^ 2 ≤ 88 := by linarith [prof_le_88 hql hqr]
  have hcs : |w 1 * q 1 + w 2 * q 2| ≤ 19 / 2 * rp := by
    have h1 : (w 1 * q 1 + w 2 * q 2) ^ 2 ≤ ((w 1) ^ 2 + (w 2) ^ 2) * ((q 1) ^ 2 + (q 2) ^ 2) := by
      nlinarith [sq_nonneg (w 1 * q 2 - w 2 * q 1)]
    have h2 : (w 1 * q 1 + w 2 * q 2) ^ 2 ≤ (19 / 2 * rp) ^ 2 := by
      rw [mul_pow, hrp_sq]; nlinarith
    rw [← sq_abs] at h2
    nlinarith [abs_nonneg (w 1 * q 1 + w 2 * q 2)]
  have hc_eq : c = w 0 * q 0 + (w 1 * q 1 + w 2 * q 2) := by
    rw [← hqP, inner_eq]; ring
  have hc_abs : |c| ≤ 3 / 2 * |w 0| + 19 / 2 * rp := by
    have h1 : |c| ≤ |w 0 * q 0| + |w 1 * q 1 + w 2 * q 2| := by
      rw [hc_eq]; exact abs_add_le _ _
    have h2 : |w 0 * q 0| ≤ 3 / 2 * |w 0| := by
      rw [abs_mul]
      have hqa : |q 0| ≤ 3 / 2 := abs_le.mpr ⟨hql, hqr⟩
      nlinarith [abs_nonneg (w 0)]
    linarith
  by_cases hcase : rp ≤ 1 / 2 * |w 0|
  · exact no_neck_case1 hdiam hw_sq hrp_nn hrp_sq hc_abs hcase
  · push Not at hcase
    exact no_neck_case2 hdiam hqS hqP hql hqr hrp_sq hc_abs hcase

lemma basis_decomp_3d {w e1 v : E3} (hnw : ‖w‖ = 1) (hne1 : ‖e1‖ = 1)
    (hwe1 : inner ℝ w e1 = 0) (hwv : inner ℝ w v = 0) :
    let e2 : E3 := mk3 (w 1 * e1 2 - w 2 * e1 1) (w 2 * e1 0 - w 0 * e1 2)
      (w 0 * e1 1 - w 1 * e1 0)
    ‖e2‖ = 1 ∧ inner ℝ w e2 = 0 ∧ inner ℝ e1 e2 = 0 ∧
      v = (inner ℝ e1 v) • e1 + (inner ℝ e2 v) • e2 := by
  intro e2
  have hws : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 1 := by
    have := norm_sq_eq w; rw [hnw] at this; linarith
  have he1s : (e1 0) ^ 2 + (e1 1) ^ 2 + (e1 2) ^ 2 = 1 := by
    have := norm_sq_eq e1; rw [hne1] at this; linarith
  have hwe : w 0 * e1 0 + w 1 * e1 1 + w 2 * e1 2 = 0 := by
    rw [inner_eq] at hwe1; exact hwe1
  have hwvi : w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 := by
    rw [inner_eq] at hwv; exact hwv
  have hne2_sq : ‖e2‖ ^ 2 = 1 := by
    rw [norm_sq_eq]
    simp only [e2, mk3_0, mk3_1, mk3_2]
    nlinarith [hws, he1s, hwe, sq_nonneg (w 0 * e1 0 + w 1 * e1 1 + w 2 * e1 2)]
  have hne2 : ‖e2‖ = 1 := by nlinarith [norm_nonneg e2]
  have hwe2 : inner ℝ w e2 = 0 := by
    rw [inner_eq]; simp only [e2, mk3_0, mk3_1, mk3_2]; ring
  have he1e2 : inner ℝ e1 e2 = 0 := by
    rw [inner_eq]; simp only [e2, mk3_0, mk3_1, mk3_2]; ring
  refine ⟨hne2, hwe2, he1e2, ?_⟩
  let u : E3 := v - (inner ℝ e1 v) • e1 - (inner ℝ e2 v) • e2
  have hu_sq : ‖u‖ ^ 2 = 0 := by
    rw [norm_sq_eq]
    simp only [u, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_eq, e2, mk3_0, mk3_1, mk3_2]
    have key :
        ((v 0 - (e1 0 * v 0 + e1 1 * v 1 + e1 2 * v 2) * e1 0 -
            ((w 1 * e1 2 - w 2 * e1 1) * v 0 + (w 2 * e1 0 - w 0 * e1 2) * v 1 +
              (w 0 * e1 1 - w 1 * e1 0) * v 2) * (w 1 * e1 2 - w 2 * e1 1)) ^ 2 +
         (v 1 - (e1 0 * v 0 + e1 1 * v 1 + e1 2 * v 2) * e1 1 -
            ((w 1 * e1 2 - w 2 * e1 1) * v 0 + (w 2 * e1 0 - w 0 * e1 2) * v 1 +
              (w 0 * e1 1 - w 1 * e1 0) * v 2) * (w 2 * e1 0 - w 0 * e1 2)) ^ 2 +
         (v 2 - (e1 0 * v 0 + e1 1 * v 1 + e1 2 * v 2) * e1 2 -
            ((w 1 * e1 2 - w 2 * e1 1) * v 0 + (w 2 * e1 0 - w 0 * e1 2) * v 1 +
              (w 0 * e1 1 - w 1 * e1 0) * v 2) * (w 0 * e1 1 - w 1 * e1 0)) ^ 2) =
        ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) *
          (1 - ((w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2) * ((e1 0) ^ 2 + (e1 1) ^ 2 + (e1 2) ^ 2) +
            (w 0 * e1 0 + w 1 * e1 1 + w 2 * e1 2) ^ 2) +
        (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) ^ 2 * ((e1 0) ^ 2 + (e1 1) ^ 2 + (e1 2) ^ 2) +
        (e1 0 * v 0 + e1 1 * v 1 + e1 2 * v 2) ^ 2 *
          (((w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2) - 2 + ((e1 0) ^ 2 + (e1 1) ^ 2 + (e1 2) ^ 2)) -
        2 * (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) * (e1 0 * v 0 + e1 1 * v 1 + e1 2 * v 2) *
          (w 0 * e1 0 + w 1 * e1 1 + w 2 * e1 2) +
        ((w 1 * e1 2 - w 2 * e1 1) * v 0 + (w 2 * e1 0 - w 0 * e1 2) * v 1 +
          (w 0 * e1 1 - w 1 * e1 0) * v 2) ^ 2 *
          (((w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2) * ((e1 0) ^ 2 + (e1 1) ^ 2 + (e1 2) ^ 2) -
            (w 0 * e1 0 + w 1 * e1 1 + w 2 * e1 2) ^ 2 - 1) := by ring
    rw [key, hws, he1s, hwe, hwvi]
    ring
  have hu0 : u = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg u])
  have : v - ((inner ℝ e1 v) • e1 + (inner ℝ e2 v) • e2) = 0 := by
    rw [← sub_sub]; exact hu0
  exact sub_eq_zero.mp this

lemma norm_sq_lincomb {e1 e2 : E3} (hne1 : ‖e1‖ = 1) (hne2 : ‖e2‖ = 1)
    (he1e2 : inner ℝ e1 e2 = 0) (a b : ℝ) :
    ‖a • e1 + b • e2‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have he2e1 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, he1e2]
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hne1, hne2, he1e2, he2e1]
  ring

lemma ivt_cross {f : ℝ → ℝ} (hf : Continuous f) {a b t : ℝ}
    (hbet : (f a ≤ t ∧ t ≤ f b) ∨ (f b ≤ t ∧ t ≤ f a)) :
    ∃ s : ℝ, f s = t := by
  by_cases hab : a ≤ b
  · rcases hbet with h | h
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc hab hf.continuousOn h
      exact ⟨s, hs⟩
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hab hf.continuousOn h
      exact ⟨s, hs⟩
  · push Not at hab
    have hba : b ≤ a := le_of_lt hab
    rcases hbet with h | h
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc' hba hf.continuousOn h
      exact ⟨s, hs⟩
    · obtain ⟨s, _, hs⟩ := intermediate_value_Icc hba hf.continuousOn h
      exact ⟨s, hs⟩

lemma circle_section_of_side {P : AffineSubspace ℝ E3} {w q1 q2 : E3} {c : ℝ} (leftSide : Bool)
    (hnw : ‖w‖ = 1) (hP : ∀ x : E3, x ∈ P ↔ inner ℝ w x = c)
    (hq1 : q1 ∈ (P : Set E3) ∩ S) (hq2 : q2 ∈ (P : Set E3) ∩ S) (hne : q1 ≠ q2)
    (hdiam : ∀ x ∈ (P : Set E3) ∩ S, ∀ y ∈ (P : Set E3) ∩ S, dist x y < 1)
    (hno_neck : ∀ x ∈ (P : Set E3) ∩ S, ¬ (-(3 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 3 / 2))
    (hside1 : if leftSide then q1 0 < -(3 / 2 : ℝ) else (3 / 2 : ℝ) < q1 0) :
    OMA.S_mo_315804.IsRoundCircleIn P ((P : Set E3) ∩ S) := by
  let s : ℝ := if leftSide then -5 else 5
  let c0 : E3 := mk3 s 0 0
  have hsame_side : ∀ x ∈ (P : Set E3) ∩ S,
      if leftSide then x 0 < -(3 / 2 : ℝ) else (3 / 2 : ℝ) < x 0 := by
    intro x hx
    have hd : dist x q1 < 1 := hdiam x hx q1 hq1
    have hdx0 : |x 0 - q1 0| < 1 := by
      have hsq : (x 0 - q1 0) ^ 2 ≤ dist x q1 ^ 2 := by
        rw [dist_sq_eq]; nlinarith [sq_nonneg (x 1 - q1 1), sq_nonneg (x 2 - q1 2)]
      rw [← sq_abs] at hsq
      nlinarith [abs_nonneg (x 0 - q1 0), dist_nonneg (x := x) (y := q1)]
    have hnn := hno_neck x hx
    cases leftSide
    · simp only [Bool.false_eq_true, ↓reduceIte] at hside1 ⊢
      have := (abs_lt.mp hdx0).1
      by_contra h
      push Not at h
      exact hnn ⟨by linarith, h⟩
    · simp only [↓reduceIte] at hside1 ⊢
      have := (abs_lt.mp hdx0).2
      by_contra h
      push Not at h
      exact hnn ⟨h, by linarith⟩
  have hon_sphere : ∀ x : E3,
      (if leftSide then x 0 ≤ -1 else 1 ≤ x 0) → (x ∈ S ↔ dist x c0 ^ 2 = 100) := by
    intro x hx
    rw [mem_S_iff, dist_sq_eq]
    simp only [c0, mk3_0, mk3_1, mk3_2, sub_zero]
    cases leftSide
    · simp only [Bool.false_eq_true, ↓reduceIte, s] at hx ⊢
      rw [prof_eq_f2 hx]; constructor <;> intro h <;> linarith
    · simp only [↓reduceIte, s] at hx ⊢
      rw [prof_eq_f1 hx]; constructor <;> intro h <;> linarith
  have hws : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 1 := by
    have := norm_sq_eq w; rw [hnw] at this; linarith
  let d : ℝ := c - inner ℝ w c0
  let c' : E3 := c0 + d • w
  have hc'_mem : c' ∈ P := by
    rw [hP, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hnw]
    simp [d]
  have hpyth : ∀ x : E3, x ∈ P → dist x c0 ^ 2 = dist x c' ^ 2 + d ^ 2 := by
    intro x hx
    have hwx : inner ℝ w x = c := (hP x).mp hx
    rw [dist_sq_eq, dist_sq_eq]
    simp only [c', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [inner_eq] at hwx
    have hd_def : d = c - (w 0 * c0 0 + w 1 * c0 1 + w 2 * c0 2) := by
      simp only [d, inner_eq]
    have key :
        (x 0 - (c0 0 + d * w 0)) ^ 2 + (x 1 - (c0 1 + d * w 1)) ^ 2 +
          (x 2 - (c0 2 + d * w 2)) ^ 2 + d ^ 2 =
        (x 0 - c0 0) ^ 2 + (x 1 - c0 1) ^ 2 + (x 2 - c0 2) ^ 2 -
          2 * d * ((w 0 * x 0 + w 1 * x 1 + w 2 * x 2) -
            (w 0 * c0 0 + w 1 * c0 1 + w 2 * c0 2) - d) +
          d ^ 2 * ((w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 - 1) := by ring
    rw [key, hwx, hd_def, hws]
    ring
  have hside_le : ∀ x ∈ (P : Set E3) ∩ S, if leftSide then x 0 ≤ -1 else 1 ≤ x 0 := by
    intro x hx
    have h1 := hsame_side x hx
    cases leftSide
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢; linarith
    · simp only [↓reduceIte] at h1 ⊢; linarith
  have hq1_sph : dist q1 c0 ^ 2 = 100 := (hon_sphere q1 (hside_le q1 hq1)).mp hq1.2
  have hq2_sph : dist q2 c0 ^ 2 = 100 := (hon_sphere q2 (hside_le q2 hq2)).mp hq2.2
  have hq1_d : dist q1 c' ^ 2 = 100 - d ^ 2 := by linarith [hpyth q1 hq1.1]
  have hq2_d : dist q2 c' ^ 2 = 100 - d ^ 2 := by linarith [hpyth q2 hq2.1]
  have hr2_pos : 0 < 100 - d ^ 2 := by
    by_contra h
    push Not at h
    have h1 : dist q1 c' = 0 := by nlinarith [dist_nonneg (x := q1) (y := c')]
    have h2 : dist q2 c' = 0 := by nlinarith [dist_nonneg (x := q2) (y := c')]
    exact hne ((dist_eq_zero.mp h1).trans (dist_eq_zero.mp h2).symm)
  let r : ℝ := Real.sqrt (100 - d ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : r ^ 2 = 100 - d ^ 2 := Real.sq_sqrt (le_of_lt hr2_pos)
  refine ⟨c', hc'_mem, r, hr_pos, ?_⟩
  ext x
  constructor
  · intro hx
    refine ⟨hx.1, ?_⟩
    have hxs : dist x c0 ^ 2 = 100 := (hon_sphere x (hside_le x hx)).mp hx.2
    have hxd : dist x c' ^ 2 = r ^ 2 := by linarith [hpyth x hx.1]
    nlinarith [dist_nonneg (x := x) (y := c')]
  · rintro ⟨hxP, hxd⟩
    refine ⟨hxP, ?_⟩
    have hxsph : dist x c0 ^ 2 = 100 := by
      rw [hpyth x hxP, hxd, hr_sq]; ring
    have hside_x : if leftSide then x 0 ≤ -1 else 1 ≤ x 0 := by
      let e1 : E3 := r⁻¹ • (q1 - c')
      have hq1_dist : ‖q1 - c'‖ = r := by
        rw [← dist_eq_norm]; nlinarith [dist_nonneg (x := q1) (y := c')]
      have hne1 : ‖e1‖ = 1 := by
        simp [e1, norm_smul, abs_of_pos hr_pos, hq1_dist, inv_mul_cancel₀ (ne_of_gt hr_pos)]
      have hwe1 : inner ℝ w e1 = 0 := by
        simp only [e1, inner_smul_right, inner_sub_right, (hP q1).mp hq1.1, (hP c').mp hc'_mem,
          sub_self, mul_zero]
      have hwx : inner ℝ w (x - c') = 0 := by
        rw [inner_sub_right, (hP x).mp hxP, (hP c').mp hc'_mem, sub_self]
      obtain ⟨hne2, hwe2, he1e2, hv_eq⟩ := basis_decomp_3d hnw hne1 hwe1 hwx
      set e2 : E3 := mk3 (w 1 * e1 2 - w 2 * e1 1) (w 2 * e1 0 - w 0 * e1 2)
        (w 0 * e1 1 - w 1 * e1 0)
      let a : ℝ := inner ℝ e1 (x - c')
      let b : ℝ := inner ℝ e2 (x - c')
      have hab : a ^ 2 + b ^ 2 = r ^ 2 := by
        have hnorm : ‖x - c'‖ ^ 2 = a ^ 2 + b ^ 2 := by
          rw [hv_eq]; exact norm_sq_lincomb hne1 hne2 he1e2 a b
        rw [← dist_eq_norm, hxd] at hnorm
        linarith
      let z : ℂ := ⟨a, b⟩
      have hz_norm : ‖z‖ = r := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [z, ← sq, hab, Real.sqrt_sq (le_of_lt hr_pos)]
      let θ1 : ℝ := z.arg
      let γ : ℝ → E3 := fun θ => c' + (r * Real.cos θ) • e1 + (r * Real.sin θ) • e2
      have hγ_cont : Continuous (fun θ => γ θ 0) := by
        have : (fun θ => γ θ 0) =
            fun θ => c' 0 + r * Real.cos θ * e1 0 + r * Real.sin θ * e2 0 := by
          ext θ; simp [γ]
        rw [this]
        fun_prop
      have hγ0 : γ 0 = q1 := by
        simp only [γ, Real.cos_zero, mul_one, Real.sin_zero, mul_zero, zero_smul, add_zero, e1,
          smul_smul, mul_inv_cancel₀ (ne_of_gt hr_pos), one_smul, add_sub_cancel]
      have hγ1 : γ θ1 = x := by
        have ha_eq : r * Real.cos θ1 = a := by
          rw [← hz_norm]; exact Complex.norm_mul_cos_arg z
        have hb_eq : r * Real.sin θ1 = b := by
          rw [← hz_norm]; exact Complex.norm_mul_sin_arg z
        simp only [γ, ha_eq, hb_eq]
        rw [add_assoc, ← hv_eq, add_sub_cancel]
      have hγ_memP : ∀ θ : ℝ, γ θ ∈ P := by
        intro θ
        rw [hP]
        simp only [γ, inner_add_right, inner_smul_right, (hP c').mp hc'_mem, hwe1, hwe2,
          mul_zero, add_zero]
      have hγ_dist : ∀ θ : ℝ, dist (γ θ) c0 ^ 2 = 100 := by
        intro θ
        rw [hpyth (γ θ) (hγ_memP θ)]
        have hsub : γ θ - c' = (r * Real.cos θ) • e1 + (r * Real.sin θ) • e2 := by
          simp only [γ]; abel
        have h1 : dist (γ θ) c' ^ 2 = r ^ 2 := by
          rw [dist_eq_norm, hsub, norm_sq_lincomb hne1 hne2 he1e2]
          have hcs := Real.cos_sq_add_sin_sq θ
          nlinarith
        linarith
      have hcross : ∀ target : ℝ, (-(3 / 2 : ℝ) ≤ target ∧ target ≤ 3 / 2) →
          (if leftSide then target ≤ -1 else 1 ≤ target) →
          (γ 0 0 ≤ target ∧ target ≤ γ θ1 0) ∨ (γ θ1 0 ≤ target ∧ target ≤ γ 0 0) → False := by
        intro target htb htside hbetween
        obtain ⟨θs, hθs⟩ := ivt_cross hγ_cont hbetween
        have huS : γ θs ∈ S := (hon_sphere (γ θs) (by rw [hθs]; exact htside)).mpr (hγ_dist θs)
        exact hno_neck (γ θs) ⟨hγ_memP θs, huS⟩ (by rw [hθs]; exact htb)
      cases leftSide
      · simp only [Bool.false_eq_true, ↓reduceIte] at hside1 ⊢
        by_contra hx_bad
        push Not at hx_bad
        exact hcross (3 / 2) ⟨by norm_num, by norm_num⟩ (by norm_num)
          (Or.inr ⟨by rw [hγ1]; linarith, by rw [hγ0]; linarith⟩)
      · simp only [↓reduceIte] at hside1 ⊢
        by_contra hx_bad
        push Not at hx_bad
        exact hcross (-(3 / 2)) ⟨by norm_num, by norm_num⟩ (by norm_num)
          (Or.inl ⟨by rw [hγ0]; linarith, by rw [hγ1]; linarith⟩)
    exact (hon_sphere x hside_x).mpr hxsph

lemma S_localSectionsAreCircles : OMA.S_mo_315804.LocalSectionsAreCircles S := by
  intro p _hp
  refine ⟨Metric.ball p (1 / 2), Metric.ball_mem_nhds p (by norm_num), ?_⟩
  intro P hdim hsub hnt
  obtain ⟨q1, hq1, q2, hq2, hne⟩ := hnt
  obtain ⟨w, hnw, hP⟩ := plane_unit_normal P hdim hq1.1
  let c : ℝ := inner ℝ w q1
  have hP' : ∀ x : E3, x ∈ P ↔ inner ℝ w x = c := hP
  have hsub' : ∀ x ∈ S, inner ℝ w x = c → dist x p < 1 / 2 := by
    intro x hxS hxP
    exact Metric.mem_ball.mp (hsub ⟨(hP' x).mpr hxP, hxS⟩)
  have hno_neck : ∀ x ∈ (P : Set E3) ∩ S, ¬ (-(3 / 2 : ℝ) ≤ x 0 ∧ x 0 ≤ 3 / 2) := by
    intro x hx
    exact no_neck_lemma hnw hsub' hx.2 ((hP' x).mp hx.1)
  have hdiam : ∀ x ∈ (P : Set E3) ∩ S, ∀ y ∈ (P : Set E3) ∩ S, dist x y < 1 := by
    intro x hx y hy
    have h1 : dist x p < 1 / 2 := Metric.mem_ball.mp (hsub hx)
    have h2 : dist y p < 1 / 2 := Metric.mem_ball.mp (hsub hy)
    calc dist x y ≤ dist x p + dist p y := dist_triangle x p y
      _ = dist x p + dist y p := by rw [dist_comm p y]
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
  have hq1_nn := hno_neck q1 hq1
  by_cases hleft : q1 0 < -(3 / 2 : ℝ)
  · exact circle_section_of_side true hnw hP' hq1 hq2 hne hdiam hno_neck hleft
  · push Not at hleft
    have hright : (3 / 2 : ℝ) < q1 0 := by
      by_contra h
      push Not at h
      exact hq1_nn ⟨hleft, h⟩
    exact circle_section_of_side false hnw hP' hq1 hq2 hne hdiam hno_neck hright

lemma S_not_sphere : ¬ ∃ c : E3, ∃ r : ℝ, 0 < r ∧ S = Metric.sphere c r := by
  rintro ⟨c, r, _hr, hEq⟩
  have hA : mk3 (-15) 0 0 ∈ S := by
    rw [mem_S_iff]; simp only [mk3_0, mk3_1, mk3_2]; rw [prof_eq_f1 (by norm_num)]; norm_num
  have hB : mk3 15 0 0 ∈ S := by
    rw [mem_S_iff]; simp only [mk3_0, mk3_1, mk3_2]; rw [prof_eq_f2 (by norm_num)]; norm_num
  have hC : mk3 (-5) 10 0 ∈ S := by
    rw [mem_S_iff]; simp only [mk3_0, mk3_1, mk3_2]; rw [prof_eq_f1 (by norm_num)]; norm_num
  have hD : mk3 (-5) (-10) 0 ∈ S := by
    rw [mem_S_iff]; simp only [mk3_0, mk3_1, mk3_2]; rw [prof_eq_f1 (by norm_num)]; norm_num
  rw [hEq] at hA hB hC hD
  have dA : dist (mk3 (-15) 0 0) c ^ 2 = r ^ 2 := by rw [Metric.mem_sphere.mp hA]
  have dB : dist (mk3 15 0 0) c ^ 2 = r ^ 2 := by rw [Metric.mem_sphere.mp hB]
  have dC : dist (mk3 (-5) 10 0) c ^ 2 = r ^ 2 := by rw [Metric.mem_sphere.mp hC]
  have dD : dist (mk3 (-5) (-10) 0) c ^ 2 = r ^ 2 := by rw [Metric.mem_sphere.mp hD]
  rw [dist_sq_eq] at dA dB dC dD
  simp only [mk3_0, mk3_1, mk3_2] at dA dB dC dD
  have hc0 : c 0 = 0 := by linarith
  have hc1 : c 1 = 0 := by linarith
  nlinarith

end MO315804Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_315804.main) := by
  intro h
  exact MO315804Proof.S_not_sphere
    (h 3 (by norm_num) MO315804Proof.S MO315804Proof.S_isCompact MO315804Proof.S_isConnected
      MO315804Proof.S_isSmoothHypersurface MO315804Proof.S_localSectionsAreCircles)
