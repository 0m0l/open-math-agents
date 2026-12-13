import OMAStatements.S_mo_165318
import Mathlib

namespace OMA.Aux_mo165318

open OMA.S_mo_165318 MeasureTheory Set InnerProductSpace
open scoped Real

lemma point_eq (θ : ℝ) : point θ = Complex.exp (θ * Complex.I) := by
  simp [point, circleMap]

lemma norm_point (θ : ℝ) : ‖point θ‖ = 1 := by simp [point]

lemma exists_point {p : ℂ} (hp : ‖p‖ = 1) : ∃ θ, p = point θ := by
  refine ⟨Complex.arg p, ?_⟩
  rw [point_eq]
  have := Complex.norm_mul_exp_arg_mul_I p
  rw [hp] at this
  simpa using this.symm

lemma max_principle {U : ℂ → ℝ} (hc : Continuous U) (hh : HarmonicOnNhd U disk) {M : ℝ}
    (hb : ∀ θ, U (point θ) ≤ M) : ∀ z : ℂ, ‖z‖ ≤ 1 → U z ≤ M := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨z0, hz0, hz0M⟩ := hcon
  obtain ⟨p, hp, hpmax⟩ :=
    (isCompact_closedBall (0:ℂ) 1).exists_isMaxOn ⟨0, by simp⟩ hc.continuousOn
  have hpM : M < U p :=
    lt_of_lt_of_le hz0M (isMaxOn_iff.mp hpmax z0 (by simpa using hz0))
  have hpn : ‖p‖ < 1 := by
    rcases lt_or_eq_of_le (by simpa using hp : ‖p‖ ≤ 1) with h | h
    · exact h
    · obtain ⟨θ, rfl⟩ := exists_point h
      exact absurd (hb θ) (not_le.mpr hpM)
  have hh' : HarmonicOnNhd U (Metric.ball (0:ℂ) 1) := hh
  obtain ⟨F, hF, hFU⟩ := hh'.exists_analyticOnNhd_ball_re_eq
  have hd : DifferentiableOn ℂ (fun z => Complex.exp (F z)) (Metric.ball 0 1) :=
    (hF.differentiableOn).cexp
  have hpb : p ∈ Metric.ball (0:ℂ) 1 := by simpa using hpn
  have hm : IsMaxOn (norm ∘ fun z => Complex.exp (F z)) (Metric.ball 0 1) p := by
    intro z hz
    simp only [mem_setOf_eq, Function.comp, Complex.norm_exp]
    have e1 : (F z).re = U z := hFU hz
    have e2 : (F p).re = U p := hFU hpb
    rw [e1, e2]
    exact Real.exp_le_exp.mpr (isMaxOn_iff.mp hpmax z (Metric.ball_subset_closedBall hz))
  have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
    (convex_ball (0:ℂ) 1).isPreconnected Metric.isOpen_ball hd hpb hm
  have hU : ∀ z ∈ Metric.ball (0:ℂ) 1, U z = U p := by
    intro z hz
    have := hconst hz
    simp only [Function.comp, Complex.norm_exp] at this
    have e1 : (F z).re = U z := hFU hz
    have e2 : (F p).re = U p := hFU hpb
    simp only [Function.const] at this
    rw [e1, e2] at this
    exact Real.exp_injective this
  have hclosed : IsClosed {z | U z = U p} := isClosed_eq hc continuous_const
  have hsub := closure_minimal (fun z hz => hU z hz) hclosed
  rw [closure_ball (0:ℂ) one_ne_zero] at hsub
  have h1 : U (point 0) = U p := hsub (by simp [norm_point])
  linarith [hb 0]

lemma eq_closed {U V : ℂ → ℝ} (hUc : Continuous U) (hVc : Continuous V)
    (hUh : HarmonicOnNhd U disk) (hVh : HarmonicOnNhd V disk)
    (hb : ∀ θ, U (point θ) = V (point θ)) : ∀ z : ℂ, ‖z‖ ≤ 1 → U z = V z := by
  intro z hz
  have h1 : U z - V z ≤ 0 := max_principle (U := fun z => U z - V z) (hUc.sub hVc)
    (hUh.sub hVh) (M := 0) (fun θ => by simp [hb θ]) z hz
  have h2 : V z - U z ≤ 0 := max_principle (U := fun z => V z - U z) (hVc.sub hUc)
    (hVh.sub hUh) (M := 0) (fun θ => by simp [hb θ]) z hz
  linarith

lemma part1 : ∀ (u d e : ℝ → ℝ) (U V : ℂ → ℝ),
    SquareExtension u U d → SquareExtension u V e → d = e := by
  intro u d e U V ⟨hUc, hUh, hUt, hdc, hUd⟩ ⟨hVc, hVh, hVt, hec, hVd⟩
  have hEq : ∀ z : ℂ, ‖z‖ ≤ 1 → U z = V z :=
    eq_closed hUc hVc hUh hVh (fun θ => by
      have h1 : U (point θ) = u θ ^ 2 := hUt θ
      have h2 : V (point θ) = u θ ^ 2 := hVt θ
      rw [h1, h2])
  funext θ
  have hmem : ∀ r ∈ Icc (-1:ℝ) 1, ‖(r:ℂ) * point θ‖ ≤ 1 := by
    intro r hr
    simp only [norm_mul, norm_point, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨hr.1, hr.2⟩
  have h1 : HasDerivWithinAt (fun r : ℝ => V ((r:ℂ) * point θ)) (d θ) (Icc (-1) 1) 1 :=
    ((hUd θ).hasDerivWithinAt).congr (fun r hr => (hEq _ (hmem r hr)).symm)
      (hEq _ (hmem 1 (by simp))).symm
  exact (uniqueDiffOn_Icc (by norm_num) 1 (by simp)).eq_deriv _ h1 (hVd θ).hasDerivWithinAt

lemma key {τ : ℝ} (hτ : 0 < τ) {g u v : ℝ → ℝ} {U V : ℂ → ℝ} {d e : ℝ → ℝ}
    (hu : ∀ θ, u θ ∈ Icc (0:ℝ) 1) (hv : ∀ θ, v θ ∈ Icc (0:ℝ) 1)
    (hU : SquareExtension u U d) (hV : SquareExtension v V e)
    (hgu : ∀ θ, u θ + τ * d θ = g θ) (hgv : ∀ θ, v θ + τ * e θ = g θ) :
    ∀ θ, u θ ^ 2 ≤ v θ ^ 2 := by
  obtain ⟨hUc, hUh, hUt, hdc, hUd⟩ := hU
  obtain ⟨hVc, hVh, hVt, hec, hVd⟩ := hV
  have hWc : Continuous (fun z => U z - V z) := hUc.sub hVc
  have hWh : HarmonicOnNhd (fun z => U z - V z) disk := hUh.sub hVh
  obtain ⟨p, hp, hpmax⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn ⟨1, by simp⟩ hWc.continuousOn
  have hpn : ‖p‖ = 1 := by simpa using hp
  obtain ⟨θ0, rfl⟩ := exists_point hpn
  have hbd : ∀ θ, U (point θ) - V (point θ) ≤ U (point θ0) - V (point θ0) := fun θ =>
    isMaxOn_iff.mp hpmax _ (by simp [norm_point])
  have hle := max_principle hWc hWh hbd
  have hφ : HasDerivWithinAt (fun r : ℝ => U ((r:ℂ) * point θ0) - V ((r:ℂ) * point θ0))
      (d θ0 - e θ0) (Icc (-1) 1) 1 :=
    ((hUd θ0).sub (hVd θ0)).hasDerivWithinAt
  have hmax : IsMaxOn (fun r : ℝ => U ((r:ℂ) * point θ0) - V ((r:ℂ) * point θ0))
      (Icc (-1) 1) 1 := by
    rw [isMaxOn_iff]
    intro r hr
    have := hle ((r:ℂ) * point θ0) (by
      simp only [norm_mul, norm_point, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨hr.1, hr.2⟩)
    simpa using this
  have hy : (0:ℝ) - 1 ∈ posTangentConeAt (Icc (-1:ℝ) 1) 1 :=
    mem_posTangentConeAt_of_segment_subset
      ((convex_Icc (-1:ℝ) 1).segment_subset (by simp) (by simp))
  have hnn := hmax.localize.hasFDerivWithinAt_nonpos hφ.hasFDerivWithinAt hy
  have hde : 0 ≤ d θ0 - e θ0 := by simp at hnn; linarith
  have hvu : 0 ≤ v θ0 - u θ0 := by
    have := mul_nonneg hτ.le hde
    nlinarith [hgu θ0, hgv θ0]
  have hu0 := (hu θ0).1
  have hv0 := (hv θ0).1
  have h0 : U (point θ0) - V (point θ0) ≤ 0 := by
    have h1 : U (point θ0) = u θ0 ^ 2 := hUt θ0
    have h2 : V (point θ0) = v θ0 ^ 2 := hVt θ0
    rw [h1, h2]
    nlinarith [mul_nonneg hvu (add_nonneg hu0 hv0)]
  intro θ
  have h1 : U (point θ) = u θ ^ 2 := hUt θ
  have h2 : V (point θ) = v θ ^ 2 := hVt θ
  have := hbd θ
  rw [h1, h2] at this
  linarith

lemma part2 : ∀ τ > 0, ∀ g u v : ℝ → ℝ, IsResolvent τ g u → IsResolvent τ g v → u = v := by
  intro τ hτ g u v ⟨huc, hu, U, d, hU, hgu⟩ ⟨hvc, hv, V, e, hV, hgv⟩
  have h1 := key hτ hu hv hU hV hgu hgv
  have h2 := key hτ hv hu hV hU hgv hgu
  funext θ
  have h3 : u θ ^ 2 = v θ ^ 2 := le_antisymm (h1 θ) (h2 θ)
  exact (sq_eq_sq₀ (hu θ).1 (hv θ).1).1 h3

/-! Part 3: construction. -/

lemma re_pow_point (m : ℕ) (r θ : ℝ) :
    (((r:ℂ) * point θ) ^ m).re = r ^ m * Real.cos (m * θ) := by
  rw [mul_pow, point_eq, ← Complex.exp_nat_mul, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  congr 1
  have : (m:ℂ) * (θ * Complex.I) = ((m * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

def Uf (n : ℕ) (q0 q1 q2 q3 q4 : ℝ) (z : ℂ) : ℝ :=
  q0 + q1 * (z ^ n).re + q2 * (z ^ (2 * n)).re + q3 * (z ^ (3 * n)).re + q4 * (z ^ (4 * n)).re

noncomputable def Df (n : ℕ) (q1 q2 q3 q4 : ℝ) (θ : ℝ) : ℝ :=
  q1 * ((n:ℝ) * Real.cos ((n:ℝ) * θ)) + q2 * (((2 * n : ℕ) : ℝ) * Real.cos (((2 * n : ℕ) : ℝ) * θ))
  + q3 * (((3 * n : ℕ) : ℝ) * Real.cos (((3 * n : ℕ) : ℝ) * θ))
  + q4 * (((4 * n : ℕ) : ℝ) * Real.cos (((4 * n : ℕ) : ℝ) * θ))

lemma harm_re_pow (m : ℕ) (c : ℝ) (x : ℂ) : HarmonicAt (fun z : ℂ => c * (z ^ m).re) x := by
  have h : AnalyticAt ℂ (fun z : ℂ => z ^ m) x := by fun_prop
  have h2 : HarmonicAt (c • fun z : ℂ => (z ^ m).re) x := h.harmonicAt_re.const_smul
  exact h2

lemma ext_lemma (n : ℕ) (q0 q1 q2 q3 q4 : ℝ) (u : ℝ → ℝ) (hu : Continuous u)
    (h : ∀ θ, u θ ^ 2 = q0 + q1 * Real.cos ((n:ℝ) * θ) + q2 * Real.cos (((2 * n : ℕ) : ℝ) * θ)
      + q3 * Real.cos (((3 * n : ℕ) : ℝ) * θ) + q4 * Real.cos (((4 * n : ℕ) : ℝ) * θ)) :
    SquareExtension u (Uf n q0 q1 q2 q3 q4) (Df n q1 q2 q3 q4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Uf; fun_prop
  · intro x _
    have := (((((harmonicAt_const (E := ℂ) q0).add (harm_re_pow n q1 x)).add
      (harm_re_pow (2 * n) q2 x)).add (harm_re_pow (3 * n) q3 x)).add
      (harm_re_pow (4 * n) q4 x))
    exact this
  · intro θ
    have e := fun m : ℕ => by simpa using re_pow_point m 1 θ
    show Uf n q0 q1 q2 q3 q4 (point θ) = _
    rw [h θ]
    unfold Uf
    rw [e n, e (2 * n), e (3 * n), e (4 * n)]
  · unfold Df; fun_prop
  · intro θ
    have h1 : ∀ (m : ℕ) (c : ℝ), HasDerivAt (fun r : ℝ => r ^ m * c) ((m:ℝ) * c) 1 := fun m c => by
      simpa using (hasDerivAt_pow m (1:ℝ)).mul_const c
    have key := ((((((hasDerivAt_const (1:ℝ) q0).add
      ((h1 n (Real.cos ((n:ℝ) * θ))).const_mul q1)).add
      ((h1 (2 * n) (Real.cos (((2 * n : ℕ) : ℝ) * θ))).const_mul q2)).add
      ((h1 (3 * n) (Real.cos (((3 * n : ℕ) : ℝ) * θ))).const_mul q3)).add
      ((h1 (4 * n) (Real.cos (((4 * n : ℕ) : ℝ) * θ))).const_mul q4)))
    have hf : (fun r : ℝ => Uf n q0 q1 q2 q3 q4 ((r:ℂ) * point θ)) = fun r : ℝ =>
        q0 + q1 * (r ^ n * Real.cos ((n:ℝ) * θ)) + q2 * (r ^ (2 * n) * Real.cos (((2 * n : ℕ) : ℝ) * θ))
        + q3 * (r ^ (3 * n) * Real.cos (((3 * n : ℕ) : ℝ) * θ))
        + q4 * (r ^ (4 * n) * Real.cos (((4 * n : ℕ) : ℝ) * θ)) := by
      funext r
      unfold Uf
      rw [re_pow_point, re_pow_point, re_pow_point, re_pow_point]
    rw [hf]
    exact key.congr_deriv (by unfold Df; ring)

lemma cos_forms (n : ℕ) (θ : ℝ) :
    Real.cos (((2 * n : ℕ) : ℝ) * θ) = 2 * Real.cos ((n:ℝ) * θ) ^ 2 - 1 ∧
    Real.cos (((3 * n : ℕ) : ℝ) * θ) = 4 * Real.cos ((n:ℝ) * θ) ^ 3 - 3 * Real.cos ((n:ℝ) * θ) ∧
    Real.cos (((4 * n : ℕ) : ℝ) * θ) =
      8 * Real.cos ((n:ℝ) * θ) ^ 4 - 8 * Real.cos ((n:ℝ) * θ) ^ 2 + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have : ((2 * n : ℕ) : ℝ) * θ = 2 * ((n:ℝ) * θ) := by push_cast; ring
    rw [this, Real.cos_two_mul]
  · have : ((3 * n : ℕ) : ℝ) * θ = 3 * ((n:ℝ) * θ) := by push_cast; ring
    rw [this, Real.cos_three_mul]
  · have : ((4 * n : ℕ) : ℝ) * θ = 2 * (2 * ((n:ℝ) * θ)) := by push_cast; ring
    rw [this, Real.cos_two_mul, Real.cos_two_mul]
    ring

noncomputable def uF (n : ℕ) (θ : ℝ) : ℝ := 1/2 + 1/4 * Real.cos ((n:ℝ) * θ)
noncomputable def vF (n : ℕ) (θ : ℝ) : ℝ := 1/2 + 1/8 * Real.cos ((n:ℝ) * θ)
noncomputable def gF (n : ℕ) (θ : ℝ) : ℝ :=
  15/32 + 3/8 * Real.cos ((n:ℝ) * θ) + 1/16 * Real.cos ((n:ℝ) * θ) ^ 2

lemma uF_cont (n : ℕ) : Continuous (uF n) := by unfold uF; fun_prop
lemma vF_cont (n : ℕ) : Continuous (vF n) := by unfold vF; fun_prop
lemma gF_cont (n : ℕ) : Continuous (gF n) := by unfold gF; fun_prop

lemma uF_ext (n : ℕ) : SquareExtension (uF n) (Uf n (9/32) (1/4) (1/32) 0 0)
    (Df n (1/4) (1/32) 0 0) := by
  apply ext_lemma _ _ _ _ _ _ _ (uF_cont n)
  intro θ
  obtain ⟨h2, h3, h4⟩ := cos_forms n θ
  rw [h2, h3, h4]; unfold uF; ring

lemma vF_ext (n : ℕ) : SquareExtension (vF n) (Uf n (33/128) (1/8) (1/128) 0 0)
    (Df n (1/8) (1/128) 0 0) := by
  apply ext_lemma _ _ _ _ _ _ _ (vF_cont n)
  intro θ
  obtain ⟨h2, h3, h4⟩ := cos_forms n θ
  rw [h2, h3, h4]; unfold vF; ring

lemma gF_ext (n : ℕ) : SquareExtension (gF n) (Uf n (657/2048) (99/256) (13/128) (3/256) (1/2048))
    (Df n (99/256) (13/128) (3/256) (1/2048)) := by
  apply ext_lemma _ _ _ _ _ _ _ (gF_cont n)
  intro θ
  obtain ⟨h2, h3, h4⟩ := cos_forms n θ
  rw [h2, h3, h4]; unfold gF; ring

lemma cos_bd (x : ℝ) : -1 ≤ Real.cos x ∧ Real.cos x ≤ 1 := ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩

lemma uF_mem (n : ℕ) (θ : ℝ) : uF n θ ∈ Icc (0:ℝ) 1 := by
  obtain ⟨a, b⟩ := cos_bd ((n:ℝ) * θ)
  unfold uF; constructor <;> linarith

lemma vF_mem (n : ℕ) (θ : ℝ) : vF n θ ∈ Icc (0:ℝ) 1 := by
  obtain ⟨a, b⟩ := cos_bd ((n:ℝ) * θ)
  unfold vF; constructor <;> linarith

lemma gF_mem (n : ℕ) (θ : ℝ) : gF n θ ∈ Icc (0:ℝ) 1 := by
  obtain ⟨a, b⟩ := cos_bd ((n:ℝ) * θ)
  unfold gF; constructor <;> nlinarith

lemma res_u (n : ℕ) (hn : 0 < n) :
    IsResolvent (1 / (2 * (n:ℝ))) (gF n) (uF n) := by
  refine ⟨uF_cont n, uF_mem n, _, _, uF_ext n, ?_⟩
  intro θ
  have hn' : (n:ℝ) ≠ 0 := by positivity
  obtain ⟨h2, h3, h4⟩ := cos_forms n θ
  unfold Df uF gF
  rw [h2, h3, h4]
  push_cast
  field_simp
  ring

lemma res_v (n : ℕ) (hn : 0 < n) :
    IsResolvent (4 * (1 / (2 * (n:ℝ)))) (gF n) (vF n) := by
  refine ⟨vF_cont n, vF_mem n, _, _, vF_ext n, ?_⟩
  intro θ
  have hn' : (n:ℝ) ≠ 0 := by positivity
  obtain ⟨h2, h3, h4⟩ := cos_forms n θ
  unfold Df vF gF
  rw [h2, h3, h4]
  push_cast
  field_simp
  ring

lemma int_cos_sq (n : ℕ) (hn : 0 < n) :
    ∫ θ in (0:ℝ)..2 * π, Real.cos ((n:ℝ) * θ) ^ 2 = π := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) (2 * π),
      HasDerivAt (fun θ : ℝ => θ / 2 + Real.sin (2 * n * θ) / (4 * n))
        (Real.cos ((n:ℝ) * x) ^ 2) x := by
    intro x _
    have h1 := ((hasDerivAt_id x).div_const 2).add
      ((((hasDerivAt_id x).const_mul (2 * (n:ℝ))).sin).div_const (4 * n))
    refine h1.congr_deriv ?_
    have h2 : 2 * (n:ℝ) * x = 2 * (n * x) := by ring
    simp only [id]
    rw [Real.cos_sq ((n:ℝ) * x), h2]
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  have : Real.sin (2 * n * (2 * π)) = 0 := by
    have : (2 * (n:ℝ) * (2 * π)) = ((4 * n : ℕ) : ℝ) * π := by push_cast; ring
    rw [this]; exact Real.sin_nat_mul_pi _
  simp [this]

lemma lower_bd (n : ℕ) (hn : 0 < n) :
    π / 8 ≤ boundaryNorm (fun θ => uF n θ - vF n θ) := by
  unfold boundaryNorm
  have h1 : ∫ θ in (0:ℝ)..2 * π, (1/8 : ℝ) * Real.cos ((n:ℝ) * θ) ^ 2 = π / 8 := by
    rw [intervalIntegral.integral_const_mul, int_cos_sq n hn]; ring
  rw [← h1]
  apply intervalIntegral.integral_mono_on (by positivity)
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable
    unfold uF vF; fun_prop
  · intro θ _
    obtain ⟨a, b⟩ := cos_bd ((n:ℝ) * θ)
    show (1/8:ℝ) * Real.cos ((n:ℝ) * θ) ^ 2 ≤ |uF n θ - vF n θ|
    have : uF n θ - vF n θ = 1/8 * Real.cos ((n:ℝ) * θ) := by unfold uF vF; ring
    rw [this, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/8)]
    have hab : |Real.cos ((n:ℝ) * θ)| ≤ 1 := abs_le.mpr ⟨a, b⟩
    nlinarith [mul_nonneg (abs_nonneg (Real.cos ((n:ℝ) * θ))) (sub_nonneg.mpr hab),
      sq_abs (Real.cos ((n:ℝ) * θ))]

lemma gnorm_le (n : ℕ) : boundaryNorm (gF n) ≤ 2 * π := by
  unfold boundaryNorm
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * π)
    (f := fun θ => |gF n θ|) (C := 1) (by
      intro x _
      rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg (gF_mem n x).1]
      exact (gF_mem n x).2)
  rw [Real.norm_eq_abs] at this
  have h2 : |(2 * π - 0)| = 2 * π := by
    rw [sub_zero]; exact abs_of_pos (by positivity)
  rw [h2] at this
  linarith [le_abs_self (∫ θ in (0:ℝ)..2 * π, |gF n θ|)]

lemma part3 : ¬ ∃ M : ℝ, 0 ≤ M ∧ ∃ L : ℝ → ℝ, Monotone L ∧
      (∀ r ≥ 0, 0 ≤ L r) ∧ ∀ τ > 0, ∀ g u v : ℝ → ℝ, Admissible g →
        IsResolvent τ g u → IsResolvent (4 * τ) g v →
          boundaryNorm (fun θ => u θ - v θ) ≤ τ * M * L (boundaryNorm g) := by
  rintro ⟨M, hM, L, hmono, hL0, hmain⟩
  set K := L (2 * π) with hK
  have hK0 : 0 ≤ K := hL0 _ (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * M * K / π)
  have hnpos : 0 < n := by
    have : (0:ℝ) ≤ 4 * M * K / π := by positivity
    exact_mod_cast lt_of_le_of_lt this hn
  have hnr : (0:ℝ) < n := by exact_mod_cast hnpos
  have hτ : (0:ℝ) < 1 / (2 * (n:ℝ)) := by positivity
  have hadm : Admissible (gF n) := ⟨gF_cont n, gF_mem n, _, _, gF_ext n⟩
  have h := hmain _ hτ (gF n) (uF n) (vF n) hadm (res_u n hnpos) (res_v n hnpos)
  have hL : L (boundaryNorm (gF n)) ≤ K := hmono (gnorm_le n)
  have hlow := lower_bd n hnpos
  have h2 : 1 / (2 * (n:ℝ)) * M * L (boundaryNorm (gF n)) ≤ 1 / (2 * (n:ℝ)) * M * K :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  have h3 : π / 8 ≤ 1 / (2 * (n:ℝ)) * M * K := by linarith
  have h4 : 4 * M * K < n * π := by
    have := (div_lt_iff₀ Real.pi_pos).mp hn
    exact this
  have h5 : 1 / (2 * (n:ℝ)) * M * K * (2 * n) = M * K := by field_simp
  have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : (0:ℝ) ≤ 2 * n)
  rw [h5] at h6
  nlinarith [Real.pi_pos]

end OMA.Aux_mo165318

theorem OMA.solution : type_of% @OMA.S_mo_165318.main :=
  ⟨OMA.Aux_mo165318.part1, OMA.Aux_mo165318.part2, OMA.Aux_mo165318.part3⟩
