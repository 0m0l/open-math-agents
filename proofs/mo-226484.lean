import OMAStatements.S_mo_226484

/-!
An isolated atom carries the eigenvalue one. On the remaining convergent
sequence the operator is half the backward shift. Geometric atom weights
make that shift contractive in L¹, where truncated geometric sequences are
approximate eigenvectors for every real spectral parameter in (0, 1).
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace OMA.S_mo_226484

noncomputable section

private abbrev X := Unit ⊕ OnePoint ℕ
private abbrev Cx := C(X, ℂ)
private abbrev EndC := Cx →L[ℂ] Cx

local instance : MeasurableSpace X := borel X
local instance : BorelSpace X := ⟨rfl⟩

private def point : X := Sum.inl ()
private def tail (n : ℕ) : X := Sum.inr (n : OnePoint ℕ)

private def atom : ℕ → X
  | 0 => point
  | n + 1 => tail n

private def q : ℝ≥0∞ := (2 : ℝ≥0∞)⁻¹

private def μ : Measure X :=
  Measure.sum fun n : ℕ => q ^ (n + 1) • Measure.dirac (atom n)

private theorem integral_atoms (g : X → ℝ≥0∞) :
    (∫⁻ x, g x ∂μ) = ∑' n : ℕ, q ^ (n + 1) * g (atom n) := by
  simp [μ, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]

local instance : IsProbabilityMeasure μ := by
  constructor
  rw [← lintegral_one, integral_atoms]
  simp [q, ENNReal.tsum_geometric_add_one]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

private abbrev J : Cx →L[ℂ] Lp ℂ 1 μ := ContinuousMap.toLp 1 μ ℂ

private theorem coord_norm (f : Cx) :
    ‖J f‖ = (∑' n : ℕ, q ^ (n + 1) * ‖f (atom n)‖ₑ).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℂ) μ f),
    eLpNorm_one_eq_lintegral_enorm, integral_atoms]

private theorem coord_ne_top (f : Cx) :
    (∑' n : ℕ, q ^ (n + 1) * ‖f (atom n)‖ₑ) ≠ ∞ := by
  rw [← integral_atoms (fun x => ‖f x‖ₑ), ← eLpNorm_one_eq_lintegral_enorm]
  exact (f.memLp (p := 1) μ ℂ).eLpNorm_ne_top

private theorem single_coord (f : Cx) (n : ℕ) :
    (q ^ (n + 1) * ‖f (atom n)‖ₑ).toReal ≤ ‖J f‖ := by
  rw [coord_norm]
  exact ENNReal.toReal_mono (coord_ne_top f) (ENNReal.le_tsum n)

private def paste (a : ℂ) (g : C(OnePoint ℕ, ℂ)) : Cx :=
  ⟨Sum.elim (fun _ => a) g, continuous_sum_dom.mpr ⟨continuous_const, g.continuous⟩⟩

private def shift : C(OnePoint ℕ, OnePoint ℕ) :=
  ⟨OnePoint.map Nat.succ, by
    apply (OnePoint.continuous_iff_from_nat _).2
    have h := (OnePoint.continuous_iff_from_nat (id : OnePoint ℕ → OnePoint ℕ)).1 continuous_id
    exact h.comp (tendsto_add_atTop_nat 1)⟩

private def P : EndC :=
  LinearMap.mkContinuous
    { toFun f := paste (f point) 0
      map_add' f g := by ext x; cases x <;> simp [paste]
      map_smul' c f := by ext x; cases x <;> simp [paste] }
    1 (by
      intro f
      simp only [one_mul]
      apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
      intro x
      cases x with
      | inl u => exact f.norm_coe_le_norm point
      | inr x => simp [paste])

private def V : EndC :=
  LinearMap.mkContinuous
    { toFun f := paste 0 ((1 / 2 : ℂ) • f.comp ((⟨Sum.inr, continuous_inr⟩ : C(OnePoint ℕ, X)).comp shift))
      map_add' f g := by ext x; cases x <;> simp [paste]
      map_smul' c f := by
        ext x
        cases x with
        | inl u => simp [paste]
        | inr x => simp [paste]; ring }
    (1 / 2) (by
      intro f
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      cases x with
      | inl u => simp [paste]
      | inr x =>
        change ‖(1 / 2 : ℂ) * f (Sum.inr (shift x))‖ ≤ _
        rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (by norm_num))

private def T : EndC := P + V
private def e : Cx := paste 1 0

@[simp] private lemma P_left (f : Cx) (u : Unit) : P f (Sum.inl u) = f point := rfl
@[simp] private lemma P_right (f : Cx) (x : OnePoint ℕ) : P f (Sum.inr x) = 0 := rfl
@[simp] private lemma V_left (f : Cx) (u : Unit) : V f (Sum.inl u) = 0 := rfl
@[simp] private lemma V_right (f : Cx) (x : OnePoint ℕ) :
    V f (Sum.inr x) = (1 / 2 : ℂ) * f (Sum.inr (shift x)) := rfl
@[simp] private lemma T_left (f : Cx) (u : Unit) : T f (Sum.inl u) = f point := by
  simp [T]
@[simp] private lemma T_right (f : Cx) (x : OnePoint ℕ) :
    T f (Sum.inr x) = (1 / 2 : ℂ) * f (Sum.inr (shift x)) := by simp [T]
@[simp] private lemma T_tail (f : Cx) (n : ℕ) :
    T f (tail n) = (1 / 2 : ℂ) * f (tail (n + 1)) := by rw [tail, T_right]; rfl

private theorem V_bound : ‖V‖ ≤ 1 / 2 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

private theorem positive_T (f : Cx) (hf : Nonnegative f) : Nonnegative (T f) := by
  intro x
  cases x with
  | inl u => simpa using hf point
  | inr x =>
    obtain ⟨h₁, h₂⟩ := hf (Sum.inr (shift x))
    have hh : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [T_right, hh]
    simp [Complex.mul_re, Complex.mul_im, h₂, h₁]

private theorem fixed_e : T e = e := by
  ext x
  cases x <;> simp [point, e, paste]

private theorem fixed_line (f : Cx) (h : T f = f) : ∃ c : ℂ, f = c • e := by
  have hV : V f = f - P f := by
    have h' : P f + V f = f := h
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using h'
  have hVP : V (P f) = 0 := by ext x; cases x <;> simp
  have hy : V (f - P f) = f - P f := by rw [map_sub, hVP, sub_zero, hV]
  have hb := V.le_opNorm (f - P f)
  rw [hy] at hb
  have hh := mul_le_mul_of_nonneg_right V_bound (norm_nonneg (f - P f))
  have hz : f - P f = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (f - P f)])
  refine ⟨f point, (sub_eq_zero.mp hz).trans ?_⟩
  ext x
  cases x <;> simp [e, paste]

private theorem unit_projection (z : ℂ) (hz : z ≠ 0) (h1 : z ≠ 1) :
    IsUnit ((1 : EndC) - z⁻¹ • P) := by
  refine ⟨⟨_, (1 : EndC) + (z - 1)⁻¹ • P, ?_, ?_⟩, rfl⟩
  all_goals
    apply ContinuousLinearMap.ext
    intro f
    apply ContinuousMap.ext
    intro x
    cases x with
    | inl u =>
      simp [point]
      field_simp
      ring
    | inr x => simp

private theorem spectral_gap (z : ℂ) (hz : z ∈ spectrum ℂ T) (h1 : z ≠ 1) :
    ‖z‖ ≤ 1 / 2 := by
  by_contra! h
  have h0 : z ≠ 0 := by intro hz; rw [hz, norm_zero] at h; linarith
  have hv : IsUnit (algebraMap ℂ EndC z - V) :=
    spectrum.mem_resolventSet_iff.mp <|
      spectrum.mem_resolventSet_of_norm_lt (a := V) (k := z) (V_bound.trans_lt h)
  have heq : (algebraMap ℂ EndC z - V) * (1 - z⁻¹ • P) =
      algebraMap ℂ EndC z - T := by
    apply ContinuousLinearMap.ext
    intro f
    apply ContinuousMap.ext
    intro x
    cases x with
    | inl u =>
      simp [T, point, Algebra.algebraMap_eq_smul_one]
      field_simp
    | inr x => simp [T, Algebra.algebraMap_eq_smul_one]
  exact spectrum.mem_iff.mp hz (heq ▸ hv.mul (unit_projection z h0 h1))

set_option maxHeartbeats 550000 in
private theorem contract_J (f : Cx) : ‖J (T f)‖ ≤ ‖J f‖ := by
  rw [coord_norm, coord_norm]
  apply ENNReal.toReal_mono (coord_ne_top f)
  have hsplit (g : ℕ → ℝ≥0∞) : (∑' n, g n) = g 0 + ∑' n, g (n + 1) :=
    tsum_eq_zero_add' (show Summable (fun n : ℕ => g (n + 1)) from ENNReal.summable)
  rw [hsplit (fun n => q ^ (n + 1) * ‖T f (atom n)‖ₑ),
    hsplit (fun n => q ^ (n + 1) * ‖f (atom n)‖ₑ)]
  apply add_le_add
  · simp [atom, point]
  · calc
      (∑' n : ℕ, q ^ (n + 1 + 1) * ‖T f (atom (n + 1))‖ₑ) =
          ∑' n : ℕ, q ^ (n + 1 + 1 + 1) * ‖f (atom (n + 1 + 1))‖ₑ := by
        apply tsum_congr
        intro n
        simp only [atom, T_tail, enorm_mul, pow_succ]
        have hq : ‖(1 / 2 : ℂ)‖ₑ = q := by
          rw [← ofReal_norm]
          norm_num [q, ENNReal.ofReal_div_of_pos]
        rw [hq]
        ac_rfl
      _ ≤ ∑' n : ℕ, q ^ (n + 1 + 1) * ‖f (atom (n + 1))‖ₑ := by
        exact ENNReal.tsum_comp_le_tsum_of_injective Nat.succ_injective _

private def S : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ :=
  (J.toLinearMap.comp T.toLinearMap).extendOfNorm J.toLinearMap

private theorem extend_J (f : Cx) : S (J f) = J (T f) := by
  have hd : DenseRange J := ContinuousMap.toLp_denseRange (p := 1) ℂ μ ℂ (by simp)
  exact LinearMap.extendOfNorm_eq hd ⟨1, fun f => by simpa using contract_J f⟩ f

private def truncate (r : ℝ) (N : ℕ) : Cx :=
  paste 0 (OnePoint.continuousMapMkNat
    (fun n => if n ≤ N then (2 * (r : ℂ)) ^ n else 0) 0 (by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop (N + 1)] with n hn
      simp [show ¬ n ≤ N by omega]))

@[simp] private theorem truncate_tail (r : ℝ) (N n : ℕ) :
    truncate r N (tail n) = if n ≤ N then (2 * (r : ℂ)) ^ n else 0 := rfl

private theorem residual (r : ℝ) (N n : ℕ) :
    ((r : ℂ) • truncate r N - T (truncate r N)) (tail n) =
      if n = N then (r : ℂ) * (2 * (r : ℂ)) ^ n else 0 := by
  simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul,
    T_tail, truncate_tail]
  rcases lt_trichotomy n N with h | rfl | h
  · rw [if_pos (by omega : n ≤ N), if_pos (by omega : n + 1 ≤ N),
      if_neg h.ne, pow_succ]
    ring
  · simp
  · simp [show ¬ n ≤ N by omega, show ¬ n + 1 ≤ N by omega, h.ne']

private theorem residual_norm (r : ℝ) (hr : 0 < r) (N : ℕ) :
    ‖J ((r : ℂ) • truncate r N - T (truncate r N))‖ = (1 / 4) * r ^ (N + 1) := by
  rw [coord_norm, tsum_eq_single (N + 1)]
  · change (q ^ (N + 1 + 1) * ‖((r : ℂ) • truncate r N - T (truncate r N)) (tail N)‖ₑ).toReal = _
    rw [residual, if_pos rfl]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_enorm, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_ofNat]
    have hq : q.toReal = 1 / 2 := by norm_num [q, ENNReal.toReal_inv]
    rw [hq, show N + 1 + 1 = N + 2 by omega, pow_add, pow_succ r N]
    calc
      _ = (1 / 2 : ℝ) ^ 2 * r * (((1 / 2 : ℝ) ^ N) * (2 * r) ^ N) := by ring
      _ = _ := by
        rw [← mul_pow, show (1 / 2 : ℝ) * (2 * r) = r by ring]
        ring
  · intro n hn
    cases n with
    | zero => simp [atom, point, truncate, paste]
    | succ n =>
      change q ^ (n + 1 + 1) * ‖((r : ℂ) • truncate r N - T (truncate r N)) (tail n)‖ₑ = 0
      rw [residual, if_neg (by omega : n ≠ N)]
      simp

private theorem lower_norm (r : ℝ) (N : ℕ) : (1 / 4 : ℝ) ≤ ‖J (truncate r N)‖ := by
  convert single_coord (truncate r N) 1 using 1
  norm_num [atom, q, ENNReal.toReal_pow, ENNReal.toReal_inv]

private theorem e_nonzero : J e ≠ 0 := by
  intro h
  have hb := single_coord e 0
  rw [h, norm_zero] at hb
  norm_num [atom, point, e, paste, q, ENNReal.toReal_inv] at hb

private theorem extension_spectrum (r : ℝ) (hr : 0 < r) (hr' : r < 1) :
    (r : ℂ) ∈ spectrum ℂ S := by
  rw [spectrum.mem_iff]
  rintro ⟨U, hU⟩
  let B : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ := ↑U⁻¹
  have hb (N : ℕ) : (1 / 4 : ℝ) ≤ ‖B‖ * ((1 / 4) * r ^ (N + 1)) := by
    let f := truncate r N
    have ha : (U : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) (J f) =
        J ((r : ℂ) • f - T f) := by
      rw [hU, Algebra.algebraMap_eq_smul_one, map_sub, map_smul, ← extend_J]
      rfl
    have hi : B (J ((r : ℂ) • f - T f)) = J f := by
      rw [← ha]
      change ((↑U⁻¹ : Lp ℂ 1 μ →L[ℂ] Lp ℂ 1 μ) * ↑U) (J f) = J f
      simp
    have hn := B.le_opNorm (J ((r : ℂ) • f - T f))
    rw [hi, residual_norm r hr N] at hn
    exact (lower_norm r N).trans hn
  have hpow : Tendsto (fun N : ℕ => r ^ (N + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun N : ℕ => ‖B‖ * ((1 / 4 : ℝ) * r ^ (N + 1))) atTop (𝓝 0) := by
    have h₄ : Tendsto (fun _ : ℕ => (1 / 4 : ℝ)) atTop (𝓝 (1 / 4 : ℝ)) := tendsto_const_nhds
    have hB : Tendsto (fun _ : ℕ => ‖B‖) atTop (𝓝 ‖B‖) := tendsto_const_nhds
    simpa only [mul_zero] using hB.mul (h₄.mul hpow)
  have hbad : (1 / 4 : ℝ) ≤ 0 := ge_of_tendsto ht (Eventually.of_forall hb)
  norm_num at hbad

private theorem counterexample : type_of% @OMA.S_mo_226484.main := by
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, μ, inferInstance,
    T, S, e, positive_T, ?_, fixed_e, e_nonzero, fixed_line, spectral_gap, contract_J,
    extend_J, extension_spectrum⟩
  intro x
  cases x <;> simp [e, paste]

end

end OMA.S_mo_226484

theorem OMA.solution : type_of% @OMA.S_mo_226484.main :=
  OMA.S_mo_226484.counterexample
