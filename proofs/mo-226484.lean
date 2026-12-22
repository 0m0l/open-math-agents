import OMAStatements.S_mo_226484

open OMA.S_mo_226484
open MeasureTheory Set Filter Topology ENNReal

namespace OMA.P_mo_226484

noncomputable section

abbrev X := OnePoint ℕ
instance : MeasurableSpace X := borel X
instance : BorelSpace X := ⟨rfl⟩
abbrev V := C(X, ℂ)
abbrev pt (n : ℕ) : X := (n : OnePoint ℕ)

def D (n : ℕ) : V :=
  OnePoint.continuousMapMkNat (fun k => if k = n then 1 else 0) 0 (by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop n] with k hk
    simp [ne_of_gt hk])

@[simp] lemma D_fin (n k : ℕ) : D n (pt k) = if k = n then 1 else 0 := rfl
@[simp] lemma D_inf (n : ℕ) : D n (OnePoint.infty : X) = 0 := rfl

def shift : C(X, X) := OnePoint.continuousMapMkNat (fun n => pt (n+1))
  OnePoint.infty (by
    have h := (OnePoint.continuous_iff_from_nat (id : X → X)).mp continuous_id
    exact h.comp (tendsto_add_atTop_nat 1))

def P : V →L[ℂ] V := (ContinuousMap.evalCLM ℂ (pt 0)).smulRight (D 0)

def A : V →L[ℂ] V :=
  (LinearMap.mkContinuous
    { toFun := fun f => (1 / 2 : ℂ) • ((1 - D 0) * f.comp shift)
      map_add' := by intros; ext x; simp [mul_add, mul_assoc]
      map_smul' := by intros; ext x; simp; ring } (1/2) (by
    intro f
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    change ‖(1/2 : ℂ) * ((1 - D 0 x) * f (shift x))‖ ≤ _
    refine OnePoint.rec ?_ (fun n => ?_) x
    · simp only [D_inf, sub_zero, one_mul, norm_mul]
      norm_num
      linarith [f.norm_coe_le_norm (shift OnePoint.infty)]
    · rw [D_fin]
      split_ifs
      · simp
      · simp only [sub_zero, one_mul, norm_mul]
        norm_num
        linarith [f.norm_coe_le_norm (shift (pt n))]))

def T : V →L[ℂ] V := P + A

@[simp] lemma P_apply (f : V) (x : X) : P f x = f (pt 0) * D 0 x := rfl
@[simp] lemma A_apply (f : V) (x : X) :
    A f x = (1/2 : ℂ) * ((1 - D 0 x) * f (shift x)) := rfl
@[simp] lemma shift_fin (n : ℕ) : shift (pt n) = pt (n+1) := rfl
@[simp] lemma shift_inf : shift OnePoint.infty = OnePoint.infty := rfl
@[simp] lemma T_zero (f : V) : T f (pt 0) = f (pt 0) := by simp [T]
@[simp] lemma T_succ (f : V) (n : ℕ) : T f (pt (n+1)) = (1/2 : ℂ) * f (pt (n+2)) := by
  simp [T, Nat.add_assoc]
@[simp] lemma T_inf (f : V) : T f OnePoint.infty = (1/2 : ℂ) * f OnePoint.infty := by simp [T]

lemma norm_A : ‖A‖ ≤ 1/2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _

lemma PP : P * P = P := by ext f x; simp
lemma AP : A * P = 0 := by
  ext f x
  refine OnePoint.rec ?_ (fun n => ?_) x
  · simp
  · simp

lemma gap (z : ℂ) (hz : z ∈ spectrum ℂ T) (h1 : z ≠ 1) : ‖z‖ ≤ 1/2 := by
  by_contra! h
  have hz0 : z ≠ 0 := by intro he; norm_num [he] at h
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hz
  apply hz
  have hu : IsUnit (z • (1 : V →L[ℂ] V) - A) := by
    have hh : z ∈ resolventSet ℂ A :=
      spectrum.mem_resolventSet_of_norm_lt (a := A) (norm_A.trans_lt h)
    simpa [resolventSet, Algebra.algebraMap_eq_smul_one] using hh
  let B : V →L[ℂ] V := 1 - z⁻¹ • P
  let C : V →L[ℂ] V := 1 - (1-z)⁻¹ • P
  have hc : -z⁻¹ - (1-z)⁻¹ + z⁻¹ * (1-z)⁻¹ = 0 := by
    field_simp [hz0, sub_ne_zero.mpr (Ne.symm h1)]
    ring
  have hv : IsUnit B := by
    refine ⟨⟨B, C, ?_, ?_⟩, rfl⟩
    · dsimp [B,C]
      simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        PP, smul_sub, smul_smul]
      calc
        _ = 1 + (-z⁻¹ - (1-z)⁻¹ + z⁻¹ * (1-z)⁻¹) • P := by module
        _ = 1 := by rw [hc, zero_smul, add_zero]
    · dsimp [B,C]
      simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
        PP, smul_sub, smul_smul]
      calc
        _ = 1 + (-z⁻¹ - (1-z)⁻¹ + z⁻¹ * (1-z)⁻¹) • P := by module
        _ = 1 := by rw [hc, zero_smul, add_zero]
  convert hu.mul hv using 1
  dsimp [B]
  simp only [T, mul_sub, mul_smul_comm, sub_mul, AP, mul_zero, sub_zero, smul_mul_assoc, one_mul,
    mul_one, smul_smul, inv_mul_cancel₀ hz0, one_smul]
  abel

def w (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (n+1)
def mu : Measure X := Measure.sum (fun n => w n • Measure.dirac (pt n))
instance : IsProbabilityMeasure mu := ⟨by
  simp [mu, Measure.sum_apply, w, ENNReal.tsum_geometric_add_one]
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)⟩

lemma w_real (n : ℕ) : (w n).toReal = (1/2 : ℝ) ^ (n+1) := by
  rw [w, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

abbrev L : V →L[ℂ] Lp ℂ 1 mu := ContinuousMap.toLp 1 mu ℂ

lemma Lnorm (f : V) : ‖L f‖ = ∑' n, (w n).toReal * ‖f (pt n)‖ := by
  rw [L1.norm_eq_integral_norm]
  calc
    _ = ∫ x, ‖f x‖ ∂mu := by
      apply integral_congr_ae
      filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 1) mu f] with x hx
      rw [hx]
    _ = _ := integral_sum_dirac (fun n => by simp [w])

lemma summ (f : V) : Summable (fun n => (w n).toReal * ‖f (pt n)‖) :=
  by
  have h : Integrable f mu := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  exact h.summable_of_dirac

lemma contract (f : V) : ‖L (T f)‖ ≤ ‖L f‖ := by
  rw [Lnorm, Lnorm, (summ (T f)).tsum_eq_zero_add, (summ f).tsum_eq_zero_add]
  have hs : Summable (fun n => (w (n+1)).toReal * ‖f (pt (n+1))‖) :=
    (summ f).comp_injective Nat.succ_injective
  rw [hs.tsum_eq_zero_add]
  simp only [T_zero, T_succ, norm_mul]
  have hh (n : ℕ) : (w (n+1)).toReal * (‖(1/2 : ℂ)‖ * ‖f (pt (n+2))‖) =
    (w (n+2)).toReal * ‖f (pt (n+2))‖ := by
    rw [w_real, w_real, show n+2+1 = (n+1+1)+1 by omega, pow_succ]
    norm_num
    ring
  simp_rw [hh]
  have h : 0 ≤ (w 1).toReal * ‖f (pt 1)‖ := by positivity
  linarith

lemma dn (n : ℕ) : ‖L (D n)‖ = (w n).toReal := by
  rw [Lnorm, tsum_eq_single n]
  · simp
  · intro k hk
    simp [hk]

def S : Lp ℂ 1 mu →L[ℂ] Lp ℂ 1 mu :=
  (L.comp T).toLinearMap.extendOfNorm L.toLinearMap

lemma dense : DenseRange L := ContinuousMap.toLp_denseRange ℂ mu ℂ (by simp)

@[simp] lemma S_L (f : V) : S (L f) = L (T f) :=
  LinearMap.extendOfNorm_eq dense ⟨1, by simpa using contract⟩ f

lemma Td1 : T (D 1) = 0 := by
  ext x
  refine OnePoint.rec ?_ (fun n => ?_) x
  · simp
  · cases n <;> simp

lemma Td (n : ℕ) : T (D (n+2)) = (1/2 : ℂ) • D (n+1) := by
  ext x
  refine OnePoint.rec ?_ (fun k => ?_) x
  · simp
  · cases k <;> simp [Nat.add_right_cancel_iff]

lemma evbound (f : V) : ‖f (pt 1)‖ ≤ 4 * ‖L f‖ := by
  rw [Lnorm]
  have h := (summ f).le_tsum 1 (fun n _ => by positivity)
  rw [w_real] at h
  norm_num at h
  linarith

def E : Lp ℂ 1 mu →L[ℂ] ℂ :=
  (ContinuousMap.evalCLM ℂ (pt 1) : V →L[ℂ] ℂ).toLinearMap.extendOfNorm L.toLinearMap

lemma E_L (f : V) : E (L f) = f (pt 1) :=
  LinearMap.extendOfNorm_eq dense ⟨4, evbound⟩ f


lemma spec (r : ℝ) (hr : 0 < r) (hr1 : r < 1) : (r : ℂ) ∈ spectrum ℂ S := by
  let a : ℕ → Lp ℂ 1 mu := fun n => ((2 : ℂ) * r)^n • L (D (n+1))
  have ha : Summable a := by
    apply Summable.of_norm
    have hg : Summable (fun n : ℕ => r^n * (1/4 : ℝ)) :=
      (summable_geometric_of_lt_one hr.le hr1).mul_right _
    have hh (n : ℕ) : ‖a n‖ = r^n * (1/4 : ℝ) := by
      simp [a, norm_smul, dn, w_real, norm_pow, norm_mul, Complex.norm_real,
        abs_of_pos hr, mul_pow, pow_add]
      have h : (2 : ℝ)⁻¹ ^ n * 2 ^ n = 1 := by rw [← mul_pow]; norm_num
      ring_nf
      rw [mul_assoc (r ^ n), h, mul_one]
    simp_rw [hh]
    exact hg
  let g := ∑' n, a n
  have hne : g ≠ 0 := by
    intro hz
    have h := congrArg E hz
    change E (∑' n, a n) = E 0 at h
    rw [map_zero, E.map_tsum ha, tsum_eq_single 0] at h
    · simpa [a, E_L] using h
    · intro n hn
      simp [a, E_L, hn]
  have he : S g = (r : ℂ) • g := by
    change S (∑' n, a n) = (r : ℂ) • (∑' n, a n)
    rw [S.map_tsum ha, (S.summable ha).tsum_eq_zero_add]
    simp only [a, pow_zero, one_smul, S_L, Td1, map_zero, zero_add, map_smul, Td,
      smul_smul]
    simp_rw [pow_succ, mul_assoc]
    rw [← show (ContinuousLinearMap.lsmul ℂ ℂ (r : ℂ)) (∑' n, a n) = (r : ℂ) • (∑' n, a n) from rfl]
    rw [(ContinuousLinearMap.lsmul ℂ ℂ (r : ℂ)).map_tsum ha]
    congr 1
    funext n
    simp only [ContinuousLinearMap.lsmul_apply, a, smul_smul]
    congr 1
    ring
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hu
  obtain ⟨u, hu⟩ := hu
  have hg : (↑u : Lp ℂ 1 mu →L[ℂ] Lp ℂ 1 mu) g = 0 := by
    rw [hu]
    change (r : ℂ) • g - S g = 0
    rw [he, sub_self]
  apply hne
  have hh := congrArg (fun v => (↑u⁻¹ : Lp ℂ 1 mu →L[ℂ] Lp ℂ 1 mu) v) hg
  simpa [← ContinuousLinearMap.mul_apply] using hh

end

end OMA.P_mo_226484

open OMA.P_mo_226484

theorem OMA.solution : type_of% @OMA.S_mo_226484.main := by
  refine ⟨X, inferInstance, inferInstance, inferInstance, borel X, ⟨rfl⟩, mu, inferInstance,
    T, S, D 0, ?_, ?_, ?_, ?_, ?_, gap, contract, S_L, spec⟩
  · intro f hf x
    refine OnePoint.rec ?_ (fun n => ?_) x
    · rw [T_inf]
      have h := hf OnePoint.infty
      constructor
      · norm_num [Complex.mul_re]
        linarith [h.1]
      · norm_num [Complex.mul_im, h.2]
    · cases n with
      | zero => simpa using hf (pt 0)
      | succ n =>
        have h := hf (pt (n+2))
        rw [T_succ]
        constructor
        · norm_num [Complex.mul_re]
          linarith [h.1]
        · norm_num [Complex.mul_im, h.2]
  · intro x
    refine OnePoint.rec ?_ (fun n => ?_) x
    · simp
    · simp; split_ifs <;> norm_num
  · ext x
    refine OnePoint.rec ?_ (fun n => ?_) x
    · simp
    · cases n <;> simp
  · intro h
    have hh := dn 0
    rw [h, norm_zero, w_real] at hh
    norm_num at hh
  · intro f hf
    refine ⟨f (pt 0), ?_⟩
    have h : A f = f - P f := by
      change P f + A f = f at hf
      exact eq_sub_of_add_eq (by simpa [add_comm] using hf)
    have hA : A (P f) = 0 := by
      simpa [ContinuousLinearMap.mul_apply] using congrArg (fun g : V →L[ℂ] V => g f) AP
    have hfix : A (f - P f) = f - P f := by rw [map_sub, hA, sub_zero, h]
    have hnorm := A.le_opNorm (f - P f)
    rw [hfix] at hnorm
    have hz : ‖f - P f‖ = 0 := le_antisymm (by linarith [mul_le_mul_of_nonneg_right norm_A (norm_nonneg (f - P f))]) (norm_nonneg _)
    have := sub_eq_zero.mp (norm_eq_zero.mp hz)
    exact this
