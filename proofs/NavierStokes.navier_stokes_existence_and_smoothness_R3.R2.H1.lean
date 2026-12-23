import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2

-- Step NavierStokes.navier_stokes_existence_and_smoothness_R3.R2.H1
-- Credit: @ywb10150011

/-!
# Global smooth ball-averaged flows on each finite time interval

Work frequency by frequency. The Fourier multiplier of the normalized
ball is bounded by one and square-integrable. These are the two bounds
needed for the transport estimate. No spatial differentiability of the
ball indicator is required.

* Apply the Leray projection to the divergence of the stress and damp
  the resulting vector by K / max(energy, K). With this auxiliary
  factor, each polynomially weighted sup estimate for the stress is
  linear in the weighted sup norm of the velocity.
* Integrate against a two-sided modification of the heat propagator.
  Use two exponential time weights, one to bound the iterates and a
  second to prove convergence. Gain one power of frequency at a time.
* The transport term has zero real energy pairing by a change of
  variables. The cutoff thus equals one throughout the forward interval
  and, by continuity, in a neighborhood of it.
* Bootstrap time derivatives on that neighborhood. Invert the transform
  and use a smooth change of time that fixes the prescribed interval
  locally. This gives globally smooth witnesses even at time zero.

The common energy budget is fixed by the initial data before choosing
the horizon. The higher derivative estimates may depend on the horizon.
-/

namespace BallFlow
noncomputable section
open MeasureTheory Set Filter Metric InnerProductSpace NavierStokes FourierTransform
open scoped Topology ContDiff Laplacian RealInnerProductSpace ENNReal NNReal BigOperators ComplexConjugate

section

/- ### Polynomial weights on frequency space -/

abbrev J := Fin 3
abbrev E := EuclideanSpace ℝ J
abbrev Field := J → E → ℂ
abbrev Path := ℝ → Field

def wt (k : ℕ) (x : E) : ℝ := (1 + ‖x‖) ^ k

lemma wt_one (k : ℕ) (x : E) : 1 ≤ wt k x :=
  one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))

lemma wt_pos (k : ℕ) (x : E) : 0 < wt k x := zero_lt_one.trans_le (wt_one k x)

lemma wt_nn (k : ℕ) (x : E) : 0 ≤ wt k x := (wt_pos k x).le

lemma wt_mono {l k : ℕ} (h : l ≤ k) (x : E) : wt l x ≤ wt k x :=
  pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) h

lemma wt_add (k l : ℕ) (x : E) : wt (k+l) x = wt k x * wt l x := pow_add _ _ _

lemma wt_tri (k : ℕ) (x y : E) :
    wt k x ≤ 2 ^ k * (wt k y + wt k (x-y)) := by
  have h := norm_add_le y (x-y)
  rw [add_sub_cancel] at h
  rcases le_total ‖y‖ ‖x-y‖ with h'|h'
  · calc
      _ ≤ (2 * (1+‖x-y‖))^k := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 2^k * wt k (x-y) := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (wt_nn _ _)
  · calc
      _ ≤ (2 * (1+‖y‖))^k := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = 2^k * wt k y := mul_pow _ _ _
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (wt_nn _ _)

def env (x : E) : ℝ := (wt 4 x)⁻¹
lemma env_int : Integrable env := by
  have h : (Module.finrank ℝ E : ℝ) < (4 : ℕ) := by norm_num [E,J]
  have hv (x : E) : (1 + ‖x‖) ^ (-(↑(4 : ℕ) : ℝ)) = env x := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]; rfl
  simpa only [hv] using (integrable_one_add_norm (μ := volume) h)

lemma env_nn (x : E) : 0 ≤ env x := inv_nonneg.mpr (wt_nn _ _)

lemma from_wt {a A : ℝ} {k : ℕ} {x : E} (h : a * wt k x ≤ A) (ha : 0 ≤ a) :
    a ≤ A := (le_mul_of_one_le_right ha (wt_one k x)).trans h

lemma from_wt4 {a A : ℝ} {x : E} (h : a * wt 4 x ≤ A) :
    a ≤ A * env x := (le_div_iff₀ (wt_pos _ _)).mpr h |>.trans_eq (div_eq_mul_inv _ _)

lemma coord_abs (x : E) (i : J) : |x i| ≤ ‖x‖ := PiLp.norm_apply_le x i

lemma coord_norm (x : E) (i : J) : ‖(x i : ℂ)‖ ≤ ‖x‖ := by
  rw [Complex.norm_real]; exact coord_abs x i

lemma coords_sq (x : E) : ∑ i, (x i)^2 = ‖x‖^2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Real.norm_eq_abs]

def Bnd (k : ℕ) (A : ℝ) (u : Field) : Prop := ∀ i x, ‖u i x‖ * wt k x ≤ A

def Reg (u : Field) : Prop := ∀ i, Measurable (u i)

lemma Bnd.mono {u : Field} {m n : ℕ} {A B : ℝ} (h : Bnd m A u)
    (h1 : n ≤ m) (h2 : A ≤ B) : Bnd n B u :=
  fun i x => (mul_le_mul_of_nonneg_left (wt_mono h1 x) (norm_nonneg _)).trans ((h i x).trans h2)

lemma Bnd.le {u : Field} {k : ℕ} {A : ℝ} (h : Bnd k A u) (i : J) (x : E) :
    ‖u i x‖ ≤ A := from_wt (h i x) (norm_nonneg _)

lemma Bnd.nonneg {u : Field} {k : ℕ} {A : ℝ} (h : Bnd k A u) : 0 ≤ A :=
  (norm_nonneg _).trans (h.le 0 0)

lemma Bnd.sub {u v : Field} {k : ℕ} {A B : ℝ} (hu : Bnd k A u) (hv : Bnd k B v) :
    Bnd k (A+B) (u-v) := by
  intro i x
  apply (mul_le_mul_of_nonneg_right (norm_sub_le (u i x) (v i x)) (wt_nn k x)).trans
  rw [add_mul]; exact add_le_add (hu i x) (hv i x)

lemma Reg.sub {u v : Field} (hu : Reg u) (hv : Reg v) : Reg (u-v) :=
  fun i => (hu i).sub (hv i)

lemma int_of_bound {F : Type} [NormedAddCommGroup F] {f : E → F} {a : ℝ}
    (h : AEStronglyMeasurable f volume) (hf : ∀ x, ‖f x‖ * wt 4 x ≤ a) : Integrable f :=
  (env_int.const_mul a).mono' h (Eventually.of_forall fun x => from_wt4 (hf x))

lemma Bnd.int {u : Field} {A : ℝ} (hu : Bnd 4 A u) (h : Reg u) (i : J) :
    Integrable (u i) := int_of_bound (h i).aestronglyMeasurable (hu i)

end

section

/- ### Plancherel for the pointwise inverse transform

The integrable representative is important here. In particular, the
physical averaging kernel need not be smooth. -/

lemma ft_cts {f : E → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf

lemma ift_cts {f : E → ℂ} (hf : Integrable f) : Continuous (𝓕⁻ f) := by
  simp_rw [show 𝓕⁻ f = fun y => 𝓕 f (-y) from funext (Real.fourierInv_eq_fourier_neg f)]
  exact (ft_cts hf).comp continuous_neg

lemma swap_ft {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) :
    ∫ y, 𝓕 f y • g y = ∫ x, f x • 𝓕 g x := by
  simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
    Real.continuous_fourierChar continuous_inner hf hg

lemma ft_ae {f : E → ℂ} (hf : Integrable f) (hp : MemLp f 2) :
    𝓕 f =ᵐ[volume] ⇑(𝓕 (hp.toLp f) : Lp ℂ 2 (volume : Measure E)) := by
  apply ae_eq_of_integral_contDiff_smul_eq (ft_cts hf).locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by simp))
  intro g hg hc
  have hcg : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hsg : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let z := hcg.toSchwartzMap hsg
  have eq := congrArg (fun T : TemperedDistribution E ℂ => T z)
    (Lp.fourier_toTemperedDistribution_eq (hp.toLp f))
  rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at eq
  have e : (∫ x, (𝓕 z) x • (hp.toLp f) x) = ∫ x, 𝓕 (⇑z) x • f x := by
    apply integral_congr_ae
    filter_upwards [hp.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.fourier_coe]
  rw [e, swap_ft z.integrable hf] at eq
  simpa [z] using eq

lemma l2_sq (f : Lp ℂ 2 (volume : Measure E)) :
    (∫ x, ‖f x‖^2) = ‖f‖^2 := by
  have h := L2.inner_def (𝕜 := ℝ) f f
  simpa only [real_inner_self_eq_norm_sq] using h.symm

lemma ft_sq {f : E → ℂ} (hf : Integrable f) (hs : Integrable (fun x => ‖f x‖^2)) :
    Integrable (fun x => ‖𝓕 f x‖^2) ∧ (∫ x, ‖𝓕 f x‖^2) = ∫ x, ‖f x‖^2 := by
  have hp := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr hs
  have ae := ft_ae hf hp
  have hq : MemLp (𝓕 f) 2 := MemLp.ae_eq ae.symm (Lp.memLp _)
  refine ⟨(memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq, ?_⟩
  calc
    _ = ∫ x, ‖(𝓕 (hp.toLp f) : Lp ℂ 2 (volume : Measure E)) x‖^2 := by
      exact integral_congr_ae (ae.mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)
    _ = ∫ x, ‖(hp.toLp f) x‖^2 := by rw [l2_sq, l2_sq, Lp.norm_fourier_eq]
    _ = _ := integral_congr_ae (hp.coeFn_toLp.mono fun _ h => congrArg (fun z : ℂ => ‖z‖ ^ 2) h)

lemma ift_sq {f : E → ℂ} (hf : Integrable f) (hs : Integrable (fun x => ‖f x‖^2)) :
    Integrable (fun x => ‖𝓕⁻ f x‖^2) ∧ (∫ x, ‖𝓕⁻ f x‖^2) = ∫ x, ‖f x‖^2 := by
  obtain ⟨h,e⟩ := ft_sq hf hs
  simp_rw [Real.fourierInv_eq_fourier_neg]
  exact ⟨h.comp_neg, (integral_neg_eq_self (fun x => ‖𝓕 f x‖^2) volume).trans e⟩

end

section

def tau : ℝ := 2 * Real.pi
lemma tau_pos : 0 < tau := mul_pos (by norm_num) Real.pi_pos

def ii : ℂ := (tau : ℂ) * Complex.I
lemma ii_norm : ‖ii‖ = tau := by simp [ii, Complex.norm_real, abs_of_pos tau_pos]
lemma ii_conj : conj ii = -ii := by simp [ii]
lemma ii_sq : ii ^ 2 = -((tau ^ 2 : ℝ) : ℂ) := by simp [ii, mul_pow]

def wave (z x : E) : ℂ := Complex.exp (((tau * ⟪z,x⟫ : ℝ) : ℂ) * Complex.I)

lemma wave_cont : Continuous (fun p : E × E => wave p.1 p.2) := by unfold wave; fun_prop

lemma wave_norm (z x : E) : ‖wave z x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma wave_comm (z x : E) : wave z x = wave x z := by unfold wave; rw [real_inner_comm]

lemma wave_add (z w x : E) : wave (z+w) x = wave z x * wave w x := by
  simp only [wave, inner_add_left, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

lemma wave_neg (z x : E) : wave (-z) x = conj (wave z x) := by
  simp [wave, ← Complex.exp_conj, inner_neg_left]

lemma wave_neg' (z x : E) : wave z (-x) = conj (wave z x) := by
  rw [wave_comm, wave_neg, wave_comm x]

lemma inv_eq (f : E → ℂ) (x : E) : 𝓕⁻ f x = ∫ z, wave z x * f z := by
  rw [Real.fourierInv_eq']; simp only [wave, tau, smul_eq_mul]

lemma wave_int {f : E → ℂ} (hf : Integrable f) (x : E) :
    Integrable (fun z => wave z x * f z) :=
  hf.norm.mono' (((wave_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable).mul
    hf.aestronglyMeasurable) (Eventually.of_forall fun z => by simp [norm_mul, wave_norm])

structure Kernel (m : E → ℂ) : Prop where
  meas : Measurable m
  bd : ∀ x, ‖m x‖ ≤ 1
  sq : Integrable (fun x => ‖m x‖^2)
  symm : ∀ x, m (-x) = conj (m x)

def avgMult (r : ℝ) (x : E) : ℂ := ⨍ z in ball (0 : E) r, wave z x

lemma avgMult_eq (r : ℝ) :
    avgMult r = 𝓕⁻ ((ball (0 : E) r).indicator
      (fun _ => ((volume.real (ball (0 : E) r))⁻¹ : ℝ) : E → ℂ)) := by
  ext1 x
  rw [inv_eq, avgMult, setAverage_eq, Complex.real_smul, ← integral_const_mul,
    ← integral_indicator measurableSet_ball]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases h : z ∈ ball (0 : E) r <;> simp [h, mul_comm]

lemma avgMult_kernel {r : ℝ} (hr : 0 < r) : Kernel (avgMult r) := by
  let S := ball (0 : E) r
  let c : ℂ := ↑(volume.real S)⁻¹
  let f := S.indicator (fun _ => c)
  have hf : Integrable f := (integrable_indicator_iff measurableSet_ball).mpr
    (integrableOn_const measure_ball_lt_top.ne)
  have hs : Integrable (fun z => ‖f z‖^2) := by
    have e : (fun z => ‖f z‖^2) = S.indicator (fun _ => ‖c‖^2) := by
      ext1 z; by_cases hz : z ∈ S <;> simp [f, hz]
    rw [e]
    exact (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have he : avgMult r = 𝓕⁻ f := avgMult_eq r
  constructor
  · rw [he]; exact (ift_cts hf).measurable
  · intro x
    have h : 0 < volume.real S :=
      ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
    rw [avgMult, setAverage_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h)]
    apply (mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const measure_ball_lt_top
      (fun z _ => (wave_norm z x).le)) (inv_pos.mpr h).le).trans
    rw [one_mul, inv_mul_cancel₀ h.ne']
  · rw [he]; exact (ift_sq hf hs).1
  · intro x
    simp only [avgMult, setAverage_eq, Complex.real_smul, wave_neg', integral_conj,
      map_mul, Complex.conj_ofReal]

end

section

def mass (u : Field) : ℝ := ∑ i : J, ∫ x, ‖u i x‖^2
def ell : ℝ := ∫ x, env x
lemma ell_nn : 0 ≤ ell := integral_nonneg env_nn

lemma sum3 {f : J → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : ∑ i, f i ≤ 3 * a := by
  simpa [J] using (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i) :
    ∑ i, f i ≤ ∑ _i : J, a)

lemma norm3 {f : J → ℂ} {a : ℝ} (h : ∀ i, ‖f i‖ ≤ a) : ‖∑ i, f i‖ ≤ 3*a :=
  (norm_sum_le _ _).trans (sum3 h)

lemma mass_nn (u : Field) : 0 ≤ mass u :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

lemma component_mass_le (u : Field) (i : J) :
    (∫ x, ‖u i x‖^2) ≤ mass u :=
  Finset.single_le_sum (f := fun i => ∫ x, ‖u i x‖^2)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)

variable {u v : Field} {A D : ℝ}

lemma Bnd.sq_bd (hu : Bnd 4 A u) (i : J) (x : E) :
    ‖u i x‖^2 ≤ A^2 * env x := by
  simp only [sq, mul_assoc]
  exact mul_le_mul (hu.le i x) (from_wt4 (hu i x)) (norm_nonneg _) hu.nonneg

lemma Bnd.sq_int (hu : Bnd 4 A u) (h : Reg u) (i : J) :
    Integrable (fun x => ‖u i x‖^2) :=
  (env_int.const_mul (A^2)).mono' ((h i).norm.pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖u i x‖)] using hu.sq_bd i x)

lemma Bnd.mass_le (hu : Bnd 4 A u) (h : Reg u) : mass u ≤ 3 * (A^2 * ell) := by
  apply sum3
  intro i
  exact (integral_mono (hu.sq_int h i) (env_int.const_mul _) (hu.sq_bd i)).trans_eq
    (integral_const_mul _ _)

lemma mass_lip (h : Reg u) (k : Reg v) (hu : Bnd 4 A u) (hv : Bnd 4 A v)
    (hd : Bnd 4 D (u-v)) : |mass u - mass v| ≤ 3 * (2*A*ell) * D := by
  rw [mass, mass, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [mul_assoc (3:ℝ)]
  apply sum3; intro i
  rw [← integral_sub (hu.sq_int h i) (hv.sq_int k i), ← Real.norm_eq_abs]
  have hh (x : E) : ‖‖u i x‖^2 - ‖v i x‖^2‖ ≤ (2*A*D)*env x := by
    rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _)
      (norm_nonneg _)), mul_assoc (2*A)]
    apply mul_le_mul _ ((abs_norm_sub_norm_le _ _).trans (from_wt4 (hd i x)))
      (abs_nonneg _) (by exact mul_nonneg (by norm_num) hu.nonneg)
    rw [two_mul]; exact add_le_add (hu.le i x) (hv.le i x)
  refine (norm_integral_le_of_norm_le (env_int.const_mul _)
    (Eventually.of_forall hh)).trans_eq ?_
  rw [integral_const_mul, ell]; ring

/-- A scalar energy cutoff for the global construction. It will be
identically one on a neighborhood of the entire forward time slab. -/
def damp (K : ℝ) (u : Field) : ℝ := K / max (mass u) K

variable {K : ℝ}
lemma damp_pos (h : 0 < K) (u : Field) : 0 < damp K u :=
  div_pos h (h.trans_le (le_max_right _ _))

lemma damp_le (h : 0 < K) (u : Field) : damp K u ≤ 1 :=
  (div_le_one (h.trans_le (le_max_right _ _))).mpr (le_max_right _ _)

lemma damp_mass (h : 0 < K) (u : Field) : damp K u * mass u ≤ K := by
  apply (mul_le_mul_of_nonneg_left (le_max_left (mass u) K) (damp_pos h u).le).trans
  exact (div_mul_cancel₀ _ (h.trans_le (le_max_right _ _)).ne').le

lemma damp_eq (h : 0 < K) (hm : mass u ≤ K) : damp K u = 1 := by
  rw [damp, max_eq_right hm, div_self h.ne']

lemma damp_lip (h : 1 ≤ K) (u v : Field) :
    |damp K u - damp K v| ≤ |mass u - mass v| := by
  have hk := zero_lt_one.trans_le h
  let a := max (mass u) K
  let b := max (mass v) K
  have ha : 0 < a := hk.trans_le (le_max_right _ _)
  have hb : 0 < b := hk.trans_le (le_max_right _ _)
  have hab : K ≤ a*b := (le_max_right _ _).trans
    (le_mul_of_one_le_right ha.le (h.trans (le_max_right _ _)))
  calc
    _ = K/(a*b) * |a-b| := by
      change |K/a - K/b| = _
      rw [show K/a - K/b = -(K/(a*b) * (a-b)) by field_simp; ring,
        abs_neg, abs_mul, abs_of_pos (by positivity : 0 < K / (a*b))]
    _ ≤ |a-b| := mul_le_of_le_one_left (abs_nonneg _) ((div_le_one (by positivity)).mpr hab)
    _ ≤ _ := abs_max_sub_max_le_abs _ _ _

end

section

/- ### The stress in Fourier variables -/

/-- Multiply the advecting field by the averaging multiplier before
convolving it with the advected field. -/
def conv (m f g : E → ℂ) (x : E) : ℂ :=
  ∫ y, m y * f y * g (x-y)

abbrev Tensor := J → J → ℂ
def stress (m : E → ℂ) (u : Field) (x : E) : Tensor :=
  fun j i => conv m (u j) (u i) x

def cost (m : E → ℂ) : ℝ := ∫ y, ‖m y‖ ^ 2

lemma cost_nn (m : E → ℂ) : 0 ≤ cost m := integral_nonneg fun _ => sq_nonneg _

variable {m f g : E → ℂ}

lemma Kernel.mul_int (hm : Kernel m) (hf : Integrable f) :
    Integrable (fun y => m y * f y) :=
  hf.bdd_mul hm.meas.aestronglyMeasurable (Eventually.of_forall hm.bd)

lemma Kernel.conv_int (hm : Kernel m) (hf : Integrable f)
    (hg : Measurable g) {B : ℝ} (hb : ∀ y, ‖g y‖ ≤ B) (x : E) :
    Integrable (fun y => m y * f y * g (x-y)) :=
  (hm.mul_int hf).mul_bdd (hg.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun y => hb (x-y))

lemma conv_meas (hm : Measurable m) (hf : Measurable f) (hg : Measurable g) :
    Measurable (conv m f g) := by
  have h : Measurable (fun p : E × E => m p.2 * f p.2 * g (p.1-p.2)) := by fun_prop
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma conv_symm (hm : Kernel m)
    (hf : ∀ x, f (-x) = conj (f x)) (hg : ∀ x, g (-x) = conj (g x)) (x : E) :
    conv m f g (-x) = conj (conv m f g x) := by
  rw [conv, conv, ← integral_neg_eq_self (fun y => m y * f y * g (-x-y)) volume, ← integral_conj]
  simp_rw [show ∀ y : E, -x-(-y) = -(x-y) by intro y; abel, hm.symm, hf, hg, map_mul]

lemma conv_sub {u v : Field} {A : ℝ} (hm : Kernel m)
    (h : Reg u) (k : Reg v) (hu : Bnd 4 A u) (hv : Bnd 4 A v)
    (x : E) (j i : J) :
    stress m u x j i - stress m v x j i =
      conv m ((u-v) j) (u i) x + conv m (v j) ((u-v) i) x := by
  have hd := hu.sub hv
  have hd' := h.sub k
  simp only [stress, conv]
  rw [← integral_sub (hm.conv_int (hu.int h j) (h i) (hu.le i) x)
      (hm.conv_int (hv.int k j) (k i) (hv.le i) x),
    ← integral_add (hm.conv_int (hd.int hd' j) (h i) (hu.le i) x)
      (hm.conv_int (hv.int k j) (hd' i) (hd.le i) x)]
  apply integral_congr_ae; filter_upwards with y
  simp only [Pi.sub_apply]; ring

lemma prod_le_sq (a b : ℝ) : a*b ≤ a^2 + b^2 := by
  nlinarith [sq_nonneg (a-b),sq_nonneg a,sq_nonneg b]

lemma conv_estimate {k : ℕ} {A B : ℝ}
    (hf : ∀ y, ‖f y‖ * wt k y ≤ A) (hg : ∀ y, ‖g y‖ * wt k y ≤ B)
    {F G : E → ℝ} (x : E) (hF : Integrable F) (hG : Integrable G)
    (hf' : ∀ y, ‖m y‖ * ‖f y‖ ≤ F y) (hg' : ∀ y, ‖m y‖ * ‖g (x-y)‖ ≤ G y) :
    ‖conv m f g x‖ * wt k x ≤ 2^k * (A * (∫ y, G y) + B * (∫ y, F y)) := by
  have hA := from_wt (hf 0) (norm_nonneg _)
  have hB := from_wt (hg 0) (norm_nonneg _)
  have ha : 0 ≤ A := (norm_nonneg _).trans hA
  have hb : 0 ≤ B := (norm_nonneg _).trans hB
  have t (y : E) : ‖m y * f y * g (x-y) * (wt k x : ℂ)‖ ≤
      2^k * (A * G y + B * F y) := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wt_nn _ _)]
    refine (mul_le_mul_of_nonneg_left (wt_tri k x y) (by positivity)).trans ?_
    calc
      _ = 2^k * ((‖f y‖ * wt k y) * (‖m y‖ * ‖g (x-y)‖) +
          (‖g (x-y)‖ * wt k (x-y)) * (‖m y‖ * ‖f y‖)) := by ring
      _ ≤ _ := by
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul (hf y) (hg' y) (by positivity) ha)
          (mul_le_mul (hg _) (hf' y) (by positivity) hb)) (by positivity)
  have s := norm_integral_le_of_norm_le
    (((hG.const_mul A).add (hF.const_mul B)).const_mul (2^k)) (Eventually.of_forall t)
  simp only [Pi.add_apply] at s
  rw [integral_mul_const, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wt_nn _ _),
    integral_const_mul, integral_add (hG.const_mul A) (hF.const_mul B),
    integral_const_mul, integral_const_mul] at s
  exact s

end

section

variable {m : E → ℂ} {u v : Field} {k : ℕ} {A B D K : ℝ}

lemma stress_bd (hm : Kernel m) (h : Reg u) (hu : Bnd 4 B u) (hw : Bnd k A u)
    (x : E) (j i : J) :
    ‖stress m u x j i‖ * wt k x ≤
      2 ^ k * (A * (cost m + mass u) + A * (cost m + mass u)) := by
  have e := conv_estimate (m := m) (hw j) (hw i) x
    (hm.sq.add (hu.sq_int h j)) (hm.sq.add ((hu.sq_int h i).comp_sub_left x))
    (fun y => prod_le_sq _ _) (fun y => prod_le_sq _ _)
  simp only [Pi.add_apply] at e
  rw [integral_add hm.sq ((hu.sq_int h i).comp_sub_left x), integral_add hm.sq (hu.sq_int h j),
    integral_sub_left_eq_self (fun y => ‖u i y‖^2) volume x] at e
  have ha := hw.nonneg
  apply e.trans
  unfold cost
  gcongr
  · exact component_mass_le u i
  · exact component_mass_le u j

def stressConst (m : E → ℂ) (k : ℕ) (K : ℝ) := 2 ^ k * (2 * (cost m + K))

lemma stressConst_nn (m : E → ℂ) (k : ℕ) (hK : 0 ≤ K) : 0 ≤ stressConst m k K := by
  have := cost_nn m
  unfold stressConst; positivity

lemma stress_damped_bd (hm : Kernel m) (h : Reg u) (hu : Bnd 4 B u) (hw : Bnd k A u)
    (hK : 0 < K) (x : E) (j i : J) :
    damp K u * (‖stress m u x j i‖ * wt k x) ≤ stressConst m k K * A := by
  have hd := (damp_pos hK u).le
  have hs := add_le_add (mul_le_of_le_one_left (cost_nn m) (damp_le hK u)) (damp_mass hK u)
  refine (mul_le_mul_of_nonneg_left (stress_bd hm h hu hw x j i) hd).trans ?_
  unfold stressConst
  calc
    _ = 2^k * (2 * (damp K u * cost m + damp K u * mass u)) * A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num)) (by positivity))
      hw.nonneg

lemma conv_lip_aux (hm : Kernel m)
    (hu : Bnd 4 A u) (hv : Bnd 4 B v) (x : E) (j i : J) :
    ‖conv m (u j) (v i) x‖ * wt 4 x ≤ 32*ell*A*B := by
  have e := conv_estimate (m := m) (hu j) (hv i) x
    (env_int.const_mul A) ((env_int.const_mul B).comp_sub_left x)
    (fun y => (mul_le_of_le_one_left (norm_nonneg _) (hm.bd y)).trans (from_wt4 (hu j y)))
    (fun y => (mul_le_of_le_one_left (norm_nonneg _) (hm.bd y)).trans (from_wt4 (hv i (x-y))))
  rw [integral_sub_left_eq_self (fun y => B * env y) volume x, integral_const_mul,
    integral_const_mul] at e
  exact e.trans_eq (by unfold ell; ring)

lemma stress_lip (hm : Kernel m)
    (h : Reg u) (h' : Reg v) (hu : Bnd 4 A u) (hv : Bnd 4 A v)
    (hd : Bnd 4 D (u-v)) (x : E) (j i : J) :
    ‖stress m u x j i - stress m v x j i‖ * wt 4 x ≤ 64*ell*A*D := by
  rw [conv_sub hm h h' hu hv]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (wt_nn 4 x)).trans ?_
  rw [add_mul]
  exact (add_le_add (conv_lip_aux hm hd hu x j i)
    (conv_lip_aux hm hv hd x j i)).trans_eq (by ring)

end

section

/- ### Leray projection of the divergence of the stress -/

def flux (x : E) (q : Tensor) (i : J) : ℂ := ∑ j, (x j : ℂ) * q j i
def pres (x : E) (q : Tensor) : ℂ :=
  -(∑ i, (x i : ℂ) * flux x q i) / (↑(‖x‖^2 : ℝ) : ℂ)
def proj (x : E) (q : Tensor) (i : J) : ℂ :=
  -ii * (flux x q i + (x i : ℂ) * pres x q)

def divZero (u : Field) : Prop := ∀ x, ∑ i, (x i : ℂ) * u i x = 0
def herm (u : Field) : Prop := ∀ i x, u i (-x) = conj (u i x)

lemma coord_sqC (x : E) : ∑ i, (x i : ℂ) * x i = (↑(‖x‖^2 : ℝ) : ℂ) := by
  rw [← coords_sq]; push_cast; simp only [sq]

lemma proj_sol (x : E) (q : Tensor) : ∑ i, (x i : ℂ) * proj x q i = 0 := by
  by_cases hz : x = 0
  · subst x; simp
  have hn : (↑(‖x‖^2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  calc
    _ = -ii * ((∑ i, (x i : ℂ) * flux x q i) +
        (∑ i, (x i : ℂ) * x i) * pres x q) := by
      simp only [proj, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [coord_sqC, pres, mul_div_cancel₀ _ hn, add_neg_cancel, mul_zero]

lemma flux_sub (x : E) (p q : Tensor) (i : J) : flux x (p-q) i = flux x p i - flux x q i := by
  simp only [flux, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma proj_sub (x : E) (p q : Tensor) (i : J) : proj x (p-q) i = proj x p i - proj x q i := by
  simp only [proj, flux_sub, pres, mul_sub, Finset.sum_sub_distrib, neg_sub, sub_div]
  ring

lemma proj_conj (x : E) {p q : Tensor} (h : ∀ j i, p j i = conj (q j i)) (i : J) :
    proj (-x) p i = conj (proj x q i) := by
  have e (j : J) : flux (-x) p j = -conj (flux x q j) := by
    simp [flux, h, Finset.sum_neg_distrib]
  have e' : pres (-x) p = conj (pres x q) := by
    simp [pres, e]
  simp [proj, e, e', ii_conj]; ring

variable {x : E} {q : Tensor} {A : ℝ}

lemma flux_bd (h : ∀ j i, ‖q j i‖ ≤ A) (x : E) (i : J) :
    ‖flux x q i‖ ≤ 3 * (‖x‖ * A) := by
  apply norm3
  intro j; rw [norm_mul]
  exact mul_le_mul (coord_norm _ _) (h j i) (norm_nonneg _) (norm_nonneg _)

lemma pres_bd (h : ∀ j i, ‖q j i‖ ≤ A) (x : E) : ‖pres x q‖ ≤ 9 * A := by
  have ha := (norm_nonneg _).trans (h 0 0)
  by_cases hx : x = 0
  · subst x; simp [pres]; positivity
  have hh : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [pres, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sq_pos_of_pos hh), div_le_iff₀ (sq_pos_of_pos hh)]
  refine (norm3 (a := ‖x‖ * (3 * (‖x‖ * A))) ?_).trans_eq (by ring)
  intro i; rw [norm_mul]
  exact mul_le_mul (coord_norm _ _) (flux_bd h x i) (norm_nonneg _) (norm_nonneg _)

def pc : ℝ := 12 * tau
lemma pc_pos : 0 < pc := mul_pos (by norm_num) tau_pos

lemma proj_bd (h : ∀ j i, ‖q j i‖ ≤ A) (x : E) (i : J) :
    ‖proj x q i‖ ≤ pc * ‖x‖ * A := by
  rw [proj, norm_mul, norm_neg, ii_norm]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (d := ‖x‖ * (9*A)) (flux_bd h x i) ?_)) tau_pos.le).trans_eq ?_
  · rw [norm_mul]
    exact mul_le_mul (coord_norm _ _) (pres_bd h x) (norm_nonneg _) (norm_nonneg _)
  · unfold pc; ring

lemma proj_weight {k : ℕ} (h : ∀ j i, ‖q j i‖ * wt k x ≤ A) (i : J) :
    ‖proj x q i‖ * wt k x ≤ pc * ‖x‖ * A := by
  have hb := proj_bd (q := q) (A := A/wt k x) (fun j l =>
    (le_div_iff₀ (wt_pos _ _)).mpr (h j l)) x i
  apply (mul_le_mul_of_nonneg_right hb (wt_nn k x)).trans_eq
  rw [mul_assoc, div_mul_cancel₀ _ (wt_pos k x).ne']

end

section

def rhs (m : E → ℂ) (u : Field) : Field := fun i x => proj x (stress m u x) i
def force (m : E → ℂ) (K : ℝ) (u : Field) : Field :=
  fun i x => (damp K u : ℂ) * rhs m u i x

def growth (m : E → ℂ) (k : ℕ) (K : ℝ) : ℝ := pc * stressConst m k K
def lip (A : ℝ) : ℝ := pc * (64 * ell * A + (3 * (2*A*ell)) * (32*ell*A*A))

variable {m : E → ℂ} {u v : Field} {k : ℕ} {A B D K : ℝ}

lemma growth_nn (m : E → ℂ) (k : ℕ) (hK : 0 ≤ K) : 0 ≤ growth m k K :=
  mul_nonneg pc_pos.le (stressConst_nn _ _ hK)

lemma lip_nn (h : 0 ≤ A) : 0 ≤ lip A := by
  have := pc_pos
  have := ell_nn
  unfold lip; positivity

lemma force_bd (hm : Kernel m) (hK : 0 < K)
    (h : Reg u) (hu : Bnd 4 B u) (hw : Bnd k A u) (i : J) (x : E) :
    ‖force m K u i x‖ * wt k x ≤ growth m k K * A * ‖x‖ := by
  have hd := damp_pos hK u
  have hs : ∀ j i, ‖stress m u x j i‖ * wt k x ≤ (stressConst m k K * A) / damp K u :=
    fun j l => (le_div_iff₀ hd).mpr (by
      rw [mul_comm]; exact stress_damped_bd hm h hu hw hK x j l)
  rw [force, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (proj_weight hs i) hd.le).trans_eq ?_
  unfold growth; field_simp

lemma force_lip (hm : Kernel m) (hK : 1 ≤ K)
    (h : Reg u) (h' : Reg v) (hu : Bnd 4 A u) (hv : Bnd 4 A v)
    (hd : Bnd 4 D (u-v)) (i : J) (x : E) :
    ‖force m K u i x - force m K v i x‖ * wt 4 x ≤ lip A * D * ‖x‖ := by
  have he := zero_lt_one.trans_le hK
  have e := (damp_lip hK u v).trans (mass_lip h h' hu hv hd)
  have h₁ : ‖rhs m u i x - rhs m v i x‖ * wt 4 x ≤ pc * ‖x‖ * (64*ell*A*D) := by
    rw [rhs, rhs, ← proj_sub]
    exact proj_weight (q := stress m u x - stress m v x) (stress_lip hm h h' hu hv hd x) i
  have h₂ : ‖rhs m v i x‖ * wt 4 x ≤ pc * ‖x‖ * (32*ell*A*A) :=
    proj_weight (q := stress m v x) (conv_lip_aux hm hv hv x) i
  rw [force, force, show ∀ a b c d : ℂ, a*b-c*d = a*(b-d)+(a-c)*d by intros; ring]
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (wt_nn _ _)).trans ?_
  rw [add_mul, norm_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (damp_pos he u),
    mul_assoc (damp K u), mul_assoc |damp K u - damp K v|]
  have he' := (abs_nonneg _).trans e
  refine (add_le_add ((mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (wt_nn _ _))
    (damp_le he u)).trans h₁) (mul_le_mul e h₂
    (mul_nonneg (norm_nonneg _) (wt_nn _ _)) he')).trans_eq ?_
  unfold lip; ring

lemma force_sol (m : E → ℂ) (K : ℝ) (u : Field) : divZero (force m K u) := by
  intro x
  simp only [force, rhs, mul_left_comm _ (damp K u : ℂ), ← Finset.mul_sum, proj_sol, mul_zero]

lemma force_herm (hm : Kernel m) (K : ℝ) (hu : herm u) : herm (force m K u) := by
  intro i x
  rw [force, force, map_mul, Complex.conj_ofReal]
  exact congrArg _ (proj_conj x (p := stress m u (-x)) (q := stress m u x)
    (fun j l => conv_symm hm (hu j) (hu l) x) i)

end

section

/-- Joint measurability, with continuity in the time variable. -/
structure Nice (U : Path) : Prop where
  joint : ∀ i, Measurable (fun p : ℝ × E => U p.1 i p.2)
  ct : ∀ i x, Continuous (fun t => U t i x)

variable {m : E → ℂ} {U : Path} {B K : ℝ}

lemma Nice.reg (h : Nice U) (t : ℝ) : Reg (U t) :=
  fun i => (h.joint i).comp (measurable_const.prodMk measurable_id)

lemma Nice.mass_ct (h : Nice U) (hu : ∀ t, Bnd 4 B (U t)) :
    Continuous (fun t => mass (U t)) := by
  apply continuous_finsetSum
  intro i _
  exact continuous_of_dominated
    (fun t => (((h.reg t i).norm).pow_const 2).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖U t i x‖)] using
        (hu t).sq_bd i x)
    (env_int.const_mul (B^2))
    (Eventually.of_forall fun x => (h.ct i x).norm.pow 2)

lemma Nice.damp_ct (h : Nice U) (hu : ∀ t, Bnd 4 B (U t)) (hK : 0 < K) :
    Continuous (fun t => damp K (U t)) :=
  continuous_const.div ((h.mass_ct hu).max continuous_const)
    (fun _ => (hK.trans_le (le_max_right _ _)).ne')

lemma Nice.stress_meas (h : Nice U) (hm : Kernel m) (j i : J) :
    Measurable (fun p : ℝ × E => stress m (U p.1) p.2 j i) := by
  have e : Measurable (fun p : (ℝ × E) × E =>
      m p.2 * U p.1.1 j p.2 * U p.1.1 i (p.1.2-p.2)) :=
    ((hm.meas.comp measurable_snd).mul
      ((h.joint j).comp (measurable_fst.fst.prodMk measurable_snd))).mul
      ((h.joint i).comp (measurable_fst.fst.prodMk (measurable_fst.snd.sub measurable_snd)))
  exact e.stronglyMeasurable.integral_prod_right'.measurable

lemma Nice.stress_ct (h : Nice U) (hu : ∀ t, Bnd 4 B (U t)) (hm : Kernel m)
    (x : E) (j i : J) : Continuous (fun t => stress m (U t) x j i) := by
  apply continuous_of_dominated (F := fun t y => m y * U t j y * U t i (x-y))
    (bound := fun y => B^2 * env y)
  · intro t
    exact (hm.conv_int ((hu t).int (h.reg t) j) (h.reg t i)
      ((hu t).le i) x).aestronglyMeasurable
  · intro t; filter_upwards with y
    rw [norm_mul,norm_mul, mul_comm (‖m y‖ * _),sq,mul_assoc B]
    exact mul_le_mul ((hu t).le _ _) ((mul_le_of_le_one_left (norm_nonneg _) (hm.bd y)).trans
      (from_wt4 (hu t j y))) (by positivity) (hu t).nonneg
  · exact env_int.const_mul _
  · filter_upwards with y
    exact (continuous_const.mul (h.ct _ _)).mul (h.ct _ _)

lemma Nice.force (h : Nice U) (hu : ∀ t, Bnd 4 B (U t)) (hm : Kernel m)
    (hK : 0 < K) : Nice (fun t => BallFlow.force m K (U t)) := by
  constructor
  · intro i
    have hd := Complex.continuous_ofReal.measurable.comp ((h.damp_ct hu hK).measurable.comp
      (measurable_fst : Measurable (Prod.fst : ℝ × E → ℝ)))
    have hx (j : J) : Measurable (fun p : ℝ × E => (p.2 j : ℂ)) := by fun_prop
    have hq := h.stress_meas hm
    have hf (l : J) : Measurable (fun p : ℝ × E => flux p.2 (stress m (U p.1) p.2) l) :=
      Finset.measurable_sum _ fun j _ => (hx j).mul (hq j l)
    exact hd.mul (measurable_const.mul ((hf i).add ((hx i).mul
      ((Finset.measurable_sum _ fun j _ => (hx j).mul (hf j)).neg.div
      (Complex.continuous_ofReal.measurable.comp (measurable_snd.norm.pow_const 2))))))
  · intro i x
    have hf (l : J) : Continuous (fun t => flux x (stress m (U t) x) l) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (h.stress_ct hu hm x j l)
    have hp : Continuous (fun t => pres x (stress m (U t) x)) :=
      (continuous_finsetSum _ fun j _ => continuous_const.mul (hf j)).neg.div_const _
    exact (Complex.continuous_ofReal.comp (h.damp_ct hu hK)).mul (continuous_const.mul
      ((hf i).add (continuous_const.mul hp)))

end

section

/- ### A two-sided mild equation

Change the heat propagator on the left only, away from its origin in
parabolic coordinates. No backwards parabolic problem needs to be solved.
The modified kernel and all its derivatives are bounded. -/

def heat (z : ℝ) := Real.smoothTransition (z + 2) * Real.exp (-z)
def H : ℝ := Real.exp 4

lemma H_pos : 0 < H := Real.exp_pos _

lemma heat_smooth : ContDiff ℝ ∞ heat :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (contDiff_id.neg.exp)

lemma heat_ct : Continuous heat := heat_smooth.continuous

lemma heat_right {z : ℝ} (h : -1 ≤ z) : heat z = Real.exp (-z) := by
  rw [heat, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

lemma heat_left {z : ℝ} (h : z ≤ -2) : heat z = 0 := by
  rw [heat, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

lemma heat_zero : heat 0 = 1 := by rw [heat_right (by norm_num), neg_zero, Real.exp_zero]

lemma heat_bound (z : ℝ) : |heat z| ≤ H * Real.exp (-|z|) := by
  rcases le_total z (-2) with hz|hz
  · rw [heat_left hz, abs_zero]; exact (mul_pos H_pos (Real.exp_pos _)).le
  rw [heat, abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _),
    abs_of_pos (Real.exp_pos _)]
  apply (mul_le_of_le_one_left (Real.exp_pos _).le (Real.smoothTransition.le_one _)).trans
  rw [H, ← Real.exp_add, Real.exp_le_exp]
  rcases le_total 0 z with h|h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

lemma heat_le (z : ℝ) : |heat z| ≤ H :=
  (heat_bound z).trans (mul_le_of_le_one_right H_pos.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg z))))

lemma heat_jet_bound (n : ℕ) : ∃ C > (0 : ℝ), ∀ z, |iteratedDeriv n heat z| ≤ C := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    (heat_smooth.continuous_iteratedDeriv n (WithTop.coe_le_coe.mpr le_top)).continuousOn
  refine ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), fun z => ?_⟩
  rcases lt_or_ge z (-3) with hz|hz
  · have e : heat =ᶠ[𝓝 z] (fun _ => (0:ℝ)) :=
      (gt_mem_nhds (show z < -2 by linarith) : ∀ᶠ w in 𝓝 z, w < -2).mono
        fun _ hw => heat_left hw.le
    simp only [e.iteratedDeriv_eq n, iteratedDeriv_const, ite_self, abs_zero]
    exact zero_le_one.trans (le_max_right _ _)
  rcases le_or_gt z 0 with hz'|hz'
  · exact (hB z ⟨hz,hz'⟩).trans (le_max_left _ _)
  have e : heat =ᶠ[𝓝 z] (fun w => Real.exp (-w)) :=
    (lt_mem_nhds hz' : ∀ᶠ w in 𝓝 z, 0 < w).mono fun _ hw => heat_right (by linarith)
  have ex : iteratedDeriv n Real.exp = Real.exp := by
    clear hB
    induction n with
    | zero => simp
    | succ n ih => rw [iteratedDeriv_succ', Real.deriv_exp, ih]
  rw [e.iteratedDeriv_eq n, iteratedDeriv_comp_neg, ex, smul_eq_mul, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
  exact (Real.exp_le_one_iff.mpr (by linarith)).trans (le_max_right _ _)

end

section

def vol (d : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in (0:ℝ)..t, (heat (d*(t-s)) : ℂ) * f s

lemma vol_ct (d : ℝ) {f : ℝ → ℂ} (hf : Continuous f) : Continuous (vol d f) := by
  let G := fun (t s : ℝ) => (heat (d*(t-s)) : ℂ) * f s
  have h : Continuous (Function.uncurry G) :=
    (Complex.continuous_ofReal.comp (heat_ct.comp
      (continuous_const.mul (continuous_fst.sub continuous_snd)))).mul (hf.comp continuous_snd)
  exact (intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := 0) h).comp (continuous_id.prodMk continuous_id)

lemma vol_sub (d : ℝ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (t : ℝ) :
    vol d f t - vol d g t = vol d (fun s => f s - g s) t := by
  have hc : Continuous (fun s => (heat (d * (t-s)) : ℂ)) :=
    Complex.continuous_ofReal.comp (heat_ct.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  simp only [vol, mul_sub (α := ℂ)]
  exact (intervalIntegral.integral_sub (μ := volume) (a := 0) (b := t) ((hc.mul hf).intervalIntegrable _ _)
    ((hc.mul hg).intervalIntegrable _ _)).symm

lemma path_in {z : ℝ} (t : ℝ) (hz : z ∈ Icc (0:ℝ) 1) : t*z ∈ uIcc (0:ℝ) t := by
  rcases le_total 0 t with h|h
  · exact mem_uIcc.mpr (.inl ⟨mul_nonneg h hz.1, mul_le_of_le_one_right h hz.2⟩)
  · exact mem_uIcc.mpr (.inr ⟨by nlinarith [hz.2], mul_nonpos_of_nonpos_of_nonneg h hz.1⟩)

lemma track {d b A w t : ℝ} {f : ℝ → ℂ} (hd : 0 ≤ d) (hb : 0 < b)
    (ha : 0 ≤ A) (hw : 0 ≤ w)
    (h : ∀ s ∈ uIcc (0:ℝ) t, ‖f s‖ * w ≤ A * Real.exp (b*|s|)) :
    ‖vol d f t‖ * w ≤ H * A / (d+b) * Real.exp (b*|t|) := by
  have hH := H_pos
  have hdb := add_pos_of_nonneg_of_pos hd hb
  by_cases ht : t = 0
  · subst t; simp only [vol, intervalIntegral.integral_same, norm_zero, zero_mul]; positivity
  let r := (d+b) * |t|
  have hr : 0 < r := mul_pos hdb (abs_pos.mpr ht)
  let L := H * A * Real.exp (-(d*|t|))
  have hL : 0 ≤ L := by unfold L; positivity
  have bnd (z : ℝ) (hz : z ∈ Ioc (0:ℝ) 1) :
      ‖(heat (d*(t-t*z)) : ℂ) * f (t*z) * (w : ℂ)‖ ≤ L * Real.exp (r*z) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hw, mul_assoc]
    refine (mul_le_mul (heat_bound _) (h _ (path_in t ⟨hz.1.le,hz.2⟩))
      (mul_nonneg (norm_nonneg _) hw) (by positivity)).trans_eq ?_
    have he : |d * (t-t*z)| = d * (|t| * (1-z)) := by
      rw [abs_mul, abs_of_nonneg hd, ← mul_one_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hz.2)]
    rw [he, abs_mul t z, abs_of_pos hz.1]
    unfold L r
    rw [mul_mul_mul_comm H, ← Real.exp_add, mul_assoc (H*A), ← Real.exp_add]
    ring_nf
  have hi := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (μ := volume) (Eventually.of_forall bnd)
    ((show Continuous (fun z => L * Real.exp (r*z)) by fun_prop).intervalIntegrable _ _)
  rw [intervalIntegral.integral_mul_const, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hw, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left Real.exp hr.ne', mul_one, mul_zero,
    integral_exp, Real.exp_zero, smul_eq_mul] at hi
  have e : vol d f t = t • (∫ z in (0:ℝ)..1, (heat (d * (t-t*z)) : ℂ) * f (t*z)) := by
    simpa only [mul_zero, mul_one, vol] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun s => (heat (d * (t-s)) : ℂ) * f s) t).symm
  rw [e, norm_smul, Real.norm_eq_abs, mul_assoc]
  refine (mul_le_mul_of_nonneg_left hi (abs_nonneg t)).trans ?_
  calc
    _ ≤ |t| * (L * (r⁻¹ * Real.exp r)) := by gcongr; linarith
    _ = _ := by
      unfold L
      have e' : Real.exp (-(d*|t|)) * Real.exp r = Real.exp (b*|t|) := by
        rw [← Real.exp_add]; congr 1; unfold r; ring
      rw [← e']
      have et : 0 < |t| := abs_pos.mpr ht
      unfold r; field_simp

end

section

def freq (a : ℝ) (x : E) := a * ‖x‖^2
lemma freq_nn {a : ℝ} (ha : 0 < a) (x : E) : 0 ≤ freq a x := by unfold freq; positivity

/-- An exponential time weight which makes the Volterra operator small
even after the loss of one derivative. -/
def rate (a L : ℝ) := 1 + (H*L)^2/a
lemma rate_pos {a : ℝ} (ha : 0 < a) (L : ℝ) : 0 < rate a L := by unfold rate; positivity

lemma rate_bd {a : ℝ} (ha : 0 < a) (L : ℝ) (x : E) :
    2 * (H*L) * ‖x‖ ≤ freq a x + rate a L := by
  unfold freq rate
  have h : 2 * (H*L) * ‖x‖ - a * ‖x‖ ^ 2 ≤ (H * L) ^ 2 / a := by
    rw [le_div_iff₀ ha]
    nlinarith [sq_nonneg (a * ‖x‖ - H * L)]
  linarith

lemma vol_half {a L D w t : ℝ} {f : ℝ → ℂ}
    (ha : 0 < a) (hl : 0 ≤ L) (hd : 0 ≤ D) (hw : 0 ≤ w) (x : E)
    (h : ∀ s ∈ uIcc (0:ℝ) t, ‖f s‖ * w ≤ L * (D * Real.exp (rate a L * |s|)) * ‖x‖) :
    ‖vol (freq a x) f t‖ * w ≤ (D/2) * Real.exp (rate a L * |t|) := by
  have he := add_pos_of_nonneg_of_pos (freq_nn ha x) (rate_pos ha L)
  refine (track (A := L*‖x‖*D) (freq_nn ha x) (rate_pos ha L) (by positivity) hw
    (fun s hs => (h s hs).trans_eq (by ring))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [div_le_iff₀ he]
  linarith only [mul_le_mul_of_nonneg_right (rate_bd ha L x) hd]

lemma vol_gain {a L t : ℝ} {f : ℝ → ℂ} {k : ℕ}
    (ha : 0 < a) (hl : 0 ≤ L) (x : E)
    (h : ∀ s ∈ uIcc (0:ℝ) t, ‖f s‖ * wt k x ≤ L * ‖x‖) :
    ‖vol (freq a x) f t‖ * wt (k+1) x ≤ H * L * (1+2/a) * Real.exp |t| := by
  have e := track (A := L*‖x‖) (freq_nn ha x) zero_lt_one
    (mul_nonneg hl (norm_nonneg _)) (wt_nn k x) (t := t) (f := f)
    (fun s hs => (h s hs).trans (le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp_iff.mpr (by positivity))))
  rw [one_mul] at e
  have hb : ‖x‖ * (1 + ‖x‖) ≤ (1 + 2/a) * (freq a x + 1) := by
    have hp := (show 0 < 2/a by positivity)
    unfold freq
    field_simp
    nlinarith [mul_pos ha (show 0 < ‖x‖^2 - ‖x‖ + 1 by nlinarith [sq_nonneg (‖x‖-1/2)]),
      mul_nonneg (sq_nonneg a) (sq_nonneg ‖x‖)]
  rw [wt_add, ← mul_assoc, show wt 1 x = 1 + ‖x‖ by simp [wt]]
  refine (mul_le_mul_of_nonneg_right e (by positivity)).trans ?_
  rw [mul_right_comm, div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [div_le_iff₀ (add_pos_of_nonneg_of_pos (freq_nn ha x) zero_lt_one)]
  linarith only [mul_le_mul_of_nonneg_left hb (mul_nonneg H_pos.le hl)]

def clip (T t : ℝ) : ℝ := max (-T) (min T t)
lemma clip_ct (T : ℝ) : Continuous (clip T) := continuous_const.max (continuous_const.min continuous_id)

lemma clip_abs {T : ℝ} (h : 0 ≤ T) (t : ℝ) : |clip T t| ≤ T :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

lemma clip_eq {T t : ℝ} (h : |t| ≤ T) : clip T t = t := by
  rw [clip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

lemma abs_segment {t s : ℝ} (hs : s ∈ uIcc (0:ℝ) t) : |s| ≤ |t| := by
  rcases mem_uIcc.mp hs with h|h
  · rw [abs_of_nonneg h.1]; exact h.2.trans (le_abs_self _)
  · rw [abs_of_nonpos h.2]; exact (neg_le_neg h.1).trans (neg_le_abs _)

end

section

/-- Mild evolution with prescribed forcing. -/
def mild (a : ℝ) (F : Field) (W : Path) : Path := fun t i x =>
  (heat (freq a x * t) : ℂ) * F i x + vol (freq a x) (fun s => W s i x) t

def phi (a T : ℝ) (m : E → ℂ) (K : ℝ) (F : Field) (U : Path) : Path :=
  fun t => mild a F (fun s => force m K (U s)) (clip T t)

variable {W : Path} {F : Field}

lemma vol_meas (a : ℝ) (h : Nice W) (i : J) :
    Measurable (fun p : ℝ × E => vol (freq a p.2) (fun s => W s i p.2) p.1) := by
  let G := fun (p : ℝ × E) (z : ℝ) =>
    (heat (freq a p.2 * (p.1-p.1*z)) : ℂ) * W (p.1*z) i p.2
  have hg : Measurable (Function.uncurry G) := by
    apply Measurable.mul
    · apply Continuous.measurable
      apply Complex.continuous_ofReal.comp
      apply heat_ct.comp
      unfold freq; fun_prop
    · exact (h.joint i).comp
        ((measurable_fst.fst.mul measurable_snd).prodMk measurable_fst.snd)
  have eq (p : ℝ × E) : vol (freq a p.2) (fun s => W s i p.2) p.1 =
      p.1 • ∫ z in Ioc (0:ℝ) 1, G p z := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simpa only [G, vol, mul_zero, mul_one] using
      (intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
        (fun s => (heat (freq a p.2*(p.1-s)) : ℂ) * W s i p.2) p.1).symm
  simp_rw [eq]
  exact measurable_fst.smul (hg.stronglyMeasurable.integral_prod_right (f := G)).measurable

lemma Nice.mild (h : Nice W) (a : ℝ) (hf : Reg F) : Nice (BallFlow.mild a F W) := by
  constructor
  · intro i
    have e : Continuous (fun p : ℝ × E => (heat (freq a p.2 * p.1) : ℂ)) :=
      Complex.continuous_ofReal.comp (heat_ct.comp (by unfold freq; fun_prop))
    exact (e.measurable.mul ((hf i).comp measurable_snd)).add (vol_meas a h i)
  · intro i x
    exact ((Complex.continuous_ofReal.comp (heat_ct.comp (continuous_const.mul
      continuous_id))).mul continuous_const).add (vol_ct _ (h.ct i x))

lemma mild_herm (a : ℝ) (hf : herm F) (hw : ∀ t, herm (W t)) (t : ℝ) :
    herm (mild a F W t) := by
  intro i x
  simp only [mild, freq, norm_neg, hf i x, vol, hw _ i x, intervalIntegral, map_add,
    map_sub, ← integral_conj, map_mul, Complex.conj_ofReal]

lemma mild_sol (a : ℝ) (hf : divZero F) (h : Nice W) (hw : ∀ t, divZero (W t))
    (t : ℝ) : divZero (mild a F W t) := by
  intro x
  let d := freq a x
  have hc : Continuous (fun s => (heat (d * (t-s)) : ℂ)) :=
    Complex.continuous_ofReal.comp (heat_ct.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  let g := fun (i : J) (s : ℝ) => (x i : ℂ) * ((heat (d*(t-s)) : ℂ) * W s i x)
  have hi (i : J) (_ : i ∈ Finset.univ) : IntervalIntegrable (g i) volume 0 t :=
    (continuous_const.mul (hc.mul (h.ct i x))).intervalIntegrable _ _
  have e (s : ℝ) : ∑ i, g i s = 0 := by
    simp only [g, mul_left_comm _ (heat _ : ℂ), ← Finset.mul_sum, hw s x, mul_zero]
  simp only [mild, mul_add, Finset.sum_add_distrib, mul_left_comm _ (heat _ : ℂ),
    ← Finset.mul_sum, hf x, mul_zero, zero_add, vol, ← intervalIntegral.integral_const_mul]
  simp_rw [← mul_left_comm _ (heat _ : ℂ)]
  change (∑ i, ∫ s in (0:ℝ)..t, g i s) = 0
  rw [← intervalIntegral.integral_finsetSum hi]
  simp only [e,intervalIntegral.integral_zero]

lemma Nice.phi {m : E → ℂ} {B K : ℝ} (h : Nice W) (a T : ℝ) (hm : Kernel m)
    (hK : 0 < K) (hf : Reg F) (hu : ∀ t, Bnd 4 B (W t)) :
    Nice (BallFlow.phi a T m K F W) := by
  have h' := (h.force hu hm hK).mild a hf
  suffices haux : ∀ V : Path, Nice V → Nice (fun t => V (clip T t)) from haux _ h'
  intro V hv
  exact ⟨fun i => (hv.joint i).comp
      (((clip_ct T).measurable.comp measurable_fst).prodMk measurable_snd),
    fun i x => (hv.ct i x).comp (clip_ct T)⟩

end

section

/- ### Two weighted sup estimates

The first rate is chosen from the linear growth estimate. This fixes a
finite tube on the entire time slab. A second rate, which can be much
larger, makes the map contractive inside this tube. -/

structure Data where
  a : ℝ
  T : ℝ
  K : ℝ
  m : E → ℂ
  F : Field
  A : ℝ
  ha : 0 < a
  ht : 0 ≤ T
  hk : 1 ≤ K
  hm : Kernel m
  reg : Reg F
  sol : divZero F
  real : herm F
  init : Bnd 4 A F

def timeWt (T b t : ℝ) : ℝ := Real.exp (b * |clip T t|)

lemma time_ge {b : ℝ} (h : 0 < b) (T t : ℝ) : 1 ≤ timeWt T b t :=
  Real.one_le_exp_iff.mpr (by positivity)

lemma time_le {T b : ℝ} (h : 0 < b) (hT : 0 ≤ T) (t : ℝ) :
    timeWt T b t ≤ Real.exp (b*T) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (clip_abs hT t) h.le)

namespace Data
variable (d : Data)

def amp := 2 * (H * d.A)
def b := rate d.a (growth d.m 4 d.K)
def R := d.amp * Real.exp (d.b*d.T)
def c := rate d.a (lip d.R)
def act := phi d.a d.T d.m d.K d.F

lemma K_pos : 0 < d.K := zero_lt_one.trans_le d.hk
lemma amp_nn : 0 ≤ d.amp := mul_nonneg zero_le_two (mul_nonneg H_pos.le d.init.nonneg)
lemma b_pos : 0 < d.b := rate_pos d.ha _
lemma c_pos : 0 < d.c := rate_pos d.ha _
lemma R_nn : 0 ≤ d.R := mul_nonneg d.amp_nn (Real.exp_pos _).le

structure Tube (U : Path) : Prop where
  nice : Nice U
  sol : ∀ t, divZero (U t)
  hermitian : ∀ t, herm (U t)
  size : ∀ t, Bnd 4 (d.amp * timeWt d.T d.b t) (U t)

def Close (D : ℝ) (U V : Path) : Prop :=
  ∀ t, Bnd 4 (D * timeWt d.T d.c t) (U t - V t)

variable {d} {U V : Path} {D : ℝ}

lemma Tube.bound (h : d.Tube U) (t : ℝ) : Bnd 4 d.R (U t) :=
  (h.size t).mono le_rfl (mul_le_mul_of_nonneg_left (time_le d.b_pos d.ht t) d.amp_nn)

lemma Tube.step (h : d.Tube U) : d.Tube (d.act U) := by
  have hf := h.nice.force h.bound d.hm d.K_pos
  refine ⟨h.nice.phi d.a d.T d.hm d.K_pos d.reg h.bound,
    fun t => mild_sol _ d.sol hf (fun _ => force_sol _ _ _) _,
    fun t => mild_herm _ d.real (fun s => force_herm d.hm d.K (h.hermitian s)) _, ?_⟩
  intro t i x
  let t' := clip d.T t
  have e : ‖(heat (freq d.a x * t') : ℂ) * d.F i x‖ * wt 4 x ≤
      d.amp / 2 * timeWt d.T d.b t := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    refine (mul_le_mul (heat_le _) (d.init i x)
      (mul_nonneg (norm_nonneg _) (wt_nn _ _)) H_pos.le).trans ?_
    have ha : H * d.A = d.amp / 2 := by unfold amp; ring
    exact (ha.le.trans (le_mul_of_one_le_right (div_nonneg d.amp_nn zero_le_two) (time_ge d.b_pos _ _)))
  have w : ‖vol (freq d.a x) (fun s => force d.m d.K (U s) i x) t'‖ * wt 4 x ≤
      d.amp / 2 * timeWt d.T d.b t := by
    apply vol_half d.ha (growth_nn d.m 4 d.K_pos.le) d.amp_nn (wt_nn _ _) x
    intro s hs
    have hs' : |s| ≤ d.T := (abs_segment hs).trans (clip_abs d.ht t)
    have g := force_bd d.hm d.K_pos (h.nice.reg s) (h.bound s) (h.size s) i x
    rwa [timeWt, clip_eq hs'] at g
  change ‖(heat (freq d.a x * t') : ℂ) * d.F i x +
    vol (freq d.a x) (fun s => force d.m d.K (U s) i x) t'‖ * wt 4 x ≤ _
  refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (wt_nn _ _)).trans ?_
  rw [add_mul]; exact (add_le_add e w).trans_eq (by ring)

lemma Tube.contract (hu : d.Tube U) (hv : d.Tube V) (hd : 0 ≤ D)
    (h : d.Close D U V) : d.Close (D/2) (d.act U) (d.act V) := by
  intro t i x
  have cu := (hu.nice.force hu.bound d.hm d.K_pos).ct i x
  have cv := (hv.nice.force hv.bound d.hm d.K_pos).ct i x
  simp only [act, phi, mild, Pi.sub_apply, add_sub_add_left_eq_sub]
  rw [vol_sub _ cu cv]
  apply vol_half d.ha (lip_nn d.R_nn) hd (wt_nn _ _) x
  intro s hs
  have hs' : |s| ≤ d.T := (abs_segment hs).trans (clip_abs d.ht t)
  have e := force_lip d.hm d.hk (hu.nice.reg s) (hv.nice.reg s) (hu.bound s) (hv.bound s)
    (h s) i x
  rwa [timeWt, clip_eq hs'] at e

end Data

end

section

namespace Data
variable (d : Data)

def iter : ℕ → Path
  | 0 => 0
  | n+1 => d.act (iter n)

lemma iter_tube (n : ℕ) : d.Tube (d.iter n) := by
  induction n with
  | zero =>
    rw [iter]
    refine ⟨⟨fun _ => measurable_const, fun _ _ => continuous_const⟩,
      fun t x => by simp, fun i t x => by simp, ?_⟩
    intro t i x
    simp only [Pi.zero_apply, norm_zero, zero_mul]
    exact mul_nonneg d.amp_nn (Real.exp_pos _).le
  | succ n h => exact h.step

def coeff (n : ℕ) : ℝ := (d.R+d.R) * (1/2)^n
lemma coeff_nn (n : ℕ) : 0 ≤ d.coeff n :=
  mul_nonneg (add_nonneg d.R_nn d.R_nn) (by positivity)
lemma coeff_lim : Tendsto d.coeff atTop (𝓝 0) := by
  simpa only [mul_zero] using! (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).const_mul (d.R+d.R)

lemma diff (n : ℕ) : d.Close (d.coeff n) (d.iter n) (d.iter (n+1)) := by
  induction n with
  | zero =>
    intro t
    apply (((d.iter_tube 0).bound t).sub ((d.iter_tube 1).bound t)).mono le_rfl
    rw [coeff,pow_zero,mul_one]
    exact le_mul_of_one_le_right (add_nonneg d.R_nn d.R_nn) (time_ge d.c_pos _ _)
  | succ n h =>
    rw [show d.coeff (n+1) = d.coeff n / 2 by unfold coeff; rw [pow_succ]; ring]
    exact (d.iter_tube n).contract (d.iter_tube (n+1)) (d.coeff_nn n) h

lemma diff_dist (t : ℝ) (i : J) (x : E) (n : ℕ) :
    dist (d.iter n t i x) (d.iter (n+1) t i x) ≤
      ((d.R+d.R) * timeWt d.T d.c t / wt 4 x) * (1/2)^n := by
  rw [dist_eq_norm, div_mul_eq_mul_div, le_div_iff₀ (wt_pos _ _)]
  exact (d.diff n t i x).trans_eq (by unfold coeff; ring)

lemma point_lim (t : ℝ) (i : J) (x : E) :
    ∃ z : ℂ, Tendsto (fun n => d.iter n t i x) atTop (𝓝 z) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (by norm_num : (1/2:ℝ) < 1) (d.diff_dist t i x))

def limit : Path := fun t i x => (d.point_lim t i x).choose

lemma tends (t : ℝ) (i : J) (x : E) :
    Tendsto (fun n => d.iter n t i x) atTop (𝓝 (d.limit t i x)) :=
  (d.point_lim t i x).choose_spec

lemma tail (n : ℕ) : d.Close (2 * d.coeff n) (d.iter n) d.limit := by
  intro t i x
  have e := dist_le_of_le_geometric_of_tendsto (1/2) _ (by norm_num) (d.diff_dist t i x)
    (d.tends t i x) n
  rw [dist_eq_norm] at e
  refine (mul_le_mul_of_nonneg_right e (wt_nn 4 x)).trans_eq ?_
  have := wt_pos 4 x
  unfold coeff
  field_simp; ring

lemma limit_tube : d.Tube d.limit := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    exact measurable_of_tendsto_metrizable
      (fun n => (d.iter_tube n).nice.joint i)
      (tendsto_pi_nhds.mpr fun p => d.tends p.1 i p.2)
  · intro i x
    have hu : TendstoUniformly (fun n t => d.iter n t i x) (fun t => d.limit t i x) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have ht := (d.coeff_lim.const_mul 2).mul_const (Real.exp (d.c*d.T))
      rw [mul_zero, zero_mul] at ht
      filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn t
      rw [dist_comm, dist_eq_norm]
      exact (((d.tail n t).le i x).trans (mul_le_mul_of_nonneg_left
        (time_le d.c_pos d.ht t) (mul_nonneg zero_le_two (d.coeff_nn _)))).trans_lt hn
    exact hu.continuous (Eventually.frequently
      (Eventually.of_forall fun n => (d.iter_tube n).nice.ct i x))
  · intro t x
    have he := tendsto_finsetSum Finset.univ fun i _ => (d.tends t i x).const_mul (x i : ℂ)
    exact tendsto_nhds_unique he (tendsto_const_nhds.congr
      (fun n => ((d.iter_tube n).sol t x).symm))
  · intro t i x
    apply tendsto_nhds_unique (d.tends t i (-x))
    exact ((Complex.continuous_conj.tendsto _).comp (d.tends t i x)).congr
      (fun n => ((d.iter_tube n).hermitian t i x).symm)
  · intro t i x
    exact le_of_tendsto ((d.tends t i x).norm.mul_const (wt 4 x))
      (Eventually.of_forall fun n => (d.iter_tube n).size t i x)

lemma fixed : d.act d.limit = d.limit := by
  funext t i x
  have ht := (d.tends t i x).comp (tendsto_add_atTop_nat 1)
  apply Eq.symm
  refine tendsto_nhds_unique ht (tendsto_iff_dist_tendsto_zero.mpr ?_)
  have e := (d.coeff_lim.mul_const (timeWt d.T d.c t))
  rw [zero_mul] at e
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) e
  have h := (d.iter_tube n).contract d.limit_tube
    (mul_nonneg zero_le_two (d.coeff_nn n)) (d.tail n)
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h
  rw [dist_eq_norm]
  exact (h t).le i x

end Data

end

section

def Fast (u : Field) : Prop := ∀ k, ∃ C : ℝ, Bnd k C u
def FastPath (U : Path) : Prop := ∀ k, ∃ C : ℝ, ∀ t, Bnd k C (U t)
lemma FastPath.at_time {U : Path} (h : FastPath U) (t : ℝ) : Fast (U t) := by
  intro k; obtain ⟨C,e⟩ := h k; exact ⟨C,e t⟩

namespace Data
variable (d : Data)

def W : Path := fun s => force d.m d.K (d.limit s)
lemma nice_w : Nice d.W := d.limit_tube.nice.force d.limit_tube.bound d.hm d.K_pos

lemma formula (t : ℝ) :
    d.limit t = mild d.a d.F d.W (clip d.T t) := (congrFun d.fixed t).symm

lemma mild_eq {t : ℝ} (h : |t| ≤ d.T) :
    d.limit t = mild d.a d.F d.W t := by rw [d.formula t, clip_eq h]

lemma initial : d.limit 0 = d.F := by
  rw [d.mild_eq (by simpa using d.ht)]
  funext i x; simp [mild,vol,heat_zero]

/-- With the energy cutoff in place, every iteration of the estimate
gains a full power of frequency, uniformly down to time zero. -/
lemma smooth_space (hf : Fast d.F) : FastPath d.limit := by
  intro k
  induction k with
  | zero => exact ⟨d.R, fun t => (d.limit_tube.bound t).mono (Nat.zero_le 4) le_rfl⟩
  | succ k ih =>
    obtain ⟨A,hA⟩ := ih
    obtain ⟨B,hB⟩ := hf (k+1)
    let L := growth d.m k d.K * A
    have hl : 0 ≤ L := mul_nonneg (growth_nn _ _ d.K_pos.le) (hA 0).nonneg
    refine ⟨H*B + H*L*(1+2/d.a)*Real.exp d.T, ?_⟩
    intro t i x
    rw [d.formula t,mild]
    apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (wt_nn _ _)).trans
    rw [add_mul]
    apply add_le_add
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul (heat_le _) (hB i x)
        (mul_nonneg (norm_nonneg _) (wt_nn _ _)) H_pos.le
    · refine (vol_gain d.ha hl x (fun s _ =>
        force_bd d.hm d.K_pos (d.limit_tube.nice.reg s) (d.limit_tube.bound s)
          (hA s) i x)).trans ?_
      have := H_pos
      have := d.ha
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (clip_abs d.ht t))
        (by positivity)

lemma fast_w (hf : Fast d.F) : FastPath d.W := by
  intro k
  obtain ⟨A,hA⟩ := d.smooth_space hf (k+1)
  refine ⟨growth d.m (k+1) d.K * A, ?_⟩
  intro t i x
  have hb : 0 ≤ growth d.m (k+1) d.K * A :=
    mul_nonneg (growth_nn _ _ d.K_pos.le) (hA t).nonneg
  have e := force_bd d.hm d.K_pos (d.limit_tube.nice.reg t) (d.limit_tube.bound t)
    (hA t) i x
  rw [wt_add, show wt 1 x = 1 + ‖x‖ by simp [wt], ← mul_assoc] at e
  exact le_of_mul_le_mul_right (e.trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hb)) (by positivity)

end Data

end

section

/- ### Cancellation of energy transfer

Keep the two velocity factors at -x and x-y. Their product is
invariant under x ↦ y-x, whereas the contracted frequency changes sign.
All the exchanges below are between absolutely integrable functions. -/

def tri (m : E → ℂ) (u : Field) (i : J) (x y : E) : ℂ :=
  ∑ j, (u i (-x) * (x j : ℂ)) * (m y * u j y * u i (x-y))

variable {u : Field} {m : E → ℂ}

lemma coord_int {f : E → ℂ} {C : ℝ} (h : Measurable f)
    (hf : ∀ x, ‖f x‖ * wt 5 x ≤ C) (j : J) :
    Integrable (fun x => (x j : ℂ) * f x) := by
  apply int_of_bound (a := C) (by apply Measurable.aestronglyMeasurable; fun_prop)
  intro x
  rw [norm_mul, mul_comm ‖(x j : ℂ)‖, mul_assoc]
  apply le_trans _ (hf x)
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [show wt 5 x = (1 + ‖x‖) * wt 4 x by unfold wt; ring]
  exact mul_le_mul_of_nonneg_right ((coord_norm _ _).trans
    (le_add_of_nonneg_left zero_le_one)) (wt_nn _ _)

lemma Fast.coord {u : Field} (h : Fast u) (hu : Reg u) (i j : J) :
    Integrable (fun x => (x j : ℂ) * u i x) := by
  obtain ⟨_, he⟩ := h 5
  exact coord_int (hu i) (he i) j

lemma tri_int (hm : Kernel m) (h : Reg u) (hu : Fast u) (i : J) :
    Integrable (Function.uncurry (tri m u i)) (volume.prod volume) := by
  obtain ⟨C,hC⟩ := hu 4
  refine integrable_finsetSum (f := fun j (p : E × E) =>
    (u i (-p.1) * (p.1 j : ℂ)) * (m p.2 * u j p.2 * u i (p.1-p.2))) Finset.univ ?_
  intro j _
  have hf : Integrable (fun x : E => u i (-x) * (x j : ℂ)) := by
    obtain ⟨A,hA⟩ := hu 5
    have he := coord_int (f := fun x => u i (-x)) (C := A)
      ((h i).comp measurable_neg) (fun x => by simpa [wt] using hA i (-x)) j
    simpa only [mul_comm] using he
  have hg := hm.mul_int (hC.int h j)
  have ht := (hf.mul_prod hg).mul_bdd
    ((h i).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    (Eventually.of_forall fun p => hC.le i (p.1-p.2))
  simpa only [mul_assoc] using! ht

lemma tri_flux (hm : Kernel m) (h : Reg u) (hu : Fast u) (i : J) (x : E) :
    (∫ y, tri m u i x y) = u i (-x) * flux x (stress m u x) i := by
  obtain ⟨C,hC⟩ := hu 4
  have hi (j : J) (_ : j ∈ Finset.univ) :
      Integrable (fun y => (u i (-x)*(x j : ℂ)) * (m y*u j y*u i (x-y))) :=
    (hm.conv_int (hC.int h j) (h i) (hC.le i) x).const_mul _
  rw [show (∫ y, tri m u i x y) = _ from integral_finsetSum _ hi]
  simp only [flux,stress,conv,Finset.mul_sum,integral_const_mul,mul_assoc]

lemma tri_flip (hd : divZero u) (m : E → ℂ) (i : J) (x y : E) :
    tri m u i (y-x) y = -tri m u i x y := by
  apply eq_neg_of_add_eq_zero_left
  unfold tri
  rw [← Finset.sum_add_distrib]
  calc
    _ = (u i (-x) * m y * u i (x-y)) * ∑ j, (y j : ℂ) * u j y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [neg_sub, sub_right_comm y x y, sub_self, zero_sub, PiLp.sub_apply,
        Complex.ofReal_sub]; ring
    _ = 0 := by rw [hd y, mul_zero]

lemma flux_int_zero (hm : Kernel m) (h : Reg u) (hu : Fast u) (hd : divZero u) (i : J) :
    Integrable (fun x => u i (-x) * flux x (stress m u x) i) ∧
    (∫ x, u i (-x) * flux x (stress m u x) i) = 0 := by
  simp_rw [← tri_flux hm h hu]
  refine ⟨(tri_int hm h hu i).integral_prod_left, ?_⟩
  rw [integral_integral_swap (tri_int hm h hu i)]
  have e (y : E) : ∫ x, tri m u i x y = 0 := by
    have hq := integral_sub_left_eq_self (fun x => tri m u i x y) volume y
    simp only [tri_flip hd, integral_neg] at hq
    exact neg_eq_self.mp hq
  simp only [e,integral_zero]

end

section

def work (u v : Field) (x : E) := ∑ i, 2 * ⟪u i x, v i x⟫

def velo (a : ℝ) (u v : Field) : Field := fun i x => v i x - freq a x • u i x

variable {m : E → ℂ} {u : Field} {a : ℝ}

lemma work_le (ha : 0 < a) (u v : Field) (x : E) :
    work u (velo a u v) x ≤ work u v x := by
  apply Finset.sum_le_sum
  intro i _
  rw [velo, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_left (sub_le_self _
    (mul_nonneg (freq_nn ha x) (sq_nonneg _))) zero_le_two

lemma sol_conj (hd : divZero u) (x : E) : ∑ i, (x i : ℂ) * conj (u i x) = 0 := by
  simpa using congrArg (starRingEnd ℂ) (hd x)

lemma work_force_eq (hd : divZero u) (hr : herm u) (m : E → ℂ) (K : ℝ) (x : E) :
    work u (force m K u) x = 2 * ((damp K u : ℂ) * (-ii) *
      (∑ i, u i (-x) * flux x (stress m u x) i)).re := by
  have e : ∑ i, force m K u i x * conj (u i x) =
      (damp K u : ℂ) * (-ii) * (∑ i, u i (-x) * flux x (stress m u x) i) := by
    let q := stress m u x
    calc
      _ = (damp K u : ℂ) * (-ii) * ((∑ i, u i (-x) * flux x q i) +
          pres x q * ∑ i, (x i : ℂ) * conj (u i x)) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro i _
            rw [force,rhs,proj,hr]
            unfold q; ring
      _ = _ := by rw [sol_conj hd x, mul_zero, add_zero]
  rw [← e, Complex.re_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  rfl

lemma work_force (hm : Kernel m) (h : Reg u) (hu : Fast u) (hd : divZero u)
    (hr : herm u) (K : ℝ) :
    Integrable (work u (force m K u)) ∧ (∫ x, work u (force m K u) x) = 0 := by
  let F := fun (i : J) (x : E) => u i (-x) * flux x (stress m u x) i
  have hi (i : J) (_ : i ∈ Finset.univ) : Integrable (F i) :=
    (flux_int_zero hm h hu hd i).1
  let b := (damp K u : ℂ) * (-ii)
  let G := fun x => b * ∑ i, F i x
  have hg : Integrable G := (integrable_finsetSum _ hi).const_mul _
  have hv : work u (force m K u) = fun x => 2 * (G x).re :=
    funext (work_force_eq hd hr m K)
  have he : ∫ x, G x = 0 := by
    unfold G
    rw [integral_const_mul, integral_finsetSum _ hi]
    simp only [F, (flux_int_zero hm h hu hd _).2,Finset.sum_const_zero,mul_zero]
  rw [hv]
  refine ⟨hg.re.const_mul _, ?_⟩
  have hp : (∫ x, (G x).re) = (∫ x, G x).re := integral_re hg
  rw [integral_const_mul,hp,he,Complex.zero_re,mul_zero]

lemma work_nonpos (ha : 0 < a) (hm : Kernel m) (h : Reg u) (hu : Fast u)
    (hd : divZero u) (hr : herm u) (K : ℝ)
    (hint : Integrable (work u (velo a u (force m K u)))) :
    (∫ x, work u (velo a u (force m K u)) x) ≤ 0 :=
  (integral_mono hint (work_force hm h hu hd hr K).1 (work_le ha u _)).trans_eq
    (work_force hm h hu hd hr K).2

end

section

def scalarFlow (d : ℝ) (a : ℂ) (f : ℝ → ℂ) (t : ℝ) :=
  (heat (d*t) : ℂ) * a + vol d f t

lemma scalar_factor {d t : ℝ} (hd : 0 ≤ d) (ht : -1 < d*t) (a : ℂ) (f : ℝ → ℂ) :
    scalarFlow d a f t = (Real.exp (-(d*t)) : ℂ) *
      (a + ∫ s in (0:ℝ)..t, (Real.exp (d*s) : ℂ) * f s) := by
  rw [scalarFlow,heat_right ht.le, vol, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  have hh : -1 ≤ d*(t-s) := by
    rcases mem_uIcc.mp hs with h|h
    · exact (by norm_num : (-1:ℝ) ≤ 0).trans (mul_nonneg hd (sub_nonneg.mpr h.2))
    · exact ht.le.trans (mul_le_mul_of_nonneg_left (by linarith [h.2]) hd)
  dsimp only
  rw [heat_right hh, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  ring_nf

lemma scalar_time {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (a : ℂ)
    {f : ℝ → ℂ} (hf : Continuous f) :
    HasDerivAt (scalarFlow d a f) (f t - d • scalarFlow d a f t) t := by
  let g := fun s => (Real.exp (d*s) : ℂ) * f s
  have hg : Continuous g := by unfold g; fun_prop
  have he : -1 < d*t := (by norm_num : (-1:ℝ) < 0).trans_le (mul_nonneg hd ht)
  have hi := intervalIntegral.integral_hasDerivAt_right
    (hg.intervalIntegrable 0 t) hg.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hp := (((hasDerivAt_id' t).const_mul d).neg.exp.ofReal_comp).mul (hi.const_add a)
  have e : (↑(Real.exp (-(d*t))) : ℂ) * ↑(Real.exp (d*t)) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have ed : (fun s => (Real.exp (-(d*s)) : ℂ) * (a + ∫ r in (0:ℝ)..s, g r)) =ᶠ[𝓝 t]
      scalarFlow d a f := by
    filter_upwards [(continuous_const.mul continuous_id' : Continuous (fun z : ℝ => d*z)).continuousAt
      (lt_mem_nhds he)] with s hs
    exact (scalar_factor hd hs a f).symm
  apply HasDerivAt.congr_of_eventuallyEq _ ed.symm
  rw [Complex.real_smul, scalar_factor hd he]
  convert hp using 1
  all_goals try rfl
  simp only [g, Pi.neg_apply, Complex.ofReal_mul, Complex.ofReal_neg, mul_one]
  linear_combination -f t * e

namespace Data
variable (d : Data)

def V (t : ℝ) : Field := velo d.a (d.limit t) (d.W t)

lemma forward {t : ℝ} (ht : 0 ≤ t) (hT : t < d.T) (i : J) (x : E) :
    HasDerivAt (fun s => d.limit s i x) (d.V t i x) t := by
  have hh : |t| < d.T := by rw [abs_of_nonneg ht]; exact hT
  have e : (fun s => d.limit s i x) =ᶠ[𝓝 t]
      scalarFlow (freq d.a x) (d.F i x) (fun s => d.W s i x) := by
    filter_upwards [continuous_abs.continuousAt (gt_mem_nhds hh)] with s hs
    exact congrArg (fun u : Field => u i x) (d.mild_eq (le_of_lt hs))
  have p := (scalar_time (freq_nn d.ha x) ht (d.F i x) (d.nice_w.ct i x)).congr_of_eventuallyEq e
  rw [← e.eq_of_nhds] at p
  exact p

end Data

end

section

namespace Data
variable (d : Data)

lemma mass_cont : Continuous (fun t => mass (d.limit t)) :=
  d.limit_tube.nice.mass_ct d.limit_tube.bound

lemma V_reg (t : ℝ) : Reg (d.V t) := by
  intro i
  have hv := d.nice_w.reg t i
  have hu := d.limit_tube.nice.reg t i
  have he : Measurable (freq d.a) := by unfold freq; fun_prop
  exact hv.sub (he.smul hu)

lemma V_fast (hf : Fast d.F) : FastPath d.V := by
  intro k
  obtain ⟨A,hA⟩ := d.smooth_space hf (2+k)
  obtain ⟨B,hB⟩ := d.fast_w hf k
  refine ⟨B + d.a * A, fun t i x => ?_⟩
  rw [V,velo]
  apply (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (wt_nn k x)).trans
  rw [add_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (freq_nn d.ha x)]
  refine add_le_add (hB t i x) ?_
  rw [freq]
  calc
    _ = d.a * (‖d.limit t i x‖ * (‖x‖^2 * wt k x)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ d.ha.le
      refine le_trans ?_ (hA t i x)
      rw [wt_add]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x)
          (le_add_of_nonneg_left zero_le_one) 2) (wt_nn k x)) (norm_nonneg _)

lemma dmass (hf : Fast d.F) {t : ℝ} (ht : t ∈ Ioo 0 d.T) :
    Integrable (work (d.limit t) (d.V t)) ∧
    HasDerivAt (fun s => mass (d.limit s)) (∫ x, work (d.limit t) (d.V t) x) t := by
  obtain ⟨A,hA⟩ := d.V_fast hf 0
  have ha := (hA t).nonneg
  let G := fun (i : J) (s : ℝ) (x : E) => 2 * ⟪d.limit s i x, d.V s i x⟫
  have hi (i : J) : Integrable (G i t) ∧
      HasDerivAt (fun s => ∫ x, ‖d.limit s i x‖^2) (∫ x, G i t x) t := by
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x => ‖d.limit s i x‖^2) (F' := G i)
      (isOpen_Ioo.mem_nhds ht) ?_
      ((d.limit_tube.bound t).sq_int (d.limit_tube.nice.reg t) i) ?_ ?_
      (env_int.const_mul (2*d.R*A)) ?_
    · exact Eventually.of_forall fun s =>
        ((d.limit_tube.bound s).sq_int (d.limit_tube.nice.reg s) i).aestronglyMeasurable
    · have hu := d.limit_tube.nice.reg t i
      have hv := d.V_reg t i
      apply Measurable.aestronglyMeasurable
      unfold G; fun_prop
    · filter_upwards with x s _
      dsimp only [G]
      rw [norm_mul, Real.norm_of_nonneg zero_le_two]
      refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
        (mul_le_mul (from_wt4 (d.limit_tube.bound s i x)) ((hA s).le i x)
          (norm_nonneg _) (mul_nonneg d.R_nn (env_nn _)))) zero_le_two).trans_eq ?_
      ring
    · filter_upwards with x s hs
      exact (d.forward hs.1.le hs.2 i x).norm_sq
  have he (i : J) (_ : i ∈ Finset.univ) : Integrable (G i t) := (hi i).1
  refine ⟨integrable_finsetSum _ he, ?_⟩
  unfold work
  rw [integral_finsetSum _ he]
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hi i).2)

lemma energy (hf : Fast d.F) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    mass (d.limit t) ≤ mass d.F := by
  have h : AntitoneOn (fun t => mass (d.limit t)) (Icc 0 d.T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun s =>
      ∫ x, work (d.limit s) (d.V s) x) (convex_Icc _ _) d.mass_cont.continuousOn
    · rw [interior_Icc]
      exact fun s hs => (d.dmass hf hs).2.hasDerivWithinAt
    · rw [interior_Icc]
      exact fun s hs => work_nonpos d.ha d.hm (d.limit_tube.nice.reg s)
        ((d.smooth_space hf).at_time s) (d.limit_tube.sol s)
        (d.limit_tube.hermitian s) d.K (d.dmass hf hs).1
  simpa only [d.initial] using h (left_mem_Icc.mpr d.ht) ht ht.1

lemma cutoff_off (hf : Fast d.F) (hk : mass d.F < d.K) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    d.W t = rhs d.m (d.limit t) := by
  funext i x
  rw [W, force, damp_eq d.K_pos ((d.energy hf ht).trans hk.le), Complex.ofReal_one, one_mul]

end Data

end

section

/- ### Time regularity with rapid frequency decay -/

abbrev Band := ℝ → E → ℂ
structure Rapid (S : Set ℝ) (f : Band) : Prop where
  meas : ∀ t ∈ S, Measurable (f t)
  ct : ∀ x, ContinuousOn (fun t => f t x) S
  bd : ∀ k, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, ∀ x, ‖f t x‖ * wt k x ≤ C

/-- Every time derivative up to the specified order has uniform bounds
of every polynomial weight on the given open time set. -/
def Jet (S : Set ℝ) : ℕ → Band → Prop
  | 0,f => Rapid S f
  | n+1,f => Rapid S f ∧ ∃ g : Band, Jet S n g ∧
      ∀ t ∈ S, ∀ x, HasDerivAt (fun s => f s x) (g t x) t

variable {S : Set ℝ} {n : ℕ} {f g : Band}

lemma Jet.base (h : Jet S n f) : Rapid S f := by
  cases n with
  | zero => exact h
  | succ n => exact (show Rapid S f ∧ _ from h).1

lemma Jet.parts (h : Jet S (n+1) f) : Rapid S f ∧ ∃ g : Band, Jet S n g ∧
    ∀ t ∈ S, ∀ x, HasDerivAt (fun s => f s x) (g t x) t := h

lemma Jet.down (h : Jet S (n+1) f) : Jet S n f := by
  induction n generalizing f with
  | zero => exact h.base
  | succ n ih =>
    obtain ⟨a,g,b,c⟩ := h.parts
    exact ⟨a,g,ih b,c⟩

lemma Jet.congr (h : Jet S n f) (ho : IsOpen S) (e : ∀ t ∈ S, f t = g t) : Jet S n g := by
  obtain a := h.base
  have b : Rapid S g := by
    refine ⟨fun t ht => e t ht ▸ a.meas t ht, fun x =>
      (a.ct x).congr (fun t ht => by simp only [e t ht]), ?_⟩
    intro k; obtain ⟨C,hc,H⟩ := a.bd k
    exact ⟨C,hc,fun t ht => by rw [← e t ht]; exact H t ht⟩
  cases n with
  | zero => exact b
  | succ n =>
    obtain ⟨_,f',h',a'⟩ := h.parts
    refine ⟨b,f',h',fun t ht x => (a' t ht x).congr_of_eventuallyEq ?_⟩
    filter_upwards [ho.mem_nhds ht] with s hs
    rw [e s hs]

lemma Rapid.int (h : Rapid S f) {t : ℝ} (ht : t ∈ S) : Integrable (f t) := by
  obtain ⟨C,_,a⟩ := h.bd 4
  exact int_of_bound (h.meas t ht).aestronglyMeasurable (a t ht)

lemma Rapid.cap (h : Rapid S f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ S, ∀ x, ‖f t x‖ ≤ C := by
  obtain ⟨C,c,a⟩ := h.bd 0
  exact ⟨C,c,fun t ht x => from_wt (a t ht x) (norm_nonneg _)⟩

lemma Rapid.add (h : Rapid S f) (k : Rapid S g) :
    Rapid S (fun t x => f t x + g t x) := by
  refine ⟨fun t ht => (h.meas t ht).add (k.meas t ht),fun x => (h.ct x).add (k.ct x),?_⟩
  intro l; obtain ⟨A,ha,a⟩ := h.bd l; obtain ⟨B,hb,b⟩ := k.bd l
  refine ⟨A+B,add_nonneg ha hb,fun t ht x => ?_⟩
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (wt_nn _ _)).trans
  rw [add_mul]; exact add_le_add (a t ht x) (b t ht x)

lemma Jet.add (h : Jet S n f) (k : Jet S n g) : Jet S n (fun t x => f t x + g t x) := by
  induction n generalizing f g with
  | zero => exact h.base.add k.base
  | succ n ih =>
    obtain ⟨a,f',b,c⟩ := h.parts
    obtain ⟨d,g',e,l⟩ := k.parts
    exact ⟨a.add d,_,ih b e,fun t ht x => (c t ht x).add (l t ht x)⟩

lemma jet_zero : Jet S n (fun _ _ => 0) := by
  have a : Rapid S (fun _ _ => 0) := by
    refine ⟨fun _ _ => measurable_const,fun _ => continuousOn_const,fun _ => ⟨0,le_rfl,?_⟩⟩
    simp
  induction n with
  | zero => exact a
  | succ n ih => exact ⟨a,_,ih,fun t _ _ => hasDerivAt_const t 0⟩

lemma jet_sum {ι : Type} (h : ι → Band) (s : Finset ι) (a : ∀ i, Jet S n (h i)) :
    Jet S n (fun t x => ∑ i ∈ s, h i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact jet_zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (a i).add ih

end

section

variable {S : Set ℝ} {n : ℕ} {f : Band} {p : E → ℂ} {A : ℝ} {l : ℕ}

lemma Rapid.mul (h : Rapid S f) (hp : Measurable p) (hb : ∀ x, ‖p x‖ ≤ A * wt l x) :
    Rapid S (fun t x => p x * f t x) := by
  refine ⟨fun t ht => hp.mul (h.meas t ht),fun x => continuousOn_const.mul (h.ct x),?_⟩
  intro k; obtain ⟨C,c,b⟩ := h.bd (l+k)
  refine ⟨max A 0 * C,mul_nonneg (le_max_right _ _) c,fun t ht x => ?_⟩
  rw [norm_mul]
  calc
    _ ≤ max A 0 * wt l x * ‖f t x‖ * wt k x := by
      apply mul_le_mul_of_nonneg_right _ (wt_nn _ _)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (hb x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (wt_nn _ _))
    _ = max A 0 * (‖f t x‖ * wt (l+k) x) := by rw [wt_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (b t ht x) (le_max_right _ _)

lemma Jet.mul (h : Jet S n f) (hp : Measurable p) (hb : ∀ x, ‖p x‖ ≤ A * wt l x) :
    Jet S n (fun t x => p x * f t x) := by
  induction n generalizing f with
  | zero => exact h.base.mul hp hb
  | succ n ih =>
    obtain ⟨a,g,b,c⟩ := h.parts
    exact ⟨a.mul hp hb,_,ih b,fun t ht x => (c t ht x).const_mul _⟩

lemma Jet.mul_bdd (h : Jet S n f) (hp : Measurable p) (hb : ∀ x, ‖p x‖ ≤ A) :
    Jet S n (fun t x => p x * f t x) :=
  h.mul hp (l := 0) (A := A) (fun x => by simpa [wt] using hb x)

lemma Jet.scale (h : Jet S n f) (z : ℂ) : Jet S n (fun t x => z * f t x) :=
  h.mul_bdd measurable_const (A := ‖z‖) (fun _ => le_rfl)

lemma Jet.coord (h : Jet S n f) (j : J) : Jet S n (fun t x => (x j : ℂ) * f t x) := by
  refine h.mul (p := fun x => (x j : ℂ)) (by fun_prop) (A := 1) (l := 1) ?_
  intro x; apply (coord_norm x j).trans
  simp [wt]

lemma Jet.freq (h : Jet S n f) (a : ℝ) :
    Jet S n (fun t x => (BallFlow.freq a x : ℂ) * f t x) := by
  refine h.mul (p := fun x => (BallFlow.freq a x : ℂ)) (by unfold BallFlow.freq; fun_prop)
    (A := |a|) (l := 2) ?_
  intro x
  simp only [BallFlow.freq, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (sq_nonneg ‖x‖), wt]
  gcongr
  exact le_add_of_nonneg_left zero_le_one

end

section

variable {S : Set ℝ} {n : ℕ} {f g : Band} {m : E → ℂ}

lemma Rapid.conv_int (h : Rapid S f) (k : Rapid S g) (hm : Kernel m)
    {t : ℝ} (ht : t ∈ S) (x : E) :
    Integrable (fun y => m y * f t y * g t (x-y)) := by
  obtain ⟨B,_,b⟩ := k.cap
  exact hm.conv_int (h.int ht) (k.meas t ht) (b t ht) x

lemma Rapid.conv_dom (h : Rapid S f) (k : Rapid S g) (hm : Kernel m) :
    ∃ b : E → ℝ, Integrable b ∧ ∀ t ∈ S, ∀ x y, ‖m y * f t y * g t (x-y)‖ ≤ b y := by
  obtain ⟨A,ha,a⟩ := h.bd 4
  obtain ⟨B,_,b⟩ := k.cap
  refine ⟨_,(env_int.const_mul A).mul_const B,fun t ht x y => ?_⟩
  rw [norm_mul,norm_mul]
  exact mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) (hm.bd y)).trans
    (from_wt4 (a t ht y))) (b t ht _) (norm_nonneg _) (mul_nonneg ha (env_nn y))

lemma Rapid.conv (h : Rapid S f) (k : Rapid S g) (hm : Kernel m) :
    Rapid S (fun t => BallFlow.conv m (f t) (g t)) := by
  refine ⟨fun t ht => conv_meas hm.meas (h.meas t ht) (k.meas t ht),?_,?_⟩
  · intro x
    obtain ⟨b,a,e⟩ := h.conv_dom k hm
    exact continuousOn_of_dominated (F := fun t y => m y * f t y * g t (x-y))
      (fun t ht => (h.conv_int k hm ht x).aestronglyMeasurable)
      (fun t ht => Eventually.of_forall (e t ht x)) a
      (Eventually.of_forall fun y => (continuousOn_const.mul (h.ct y)).mul (k.ct (x-y)))
  · intro l
    obtain ⟨A,_,a⟩ := h.bd l; obtain ⟨B,_,b⟩ := k.bd l
    obtain ⟨C,_,c⟩ := h.bd 4; obtain ⟨D,_,d⟩ := k.bd 4
    refine ⟨max 0 (2^l * (A*(D*ell)+B*(C*ell))),le_max_left _ _,fun t ht x => ?_⟩
    have e := conv_estimate (m := m) (a t ht) (b t ht) x
      (env_int.const_mul C) ((env_int.const_mul D).comp_sub_left x)
      (fun y => (mul_le_of_le_one_left (norm_nonneg _) (hm.bd y)).trans (from_wt4 (c t ht y)))
      (fun y => (mul_le_of_le_one_left (norm_nonneg _) (hm.bd y)).trans (from_wt4 (d t ht (x-y))))
    rw [integral_sub_left_eq_self (fun y => D * env y) volume x,
      integral_const_mul, integral_const_mul] at e
    exact e.trans (le_max_right _ _)

lemma Jet.conv (h : Jet S n f) (k : Jet S n g) (ho : IsOpen S) (hm : Kernel m) :
    Jet S n (fun t => BallFlow.conv m (f t) (g t)) := by
  induction n generalizing f g with
  | zero => exact h.base.conv k.base hm
  | succ n ih =>
    obtain ⟨a,f',b,c⟩ := h.parts
    obtain ⟨d,g',e,l⟩ := k.parts
    refine ⟨a.conv d hm,_,(ih b k.down).add (ih h.down e),?_⟩
    intro t ht x
    obtain ⟨U,hu,u⟩ := b.base.conv_dom d hm
    obtain ⟨V,hv,v⟩ := a.conv_dom e.base hm
    have p := b.base.conv_int d hm ht x
    have q := a.conv_int e.base hm ht x
    unfold BallFlow.conv
    rw [← integral_add p q]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s y => m y * f s y * g s (x-y))
      (F' := fun s y => m y * f' s y * g s (x-y) + m y * f s y * g' s (x-y))
      (ho.mem_nhds ht) ?_ (a.conv_int d hm ht x) (p.add q).aestronglyMeasurable
      ?_ (hu.add hv) ?_).2
    · filter_upwards [ho.mem_nhds ht] with s hs
      exact (a.conv_int d hm hs x).aestronglyMeasurable
    · exact Eventually.of_forall fun y s hs =>
        (norm_add_le _ _).trans (add_le_add (u s hs x y) (v s hs x y))
    · exact Eventually.of_forall fun y s hs =>
        ((c s hs y).const_mul _).mul (l s hs (x-y))

end

section

def symbolP (i j : J) (x : E) : ℂ := -((x i : ℂ) * x j) / (↑(‖x‖^2 : ℝ) : ℂ)

lemma symbolP_le (i j : J) (x : E) : ‖symbolP i j x‖ ≤ 1 := by
  by_cases h : x = 0
  · subst x; simp [symbolP]
  have a := norm_pos_iff.mpr h
  rw [symbolP,norm_div,norm_neg,norm_mul,Complex.norm_real (‖x‖^2),Real.norm_eq_abs,
    abs_of_pos (sq_pos_of_pos a),div_le_iff₀ (sq_pos_of_pos a),one_mul,sq]
  exact mul_le_mul (coord_norm x i) (coord_norm x j) (norm_nonneg _) (norm_nonneg _)

lemma pres_eq (x : E) (q : Tensor) :
    pres x q = ∑ i, ∑ j, symbolP i j x * q j i := by
  simp only [pres,flux,Finset.mul_sum,← Finset.sum_neg_distrib,Finset.sum_div,symbolP]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def pressure (m : E → ℂ) (U : Path) : Band := fun t x => pres x (stress m (U t) x)

variable {S : Set ℝ} {n : ℕ} {U : Path} {m : E → ℂ}

lemma jet_pressure (ho : IsOpen S) (hm : Kernel m)
    (h : ∀ i, Jet S n (fun t => U t i)) : Jet S n (pressure m U) := by
  unfold pressure
  simp_rw [pres_eq]
  refine jet_sum (fun i t x => ∑ j, symbolP i j x * stress m (U t) x j i) _ ?_
  intro i
  exact jet_sum (fun j t x => symbolP i j x * stress m (U t) x j i) _
    (fun j => ((h j).conv (h i) ho hm).mul_bdd (by unfold symbolP; fun_prop) (symbolP_le i j))

lemma jet_rhs (ho : IsOpen S) (hm : Kernel m)
    (h : ∀ i, Jet S n (fun t => U t i)) (i : J) :
    Jet S n (fun t => rhs m (U t) i) := by
  have e : Jet S n (fun t x => flux x (stress m (U t) x) i) :=
    jet_sum (fun j t x => (x j : ℂ) * stress m (U t) x j i) _
      (fun j => ((h j).conv (h i) ho hm).coord j)
  exact (e.add ((jet_pressure ho hm h).coord i)).scale (-ii)

namespace Data
variable (d : Data)

def window := {t : ℝ | |t| < d.T ∧ mass (d.limit t) < d.K}

lemma open_window : IsOpen d.window :=
  (isOpen_lt continuous_id.abs continuous_const).inter (isOpen_lt d.mass_cont continuous_const)

lemma jet_w (h : ∀ i, Jet d.window n (fun t => d.limit t i)) (i : J) :
    Jet d.window n (fun t => d.W t i) := by
  apply (jet_rhs d.open_window d.hm h i).congr d.open_window
  intro t ht; funext x
  rw [W,force,damp_eq d.K_pos ht.2.le,Complex.ofReal_one,one_mul]

end Data

end

section

/- ### Differentiating the two-sided propagator -/

def spanC : ℂ →L[ℝ] ℝ →L[ℝ] ℂ :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℂ (ContinuousLinearMap.id ℝ ℝ)

lemma spanC_eq (z : ℂ) : spanC z = ContinuousLinearMap.toSpanSingleton ℝ z := by
  ext; simp [spanC,ContinuousLinearMap.smulRightL]

lemma deriv_diagonal {G A B : ℝ → ℝ → ℂ}
    (ha : ∀ u b, HasDerivAt (fun s => G s b) (A u b) u)
    (hb : ∀ u b, HasDerivAt (G u) (B u b) b)
    (ca : Continuous ↿A) (cb : Continuous ↿B) (t : ℝ) :
    HasDerivAt (fun s => G s s) (A t t + B t t) t := by
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (t,t)) (f := G)
    (f₁ := fun u b => spanC (A u b)) (f₂ := fun u b => spanC (B u b))
    (Eventually.of_forall fun p => by simp only [spanC_eq]; exact (ha _ _).hasFDerivAt)
    (Eventually.of_forall fun p => by simp only [spanC_eq]; exact (hb _ _).hasFDerivAt)
    (spanC.continuous.comp ca).continuousAt (spanC.continuous.comp cb).continuousAt
  have e := h.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,s)) t ((hasDerivAt_id' t).prodMk (hasDerivAt_id' t))
  change HasDerivAt (fun s => G s s) (spanC (A t t) 1 + spanC (B t t) 1) t at e
  simpa only [spanC_eq,ContinuousLinearMap.toSpanSingleton_apply,one_smul] using e

lemma interval_param {G V : ℝ → ℝ → ℂ} (h : ∀ u s, HasDerivAt (fun r => G r s) (V u s) u)
    (cg : ∀ u, Continuous (G u)) (cv : ∀ u, Continuous (V u))
    {D : ℝ → ℝ} (cd : Continuous D) (hd : ∀ u s, ‖V u s‖ ≤ D s) (u b : ℝ) :
    HasDerivAt (fun r => ∫ s in (0:ℝ)..b, G r s) (∫ s in (0:ℝ)..b, V u s) u := by
  have e (x y : ℝ) : HasDerivAt (fun r => ∫ s in Ioc x y, G r s) (∫ s in Ioc x y, V u s) u :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := V)
      univ_mem (Eventually.of_forall fun r => (cg r).aestronglyMeasurable)
      (cg u).integrableOn_Ioc (cv u).aestronglyMeasurable
      (Eventually.of_forall fun s r _ => hd r s) cd.integrableOn_Ioc
      (Eventually.of_forall fun s r _ => h r s)).2
  unfold intervalIntegral
  exact (e 0 b).sub (e b 0)

end

section

def kernelJ (j : ℕ) (z : ℝ) : ℂ := ↑(iteratedDeriv j heat z : ℝ)

lemma kernelJ_ct (j : ℕ) : Continuous (kernelJ j) :=
  Complex.continuous_ofReal.comp
    (heat_smooth.continuous_iteratedDeriv j (WithTop.coe_le_coe.mpr le_top))

lemma kernelJ_bound (j : ℕ) : ∃ A > (0 : ℝ), ∀ z, ‖kernelJ j z‖ ≤ A := by
  simpa only [kernelJ,Complex.norm_real,Real.norm_eq_abs] using heat_jet_bound j

lemma kernelJ_der (j : ℕ) (d t s : ℝ) :
    HasDerivAt (fun r => kernelJ j (d*(r-s))) ((d : ℂ) * kernelJ (j+1) (d*(t-s))) t := by
  have e : HasDerivAt (iteratedDeriv j heat) (iteratedDeriv (j+1) heat (d*(t-s))) (d*(t-s)) := by
    rw [iteratedDeriv_succ]
    exact (heat_smooth.differentiable_iteratedDeriv j (WithTop.coe_lt_coe.mpr (by simp)) _).hasDerivAt
  have a := (e.comp t (((hasDerivAt_id' t).sub_const s).const_mul d)).ofReal_comp
  simpa only [kernelJ,Function.comp_apply,mul_one,Complex.ofReal_mul,mul_comm] using a

def volJ (j : ℕ) (d : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s in (0:ℝ)..t, kernelJ j (d*(t-s)) * f s

lemma volJ_der (j : ℕ) (d : ℝ) {f : ℝ → ℂ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (volJ j d f)
      ((d : ℂ) * volJ (j+1) d f t + kernelJ j 0 * f t) t := by
  let G (k : ℕ) (u s : ℝ) := kernelJ k (d*(u-s)) * f s
  have hG (k : ℕ) : Continuous (Function.uncurry (G k)) :=
    ((kernelJ_ct k).comp (continuous_const.mul (continuous_fst.sub continuous_snd))).mul
      (hf.comp continuous_snd)
  have cg (k : ℕ) (u : ℝ) : Continuous (G k u) :=
    (hG k).comp (continuous_const.prodMk continuous_id)
  let Y (k : ℕ) (u b : ℝ) := ∫ s in (0:ℝ)..b, G k u s
  have cy (k : ℕ) : Continuous ↿(Y k) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
      (a₀ := 0) (hG k)
  have a (u b : ℝ) : HasDerivAt (fun r => Y j r b) ((d:ℂ)*Y (j+1) u b) u := by
    unfold Y
    rw [← intervalIntegral.integral_const_mul]
    obtain ⟨A,_,hA⟩ := kernelJ_bound (j+1)
    refine interval_param (G := G j) (V := fun r s => (d:ℂ)*G (j+1) r s) ?_ (cg j)
      (fun r => continuous_const.mul (cg _ r))
      (D := fun s => ‖(d:ℂ)‖ * (A * ‖f s‖)) (by fun_prop) ?_ u b
    · intro r s
      simpa only [G,mul_assoc] using (kernelJ_der j d r s).mul_const (f s)
    · intro r s
      simp only [G,norm_mul]
      gcongr; apply hA
  have b (u v : ℝ) : HasDerivAt (Y j u) (G j u v) v :=
    intervalIntegral.integral_hasDerivAt_right ((cg j u).intervalIntegrable _ _)
      ((cg j u).stronglyMeasurableAtFilter _ _) (cg j u).continuousAt
  have e := deriv_diagonal (G := Y j) (A := fun u v => (d:ℂ)*Y (j+1) u v) (B := G j)
    a b (continuous_const.mul (cy _)) (hG j) t
  have hz : G j t t = kernelJ j 0 * f t := by simp [G]
  rw [hz] at e
  exact e

end

section

namespace Data
variable (d : Data)

def term (i : J) (j : ℕ) : Band := fun t x =>
  kernelJ j (freq d.a x * t) * d.F i x +
    volJ j (freq d.a x) (fun s => d.W s i x) t

lemma term_der (i : J) (j : ℕ) (t : ℝ) (x : E) :
    HasDerivAt (fun s => d.term i j s x)
      ((freq d.a x : ℂ) * d.term i (j+1) t x + kernelJ j 0 * d.W t i x) t := by
  have h := ((kernelJ_der j (freq d.a x) t 0).mul_const (d.F i x)).add
    (volJ_der j (freq d.a x) (d.nice_w.ct i x) t)
  simpa only [term, sub_zero, mul_add, mul_assoc, add_assoc] using! h

lemma term_meas' {U : Path} (hu : Nice U) (i : J) (j : ℕ) (t : ℝ) :
    Measurable (fun x => kernelJ j (freq d.a x * t) * d.F i x +
      volJ j (freq d.a x) (fun s => U s i x) t) := by
  let G (x : E) (s : ℝ) := kernelJ j (freq d.a x*(t-s)) * U s i x
  have hg : Measurable (Function.uncurry G) := by
    have h1 : Measurable (fun p : E × ℝ => freq d.a p.1 * (t-p.2)) := by unfold freq; fun_prop
    have h2 : Measurable (fun p : E × ℝ => (p.2,p.1)) := measurable_snd.prodMk measurable_fst
    exact ((kernelJ_ct j).measurable.comp h1).mul ((hu.joint i).comp h2)
  have hm : Measurable (fun x => kernelJ j (freq d.a x*t)) := by
    apply (kernelJ_ct j).measurable.comp
    unfold freq; fun_prop
  have h (a b : ℝ) : Measurable (fun x => ∫ s in Ioc a b, G x s) :=
    (hg.stronglyMeasurable.integral_prod_right (f := G)).measurable
  exact (hm.mul (d.reg i)).add ((h 0 t).sub (h t 0))

lemma term_rapid (hf : Fast d.F) (i : J) (j : ℕ) : Rapid d.window (d.term i j) := by
  refine ⟨fun t _ => d.term_meas' d.nice_w i j t,
    fun x => (continuous_iff_continuousAt.mpr (fun t => (d.term_der i j t x).continuousAt)).continuousOn,?_⟩
  intro k
  obtain ⟨A,ha,a⟩ := kernelJ_bound j
  obtain ⟨B,b⟩ := hf k
  obtain ⟨C,c⟩ := d.fast_w hf k
  have hb := b.nonneg
  have hc := (c 0).nonneg
  have ht := d.ht
  refine ⟨A * B + (A * C) * d.T, by positivity, fun t h x => ?_⟩
  unfold term
  apply (mul_le_mul_of_nonneg_right (norm_add_le _ _) (wt_nn _ _)).trans
  rw [add_mul]
  apply add_le_add
  · rw [norm_mul,mul_assoc]
    exact mul_le_mul (a _) (b i x) (mul_nonneg (norm_nonneg _) (wt_nn _ _)) ha.le
  · let G (s : ℝ) := kernelJ j (freq d.a x*(t-s)) * d.W s i x
    have hh (s : ℝ) (_ : s ∈ uIoc 0 t) : ‖G s * (wt k x : ℂ)‖ ≤ A*C := by
      unfold G
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (wt_nn _ _),mul_assoc]
      exact mul_le_mul (a _) (c s i x) (mul_nonneg (norm_nonneg _) (wt_nn _ _)) ha.le
    have e := intervalIntegral.norm_integral_le_of_norm_le_const hh
    rw [intervalIntegral.integral_mul_const,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (wt_nn _ _),sub_zero] at e
    exact e.trans (mul_le_mul_of_nonneg_left h.1.le (mul_nonneg ha.le hc))

end Data

end

section

namespace Data
variable (d : Data) (hf : Fast d.F)

lemma jet_term (h : Fast d.F) {i : J} {n : ℕ}
    (hw : Jet d.window n (fun t => d.W t i)) (j : ℕ) :
    Jet d.window (n+1) (d.term i j) := by
  induction n generalizing j with
  | zero =>
    have a : Jet d.window 0 (d.term i (j+1)) := d.term_rapid h i (j+1)
    exact ⟨d.term_rapid h i j,_,(a.freq d.a).add (hw.scale (kernelJ j 0)),
      fun t _ x => d.term_der i j t x⟩
  | succ n ih =>
    exact ⟨d.term_rapid h i j,_,((ih hw.down (j+1)).freq d.a).add (hw.scale (kernelJ j 0)),
      fun t _ x => d.term_der i j t x⟩

lemma term_eq (i : J) (t : ℝ) (ht : t ∈ d.window) : d.term i 0 t = d.limit t i := by
  rw [d.mild_eq ht.1.le]
  funext x
  simp only [term,kernelJ,iteratedDeriv_zero,volJ,mild,vol]

include hf

lemma jet_limit (n : ℕ) (i : J) : Jet d.window n (fun t => d.limit t i) := by
  induction n generalizing i with
  | zero =>
    have e : Jet d.window 0 (d.term i 0) := d.term_rapid hf i 0
    exact e.congr d.open_window (d.term_eq i)
  | succ n ih =>
    exact (d.jet_term hf (d.jet_w ih i) 0).congr d.open_window (d.term_eq i)

lemma jet_p (n : ℕ) : Jet d.window n (pressure d.m d.limit) :=
  jet_pressure d.open_window d.hm (d.jet_limit hf n)

lemma in_window (hk : mass d.F < d.K) {t : ℝ} (ht : 0 ≤ t) (ht' : t < d.T) :
    t ∈ d.window := ⟨by rwa [abs_of_nonneg ht],(d.energy hf ⟨ht,ht'.le⟩).trans_lt hk⟩

end Data

end

section

/- ### Returning to physical space -/

def axis (j : J) : E := EuclideanSpace.single j 1

lemma axis_apply (i j : J) : axis i j = if j = i then 1 else 0 :=
  PiLp.single_apply 2 ℝ i _ _

lemma sum_axis (x : E) : ∑ j, x j • axis j = x := by
  simpa only [EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,axis] using
    (EuclideanSpace.basisFun J ℝ).sum_repr x

lemma expand_linear {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (x : E) : L x = ∑ j, x j • L (axis j) := by
  calc
    _ = L (∑ j, x j • axis j) := by rw [sum_axis]
    _ = _ := by rw [map_sum]; simp only [map_smul]

def spaceD (j : J) (f : E → ℂ) (z : E) : ℂ := ii * ((z j : ℂ) * f z)
def dx (j : J) (f : Band) : Band := fun t => spaceD j (f t)

variable {S : Set ℝ} {n : ℕ} {f : Band}

lemma Jet.dx (h : Jet S n f) (j : J) : Jet S n (BallFlow.dx j f) := (h.coord j).scale ii

lemma Rapid.dx (h : Rapid S f) (j : J) : Rapid S (BallFlow.dx j f) :=
  (show Jet S 0 f from h).dx j

lemma Rapid.moment (h : Rapid S f) {t : ℝ} (ht : t ∈ S) :
    Integrable (fun z => ‖z‖ * ‖f t z‖) := by
  obtain ⟨A,_,a⟩ := h.bd (1+4)
  refine int_of_bound (a := A) (measurable_id.norm.mul (h.meas t ht).norm).aestronglyMeasurable ?_
  intro z
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (1+‖z‖) * ‖f t z‖ * wt 4 z := by
      apply mul_le_mul_of_nonneg_right _ (wt_nn _ _)
      gcongr; exact le_add_of_nonneg_left zero_le_one
    _ = ‖f t z‖ * wt (1+4) z := by rw [wt_add]; unfold wt; ring
    _ ≤ _ := a t ht z

lemma wave_line (z x : E) (j : J) (s : ℝ) :
    HasDerivAt (fun r : ℝ => wave z (x + r • axis j))
      (wave z (x + s • axis j) * (ii * (z j : ℂ))) s := by
  have eq (r : ℝ) : ⟪z,x + r • axis j⟫ = ⟪z,x⟫ + r * z j := by
    rw [inner_add_right,real_inner_smul_right,axis,EuclideanSpace.inner_single_right]; simp
  simp only [wave,eq]
  have h := (((((hasDerivAt_id' s).mul_const (z j)).const_add ⟪z,x⟫).const_mul tau).ofReal_comp.mul_const
    Complex.I).cexp
  simpa only [ii,one_mul,Complex.ofReal_mul,mul_right_comm,mul_assoc,mul_comm,mul_left_comm] using! h

end

section

variable {S : Set ℝ} {f : Band} {t : ℝ}

lemma Rapid.ift_line (h : Rapid S f) (ht : t ∈ S) (j : J) (x : E) :
    HasDerivAt (fun r : ℝ => 𝓕⁻ (f t) (x + r • axis j)) (𝓕⁻ (BallFlow.dx j f t) x) 0 := by
  let F (r : ℝ) (z : E) := wave z (x + r • axis j) * f t z
  let G (r : ℝ) (z : E) := wave z (x + r • axis j) * BallFlow.dx j f t z
  have a (r : ℝ) : Integrable (F r) := wave_int (h.int ht) _
  have b (r : ℝ) : Integrable (G r) := wave_int ((h.dx j).int ht) _
  have d (z : E) (r : ℝ) : HasDerivAt (fun u => F u z) (G r z) r := by
    simpa only [F,G,BallFlow.dx,spaceD,mul_assoc] using! (wave_line z x j r).mul_const (f t z)
  have e := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (x₀ := 0) univ_mem (Eventually.of_forall fun r => (a r).aestronglyMeasurable)
    (a 0) (b 0).aestronglyMeasurable
    (Eventually.of_forall fun z r _ => show ‖G r z‖ ≤ ‖BallFlow.dx j f t z‖ from by
      simp only [G,norm_mul,wave_norm,one_mul,le_refl])
    ((h.dx j).int ht).norm (Eventually.of_forall fun z r _ => d z r)).2
  simpa only [inv_eq,F,G,zero_smul,add_zero] using! e

lemma Rapid.ift_diff (h : Rapid S f) (ht : t ∈ S) :
    Differentiable ℝ (𝓕⁻ (f t)) := by
  have e : 𝓕⁻ (f t) = fun x => 𝓕 (f t) (-x) := funext (Real.fourierInv_eq_fourier_neg _)
  rw [e]
  exact (Real.differentiable_fourier (h.int ht) (h.moment ht)).comp differentiable_id.neg

lemma Rapid.axis_der (h : Rapid S f) (ht : t ∈ S) (j : J) (x : E) :
    fderiv ℝ (𝓕⁻ (f t)) x (axis j) = 𝓕⁻ (BallFlow.dx j f t) x := by
  have a : HasDerivAt (fun r : ℝ => x + r • axis j) (axis j) 0 := by
    simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (axis j)).const_add x)
  have e := (h.ift_diff ht (x + (0:ℝ) • axis j)).hasFDerivAt.comp_hasDerivAt
    (f := fun r : ℝ => x + r • axis j) 0 a
  simp only [zero_smul, add_zero] at e
  exact e.unique (h.ift_line ht j x)

def invBand (f : Band) (p : E × ℝ) := 𝓕⁻ (f p.2) p.1

def mark (j : J) : ℂ →L[ℝ] E →L[ℝ] ℂ :=
  ContinuousLinearMap.smulRightL ℝ E ℂ (EuclideanSpace.proj j)

def spaceGrad (f : Band) (p : E × ℝ) := ∑ j, mark j (invBand (BallFlow.dx j f) p)

lemma Rapid.spatial (h : Rapid S f) (ht : t ∈ S) (x : E) :
    HasFDerivAt (𝓕⁻ (f t)) (spaceGrad f (x,t)) x := by
  have e : fderiv ℝ (𝓕⁻ (f t)) x = spaceGrad f (x,t) := by
    ext1 y
    rw [expand_linear,spaceGrad,sum_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [h.axis_der ht j x]; rfl
  rw [← e]
  exact (h.ift_diff ht x).hasFDerivAt

end

section

abbrev slab (S : Set ℝ) : Set (E × ℝ) := univ ×ˢ S
variable {S : Set ℝ} {f g : Band}

lemma Rapid.inverse_ct (h : Rapid S f) : ContinuousOn (invBand f) (slab S) := by
  obtain ⟨A,_,a⟩ := h.bd 4
  unfold invBand
  simp only [inv_eq]
  refine continuousOn_of_dominated
    (F := fun p : E × ℝ => fun z => wave z p.1 * f p.2 z)
    (fun p hp => (wave_int (h.int hp.2) _).aestronglyMeasurable)
    ?_ (env_int.const_mul A) ?_
  · intro p hp
    exact Eventually.of_forall fun z => by
      rw [norm_mul,wave_norm,one_mul]
      exact from_wt4 (a p.2 hp.2 z)
  · refine Eventually.of_forall fun z => ?_
    exact (wave_cont.comp (continuous_const.prodMk continuous_fst)).continuousOn.mul
      ((h.ct z).comp continuous_snd.continuousOn (fun _ hp => hp.2))

lemma Rapid.inverse_der (h : Rapid S f) (k : Rapid S g) (ho : IsOpen S)
    (d : ∀ t ∈ S, ∀ z, HasDerivAt (fun r => f r z) (g t z) t)
    {t : ℝ} (ht : t ∈ S) (x : E) :
    HasDerivAt (fun r => 𝓕⁻ (f r) x) (𝓕⁻ (g t) x) t := by
  obtain ⟨A,_,a⟩ := k.bd 4
  simp only [inv_eq]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r z => wave z x * f r z) (F' := fun r z => wave z x * g r z)
    (ho.mem_nhds ht) ?_ (wave_int (h.int ht) x)
    (wave_int (k.int ht) x).aestronglyMeasurable ?_ (env_int.const_mul A)
    (Eventually.of_forall fun z r hr => (d r hr z).const_mul _)).2
  · filter_upwards [ho.mem_nhds ht] with r hr
    exact (wave_int (h.int hr) x).aestronglyMeasurable
  · exact Eventually.of_forall fun z r hr => by
      rw [norm_mul,wave_norm,one_mul]
      exact from_wt4 (a _ hr z)

lemma Rapid.grad_ct (h : Rapid S f) : ContinuousOn (spaceGrad f) (slab S) := by
  apply continuousOn_finsetSum
  intro j _
  exact (mark j).continuous.comp_continuousOn (h.dx j).inverse_ct

lemma Rapid.inverse_full (h : Rapid S f) (k : Rapid S g) (ho : IsOpen S)
    (d : ∀ t ∈ S, ∀ z, HasDerivAt (fun r => f r z) (g t z) t)
    {p : E × ℝ} (hp : p ∈ slab S) :
    HasFDerivAt (invBand f) ((spaceGrad f p).coprod (spanC (invBand g p))) p := by
  have hs : slab S ∈ 𝓝 p := (isOpen_univ.prod ho).mem_nhds hp
  refine (hasStrictFDerivAt_uncurry_coprod
    (f := fun x r => 𝓕⁻ (f r) x)
    (f₁ := fun x r => spaceGrad f (x,r))
    (f₂ := fun x r => spanC (invBand g (x,r))) (u := p) ?_ ?_
    (h.grad_ct.continuousAt hs)
    ((spanC.continuous.comp_continuousOn k.inverse_ct).continuousAt hs)).hasFDerivAt
  · filter_upwards [hs] with q hq
    exact h.spatial hq.2 q.1
  · filter_upwards [hs] with q hq
    change HasFDerivAt _ (spanC (𝓕⁻ (g q.2) q.1)) _
    rw [spanC_eq]
    exact (h.inverse_der k ho d hq.2 q.1).hasFDerivAt

end

section

variable {S : Set ℝ} {n : ℕ} {f : Band}

lemma Jet.inverse_smooth (h : Jet S n f) (ho : IsOpen S) :
    ContDiffOn ℝ n (invBand f) (slab S) := by
  induction n generalizing f with
  | zero => rw [Nat.cast_zero,contDiffOn_zero]; exact h.base.inverse_ct
  | succ n ih =>
    obtain ⟨a,g,b,d⟩ := h.parts
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen (isOpen_univ.prod ho)]
    refine ⟨fun p hp => (a.inverse_full b.base ho d hp).differentiableAt.differentiableWithinAt,
      fun htop => by simp at htop, ?_⟩
    have hx (j : J) : ContDiffOn ℝ n (fun p => mark j (invBand (BallFlow.dx j f) p)) (slab S) :=
      (mark j).contDiff.comp_contDiffOn (ih (h.down.dx j))
    have h₁ : ContDiffOn ℝ n (spaceGrad f) (slab S) := by
      unfold spaceGrad
      simp_rw [Fin.sum_univ_three]
      exact ((hx 0).add (hx 1)).add (hx 2)
    have h₂ : ContDiffOn ℝ n (fun p => spanC (invBand g p)) (slab S) :=
      spanC.contDiff.comp_contDiffOn (ih b)
    apply ((h₁.clm_comp (contDiffOn_const (c := ContinuousLinearMap.fst ℝ E ℝ))).add
      (h₂.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ E ℝ)))).congr
    intro p hp
    rw [(a.inverse_full b.base ho d hp).fderiv]
    exact ContinuousLinearMap.ext fun _ => rfl

lemma inv_smooth (h : ∀ k, Jet S k f) (ho : IsOpen S) :
    ContDiffOn ℝ ∞ (invBand f) (slab S) :=
  contDiffOn_infty.mpr fun n => (h n).inverse_smooth ho

end

section

/- ### The ball average and the advection term -/

lemma ball_shift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) (r : ℝ) :
    (∫ y in ball x r, f y) = ∫ y in ball (0:E) r, f (x+y) := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball,
    ← integral_add_left_eq_self ((ball x r).indicator f) x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have e : x+y ∈ ball x r ↔ y ∈ ball (0:E) r := by simp [mem_ball,dist_eq_norm]
  dsimp only
  by_cases h : y ∈ ball (0:E) r
  · rw [indicator_of_mem (e.mpr h),indicator_of_mem h]
  · rw [indicator_of_notMem (mt e.mp h),indicator_of_notMem h]

lemma avg_shift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) (r : ℝ) :
    (⨍ y in ball x r, f y) = ⨍ y in ball (0:E) r, f (x+y) := by
  have e := ball_shift (fun _ => (1:ℝ)) x r
  simp only [setIntegral_const,smul_eq_mul,mul_one] at e
  rw [setAverage_eq,setAverage_eq,e,ball_shift]

lemma wave_add' (z x y : E) : wave z (x+y) = wave z x * wave z y := by
  rw [wave_comm,wave_add,wave_comm x,wave_comm y]

lemma ift_avg {f : E → ℂ} (hf : Integrable f) (r : ℝ) (x : E) :
    (⨍ y in ball x r, 𝓕⁻ f y) = 𝓕⁻ (fun z => avgMult r z * f z) x := by
  let μ := volume.restrict (ball (0:E) r)
  let G (y z : E) := wave z (x+y) * f z
  have hi : Integrable (Function.uncurry G) (μ.prod volume) := by
    have h0 : Integrable (fun _ : E => (1:ℝ)) μ := integrableOn_const measure_ball_lt_top.ne
    have ht := h0.mul_prod hf.norm
    have hc : Continuous (fun p : E × E => wave p.2 (x+p.1)) :=
      wave_cont.comp (f := fun p : E × E => (p.2,x+p.1)) (by fun_prop)
    exact ht.mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd)
      (Eventually.of_forall fun p => by simp [Function.uncurry,G,wave_norm])
  rw [avg_shift,setAverage_eq,Complex.real_smul]
  simp only [inv_eq]
  rw [integral_integral_swap (f := G) hi,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [G,wave_add',wave_comm z,avgMult,setAverage_eq,Complex.real_smul,
    integral_mul_const,integral_const_mul]
  ring

end

section

variable {m f g : E → ℂ}

lemma conv_joint (hm : Measurable m) (hf : Measurable f) (hg : Measurable g)
    (ha : Integrable (fun y => m y * f y)) (hb : Integrable g) :
    Integrable (fun p : E × E => m p.2 * f p.2 * g (p.1-p.2)) (volume.prod volume) := by
  rw [integrable_prod_iff' (by apply Measurable.aestronglyMeasurable; fun_prop)]
  refine ⟨Eventually.of_forall fun y => (hb.comp_sub_right y).const_mul (m y * f y),?_⟩
  simp only [norm_mul (m _ * f _) (g _), integral_const_mul,
    integral_sub_right_eq_self (fun z => ‖g z‖)]
  exact ha.norm.mul_const _

lemma conv_integrable (hm : Kernel m) (mf : Measurable f) (mg : Measurable g)
    (hf : Integrable f) (hg : Integrable g) : Integrable (conv m f g) :=
  (conv_joint hm.meas mf mg (hm.mul_int hf) hg).integral_prod_left

lemma ift_conv (hm : Kernel m) (mf : Measurable f) (mg : Measurable g)
    (hf : Integrable f) (hg : Integrable g) (x : E) :
    𝓕⁻ (conv m f g) x = 𝓕⁻ (fun y => m y * f y) x * 𝓕⁻ g x := by
  let G (z y : E) := wave z x * (m y * f y * g (z-y))
  have hi : Integrable (Function.uncurry G) (volume.prod volume) := by
    have h : Continuous (fun p : E × E => wave p.1 x) :=
      wave_cont.comp (f := fun p : E × E => (p.1,x)) (by fun_prop)
    exact (conv_joint hm.meas mf mg (hm.mul_int hf) hg).bdd_mul h.aestronglyMeasurable
      (Eventually.of_forall fun p => (wave_norm p.1 x).le)
  simp only [inv_eq,conv]
  simp_rw [← integral_const_mul (wave _ x)]
  rw [integral_integral_swap (f := G) hi,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_add_left_eq_self (fun z => G z y) y, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  simp only [G,wave_add,add_sub_cancel_left]
  ring

end

section

structure Good (f : E → ℂ) : Prop where
  meas : Measurable f
  int : Integrable f
  bd : ∃ A : ℝ, ∀ z, ‖f z‖ ≤ A

lemma Rapid.good {S : Set ℝ} {f : Band} (h : Rapid S f) {t : ℝ} (ht : t ∈ S) :
    Good (f t) := by
  obtain ⟨A,_,a⟩ := h.cap
  exact ⟨h.meas _ ht,h.int ht,A,a _ ht⟩

variable {m : E → ℂ} {u : Field} {f g : E → ℂ}

lemma Good.conv_inner (hf : Good f) (hg : Good g) (hm : Kernel m) (x : E) :
    Integrable (fun y => m y * f y * g (x-y)) := by
  obtain ⟨A,h⟩ := hg.bd
  exact hm.conv_int hf.int hg.meas h x

lemma Good.conv_int (hf : Good f) (hg : Good g) (hm : Kernel m) :
    Integrable (conv m f g) :=
  conv_integrable hm hf.meas hg.meas hf.int hg.int

def adv (m : E → ℂ) (u : Field) (i : J) (z : E) :=
  ∑ j, conv m (u j) (spaceD j (u i)) z

lemma adv_eq (hm : Kernel m) (h : ∀ i, Good (u i))
    (hd : ∀ i j, Good (spaceD j (u i))) (hu : divZero u) (i : J) (z : E) :
    adv m u i z = ii * flux z (stress m u z) i := by
  unfold adv flux stress conv
  rw [Finset.mul_sum]
  have h1 (j : J) (_ : j ∈ Finset.univ) :=
    (h j).conv_inner (hd i j) hm z
  have h2 (j : J) (_ : j ∈ Finset.univ) :=
    (((h j).conv_inner (h i) hm z).const_mul (z j : ℂ)).const_mul ii
  rw [← integral_finsetSum _ h1]
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ h2]
  apply integral_congr_ae
  filter_upwards with y
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  calc
    _ = -(ii * m y * u i (z-y)) * ∑ j, (y j : ℂ) * u j y := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [spaceD, PiLp.sub_apply,Complex.ofReal_sub]; ring
    _ = 0 := by rw [hu y,mul_zero]

end

section

def fl (f : E → ℂ) (z : E) := ∑ j, spaceD j (spaceD j f) z

lemma fl_eq (f : E → ℂ) (z : E) : fl f z = -((tau^2 * ‖z‖^2 : ℝ) : ℂ) * f z := by
  calc
    _ = ii^2 * (∑ j, (z j : ℂ) * z j) * f z := by
      rw [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by unfold spaceD; ring
    _ = _ := by rw [ii_sq,coord_sqC,Complex.ofReal_mul,neg_mul]

lemma ift_sum {F : J → E → ℂ} (h : ∀ j, Integrable (F j)) (x : E) :
    𝓕⁻ (fun z => ∑ j, F j z) x = ∑ j, 𝓕⁻ (F j) x := by
  simp only [inv_eq,Finset.mul_sum]
  exact integral_finsetSum _ (fun j _ => wave_int (h j) x)

lemma ift_add {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) (x : E) :
    𝓕⁻ (fun z => f z + g z) x = 𝓕⁻ f x + 𝓕⁻ g x := by
  simp only [inv_eq,mul_add]
  exact integral_add (wave_int hf x) (wave_int hg x)

lemma ift_scale (a : ℂ) (f : E → ℂ) (x : E) :
    𝓕⁻ (fun z => a * f z) x = a * 𝓕⁻ f x := by
  simp only [inv_eq,← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by dsimp; ring)

variable {m : E → ℂ} {u : Field}

lemma ift_adv (hm : Kernel m) (h : ∀ i, Good (u i))
    (hd : ∀ i j, Good (spaceD j (u i))) (i : J) (x : E) :
    𝓕⁻ (adv m u i) x =
      ∑ j, 𝓕⁻ (fun y => m y * u j y) x * 𝓕⁻ (spaceD j (u i)) x := by
  unfold adv
  rw [ift_sum (F := fun j => conv m (u j) (spaceD j (u i)))
    (fun j => (h j).conv_int (hd i j) hm)]
  exact Finset.sum_congr rfl fun j _ =>
    ift_conv hm (h j).meas (hd i j).meas (h j).int (hd i j).int x

lemma ift_div (hd : ∀ i j, Good (spaceD j (u i))) (hu : divZero u) (x : E) :
    ∑ i, 𝓕⁻ (spaceD i (u i)) x = 0 := by
  rw [← ift_sum (F := fun i => spaceD i (u i)) (fun i => (hd i i).int), inv_eq]
  simp only [spaceD,← Finset.mul_sum, hu _, mul_zero,integral_zero]

lemma equation_freq (hm : Kernel m) (h : ∀ i, Good (u i))
    (hd : ∀ i j, Good (spaceD j (u i))) (hu : divZero u) (ν : ℝ) (i : J) (z : E) :
    velo (ν*tau^2) u (rhs m u) i z + adv m u i z +
        spaceD i (fun y => pres y (stress m u y)) z = (ν : ℂ) * fl (u i) z := by
  rw [adv_eq hm h hd hu,fl_eq]
  simp only [velo, rhs, proj, freq, Complex.real_smul, Complex.ofReal_mul, spaceD]
  ring

end

section

namespace Data

variable (d : Data) (hf : Fast d.F)

def U (i : J) : Band := fun t => d.limit t i
def P : Band := pressure d.m d.limit

include hf

lemma u_rapid (i : J) : Rapid d.window (d.U i) := (d.jet_limit hf 0 i).base
lemma p_rapid : Rapid d.window d.P := (d.jet_p hf 0).base

lemma time_inv {t : ℝ} (ht : 0 ≤ t) (ht' : t < d.T) (hw : t ∈ d.window) (i : J) (x : E) :
    HasDerivAt (fun s => 𝓕⁻ (d.limit s i) x) (𝓕⁻ (d.V t i) x) t := by
  obtain ⟨a,g,b,e⟩ := (d.jet_limit hf 1 i).parts
  have eq : d.V t i = g t :=
    funext fun z => (d.forward ht ht' i z).unique (e t hw z)
  rw [eq]
  exact a.inverse_der b.base d.open_window e hw x

lemma eq_spec {t ν : ℝ} (ha : d.a = ν*tau^2) (hw : t ∈ d.window)
    (i : J) (z : E) :
    d.V t i z + adv d.m (d.limit t) i z + spaceD i (d.P t) z =
      (ν : ℂ) * fl (d.limit t i) z := by
  have e : d.W t = rhs d.m (d.limit t) := by
    funext j y
    rw [W,force,damp_eq d.K_pos hw.2.le,Complex.ofReal_one,one_mul]
  rw [V,e,ha]
  exact equation_freq d.hm (fun j => (d.u_rapid hf j).good hw)
    (fun j k => ((d.u_rapid hf j).dx k).good hw) (d.limit_tube.sol t) ν i z

lemma eq_inv {t ν : ℝ} (ha : d.a = ν*tau^2) (hw : t ∈ d.window) (i : J) (x : E) :
    𝓕⁻ (d.V t i) x +
      (∑ j, 𝓕⁻ (fun y => d.m y * d.limit t j y) x * 𝓕⁻ (spaceD j (d.limit t i)) x) +
      𝓕⁻ (spaceD i (d.P t)) x =
        (ν : ℂ) * ∑ j, 𝓕⁻ (spaceD j (spaceD j (d.limit t i))) x := by
  have g (j : J) : Good (d.limit t j) := (d.u_rapid hf j).good hw
  have g' (j k : J) : Good (spaceD k (d.limit t j)) := ((d.u_rapid hf j).dx k).good hw
  have h1 : Integrable (d.V t i) := by
    obtain ⟨B,b⟩ := d.V_fast hf 4
    exact (b t).int (d.V_reg t) i
  have h2 : Integrable (adv d.m (d.limit t) i) :=
    integrable_finsetSum _ (fun j _ => (g j).conv_int (g' i j) d.hm)
  have h3 : Integrable (spaceD i (d.P t)) := ((d.p_rapid hf).dx i).int hw
  have h4 (j : J) : Integrable (spaceD j (spaceD j (d.limit t i))) :=
    (((d.u_rapid hf i).dx j).dx j).int hw
  rw [← ift_adv d.hm g g' i x,← ift_add h1 h2,← ift_add
    (f := fun z => d.V t i z + adv d.m (d.limit t) i z) (h1.add h2) h3,
    ← ift_sum (F := fun j => spaceD j (spaceD j (d.limit t i))) h4,← ift_scale]
  exact congrArg (fun f : E → ℂ => 𝓕⁻ f x) (funext (d.eq_spec hf ha hw i))

end Data

end

section

/- ### Coordinate formulas in the prescribed Euclidean space -/

lemma divergence_eq (v : E → E) (x : E) :
    divergence v x = ∑ i, (fderiv ℝ v x (axis i)) i := by
  rw [divergence,LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun J ℝ).toBasis,
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  rw [← Module.Basis.equivFun_apply,OrthonormalBasis.coe_toBasis_repr,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rfl

lemma gradient_eq (p : E → ℝ) (x : E) (i : J) :
    gradient p x i = fderiv ℝ p x (axis i) := by
  rw [← inner_gradient_left, axis,EuclideanSpace.inner_single_right]; simp

lemma component_der {v : E → E} (h : Differentiable ℝ v) (i : J) (x y : E) :
    fderiv ℝ (fun z => v z i) x y = (fderiv ℝ v x y) i := by
  have a := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x (h x).hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℝ => L y) a.fderiv

lemma lap_eq {v : E → E} (h : ContDiff ℝ ∞ v) (x : E) :
    Δ v x = ∑ j, fderiv ℝ (fun z => fderiv ℝ v z (axis j)) x (axis j) := by
  have h' : Differentiable ℝ (fderiv ℝ v) :=
    (h.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr (show (1:ℕ∞)+1 ≤ ⊤ from le_top))).differentiable one_ne_zero
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v (EuclideanSpace.basisFun J ℝ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [iteratedFDeriv_two_apply, fderiv_clm_apply (h' x) (differentiableAt_const (axis j))]
  simp [axis]

lemma real_der {f : E → ℂ} (h : Differentiable ℝ f) (x y : E) :
    fderiv ℝ (fun z => (f z).re) x y = (fderiv ℝ f x y).re := by
  have a := Complex.reCLM.hasFDerivAt.comp x (h x).hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℝ => L y) a.fderiv

lemma proj_sum (f : J → E) (i : J) : (∑ j, f j) i = ∑ j, f j i :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) f Finset.univ

end

section

def view (u : Field) (x : E) : E := WithLp.toLp 2 (fun i => (𝓕⁻ (u i) x).re)
lemma view_apply (u : Field) (x : E) (i : J) : view u x i = (𝓕⁻ (u i) x).re := rfl

lemma ift_real {f : E → ℂ} (h : ∀ z, f (-z) = conj (f z)) (x : E) :
    ((𝓕⁻ f x).re : ℂ) = 𝓕⁻ f x := by
  apply Complex.conj_eq_iff_re.mp
  rw [inv_eq,← integral_conj]
  exact (show (∫ z, conj (wave z x * f z)) = ∫ z, wave (-z) x * f (-z) by
    simp_rw [map_mul,wave_neg,h]).trans (integral_neg_eq_self (fun z => wave z x * f z) volume)

namespace Data
variable (d : Data) (hf : Fast d.F)

def vel (x : E) (t : ℝ) : E := view (d.limit t) x
def pr (x : E) (t : ℝ) : ℝ := (𝓕⁻ (d.P t) x).re - (𝓕⁻ (d.P t) 0).re

include hf

lemma vel_slice {t : ℝ} (ht : t ∈ d.window) : ContDiff ℝ ∞ (fun x => d.vel x t) := by
  apply (contDiff_piLp 2).mpr
  intro i
  have a : ContDiffOn ℝ ∞ (invBand (d.U i)) (slab d.window) :=
    inv_smooth (fun k => d.jet_limit hf k i) d.open_window
  exact Complex.reCLM.contDiff.comp (a.comp_contDiff (f := fun x : E => (x,t))
    (contDiff_id.prodMk contDiff_const) (fun _ => ⟨mem_univ _,ht⟩))

lemma vel_time {x : E} {t : ℝ} (ht : t ∈ d.window) :
    DifferentiableAt ℝ (d.vel x) t := by
  have c : ContDiffOn ℝ ∞ (fun s => d.vel x s) d.window := by
    apply (contDiffOn_piLp 2).mpr
    intro i
    have a : ContDiffOn ℝ ∞ (invBand (d.U i)) (slab d.window) :=
      inv_smooth (fun k => d.jet_limit hf k i) d.open_window
    exact Complex.reCLM.contDiff.comp_contDiffOn (a.comp (f := fun s : ℝ => (x,s))
      (contDiffOn_const.prodMk contDiffOn_id) (fun _ h => ⟨mem_univ _,h⟩))
  exact (c.differentiableOn (by simp) _ ht).differentiableAt (d.open_window.mem_nhds ht)

lemma time_component {t : ℝ} (ht : 0 ≤ t) (ht' : t < d.T) (hw : t ∈ d.window)
    (x : E) (i : J) :
    derivWithin (d.vel x) (Ici 0) t i = (𝓕⁻ (d.V t i) x).re := by
  have a := (d.vel_time hf (x := x) hw).hasDerivAt
  rw [a.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)]
  have b := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t a
  exact b.unique (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (d.time_inv hf ht ht' hw i x))

end Data

end

section

namespace Data
variable (d : Data) (hf : Fast d.F)
include hf

lemma space_component {t : ℝ} (ht : t ∈ d.window) (x : E) (j i : J) :
    fderiv ℝ (fun y => d.vel y t) x (axis j) i =
      (𝓕⁻ (spaceD j (d.limit t i)) x).re := by
  rw [← component_der ((d.vel_slice hf ht).differentiable (by simp))]
  change fderiv ℝ (fun y => (𝓕⁻ (d.U i t) y).re) x (axis j) = _
  rw [real_der ((d.u_rapid hf i).ift_diff ht), (d.u_rapid hf i).axis_der ht]
  rfl

lemma div_free {t : ℝ} (ht : t ∈ d.window) (x : E) :
    divergence (fun y => d.vel y t) x = 0 := by
  rw [divergence_eq]
  simp only [d.space_component hf ht,← Complex.re_sum]
  rw [ift_div (u := d.limit t) (fun i j => ((d.u_rapid hf i).dx j).good ht) (d.limit_tube.sol t),Complex.zero_re]

lemma pressure_grad {t : ℝ} (ht : t ∈ d.window) (x : E) (i : J) :
    gradient (fun y => d.pr y t) x i = (𝓕⁻ (spaceD i (d.P t)) x).re := by
  rw [gradient_eq]
  unfold pr
  rw [fderiv_sub_const,real_der ((d.p_rapid hf).ift_diff ht),(d.p_rapid hf).axis_der ht]
  rfl

lemma lap_component {t : ℝ} (ht : t ∈ d.window) (x : E) (i : J) :
    Δ (fun y => d.vel y t) x i =
      (∑ j, 𝓕⁻ (spaceD j (spaceD j (d.limit t i))) x).re := by
  have h := d.vel_slice hf ht
  have h' := (h.fderiv_right (m := 1)
    (WithTop.coe_le_coe.mpr (show (1:ℕ∞)+1 ≤ ⊤ from le_top))).differentiable one_ne_zero
  rw [lap_eq h,proj_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← component_der (h'.clm_apply (differentiable_const (axis j)))]
  simp only [d.space_component hf ht]
  have a := (d.u_rapid hf i).dx j
  change fderiv ℝ (fun y => (𝓕⁻ (dx j (d.U i) t) y).re) x (axis j) = _
  rw [real_der (a.ift_diff ht),a.axis_der ht]
  rfl

end Data

end

section

def complexCoord (i : J) : E →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj i)

lemma complexCoord_apply (i : J) (x : E) : complexCoord i x = (x i : ℂ) := rfl

namespace Data
variable (d : Data) (hf : Fast d.F)
include hf

lemma average_vel {t r : ℝ} (ht : t ∈ d.window) (hm : d.m = avgMult r) (x : E) (j : J) :
    ((↑((⨍ y in ball x r, d.vel y t) j)) : ℂ) =
      𝓕⁻ (fun z => d.m z * d.limit t j z) x := by
  have hv : IntegrableOn (fun y => d.vel y t) (ball x r) :=
    (ContinuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall x r)
      (d.vel_slice hf ht).continuous.continuousOn).mono_set ball_subset_closedBall
  have e (y : E) : complexCoord j (d.vel y t) = 𝓕⁻ (d.limit t j) y :=
    ift_real (d.limit_tube.hermitian t j) y
  rw [← complexCoord_apply,hm,← ift_avg (f := d.limit t j) ((d.u_rapid hf j).int ht)]
  rw [setAverage_eq,setAverage_eq,map_smul,← (complexCoord j).integral_comp_comm hv]
  simp only [e]

lemma advection {t r : ℝ} (ht : t ∈ d.window) (hm : d.m = avgMult r) (x : E) (i : J) :
    fderiv ℝ (fun y => d.vel y t) x (⨍ y in ball x r, d.vel y t) i =
      (∑ j, 𝓕⁻ (fun z => d.m z * d.limit t j z) x * 𝓕⁻ (spaceD j (d.limit t i)) x).re := by
  rw [expand_linear,proj_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← d.average_vel hf ht hm x j,PiLp.smul_apply,d.space_component hf ht]
  simp

lemma momentum {t ν r : ℝ} (ha : d.a = ν*tau^2) (hm : d.m = avgMult r)
    (ht : 0 ≤ t) (ht' : t < d.T) (hw : t ∈ d.window) (x : E) :
    derivWithin (d.vel x) (Ici 0) t +
      fderiv ℝ (fun y => d.vel y t) x (⨍ y in ball x r, d.vel y t) =
        ν • Δ (fun y => d.vel y t) x - gradient (fun y => d.pr y t) x := by
  ext i
  rw [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,d.time_component hf ht ht' hw,
    d.advection hf hw hm, d.lap_component hf hw,d.pressure_grad hf hw,eq_sub_iff_add_eq]
  simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,smul_eq_mul] using
    congrArg Complex.re (d.eq_inv hf ha hw i x)

end Data

end

section

lemma view_sq {u : Field} (hu : herm u) (x : E) :
    ‖view u x‖^2 = ∑ i, ‖𝓕⁻ (u i) x‖^2 := by
  rw [← coords_sq]
  apply Finset.sum_congr rfl
  intro i _
  have a : ((view u x i : ℝ) : ℂ) = 𝓕⁻ (u i) x := ift_real (hu i) x
  rw [← a,Complex.norm_real,Real.norm_eq_abs,sq_abs]

lemma view_energy {u : Field} {A : ℝ} (h : Reg u) (hu : herm u) (ha : Bnd 4 A u) :
    (∫⁻ x, ENNReal.ofReal (‖view u x‖^2)) = ENNReal.ofReal (mass u) := by
  have e (i : J) := ift_sq (ha.int h i) (ha.sq_int h i)
  have d (i : J) (_ : i ∈ Finset.univ) := (e i).1
  simp_rw [view_sq hu]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ d)
    (Eventually.of_forall fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _),
    integral_finsetSum _ d]
  exact congrArg ENNReal.ofReal (Finset.sum_congr rfl fun i _ => (e i).2)

lemma Data.vel_energy (d : Data) (hf : Fast d.F) {t : ℝ} (ht : t ∈ Icc 0 d.T) :
    (∫⁻ x, ENNReal.ofReal (‖d.vel x t‖^2)) ≤ ENNReal.ofReal (mass d.F) := by
  unfold vel
  rw [view_energy (d.limit_tube.nice.reg t) (d.limit_tube.hermitian t) (d.limit_tube.bound t)]
  exact ENNReal.ofReal_le_ofReal (d.energy hf ht)

end

section

/- ### Extending the solution smoothly beyond the target interval -/

lemma Data.clock (d : Data) (hf : Fast d.F) (hk : mass d.F < d.K)
    {b : ℝ} (hb : 0 ≤ b) (hT : b < d.T) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ t, ψ t ∈ d.window) ∧
      ∀ t ∈ Icc 0 b, ψ =ᶠ[𝓝 t] id := by
  obtain ⟨ε,he,h⟩ := Metric.mem_nhds_iff.mp
    (d.open_window.mem_nhds (d.in_window hf hk le_rfl (hb.trans_lt hT)))
  let δ := min ε (d.T-b)
  have hd : 0 < δ := lt_min he (sub_pos.mpr hT)
  let χ : ContDiffBump (b/2) := ⟨b/2 + δ/2,b/2 + δ,by positivity,by linarith⟩
  let ψ := fun t => b/2 + χ t * (t-b/2)
  refine ⟨ψ,contDiff_const.add (χ.contDiff.mul (contDiff_id.sub contDiff_const)),?_,?_⟩
  · intro t
    have hh : |ψ t - b/2| < b/2 + δ := by
      unfold ψ
      rw [add_sub_cancel_left,abs_mul,abs_of_nonneg (χ.nonneg (x := t))]
      by_cases a : χ.rOut ≤ dist t (b/2)
      · rw [χ.zero_of_le_dist a,zero_mul]; positivity
      · rw [Real.dist_eq] at a
        exact (mul_le_of_le_one_left (abs_nonneg _) (χ.le_one (x := t))).trans_lt (lt_of_not_ge a)
    obtain ⟨l,r⟩ := abs_lt.mp hh
    rcases le_total 0 (ψ t) with ht|ht
    · exact d.in_window hf hk ht (by linarith [show δ ≤ d.T-b from min_le_right _ _])
    · apply h
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonpos ht]
      linarith [show δ ≤ ε from min_le_left _ _]
  · intro t ht
    have a : t ∈ ball (b/2) χ.rIn := by
      rw [mem_ball,Real.dist_eq]
      change |t-b/2| < b/2 + δ/2
      rw [abs_lt]; constructor <;> linarith [ht.1,ht.2]
    filter_upwards [χ.eventuallyEq_one_of_mem_ball a] with s hs
    unfold ψ
    rw [hs,Pi.one_apply,one_mul,add_sub_cancel,id_eq]

end

section

namespace Data
variable (d : Data) (hf : Fast d.F)
include hf

lemma vel_smooth {ψ : ℝ → ℝ} (c : ContDiff ℝ ∞ ψ) (h : ∀ t, ψ t ∈ d.window) :
    ContDiff ℝ ∞ (fun p : E × ℝ => d.vel p.1 (ψ p.2)) := by
  apply (contDiff_piLp 2).mpr
  intro i
  have a : ContDiffOn ℝ ∞ (invBand (d.U i)) (slab d.window) :=
    inv_smooth (fun k => d.jet_limit hf k i) d.open_window
  exact Complex.reCLM.contDiff.comp
    (a.comp_contDiff (f := fun p : E × ℝ => (p.1,ψ p.2))
      (contDiff_fst.prodMk (c.comp contDiff_snd)) (fun _ => ⟨mem_univ _,h _⟩))

lemma pr_smooth {ψ : ℝ → ℝ} (c : ContDiff ℝ ∞ ψ) (h : ∀ t, ψ t ∈ d.window) :
    ContDiff ℝ ∞ (fun p : E × ℝ => d.pr p.1 (ψ p.2)) := by
  have a : ContDiffOn ℝ ∞ (invBand d.P) (slab d.window) :=
    inv_smooth (d.jet_p hf) d.open_window
  have e {g : E × ℝ → E} (cg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun p : E × ℝ => (𝓕⁻ (d.P (ψ p.2)) (g p)).re) :=
    Complex.reCLM.contDiff.comp
      (a.comp_contDiff (f := fun p : E × ℝ => (g p,ψ p.2))
        (cg.prodMk (c.comp contDiff_snd)) (fun _ => ⟨mem_univ _,h _⟩))
  exact (e contDiff_fst).sub (e contDiff_const)

lemma slab_solution (hk : mass d.F < d.K) {b r ν : ℝ} (hb : 0 ≤ b) (hT : b < d.T)
    (ha : d.a = ν*tau^2) (hm : d.m = avgMult r) :
    ∃ (v : E → ℝ → E) (p : E → ℝ → ℝ),
      ContDiff ℝ ∞ (↿v) ∧ ContDiff ℝ ∞ (↿p) ∧
      (∀ x, v x 0 = view d.F x) ∧ (∀ t ∈ Icc 0 b, p 0 t = 0) ∧
      (∀ t ∈ Icc 0 b, (∫⁻ x, ENNReal.ofReal (‖v x t‖^2)) ≤ ENNReal.ofReal (mass d.F)) ∧
      (∀ x, ∀ t ∈ Icc 0 b, divergence (v · t) x = 0) ∧
      (∀ x, ∀ t ∈ Icc 0 b,
        derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (⨍ y in ball x r, v y t) =
          ν • Δ (v · t) x - gradient (p · t) x) := by
  obtain ⟨ψ,c,h,e⟩ := d.clock hf hk hb hT
  have a (t : ℝ) (ht : t ∈ Icc 0 b) : ψ t = t := (e t ht).eq_of_nhds
  refine ⟨fun x t => d.vel x (ψ t),fun x t => d.pr x (ψ t),
    d.vel_smooth hf c h,d.pr_smooth hf c h,?_,?_,?_,?_,?_⟩
  all_goals dsimp only
  · intro x; rw [vel,a 0 ⟨le_rfl,hb⟩,d.initial]
  · intro t _; rw [pr,sub_self]
  · intro t ht; rw [a t ht]; exact d.vel_energy hf ⟨ht.1,ht.2.trans hT.le⟩
  · intro x t ht; exact d.div_free hf (h t) x
  · intro x t ht
    have q : (fun s => d.vel x (ψ s)) =ᶠ[𝓝 t] d.vel x :=
      (e t ht).mono fun s hs => congrArg (d.vel x) hs
    rw [(q.filter_mono (nhdsWithin_le_nhds (s := Ici 0))).derivWithin_eq q.eq_of_nhds,a t ht]
    exact d.momentum hf ha hm ht.1 (ht.2.trans_lt hT) (a t ht ▸ h t) x

end Data

end

section

/- ### The initial velocity -/

variable {u : E → E} (h : InitialVelocityConditionDecay u)

def schwartzData : SchwartzMap E E where
  toFun := u
  smooth' := h.smooth
  decay' := by
    intro k n
    obtain ⟨C,c⟩ := h.decay n k
    refine ⟨C,fun x => ?_⟩
    have e := c x
    rw [Real.rpow_natCast] at e
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x)
      (le_add_of_nonneg_left zero_le_one) k) (norm_nonneg _)).trans
        ((le_div_iff₀ (by positivity)).mp e)

def initialComp (i : J) : SchwartzMap E ℂ :=
  (schwartzData h).postcompCLM (complexCoord i)

lemma initialComp_eq (i : J) (x : E) : initialComp h i x = (u x i : ℂ) := rfl

def spectrum : Field := fun i => ⇑(𝓕 (initialComp h i) : SchwartzMap E ℂ)

lemma spectrum_reg : Reg (spectrum h) :=
  fun i => (𝓕 (initialComp h i) : SchwartzMap E ℂ).continuous.measurable

lemma schwartz_bound (f : SchwartzMap E ℂ) (k : ℕ) :
    ∃ C : ℝ, ∀ x, ‖f x‖ * wt k x ≤ C := by
  have e (x : E) := SchwartzMap.one_add_le_sup_seminorm_apply
    (𝕜 := ℝ) (m := (k,0)) (le_refl k) (le_refl 0) f x
  simp only [norm_iteratedFDeriv_zero] at e
  exact ⟨_,fun x => by rw [mul_comm]; exact e x⟩

lemma spectrum_fast : Fast (spectrum h) := by
  intro k
  choose C c using fun i => schwartz_bound (𝓕 (initialComp h i)) k
  obtain ⟨A,a⟩ := Finite.bddAbove_range C
  exact ⟨A,fun i x => (c i x).trans (a (mem_range_self i))⟩

lemma spectrum_inv (x : E) : view (spectrum h) x = u x := by
  ext i
  rw [view_apply,spectrum,← SchwartzMap.fourierInv_coe,fourierInv_fourier_eq,
    initialComp_eq,Complex.ofReal_re]

lemma spectrum_real : herm (spectrum h) := by
  intro i z
  unfold spectrum
  rw [SchwartzMap.fourier_coe,← Real.fourierInv_eq_fourier_neg,inv_eq,Real.fourier_eq',← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [initialComp_eq, wave, tau, ← Complex.exp_conj, map_ofNat]

end

section

variable {u : E → E} (h : InitialVelocityConditionDecay u)

def initialD (i : J) : SchwartzMap E ℂ :=
  LineDeriv.lineDerivOp (axis i) (initialComp h i)

lemma initialD_eq (i : J) (x : E) :
    initialD h i x = ((fderiv ℝ u x (axis i) i : ℝ) : ℂ) := by
  rw [initialD,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have a := (complexCoord i).hasFDerivAt.comp x
    ((h.smooth.differentiable (by simp)) x).hasFDerivAt
  exact congrArg (fun L : E →L[ℝ] ℂ => L (axis i)) a.fderiv

lemma initialD_sum : ∑ i, initialD h i = 0 := by
  ext1 x
  rw [sum_apply]
  simp only [initialD_eq,← Complex.ofReal_sum,← divergence_eq,h.div_free,Complex.ofReal_zero]
  rfl

lemma initialD_ft (i : J) (z : E) :
    (𝓕 (initialD h i)) z = ii * ((z i : ℂ) * spectrum h i z) := by
  have hg : Function.HasTemperateGrowth (fun x : E => ⟪x,axis i⟫) :=
    ((innerSL ℝ).flip (axis i)).hasTemperateGrowth
  rw [initialD,SchwartzMap.fourier_lineDerivOp_eq]
  simp only [smul_apply,SchwartzMap.smulLeftCLM_apply hg]
  simp [Complex.real_smul,
    EuclideanSpace.inner_single_right,axis,spectrum,ii,tau]

lemma spectrum_sol : divZero (spectrum h) := by
  intro z
  have h0 : ii ≠ 0 := norm_pos_iff.mp (by rw [ii_norm]; exact tau_pos)
  apply (mul_eq_zero_iff_left h0).mp
  rw [Finset.mul_sum]
  simp_rw [← initialD_ft]
  rw [← sum_apply,← fourier_sum,initialD_sum]
  simp

end

section

lemma result : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2.H1 := by
  intro ν hν u₀ h
  let F := spectrum h
  have hf : Fast F := spectrum_fast h
  obtain ⟨A,hA⟩ := hf 4
  refine ⟨ENNReal.ofReal (mass F),ENNReal.ofReal_lt_top,fun N => ?_⟩
  let r := 1 / ((N:ℝ)+1)
  let d : Data := {
    a := ν*tau^2
    T := (N:ℝ)+1
    K := 1+mass F
    m := avgMult r
    F := F
    A := A
    ha := mul_pos hν (sq_pos_of_pos tau_pos)
    ht := by positivity
    hk := le_add_of_nonneg_right (mass_nn F)
    hm := avgMult_kernel (by unfold r; positivity)
    reg := spectrum_reg h
    sol := spectrum_sol h
    real := spectrum_real h
    init := hA }
  have hk : mass d.F < d.K := lt_add_of_pos_left _ zero_lt_one
  have ht : (N:ℝ) < d.T := lt_add_of_pos_right _ zero_lt_one
  obtain ⟨v,p,cv,cp,iv,hp,hv,hdiv,hNS⟩ := d.slab_solution hf hk (Nat.cast_nonneg N) ht
    (ν := ν) (r := r) rfl rfl
  exact ⟨v,p,cv,cp,fun x => (iv x).trans (spectrum_inv h x),hp,hv,hdiv,hNS⟩

end

end
end BallFlow

theorem OMA.solution : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_R3_R2.H1 := by
  exact BallFlow.result
