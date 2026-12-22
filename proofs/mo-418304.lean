import OMAStatements.S_mo_418304

-- Credit: @evstki

/-!
# Heat potentials for the Dirichlet problem

Source: https://mathoverflow.net/questions/418304

The proof separates the whole-space estimates from the weak comparison principle.

* `estimate_critical` integrates a tail estimate after splitting the kernel in time.
  The same argument applies to the forcing and the initial datum. Finite measure
  and the endpoint bounds give `estimate_forcing` and `estimate_initial`.
* `kato` tests the weak equation with time translates of smooth approximations
  to the sign of the solution. Applying it to a truncated backward heat kernel
  gives `abs_le_heat_domination` after taking the limit of the averages.
-/

open MeasureTheory Set Filter TopologicalSpace Real
open scoped Distributions ENNReal NNReal Topology ContDiff
open OMA.S_mo_418304

noncomputable section

namespace OMA.P_mo_418304

variable {d : ℕ}

def K (x : Space d) (t : ℝ) : ℝ :=
  if 0 < t then (4 * π * t) ^ (-(d : ℝ) / 2) * exp (-‖x‖ ^ 2 / (4 * t)) else 0

lemma K_nonneg (x : Space d) (t : ℝ) : 0 ≤ K x t := by
  unfold K
  split
  · positivity
  · exact le_rfl

lemma K_pos (x : Space d) {t : ℝ} (ht : 0 < t) : 0 < K x t := by
  rw [K, if_pos ht]
  positivity

lemma K_le (x : Space d) {t : ℝ} (ht : 0 < t) :
    K x t ≤ (4 * π * t) ^ (-(d : ℝ) / 2) := by
  rw [K, if_pos ht]
  exact mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)))

lemma K_meas : Measurable (fun z : Space d × ℝ => K z.1 z.2) := by
  unfold K
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (by fun_prop) measurable_const

lemma integral_K_pow {s t : ℝ} (ht : 0 < t) (hs : 0 < s) :
    (∫ x : Space d, K x t ^ s) =
      (4 * π * t) ^ (-(d : ℝ) * (s - 1) / 2) * s ^ (-(d : ℝ) / 2) := by
  have he (x : Space d) : K x t ^ s =
      ((4 * π * t) ^ (-(d : ℝ) / 2)) ^ s * exp (-(s / (4 * t)) * ‖x‖ ^ 2) := by
    rw [K, if_pos ht, Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul]
    congr 2
    ring
  simp_rw [he]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    finrank_euclideanSpace_fin,
    show π / (s / (4 * t)) = 4 * π * t / s by rw [div_div_eq_mul_div]; ring,
    Real.div_rpow (by positivity) hs.le, ← Real.rpow_mul (by positivity),
    div_eq_mul_inv ((4 * π * t) ^ ((d : ℝ) / 2)), ← mul_assoc,
    ← Real.rpow_add (by positivity), ← Real.rpow_neg hs.le]
  ring_nf

lemma integral_K (d : ℕ) {t : ℝ} (ht : 0 < t) :
    (∫ x : Space d, K x t) = 1 := by
  simpa using integral_K_pow (d := d) ht zero_lt_one

lemma integrable_K_pow {s t : ℝ} (ht : 0 < t) (hs : 0 < s) :
    Integrable (fun x : Space d => K x t ^ s) := by
  by_contra h
  have he := integral_K_pow (d := d) ht hs
  rw [integral_undef h] at he
  exact (ne_of_lt (by positivity)) he

lemma integrable_K {t : ℝ} (ht : 0 < t) : Integrable (fun x : Space d => K x t) := by
  simpa using integrable_K_pow (d := d) ht zero_lt_one

def heat (z : Space d × ℝ) : ℝ := K z.1 z.2

lemma heat_nonneg (z : Space d × ℝ) : 0 ≤ heat z := K_nonneg _ _

lemma heat_meas : Measurable (heat (d := d)) := K_meas

private lemma heat_moment (d : ℕ) {s : ℝ} (hs : 0 < s) {t : ℝ} (ht : 0 < t) :
    (∫ x : Space d, ‖heat (x, t)‖ ^ s) =
      ((4 * π) ^ (-(d : ℝ) * (s - 1) / 2) * s ^ (-(d : ℝ) / 2)) *
        t ^ (-(d : ℝ) * (s - 1) / 2) := by
  simp only [heat, Real.norm_eq_abs, abs_of_nonneg (K_nonneg _ _), integral_K_pow ht hs,
    Real.mul_rpow (show 0 ≤ 4 * π by positivity) ht.le]
  ring

lemma heat_memLp_iff {s : ℝ} (hs : 0 < s) {I : Set ℝ} (hI : I ⊆ Ioi 0) (hm : MeasurableSet I) :
    MemLp (heat (d := d)) (ENNReal.ofReal s)
        (volume.restrict (univ ×ˢ I)) ↔
      IntegrableOn (fun t => t ^ (-(d : ℝ) * (s - 1) / 2)) I := by
  rw [← integrable_norm_rpow_iff heat_meas.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hs) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hs.le, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ, integrable_prod_iff'
      (heat_meas.norm.pow_const s).aestronglyMeasurable]
  have he : ∀ᵐ t ∂volume.restrict I,
      (∫ x : Space d, ‖‖heat (x,t)‖ ^ s‖) =
        ((4 * π) ^ (-(d : ℝ) * (s - 1) / 2) * s ^ (-(d : ℝ) / 2)) *
        t ^ (-(d : ℝ) * (s - 1) / 2) := by
    filter_upwards [ae_restrict_mem hm] with t ht
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      using heat_moment d hs (hI ht)
  rw [integrable_congr he, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity))]
  apply and_iff_right_of_imp
  intro _
  filter_upwards [ae_restrict_mem hm] with t ht
  simp only [heat, Real.norm_eq_abs, abs_of_nonneg (K_nonneg _ _)]
  exact integrable_K_pow (hI ht) hs

lemma heat_memLp_short {T s : ℝ} (hT : 0 < T) (hs : 0 < s) :
    MemLp (heat (d := d)) (ENNReal.ofReal s) (volume.restrict (univ ×ˢ Ioo 0 T)) ↔
      (d : ℝ) * (s - 1) < 2 := by
  rw [heat_memLp_iff hs Ioo_subset_Ioi_self measurableSet_Ioo,
    intervalIntegral.integrableOn_Ioo_rpow_iff hT]
  constructor <;> intro <;> linarith

lemma heat_memLp_far {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    (h : 2 < (d : ℝ) * (s - 1)) :
    MemLp (heat (d := d)) (ENNReal.ofReal s) (volume.restrict (univ ×ˢ Ioi δ)) :=
  (heat_memLp_iff hs (Ioi_subset_Ioi hδ.le) measurableSet_Ioi).mpr
    (integrableOn_Ioi_rpow_of_lt (by linarith) hδ)

section Distribution

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y}

/-- Integrate a tail estimate using the input as a density. This avoids
a second interpolation endpoint. -/
lemma moment_of_tail {u : X → ℝ} {g : Y → ℝ} {p b c : ℝ}
    (hu : AEMeasurable u μ) (hu₀ : ∀ x, 0 ≤ u x)
    (hg : Measurable g) (hg₀ : ∀ y, 0 ≤ g y)
    (hp : 0 < p) (ha : 0 < p - 1 - b) (hc : 0 < c)
    (htail : ∀ t : ℝ, 0 < t → ENNReal.ofReal t * μ {x | t < u x} ≤
      ENNReal.ofReal (t ^ (-b)) * ∫⁻ y in {y | t < g y ^ c}, ENNReal.ofReal (g y) ∂ν) :
    (∫⁻ x, ENNReal.ofReal (u x ^ p) ∂μ) ≤
      ENNReal.ofReal p / ENNReal.ofReal (p - 1 - b) *
        ∫⁻ y, ENNReal.ofReal (g y ^ (1 + c * (p - 1 - b))) ∂ν := by
  let a := p - 1 - b
  let ρ := ν.withDensity (fun y => ENNReal.ofReal (g y))
  have hgc : Measurable (fun y => g y ^ c) := by fun_prop
  have he : (∫⁻ y, ENNReal.ofReal (g y ^ (1 + c * a)) ∂ν) =
      ENNReal.ofReal a * ∫⁻ t in Ioi 0, ρ {y | t < g y ^ c} * ENNReal.ofReal (t ^ (a - 1)) := by
    rw [← lintegral_rpow_eq_lintegral_meas_lt_mul ρ
      (Eventually.of_forall fun y => Real.rpow_nonneg (hg₀ y) c) hgc.aemeasurable ha,
      lintegral_withDensity_eq_lintegral_mul ν hg.ennreal_ofReal (by fun_prop)]
    apply lintegral_congr
    intro y
    simp only [a, Pi.mul_apply, ← ENNReal.ofReal_mul (hg₀ y), ← Real.rpow_mul (hg₀ y),
      Real.rpow_add_of_nonneg (hg₀ y) zero_le_one (mul_nonneg hc.le ha.le), Real.rpow_one]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ (Eventually.of_forall hu₀) hu hp, he,
    ← mul_assoc, ENNReal.div_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr ha) ENNReal.ofReal_ne_top]
  apply mul_le_mul_right
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  dsimp only [ρ]
  rw [withDensity_apply _ (measurableSet_lt measurable_const hgc)]
  calc
    _ = (ENNReal.ofReal t * μ {x | t < u x}) * ENNReal.ofReal (t ^ (p - 2)) := by
      rw [mul_comm (ENNReal.ofReal t), mul_assoc, ← ENNReal.ofReal_mul ht'.le,
        show p - 1 = 1 + (p - 2) by ring,
        Real.rpow_add ht', Real.rpow_one]
    _ ≤ _ := (mul_le_mul_left (htail t ht') _).trans_eq (by
      rw [mul_comm (ENNReal.ofReal (t ^ (-b))), mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← Real.rpow_add ht', show -b + (p - 2) = a - 1 by unfold a; ring])

def potential (ν : Measure Y) (k : X → Y → ℝ) (g : Y → ℝ) (x : X) :=
  ∫ y, k x y * g y ∂ν

variable [SFinite μ] [SFinite ν] {k : X → Y → ℝ} {g : Y → ℝ}

lemma potential_meas (ν : Measure Y) [SFinite ν]
    (hk : Measurable (Function.uncurry k)) (hg : Measurable g) :
    Measurable (potential ν k g) :=
  (hk.mul (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

omit [MeasurableSpace X] in
lemma potential_nonneg (ν : Measure Y) (hk : ∀ x y, 0 ≤ k x y)
    (hg : ∀ y, 0 ≤ g y) (x : X) : 0 ≤ potential ν k g x :=
  integral_nonneg fun y => mul_nonneg (hk x y) (hg y)

lemma tail_bound {n : X → Y → ℝ} {t D c δ : ℝ} (ht : 0 < t) (hD : 0 ≤ D)
    (hc : 0 < c) (hg : Measurable g) (hg₀ : ∀ y, 0 ≤ g y)
    (hk : Measurable (Function.uncurry k))
    (hn : Measurable (Function.uncurry n)) (hn₀ : ∀ x y, 0 ≤ n x y)
    (hnk : ∀ x y, n x y ≤ k x y)
    (hcol : ∀ y, (∫⁻ x, ENNReal.ofReal (n x y) ∂μ) ≤ ENNReal.ofReal δ)
    (hrow : ∀ x, Integrable (n x) ν ∧ (∫ y, n x y ∂ν) * t ^ c⁻¹ ≤ t)
    (hfar : ∀ x, (∫ y, (k x y - n x y) * g y ∂ν) ≤ D * t) :
    ENNReal.ofReal t * μ {x | t < potential ν k g x / (D + 2)} ≤
      ENNReal.ofReal δ * ∫⁻ y in {y | t < g y ^ c}, ENNReal.ofReal (g y) ∂ν := by
  let A := {y | t < g y ^ c}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  have hxy : Measurable (Function.uncurry fun x y => ENNReal.ofReal (n x y) *
      ENNReal.ofReal (g y)) := hn.ennreal_ofReal.mul (hg.ennreal_ofReal.comp measurable_snd)
  calc
    _ ≤ ∫⁻ x, ∫⁻ y in A, ENNReal.ofReal (n x y) * ENNReal.ofReal (g y) ∂ν ∂μ := by
      rw [← lintegral_indicator_const (measurableSet_lt measurable_const
        ((potential_meas ν hk hg).div_const _))]
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ {x | t < potential ν k g x / (D + 2)}
      · rw [indicator_of_mem hx]
        change t < potential ν k g x / (D + 2) at hx
        replace hx := (lt_div_iff₀ (by positivity)).mp hx
        have hi : Integrable (fun y => k x y * g y) ν := by
          by_contra hf
          rw [potential, integral_undef hf] at hx
          exact (not_lt_of_ge (by positivity)) hx
        have hni : Integrable (fun y => n x y * g y) ν :=
          hi.mono_nonneg
            ((hn.comp (measurable_const.prodMk measurable_id)).mul hg).aestronglyMeasurable
            (.of_forall fun y => mul_nonneg (hn₀ x y) (hg₀ y))
            (.of_forall fun y => mul_le_mul_of_nonneg_right (hnk x y) (hg₀ y))
        have hfi : Integrable (fun y => (k x y - n x y) * g y) ν := by
          simp_rw [sub_mul]
          exact hi.sub hni
        have hlarge := hni.indicator hA
        have hle : potential ν k g x ≤ (∫ y, (k x y - n x y) * g y ∂ν) +
            (∫ y, n x y ∂ν) * t ^ c⁻¹ + ∫ y in A, n x y * g y ∂ν := by
          rw [← integral_mul_const, ← integral_indicator hA,
            ← integral_add hfi ((hrow x).1.mul_const _),
            ← integral_add (f := fun y => (k x y - n x y) * g y + n x y * t ^ c⁻¹)
              (hfi.add ((hrow x).1.mul_const _)) hlarge]
          apply integral_mono hi ((hfi.add ((hrow x).1.mul_const _)).add hlarge)
          intro y
          simp only [Pi.add_apply, sub_mul]
          by_cases hy : y ∈ A
          · rw [indicator_of_mem hy]
            linarith [mul_nonneg (hn₀ x y) (show 0 ≤ t ^ c⁻¹ by positivity)]
          · rw [indicator_of_notMem hy]
            have hl : g y ≤ t ^ c⁻¹ := by
              rw [← Real.rpow_le_rpow_iff (hg₀ y) (by positivity : 0 ≤ t ^ c⁻¹) hc,
                Real.rpow_inv_rpow ht.le hc.ne']
              exact le_of_not_gt hy
            linarith [mul_le_mul_of_nonneg_left hl (hn₀ x y)]
        simp_rw [← ENNReal.ofReal_mul (hn₀ x _)]
        rw [← ofReal_integral_eq_lintegral_ofReal hni.integrableOn
          (.of_forall fun y => mul_nonneg (hn₀ x y) (hg₀ y))]
        apply ENNReal.ofReal_le_ofReal
        linarith [hfar x, (hrow x).2]
      · rw [indicator_of_notMem hx]
        exact bot_le
    _ ≤ _ := by
      rw [lintegral_lintegral_swap hxy.aemeasurable, ← lintegral_const_mul _ hg.ennreal_ofReal]
      apply lintegral_mono
      intro y
      dsimp only
      rw [lintegral_mul_const (f := fun x => ENNReal.ofReal (n x y)) _
        (hn.ennreal_ofReal.comp (measurable_id.prodMk measurable_const))]
      exact mul_le_mul_left (hcol y) _

section
omit [SFinite ν] [SFinite μ]
lemma moment_norm {p : ℝ} (hp : 0 < p) (hg : ∀ y, 0 ≤ g y) :
    (∫⁻ y, ENNReal.ofReal (g y ^ p) ∂ν) = eLpNorm g (ENNReal.ofReal p) ν ^ p := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_ne_zero_iff.mpr hp)
    ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hp.le, one_div, ENNReal.rpow_inv_rpow hp.ne']
  simp_rw [Real.enorm_of_nonneg (hg _), ENNReal.ofReal_rpow_of_nonneg (hg _) hp.le]

def Estimate (μ : Measure X) (ν : Measure Y) (k : X → Y → ℝ) (p q : ℝ≥0∞) :=
  ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : Y → ℝ, (∀ y, 0 ≤ g y) → MemLp g q ν →
    eLpNorm (potential ν k g) p μ ≤ C * eLpNorm g q ν

omit [MeasurableSpace X] in
lemma potential_congr {f : Y → ℝ} (h : f =ᵐ[ν] g) :
    potential ν k f = potential ν k g := by
  funext x
  exact integral_congr_ae (h.mono fun y hy => congrArg (k x y * ·) hy)

omit [MeasurableSpace X] in
lemma potential_smul (ν : Measure Y) (k : X → Y → ℝ) (g : Y → ℝ) (a : ℝ) :
    potential ν k (a • g) = a • potential ν k g := by
  funext x
  simp only [potential, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
  congr 1
  funext y
  ring

lemma estimate_of_unit {p q C : ℝ≥0∞} (hq : q ≠ 0) (hC : C ≠ ⊤)
    (bound : ∀ g : Y → ℝ, Measurable g → (∀ y, 0 ≤ g y) → eLpNorm g q ν = 1 →
      eLpNorm (potential ν k g) p μ ≤ C) :
    Estimate μ ν k p q := by
  refine ⟨C, hC, fun g hg hm => ?_⟩
  let a := (eLpNorm g q ν).toReal
  have ht := hm.eLpNorm_ne_top
  by_cases hz : eLpNorm g q ν = 0
  · rw [potential_congr ((eLpNorm_eq_zero_iff hm.1 hq).mp hz)]
    have he : potential ν k 0 = 0 := by funext x; simp [potential]
    rw [he, eLpNorm_zero]
    exact bot_le
  have ha : 0 < a := ENNReal.toReal_pos hz ht
  let f := fun y => ‖hm.1.mk g y‖
  have he : f =ᵐ[ν] g := by
    filter_upwards [hm.1.ae_eq_mk] with y hy
    simp [f, ← hy, abs_of_nonneg (hg y)]
  have he' : eLpNorm (a⁻¹ • f) q ν = 1 := by
    rw [eLpNorm_const_smul, Real.enorm_of_nonneg (by positivity), ENNReal.ofReal_inv_of_pos ha,
      eLpNorm_congr_ae he, ENNReal.ofReal_toReal ht, ENNReal.inv_mul_cancel hz ht]
  have hb := bound (a⁻¹ • f) (measurable_const.smul hm.1.measurable_mk.norm)
    (fun y => mul_nonneg (inv_nonneg.mpr ha.le) (norm_nonneg _)) he'
  rw [← potential_congr he, ← smul_inv_smul₀ ha.ne' f, potential_smul, eLpNorm_const_smul,
    Real.enorm_of_nonneg ha.le, ENNReal.ofReal_toReal ht, mul_comm C]
  exact mul_le_mul_right hb _

lemma estimate_of_moment {p q : ℝ} {C : ℝ≥0∞} (hp : 0 < p) (hq : 0 < q)
    (hC : C ≠ ⊤) (hk₀ : ∀ x y, 0 ≤ k x y)
    (bound : ∀ g : Y → ℝ, Measurable g → (∀ y, 0 ≤ g y) →
      (∫⁻ y, ENNReal.ofReal (g y ^ q) ∂ν) = 1 →
      (∫⁻ x, ENNReal.ofReal (potential ν k g x ^ p) ∂μ) ≤ C) :
    Estimate μ ν k (ENNReal.ofReal p) (ENNReal.ofReal q) := by
  refine estimate_of_unit (ENNReal.ofReal_ne_zero_iff.mpr hq)
    (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.mpr hp.le) hC) fun g hm hg he => ?_
  have h := bound g hm hg (by rw [moment_norm hq hg, he, ENNReal.one_rpow])
  rw [moment_norm hp (potential_nonneg ν hk₀ hg)] at h
  simpa only [ENNReal.rpow_rpow_inv hp.ne'] using ENNReal.rpow_le_rpow h (inv_nonneg.mpr hp.le)

lemma unit_moment {q : ℝ} (hq : 0 < q) (hm : Measurable g) (hg : ∀ y, 0 ≤ g y)
    (he : (∫⁻ y, ENNReal.ofReal (g y ^ q) ∂ν) = 1) :
    MemLp g (ENNReal.ofReal q) ν ∧ (∫ y, g y ^ q ∂ν) = 1 := by
  constructor
  · rw [moment_norm hq hg] at he
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    have := congrArg (· ^ q⁻¹) he
    rw [ENNReal.rpow_rpow_inv hq.ne', ENNReal.one_rpow] at this
    rw [this]
    exact ENNReal.one_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => Real.rpow_nonneg (hg y) q)
      (by apply Measurable.aestronglyMeasurable; fun_prop), he, ENNReal.toReal_one]

end

/-- At level $t$, the near part has column mass at most $t^{-b}$. The far part
and the near part with $g^c ≤ t$ contribute at most $(D+1)t$ for normalized data.
Integrating the remaining tail gives the input moment of order $1+c(p-1-b)$. -/
lemma estimate_critical {p q b c D : ℝ}
    (hp : 0 < p) (hq : 1 < q) (hc : 0 < c) (hD : 0 ≤ D)
    (he : 1 + c * (p - 1 - b) = q)
    (hk : Measurable (Function.uncurry k)) (hk₀ : ∀ x y, 0 ≤ k x y)
    (splitK : ∀ t : ℝ, 0 < t → ∃ n : X → Y → ℝ, Measurable (Function.uncurry n) ∧
      (∀ x y, 0 ≤ n x y) ∧ (∀ x y, n x y ≤ k x y) ∧
      (∀ y, (∫⁻ x, ENNReal.ofReal (n x y) ∂μ) ≤ ENNReal.ofReal (t ^ (-b))) ∧
      (∀ x, Integrable (n x) ν ∧ (∫ y, n x y ∂ν) * t ^ c⁻¹ ≤ t) ∧
      ∀ g : Y → ℝ, (∀ y, 0 ≤ g y) → MemLp g (ENNReal.ofReal q) ν →
        (∫ y, g y ^ q ∂ν) = 1 → ∀ x, (∫ y, (k x y - n x y) * g y ∂ν) ≤ D * t) :
    Estimate μ ν k (ENNReal.ofReal p) (ENNReal.ofReal q) := by
  have ha : 0 < p - 1 - b := pos_of_mul_pos_right (by linarith : 0 < c * (p - 1 - b)) hc.le
  have hd : 0 < D + 2 := by positivity
  have hq' := zero_lt_one.trans hq
  have hfin := ENNReal.div_ne_top (ENNReal.ofReal_ne_top (r := p))
    (ENNReal.ofReal_ne_zero_iff.mpr ha)
  refine estimate_of_moment hp hq'
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := (D + 2) ^ p)) hfin) hk₀ ?_
  intro g hm hg hunit
  obtain ⟨hgq, hgn⟩ := unit_moment hq' hm hg hunit
  have h := moment_of_tail (μ := μ) (ν := ν)
    ((potential_meas ν hk hm).div_const (D + 2)).aemeasurable
    (fun x => div_nonneg (potential_nonneg ν hk₀ hg x) hd.le) hm hg hp ha hc (by
      intro t ht
      obtain ⟨n, hn, hn₀, hnk, hcol, hrow, hfar⟩ := splitK t ht
      exact tail_bound ht hD hc hm hg hk hn hn₀ hnk hcol hrow (hfar g hg hgq hgn))
  rw [he, hunit, mul_one] at h
  refine le_trans ?_ (mul_le_mul_right h _)
  have hmP := potential_meas ν hk hm
  rw [← lintegral_const_mul _ (by fun_prop)]
  apply le_of_eq
  apply lintegral_congr
  intro x
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow hd.le
    (div_nonneg (potential_nonneg ν hk₀ hg x) hd.le), mul_div_cancel₀ _ hd.ne']

end Distribution

def nearHeat (δ : ℝ) : Space d × ℝ → ℝ := (univ ×ˢ Ioc 0 δ).indicator heat

def farHeat (δ : ℝ) : Space d × ℝ → ℝ := (univ ×ˢ Ioi δ).indicator heat

variable {δ : ℝ}

lemma near_meas (δ : ℝ) : Measurable (nearHeat (d := d) δ) :=
  heat_meas.indicator (MeasurableSet.univ.prod measurableSet_Ioc)

lemma near_nonneg (δ : ℝ) (z : Space d × ℝ) : 0 ≤ nearHeat δ z :=
  indicator_nonneg (fun _ _ => heat_nonneg _) _

lemma far_nonneg (δ : ℝ) (z : Space d × ℝ) : 0 ≤ farHeat δ z :=
  indicator_nonneg (fun _ _ => heat_nonneg _) _

lemma near_le (δ : ℝ) (z : Space d × ℝ) : nearHeat δ z ≤ heat z :=
  indicator_le_self' (fun _ _ => heat_nonneg _) _

lemma sub_near (δ : ℝ) (z : Space d × ℝ) : heat z - nearHeat δ z = farHeat δ z := by
  by_cases ht : 0 < z.2
  · rcases le_or_gt z.2 δ with h|h <;>
      simp [nearHeat, farHeat, not_lt, not_le, *]
  · simp [heat, K, ht, nearHeat, farHeat, indicator]

lemma near_memLp {s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (h : (d : ℝ) * (s - 1) < 2) :
    MemLp (nearHeat (d := d) δ) (ENNReal.ofReal s) := by
  rw [nearHeat, memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioc),
    heat_memLp_iff hs Ioc_subset_Ioi_self measurableSet_Ioc]
  exact (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hδ).mpr (by linarith))

lemma near_integrable (hδ : 0 < δ) : Integrable (nearHeat (d := d) δ) := by
  simpa [memLp_one_iff_integrable] using near_memLp (d := d) hδ zero_lt_one (by simp)

lemma near_mass (d : ℕ) (hδ : 0 < δ) : (∫ z : Space d × ℝ, nearHeat δ z) = δ := by
  have hi := near_integrable (d := d) hδ
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [integral_prod_symm _ hi]
  have he (t : ℝ) : (∫ x : Space d, nearHeat δ (x, t)) = (Ioc 0 δ).indicator (fun _ => 1) t := by
    by_cases ht : t ∈ Ioc 0 δ
    · simp [nearHeat, indicator, ht, heat, integral_K d ht.1]
    · simp [nearHeat, indicator, ht]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal hδ.le, smul_eq_mul, mul_one]

lemma near_column (hδ : 0 < δ) (y : Space d × ℝ) :
    (∫⁻ x, ENNReal.ofReal (nearHeat δ (x - y))) = ENNReal.ofReal δ := by
  rw [Measure.volume_eq_prod, lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (nearHeat δ z)) y,
    ← Measure.volume_eq_prod,
    ← ofReal_integral_eq_lintegral_ofReal (near_integrable hδ) (.of_forall (near_nonneg δ)),
    near_mass d hδ]

private local instance prod_right_inv :
    (volume : Measure (Space d × ℝ)).IsAddRightInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

private local instance prod_left_inv :
    (volume : Measure (Space d × ℝ)).IsAddLeftInvariant := by
  rw [Measure.volume_eq_prod]
  infer_instance

private local instance prod_neg_inv :
    (volume : Measure (Space d × ℝ)).IsNegInvariant := by
  rw [Measure.volume_eq_prod]
  exact ⟨((Measure.measurePreserving_neg (volume : Measure (Space d))).prod
    (Measure.measurePreserving_neg (volume : Measure ℝ))).map_eq⟩

private def scaleExp (d : ℕ) (s : ℝ) := -(d : ℝ) * (s - 1) / 2

private def gaussConst (d : ℕ) (s : ℝ) :=
  (4 * π) ^ scaleExp d s * s ^ (-(d : ℝ) / 2)

private lemma gaussConst_pos (d : ℕ) {s : ℝ} (hs : 0 < s) : 0 < gaussConst d s := by
  unfold gaussConst
  positivity

private lemma far_moment {s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (h : scaleExp d s < -1) :
    (∫ z : Space d × ℝ, farHeat δ z ^ s) =
      (gaussConst d s / (-(scaleExp d s + 1))) * δ ^ (scaleExp d s + 1) := by
  have hm := heat_memLp_far (d := d) hδ hs (by unfold scaleExp at h; linarith)
  have hi := hm.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hs) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hs.le, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ] at hi
  have he (z : Space d × ℝ) : farHeat δ z ^ s =
      (univ ×ˢ Ioi δ).indicator (fun z : Space d × ℝ => ‖heat z‖ ^ s) z := by
    simp [farHeat, indicator, apply_ite (· ^ s), Real.zero_rpow hs.ne',
      Real.norm_of_nonneg (heat_nonneg z)]
  simp_rw [he]
  rw [integral_indicator (MeasurableSet.univ.prod measurableSet_Ioi), Measure.volume_eq_prod,
    ← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hi]
  calc
    _ = ∫ t in Ioi δ, gaussConst d s * t ^ scaleExp d s := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact heat_moment d hs (hδ.trans ht)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt h hδ, div_neg_eq_neg_div]
      ring

private lemma translated_holder {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    [MeasurableAdd E] [MeasurableNeg E] [Measure.IsNegInvariant (volume : Measure E)]
    [Measure.IsAddLeftInvariant (volume : Measure E)] {f g : E → ℝ} {s q : ℝ}
    (hs : s.HolderConjugate q) (hf₀ : ∀ x, 0 ≤ f x) (hg₀ : ∀ x, 0 ≤ g x)
    (hf : MemLp f (ENNReal.ofReal s)) (hg : MemLp g (ENNReal.ofReal q))
    (hunit : (∫ y, g y ^ q) = 1) (x : E) :
    (∫ y, f (x - y) * g y) ≤ (∫ y, f y ^ s) ^ (1 / s) := by
  have hm : MemLp (fun y => f (x - y)) (ENNReal.ofReal s) :=
    hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hs (.of_forall fun y => hf₀ (x - y))
    (.of_forall hg₀) hm hg
  rw [hunit, Real.one_rpow, mul_one, integral_sub_left_eq_self (fun y => f y ^ s)] at h
  exact h

def forcingKernel (x y : Space d × ℝ) := heat (x - y)

def initialKernel (x : Space d × ℝ) (y : Space d) := heat (x - (y, 0))

lemma meas_forcing : Measurable (Function.uncurry (forcingKernel (d := d))) :=
  heat_meas.comp (measurable_fst.sub measurable_snd)

lemma meas_initial : Measurable (Function.uncurry (initialKernel (d := d))) :=
  heat_meas.comp (measurable_fst.sub (measurable_snd.prodMk measurable_const))

lemma forcing_critical {p q : ℝ} (hp : 0 < p) (hq : 1 < q)
    (he : q⁻¹ = p⁻¹ + 2 / ((d : ℝ) + 2)) :
    Estimate volume volume (forcingKernel (d := d)) (ENNReal.ofReal p) (ENNReal.ofReal q) := by
  let s := Real.conjExponent q
  have hs : s.HolderConjugate q := (Real.HolderConjugate.conjExponent hq).symm
  have hs₀ : 0 < s := hs.pos
  have hq₀ := zero_lt_one.trans hq
  let b := p / q - 1
  have hb : b = 2 * p / ((d : ℝ) + 2) := by
    unfold b
    rw [div_eq_mul_inv, he, mul_add, mul_inv_cancel₀ hp.ne']
    ring
  have hb₀ : 0 < b := by rw [hb]; positivity
  have hscale : -b * ((scaleExp d s + 1) * (1 / s)) = 1 := by
    have hh := hs.inv_add_inv_eq_one
    rw [hb]
    have h1 : (scaleExp d s + 1) * (1 / s) = -((d : ℝ) + 2) / (2 * p) := by
      have h2 : s⁻¹ = 1 - (p⁻¹ + 2 / ((d : ℝ) + 2)) := by linarith
      unfold scaleExp
      rw [one_div, show -(d : ℝ) * (s - 1) / 2 + 1 =
        -(d : ℝ) / 2 * s + ((d : ℝ) + 2) / 2 by ring, add_mul, mul_assoc,
        mul_inv_cancel₀ hs₀.ne', h2]
      field_simp
      ring
    rw [h1]
    field_simp
  have h : scaleExp d s < -1 := by
    by_contra! h'
    have hle := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb₀.le)
      (mul_nonneg (show 0 ≤ scaleExp d s + 1 by linarith) (one_div_nonneg.mpr hs₀.le))
    linarith
  let A := gaussConst d s / (-(scaleExp d s + 1))
  have hA : 0 < A := div_pos (gaussConst_pos d hs₀) (by linarith)
  refine estimate_critical hp hq (c := (p / q)⁻¹) (b := b) (D := A ^ (1 / s))
    (by positivity) (by positivity) (by unfold b; field_simp; ring)
    meas_forcing (fun x y => heat_nonneg _) ?_
  intro t ht
  let δ := t ^ (-b)
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨fun x y => nearHeat δ (x - y),
    (near_meas δ).comp (measurable_fst.sub measurable_snd),
    fun x y => near_nonneg _ _, fun x y => near_le _ _, fun y => (near_column hδ y).le, ?_, ?_⟩
  · intro x
    refine ⟨(near_integrable hδ).comp_sub_left x, ?_⟩
    rw [integral_sub_left_eq_self _ volume x, near_mass d hδ, inv_inv]
    unfold δ b
    rw [← Real.rpow_add ht, show -(p / q - 1) + p / q = 1 by ring, Real.rpow_one]
  · intro g hg hm hunit x
    simp_rw [forcingKernel, sub_near]
    have hf : MemLp (farHeat (d := d) δ) (ENNReal.ofReal s) :=
      (memLp_indicator_iff_restrict (MeasurableSet.univ.prod measurableSet_Ioi)).mpr
        (heat_memLp_far hδ hs₀ (by unfold scaleExp at h; linarith))
    refine (translated_holder hs (far_nonneg δ) hg hf hm hunit x).trans_eq ?_
    rw [far_moment hδ hs₀ h, Real.mul_rpow hA.le (by positivity),
      ← Real.rpow_mul hδ.le, ← Real.rpow_mul ht.le, hscale, Real.rpow_one]

lemma initial_critical {p r : ℝ} (hd : 1 ≤ d) (hp : 0 < p) (hr : 1 < r)
    (he : (d : ℝ) * r⁻¹ = (d + 2 : ℝ) * p⁻¹) :
    Estimate volume volume (initialKernel (d := d)) (ENNReal.ofReal p) (ENNReal.ofReal r) := by
  let s := Real.conjExponent r
  have hs : s.HolderConjugate r := (Real.HolderConjugate.conjExponent hr).symm
  have hs₀ : 0 < s := hs.pos
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
  have hr₀ := zero_lt_one.trans hr
  have hscale : -(p - r) * (scaleExp d s * (1 / s)) = 1 := by
    have hh := hs.inv_add_inv_eq_one
    have h1 : scaleExp d s * (1 / s) = -(d : ℝ) / 2 * r⁻¹ := by
      unfold scaleExp
      rw [one_div, show -(d : ℝ) * (s - 1) / 2 = -(d : ℝ) / 2 * s + (d : ℝ) / 2 by ring,
        add_mul, mul_assoc, mul_inv_cancel₀ hs₀.ne']
      linear_combination (d : ℝ) / 2 * hh
    rw [h1]
    field_simp at he ⊢
    linarith
  have hscale₀ : scaleExp d s ≤ 0 := by
    have := hs.lt
    unfold scaleExp
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by simp) (by linarith)) (by norm_num)
  refine estimate_critical hp hr (c := 1) (b := p - r) (D := gaussConst d s ^ (1 / s))
    zero_lt_one (Real.rpow_nonneg (gaussConst_pos d hs₀).le _) (by ring)
    meas_initial (fun x y => heat_nonneg _) ?_
  intro t ht
  let δ := t ^ (-(p - r))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨fun x y => nearHeat δ (x - (y, 0)),
    (near_meas δ).comp (measurable_fst.sub (measurable_snd.prodMk measurable_const)),
    fun x y => near_nonneg _ _, fun x y => near_le _ _, fun y => (near_column hδ (y, 0)).le, ?_, ?_⟩
  · intro x
    by_cases hx : x.2 ∈ Ioc 0 δ
    · simp only [nearHeat, indicator, mem_prod, mem_univ, Prod.snd_sub, sub_zero, hx, and_self,
        if_true, heat, Prod.fst_sub, inv_one, Real.rpow_one]
      refine ⟨(integrable_K hx.1).comp_sub_left x.1, ?_⟩
      rw [integral_sub_left_eq_self (fun y => K y x.2), integral_K d hx.1, one_mul]
    · simp [nearHeat, indicator, hx, ht.le]
  · intro g hg hm hunit x
    simp_rw [initialKernel, sub_near]
    by_cases hx : δ < x.2
    · have hxt := hδ.trans hx
      simp only [farHeat, indicator, mem_prod, mem_univ, Prod.snd_sub, sub_zero, mem_Ioi, hx,
        and_self, if_true, heat, Prod.fst_sub]
      have hf : MemLp (fun y : Space d => K y x.2) (ENNReal.ofReal s) := by
        have hkm : Measurable (fun y : Space d => K y x.2) := K_meas.comp
          (measurable_id.prodMk measurable_const)
        rw [← integrable_norm_rpow_iff hkm.aestronglyMeasurable
          (ENNReal.ofReal_ne_zero_iff.mpr hs₀) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal hs₀.le]
        simp only [Real.norm_of_nonneg (K_nonneg _ _)]
        exact integrable_K_pow hxt hs₀
      refine (translated_holder hs (fun y => K_nonneg y _) hg hf hm hunit x.1).trans ?_
      have he' := heat_moment d hs₀ hxt
      simp only [heat, Real.norm_of_nonneg (K_nonneg _ _)] at he'
      rw [he']
      refine (Real.rpow_le_rpow (mul_nonneg (gaussConst_pos d hs₀).le (Real.rpow_nonneg hxt.le _))
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ hx.le hscale₀)
          (gaussConst_pos d hs₀).le) (by positivity : 0 ≤ 1 / s)).trans_eq ?_
      rw [Real.mul_rpow (gaussConst_pos d hs₀).le (by positivity), ← Real.rpow_mul hδ.le,
        ← Real.rpow_mul ht.le, hscale, Real.rpow_one]
    · have := gaussConst_pos d hs₀
      simp [farHeat, indicator, hx]
      positivity

section Bounds

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {k : X → Y → ℝ}

private lemma jensen {p : ℝ} (hp : 1 ≤ p) {f g : Y → ℝ} (hf : Measurable f)
    (hf₀ : ∀ y, 0 ≤ f y) (hg : Measurable g) (hg₀ : ∀ y, 0 ≤ g y)
    (hunit : (∫⁻ y, ENNReal.ofReal (g y) ∂ν) = 1) :
    ENNReal.ofReal ((∫ y, f y * g y ∂ν) ^ p) ≤
      ∫⁻ y, ENNReal.ofReal (f y ^ p) * ENNReal.ofReal (g y) ∂ν := by
  let ρ := ν.withDensity (fun y => ENNReal.ofReal (g y))
  have hρ : ρ univ = 1 := by rw [show ρ = _ from rfl, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, hunit]
  have hp₀ := zero_lt_one.trans_le hp
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := ρ)
    (show 1 ≤ ENNReal.ofReal p by exact_mod_cast ENNReal.one_le_ofReal.mpr hp)
    hf.aestronglyMeasurable
  rw [hρ, ENNReal.one_rpow, mul_one, eLpNorm_one_eq_lintegral_enorm,
    lintegral_withDensity_eq_lintegral_mul ν hg.ennreal_ofReal hf.enorm] at h
  have hl : ENNReal.ofReal (∫ y, f y * g y ∂ν) ≤ eLpNorm f (ENNReal.ofReal p) ρ := by
    refine le_trans ?_ h
    rw [← Real.enorm_of_nonneg (integral_nonneg (fun y => mul_nonneg (hf₀ y) (hg₀ y)))]
    refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
    apply lintegral_congr
    intro y
    simp [enorm_mul, Real.enorm_of_nonneg (hg₀ y), mul_comm]
  have hr := ENNReal.rpow_le_rpow hl hp₀.le
  rw [ENNReal.ofReal_rpow_of_nonneg (integral_nonneg (fun y => mul_nonneg (hf₀ y) (hg₀ y)))
    hp₀.le, ← moment_norm hp₀ hf₀, lintegral_withDensity_eq_lintegral_mul ν hg.ennreal_ofReal
      (by fun_prop)] at hr
  simpa only [Pi.mul_apply, mul_comm] using hr

lemma estimate_one [SFinite μ] [SFinite ν] {p : ℝ} (hp : 1 ≤ p)
    (hk : Measurable (Function.uncurry k)) (hk₀ : ∀ x y, 0 ≤ k x y)
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (hcol : ∀ᵐ y ∂ν, (∫⁻ x, ENNReal.ofReal (k x y ^ p) ∂μ) ≤ C) :
    Estimate μ ν k (ENNReal.ofReal p) 1 := by
  rw [← ENNReal.ofReal_one]
  refine estimate_of_moment (zero_lt_one.trans_le hp) zero_lt_one hC hk₀ ?_
  intro g hm hg he
  simp only [Real.rpow_one] at he
  calc
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (k x y ^ p) * ENNReal.ofReal (g y) ∂ν ∂μ :=
      lintegral_mono fun x => jensen hp (hk.comp (measurable_const.prodMk measurable_id))
        (hk₀ x) hm hg he
    _ ≤ ∫⁻ y, C * ENNReal.ofReal (g y) ∂ν := by
      rw [lintegral_lintegral_swap (by
        exact
          ((hk.pow_const p).ennreal_ofReal.mul (hm.ennreal_ofReal.comp measurable_snd)).aemeasurable)]
      apply lintegral_mono_ae
      filter_upwards [hcol] with y hy
      have hy' : Measurable (fun x => k x y) := hk.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_mul_const _ (hy'.pow_const p).ennreal_ofReal]
      exact mul_le_mul_left hy _
    _ = _ := by rw [lintegral_const_mul _ hm.ennreal_ofReal, he, mul_one]

variable {p p' q q' : ℝ≥0∞}

lemma Estimate.restrict (h : Estimate μ ν k p q) (S : Set X) {R : Set Y}
    (hR : MeasurableSet R) : Estimate (μ.restrict S) (ν.restrict R) k p q := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun g hg hm => ?_⟩
  have he : potential (ν.restrict R) k g = potential ν k (R.indicator g) := by
    funext x
    rw [potential, potential, ← integral_indicator hR]
    congr 1
    funext y
    by_cases hy : y ∈ R <;> simp [hy]
  rw [he, ← eLpNorm_indicator_eq_eLpNorm_restrict hR]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (h _ (fun y => indicator_nonneg (fun _ _ => hg _) y)
      ((memLp_indicator_iff_restrict hR).mpr hm))

private lemma factor_ne_top [IsFiniteMeasure μ] (hp : 0 < p) (hpp : p ≤ p') :
    μ univ ^ (1 / p.toReal - 1 / p'.toReal) ≠ ⊤ := by
  apply ENNReal.rpow_ne_top_of_nonneg _ (measure_ne_top μ _)
  rw [one_div, one_div, ← ENNReal.toReal_inv, ← ENNReal.toReal_inv]
  exact sub_nonneg.mpr (ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hp.ne')
    (ENNReal.inv_le_inv.mpr hpp))

lemma Estimate.weaken [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Estimate μ ν k p' q')
    (hk : Measurable (Function.uncurry k))
    (hp : 0 < p) (hpp : p ≤ p') (hq : 0 < q') (hqq : q' ≤ q) :
    Estimate μ ν k p q := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C * _ * _, ENNReal.mul_ne_top (ENNReal.mul_ne_top hC
    (factor_ne_top (μ := ν) hq hqq)) (factor_ne_top (μ := μ) hp hpp), ?_⟩
  intro g hg hm
  have hu : AEStronglyMeasurable (potential ν k g) μ := by
    rw [potential_congr hm.1.ae_eq_mk]
    exact (potential_meas ν hk hm.1.measurable_mk).aestronglyMeasurable
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpp hu).trans ?_
  refine (mul_le_mul_left ((h g hg (hm.mono_exponent hqq)).trans (mul_le_mul_right
    (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqq hm.1) C)) _).trans_eq ?_
  ring

lemma estimate_top {s C : ℝ≥0∞} [s.HolderTriple q 1] (hC : C ≠ ⊤)
    (h : ∀ᵐ x ∂μ, AEStronglyMeasurable (k x) ν ∧ eLpNorm (k x) s ν ≤ C) :
    Estimate μ ν k ⊤ q := by
  refine ⟨C, hC, fun g _ hm => eLpNormEssSup_le_of_ae_enorm_bound ?_⟩
  filter_upwards [h] with x hx
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← eLpNorm_one_eq_lintegral_enorm]
  have hl := eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := s) (q := q) (r := 1)
    hx.1 hm.1 (· * ·) 1 (.of_forall fun y => by simp [nnnorm_mul])
  rw [ENNReal.coe_one, one_mul] at hl
  exact hl.trans (mul_le_mul_left hx.2 _)

end Bounds

variable {Ω : Opens (Space d)} {T : ℝ}

private abbrev Qμ (Ω : Opens (Space d)) (T : ℝ) :=
  volume.restrict (cylinder Ω T : Set (Space d × ℝ))
private abbrev Ωμ (Ω : Opens (Space d)) := volume.restrict (Ω : Set (Space d))

private lemma column_power {p : ℝ} (hp : 0 < p)
    (Ω : Opens (Space d)) (y : Space d × ℝ) (hy : 0 ≤ y.2) :
    (∫⁻ x, ENNReal.ofReal (heat (x - y) ^ p) ∂(Qμ Ω T)) ≤
      eLpNorm (nearHeat (d := d) T) (ENNReal.ofReal p) ^ p := by
  rw [← moment_norm hp (near_nonneg T), ← lintegral_sub_right_eq_self
    (fun z => ENNReal.ofReal (nearHeat T z ^ p)) y]
  refine le_trans ?_ (lintegral_mono' (μ := Qμ Ω T) Measure.restrict_le_self le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (cylinder Ω T).isOpen.measurableSet] with x hx
  have ht : x.2 < T := hx.2.2
  by_cases hxy : 0 < x.2 - y.2
  · have hm : x - y ∈ univ ×ˢ Ioc (0 : ℝ) T :=
      ⟨mem_univ _, hxy, show x.2 - y.2 ≤ T by linarith⟩
    rw [nearHeat, indicator_of_mem hm]
  · simp [nearHeat, heat, K, indicator, hxy, show x.2 - y.2 ∉ Ioc (0 : ℝ) T from fun h => hxy h.1]

lemma forcing_one (Ω : Opens (Space d)) {p : ℝ} (hT : 0 < T) (hp : 1 ≤ p)
    (h : (d : ℝ) * (p - 1) < 2) :
    Estimate (Qμ Ω T) (Qμ Ω T) forcingKernel (ENNReal.ofReal p) 1 := by
  have h₀ := zero_lt_one.trans_le hp
  refine estimate_one hp meas_forcing (fun x y => heat_nonneg _)
    (ENNReal.rpow_ne_top_of_nonneg h₀.le (near_memLp hT h₀ h).eLpNorm_ne_top) ?_
  filter_upwards [ae_restrict_mem (cylinder Ω T).isOpen.measurableSet] with y hy
  exact column_power (T := T) h₀ Ω y (le_of_lt hy.2.1)

lemma initial_one (Ω : Opens (Space d)) {p : ℝ} (hT : 0 < T) (hp : 1 ≤ p)
    (h : (d : ℝ) * (p - 1) < 2) :
    Estimate (Qμ Ω T) (Ωμ Ω) initialKernel (ENNReal.ofReal p) 1 := by
  have h₀ := zero_lt_one.trans_le hp
  exact estimate_one hp meas_initial (fun x y => heat_nonneg _)
    (ENNReal.rpow_ne_top_of_nonneg h₀.le (near_memLp hT h₀ h).eLpNorm_ne_top)
    (.of_forall fun y => column_power (T := T) h₀ Ω (y, 0) le_rfl)

lemma initial_top (Ω : Opens (Space d)) (T : ℝ) :
    Estimate (Qμ Ω T) (Ωμ Ω) initialKernel ⊤ ⊤ := by
  refine estimate_top (s := 1) ENNReal.one_ne_top ?_
  filter_upwards [ae_restrict_mem (cylinder Ω T).isOpen.measurableSet] with x hx
  have ht : 0 < x.2 := hx.2.1
  have he : initialKernel x = fun y => K (x.1 - y) x.2 := by
    funext y
    simp [initialKernel, heat]
  rw [he]
  have hi := (integrable_K ht).comp_sub_left x.1
  refine ⟨hi.aestronglyMeasurable.restrict,
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm]
  simp_rw [Real.enorm_of_nonneg (K_nonneg _ _)]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun y => K_nonneg _ _),
    integral_sub_left_eq_self (fun y => K y x.2), integral_K d ht, ENNReal.ofReal_one]

lemma forcing_top (Ω : Opens (Space d)) (hT : 0 < T) {q : ℝ≥0∞}
    {s : ℝ} (hs : 0 < s) (h : (d : ℝ) * (s - 1) < 2)
    [ENNReal.HolderTriple (ENNReal.ofReal s) q 1] :
    Estimate (Qμ Ω T) (Qμ Ω T) forcingKernel ⊤ q := by
  have hm := near_memLp hT hs h
  refine estimate_top (s := ENNReal.ofReal s) hm.eLpNorm_ne_top ?_
  filter_upwards [ae_restrict_mem (cylinder Ω T).isOpen.measurableSet] with x hx
  have he : forcingKernel x =ᵐ[Qμ Ω T] nearHeat T ∘ (fun y => x - y) := by
    filter_upwards [ae_restrict_mem (cylinder Ω T).isOpen.measurableSet] with y hy
    have ht : x.2 < T := hx.2.2
    have hu : 0 < y.2 := hy.2.1
    rw [Function.comp_apply, forcingKernel, ← sub_eq_zero, sub_near]
    exact indicator_of_notMem (show x - y ∉ univ ×ˢ Ioi T from
      fun hz => (not_lt.mpr (show x.2 - y.2 ≤ T by linarith)) hz.2) _
  refine ⟨((meas_forcing.comp (measurable_const.prodMk measurable_id)) :
    Measurable (forcingKernel x)).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_congr_ae he]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq
    (eLpNorm_comp_measurePreserving hm.1 (Measure.measurePreserving_sub_left volume x))

private lemma choose_critical {p q : ℝ≥0∞} (hp : 0 < p) (hpt : p ≠ ⊤)
    (hq : 1 < q) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hb' : b < 1)
    (h : (q⁻¹).toReal ≤ a * (p⁻¹).toReal + b) :
    ∃ P R : ℝ, 0 < P ∧ 1 < R ∧ p ≤ ENNReal.ofReal P ∧ ENNReal.ofReal R ≤ q ∧
      R⁻¹ = a * P⁻¹ + b := by
  have hp' := ENNReal.inv_ne_top.mpr hp.ne'
  have hq' := ENNReal.inv_ne_top.mpr (zero_lt_one.trans hq).ne'
  have h₀ := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hpt) hp'
  have h₁ : (q⁻¹).toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hq' ENNReal.one_ne_top).mpr (ENNReal.inv_lt_one.mpr hq)
  obtain ⟨z, hz, hz'⟩ := exists_between (show b < min (a * (p⁻¹).toReal + b) 1 from
    lt_min (lt_add_of_pos_left _ (mul_pos ha h₀)) hb')
  let y := max (q⁻¹).toReal z
  have hby : b < y := hz.trans_le (le_max_right _ _)
  have hy : 0 < y := hb.trans_lt hby
  have hy' : y < 1 := max_lt h₁ (lt_min_iff.mp hz').2
  have hy₂ : y ≤ a * (p⁻¹).toReal + b := max_le h (lt_min_iff.mp hz').1.le
  let x := (y - b) / a
  have hx : 0 < x := div_pos (sub_pos.mpr hby) ha
  refine ⟨x⁻¹, y⁻¹, by positivity, (one_lt_inv₀ hy).mpr hy', ?_, ?_, ?_⟩
  · rw [ENNReal.ofReal_inv_of_pos hx, ← ENNReal.inv_le_inv, inv_inv,
      ← ENNReal.ofReal_toReal hp']
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ ha).mpr (by linarith))
  · rw [ENNReal.ofReal_inv_of_pos hy, ← ENNReal.inv_le_inv, inv_inv,
      ← ENNReal.ofReal_toReal hq']
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  · rw [inv_inv, inv_inv]
    unfold x
    field_simp
    ring

private lemma finite_Q (hΩ : Bornology.IsBounded (Ω : Set (Space d))) (T : ℝ) :
    IsFiniteMeasure (Qμ Ω T) :=
  isFiniteMeasure_restrict.mpr (hΩ.prod (Metric.isBounded_Ioo 0 T)).measure_lt_top.ne

variable {p q r : ℝ≥0∞}

lemma estimate_initial (hd : 1 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (hT : 0 < T) (had : Admissible d p q r) :
    Estimate (Qμ Ω T) (Ωμ Ω) initialKernel p r := by
  have := finite_Q hΩ T
  have : IsFiniteMeasure (Ωμ Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨hp, _, hr, _, h⟩ := had
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp₀ := zero_lt_one.trans_le hp
  have hr₀ := zero_lt_one.trans_le hr
  have hp' := ENNReal.inv_ne_top.mpr hp₀.ne'
  have hr' := ENNReal.inv_ne_top.mpr hr₀.ne'
  have hl := h.elim LT.lt.le (fun he => he.1.le)
  by_cases hpt : p = ⊤
  · rw [hpt, ENNReal.inv_top, mul_zero, nonpos_iff_eq_zero, mul_eq_zero,
      ENNReal.inv_eq_zero] at hl
    have hrT := hl.resolve_left (by positivity)
    rw [hpt, hrT]
    exact initial_top Ω T
  rcases hr.eq_or_lt with hr|hr
  · subst r
    have hl' := h.resolve_right (by simp)
    rw [inv_one, mul_one] at hl'
    have hR := (ENNReal.toReal_lt_toReal (by finiteness)
      (ENNReal.mul_ne_top (by finiteness) hp')).mpr hl'
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat, ← div_eq_mul_inv] at hR
    have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
    have hP' := (lt_div_iff₀ (zero_lt_one.trans_le hP)).mp hR
    simpa [ENNReal.ofReal_toReal hpt] using initial_one Ω hT hP (by linarith)
  have hR := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness) hp') hl
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at hR
  obtain ⟨P, R, hP, hR', hpp, hrr, he⟩ := choose_critical hp₀ hpt hr
    (a := ((d : ℝ) + 2) / d) (by positivity) le_rfl zero_lt_one (by
      rw [add_zero, div_mul_eq_mul_div, le_div_iff₀ hd₀]; linarith)
  have he' : (d : ℝ) * R⁻¹ = (d + 2 : ℝ) * P⁻¹ := by rw [he, add_zero]; field_simp
  exact ((initial_critical hd hP hR' he').restrict _ Ω.isOpen.measurableSet).weaken
    meas_initial hp₀ hpp (by positivity) hrr

lemma estimate_forcing (hd : 1 ≤ d) (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (hT : 0 < T) (had : Admissible d p q r) :
    Estimate (Qμ Ω T) (Qμ Ω T) forcingKernel p q := by
  have := finite_Q hΩ T
  obtain ⟨hp, hq, _, h, _⟩ := had
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd
  have hp₀ := zero_lt_one.trans_le hp
  have hq₀ := zero_lt_one.trans_le hq
  have hp' := ENNReal.inv_ne_top.mpr hp₀.ne'
  have hq' := ENNReal.inv_ne_top.mpr hq₀.ne'
  have hb : 2 / ((d : ℝ) + 2) < 1 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have hb' : (2 / (d + 2 : ℝ≥0∞)) ≠ ⊤ := ENNReal.div_ne_top (by finiteness) (by positivity)
  have he : (2 / (d + 2 : ℝ≥0∞)).toReal = 2 / ((d : ℝ) + 2) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  by_cases hpt : p = ⊤
  · subst p
    have hl := h.resolve_right (by simp)
    rw [ENNReal.inv_top, zero_add] at hl
    have hr := (ENNReal.toReal_lt_toReal hq' hb').mpr hl
    rw [he] at hr
    let x := 1 - (q⁻¹).toReal
    have hx : 0 < x := by unfold x; linarith
    have : ENNReal.HolderTriple (ENNReal.ofReal x⁻¹) q 1 := by
      constructor
      rw [ENNReal.ofReal_inv_of_pos hx, inv_inv, inv_one, ← ENNReal.ofReal_toReal hq',
        ← ENNReal.ofReal_add hx.le ENNReal.toReal_nonneg]
      simp [x]
    apply forcing_top Ω hT (inv_pos.mpr hx)
    rw [lt_div_iff₀ (by positivity)] at hr
    rw [mul_sub, mul_one, ← div_eq_mul_inv, sub_lt_iff_lt_add, div_lt_iff₀ hx]
    unfold x
    nlinarith
  rcases hq.eq_or_lt with hq|hq
  · subst q
    have hl := h.resolve_right (by simp)
    have hr := (ENNReal.toReal_lt_toReal (by simp) (ENNReal.add_ne_top.mpr ⟨hp', hb'⟩)).mpr hl
    rw [inv_one, ENNReal.toReal_one, ENNReal.toReal_add hp' hb', he, ENNReal.toReal_inv] at hr
    have hP : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
    have hP₀ := zero_lt_one.trans_le hP
    field_simp at hr
    simpa [ENNReal.ofReal_toReal hpt] using forcing_one Ω hT hP (by linarith)
  have hl := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hp', hb'⟩)
    (h.elim LT.lt.le (fun he => he.1.le))
  rw [ENNReal.toReal_add hp' hb', he] at hl
  obtain ⟨P, R, hP, hR, hpp, hrr, he'⟩ := choose_critical hp₀ hpt hq zero_lt_one
    (by positivity) hb (by simpa using hl)
  rw [one_mul] at he'
  exact ((forcing_critical hP hR he').restrict _ (cylinder Ω T).isOpen.measurableSet).weaken
    meas_forcing hp₀ hpp (by positivity) hrr

/-- The free potentials are integrated over the supports of the zero-extended data.
The kernel vanishes at nonpositive time differences. -/
def Domination : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {Ω : Opens (Space d)}, IsConnected (Ω : Set (Space d)) →
    Bornology.IsBounded (Ω : Set (Space d)) → ∀ {T : ℝ}, 0 < T →
    ∀ {u f : Space d × ℝ → ℝ} {u₀ : Space d → ℝ}, IsWeakSolution Ω T u f u₀ →
    ∀ᵐ z ∂(Qμ Ω T), |u z| ≤
      potential (Ωμ Ω) initialKernel (fun x => ‖u₀ x‖) z +
      potential (Qμ Ω T) forcingKernel (fun y => ‖f y‖) z

lemma estimate_of_domination (hdom : Domination) : type_of% @OMA.S_mo_418304.main := by
  intro d hd Ω hc hΩ T hT p q r had
  obtain ⟨A, hA, ha⟩ := estimate_initial hd hΩ hT had
  obtain ⟨B, hB, hb⟩ := estimate_forcing hd hΩ hT had
  let C := A + B + 1
  have hC : C ≠ ⊤ := by unfold C; finiteness
  refine ⟨C.toNNReal, ENNReal.toNNReal_pos (by unfold C; positivity) hC, ?_⟩
  intro u f u₀ hw hf hu
  let I := potential (Ωμ Ω) initialKernel (fun x => ‖u₀ x‖)
  let F := potential (Qμ Ω T) forcingKernel (fun y => ‖f y‖)
  have hi : AEStronglyMeasurable I (Qμ Ω T) := by
    unfold I
    rw [potential_congr hu.norm.1.ae_eq_mk]
    exact (potential_meas _ meas_initial hu.norm.1.measurable_mk).aestronglyMeasurable
  have hj : AEStronglyMeasurable F (Qμ Ω T) := by
    unfold F
    rw [potential_congr hf.norm.1.ae_eq_mk]
    exact (potential_meas _ meas_forcing hf.norm.1.measurable_mk).aestronglyMeasurable
  have hia := ha _ (fun x => norm_nonneg _) hu.norm
  have hfb := hb _ (fun y => norm_nonneg _) hf.norm
  rw [eLpNorm_norm] at hia hfb
  have hAC : A ≤ C := le_trans (le_self_add) le_self_add
  have hBC : B ≤ C := le_trans (le_add_self) le_self_add
  refine le_trans (eLpNorm_mono_ae_real (g := I + F) (hdom hd hc hΩ hT hw)) ?_
  refine (eLpNorm_add_le hi hj had.1).trans ((add_le_add hia hfb).trans ?_)
  rw [ENNReal.coe_toNNReal hC, mul_add, add_comm]
  gcongr

section Entropy

private def rad (e x : ℝ) := √(x ^ 2 + e ^ 2)
private def entropy (e x : ℝ) := rad e x - e
private def signE (e x : ℝ) := x / rad e x
private def slopeE (e x : ℝ) := e ^ 2 / rad e x ^ 3

variable {e : ℝ}

private lemma rad_pos (he : 0 < e) (x : ℝ) : 0 < rad e x := by unfold rad; positivity

private lemma rad_sq (e x : ℝ) : rad e x ^ 2 = x ^ 2 + e ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma entropy_smooth (he : 0 < e) : ContDiff ℝ ∞ (entropy e) :=
  ((contDiff_id.pow 2 |>.add (contDiff_const (c := e ^ 2))).sqrt
    (fun x => by dsimp; positivity)).sub contDiff_const

private lemma sign_smooth (he : 0 < e) : ContDiff ℝ ∞ (signE e) :=
  contDiff_id.div ((contDiff_id.pow 2 |>.add (contDiff_const (c := e ^ 2))).sqrt
    (fun x => by dsimp; positivity)) (fun x => (rad_pos he x).ne')

private lemma rad_deriv (he : 0 < e) (x : ℝ) : HasDerivAt (rad e) (signE e x) x := by
  convert (((hasDerivAt_id' x).pow 2).add_const (e ^ 2)).sqrt (by dsimp; positivity) using 1
  · rfl
  unfold signE rad
  simp
  ring

private lemma sign_deriv (he : 0 < e) (x : ℝ) : HasDerivAt (signE e) (slopeE e x) x := by
  refine ((hasDerivAt_id' x).div (rad_deriv he x) (rad_pos he x).ne').congr_deriv ?_
  have := rad_pos he x
  unfold slopeE signE
  field_simp
  nlinarith [rad_sq e x]

private lemma sign_le (he : 0 < e) (x : ℝ) : |signE e x| ≤ 1 := by
  rw [signE, abs_div, abs_of_pos (rad_pos he x), div_le_iff₀ (rad_pos he x), one_mul]
  exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private lemma slope_bounds (he : 0 < e) (x : ℝ) :
    0 ≤ slopeE e x ∧ slopeE e x ≤ e⁻¹ := by
  have hr := rad_pos he x
  have h : e ≤ rad e x := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  unfold slopeE
  refine ⟨by positivity, ?_⟩
  field_simp
  gcongr

private lemma entropy_bounds (he : 0 < e) (x : ℝ) :
    |x| - e ≤ entropy e x ∧ 0 ≤ entropy e x ∧ entropy e x ≤ |x| := by
  unfold entropy rad
  exact ⟨sub_le_sub (Real.abs_le_sqrt (by nlinarith)) le_rfl,
    sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by nlinarith)),
    sub_le_iff_le_add.mpr (Real.sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith [sq_abs x, mul_nonneg (abs_nonneg x) he.le]⟩)⟩

private lemma entropy_tangent (he : 0 < e) (x y : ℝ) :
    (x - y) * signE e y ≤ entropy e x - entropy e y := by
  have hr := rad_pos he y
  have hx := rad_pos he x
  have h : x * y + e ^ 2 ≤ rad e x * rad e y := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, rad_sq, rad_sq]
    nlinarith [sq_nonneg (e * (x - y))]
  rw [signE, ← mul_div_assoc, div_le_iff₀ hr]
  unfold entropy
  nlinarith [rad_sq e y]

private lemma entropy_lip (he : 0 < e) (x y : ℝ) :
    |entropy e x - entropy e y| ≤ |x - y| := by
  have hle (a b : ℝ) : entropy e a - entropy e b ≤ |a - b| := by
    have h := mul_le_of_le_one_right (abs_nonneg (b - a)) (sign_le he a)
    rw [← abs_mul, abs_sub_comm b a] at h
    linarith [(neg_le_abs _).trans h, entropy_tangent he b a]
  exact abs_sub_le_iff.mpr ⟨hle _ _, by rw [abs_sub_comm]; exact hle _ _⟩

end Entropy

section Calculus

private abbrev Z (d : ℕ) := Space d × ℝ
private abbrev smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) := ContDiff ℝ ∞ f

variable {φ χ : Z d → ℝ} {e : ℝ}

private lemma dx_apply (hφ : smooth φ) (z : Z d) (v : Space d) :
    inner ℝ (dx φ z) v = fderiv ℝ φ z (v, 0) := by
  rw [dx, gradient, InnerProductSpace.toDual_symm_apply]
  have h := (hφ.differentiable (by simp) z).hasFDerivAt.comp z.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) z.1 z.2)
  exact congrArg (fun L : Space d →L[ℝ] ℝ => L v) h.fderiv

private lemma dx_cont (hφ : smooth φ) : Continuous (dx φ) := by
  have he : dx φ = fun z => (InnerProductSpace.toDual ℝ (Space d)).symm
      ((fderiv ℝ φ z).comp (ContinuousLinearMap.inl ℝ (Space d) ℝ)) := by
    funext z
    apply ext_inner_right ℝ
    intro v
    rw [dx_apply hφ, InnerProductSpace.toDual_symm_apply]
    rfl
  rw [he]
  exact (InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp
    ((hφ.continuous_fderiv (by simp)).clm_comp continuous_const)

private lemma dt_eq (hφ : smooth φ) (z : Z d) :
    dt φ z = fderiv ℝ φ z (0, 1) :=
  ((hφ.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2
    ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id' z.2))).deriv

private lemma dt_cont (hφ : smooth φ) : Continuous (dt φ) := by
  simp_rw [funext (dt_eq hφ)]
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

private lemma dx_vanish (hφ : smooth φ) {z : Z d} (hz : z ∉ tsupport φ) : dx φ z = 0 := by
  apply ext_inner_right ℝ
  intro v
  rw [dx_apply hφ, image_eq_zero_of_notMem_tsupport
    (show z ∉ tsupport (fderiv ℝ φ) from fun h => hz (tsupport_fderiv_subset ℝ h))]
  simp

private def psi (χ φ : Z d → ℝ) (e : ℝ) (z : Z d) := χ z * signE e (φ z)

private lemma psi_smooth (hχ : smooth χ) (hφ : smooth φ) (he : 0 < e) :
    smooth (psi χ φ e) := hχ.mul ((sign_smooth he).comp hφ)

private lemma psi_support (χ φ : Z d → ℝ) (e : ℝ) :
    tsupport (psi χ φ e) ⊆ tsupport φ := by
  apply closure_mono
  intro x hx
  contrapose! hx
  simp_all [Function.mem_support, psi, signE]

private lemma dx_psi (hχ : smooth χ) (hφ : smooth φ) (he : 0 < e) (z : Z d) :
    dx (psi χ φ e) z = signE e (φ z) • dx χ z + (χ z * slopeE e (φ z)) • dx φ z := by
  apply ext_inner_right ℝ
  intro v
  rw [dx_apply (psi_smooth hχ hφ he), inner_add_left, real_inner_smul_left, real_inner_smul_left,
    dx_apply hχ, dx_apply hφ]
  have h := (hχ.differentiable (by simp) z).hasFDerivAt.mul
    ((sign_deriv he (φ z)).comp_hasFDerivAt z (hφ.differentiable (by simp) z).hasFDerivAt)
  rw [show fderiv ℝ (psi χ φ e) z = _ from h.fderiv]
  simp
  ring

private abbrev basisV (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ

private def partialX (v : Space d) (φ : Z d → ℝ) (z : Z d) :=
  fderiv ℝ φ z (v, 0)

private def lap (φ : Z d → ℝ) (z : Z d) :=
  ∑ i, partialX (basisV d i) (partialX (basisV d i) φ) z

private lemma partial_smooth (hφ : smooth φ) (v : Space d) : smooth (partialX v φ) :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma lap_cont (hφ : smooth φ) : Continuous (lap φ) :=
  continuous_finsetSum _ fun i _ =>
    (partial_smooth (partial_smooth hφ (basisV d i)) (basisV d i)).continuous

private lemma spatial_parts (hχ : smooth χ) (hφ : smooth φ) (hc : HasCompactSupport φ) :
    (∫ z, inner ℝ (dx φ z) (dx χ z)) = -∫ z, φ z * lap χ z := by
  let v := basisV d
  let a (i : Fin d) (z : Z d) := partialX (v i) φ z * partialX (v i) χ z
  let b (i : Fin d) (z : Z d) := φ z * partialX (v i) (partialX (v i) χ) z
  have ha (i : Fin d) : Integrable (a i) := by
    have hc' : HasCompactSupport (partialX (v i) φ) :=
      (hc.fderiv ℝ).comp_left (g := fun L : Z d →L[ℝ] ℝ => L (v i, 0)) rfl
    exact ((partial_smooth hφ _).continuous.mul
      (partial_smooth hχ _).continuous).integrable_of_hasCompactSupport hc'.mul_right
  have hb (i : Fin d) : Integrable (b i) :=
    (hφ.continuous.mul (partial_smooth (partial_smooth hχ _) _).continuous
      ).integrable_of_hasCompactSupport hc.mul_right
  have h (i : Fin d) : (∫ z, a i z) = -∫ z, b i z := by
    have : Measure.IsAddHaarMeasure (volume : Measure (Z d)) := by
      rw [Measure.volume_eq_prod]; infer_instance
    have h' := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := φ) (g := partialX (v i) χ) (v := (v i, 0)) (ha i) (hb i)
      ((hφ.continuous.mul (partial_smooth hχ _).continuous).integrable_of_hasCompactSupport
        hc.mul_right)
      (fun z _ => hφ.differentiable (by simp) z)
      (fun z _ => (partial_smooth hχ _).differentiable (by simp) z)
    exact (neg_eq_iff_eq_neg.mp h'.symm)
  have hleft (z : Z d) : inner ℝ (dx φ z) (dx χ z) = ∑ i, a i z := by
    rw [← v.sum_inner_mul_inner]
    exact Finset.sum_congr rfl fun i _ => by
      rw [real_inner_comm (dx χ z), dx_apply hφ, dx_apply hχ]; rfl
  have hright (z : Z d) : φ z * lap χ z = ∑ i, b i z := by
    rw [lap, Finset.mul_sum]
  simp_rw [hleft, hright]
  rw [integral_finsetSum _ (fun i _ => ha i), integral_finsetSum _ (fun i _ => hb i)]
  simp_rw [h, Finset.sum_neg_distrib]

private lemma spatial_entropy (hχ : smooth χ) (hφ : smooth φ)
    (hc : HasCompactSupport φ) (he : 0 < e) :
    (∫ z, signE e (φ z) * inner ℝ (dx φ z) (dx χ z)) =
      -∫ z, entropy e (φ z) * lap χ z := by
  have hzero : entropy e 0 = 0 := by simp [entropy, rad, Real.sqrt_sq he.le]
  have hcomp : smooth (entropy e ∘ φ) := (entropy_smooth he).comp hφ
  have h := spatial_parts hχ hcomp (hc.comp_left hzero)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_)) h
  dsimp only
  rw [dx_apply hcomp, dx_apply hφ]
  have hder := ((rad_deriv he (φ z)).sub_const e).comp_hasFDerivAt z
    (hφ.differentiable (by simp) z).hasFDerivAt
  rw [show fderiv ℝ (entropy e ∘ φ) z = _ from hder.fderiv]
  rfl

private def shift (r : ℝ) (z : Z d) : Z d := z + (0,r)

private lemma shift_deriv (hφ : smooth φ) (z : Z d) (r : ℝ) :
    HasDerivAt (fun s => φ (shift s z)) (dt φ (shift r z)) r := by
  rw [dt_eq hφ]
  exact (hφ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
    (((hasDerivAt_const r (0 : Space d)).prodMk (hasDerivAt_id' r)).const_add z)

private lemma shifted_test (φ : 𝓓(cylinder Ω T, ℝ)) {r : ℝ} (hr : 0 ≤ r) :
    ∃ ψ : 𝓓(beforeFinalTime Ω T, ℝ), (ψ : Z d → ℝ) = φ ∘ shift r ∧
      dx ψ = dx φ ∘ shift r ∧ dt ψ = dt φ ∘ shift r := by
  have h : smooth (φ ∘ shift r) := φ.contDiff.comp (contDiff_id.add contDiff_const)
  have hc : HasCompactSupport (φ ∘ shift r) :=
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (0,r))
  have hs : tsupport (φ ∘ shift r) ⊆ beforeFinalTime Ω T := by
    change tsupport (φ ∘ Homeomorph.addRight (0,r)) ⊆ _
    rw [tsupport_comp_eq_preimage]
    intro z hz
    have hz' : shift r z ∈ cylinder Ω T := φ.tsupport_subset hz
    have h' : z.2 + r < T := hz'.2.2
    exact ⟨by simpa [shift] using hz'.1, show z.2 < T by linarith⟩
  refine ⟨⟨_, h, hc, hs⟩, rfl, ?_, ?_⟩
  · funext z
    simp [dx, shift, Function.comp_def]
  · funext z
    change dt (φ ∘ shift r) z = dt φ (shift r z)
    rw [dt_eq h, dt_eq φ.contDiff]
    have h' : HasFDerivAt (shift r) (ContinuousLinearMap.id ℝ (Z d)) z :=
      (hasFDerivAt_id (𝕜 := ℝ) z).add_const _
    rw [((φ.contDiff.differentiable (by simp) _).hasFDerivAt.comp z h').fderiv]
    rfl

/-- Select a time translate at which the weak time derivative pairing equals
the forward difference quotient. The translate may be nonzero at time zero. -/
private lemma time_mvt {u : Z d → ℝ} (hu : Integrable u (Qμ Ω T))
    (φ : 𝓓(cylinder Ω T, ℝ)) {h : ℝ} (hh : 0 < h) :
    ∃ r ∈ Ioo 0 h, (∫ z, u z * dt φ (shift r z) ∂Qμ Ω T) =
      ((∫ z, u z * φ (shift h z) ∂Qμ Ω T) - ∫ z, u z * φ z ∂Qμ Ω T) / h := by
  obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hdt : HasCompactSupport (dt φ) := by
    rw [funext (dt_eq φ.contDiff)]
    exact (φ.hasCompactSupport.fderiv ℝ).comp_left (g := fun L : Z d →L[ℝ] ℝ => L (0,1)) rfl
  obtain ⟨D, hD⟩ := (dt_cont φ.contDiff).bounded_above_of_compact_support hdt
  let F (r : ℝ) := ∫ z, u z * φ (shift r z) ∂Qμ Ω T
  let F' (r : ℝ) := ∫ z, u z * dt φ (shift r z) ∂Qμ Ω T
  have hd (r : ℝ) : HasDerivAt F (F' r) r := by
    have hi (r : ℝ) := hu.mul_bdd (φ.continuous.comp
      (show Continuous (shift (d := d) r) from continuous_id.add continuous_const)
      ).aestronglyMeasurable (Eventually.of_forall fun z => hC (shift r z))
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun r z => u z * φ (shift r z)) (F' := fun r z => u z * dt φ (shift r z))
      univ_mem (.of_forall fun s => (hi s).1) (hi r)
      (hu.1.mul
        ((dt_cont φ.contDiff).comp (continuous_id.add continuous_const)).aestronglyMeasurable)
      ?_ (hu.norm.mul_const D) ?_).2
    · exact .of_forall fun z s _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _)
    · exact .of_forall fun z s _ => (shift_deriv φ.contDiff z s).const_mul _
  obtain ⟨r, hr, h'⟩ := exists_hasDerivAt_eq_slope F F' hh
    (continuous_iff_continuousAt.mpr fun s => (hd s).continuousAt).continuousOn (fun s _ => hd s)
  refine ⟨r, hr, ?_⟩
  simpa [F, F', shift, show ((0 : Space d), (0 : ℝ)) = (0 : Z d) from rfl] using h'

end Calculus

section Comparison

variable {χ : Z d → ℝ} {e : ℝ} {u : Z d → ℝ}

private lemma mult_int {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {s : Set E} {f g : E → ℝ}
    (hs : Bornology.IsBounded s) (hf : Integrable f (μ.restrict s)) (hg : Continuous g) :
    Integrable (fun x => f x * g x) (μ.restrict s) := by
  obtain ⟨C, hC⟩ := hs.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  refine hf.mul_bdd hg.aestronglyMeasurable (c := C) ?_
  exact ae_mono (Measure.restrict_mono subset_closure (le_refl μ))
    ((ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx => hC x hx)

private lemma bounded_Q (hΩ : Bornology.IsBounded (Ω : Set (Space d))) (T : ℝ) :
    Bornology.IsBounded (cylinder Ω T : Set (Z d)) := hΩ.prod (Metric.isBounded_Ioo 0 T)

private lemma entropy_int (he : 0 < e) (hu : Integrable u (Qμ Ω T)) :
    Integrable (fun z => entropy e (u z)) (Qμ Ω T) :=
  hu.abs.mono_nonneg ((entropy_smooth he).continuous.comp_aestronglyMeasurable hu.1)
    (.of_forall fun _ => (entropy_bounds he _).2.1)
    (.of_forall fun _ => (entropy_bounds he _).2.2)

/-- The nonnegative convex conjugate term `J` is supported in the cylinder.
Its integral can only decrease when the test is translated back in time. -/
private lemma time_estimate (hΩ : Bornology.IsBounded (Ω : Set (Space d))) (he : 0 < e)
    (hu : Integrable u (Qμ Ω T)) (hχ : smooth χ) (hpos : ∀ z, 0 ≤ χ z)
    {C : ℝ} (hC : ∀ z ∈ cylinder Ω T, χ z ≤ C)
    (φ : 𝓓(cylinder Ω T, ℝ)) (h : ℝ) :
    (∫ z, u z * psi χ φ e (shift h z) ∂Qμ Ω T) - (∫ z, u z * psi χ φ e z ∂Qμ Ω T) ≤
    ((∫ z, entropy e (u z) * χ (shift h z) ∂Qμ Ω T) -
      ∫ z, entropy e (u z) * χ z ∂Qμ Ω T) +
      (∫ z, |u z - φ z| ∂Qμ Ω T) * (2 * C) := by
  let J (z : Z d) := (φ z * signE e (φ z) - entropy e (φ z)) * χ z
  have h0 : entropy e 0 = 0 := by simp [entropy, rad, Real.sqrt_sq he.le]
  have hJ (z : Z d) : 0 ≤ J z := by
    refine mul_nonneg ?_ (hpos z)
    linarith [entropy_tangent he 0 (φ z)]
  have hs : Function.support J ⊆ tsupport φ := by
    intro z hz
    by_contra hn
    exact hz (by simp [J, image_eq_zero_of_notMem_tsupport hn, h0])
  have hj : Integrable J := by
    have hc : Continuous J := ((φ.continuous.mul ((sign_smooth he).continuous.comp φ.continuous)
      ).sub ((entropy_smooth he).continuous.comp φ.continuous)).mul hχ.continuous
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport hs)
  have hjh : Integrable (fun z => J (shift h z)) :=
    by simpa only [shift, sub_neg_eq_add] using hj.comp_sub_right (-(0,h))
  have hjle : (∫ z, J (shift h z) ∂Qμ Ω T) ≤ ∫ z, J z ∂Qμ Ω T := by
    refine (integral_mono_measure Measure.restrict_le_self
      (.of_forall fun z => hJ (shift h z)) hjh).trans_eq ?_
    unfold Qμ shift
    rw [integral_add_right_eq_self, setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun z hz => not_ne_iff.mp fun hn => hz (φ.tsupport_subset (hs hn))
  have hq := bounded_Q hΩ T
  have hi := entropy_int he hu
  have hc : Continuous (shift (d := d) h) := continuous_id.add continuous_const
  have hp := (psi_smooth hχ φ.contDiff he).continuous
  have hi₀ := mult_int hq hi hχ.continuous
  have hi₁ := mult_int hq hi (hχ.continuous.comp hc)
  have hu₀ := mult_int hq hu hp
  have hu₁ := mult_int hq hu (hp.comp hc)
  have herr := (hu.sub (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
    ).integrableOn).abs.mul_const (2 * C)
  have h₁ : (∫ z, u z * psi χ φ e (shift h z) ∂Qμ Ω T) ≤
      (∫ z, entropy e (u z) * χ (shift h z) ∂Qμ Ω T) + ∫ z, J (shift h z) ∂Qμ Ω T := by
    rw [← integral_add (f := fun z => entropy e (u z) * χ (shift h z))
      hi₁ hjh.integrableOn]
    apply integral_mono hu₁ (hi₁.add hjh.integrableOn)
    intro z
    dsimp [psi, J]
    linarith [mul_le_mul_of_nonneg_right (entropy_tangent he (u z) (φ (shift h z)))
      (hpos (shift h z))]
  have h₂ : (∫ z, entropy e (u z) * χ z ∂Qμ Ω T) + (∫ z, J z ∂Qμ Ω T) ≤
      (∫ z, u z * psi χ φ e z ∂Qμ Ω T) + (∫ z, |u z - φ z| ∂Qμ Ω T) * (2 * C) := by
    rw [← integral_mul_const, ← integral_add hi₀ hj.integrableOn,
      ← integral_add hu₀ (g := fun z => |u z - φ z| * (2 * C)) herr]
    apply integral_mono_ae (hi₀.add hj.integrableOn) (hu₀.add herr)
    filter_upwards [ae_restrict_mem (cylinder Ω T).isOpen.measurableSet] with z hz
    have hl := (le_abs_self _).trans (entropy_lip he (u z) (φ z))
    have hr := mul_le_of_le_one_right (abs_nonneg (u z - φ z)) (sign_le he (φ z))
    rw [← abs_mul] at hr
    dsimp [psi, J]
    linarith [mul_le_mul_of_nonneg_right (add_le_add hl ((neg_le_abs _).trans hr)) (hpos z),
      mul_le_mul_of_nonneg_left (hC z hz) (abs_nonneg (u z - φ z))]
  linarith

variable {G : Z d → Space d}

private lemma space_pointwise (hχ : smooth χ) (hpos : ∀ z, 0 ≤ χ z) (he : 0 < e)
    {φ : Z d → ℝ} (hφ : smooth φ) {C : ℝ} {z : Z d} (hC : χ z ≤ C)
    (hC' : ‖dx χ z‖ ≤ C) (H : Space d) :
    signE e (φ z) * inner ℝ (dx φ z) (dx χ z) ≤ inner ℝ H (dx (psi χ φ e) z) +
      (‖H - dx φ z‖ * C + ‖H - dx φ z‖ ^ 2 * (C * e⁻¹)) := by
  have hh : -‖H - dx φ z‖ ^ 2 ≤ inner ℝ H (dx φ z) := by
    rw [norm_sub_sq_real]
    have h := sq_nonneg ‖H - dx φ z‖
    rw [norm_sub_sq_real] at h
    linarith [sq_nonneg ‖H‖, sq_nonneg ‖dx φ z‖]
  have h₁ := mul_le_mul_of_nonneg_left hh
    (mul_nonneg (hpos z) (slope_bounds he (φ z)).1)
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul hC (slope_bounds he (φ z)).2 (slope_bounds he (φ z)).1
      ((hpos z).trans hC)) (sq_nonneg ‖H - dx φ z‖)
  have h₃ : |signE e (φ z) * inner ℝ (H - dx φ z) (dx χ z)| ≤ ‖H - dx φ z‖ * C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (sign_le he _)).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hC' (norm_nonneg _)))
  rw [inner_sub_left] at h₃
  rw [dx_psi hχ hφ he, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  linarith [(abs_le.mp h₃).1]

private lemma compact_dx {φ : Z d → ℝ} (hφ : smooth φ) (hc : HasCompactSupport φ) :
    HasCompactSupport (dx φ) :=
  HasCompactSupport.of_support_subset_isCompact hc fun _ hz =>
    Classical.byContradiction fun hn => hz (dx_vanish hφ hn)

private lemma inner_int {μ : Measure (Z d)} {F H : Z d → Space d}
    (hf : MemLp F 2 μ) (hh : MemLp H 2 μ) :
    Integrable (fun z => inner ℝ (F z) (H z)) μ := by
  exact (hf.norm.integrable_mul hh.norm).mono'
    (hf.1.inner hh.1) (.of_forall fun _ => abs_real_inner_le_norm _ _)

private lemma space_estimate (hΩ : Bornology.IsBounded (Ω : Set (Space d))) (he : 0 < e)
    (hu : Integrable u (Qμ Ω T)) (hχ : smooth χ) (hpos : ∀ z, 0 ≤ χ z)
    {C : ℝ} (hC : ∀ z ∈ cylinder Ω T, χ z ≤ C ∧ ‖dx χ z‖ ≤ C ∧ |lap χ z| ≤ C)
    (φ : 𝓓(cylinder Ω T, ℝ)) {H : Z d → Space d} (hh : MemLp H 2 (Qμ Ω T)) :
    -(∫ z, entropy e (u z) * lap χ z ∂Qμ Ω T) ≤
      (∫ z, inner ℝ (H z) (dx (psi χ φ e) z) ∂Qμ Ω T) +
      ((∫ z, ‖H z - dx φ z‖ ∂Qμ Ω T) * C +
        (∫ z, ‖H z - dx φ z‖ ^ 2 ∂Qμ Ω T) * (C * e⁻¹)) +
        (∫ z, |u z - φ z| ∂Qμ Ω T) * C := by
  have := finite_Q hΩ T
  have hq := bounded_Q hΩ T
  have hφ := φ.contDiff
  have hc := φ.hasCompactSupport
  have hi : Integrable (φ : Z d → ℝ) (Qμ Ω T) :=
    (φ.continuous.integrable_of_hasCompactSupport hc).integrableOn
  have hd : MemLp (dx φ) 2 (Qμ Ω T) :=
    (dx_cont hφ).memLp_of_hasCompactSupport (compact_dx hφ hc)
  have hp := psi_smooth hχ hφ he
  have hpc : HasCompactSupport (psi χ φ e) := IsCompact.of_isClosed_subset hc (isClosed_tsupport _)
    (psi_support χ φ e)
  have hr := inner_int hh ((dx_cont hp).memLp_of_hasCompactSupport (compact_dx hp hpc))
  have hl := inner_int hd (MemLp.of_bound (p := 2) (dx_cont hχ).aestronglyMeasurable C
    ((ae_restrict_mem (cylinder Ω T).isOpen.measurableSet).mono fun z hz => (hC z hz).2.1))
  have hli : Integrable (fun z => signE e (φ z) * inner ℝ (dx φ z) (dx χ z)) (Qμ Ω T) :=
    hl.bdd_mul ((sign_smooth he).continuous.comp φ.continuous).aestronglyMeasurable
      (Eventually.of_forall fun z => sign_le he (φ z))
  have hparts : (∫ z, signE e (φ z) * inner ℝ (dx φ z) (dx χ z) ∂Qμ Ω T) =
      -∫ z, entropy e (φ z) * lap χ z ∂Qμ Ω T := by
    unfold Qμ
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact spatial_entropy hχ hφ hc he
    all_goals
      intro z hz
      have hn : z ∉ tsupport φ := fun h => hz (φ.tsupport_subset h)
      simp [image_eq_zero_of_notMem_tsupport hn, entropy, signE, rad, Real.sqrt_sq he.le]
  have hdiff : MemLp (fun z => H z - dx φ z) 2 (Qμ Ω T) := hh.sub hd
  have h₁ := (hdiff.norm.integrable (by norm_num)).mul_const C
  have h₂ := hdiff.norm.integrable_sq.mul_const (C * e⁻¹)
  have hsp := integral_mono_ae hli (hr.add (h₁.add h₂))
    ((ae_restrict_mem (cylinder Ω T).isOpen.measurableSet).mono fun z hz =>
      space_pointwise hχ hpos he hφ (hC z hz).1 (hC z hz).2.1 (H z))
  rw [integral_add' hr (h₁.add h₂), integral_add' h₁ h₂, integral_mul_const, integral_mul_const,
    hparts] at hsp
  refine le_trans ?_ (add_le_add_left hsp _)
  rw [show ∀ a b c : ℝ, -a ≤ -b + c ↔ b ≤ a + c from fun a b c =>
      by constructor <;> intro <;> linarith, ← integral_mul_const]
  have h₃ := mult_int hq (entropy_int he hu) (lap_cont hχ)
  have h₄ := mult_int hq (entropy_int he hi) (lap_cont hχ)
  rw [← integral_add (μ := Qμ Ω T) (g := fun z => |u z - φ z| * C) h₃ ((hu.sub hi).abs.mul_const C)]
  apply integral_mono_ae h₄ (h₃.add ((hu.sub hi).abs.mul_const C))
  filter_upwards [ae_restrict_mem (cylinder Ω T).isOpen.measurableSet] with z hz
  have hb := mul_le_mul (entropy_lip he (φ z) (u z)) (hC z hz).2.2 (abs_nonneg _) (abs_nonneg _)
  rw [← abs_mul, abs_sub_comm (φ z)] at hb
  dsimp
  linarith [(le_abs_self _).trans hb]

private lemma trans_mp (a : Z d) :
    MeasurePreserving (fun z => z - a) volume volume :=
  ⟨measurable_id.sub measurable_const, map_sub_right_eq_self volume _⟩

private lemma trans_tendsto {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] {g : Z d → E} (hg : MemLp g p) (hp : p ≠ ⊤) :
    Tendsto (fun a => eLpNorm (fun z => g (z - a) - g z) p) (𝓝 0) (𝓝 0) := by
  let f (a : Z d) : C(Z d, Z d) := ⟨fun z => z - a, continuous_id.sub continuous_const⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_snd.sub continuous_fst)
  let v := hg.toLp g
  have h := (tendsto_const_nhds (x := v)).compMeasurePreservingLp
    (hf.tendsto 0) trans_mp (trans_mp _) hp
  have h₀ : Lp.compMeasurePreserving (f 0) (trans_mp 0) v = v := by
    ext1
    filter_upwards [Lp.coeFn_compMeasurePreserving v (trans_mp (0 : Z d))] with z hz
    simpa [f] using hz
  rw [h₀] at h
  have h' := (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ g hg).mp h
  refine h'.congr' (.of_forall fun a => eLpNorm_congr_ae ?_)
  exact ((Lp.coeFn_compMeasurePreserving v (trans_mp a)).trans
    ((trans_mp a).quasiMeasurePreserving.ae_eq_comp hg.coeFn_toLp)).sub (EventuallyEq.refl _ _)

private def back (Ω : Opens (Space d)) (T : ℝ) (G : Z d → Space d) (r : ℝ) (z : Z d) :=
  (cylinder Ω T : Set (Z d)).indicator G (z - (0,r))

private lemma back_mem (hG : MemLp G 2 (Qμ Ω T)) (r : ℝ) :
    MemLp (back Ω T G r) 2 (Qμ Ω T) :=
  (((memLp_indicator_iff_restrict (cylinder Ω T).isOpen.measurableSet).mpr hG
    ).comp_measurePreserving (trans_mp (0,r))).restrict _

private lemma back_limit (hG : MemLp G 2 (Qμ Ω T)) :
    Tendsto (fun r => eLpNorm (back Ω T G r - G) 2 (Qμ Ω T)) (𝓝 0) (𝓝 0) := by
  have h₀ := (memLp_indicator_iff_restrict (cylinder Ω T).isOpen.measurableSet).mpr hG
  have h := (trans_tendsto h₀ (by simp)).comp
    (show Tendsto (fun r : ℝ => ((0 : Space d),r)) (𝓝 0) (𝓝 0) from
      tendsto_const_nhds.prodMk_nhds tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
  intro r
  refine le_trans ?_ (eLpNorm_mono_measure _ (Measure.restrict_le_self
    (s := (cylinder Ω T : Set (Z d)))))
  apply le_of_eq
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem (cylinder Ω T).isOpen.measurableSet] with z hz
  simp [back, hz]

private lemma shift_pair (G : Z d → Space d) (φ : 𝓓(cylinder Ω T, ℝ)) (r : ℝ) :
    (∫ z, inner ℝ (G z) (dx φ (shift r z)) ∂Qμ Ω T) =
      ∫ z, inner ℝ (back Ω T G r z) (dx φ z) ∂Qμ Ω T := by
  unfold Qμ
  rw [← integral_indicator (cylinder Ω T).isOpen.measurableSet,
    setIntegral_eq_integral_of_forall_compl_eq_zero (s := (cylinder Ω T : Set (Z d)))
      (f := fun z => inner ℝ (back Ω T G r z) (dx φ z)),
    ← integral_add_right_eq_self (fun z => inner ℝ (back Ω T G r z) (dx φ z)) (0,r)]
  · apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ cylinder Ω T <;> simp [back, shift, hz]
  · intro z hz
    rw [dx_vanish φ.contDiff (show z ∉ tsupport φ from fun h => hz (φ.tsupport_subset h)),
      inner_zero_right]

private lemma l1_limit {E : Type*} [NormedAddCommGroup E] {μ : Measure (Z d)}
    [IsFiniteMeasure μ] {w : ℝ → Z d → E} (hw : ∀ t, AEStronglyMeasurable (w t) μ)
    (h : Tendsto (fun t => eLpNorm (w t) 2 μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => ∫ z, ‖w t z‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hn := ENNReal.Tendsto.mul_const h (Or.inr (factor_ne_top (μ := μ)
    zero_lt_one (show (1 : ℝ≥0∞) ≤ 2 by norm_num)))
  rw [zero_mul] at hn
  have ht := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hn
    (f := fun t => eLpNorm (w t) 1 μ) (fun _ => bot_le)
    (fun t => eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) (hw t))
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  simpa only [integral_norm_eq_lintegral_enorm (hw _), Function.comp_def,
    eLpNorm_one_eq_lintegral_enorm, ENNReal.toReal_zero] using hr

private lemma l2_limit {E : Type*} [NormedAddCommGroup E] {μ : Measure (Z d)}
    {w : ℝ → Z d → E} (hw : ∀ t, AEStronglyMeasurable (w t) μ)
    (h : Tendsto (fun t => eLpNorm (w t) 2 μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => ∫ z, ‖w t z‖ ^ 2 ∂μ) (𝓝[>] 0) (𝓝 0) := by
  have hr := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).pow 2
  simp only [Function.comp_def, ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow] at hr
  refine hr.congr' (.of_forall fun t => ?_)
  have he := eLpNorm_norm_rpow (μ := μ) (p := 1) (w t) (show (0 : ℝ) < 2 by norm_num)
  simp only [eLpNorm_one_eq_lintegral_enorm, ENNReal.ofReal_ofNat, one_mul,
    Real.rpow_two, ENNReal.rpow_two] at he
  rw [← ENNReal.toReal_pow, ← he, ← integral_norm_eq_lintegral_enorm
    (show AEStronglyMeasurable (fun z => ‖w t z‖ ^ 2) μ from (hw t).norm.pow 2)]
  simp

private lemma approximants (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (hg : HasZeroBoundaryGradient (cylinder Ω T) u G) :
    ∃ φ : ℝ → 𝓓(cylinder Ω T, ℝ),
      (∀ h > 0, (∫ z, |u z - φ h z| ∂Qμ Ω T) ≤ h ^ 2) ∧
      Tendsto (fun h => eLpNorm (G - dx (φ h)) 2 (Qμ Ω T)) (𝓝[>] 0) (𝓝 0) := by
  have := finite_Q hΩ T
  have h₀ : ∀ h : ℝ, 0 < h → ∃ φ : 𝓓(cylinder Ω T, ℝ),
      eLpNorm (u - ⇑φ) 2 (Qμ Ω T) + eLpNorm (G - dx φ) 2 (Qμ Ω T) < ENNReal.ofReal h :=
    fun h hh => hg.2.2 _ (ENNReal.ofReal_pos.mpr hh)
  choose! φ hφ using h₀
  have ha := ENNReal.tendsto_ofReal (a := 0) (tendsto_nhdsWithin_of_tendsto_nhds
    (s := Ioi (0 : ℝ)) tendsto_id)
  rw [ENNReal.ofReal_zero] at ha
  have h₁ : Tendsto (fun t => eLpNorm (u - ⇑(φ t)) 2 (Qμ Ω T)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact le_self_add.trans (hφ t ht).le
  have h₂ := l1_limit (w := fun t => u - ⇑(φ t))
    (fun t => hg.1.1.sub (φ t).continuous.aestronglyMeasurable) h₁
  have h₃ (h : ℝ) (hh : 0 < h) : ∃ t ∈ Ioo 0 h,
      (∫ z, |u z - φ t z| ∂Qμ Ω T) ≤ h ^ 2 := by
    obtain ⟨t, ht, ht'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hh)).and
      (h₂.eventually (gt_mem_nhds (show (0 : ℝ) < h ^ 2 by positivity)))).exists
    exact ⟨t, ht, ht'.le⟩
  choose! t ht hle using h₃
  refine ⟨fun h => φ (t h), hle, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds ha (.of_forall fun _ => bot_le) ?_⟩
  filter_upwards [self_mem_nhdsWithin] with h hh
  exact le_add_self.trans ((hφ (t h) (ht h hh).1).le.trans
    (ENNReal.ofReal_le_ofReal (ht h hh).2.le))

private lemma weighted_deriv {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {s : Set E} {f : E → ℝ}
    (hs : Bornology.IsBounded s) (hf : Integrable f (μ.restrict s))
    {m : E → Z d} (hm : Continuous m) (hχ : smooth χ) :
    HasDerivAt (fun r => ∫ z, f z * χ (shift r (m z)) ∂μ.restrict s)
      (∫ z, f z * dt χ (m z) ∂μ.restrict s) 0 := by
  have hc : Continuous (fun p : E × ℝ => dt χ (shift p.2 (m p.1))) :=
    (dt_cont hχ).comp ((hm.comp continuous_fst).add (continuous_const.prodMk continuous_snd))
  obtain ⟨C, hC⟩ := (hs.isCompact_closure.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
    ).exists_bound_of_continuousOn hc.continuousOn
  have hi (r : ℝ) : Integrable (fun z => f z * χ (shift r (m z))) (μ.restrict s) :=
    mult_int hs hf (hχ.continuous.comp (hm.add continuous_const))
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r z => f z * χ (shift r (m z))) (F' := fun r z => f z * dt χ (shift r (m z)))
    (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one)
    (.of_forall fun r => (hi r).1) (hi 0)
    (hf.1.mul ((dt_cont hχ).comp (hm.add continuous_const)).aestronglyMeasurable)
    (by
      refine ae_mono (Measure.restrict_mono subset_closure (le_refl μ)) ?_
      filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with z hz
      intro r hr
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC (z,r) ⟨hz, hr⟩) (norm_nonneg _))
    (hf.norm.mul_const C)
    (.of_forall fun z r _ => (shift_deriv hχ (m z) r).const_mul _)
  simpa only [shift, show ((0 : Space d), (0 : ℝ)) = (0 : Z d) from rfl, add_zero] using hd.2

private lemma shifted_bound {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {s : Set E} {f : E → ℝ}
    (hs : Bornology.IsBounded s) (hf : Integrable f (μ.restrict s))
    {m : E → Z d} (hm : Continuous m) (hχ : smooth χ) (hpos : ∀ z, 0 ≤ χ z)
    (he : 0 < e) (φ : 𝓓(cylinder Ω T, ℝ)) (r : ℝ) :
    (∫ z, f z * psi χ φ e (shift r (m z)) ∂μ.restrict s) ≤
      ∫ z, |f z| * χ (shift r (m z)) ∂μ.restrict s := by
  apply integral_mono (mult_int hs hf ((psi_smooth hχ φ.contDiff he).continuous.comp
    (hm.add continuous_const))) (mult_int hs hf.abs (hχ.continuous.comp (hm.add continuous_const)))
  intro z
  dsimp only [Function.comp_apply, psi]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (hpos _)]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hpos _) (sign_le he _)) (abs_nonneg _)

private lemma error_limit (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (hG : MemLp G 2 (Qμ Ω T)) {φ : ℝ → 𝓓(cylinder Ω T, ℝ)}
    (hφ : Tendsto (fun h => eLpNorm (G - dx (φ h)) 2 (Qμ Ω T)) (𝓝[>] 0) (𝓝 0))
    {r : ℝ → ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 0)) (C e : ℝ) :
    Tendsto (fun h =>
      (∫ z, ‖back Ω T G (r h) z - dx (φ h) z‖ ∂Qμ Ω T) * C +
      (∫ z, ‖back Ω T G (r h) z - dx (φ h) z‖ ^ 2 ∂Qμ Ω T) * (C * e⁻¹))
      (𝓝[>] 0) (𝓝 0) := by
  have := finite_Q hΩ T
  let w (h : ℝ) := back Ω T G (r h) - dx (φ h)
  have hc (h : ℝ) := (dx_cont (φ h).contDiff).aestronglyMeasurable (μ := Qμ Ω T)
  have hm (h : ℝ) : AEStronglyMeasurable (w h) (Qμ Ω T) := (back_mem hG _).1.sub (hc h)
  have ht : Tendsto (fun h => eLpNorm (w h) 2 (Qμ Ω T)) (𝓝[>] 0) (𝓝 0) := by
    have hu := ((back_limit hG).comp hr).add hφ
    rw [zero_add] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le) ?_
    intro h
    have hh := eLpNorm_add_le ((back_mem hG (r h)).1.sub hG.1) (hG.1.sub (hc h))
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
    rw [sub_add_sub_cancel] at hh
    exact hh
  simpa only [w, Pi.sub_apply, zero_mul, zero_add] using
    ((l1_limit hm ht).mul_const C).add ((l2_limit hm ht).mul_const (C * e⁻¹))

variable {f : Z d → ℝ} {u₀ : Space d → ℝ}

private def rhs (Ω : Opens (Space d)) (T : ℝ) (χ f : Z d → ℝ) (u₀ : Space d → ℝ) (r : ℝ) :=
  (∫ z, |f z| * χ (shift r z) ∂Qμ Ω T) + ∫ x, |u₀ x| * χ (shift r (x, 0)) ∂Ωμ Ω

private lemma comparison_step (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (he : 0 < e) (hχ : smooth χ) (hpos : ∀ z, 0 ≤ χ z)
    {C : ℝ} (hc : 0 ≤ C)
    (hC : ∀ z ∈ cylinder Ω T, χ z ≤ C ∧ ‖dx χ z‖ ≤ C ∧ |lap χ z| ≤ C)
    (hu : Integrable u (Qμ Ω T)) (hG : MemLp G 2 (Qμ Ω T))
    (hf : Integrable f (Qμ Ω T)) (hu₀ : Integrable u₀ (Ωμ Ω))
    (hw : ∀ φ : 𝓓(beforeFinalTime Ω T, ℝ),
      (∫ z, inner ℝ (G z) (dx φ z) - u z * dt φ z ∂Qμ Ω T) =
        (∫ z, f z * φ z ∂Qμ Ω T) + ∫ x, u₀ x * φ (x, 0) ∂Ωμ Ω)
    (φ : 𝓓(cylinder Ω T, ℝ)) {h : ℝ} (hh : 0 < h)
    (huφ : (∫ z, |u z - φ z| ∂Qμ Ω T) ≤ h ^ 2) :
    ∃ r ∈ Ioo 0 h, -(∫ z, entropy e (u z) * lap χ z ∂Qμ Ω T) ≤
      rhs Ω T χ f u₀ r +
      h⁻¹ * ((∫ z, entropy e (u z) * χ (shift h z) ∂Qμ Ω T) -
        ∫ z, entropy e (u z) * χ z ∂Qμ Ω T) +
      ((∫ z, ‖back Ω T G r z - dx φ z‖ ∂Qμ Ω T) * C +
        (∫ z, ‖back Ω T G r z - dx φ z‖ ^ 2 ∂Qμ Ω T) * (C * e⁻¹)) +
        (h ^ 2 * C + h * (2 * C)) := by
  have := finite_Q hΩ T
  have hs := psi_support χ φ e
  let ψ : 𝓓(cylinder Ω T, ℝ) := ⟨_, psi_smooth hχ φ.contDiff he,
    IsCompact.of_isClosed_subset φ.hasCompactSupport (isClosed_tsupport _) hs,
    hs.trans φ.tsupport_subset⟩
  obtain ⟨r, hr, hm⟩ := time_mvt hu ψ hh
  refine ⟨r, hr, ?_⟩
  obtain ⟨v, hv, hvx, hvt⟩ := shifted_test ψ hr.1.le
  have hQ := bounded_Q hΩ T
  have hi := inner_int hG ((dx_cont v.contDiff).memLp_of_hasCompactSupport
    (compact_dx v.contDiff v.hasCompactSupport))
  have ht := mult_int hQ hu (dt_cont v.contDiff)
  have heq := hw v
  rw [integral_sub hi ht, hvx, hvt, hv] at heq
  simp only [Function.comp_apply] at heq
  rw [shift_pair, hm] at heq
  have hle := add_le_add (shifted_bound hQ hf continuous_id hχ hpos he φ r)
    (shifted_bound hΩ hu₀ (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))) hχ hpos he φ r)
  have hweak : (∫ z, inner ℝ (back Ω T G r z) (dx (psi χ φ e) z) ∂Qμ Ω T) -
      ((∫ z, u z * psi χ φ e (shift h z) ∂Qμ Ω T) -
        ∫ z, u z * psi χ φ e z ∂Qμ Ω T) / h ≤ rhs Ω T χ f u₀ r :=
    heq.le.trans hle
  have htime := time_estimate hΩ he hu hχ hpos (fun z hz => (hC z hz).1) φ h
  have htime' := div_le_div_of_nonneg_right
    (htime.trans (add_le_add_right (mul_le_mul_of_nonneg_right huφ
      (show 0 ≤ 2 * C by positivity)) _)) hh.le
  rw [add_div, show h ^ 2 * (2 * C) / h = h * (2 * C) by field_simp] at htime'
  have hspace := space_estimate hΩ he hu hχ hpos hC φ (back_mem hG r)
  rw [inv_mul_eq_div]
  linarith only [hspace, hweak, htime', mul_le_mul_of_nonneg_right huφ hc]

private lemma comparison_entropy (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (hw : IsWeakSolution Ω T u f u₀) (hχ : smooth χ) (hpos : ∀ z, 0 ≤ χ z) (he : 0 < e) :
    -(∫ z, entropy e (u z) * lap χ z ∂Qμ Ω T) ≤
      rhs Ω T χ f u₀ 0 + ∫ z, entropy e (u z) * dt χ z ∂Qμ Ω T := by
  have := finite_Q hΩ T
  have : IsFiniteMeasure (Ωμ Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  obtain ⟨hu₀, hf, _, G, hg, heq⟩ := hw
  have hi := hu₀.integrable (by norm_num)
  have hu := hg.1.integrable (by norm_num)
  obtain ⟨φ, hφ, hG⟩ := approximants hΩ hg
  have hQ := bounded_Q hΩ T
  obtain ⟨C, hC⟩ := hQ.isCompact_closure.exists_bound_of_continuousOn
    ((hχ.continuous.add (dx_cont hχ).norm).add (lap_cont hχ).abs).continuousOn
  have hb (z) (hz : z ∈ cylinder Ω T) :
      χ z ≤ |C| ∧ ‖dx χ z‖ ≤ |C| ∧ |lap χ z| ≤ |C| := by
    have hl := (le_abs_self _).trans ((hC z (subset_closure hz)).trans (le_abs_self C))
    dsimp at hl
    constructor
    · linarith [norm_nonneg (dx χ z), abs_nonneg (lap χ z)]
    constructor <;> linarith [hpos z, norm_nonneg (dx χ z), abs_nonneg (lap χ z)]
  choose! r hr hle using fun h hh => comparison_step hΩ he hχ hpos (abs_nonneg C) hb hu
    hg.2.1 hf hi heq (φ h) hh (hφ h hh)
  have ht : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr₀ : Tendsto r (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun h hh => (hr h hh).1.le)
      ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun h hh => (hr h hh).2.le)
  have her := error_limit hΩ hg.2.1 hG hr₀ |C| e
  have hf' := (weighted_deriv hQ (show Integrable f (Qμ Ω T) from hf).abs
    continuous_id hχ).continuousAt.tendsto.comp hr₀
  have hi' := (weighted_deriv hΩ hi.abs (continuous_id.prodMk
    (continuous_const (y := (0 : ℝ)))) hχ).continuousAt.tendsto.comp hr₀
  have hrhs : Tendsto (fun h => rhs Ω T χ f u₀ (r h)) (𝓝[>] 0) (𝓝 (rhs Ω T χ f u₀ 0)) :=
    hf'.add hi'
  have hdt := (weighted_deriv hQ (entropy_int he hu) continuous_id hχ).tendsto_slope_zero_right
  have hZ (z : Z d) : shift 0 z = z := add_zero _
  simp only [zero_add, smul_eq_mul, id_eq, hZ] at hdt
  have H := ((hrhs.add hdt).add her).add
    (((ht.pow 2).mul_const |C|).add (ht.mul_const (2 * |C|)))
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero] at H
  exact le_of_tendsto_of_tendsto tendsto_const_nhds H
    ((eventually_mem_set.mpr self_mem_nhdsWithin).mono hle)

/-- Distributional Kato inequality for the extension by zero in space.
The weight need not vanish on the spatial boundary. -/
lemma kato (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (hw : IsWeakSolution Ω T u f u₀) (hχ : smooth χ) (hpos : ∀ z, 0 ≤ χ z) :
    (∫ z, |u z| * (-(lap χ z + dt χ z)) ∂Qμ Ω T) ≤
      (∫ z, |f z| * χ z ∂Qμ Ω T) + ∫ x, |u₀ x| * χ (x, 0) ∂Ωμ Ω := by
  have := finite_Q hΩ T
  have hu : Integrable u (Qμ Ω T) := hw.2.2.2.choose_spec.1.1.integrable (by norm_num)
  let L (z : Z d) := -(lap χ z + dt χ z)
  have hc : Continuous L := ((lap_cont hχ).add (dt_cont hχ)).neg
  have hQ := bounded_Q hΩ T
  have hlim : Tendsto (fun e => ∫ z, entropy e (u z) * L z ∂Qμ Ω T)
      (𝓝[>] 0) (𝓝 (∫ z, |u z| * L z ∂Qμ Ω T)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => |u z| * |L z|)
      ?_ ?_ (mult_int hQ hu.abs hc.abs) ?_
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact (mult_int hQ (entropy_int he hu) hc).1
    · filter_upwards [self_mem_nhdsWithin] with e he
      filter_upwards with z
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (entropy_bounds he _).2.1]
      exact mul_le_mul_of_nonneg_right (entropy_bounds he _).2.2 (abs_nonneg _)
    · filter_upwards with z
      have hh : Continuous (fun e => entropy e (u z)) := by unfold entropy rad; fun_prop
      simpa [entropy, rad, Real.sqrt_sq_eq_abs] using
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) (hh.tendsto 0)).mul_const (L z)
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have h := comparison_entropy hΩ hw hχ hpos he
  have hZ (z : Z d) : shift 0 z = z := add_zero _
  simp only [rhs, hZ] at h
  simp only [L, mul_neg, mul_add, integral_neg,
    integral_add (mult_int hQ (entropy_int he hu) (lap_cont hχ))
      (mult_int hQ (entropy_int he hu) (dt_cont hχ))]
  linarith

end Comparison

section Backward

private def cut (δ t : ℝ) := smoothTransition (t / δ - 1)
private def weight (δ : ℝ) (z : Z d) := cut δ z.2 * heat z
private def avgKernel (δ : ℝ) (z : Z d) := deriv (cut δ) z.2 * heat z

private lemma cut_smooth (δ : ℝ) : smooth (cut δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.div_const δ).sub contDiff_const)

private lemma cut_zero (hδ : 0 < δ) {t : ℝ} (ht : t ≤ δ) : cut δ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hδ).mpr (by simpa)))

private lemma cut_one (hδ : 0 < δ) {t : ℝ} (ht : 2 * δ ≤ t) : cut δ t = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have := (le_div_iff₀ hδ).mpr ht
    linarith)

private lemma cut_mono (hδ : 0 < δ) : Monotone (cut δ) :=
  fun _ _ h => Real.smoothTransition.monotone (sub_le_sub
    (div_le_div_of_nonneg_right h hδ.le) le_rfl)

private lemma weight_smooth (hδ : 0 < δ) : smooth (weight (d := d) δ) := by
  rw [smooth, contDiff_iff_contDiffAt]
  intro z
  by_cases ht : 0 < z.2
  · have hc : ContDiffAt ℝ ∞ heat z := by
      have hh : ContDiffAt ℝ ∞ (fun w : Z d =>
          (4 * π * w.2) ^ (-(d : ℝ) / 2) * exp (-‖w.1‖ ^ 2 / (4 * w.2))) z :=
        (((contDiffAt_const.mul contDiffAt_snd).rpow contDiffAt_const
          (by dsimp; positivity))).mul
          ((((contDiffAt_fst.norm_sq ℝ).neg).div (contDiffAt_const.mul contDiffAt_snd)
          (by dsimp; positivity)).exp)
      apply hh.congr_of_eventuallyEq
      filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds ht)] with w hw
      exact if_pos hw
    exact (((cut_smooth δ).comp contDiff_snd).contDiffAt).mul hc
  · have hl : z.2 < δ := lt_of_le_of_lt (not_lt.mp ht) hδ
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds hl)] with w hw
    exact mul_eq_zero_of_left (cut_zero hδ (le_of_lt hw)) _

private def backward (δ : ℝ) (a z : Z d) := weight δ (a - z)

private lemma backward_smooth (hδ : 0 < δ) (a : Z d) : smooth (backward δ a) :=
  (weight_smooth hδ).comp (contDiff_const.sub contDiff_id)

private lemma backward_nonneg (δ : ℝ) (a z : Z d) : 0 ≤ backward δ a z :=
  mul_nonneg (Real.smoothTransition.nonneg _) (heat_nonneg _)

private lemma time_K {t : ℝ} (ht : 0 < t) (x : Space d) :
    HasDerivAt (K x) (K x t * (‖x‖ ^ 2 / (4 * t ^ 2) - (d : ℝ) / (2 * t))) t := by
  have ha := ((hasDerivAt_id' t).const_mul (4 * π)).rpow_const
    (p := -(d : ℝ) / 2) (.inl (by dsimp; positivity))
  have hb := ((hasDerivAt_const t (-‖x‖ ^ 2)).div
    ((hasDerivAt_id' t).const_mul 4) (by dsimp; positivity)).exp
  refine ((ha.mul hb).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [K, if_pos ht, Real.rpow_sub_one (by positivity)]
    simp only [Pi.div_apply]
    field_simp
    ring
  · filter_upwards [lt_mem_nhds ht] with r hr
    exact if_pos hr

private lemma space_K (x v : Space d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => K (x - s • v) t)
      (K x t * inner ℝ x v / (2 * t)) 0 := by
  by_cases ht : 0 < t
  · simp only [K, if_pos ht]
    have h := (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_sub x).norm_sq
    refine (((h.neg.div_const (4 * t)).exp.const_mul _)).congr_deriv ?_
    simp
    ring
  · simp [K, ht, hasDerivAt_const]

private def ray (z : Z d) (v : Space d) (s : ℝ) : Z d := (z.1 + s • v, z.2)

private lemma partial_ray {φ : Z d → ℝ} (hφ : smooth φ) (z : Z d) (v : Space d) :
    HasDerivAt (fun s => φ (ray z v s)) (partialX v φ z) 0 := by
  have hr : HasDerivAt (ray z v) (v, 0) 0 := by
    unfold ray
    simpa only [one_smul] using ((((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z.1).prodMk
      (hasDerivAt_const (0 : ℝ) z.2))
  exact (hφ.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hr
    (by simp [ray])

private lemma backward_ray (δ : ℝ) (a z : Z d) (v : Space d) :
    HasDerivAt (fun s => backward δ a (ray z v s))
      (backward δ a z * inner ℝ (a.1 - z.1) v / (2 * (a.2 - z.2))) 0 := by
  simpa only [backward, weight, heat, Prod.fst_sub, Prod.snd_sub, ray, sub_add_eq_sub_sub,
    ← mul_div_assoc, mul_assoc] using
    (space_K (a.1 - z.1) v (a.2 - z.2)).const_mul (cut δ (a.2 - z.2))

private lemma backward_second (hδ : 0 < δ) (a z : Z d) (v : Space d) (hv : ‖v‖ = 1) :
    partialX v (partialX v (backward δ a)) z =
      backward δ a z * (inner ℝ (a.1 - z.1) v ^ 2 / (4 * (a.2 - z.2) ^ 2) -
        1 / (2 * (a.2 - z.2))) := by
  have hc := backward_smooth hδ a
  have h₁ (y : Z d) := (partial_ray hc y v).unique (backward_ray δ a y v)
  have h₂ := partial_ray (partial_smooth hc v) z v
  conv at h₂ => arg 1; intro s; rw [h₁]
  have h₃ := ((((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z.1).const_sub a.1
    ).inner ℝ (hasDerivAt_const (0 : ℝ) v)
  have h₄ := ((backward_ray δ a z v).mul h₃).div_const (2 * (a.2 - z.2))
  have h₅ := h₂.unique h₄
  simp only [ray, zero_smul, one_smul, add_zero, inner_zero_right,
    zero_add, inner_neg_left, real_inner_self_eq_norm_sq, hv] at h₅
  simp only [← show z = (z.1,z.2) by rfl] at h₅
  unfold partialX at *
  rw [h₅, show 4 * (a.2 - z.2) ^ 2 = (2 * (a.2 - z.2)) ^ 2 by ring]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

private lemma backward_lap (hδ : 0 < δ) (a z : Z d) :
    lap (backward δ a) z =
      backward δ a z * (‖a.1 - z.1‖ ^ 2 / (4 * (a.2 - z.2) ^ 2) -
        (d : ℝ) / (2 * (a.2 - z.2))) := by
  unfold lap
  simp_rw [fun i => backward_second hδ a z (basisV d i) ((basisV d).norm_eq_one i),
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
    (basisV d).sum_sq_inner_left]
  simp

/-- The backward heat operator differentiates only the cutoff. -/
private lemma backward_eq (hδ : 0 < δ) (a z : Z d) :
    -(lap (backward δ a) z + dt (backward δ a) z) = avgKernel δ (a - z) := by
  rw [backward_lap hδ]
  by_cases ht : 0 < a.2 - z.2
  · have hd := (hasDerivAt_id' z.2).const_sub a.2
    have hc := ((cut_smooth δ).differentiable (by simp) (a.2 - z.2)).hasDerivAt
    have hk := time_K ht (a.1 - z.1)
    have hdt : dt (backward δ a) z = _ := ((hc.comp z.2 hd).mul (hk.comp z.2 hd)).deriv
    rw [hdt]
    simp only [backward, weight, avgKernel, heat, Prod.fst_sub, Prod.snd_sub, Function.comp_apply]
    ring
  · have hh : a.2 - z.2 < δ := lt_of_le_of_lt (not_lt.mp ht) hδ
    have hz : (fun s => backward δ a (z.1, s)) =ᶠ[𝓝 z.2] (fun _ => 0) := by
      filter_upwards [(continuous_const.sub continuous_id).continuousAt.eventually
        (gt_mem_nhds hh)] with s hs
      exact mul_eq_zero_of_left (cut_zero hδ (le_of_lt hs)) _
    rw [dt, hz.deriv_eq, deriv_const']
    simp [backward, weight, avgKernel, heat, K, ht]

private lemma data_integrable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {g : Y → ℝ} (hg : Integrable g ν) {m : Y → Z d} (hm : Measurable m)
    (ht : ∀ᵐ y ∂ν, 0 ≤ (m y).2) (Ω : Opens (Space d)) (hT : 0 < T) :
    Integrable (fun p : Z d × Y => heat (p.1 - m p.2) * ‖g p.2‖)
      ((Qμ Ω T).prod ν) := by
  let F (p : Z d × Y) := nearHeat T (p.1 - m p.2) * ‖g p.2‖
  have hmF : AEStronglyMeasurable F (volume.prod ν) :=
    ((near_meas T).comp (measurable_fst.sub (hm.comp measurable_snd))).aestronglyMeasurable.mul
      (hg.1.norm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hi : Integrable F (volume.prod ν) := by
    rw [integrable_prod_iff' hmF]
    refine ⟨.of_forall fun y => ((near_integrable hT).comp_sub_right (m y)).mul_const ‖g y‖, ?_⟩
    have he (y : Y) : (∫ x, ‖F (x,y)‖) = T * ‖g y‖ := by
      simp only [F, norm_mul, Real.norm_of_nonneg (near_nonneg _ _), norm_norm]
      rw [integral_mul_const, integral_sub_right_eq_self (nearHeat T), near_mass _ hT]
    simp_rw [he]
    exact hg.norm.const_mul _
  refine (hi.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)).congr ?_
  have h₁ := (Measure.quasiMeasurePreserving_fst (μ := Qμ Ω T) (ν := ν)).tendsto_ae.eventually
    (ae_restrict_mem (cylinder Ω T).isOpen.measurableSet)
  have h₂ := (Measure.quasiMeasurePreserving_snd (μ := Qμ Ω T)).tendsto_ae.eventually ht
  filter_upwards [h₁, h₂] with p hp hp'
  have hu : p.1.2 < T := hp.2.2
  have hv : 0 ≤ (m p.2).2 := hp'
  dsimp only [F]
  rw [← sub_eq_zero, ← sub_mul, ← neg_sub, sub_near]
  have hn : p.1 - m p.2 ∉ univ ×ˢ Ioi T :=
    fun h => (not_lt.mpr (show p.1.2 - (m p.2).2 ≤ T by linarith)) h.2
  simp [farHeat, hn]

private lemma average_bound (hΩ : Bornology.IsBounded (Ω : Set (Space d)))
    (hw : IsWeakSolution Ω T u f u₀) (hδ : 0 < δ) (a : Z d)
    (hf : Integrable (fun y => forcingKernel a y * ‖f y‖) (Qμ Ω T))
    (hi : Integrable (fun x => initialKernel a x * ‖u₀ x‖) (Ωμ Ω)) :
    (∫ y, |u y| * avgKernel δ (a - y) ∂Qμ Ω T) ≤
      potential (Ωμ Ω) initialKernel (fun x => ‖u₀ x‖) a +
      potential (Qμ Ω T) forcingKernel (fun y => ‖f y‖) a := by
  have h := kato hΩ hw (backward_smooth hδ a) (backward_nonneg _ _)
  simp_rw [backward_eq hδ] at h
  refine h.trans ?_
  rw [add_comm]
  have hl (z : Z d) (x : ℝ) : |x| * backward δ a z ≤ heat (a - z) * ‖x‖ := by
    rw [Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (heat_nonneg _) (Real.smoothTransition.le_one _)) (abs_nonneg _)
  exact add_le_add
    (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (abs_nonneg _) (backward_nonneg _ _ _))
      hi (.of_forall fun x => hl (x,0) (u₀ x)))
    (integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (abs_nonneg _) (backward_nonneg _ _ _))
      hf (.of_forall fun y => hl y (f y)))

end Backward

section Averages

private lemma scaled_K (x : Space d) {t : ℝ} (ht : 0 < t) :
    K (√t • x) t = (√t ^ d)⁻¹ * K x 1 := by
  rw [K, K, if_pos ht, if_pos zero_lt_one, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt ht.le, Real.mul_rpow (by positivity) ht.le, mul_one, mul_one,
    show -(t * ‖x‖ ^ 2) / (4 * t) = -‖x‖ ^ 2 / 4 by field_simp,
    Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_neg ht.le,
    show -(1 / 2 * (d : ℝ)) = -(d : ℝ) / 2 by ring]
  ring

private lemma scale_integral (F : Z d → ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x, K x t * F (x,t)) = ∫ x, K x 1 * F (√t • x,t) := by
  have he := Measure.integral_comp_smul_of_nonneg volume
    (fun x => K x t * F (x,t)) (√t) (hR := Real.sqrt_nonneg _)
  rw [finrank_euclideanSpace_fin, smul_eq_mul] at he
  simp_rw [scaled_K _ ht, mul_assoc] at he
  rw [integral_const_mul] at he
  exact mul_left_cancel₀ (by positivity) he.symm

private lemma gaussian_limit {F : Z d → ℝ} (hc : Continuous F)
    {C : ℝ} (hb : ∀ z, ‖F z‖ ≤ C) :
    Tendsto (fun t => ∫ x, K x t * F (x,t)) (𝓝[>] 0) (𝓝 (F 0)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h : Tendsto (fun t => ∫ x, K x 1 * F (√t • x,t)) (𝓝[>] 0)
      (𝓝 (∫ x : Space d, K x 1 * F 0)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖K x 1‖ * C) ?_ ?_
      ((integrable_K zero_lt_one).norm.mul_const C) ?_
    · filter_upwards with t
      exact (integrable_K zero_lt_one).1.mul
        (hc.comp (((continuous_const (y := √t)).smul continuous_id).prodMk
          (continuous_const (y := t)))).aestronglyMeasurable
    · filter_upwards with t
      exact .of_forall fun x => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
    · filter_upwards with x
      have hh : Tendsto (fun t => (√t • x,t)) (𝓝[>] 0) (𝓝 (0 : Z d)) := by
        change Tendsto _ _ (𝓝 ((0 : Space d), (0 : ℝ)))
        simpa using (ht.sqrt.smul_const x).prodMk_nhds ht
      exact (hc.continuousAt.tendsto.comp hh).const_mul _
  rw [integral_mul_const, integral_K d zero_lt_one, one_mul] at h
  exact h.congr' ((eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ ht =>
    (scale_integral F ht).symm)

private lemma cut_deriv_zero (hδ : 0 < δ) {t : ℝ} (ht : t ∉ Ioc 0 (2 * δ)) :
    deriv (cut δ) t = 0 := by
  by_cases h : 0 < t
  · have hl : 2 * δ < t := lt_of_not_ge fun hn => ht ⟨h, hn⟩
    have hh : cut δ =ᶠ[𝓝 t] fun _ => 1 :=
      (eventually_gt_nhds hl).mono fun _ h' => cut_one hδ h'.le
    rw [hh.deriv_eq, deriv_const']
  · have hl := lt_of_le_of_lt (not_lt.mp h) hδ
    have hh : cut δ =ᶠ[𝓝 t] fun _ => 0 :=
      (eventually_lt_nhds hl).mono fun _ h' => cut_zero hδ h'.le
    rw [hh.deriv_eq, deriv_const']

private lemma avg_int (hδ : 0 < δ) : Integrable (avgKernel (d := d) δ) := by
  have hc := (cut_smooth δ).continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := 2 * δ)
    ).exists_bound_of_continuousOn hc.continuousOn
  have hb (t : ℝ) : ‖deriv (cut δ) t‖ ≤ max C 0 := by
    by_cases ht : t ∈ Ioc 0 (2 * δ)
    · exact (hC t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _)
    rw [cut_deriv_zero hδ ht, norm_zero]
    exact le_max_right _ _
  have hi := (near_integrable (d := d) (show 0 < 2 * δ by positivity)).bdd_mul
    (hc.comp continuous_snd).aestronglyMeasurable (.of_forall fun z => hb z.2)
  apply hi.congr
  filter_upwards with z
  by_cases ht : z.2 ∈ Ioc 0 (2 * δ)
  · simp [avgKernel, nearHeat, indicator, ht]
  · simp [avgKernel, cut_deriv_zero hδ ht]

private lemma average_limit {F : Z d → ℝ} (hc : Continuous F)
    {C : ℝ} (hb : ∀ z, ‖F z‖ ≤ C) :
    Tendsto (fun δ => ∫ z, avgKernel δ z * F z) (𝓝[>] 0) (𝓝 (F 0)) := by
  let A (t : ℝ) := ∫ x, K x t * F (x,t)
  have ht := gaussian_limit hc hb
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η, hη, hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp ht (ε/2) (by positivity)
  refine ⟨η/2, by positivity, ?_⟩
  intro δ hδ hsmall
  change 0 < δ at hδ
  rw [Real.dist_eq, sub_zero, abs_of_pos hδ] at hsmall
  have hi := (avg_int hδ).mul_bdd hc.aestronglyMeasurable (.of_forall hb)
  rw [Measure.volume_eq_prod] at hi
  let B (t : ℝ) := ∫ x, avgKernel δ (x, t) * F (x, t)
  have hB (t : ℝ) : B t = deriv (cut δ) t * A t := by
    unfold B A
    simp only [avgKernel, heat, mul_assoc, integral_const_mul]
  have hder := (cut_smooth δ).continuous_deriv (by simp)
  have hmass : (∫ t in Ioc 0 (2 * δ), deriv (cut δ) t) = 1 := by
    rw [← intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_deriv_eq_sub
        (fun x _ => (cut_smooth δ).differentiable (by simp) x)
        (hder.intervalIntegrable _ _), cut_one hδ le_rfl, cut_zero hδ hδ.le, sub_zero]
  have hdi : IntegrableOn (deriv (cut δ)) (Ioc 0 (2 * δ)) :=
    (hder.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hbi : IntegrableOn B (Ioc 0 (2 * δ)) := hi.integral_prod_right.integrableOn
  have he : (∫ z, avgKernel δ z * F z) = ∫ t in Ioc 0 (2 * δ), B t := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ hi,
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    · intro t h
      rw [hB, cut_deriv_zero hδ h, zero_mul]
  rw [he, dist_eq_norm]
  have hs : (∫ t in Ioc 0 (2 * δ), deriv (cut δ) t * F 0) = F 0 := by
    rw [integral_mul_const, hmass, one_mul]
  have hl : (∫ t in Ioc 0 (2 * δ), deriv (cut δ) t * (ε/2)) < ε := by
    rw [integral_mul_const, hmass]
    linarith
  refine lt_of_le_of_lt ?_ hl
  conv_lhs => rhs; rhs; rw [← hs]
  rw [← integral_sub hbi (hdi.mul_const (F 0))]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae (hbi.sub (hdi.mul_const _)).norm (hdi.mul_const _) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  have ht₀ := ht'.1
  have hl' : ‖A t - F 0‖ < ε / 2 := by
    rw [← dist_eq_norm]
    exact hlim ht₀ (by rw [Real.dist_eq, sub_zero, abs_of_pos ht₀]; linarith [ht'.2])
  rw [hB, ← mul_sub, norm_mul, Real.norm_of_nonneg (cut_mono hδ).deriv_nonneg]
  exact mul_le_mul_of_nonneg_left hl'.le (cut_mono hδ).deriv_nonneg

private lemma set_translate_cont {g : Z d → ℝ} (hg : Integrable g) {μ : Measure (Z d)}
    (hμ : μ ≤ volume) : Continuous (fun w => ∫ z, g (z - w) ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro a
  refine tendsto_integral_of_L1' (fun z => g (z - a)) ((hg.comp_sub_right a).mono_measure hμ).1
    (F := fun w z => g (z - w)) (.of_forall fun w => (hg.comp_sub_right w).mono_measure hμ) ?_
  have h := trans_tendsto (memLp_one_iff_integrable.mpr (hg.comp_sub_right a)) (by simp)
  have ht : Tendsto (fun w => w - a) (𝓝 a) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 a)).sub_const a
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.comp ht)
    (fun _ => bot_le) ?_
  intro w
  refine (eLpNorm_mono_measure _ hμ).trans_eq ?_
  apply eLpNorm_congr_ae
  filter_upwards with z
  dsimp
  rw [show z - (w - a) - a = z - w by abel]

private lemma avg_integrand {g : Z d → ℝ} (hg : Integrable g) {μ : Measure (Z d)}
    (hμ : μ ≤ volume) (hδ : 0 < δ) :
    Integrable (fun p : Z d × Z d => avgKernel δ p.2 * g (p.1 - p.2)) (μ.prod volume) :=
  ((avg_int hδ).convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hg).mono_measure
    (Measure.prod_mono hμ le_rfl)

/-- The truncated heat averages converge when integrated on any measurable set.
Translation continuity in $L^1$ lets us test against its indicator. -/
private lemma avg_set_limit {g : Z d → ℝ} (hg : Integrable g) {μ : Measure (Z d)} [SFinite μ]
    (hμ : μ ≤ volume) :
    Tendsto (fun δ => ∫ z, ∫ w, avgKernel δ w * g (z - w) ∂volume ∂μ)
      (𝓝[>] 0) (𝓝 (∫ z, g z ∂μ)) := by
  let F (w : Z d) := ∫ z, g (z - w) ∂μ
  have hb (w : Z d) : ‖F w‖ ≤ ∫ z, ‖g z‖ := by
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono_measure hμ (.of_forall fun _ => norm_nonneg _)
        (hg.comp_sub_right w).norm).trans_eq ?_)
    exact integral_sub_right_eq_self (fun z => ‖g z‖) w
  have hl := average_limit (set_translate_cont hg hμ) hb
  simp only [sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [integral_integral_swap (f := fun z w => avgKernel δ w * g (z - w))
    (avg_integrand hg hμ hδ)]
  simp_rw [integral_const_mul]

private lemma avg_restrict (Ω : Opens (Space d)) (T : ℝ) (u : Z d → ℝ) (δ : ℝ) (z : Z d) :
    (∫ w, avgKernel δ w * (cylinder Ω T : Set (Z d)).indicator (fun y => |u y|) (z - w)) =
      ∫ y, |u y| * avgKernel δ (z - y) ∂Qμ Ω T := by
  rw [← integral_sub_left_eq_self
    (fun w => avgKernel δ w * (cylinder Ω T : Set (Z d)).indicator (fun y => |u y|) (z - w))
    volume z, Qμ, ← integral_indicator (cylinder Ω T).isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ cylinder Ω T <;> simp [hy, mul_comm]

end Averages

/-- The absolute value of a weak solution is dominated almost everywhere
by the two free heat potentials of the absolute data. -/
theorem abs_le_heat_domination : Domination := by
  intro d _ Ω _ hΩ T hT u f u₀ hw
  have := finite_Q hΩ T
  have : IsFiniteMeasure (Ωμ Ω) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hu : Integrable u (Qμ Ω T) := hw.2.2.2.choose_spec.1.1.integrable (by norm_num)
  have hf : Integrable f (Qμ Ω T) := hw.2.1
  have hi := hw.1.integrable (by norm_num)
  have hF := data_integrable hf measurable_id
    ((ae_restrict_mem (cylinder Ω T).isOpen.measurableSet).mono fun _ hz => hz.2.1.le) Ω hT
  have hI := data_integrable hi (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
    (.of_forall fun _ => le_rfl) Ω hT
  let V := potential (Ωμ Ω) initialKernel (fun x => ‖u₀ x‖) +
    potential (Qμ Ω T) forcingKernel (fun y => ‖f y‖)
  have hv : Integrable V (Qμ Ω T) := hI.integral_prod_left.add hF.integral_prod_left
  let g := (cylinder Ω T : Set (Z d)).indicator (fun z => |u z|)
  have hg : Integrable g := IntegrableOn.integrable_indicator hu.abs
    (cylinder Ω T).isOpen.measurableSet
  change (fun z => |u z|) ≤ᵐ[Qμ Ω T] V
  apply ae_le_of_forall_setIntegral_le hu.abs hv
  intro S _ _
  let μ := (Qμ Ω T).restrict S
  have hμ : μ ≤ volume := Measure.restrict_le_self.trans Measure.restrict_le_self
  have he : (∫ z, |u z| ∂μ) = ∫ z, g z ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_mono (show μ ≤ Qμ Ω T from Measure.restrict_le_self)
      (ae_restrict_mem (cylinder Ω T).isOpen.measurableSet)] with z hz
    exact (indicator_of_mem hz (fun y => |u y|)).symm
  rw [he]
  refine le_of_tendsto (avg_set_limit hg hμ) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  apply integral_mono_ae (avg_integrand hg hμ hδ).integral_prod_left hv.integrableOn
  filter_upwards [hF.prod_right_ae.filter_mono (ae_mono Measure.restrict_le_self),
    hI.prod_right_ae.filter_mono (ae_mono Measure.restrict_le_self)] with z hzf hzi
  change (∫ w, avgKernel δ w * g (z - w)) ≤ V z
  rw [show (∫ w, avgKernel δ w * g (z - w)) = _ from avg_restrict Ω T u δ z]
  exact average_bound hΩ hw hδ z hzf hzi

end OMA.P_mo_418304

open OMA.P_mo_418304

theorem OMA.solution : type_of% @OMA.S_mo_418304.main := by
  exact estimate_of_domination abs_le_heat_domination
