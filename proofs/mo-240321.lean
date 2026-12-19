import OMAStatements.S_mo_240321
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.MeasurableSpace.Instances

/-!
# Disproof of MO 240321: `L^∞(G)**` under convolution and first Arens product is not without order

Take `G = ℕ → Fin 2`, the compact Hausdorff abelian Cantor group `(ℤ/2ℤ)^ℕ` with normalized Haar
probability measure `μ = haarProb G`.

For every `a, b ∈ L^∞(G)` we have the convolution `a * b ∈ L^∞(G)` satisfying
`‖a * b‖_∞ ≤ ‖a‖₁ ‖b‖_∞` and `‖a * b‖_∞ ≤ ‖a‖_∞ ‖b‖₁`.
Consequently, for every `φ ∈ L^∞(G)*`, `a ∈ L^∞(G)`, and `m ∈ L^∞(G)**`, both `φ ◁ a` and `m ◁ φ`
belong to the subspace `S ⊂ L^∞(G)*` of functionals bounded with respect to `‖·‖₁`.

On the other hand, extending evaluation at `0 ∈ G` from `C(G) ↪ L^∞(G)` to `φ₀ ∈ L^∞(G)*` via
Hahn-Banach gives `dist(φ₀, S) ≥ 1`, witnessed by indicators of clopen neighborhoods
`U_k = {x | ∀ i < k, x i = 0}` with `μ(U_k) → μ({0}) = 0`. Hahn-Banach separation then yields a
nonzero `n ∈ L^∞(G)**` vanishing on `S`, whence `m □ n = 0` and `n □ m = 0` for all `m ∈ L^∞(G)**`.
-/

namespace OMA.P_mo_240321

open MeasureTheory Filter
open scoped Topology ENNReal

private abbrev CantorG : Type := ℕ → Fin 2

private noncomputable def μG : Measure CantorG :=
  OMA.S_mo_240321.haarProb CantorG

private lemma μG_eq : μG = OMA.S_mo_240321.haarProb CantorG := rfl

private instance : μG.IsAddHaarMeasure := by
  dsimp [μG, OMA.S_mo_240321.haarProb]
  infer_instance

private instance : μG.IsAddRightInvariant := by
  refine ⟨fun g => ?_⟩
  have h := map_add_left_eq_self μG g
  simpa [add_comm] using h

private lemma haarProb_univ : μG Set.univ = 1 := by
  dsimp [μG, OMA.S_mo_240321.haarProb]
  rw [← TopologicalSpace.PositiveCompacts.coe_top]
  exact Measure.addHaarMeasure_self

private instance : IsFiniteMeasure μG :=
  ⟨by rw [haarProb_univ]; exact ENNReal.one_lt_top⟩

private lemma neg_eq_id : (Neg.neg : CantorG → CantorG) = id := by
  funext x i
  apply Fin.ext
  rcases hx : x i with ⟨k, hk⟩
  rcases k with _ | _ | k
  · simp [hx]
  · simp [hx]
  · omega

private instance : MeasurableNeg CantorG :=
  ⟨by rw [neg_eq_id]; exact measurable_id⟩

private instance : MeasurableAdd₂ CantorG := by
  refine ⟨measurable_pi_lambda _ fun i => ?_⟩
  exact ((measurable_pi_apply i).comp measurable_fst).add
    ((measurable_pi_apply i).comp measurable_snd)

private instance : μG.IsNegInvariant :=
  ⟨by change Measure.map Neg.neg μG = μG; rw [neg_eq_id, Measure.map_id]⟩

private lemma mp_sub_left (x : CantorG) : MeasurePreserving (fun y : CantorG => x - y) μG μG :=
  Measure.measurePreserving_sub_left μG x

private lemma nhdsWithin_zero_neBot : (𝓝[≠] (0 : CantorG)).NeBot := by
  let e : ℕ → CantorG := fun n k => if k = n then 1 else 0
  have he_ne : ∀ n, e n ≠ 0 := fun n h => by
    have := congr_fun h n
    simp [e] at this
  have he_tend : Tendsto e atTop (𝓝 (0 : CantorG)) := by
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k] with n hn
    simp [e, hn.ne]
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within e he_tend
    (Eventually.of_forall he_ne)).neBot

private lemma haarProb_singleton_zero : μG ({0} : Set CantorG) = 0 := by
  have := nhdsWithin_zero_neBot
  have : NullSingletonClass μG := Measure.IsAddHaarMeasure.nullSingletonClass μG
  exact measure_singleton (0 : CantorG)

private lemma lp_ae_norm_le (f : MeasureTheory.Lp ℂ ⊤ μG) :
    ∀ᵐ x ∂μG, ‖(f : CantorG → ℂ) x‖ ≤ ‖f‖ := by
  have hae : ∀ᵐ x ∂μG, ‖(f : CantorG → ℂ) x‖ₑ ≤ eLpNormEssSup (f : CantorG → ℂ) μG :=
    ae_le_eLpNormEssSup
  have hne : eLpNorm (f : CantorG → ℂ) ⊤ μG ≠ ⊤ := (Lp.memLp f).eLpNorm_ne_top
  filter_upwards [hae] with x hx
  have h1 : ‖(f : CantorG → ℂ) x‖ₑ ≤ eLpNorm (f : CantorG → ℂ) ⊤ μG := by
    rwa [eLpNorm_exponent_top]
  have h2 := ENNReal.toReal_mono hne h1
  simpa [Lp.norm_def, toReal_enorm] using h2

private lemma lp_integrable (f : MeasureTheory.Lp ℂ ⊤ μG) :
    Integrable (f : CantorG → ℂ) μG :=
  (Lp.memLp f).integrable le_top

private lemma l1norm_nonneg (f : MeasureTheory.Lp ℂ ⊤ μG) :
    0 ≤ ∫ x, ‖(f : CantorG → ℂ) x‖ ∂μG :=
  integral_nonneg fun _ => norm_nonneg _

private lemma lp_norm_toLp_le {f : CantorG → ℂ} (hf : MemLp f ⊤ μG) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x, ‖f x‖ ≤ C) :
    ‖hf.toLp f‖ ≤ C := by
  rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp hf), eLpNorm_exponent_top]
  exact ENNReal.toReal_le_of_le_ofReal hC0 (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hC))

private lemma rawConv_integrand_integrable (f g : MeasureTheory.Lp ℂ ⊤ μG) (x : CantorG) :
    Integrable (fun y => (f : CantorG → ℂ) y * (g : CantorG → ℂ) (x - y)) μG := by
  have hm : AEStronglyMeasurable (fun y => (f : CantorG → ℂ) y * (g : CantorG → ℂ) (x - y)) μG :=
    (Lp.aestronglyMeasurable f).convolution_integrand_snd (ContinuousLinearMap.mul ℂ ℂ)
      (Lp.aestronglyMeasurable g) x
  have hfg : ∀ᵐ y ∂μG, ‖(f : CantorG → ℂ) y * (g : CantorG → ℂ) (x - y)‖ ≤ ‖f‖ * ‖g‖ := by
    filter_upwards [lp_ae_norm_le f,
      (mp_sub_left x).quasiMeasurePreserving.ae (lp_ae_norm_le g)] with y hy1 hy2
    rw [norm_mul]
    exact mul_le_mul hy1 hy2 (norm_nonneg _) (norm_nonneg f)
  exact Integrable.mono' (integrable_const (‖f‖ * ‖g‖)) hm hfg

private noncomputable def rawConv (f g : MeasureTheory.Lp ℂ ⊤ μG) (x : CantorG) : ℂ :=
  ∫ y, (f : CantorG → ℂ) y * (g : CantorG → ℂ) (x - y) ∂μG

private lemma rawConv_aestronglyMeasurable (f g : MeasureTheory.Lp ℂ ⊤ μG) :
    AEStronglyMeasurable (rawConv f g) μG := by
  have hm : AEStronglyMeasurable
      (fun p : CantorG × CantorG => (f : CantorG → ℂ) p.2 * (g : CantorG → ℂ) (p.1 - p.2))
      (μG.prod μG) :=
    (Lp.aestronglyMeasurable f).convolution_integrand (ContinuousLinearMap.mul ℂ ℂ)
      (Lp.aestronglyMeasurable g)
  exact hm.integral_prod_right'

private lemma rawConv_norm_le_l1_left (f g : MeasureTheory.Lp ℂ ⊤ μG) (x : CantorG) :
    ‖rawConv f g x‖ ≤ (∫ y, ‖(f : CantorG → ℂ) y‖ ∂μG) * ‖g‖ := by
  have hle : ∀ᵐ y ∂μG, ‖(f : CantorG → ℂ) y * (g : CantorG → ℂ) (x - y)‖ ≤
      ‖(f : CantorG → ℂ) y‖ * ‖g‖ := by
    filter_upwards [(mp_sub_left x).quasiMeasurePreserving.ae (lp_ae_norm_le g)] with y hy
    change ‖(g : CantorG → ℂ) (x - y)‖ ≤ ‖g‖ at hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)
  calc ‖rawConv f g x‖
      ≤ ∫ y, ‖(f : CantorG → ℂ) y * (g : CantorG → ℂ) (x - y)‖ ∂μG :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖(f : CantorG → ℂ) y‖ * ‖g‖ ∂μG :=
        integral_mono_ae (rawConv_integrand_integrable f g x).norm
          ((lp_integrable f).norm.mul_const _) hle
    _ = (∫ y, ‖(f : CantorG → ℂ) y‖ ∂μG) * ‖g‖ := integral_mul_const _ _

private lemma rawConv_norm_le_l1_right (f g : MeasureTheory.Lp ℂ ⊤ μG) (x : CantorG) :
    ‖rawConv f g x‖ ≤ ‖f‖ * (∫ y, ‖(g : CantorG → ℂ) y‖ ∂μG) := by
  have hqmp := (mp_sub_left x).quasiMeasurePreserving
  have hle : ∀ᵐ y ∂μG, ‖(f : CantorG → ℂ) y * (g : CantorG → ℂ) (x - y)‖ ≤
      ‖f‖ * ‖(g : CantorG → ℂ) (x - y)‖ := by
    filter_upwards [lp_ae_norm_le f] with y hy
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hy (norm_nonneg _)
  have hg_meas : AEStronglyMeasurable (fun y => ‖(g : CantorG → ℂ) (x - y)‖) μG :=
    (lp_integrable g).norm.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
  have hg_bd : ∀ᵐ y ∂μG, ‖‖(g : CantorG → ℂ) (x - y)‖‖ ≤ ‖g‖ := by
    filter_upwards [hqmp.ae (lp_ae_norm_le g)] with y hy
    simpa using hy
  have hgi : Integrable (fun y => ‖(g : CantorG → ℂ) (x - y)‖) μG :=
    Integrable.mono' (integrable_const ‖g‖) hg_meas hg_bd
  calc ‖rawConv f g x‖
      ≤ ∫ y, ‖(f : CantorG → ℂ) y * (g : CantorG → ℂ) (x - y)‖ ∂μG :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y, ‖f‖ * ‖(g : CantorG → ℂ) (x - y)‖ ∂μG :=
        integral_mono_ae (rawConv_integrand_integrable f g x).norm
          (hgi.const_mul _) hle
    _ = ‖f‖ * ∫ y, ‖(g : CantorG → ℂ) (x - y)‖ ∂μG := integral_const_mul _ _
    _ = ‖f‖ * ∫ y, ‖(g : CantorG → ℂ) y‖ ∂μG := by
        rw [integral_sub_left_eq_self (fun y => ‖(g : CantorG → ℂ) y‖) μG x]

private lemma rawConv_norm_le (f g : MeasureTheory.Lp ℂ ⊤ μG) (x : CantorG) :
    ‖rawConv f g x‖ ≤ ‖f‖ * ‖g‖ := by
  have hl1 : (∫ y, ‖(f : CantorG → ℂ) y‖ ∂μG) ≤ ‖f‖ := by
    calc ∫ y, ‖(f : CantorG → ℂ) y‖ ∂μG
        ≤ ∫ _ : CantorG, ‖f‖ ∂μG :=
          integral_mono_ae (lp_integrable f).norm (integrable_const _) (lp_ae_norm_le f)
      _ = ‖f‖ := by simp [Measure.real, haarProb_univ]
  exact (rawConv_norm_le_l1_left f g x).trans (mul_le_mul_of_nonneg_right hl1 (norm_nonneg g))

private lemma rawConv_memLp (f g : MeasureTheory.Lp ℂ ⊤ μG) :
    MemLp (rawConv f g) ⊤ μG :=
  memLp_top_of_bound (rawConv_aestronglyMeasurable f g) (‖f‖ * ‖g‖)
    (Eventually.of_forall (rawConv_norm_le f g))

private lemma rawConv_add_right (f g₁ g₂ : MeasureTheory.Lp ℂ ⊤ μG) (x : CantorG) :
    rawConv f (g₁ + g₂) x = rawConv f g₁ x + rawConv f g₂ x := by
  simp only [rawConv]
  have hadd : ∀ᵐ y ∂μG,
      (f : CantorG → ℂ) y * (⇑(g₁ + g₂) : CantorG → ℂ) (x - y) =
        (f : CantorG → ℂ) y * (g₁ : CantorG → ℂ) (x - y) +
        (f : CantorG → ℂ) y * (g₂ : CantorG → ℂ) (x - y) := by
    filter_upwards [(mp_sub_left x).quasiMeasurePreserving.ae (Lp.coeFn_add g₁ g₂)] with y hy
    change (⇑(g₁ + g₂) : CantorG → ℂ) (x - y) = (⇑g₁ + ⇑g₂) (x - y) at hy
    rw [hy, Pi.add_apply, mul_add]
  rw [integral_congr_ae hadd, integral_add
    (rawConv_integrand_integrable f g₁ x) (rawConv_integrand_integrable f g₂ x)]

private lemma rawConv_smul_right (c : ℂ) (f g : MeasureTheory.Lp ℂ ⊤ μG) (x : CantorG) :
    rawConv f (c • g) x = c * rawConv f g x := by
  simp only [rawConv]
  have hsmul : ∀ᵐ y ∂μG,
      (f : CantorG → ℂ) y * (⇑(c • g) : CantorG → ℂ) (x - y) =
        c * ((f : CantorG → ℂ) y * (g : CantorG → ℂ) (x - y)) := by
    filter_upwards [(mp_sub_left x).quasiMeasurePreserving.ae (Lp.coeFn_smul c g)] with y hy
    change (⇑(c • g) : CantorG → ℂ) (x - y) = (c • ⇑g) (x - y) at hy
    rw [hy, Pi.smul_apply, smul_eq_mul]
    ring
  rw [integral_congr_ae hsmul, integral_const_mul]

private lemma rawConv_add_left (f₁ f₂ g : MeasureTheory.Lp ℂ ⊤ μG) (x : CantorG) :
    rawConv (f₁ + f₂) g x = rawConv f₁ g x + rawConv f₂ g x := by
  simp only [rawConv]
  have hadd : ∀ᵐ y ∂μG,
      (⇑(f₁ + f₂) : CantorG → ℂ) y * (g : CantorG → ℂ) (x - y) =
        (f₁ : CantorG → ℂ) y * (g : CantorG → ℂ) (x - y) +
        (f₂ : CantorG → ℂ) y * (g : CantorG → ℂ) (x - y) := by
    filter_upwards [Lp.coeFn_add f₁ f₂] with y hy
    rw [hy, Pi.add_apply, add_mul]
  rw [integral_congr_ae hadd, integral_add
    (rawConv_integrand_integrable f₁ g x) (rawConv_integrand_integrable f₂ g x)]

private lemma rawConv_smul_left (c : ℂ) (f g : MeasureTheory.Lp ℂ ⊤ μG) (x : CantorG) :
    rawConv (c • f) g x = c * rawConv f g x := by
  simp only [rawConv]
  have hsmul : ∀ᵐ y ∂μG,
      (⇑(c • f) : CantorG → ℂ) y * (g : CantorG → ℂ) (x - y) =
        c * ((f : CantorG → ℂ) y * (g : CantorG → ℂ) (x - y)) := by
    filter_upwards [Lp.coeFn_smul c f] with y hy
    rw [hy, Pi.smul_apply, smul_eq_mul]
    ring
  rw [integral_congr_ae hsmul, integral_const_mul]

private noncomputable def lpConvLinear :
    MeasureTheory.Lp ℂ ⊤ μG →ₗ[ℂ] MeasureTheory.Lp ℂ ⊤ μG →ₗ[ℂ] MeasureTheory.Lp ℂ ⊤ μG :=
  { toFun := fun f =>
      { toFun := fun g => (rawConv_memLp f g).toLp (rawConv f g)
        map_add' := fun g₁ g₂ => by
          apply Lp.ext
          have ha : (⇑((rawConv_memLp f g₁).toLp (rawConv f g₁) +
              (rawConv_memLp f g₂).toLp (rawConv f g₂)) : CantorG → ℂ) =ᵐ[μG]
              fun x => rawConv f g₁ x + rawConv f g₂ x :=
            (Lp.coeFn_add _ _).trans
              ((MemLp.coeFn_toLp (rawConv_memLp f g₁)).add
                (MemLp.coeFn_toLp (rawConv_memLp f g₂)))
          have heq : rawConv f (g₁ + g₂) =ᵐ[μG] fun x => rawConv f g₁ x + rawConv f g₂ x :=
            Eventually.of_forall (rawConv_add_right f g₁ g₂)
          exact (MemLp.coeFn_toLp (rawConv_memLp f (g₁ + g₂))).trans (heq.trans ha.symm)
        map_smul' := fun c g => by
          apply Lp.ext
          have hs : (⇑(c • (rawConv_memLp f g).toLp (rawConv f g)) : CantorG → ℂ) =ᵐ[μG]
              fun x => c * rawConv f g x :=
            (Lp.coeFn_smul c _).trans
              ((MemLp.coeFn_toLp (rawConv_memLp f g)).const_smul c)
          have heq : rawConv f (c • g) =ᵐ[μG] fun x => c * rawConv f g x :=
            Eventually.of_forall (rawConv_smul_right c f g)
          exact (MemLp.coeFn_toLp (rawConv_memLp f (c • g))).trans (heq.trans hs.symm) }
    map_add' := fun f₁ f₂ => by
      ext1 g
      apply Lp.ext
      have ha : (⇑((rawConv_memLp f₁ g).toLp (rawConv f₁ g) +
          (rawConv_memLp f₂ g).toLp (rawConv f₂ g)) : CantorG → ℂ) =ᵐ[μG]
          fun x => rawConv f₁ g x + rawConv f₂ g x :=
        (Lp.coeFn_add _ _).trans
          ((MemLp.coeFn_toLp (rawConv_memLp f₁ g)).add
            (MemLp.coeFn_toLp (rawConv_memLp f₂ g)))
      have heq : rawConv (f₁ + f₂) g =ᵐ[μG] fun x => rawConv f₁ g x + rawConv f₂ g x :=
        Eventually.of_forall (rawConv_add_left f₁ f₂ g)
      exact (MemLp.coeFn_toLp (rawConv_memLp (f₁ + f₂) g)).trans (heq.trans ha.symm)
    map_smul' := fun c f => by
      ext1 g
      apply Lp.ext
      have hs : (⇑(c • (rawConv_memLp f g).toLp (rawConv f g)) : CantorG → ℂ) =ᵐ[μG]
          fun x => c * rawConv f g x :=
        (Lp.coeFn_smul c _).trans
          ((MemLp.coeFn_toLp (rawConv_memLp f g)).const_smul c)
      have heq : rawConv (c • f) g =ᵐ[μG] fun x => c * rawConv f g x :=
        Eventually.of_forall (rawConv_smul_left c f g)
      exact (MemLp.coeFn_toLp (rawConv_memLp (c • f) g)).trans (heq.trans hs.symm) }

private noncomputable def cantorConv :
    MeasureTheory.Lp ℂ ⊤ μG →L[ℂ] MeasureTheory.Lp ℂ ⊤ μG →L[ℂ] MeasureTheory.Lp ℂ ⊤ μG :=
  LinearMap.mkContinuous₂ lpConvLinear 1 fun f g => by
    rw [one_mul]
    exact lp_norm_toLp_le (rawConv_memLp f g) (mul_nonneg (norm_nonneg f) (norm_nonneg g))
      (rawConv_norm_le f g)

private lemma cantorConv_isLinftyConvolution :
    OMA.S_mo_240321.IsLinftyConvolution
      (cantorConv :
        MeasureTheory.Lp ℂ ⊤ (OMA.S_mo_240321.haarProb CantorG) →L[ℂ]
          MeasureTheory.Lp ℂ ⊤ (OMA.S_mo_240321.haarProb CantorG) →L[ℂ]
            MeasureTheory.Lp ℂ ⊤ (OMA.S_mo_240321.haarProb CantorG)) :=
  fun f g => MemLp.coeFn_toLp (rawConv_memLp f g)

private lemma norm_cantorConv_le_l1_left (f g : MeasureTheory.Lp ℂ ⊤ μG) :
    ‖cantorConv f g‖ ≤ (∫ y, ‖(f : CantorG → ℂ) y‖ ∂μG) * ‖g‖ :=
  lp_norm_toLp_le (rawConv_memLp f g) (mul_nonneg (l1norm_nonneg f) (norm_nonneg g))
    (rawConv_norm_le_l1_left f g)

private lemma norm_cantorConv_le_l1_right (f g : MeasureTheory.Lp ℂ ⊤ μG) :
    ‖cantorConv f g‖ ≤ ‖f‖ * (∫ y, ‖(g : CantorG → ℂ) y‖ ∂μG) :=
  lp_norm_toLp_le (rawConv_memLp f g) (mul_nonneg (norm_nonneg f) (l1norm_nonneg g))
    (rawConv_norm_le_l1_right f g)

private lemma hahn_banach_separate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Submodule ℂ E) (x : E) (hx : ∀ y ∈ S, (1 : ℝ) ≤ ‖x - y‖) :
    ∃ n : StrongDual ℂ E, n x = 1 ∧ ∀ y ∈ S, n y = 0 := by
  let φ : S × ℂ →ₗ[ℂ] E :=
    { toFun := fun p => (p.1 : E) + p.2 • x
      map_add' := fun p q => by simp [add_smul]; abel
      map_smul' := fun c p => by simp [smul_add, mul_smul] }
  have hφ_inj : Function.Injective φ := by
    intro p q hpq
    have h1 : (p.1 : E) + p.2 • x = (q.1 : E) + q.2 • x := hpq
    have hsub : (p.1 : E) - (q.1 : E) = (q.2 - p.2) • x := by
      rw [sub_smul]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (q.2 • x)]; exact h1)
    by_cases hc : q.2 - p.2 = 0
    · have h2 : p.2 = q.2 := (sub_eq_zero.mp hc).symm
      rw [hc, zero_smul, sub_eq_zero] at hsub
      exact Prod.ext (Subtype.ext hsub) h2
    · have hxmem : x ∈ S := by
        have hmem : (q.2 - p.2)⁻¹ • ((p.1 : E) - (q.1 : E)) ∈ S :=
          S.smul_mem _ (S.sub_mem p.1.2 q.1.2)
        simpa [hsub, smul_smul, inv_mul_cancel₀ hc] using hmem
      have hbad := hx x hxmem
      rw [sub_self, norm_zero] at hbad
      linarith
  let e := LinearEquiv.ofInjective φ hφ_inj
  let f₀ : LinearMap.range φ →ₗ[ℂ] ℂ := (LinearMap.snd ℂ S ℂ).comp e.symm.toLinearMap
  have hf₀_bound : ∀ z : LinearMap.range φ, ‖f₀ z‖ ≤ 1 * ‖z‖ := by
    intro z
    obtain ⟨⟨y, c⟩, hyc⟩ := z.2
    have hze : z = e (y, c) := Subtype.ext hyc.symm
    have hval : f₀ z = c := by simp [f₀, hze]
    rw [hval, one_mul]
    by_cases hc : c = 0
    · simp [hc]
    · have hmem : -(c⁻¹ • (y : E)) ∈ S := S.neg_mem (S.smul_mem _ y.2)
      have hdist := hx (-(c⁻¹ • (y : E))) hmem
      have hnorm : ‖z‖ = ‖c‖ * ‖x - (-(c⁻¹ • (y : E)))‖ := by
        change ‖(z : E)‖ = ‖c‖ * ‖x - (-(c⁻¹ • (y : E)))‖
        have hz_eq : (z : E) = (y : E) + c • x := hyc.symm
        rw [hz_eq]
        have hfact : (y : E) + c • x = c • (x - (-(c⁻¹ • (y : E)))) := by
          simp [smul_add, smul_smul, mul_inv_cancel₀ hc, add_comm]
        rw [hfact, norm_smul]
      rw [hnorm]
      exact le_mul_of_one_le_right (norm_nonneg c) hdist
  obtain ⟨n, hn_ext, _⟩ :=
    exists_extension_norm_eq (LinearMap.range φ) (f₀.mkContinuous 1 hf₀_bound)
  refine ⟨n, ?_, ?_⟩
  · have hx_mem : x ∈ LinearMap.range φ := ⟨(0, 1), by simp [φ]⟩
    have h1 := hn_ext ⟨x, hx_mem⟩
    have hxe : (⟨x, hx_mem⟩ : LinearMap.range φ) = e (0, 1) := Subtype.ext (by simp [φ, e])
    simpa [f₀, hxe] using h1
  · intro y hy
    have hy_mem : y ∈ LinearMap.range φ := ⟨(⟨y, hy⟩, 0), by simp [φ]⟩
    have h1 := hn_ext ⟨y, hy_mem⟩
    have hye : (⟨y, hy_mem⟩ : LinearMap.range φ) = e (⟨y, hy⟩, 0) :=
      Subtype.ext (by simp [φ, e])
    simpa [f₀, hye] using h1

private lemma cantorConv_not_withoutOrder :
    ¬ OMA.S_mo_240321.IsWithoutOrder
      (fun m n => OMA.S_mo_240321.firstArensProduct cantorConv m n) := by
  let A := MeasureTheory.Lp ℂ ⊤ μG
  let L1 (f : A) : ℝ := ∫ y, ‖(f : CantorG → ℂ) y‖ ∂μG
  let S : Submodule ℂ (StrongDual ℂ A) :=
    { carrier := { ψ | ∃ C : ℝ, ∀ f : A, ‖ψ f‖ ≤ C * L1 f }
      zero_mem' := ⟨0, fun f => by simp⟩
      add_mem' := by
        rintro ψ₁ ψ₂ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
        refine ⟨C₁ + C₂, fun f => ?_⟩
        calc ‖(ψ₁ + ψ₂) f‖ = ‖ψ₁ f + ψ₂ f‖ := rfl
          _ ≤ ‖ψ₁ f‖ + ‖ψ₂ f‖ := norm_add_le _ _
          _ ≤ C₁ * L1 f + C₂ * L1 f := add_le_add (hC₁ f) (hC₂ f)
          _ = (C₁ + C₂) * L1 f := (add_mul C₁ C₂ _).symm
      smul_mem' := by
        rintro c ψ ⟨C, hC⟩
        refine ⟨‖c‖ * C, fun f => ?_⟩
        calc ‖(c • ψ) f‖ = ‖c * ψ f‖ := by simp
          _ = ‖c‖ * ‖ψ f‖ := norm_mul _ _
          _ ≤ ‖c‖ * (C * L1 f) := mul_le_mul_of_nonneg_left (hC f) (norm_nonneg c)
          _ = (‖c‖ * C) * L1 f := (mul_assoc _ _ _).symm }
  let toLp : C(CantorG, ℂ) →L[ℂ] A := ContinuousMap.toLp ⊤ μG ℂ
  have htoLp_inj : Function.Injective toLp := ContinuousMap.toLp_injective μG
  let eC := LinearEquiv.ofInjective toLp.toLinearMap htoLp_inj
  let δ₀_lin : LinearMap.range toLp.toLinearMap →ₗ[ℂ] ℂ :=
    { toFun := fun z => (eC.symm z) 0
      map_add' := fun z₁ z₂ => by simp
      map_smul' := fun c z => by simp }
  have hδ₀_bound : ∀ z : LinearMap.range toLp.toLinearMap, ‖δ₀_lin z‖ ≤ 1 * ‖z‖ := by
    intro z
    rw [one_mul]
    let g : C(CantorG, ℂ) := eC.symm z
    have hzg : (z : A) = toLp g := congrArg Subtype.val (eC.apply_symm_apply z).symm
    have hae1 : (toLp g : CantorG → ℂ) =ᵐ[μG] g := ContinuousMap.coeFn_toLp μG g
    have hae2 : ∀ᵐ x ∂μG, ‖(toLp g : CantorG → ℂ) x‖ ≤ ‖toLp g‖ := lp_ae_norm_le (toLp g)
    have hae3 : ∀ᵐ x ∂μG, ‖g x‖ ≤ ‖z‖ := by
      filter_upwards [hae1, hae2] with x hx1 hx2
      rw [← hx1]
      change ‖(toLp g : CantorG → ℂ) x‖ ≤ ‖(z : A)‖
      exact hx2.trans (le_of_eq (congrArg norm hzg.symm))
    by_contra hlt
    rw [not_le] at hlt
    let U : Set CantorG := { x | ‖z‖ < ‖g x‖ }
    have hUopen : IsOpen U := isOpen_lt continuous_const g.continuous.norm
    have h0U : (0 : CantorG) ∈ U := hlt
    have hUpos : 0 < μG U := hUopen.measure_pos μG ⟨0, h0U⟩
    have hle_zero : μG U = 0 :=
      measure_mono_null (fun x (hx : x ∈ U) => not_le.mpr hx) (ae_iff.mp hae3)
    exact hUpos.ne' hle_zero
  obtain ⟨φ₀, hφ₀_ext, _⟩ :=
    exists_extension_norm_eq (LinearMap.range toLp.toLinearMap) (δ₀_lin.mkContinuous 1 hδ₀_bound)
  have hφ₀_apply : ∀ g : C(CantorG, ℂ), φ₀ (toLp g) = g 0 := by
    intro g
    have hg_mem : toLp g ∈ LinearMap.range toLp.toLinearMap := ⟨g, rfl⟩
    have h1 := hφ₀_ext ⟨toLp g, hg_mem⟩
    have hge : eC.symm ⟨toLp g, hg_mem⟩ = g :=
      eC.symm_apply_eq.mpr (Subtype.ext rfl)
    simpa [δ₀_lin, hge] using h1
  have hsep : ∀ ψ ∈ S, (1 : ℝ) ≤ ‖φ₀ - ψ‖ := by
    rintro ψ ⟨C, hC⟩
    let U : ℕ → Set CantorG := fun k => { x | ∀ i < k, x i = 0 }
    have hU_clopen : ∀ k, IsClopen (U k) := fun k => by
      have hU_eq : U k = ⋂ i ∈ Finset.range k, (fun x : CantorG => x i) ⁻¹' {0} := by
        ext x
        simp [U]
      rw [hU_eq]
      exact isClopen_biInter_finset fun i _ =>
        (isClopen_discrete {0}).preimage (continuous_apply i)
    let fk : ℕ → C(CantorG, ℂ) := fun k =>
      { toFun := fun x => if x ∈ U k then 1 else 0
        continuous_toFun := by
          refine continuous_iff_continuousAt.mpr fun x => ?_
          by_cases hx : x ∈ U k
          · have hmem : U k ∈ 𝓝 x := (hU_clopen k).isOpen.mem_nhds hx
            refine ContinuousAt.congr (continuousAt_const (y := (1 : ℂ))) ?_
            filter_upwards [hmem] with y hy
            simp [hy]
          · have hmem : (U k)ᶜ ∈ 𝓝 x := (hU_clopen k).isClosed.isOpen_compl.mem_nhds hx
            refine ContinuousAt.congr (continuousAt_const (y := (0 : ℂ))) ?_
            filter_upwards [hmem] with y hy
            have hy' : y ∉ U k := hy
            simp [hy'] }
    have hfk_norm : ∀ k, ‖toLp (fk k)‖ ≤ 1 := fun k => by
      have hae : ∀ᵐ x ∂μG, ‖(toLp (fk k) : CantorG → ℂ) x‖ ≤ 1 := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) μG (fk k)] with x hx
        rw [hx]
        by_cases hxU : x ∈ U k <;> simp [fk, hxU]
      simpa [MeasureTheory.measureUnivNNReal, haarProb_univ] using
        Lp.norm_le_of_ae_bound zero_le_one hae
    have hfk_L1 : ∀ k, L1 (toLp (fk k)) = (μG (U k)).toReal := fun k => by
      have hae : (fun y => ‖(toLp (fk k) : CantorG → ℂ) y‖) =ᵐ[μG]
          (U k).indicator (fun _ => (1 : ℝ)) := by
        filter_upwards [ContinuousMap.coeFn_toLp (p := ⊤) (𝕜 := ℂ) μG (fk k)] with y hy
        rw [hy]
        by_cases hyU : y ∈ U k <;> simp [fk, hyU]
      dsimp only [L1]
      rw [integral_congr_ae hae, integral_indicator (hU_clopen k).isOpen.measurableSet]
      simp [Measure.real]
    have hU_tendsto : Tendsto (fun k => (μG (U k)).toReal) atTop (𝓝 0) := by
      have hiInter : (⋂ k : ℕ, U k) = ({0} : Set CantorG) := by
        ext x
        simp only [Set.mem_iInter, Set.mem_singleton_iff, U, funext_iff]
        exact ⟨fun h i => h (i + 1) i (Nat.lt_succ_self i), fun h k i _ => h i⟩
      have hanti : Antitone U := fun a b hab x hx i hi => hx i (lt_of_lt_of_le hi hab)
      have hmeas := tendsto_measure_iInter_atTop
        (fun k => (hU_clopen k).isOpen.measurableSet.nullMeasurableSet)
        hanti ⟨0, measure_ne_top μG _⟩
      rw [hiInter, haarProb_singleton_zero] at hmeas
      exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas
    have hbound : ∀ k, 1 - C * (μG (U k)).toReal ≤ ‖φ₀ - ψ‖ := fun k => by
      have hfk0 : (fk k) 0 = 1 := by simp [fk, U]
      have hval1 : φ₀ (toLp (fk k)) = 1 := by rw [hφ₀_apply, hfk0]
      have hval2 : ‖ψ (toLp (fk k))‖ ≤ C * (μG (U k)).toReal := by
        rw [← hfk_L1 k]
        exact hC (toLp (fk k))
      have htri : 1 - ‖ψ (toLp (fk k))‖ ≤ ‖(φ₀ - ψ) (toLp (fk k))‖ := by
        calc 1 - ‖ψ (toLp (fk k))‖
            = ‖φ₀ (toLp (fk k))‖ - ‖ψ (toLp (fk k))‖ := by rw [hval1, norm_one]
          _ ≤ ‖φ₀ (toLp (fk k)) - ψ (toLp (fk k))‖ := norm_sub_norm_le _ _
          _ = ‖(φ₀ - ψ) (toLp (fk k))‖ := rfl
      have hdiff : 1 - C * (μG (U k)).toReal ≤ ‖(φ₀ - ψ) (toLp (fk k))‖ := by linarith
      calc 1 - C * (μG (U k)).toReal
          ≤ ‖(φ₀ - ψ) (toLp (fk k))‖ := hdiff
        _ ≤ ‖φ₀ - ψ‖ * ‖toLp (fk k)‖ := (φ₀ - ψ).le_opNorm _
        _ ≤ ‖φ₀ - ψ‖ * 1 := mul_le_mul_of_nonneg_left (hfk_norm k) (norm_nonneg _)
        _ = ‖φ₀ - ψ‖ := mul_one _
    have hlim : Tendsto (fun k => 1 - C * (μG (U k)).toReal) atTop (𝓝 (1 - C * 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.mul hU_tendsto)
    simpa using le_of_tendsto hlim (Eventually.of_forall hbound)
  obtain ⟨n, hn_one, hn_zero⟩ := hahn_banach_separate S φ₀ hsep
  have hn_ne : n ≠ 0 := by
    intro h0
    rw [h0] at hn_one
    norm_num at hn_one
  let step1 : StrongDual ℂ A →L[ℂ] A →L[ℂ] StrongDual ℂ A :=
    ((ContinuousLinearMap.compL ℂ A A ℂ).flip.comp cantorConv).flip
  have hstep1_mem : ∀ (φ : StrongDual ℂ A) (a : A), step1 φ a ∈ S := by
    intro φ a
    refine ⟨‖φ‖ * ‖a‖, fun b => ?_⟩
    change ‖φ (cantorConv a b)‖ ≤ (‖φ‖ * ‖a‖) * L1 b
    calc ‖φ (cantorConv a b)‖
        ≤ ‖φ‖ * ‖cantorConv a b‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * (‖a‖ * L1 b) :=
          mul_le_mul_of_nonneg_left (norm_cantorConv_le_l1_right a b) (norm_nonneg φ)
      _ = (‖φ‖ * ‖a‖) * L1 b := (mul_assoc _ _ _).symm
  have hstep1_norm : ∀ (φ : StrongDual ℂ A) (a : A), ‖step1 φ a‖ ≤ ‖φ‖ * L1 a := by
    intro φ a
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg φ) (l1norm_nonneg a)) ?_
    intro b
    change ‖φ (cantorConv a b)‖ ≤ (‖φ‖ * L1 a) * ‖b‖
    calc ‖φ (cantorConv a b)‖
        ≤ ‖φ‖ * ‖cantorConv a b‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * (L1 a * ‖b‖) :=
          mul_le_mul_of_nonneg_left (norm_cantorConv_le_l1_left a b) (norm_nonneg φ)
      _ = (‖φ‖ * L1 a) * ‖b‖ := (mul_assoc _ _ _).symm
  have hleft : ∀ m : StrongDual ℂ (StrongDual ℂ A),
      OMA.S_mo_240321.firstArensProduct cantorConv n m = 0 := by
    intro m
    ext φ
    have hmem : ((ContinuousLinearMap.compL ℂ A (StrongDual ℂ A) ℂ m).comp step1) φ ∈ S := by
      refine ⟨‖m‖ * ‖φ‖, fun a => ?_⟩
      change ‖m (step1 φ a)‖ ≤ (‖m‖ * ‖φ‖) * L1 a
      calc ‖m (step1 φ a)‖
          ≤ ‖m‖ * ‖step1 φ a‖ := m.le_opNorm _
        _ ≤ ‖m‖ * (‖φ‖ * L1 a) :=
            mul_le_mul_of_nonneg_left (hstep1_norm φ a) (norm_nonneg m)
        _ = (‖m‖ * ‖φ‖) * L1 a := (mul_assoc _ _ _).symm
    exact hn_zero _ hmem
  have hright : ∀ m : StrongDual ℂ (StrongDual ℂ A),
      OMA.S_mo_240321.firstArensProduct cantorConv m n = 0 := by
    intro m
    ext φ
    have hzero : ((ContinuousLinearMap.compL ℂ A (StrongDual ℂ A) ℂ n).comp step1) φ = 0 := by
      ext a
      exact hn_zero _ (hstep1_mem φ a)
    change m (((ContinuousLinearMap.compL ℂ A (StrongDual ℂ A) ℂ n).comp step1) φ) = 0
    rw [hzero, map_zero]
  rintro (h1 | h2)
  · exact hn_ne (h1 n hleft)
  · exact hn_ne (h2 n hright)

end OMA.P_mo_240321

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240321.main) := by
  intro hmain
  exact OMA.P_mo_240321.cantorConv_not_withoutOrder
    (hmain OMA.P_mo_240321.CantorG OMA.P_mo_240321.cantorConv
      OMA.P_mo_240321.cantorConv_isLinftyConvolution)
