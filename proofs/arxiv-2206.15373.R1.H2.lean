-- Credit: @GusEllerm
import OMAReductions.R_arxiv_2206_15373_R1
import Mathlib

namespace OMA.P_arxiv_2206_15373_R1_H2

open MeasureTheory Filter Topology Matrix
open scoped RealInnerProductSpace FourierTransform SchwartzMap BigOperators

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Space := E4 × E4

private noncomputable def zVec {n : ℕ} (k : Fin n → ℤ) : E n :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

private def consIntEquiv (n : ℕ) : (ℤ × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) where
  toFun p := Fin.cons p.1 p.2
  invFun k := (k 0, fun i => k i.succ)
  left_inv := fun ⟨a, b⟩ => by ext <;> simp
  right_inv k := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

/-! ### Part 1: Schwartz decay and summability on `EuclideanSpace ℝ (Fin n)` -/

private lemma schwartz_decay_pow {n : ℕ} (g : 𝓢(E n, ℂ)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E n, ‖g x‖ ≤ C / (1 + ‖x‖) ^ k := by
  let C : ℝ := 2 ^ k * (Finset.Iic (k, 0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) g
  refine ⟨C, by positivity, fun x => ?_⟩
  have hpos : 0 < (1 + ‖x‖) ^ k := by positivity
  rw [le_div_iff₀ hpos, mul_comm]
  have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, 0)) le_rfl le_rfl g x
  rwa [norm_iteratedFDeriv_zero] at h

private lemma schwartz_prod_decay {n : ℕ} (g : 𝓢(E n, ℂ)) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E n, ‖g x‖ ≤ C / ∏ i : Fin n, (1 + |x i|) ^ r := by
  obtain ⟨C, hC, hg⟩ := schwartz_decay_pow g (n * r)
  refine ⟨C, hC, fun x => (hg x).trans ?_⟩
  have hprod_pos : 0 < ∏ i : Fin n, (1 + |x i|) ^ r :=
    Finset.prod_pos fun i _ => by positivity
  have hprod_le : ∏ i : Fin n, (1 + |x i|) ^ r ≤ (1 + ‖x‖) ^ (n * r) := by
    calc ∏ i : Fin n, (1 + |x i|) ^ r
        ≤ ∏ _i : Fin n, (1 + ‖x‖) ^ r := by
          refine Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => ?_)
          gcongr
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      _ = ((1 + ‖x‖) ^ r) ^ n := by simp
      _ = (1 + ‖x‖) ^ (n * r) := by rw [← pow_mul, mul_comm]
  exact div_le_div_of_nonneg_left hC hprod_pos hprod_le

private lemma summable_inv_one_add_abs_sq :
    Summable (fun k : ℤ => ((1 + |(k : ℝ)|) ^ 2)⁻¹) := by
  have hbase : Summable (fun k : ℤ => |(k : ℝ)| ^ (-2 : ℝ)) := by
    simpa using Real.summable_abs_int_rpow one_lt_two
  have hite : Summable (fun k : ℤ => if k = 0 then (1 : ℝ) else |(k : ℝ)| ^ (-2 : ℝ)) := by
    refine hbase.congr_cofinite ?_
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_singleton (0 : ℤ)).subset fun k hk => ?_
    simp only [Set.mem_singleton_iff] at hk ⊢
    by_contra hne
    exact hk (by simp [hne])
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hite
  split_ifs with hk
  · subst hk; norm_num
  · have hkpos : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
    have hle : |(k : ℝ)| ^ (2 : ℕ) ≤ (1 + |(k : ℝ)|) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    have hrpow : |(k : ℝ)| ^ (-2 : ℝ) = (|(k : ℝ)| ^ (2 : ℕ))⁻¹ := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg _),
        Real.rpow_natCast]
    rw [hrpow]
    exact inv_anti₀ (pow_pos hkpos 2) hle

private lemma summable_prod_inv_sq :
    ∀ n : ℕ, Summable (fun k : Fin n → ℤ => (∏ i : Fin n, (1 + |(k i : ℝ)|) ^ 2)⁻¹)
  | 0 => (hasSum_fintype _).summable
  | n + 1 => by
    rw [← (consIntEquiv n).summable_iff]
    have hmul := Summable.mul_of_nonneg summable_inv_one_add_abs_sq (summable_prod_inv_sq n)
      (fun _ => by positivity) (fun _ => by positivity)
    refine hmul.congr fun p => ?_
    change ((1 + |(p.1 : ℝ)|) ^ 2)⁻¹ * (∏ i : Fin n, (1 + |(p.2 i : ℝ)|) ^ 2)⁻¹ =
      (∏ i : Fin (n + 1), (1 + |((consIntEquiv n p) i : ℝ)|) ^ 2)⁻¹
    rw [Fin.prod_univ_succ, mul_inv]
    rfl

private lemma schwartz_summable_int {n : ℕ} (g : 𝓢(E n, ℂ)) :
    Summable (fun k : Fin n → ℤ => g (zVec k)) := by
  obtain ⟨C, _, hg⟩ := schwartz_prod_decay g 2
  refine Summable.of_norm_bounded ((summable_prod_inv_sq n).mul_left C) fun k => ?_
  simpa [zVec, div_eq_mul_inv] using hg (zVec k)

private lemma integrable_inv_one_add_abs_pow4 :
    Integrable (fun t : ℝ => ((1 + |t|) ^ 4)⁻¹) := by
  have hshift : IntegrableOn (fun t : ℝ => t ^ (-4 : ℝ)) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have h1 : IntegrableOn (fun t : ℝ => (1 + t) ^ (-4 : ℝ)) (Set.Ioi (0 : ℝ)) := by
    have hmp := measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ)
    have h := (hmp.integrableOn_comp_preimage (measurableEmbedding_addLeft (1 : ℝ))
      (s := Set.Ioi (1 : ℝ))).mpr hshift
    have hpre : (fun t : ℝ => 1 + t) ⁻¹' Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext t; simp
    simpa [Function.comp_def, hpre] using h
  have hpos_ioi : IntegrableOn (fun t : ℝ => ((1 + |t|) ^ 4)⁻¹) (Set.Ioi (0 : ℝ)) := by
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have ht0 : 0 ≤ t := le_of_lt ht
    dsimp only
    rw [abs_of_nonneg ht0, show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by linarith), Real.rpow_natCast]
  have hpos : IntegrableOn (fun t : ℝ => ((1 + |t|) ^ 4)⁻¹) (Set.Ici (0 : ℝ)) :=
    hpos_ioi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hneg : IntegrableOn (fun t : ℝ => ((1 + |t|) ^ 4)⁻¹) (Set.Iic (0 : ℝ)) := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have h := (hmp.integrableOn_comp_preimage measurableEmbedding_neg (s := Set.Ici (0 : ℝ))).mpr hpos
    have hpre : (fun t : ℝ => -t) ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by
      ext t; simp
    simpa [Function.comp_def, hpre, abs_neg] using h
  have hunion : IntegrableOn (fun t : ℝ => ((1 + |t|) ^ 4)⁻¹) (Set.Iic 0 ∪ Set.Ici 0) :=
    hneg.union hpos
  rwa [Set.Iic_union_Ici, integrableOn_univ] at hunion

private lemma integrable_prod_inv_pow4_pi :
    ∀ n : ℕ, Integrable (fun y : Fin n → ℝ => (∏ i : Fin n, (1 + |y i|) ^ 4)⁻¹)
  | 0 => by
    have hfin : IsFiniteMeasure (volume : Measure (Fin 0 → ℝ)) := by
      rw [Measure.volume_pi_eq_dirac 0]; infer_instance
    simp only [Finset.univ_eq_empty, Finset.prod_empty, inv_one]
    exact integrable_const (1 : ℝ)
  | n + 1 => by
    have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hprod : Integrable (fun p : ℝ × (Fin n → ℝ) =>
        ((1 + |p.1|) ^ 4)⁻¹ * (∏ i : Fin n, (1 + |p.2 i|) ^ 4)⁻¹) :=
      integrable_inv_one_add_abs_pow4.mul_prod (integrable_prod_inv_pow4_pi n)
    have hcomp := (hmp.integrable_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).measurableEmbedding).mpr hprod
    refine hcomp.congr (Filter.Eventually.of_forall fun y => ?_)
    change ((1 + |y 0|) ^ 4)⁻¹ * (∏ i : Fin n, (1 + |y i.succ|) ^ 4)⁻¹ =
      (∏ i : Fin (n + 1), (1 + |y i|) ^ 4)⁻¹
    rw [Fin.prod_univ_succ, mul_inv]

private lemma integrable_prod_inv_pow4 (n : ℕ) :
    Integrable (fun y : E n => (∏ i : Fin n, (1 + |y i|) ^ 4)⁻¹) := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  exact (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding).mpr
    (integrable_prod_inv_pow4_pi n)

/-! ### Part 2: Splitting `E (n + 1)` as `ℝ × E n` and `n`-dimensional Poisson summation -/

private noncomputable def consE (n : ℕ) : (ℝ × E n) ≃L[ℝ] E (n + 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 (Fin.cons p.1 p.2.ofLp)
      invFun := fun x => (x 0, WithLp.toLp 2 (fun i => x i.succ))
      left_inv := fun ⟨t, y⟩ => by
        ext
        · simp
        · simp
      right_inv := fun x => by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp
      map_add' := fun ⟨t₁, y₁⟩ ⟨t₂, y₂⟩ => by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp
      map_smul' := fun c ⟨t, y⟩ => by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp }

private lemma consE_apply_zero {n : ℕ} (t : ℝ) (y : E n) :
    consE n (t, y) 0 = t := by
  simp [consE]

private lemma consE_apply_succ {n : ℕ} (t : ℝ) (y : E n) (i : Fin n) :
    consE n (t, y) i.succ = y i := by
  simp [consE]

private lemma consE_inner {n : ℕ} (t u : ℝ) (y z : E n) :
    ⟪consE n (t, y), consE n (u, z)⟫ = t * u + ⟪y, z⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
    Fin.sum_univ_succ, consE_apply_zero, consE_apply_succ, mul_comm]

private lemma consE_measurePreserving (n : ℕ) :
    MeasurePreserving (consE n) := by
  have h1 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (@WithLp.ofLp 2 (Fin n → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ))
      (PiLp.volume_preserving_ofLp (Fin n))
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have h3 : MeasurePreserving (@WithLp.toLp 2 (Fin (n + 1) → ℝ)) :=
    PiLp.volume_preserving_toLp (Fin (n + 1))
  have hcomp := (h3.comp h2).comp h1
  refine hcomp.congr (consE n).continuous.measurable
    (Filter.Eventually.of_forall fun p : ℝ × E n => ?_)
  ext i
  refine Fin.cases ?_ ?_ i <;> simp [consE, MeasurableEquiv.piFinSuccAbove]

private noncomputable def sliceSchwartz {n : ℕ} (g : 𝓢(E (n + 1), ℂ)) (t : ℝ) : 𝓢(E n, ℂ) :=
  let L : E n →L[ℝ] E (n + 1) :=
    (consE n).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ (E n))
  let h : E n → E (n + 1) := fun y => L y + consE n (t, 0)
  have hh_temp : h.HasTemperateGrowth :=
    L.hasTemperateGrowth.add (Function.HasTemperateGrowth.const _)
  have hh_upper : ∃ (k : ℕ) (C : ℝ), ∀ y : E n, ‖y‖ ≤ C * (1 + ‖h y‖) ^ k := by
    refine ⟨1, 1, fun y => ?_⟩
    have hle : ‖y‖ ≤ ‖h y‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      rw [Fin.sum_univ_succ]
      have h0 : 0 ≤ ‖h y 0‖ ^ 2 := by positivity
      have htail : ∑ i : Fin n, ‖h y i.succ‖ ^ 2 = ∑ i : Fin n, ‖y i‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have : h y i.succ = y i := by simp [h, L, consE]
        rw [this]
      linarith
    linarith
  SchwartzMap.compCLM ℂ hh_temp hh_upper g

private lemma sliceSchwartz_apply {n : ℕ} (g : 𝓢(E (n + 1), ℂ)) (t : ℝ) (y : E n) :
    sliceSchwartz g t y = g (consE n (t, y)) := by
  change g (consE n (0, y) + consE n (t, 0)) = g (consE n (t, y))
  congr 1
  rw [← map_add]
  congr 1
  ext <;> simp

private lemma isBigO_of_inv_one_add_abs_pow4 {f : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ t : ℝ, ‖f t‖ ≤ C / (1 + |t|) ^ 4) :
    f =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  rw [Filter.Eventually, cocompact_eq_atBot_atTop, Filter.mem_sup]
  have hbound : ∀ t : ℝ, 1 ≤ |t| → ‖f t‖ ≤ C * ‖|t| ^ (-2 : ℝ)‖ := by
    intro t ht
    have hrpow : ‖|t| ^ (-2 : ℝ)‖ = (|t| ^ (2 : ℕ))⁻¹ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg t),
        Real.rpow_natCast]
    rw [hrpow, ← div_eq_mul_inv]
    refine (hf t).trans (div_le_div_of_nonneg_left hC (by positivity) ?_)
    have h1 : |t| ^ 2 ≤ |t| ^ 4 := by
      have : 1 ≤ |t| ^ 2 := one_le_pow₀ ht
      nlinarith
    have h2 : |t| ^ 4 ≤ (1 + |t|) ^ 4 := pow_le_pow_left₀ (abs_nonneg t) (by linarith) 4
    linarith
  constructor
  · filter_upwards [Filter.Iic_mem_atBot (-1 : ℝ)] with t ht
    have ht' : t ≤ -1 := ht
    apply hbound t
    rw [abs_of_nonpos (by linarith)]; linarith
  · filter_upwards [Filter.Ici_mem_atTop (1 : ℝ)] with t ht
    have ht' : 1 ≤ t := ht
    apply hbound t
    rw [abs_of_nonneg (by linarith)]; exact ht'

private noncomputable def partialFourier {n : ℕ} (g : 𝓢(E (n + 1), ℂ))
    (m : Fin n → ℤ) (t : ℝ) : ℂ :=
  ∫ y : E n, 𝐞 (-⟪y, zVec m⟫) • g (consE n (t, y))

private lemma partialFourier_fourier_eq {n : ℕ} (g : 𝓢(E (n + 1), ℂ))
    (m : Fin n → ℤ) (u : ℝ) :
    𝓕 (partialFourier g m) u = (𝓕 g) (consE n (u, zVec m)) := by
  rw [Real.fourier_real_eq, SchwartzMap.fourier_coe, Real.fourier_eq]
  have hmp := consE_measurePreserving n
  have hcomp_int : Integrable (fun p : ℝ × E n =>
      𝐞 (-⟪consE n p, consE n (u, zVec m)⟫) • g (consE n p)) := by
    have hFint : Integrable (fun x : E (n + 1) => 𝐞 (-⟪x, consE n (u, zVec m)⟫) • g x) :=
      (Real.fourierIntegral_convergent_iff _).mpr g.integrable
    exact (hmp.integrable_comp_emb (consE n).toHomeomorph.measurableEmbedding).mpr hFint
  calc ∫ t : ℝ, 𝐞 (-(t * u)) • partialFourier g m t
      = ∫ t : ℝ, ∫ y : E n, (𝐞 (-(t * u)) : ℂ) * ((𝐞 (-⟪y, zVec m⟫) : ℂ) * g (consE n (t, y))) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        simp only [partialFourier, Circle.smul_def]
        exact (integral_const_mul (𝐞 (-(t * u)) : ℂ) _).symm
    _ = ∫ t : ℝ, ∫ y : E n, 𝐞 (-⟪consE n (t, y), consE n (u, zVec m)⟫) • g (consE n (t, y)) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [Circle.smul_def, ← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul,
          consE_inner, neg_add, smul_eq_mul]
    _ = ∫ p : ℝ × E n, 𝐞 (-⟪consE n p, consE n (u, zVec m)⟫) • g (consE n p) :=
        (integral_prod _ hcomp_int).symm
    _ = ∫ x : E (n + 1), 𝐞 (-⟪x, consE n (u, zVec m)⟫) • g x := by
        simpa using hmp.integral_comp (consE n).toHomeomorph.measurableEmbedding
          (fun x : E (n + 1) => 𝐞 (-⟪x, consE n (u, zVec m)⟫) • g x)

private lemma partialFourier_props {n : ℕ} (g : 𝓢(E (n + 1), ℂ)) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ m, Continuous (partialFourier g m)) ∧
      (∀ m t, ‖partialFourier g m t‖ ≤ C₁ / (1 + |t|) ^ 4) ∧
      (∀ m u, ‖𝓕 (partialFourier g m) u‖ ≤ C₂ / ((1 + |u|) ^ 4 * ∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 4)) ∧
      (∀ m t, ‖partialFourier g m t‖ ≤
        (C₂ * ∫ u : ℝ, ((1 + |u|) ^ 4)⁻¹) / ∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 4) := by
  obtain ⟨A₁, hA₁, hg_dec⟩ := schwartz_prod_decay g 4
  obtain ⟨A₂, hA₂, hFg_dec⟩ := schwartz_prod_decay (𝓕 g) 4
  have hI₁_int : Integrable (fun y : E n => (∏ i : Fin n, (1 + |y i|) ^ 4)⁻¹) :=
    integrable_prod_inv_pow4 n
  let I₁ : ℝ := ∫ y : E n, (∏ i : Fin n, (1 + |y i|) ^ 4)⁻¹
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ => by positivity
  have hg_cons_bound : ∀ t : ℝ, ∀ y : E n,
      ‖g (consE n (t, y))‖ ≤ A₁ / ((1 + |t|) ^ 4 * ∏ i : Fin n, (1 + |y i|) ^ 4) := by
    intro t y
    have h := hg_dec (consE n (t, y))
    rw [Fin.prod_univ_succ] at h
    simpa [consE_apply_zero, consE_apply_succ] using h
  have hcont : ∀ m : Fin n → ℤ, Continuous (partialFourier g m) := by
    intro m
    refine MeasureTheory.continuous_of_dominated (bound := fun y : E n =>
        A₁ * (∏ i : Fin n, (1 + |y i|) ^ 4)⁻¹) ?_ ?_ (hI₁_int.const_mul A₁) ?_
    · intro t
      exact ((Real.continuous_fourierChar.comp (continuous_inner.comp
        (continuous_id.prodMk continuous_const)).neg).smul
        (g.continuous.comp ((consE n).continuous.comp
          (continuous_const.prodMk continuous_id)))).aestronglyMeasurable
    · intro t
      filter_upwards with y
      rw [Circle.norm_smul]
      have h := hg_cons_bound t y
      have h1 : (1 : ℝ) ≤ (1 + |t|) ^ 4 := one_le_pow₀ (by linarith [abs_nonneg t])
      have hden : ∏ i : Fin n, (1 + |y i|) ^ 4 ≤
          (1 + |t|) ^ 4 * ∏ i : Fin n, (1 + |y i|) ^ 4 := by
        have hp : 0 ≤ ∏ i : Fin n, (1 + |y i|) ^ 4 := Finset.prod_nonneg fun _ _ => by positivity
        nlinarith
      calc ‖g (consE n (t, y))‖
          ≤ A₁ / ((1 + |t|) ^ 4 * ∏ i : Fin n, (1 + |y i|) ^ 4) := h
        _ ≤ A₁ / ∏ i : Fin n, (1 + |y i|) ^ 4 :=
            div_le_div_of_nonneg_left hA₁ (Finset.prod_pos fun _ _ => by positivity) hden
        _ = A₁ * (∏ i : Fin n, (1 + |y i|) ^ 4)⁻¹ := div_eq_mul_inv _ _
    · filter_upwards with y
      exact Continuous.smul continuous_const
        (g.continuous.comp ((consE n).continuous.comp (continuous_id.prodMk continuous_const)))
  have hbound1 : ∀ m : Fin n → ℤ, ∀ t : ℝ, ‖partialFourier g m t‖ ≤ (A₁ * I₁) / (1 + |t|) ^ 4 := by
    intro m t
    calc ‖partialFourier g m t‖
        ≤ ∫ y : E n, ‖𝐞 (-⟪y, zVec m⟫) • g (consE n (t, y))‖ := norm_integral_le_integral_norm _
      _ = ∫ y : E n, ‖g (consE n (t, y))‖ := by simp [Circle.norm_smul]
      _ ≤ ∫ y : E n, (A₁ / (1 + |t|) ^ 4) * (∏ i : Fin n, (1 + |y i|) ^ 4)⁻¹ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (hI₁_int.const_mul _) (Filter.Eventually.of_forall fun y => ?_)
          have h := hg_cons_bound t y
          rwa [div_mul_eq_div_div, div_eq_mul_inv (A₁ / (1 + |t|) ^ 4)] at *
      _ = (A₁ * I₁) / (1 + |t|) ^ 4 := by
          rw [integral_const_mul]; ring
  have hG_int : ∀ m : Fin n → ℤ, Integrable (partialFourier g m) := by
    intro m
    refine (integrable_inv_one_add_abs_pow4.const_mul (A₁ * I₁)).mono'
      (hcont m).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    simpa [div_eq_mul_inv] using hbound1 m t
  have hFG_bound : ∀ m : Fin n → ℤ, ∀ u : ℝ,
      ‖𝓕 (partialFourier g m) u‖ ≤
        A₂ / ((1 + |u|) ^ 4 * ∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 4) := by
    intro m u
    rw [partialFourier_fourier_eq]
    have h := hFg_dec (consE n (u, zVec m))
    rw [Fin.prod_univ_succ] at h
    simpa [consE_apply_zero, consE_apply_succ, zVec] using h
  have hFG_int : ∀ m : Fin n → ℤ, Integrable (𝓕 (partialFourier g m)) := by
    intro m
    have hFcont : Continuous (𝓕 (partialFourier g m)) := by
      have : 𝓕 (partialFourier g m) = fun u => (𝓕 g) (consE n (u, zVec m)) :=
        funext (partialFourier_fourier_eq g m)
      rw [this]
      exact (𝓕 g).continuous.comp ((consE n).continuous.comp
        (continuous_id.prodMk continuous_const))
    refine (integrable_inv_one_add_abs_pow4.const_mul
        (A₂ / ∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 4)).mono'
      hFcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    have h := hFG_bound m u
    calc ‖𝓕 (partialFourier g m) u‖
        ≤ A₂ / ((1 + |u|) ^ 4 * ∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 4) := h
      _ = A₂ / (∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 4) * ((1 + |u|) ^ 4)⁻¹ := by
          rw [mul_comm ((1 + |u|) ^ 4), ← div_div, div_eq_mul_inv]
  have hbound2 : ∀ m : Fin n → ℤ, ∀ t : ℝ,
      ‖partialFourier g m t‖ ≤
        (A₂ * ∫ u : ℝ, ((1 + |u|) ^ 4)⁻¹) / ∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 4 := by
    intro m t
    have hinv : 𝓕⁻ (𝓕 (partialFourier g m)) t = partialFourier g m t :=
      congrFun ((hcont m).fourierInv_fourier_eq (hG_int m) (hFG_int m)) t
    rw [← hinv, Real.fourierInv_eq]
    calc ‖∫ u : ℝ, 𝐞 ⟪u, t⟫ • 𝓕 (partialFourier g m) u‖
        ≤ ∫ u : ℝ, ‖𝐞 ⟪u, t⟫ • 𝓕 (partialFourier g m) u‖ := norm_integral_le_integral_norm _
      _ = ∫ u : ℝ, ‖𝓕 (partialFourier g m) u‖ := by simp [Circle.norm_smul]
      _ ≤ ∫ u : ℝ, (A₂ / ∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 4) * ((1 + |u|) ^ 4)⁻¹ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
            (integrable_inv_one_add_abs_pow4.const_mul _)
            (Filter.Eventually.of_forall fun u => ?_)
          have h := hFG_bound m u
          calc ‖𝓕 (partialFourier g m) u‖
              ≤ A₂ / ((1 + |u|) ^ 4 * ∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 4) := h
            _ = A₂ / (∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 4) * ((1 + |u|) ^ 4)⁻¹ := by
                rw [mul_comm ((1 + |u|) ^ 4), ← div_div, div_eq_mul_inv]
      _ = (A₂ * ∫ u : ℝ, ((1 + |u|) ^ 4)⁻¹) / ∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 4 := by
          rw [integral_const_mul]; ring
  exact ⟨A₁ * I₁, A₂, by positivity, hA₂, hcont, hbound1, hFG_bound, hbound2⟩

private lemma partialFourier_joint_summable {n : ℕ} (g : 𝓢(E (n + 1), ℂ)) :
    Summable (Function.uncurry fun (k : ℤ) (m : Fin n → ℤ) => partialFourier g m (k : ℝ)) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, _, hG_bound1, _, hG_bound2⟩ := partialFourier_props g
  let I₂ : ℝ := ∫ u : ℝ, ((1 + |u|) ^ 4)⁻¹
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ => by positivity
  let M : ℝ := Real.sqrt (C₁ * (C₂ * I₂))
  have hprod_sum : Summable (fun p : ℤ × (Fin n → ℤ) =>
      M * (((1 + |(p.1 : ℝ)|) ^ 2)⁻¹ * (∏ i : Fin n, (1 + |(p.2 i : ℝ)|) ^ 2)⁻¹)) :=
    (Summable.mul_of_nonneg summable_inv_one_add_abs_sq (summable_prod_inv_sq n)
      (fun _ => by positivity) (fun _ => by positivity)).mul_left M
  refine Summable.of_norm_bounded hprod_sum fun ⟨k, m⟩ => ?_
  dsimp only [Function.uncurry]
  have hb1 := hG_bound1 m (k : ℝ)
  have hb2 := hG_bound2 m (k : ℝ)
  have hsq : ‖partialFourier g m (k : ℝ)‖ ^ 2 ≤
      (M * (((1 + |(k : ℝ)|) ^ 2)⁻¹ * (∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 2)⁻¹)) ^ 2 := by
    have hMsq : M ^ 2 = C₁ * (C₂ * I₂) := Real.sq_sqrt (by positivity)
    have hprod_sq : (∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 2) ^ 2 =
        ∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 4 := by
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => by ring
    calc ‖partialFourier g m (k : ℝ)‖ ^ 2
        = ‖partialFourier g m (k : ℝ)‖ * ‖partialFourier g m (k : ℝ)‖ := sq _
      _ ≤ (C₁ / (1 + |(k : ℝ)|) ^ 4) *
            ((C₂ * I₂) / ∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 4) :=
          mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)
      _ = M ^ 2 * ((((1 + |(k : ℝ)|) ^ 2)⁻¹) ^ 2 *
            (((∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 2)⁻¹) ^ 2)) := by
          rw [hMsq, inv_pow, inv_pow, hprod_sq]
          ring
      _ = (M * (((1 + |(k : ℝ)|) ^ 2)⁻¹ * (∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 2)⁻¹)) ^ 2 := by
          ring
  nlinarith [norm_nonneg (partialFourier g m (k : ℝ)),
    show 0 ≤ M * (((1 + |(k : ℝ)|) ^ 2)⁻¹ * (∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 2)⁻¹) by positivity]

private lemma poisson_fin_succ {n : ℕ}
    (ih : ∀ h : 𝓢(E n, ℂ), ∑' k : Fin n → ℤ, h (zVec k) = ∑' m : Fin n → ℤ, (𝓕 h) (zVec m))
    (g : 𝓢(E (n + 1), ℂ)) :
    ∑' k : Fin (n + 1) → ℤ, g (zVec k) = ∑' m : Fin (n + 1) → ℤ, (𝓕 g) (zVec m) := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hG_cont, hG_bound1, hFG_bound, _⟩ := partialFourier_props g
  have hG_joint_summable := partialFourier_joint_summable g
  have h1D : ∀ m : Fin n → ℤ,
      ∑' k : ℤ, partialFourier g m k = ∑' k : ℤ, (𝓕 g) (consE n (k, zVec m)) := by
    intro m
    have hO1 : partialFourier g m =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-2 : ℝ)) :=
      isBigO_of_inv_one_add_abs_pow4 hC₁ (hG_bound1 m)
    have hO2 : 𝓕 (partialFourier g m) =O[cocompact ℝ] (fun t : ℝ => |t| ^ (-2 : ℝ)) := by
      refine isBigO_of_inv_one_add_abs_pow4 (C := C₂ / ∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 4)
        (by positivity) (fun u => ?_)
      have h := hFG_bound m u
      calc ‖𝓕 (partialFourier g m) u‖
          ≤ C₂ / ((1 + |u|) ^ 4 * ∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 4) := h
        _ = (C₂ / ∏ i : Fin n, (1 + |(m i : ℝ)|) ^ 4) / (1 + |u|) ^ 4 := by
            rw [mul_comm ((1 + |u|) ^ 4), ← div_div]
    have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay (hG_cont m) one_lt_two hO1 hO2 0
    simpa [partialFourier_fourier_eq] using hp
  have hSlice : ∀ k : ℤ,
      ∑' l : Fin n → ℤ, g (consE n (k, zVec l)) = ∑' m : Fin n → ℤ, partialFourier g m k := by
    intro k
    have hih := ih (sliceSchwartz g k)
    refine (tsum_congr fun l => (sliceSchwartz_apply g k (zVec l)).symm).trans (hih.trans ?_)
    refine tsum_congr fun m => ?_
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [sliceSchwartz_apply]
  have he_zVec : ∀ p : ℤ × (Fin n → ℤ), zVec (consIntEquiv n p) = consE n (p.1, zVec p.2) := by
    intro ⟨k, l⟩
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [consIntEquiv, zVec, consE]
  have hsum_g_prod : Summable (fun p : ℤ × (Fin n → ℤ) => g (consE n (p.1, zVec p.2))) := by
    have hs := (consIntEquiv n).summable_iff.mpr (schwartz_summable_int g)
    exact hs.congr fun p => by simp [he_zVec]
  have hsum_Fg_prod : Summable (fun p : ℤ × (Fin n → ℤ) => (𝓕 g) (consE n (p.1, zVec p.2))) := by
    have hs := (consIntEquiv n).summable_iff.mpr (schwartz_summable_int (𝓕 g))
    exact hs.congr fun p => by simp [he_zVec]
  have hsum_Fg_unc : Summable (Function.uncurry fun (k : ℤ) (m : Fin n → ℤ) =>
      (𝓕 g) (consE n (k, zVec m))) := hsum_Fg_prod
  trans ∑' p : ℤ × (Fin n → ℤ), (𝓕 g) (consE n (p.1, zVec p.2))
  · calc ∑' k : Fin (n + 1) → ℤ, g (zVec k)
        = ∑' p : ℤ × (Fin n → ℤ), g (consE n (p.1, zVec p.2)) := by
          rw [← (consIntEquiv n).tsum_eq]
          exact tsum_congr fun p => by rw [he_zVec]
      _ = ∑' k : ℤ, ∑' l : Fin n → ℤ, g (consE n (k, zVec l)) := hsum_g_prod.tsum_prod
      _ = ∑' k : ℤ, ∑' m : Fin n → ℤ, partialFourier g m k := tsum_congr hSlice
      _ = ∑' m : Fin n → ℤ, ∑' k : ℤ, partialFourier g m k :=
          (Summable.tsum_comm hG_joint_summable).symm
      _ = ∑' m : Fin n → ℤ, ∑' k : ℤ, (𝓕 g) (consE n (k, zVec m)) := tsum_congr h1D
      _ = ∑' k : ℤ, ∑' m : Fin n → ℤ, (𝓕 g) (consE n (k, zVec m)) :=
          Summable.tsum_comm hsum_Fg_unc
      _ = ∑' p : ℤ × (Fin n → ℤ), (𝓕 g) (consE n (p.1, zVec p.2)) := hsum_Fg_prod.tsum_prod.symm
    rfl
  · rw [← (consIntEquiv n).tsum_eq]
    exact tsum_congr fun p => by rw [he_zVec]

private theorem poisson_fin :
    ∀ (n : ℕ) (g : 𝓢(E n, ℂ)),
      ∑' k : Fin n → ℤ, g (zVec k) = ∑' m : Fin n → ℤ, (𝓕 g) (zVec m)
  | 0, g => by
    have hv : (volume : Measure (E 0)) = Measure.dirac 0 := volume_euclideanSpace_eq_dirac (Fin 0)
    have h0 : zVec (0 : Fin 0 → ℤ) = 0 := Subsingleton.elim _ _
    have hf0 : (𝓕 g) (zVec 0) = g (zVec 0) := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq, hv, integral_dirac, h0]
      simp
    rw [tsum_eq_single (0 : Fin 0 → ℤ) (fun b hb => (hb (Subsingleton.elim _ _)).elim),
      tsum_eq_single (0 : Fin 0 → ℤ) (fun b hb => (hb (Subsingleton.elim _ _)).elim), hf0]
  | n + 1, g => poisson_fin_succ (poisson_fin n) g

/-! ### Part 3: Explicit `D_4` basis matrix, dual lattice, and change of variables -/

private def d4Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 0; 1, -1, 1, 0; 0, 0, -1, -1; 0, 0, 0, 1]

private noncomputable def d4MatInv : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1/2, 1/2, 1/2, 1/2; 1/2, -1/2, -1/2, -1/2; 0, 0, -1, -1; 0, 0, 0, 1]

private lemma d4Mat_mul_inv : d4Mat * d4MatInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d4Mat, d4MatInv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma d4MatInv_mul : d4MatInv * d4Mat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [d4Mat, d4MatInv, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

private lemma d4Mat_det : d4Mat.det = 2 := by
  rw [Matrix.det_succ_row_zero]
  simp [d4Mat, Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  norm_num

private lemma d4Mat_mulVec_int (c : Fin 4 → ℤ) :
    ∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧
      ∀ i, (d4Mat *ᵥ (fun j => (c j : ℝ))) i = (a i : ℝ) := by
  let a : Fin 4 → ℤ := ![c 0 + c 1, c 0 - c 1 + c 2, -c 2 - c 3, c 3]
  refine ⟨a, ⟨c 0, ?_⟩, fun i => ?_⟩
  · simp [a, Fin.sum_univ_four]; ring
  · fin_cases i <;> simp [a, d4Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private lemma d4MatInv_mulVec_of_inD4 (a : Fin 4 → ℤ) (ha : Even (∑ i, a i)) :
    ∃ c : Fin 4 → ℤ, ∀ i, (d4MatInv *ᵥ (fun j => (a j : ℝ))) i = (c i : ℝ) := by
  obtain ⟨s, hs⟩ := ha
  rw [Fin.sum_univ_four] at hs
  let c : Fin 4 → ℤ := ![s, a 0 - s, -a 2 - a 3, a 3]
  refine ⟨c, fun i => ?_⟩
  have hsR : (a 0 : ℝ) + (a 1 : ℝ) + (a 2 : ℝ) + (a 3 : ℝ) = (s : ℝ) + (s : ℝ) := by
    exact_mod_cast hs
  fin_cases i <;> simp [c, d4MatInv, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> linarith

private abbrev D4Pred (x : E4) : Prop :=
  ∃ a : Fin 4 → ℤ, Even (∑ i, a i) ∧ ∀ i, x i = (a i : ℝ)

private abbrev D4StarPred (w : E4) : Prop :=
  ∀ y : E4, D4Pred y → ∃ k : ℤ, ⟪w, y⟫ = (k : ℝ)

private noncomputable def d4LinEquiv : E4 ≃L[ℝ] E4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 (d4Mat *ᵥ x.ofLp)
      invFun := fun x => WithLp.toLp 2 (d4MatInv *ᵥ x.ofLp)
      left_inv := fun x => by
        ext i
        change (d4MatInv *ᵥ (d4Mat *ᵥ x.ofLp)) i = x i
        rw [Matrix.mulVec_mulVec, d4MatInv_mul, Matrix.one_mulVec]
      right_inv := fun x => by
        ext i
        change (d4Mat *ᵥ (d4MatInv *ᵥ x.ofLp)) i = x i
        rw [Matrix.mulVec_mulVec, d4Mat_mul_inv, Matrix.one_mulVec]
      map_add' := fun x y => by
        ext i; change (d4Mat *ᵥ (x.ofLp + y.ofLp)) i = _; rw [Matrix.mulVec_add]; rfl
      map_smul' := fun r x => by
        ext i; change (d4Mat *ᵥ (r • x.ofLp)) i = _; rw [Matrix.mulVec_smul]; rfl }

private noncomputable def d4DualEquiv : E4 ≃L[ℝ] E4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => WithLp.toLp 2 (d4MatInvᵀ *ᵥ x.ofLp)
      invFun := fun x => WithLp.toLp 2 (d4Matᵀ *ᵥ x.ofLp)
      left_inv := fun x => by
        ext i
        change (d4Matᵀ *ᵥ (d4MatInvᵀ *ᵥ x.ofLp)) i = x i
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, d4MatInv_mul,
          Matrix.transpose_one, Matrix.one_mulVec]
      right_inv := fun x => by
        ext i
        change (d4MatInvᵀ *ᵥ (d4Matᵀ *ᵥ x.ofLp)) i = x i
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, d4Mat_mul_inv,
          Matrix.transpose_one, Matrix.one_mulVec]
      map_add' := fun x y => by
        ext i; change (d4MatInvᵀ *ᵥ (x.ofLp + y.ofLp)) i = _; rw [Matrix.mulVec_add]; rfl
      map_smul' := fun r x => by
        ext i; change (d4MatInvᵀ *ᵥ (r • x.ofLp)) i = _; rw [Matrix.mulVec_smul]; rfl }

private lemma inner_d4LinEquiv_d4DualEquiv (x y : E4) :
    ⟪d4LinEquiv x, d4DualEquiv y⟫ = ⟪x, y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (d4MatInvᵀ *ᵥ y.ofLp) ⬝ᵥ (d4Mat *ᵥ x.ofLp) = y.ofLp ⬝ᵥ x.ofLp
  rw [Matrix.dotProduct_mulVec]
  have h : (d4MatInvᵀ *ᵥ y.ofLp) ᵥ* d4Mat = y.ofLp := by
    rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      d4MatInv_mul, Matrix.transpose_one, Matrix.one_mulVec]
  rw [h]

private lemma d4Pred_iff (x : E4) :
    D4Pred x ↔ ∃ c : Fin 4 → ℤ, x = d4LinEquiv (zVec c) := by
  constructor
  · rintro ⟨a, ha, hxa⟩
    obtain ⟨c, hc⟩ := d4MatInv_mulVec_of_inD4 a ha
    refine ⟨c, ?_⟩
    apply d4LinEquiv.symm.injective
    rw [ContinuousLinearEquiv.symm_apply_apply]
    ext i
    change (d4MatInv *ᵥ x.ofLp) i = (c i : ℝ)
    have hx : x.ofLp = fun j => (a j : ℝ) := funext hxa
    rw [hx, hc i]
  · rintro ⟨c, rfl⟩
    exact d4Mat_mulVec_int c

private lemma d4StarPred_iff (w : E4) :
    D4StarPred w ↔ ∃ m : Fin 4 → ℤ, w = d4DualEquiv (zVec m) := by
  constructor
  · intro hw
    have hcoord : ∀ i : Fin 4, ∃ m : ℤ, (d4DualEquiv.symm w) i = (m : ℝ) := by
      intro i
      let ei : Fin 4 → ℤ := Pi.single i 1
      have hD4 : D4Pred (d4LinEquiv (zVec ei)) := (d4Pred_iff _).mpr ⟨ei, rfl⟩
      obtain ⟨k, hk⟩ := hw _ hD4
      refine ⟨k, ?_⟩
      have hinner : ⟪w, d4LinEquiv (zVec ei)⟫ = (d4DualEquiv.symm w) i := by
        have h1 : w = d4DualEquiv (d4DualEquiv.symm w) := (d4DualEquiv.apply_symm_apply w).symm
        conv_lhs => rw [h1, real_inner_comm, inner_d4LinEquiv_d4DualEquiv, real_inner_comm]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, zVec, ei]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      linarith
    choose m hm using hcoord
    refine ⟨m, ?_⟩
    apply d4DualEquiv.symm.injective
    rw [ContinuousLinearEquiv.symm_apply_apply]
    ext i
    exact hm i
  · rintro ⟨m, rfl⟩ y hy
    obtain ⟨c, rfl⟩ := (d4Pred_iff y).mp hy
    rw [real_inner_comm, inner_d4LinEquiv_d4DualEquiv]
    refine ⟨∑ i : Fin 4, c i * m i, ?_⟩
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, zVec]
    push_cast
    refine Finset.sum_congr rfl fun i _ => by ring

private lemma d4LinEquiv_det : LinearMap.det (d4LinEquiv : E4 →ₗ[ℝ] E4) = 2 := by
  let e : (Fin 4 → ℝ) ≃ₗ[ℝ] E4 := (WithLp.linearEquiv 2 ℝ (Fin 4 → ℝ)).symm
  have hconj : (d4LinEquiv : E4 →ₗ[ℝ] E4) =
      (e : (Fin 4 → ℝ) →ₗ[ℝ] E4).comp
        ((Matrix.toLin' d4Mat).comp (e.symm : E4 →ₗ[ℝ] (Fin 4 → ℝ))) := by
    ext x i; rfl
  rw [hconj, LinearMap.det_conj, LinearMap.det_toLin', d4Mat_det]

private lemma map_d4LinEquiv_volume :
    Measure.map d4LinEquiv (volume : Measure E4) = ENNReal.ofReal (1 / 2 : ℝ) • volume := by
  let fL : E4 →ₗ[ℝ] E4 := d4LinEquiv.toLinearEquiv.toLinearMap
  have hdet : LinearMap.det fL ≠ 0 := by
    change LinearMap.det (d4LinEquiv : E4 →ₗ[ℝ] E4) ≠ 0
    rw [d4LinEquiv_det]; norm_num
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure E4)) hdet
  have hdet2 : LinearMap.det fL = 2 := d4LinEquiv_det
  rw [hdet2] at h
  change Measure.map fL (volume : Measure E4) = _
  rw [h, abs_of_pos (show (0 : ℝ) < (2 : ℝ)⁻¹ by norm_num), one_div]

private noncomputable def split8 : E 8 ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x =>
        (WithLp.toLp 2 (fun i : Fin 4 => x (Fin.castAdd 4 i)),
         WithLp.toLp 2 (fun i : Fin 4 => x (Fin.natAdd 4 i)))
      invFun := fun p => WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)
      left_inv := fun x => by
        ext i
        refine Fin.addCases (m := 4) (n := 4) (fun j => ?_) (fun j => ?_) i
        · exact Fin.append_left _ _ j
        · exact Fin.append_right _ _ j
      right_inv := fun ⟨x, y⟩ => by
        ext i
        · change Fin.append x.ofLp y.ofLp (Fin.castAdd 4 i) = x.ofLp i
          exact Fin.append_left x.ofLp y.ofLp i
        · change Fin.append x.ofLp y.ofLp (Fin.natAdd 4 i) = y.ofLp i
          exact Fin.append_right x.ofLp y.ofLp i
      map_add' := fun x y => by
        ext i <;> simp
      map_smul' := fun r x => by
        ext i <;> simp }

private lemma split8_inner (x y : E 8) :
    ⟪(split8 x).1, (split8 y).1⟫ + ⟪(split8 x).2, (split8 y).2⟫ = ⟪x, y⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, split8]
  change (∑ i : Fin 4, y (Fin.castAdd 4 i) * x (Fin.castAdd 4 i)) +
      (∑ i : Fin 4, y (Fin.natAdd 4 i) * x (Fin.natAdd 4 i)) =
    ∑ i : Fin 8, y i * x i
  exact (Fin.sum_univ_add (a := 4) (b := 4) (fun i : Fin (4 + 4) => y i * x i)).symm

private lemma split8_measurePreserving : MeasurePreserving split8 := by
  let eFin : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  have h1 : MeasurePreserving (@WithLp.ofLp 2 (Fin 8 → ℝ)) :=
    PiLp.volume_preserving_ofLp (Fin 8)
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin 8 => ℝ) eFin).symm :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin 8 => ℝ) eFin).symm
  have h3 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 4 ⊕ Fin 4 => ℝ)) :=
    measurePreserving_sumPiEquivProdPi (fun _ => volume)
  have h4 : MeasurePreserving (Prod.map (@WithLp.toLp 2 (Fin 4 → ℝ)) (@WithLp.toLp 2 (Fin 4 → ℝ)))
      (volume.prod volume) (volume.prod volume) :=
    MeasurePreserving.prod (PiLp.volume_preserving_toLp (Fin 4)) (PiLp.volume_preserving_toLp (Fin 4))
  have hcomp := h4.comp (h3.comp (h2.comp h1))
  refine hcomp.congr split8.continuous.measurable (Filter.Eventually.of_forall fun x => ?_)
  ext i
  · change x.ofLp (eFin (Sum.inl i)) = x.ofLp (Fin.castAdd 4 i)
    exact congrArg x.ofLp (finSumFinEquiv_apply_left (n := 4) i)
  · change x.ofLp (eFin (Sum.inr i)) = x.ofLp (Fin.natAdd 4 i)
    exact congrArg x.ofLp (finSumFinEquiv_apply_right (m := 4) i)

private noncomputable def d4SpaceEquiv : Space ≃L[ℝ] Space :=
  d4LinEquiv.prodCongr d4LinEquiv

private lemma map_d4SpaceEquiv_volume :
    Measure.map d4SpaceEquiv (volume : Measure Space) = ENNReal.ofReal (1 / 4 : ℝ) • volume := by
  change Measure.map (Prod.map d4LinEquiv d4LinEquiv) (volume.prod volume) = _
  rw [← Measure.map_prod_map _ _ d4LinEquiv.continuous.measurable d4LinEquiv.continuous.measurable,
    map_d4LinEquiv_volume, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num
  rfl

private theorem main_proof : OMA.R_arxiv_2206_15373_R1.H2 := by
  intro f
  let Φ : E 8 ≃L[ℝ] Space := split8.trans d4SpaceEquiv
  let g : 𝓢(E 8, ℂ) :=
    SchwartzMap.postcompCLM Complex.ofRealCLM
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ Φ f)
  have hg_apply : ∀ x : E 8, g x = (f (d4SpaceEquiv (split8 x)) : ℂ) := fun _ => rfl
  let Ψ : E 8 ≃L[ℝ] Space := split8.trans (d4DualEquiv.prodCongr d4DualEquiv)
  have hinner_ΦΨ : ∀ x y : E 8,
      ⟪(Φ x).1, (Ψ y).1⟫ + ⟪(Φ x).2, (Ψ y).2⟫ = ⟪x, y⟫ := by
    intro x y
    change ⟪d4LinEquiv (split8 x).1, d4DualEquiv (split8 y).1⟫ +
        ⟪d4LinEquiv (split8 x).2, d4DualEquiv (split8 y).2⟫ = ⟪x, y⟫
    rw [inner_d4LinEquiv_d4DualEquiv, inner_d4LinEquiv_d4DualEquiv, split8_inner]
  have hF_eq : ∀ y : E 8,
      ∫ z : Space, (f z : ℂ) * Complex.exp
          (-2 * (Real.pi : ℂ) * Complex.I * ((⟪z.1, (Ψ y).1⟫ + ⟪z.2, (Ψ y).2⟫ : ℝ) : ℂ)) =
        (4 : ℂ) * (𝓕 g) y := by
    intro y
    let F : Space → ℂ := fun z =>
      (f z : ℂ) * Complex.exp
        (-2 * (Real.pi : ℂ) * Complex.I * ((⟪z.1, (Ψ y).1⟫ + ⟪z.2, (Ψ y).2⟫ : ℝ) : ℂ))
    have hF_cont : Continuous F := by
      refine (Complex.continuous_ofReal.comp f.continuous).mul (Complex.continuous_exp.comp ?_)
      refine continuous_const.mul (Complex.continuous_ofReal.comp ?_)
      exact (continuous_inner.comp (continuous_fst.prodMk continuous_const)).add
        (continuous_inner.comp (continuous_snd.prodMk continuous_const))
    have hmap : ∫ z : Space, F z ∂(Measure.map d4SpaceEquiv volume) =
        ∫ p : Space, F (d4SpaceEquiv p) :=
      integral_map d4SpaceEquiv.continuous.measurable.aemeasurable hF_cont.aestronglyMeasurable
    rw [map_d4SpaceEquiv_volume, integral_smul_measure,
      ENNReal.toReal_ofReal (by norm_num)] at hmap
    have hscale : ∫ z : Space, F z = (4 : ℝ) • ∫ p : Space, F (d4SpaceEquiv p) := by
      have h4 := congrArg (fun c : ℂ => (4 : ℝ) • c) hmap
      simpa [smul_smul] using h4
    have hsplit : ∫ p : Space, F (d4SpaceEquiv p) = ∫ x : E 8, F (Φ x) :=
      (split8_measurePreserving.integral_comp split8.toHomeomorph.measurableEmbedding _).symm
    have hfg_int : ∫ x : E 8, F (Φ x) = (𝓕 g) y := by
      rw [SchwartzMap.fourier_coe, Real.fourier_eq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [F, hg_apply, hinner_ΦΨ x y, Circle.smul_def, Real.fourierChar_apply]
      rw [mul_comm]
      congr 2
      push_cast
      ring
    rw [hscale, hsplit, hfg_int, Complex.real_smul]
    norm_cast
  let D4xD4 := {z : Space // D4Pred z.1 ∧ D4Pred z.2}
  let D4StarxD4Star := {w : Space // D4StarPred w.1 ∧ D4StarPred w.2}
  have hsplit_append : ∀ (a b : Fin 4 → ℤ),
      split8 (zVec (Fin.append a b)) = (zVec a, zVec b) := by
    intro a b
    ext i
    · change ((Fin.append a b (Fin.castAdd 4 i) : ℤ) : ℝ) = (a i : ℝ)
      rw [Fin.append_left]
    · change ((Fin.append a b (Fin.natAdd 4 i) : ℤ) : ℝ) = (b i : ℝ)
      rw [Fin.append_right]
  let eLat : (Fin 8 → ℤ) ≃ D4xD4 :=
    Equiv.ofBijective
      (fun k => ⟨Φ (zVec k),
        (d4Pred_iff _).mpr ⟨fun i => k (Fin.castAdd 4 i), rfl⟩,
        (d4Pred_iff _).mpr ⟨fun i => k (Fin.natAdd 4 i), rfl⟩⟩)
      ⟨fun k₁ k₂ h => by
        have h1 : zVec k₁ = zVec k₂ := Φ.injective (congrArg Subtype.val h)
        ext i
        exact Int.cast_injective (congrFun (congrArg WithLp.ofLp h1) i),
       fun ⟨⟨z₁, z₂⟩, hz₁, hz₂⟩ => by
        obtain ⟨c₁, rfl⟩ := (d4Pred_iff z₁).mp hz₁
        obtain ⟨c₂, rfl⟩ := (d4Pred_iff z₂).mp hz₂
        refine ⟨Fin.append c₁ c₂, Subtype.ext ?_⟩
        change d4SpaceEquiv (split8 (zVec (Fin.append c₁ c₂))) =
          (d4LinEquiv (zVec c₁), d4LinEquiv (zVec c₂))
        rw [hsplit_append]
        rfl⟩
  let eDual : (Fin 8 → ℤ) ≃ D4StarxD4Star :=
    Equiv.ofBijective
      (fun m => ⟨Ψ (zVec m),
        (d4StarPred_iff _).mpr ⟨fun i => m (Fin.castAdd 4 i), rfl⟩,
        (d4StarPred_iff _).mpr ⟨fun i => m (Fin.natAdd 4 i), rfl⟩⟩)
      ⟨fun m₁ m₂ h => by
        have h1 : zVec m₁ = zVec m₂ := Ψ.injective (congrArg Subtype.val h)
        ext i
        exact Int.cast_injective (congrFun (congrArg WithLp.ofLp h1) i),
       fun ⟨⟨w₁, w₂⟩, hw₁, hw₂⟩ => by
        obtain ⟨m₁, rfl⟩ := (d4StarPred_iff w₁).mp hw₁
        obtain ⟨m₂, rfl⟩ := (d4StarPred_iff w₂).mp hw₂
        refine ⟨Fin.append m₁ m₂, Subtype.ext ?_⟩
        change (d4DualEquiv.prodCongr d4DualEquiv) (split8 (zVec (Fin.append m₁ m₂))) =
          (d4DualEquiv (zVec m₁), d4DualEquiv (zVec m₂))
        rw [hsplit_append]
        rfl⟩
  have hsum_g : Summable (fun k : Fin 8 → ℤ => g (zVec k)) := schwartz_summable_int g
  have hsum_Fg : Summable (fun m : Fin 8 → ℤ => (𝓕 g) (zVec m)) := schwartz_summable_int (𝓕 g)
  have hpoiss := poisson_fin 8 g
  have hsum_lat_k : Summable (fun k : Fin 8 → ℤ => f (eLat k).1) := by
    have h := Complex.reCLM.summable hsum_g
    exact h.congr fun k => by simp [eLat, hg_apply, Φ]
  have hsum_dual_m : Summable (fun m : Fin 8 → ℤ =>
      (∫ z : Space, (f z : ℂ) * Complex.exp
        (-2 * (Real.pi : ℂ) * Complex.I *
          ((⟪z.1, (eDual m).1.1⟫ + ⟪z.2, (eDual m).1.2⟫ : ℝ) : ℂ))).re) := by
    have h := (Complex.reCLM.summable hsum_Fg).mul_left (4 : ℝ)
    refine h.congr fun m => ?_
    change 4 * ((𝓕 g) (zVec m)).re = _
    rw [show (eDual m).1 = Ψ (zVec m) from rfl, hF_eq (zVec m)]
    simp [Complex.mul_re]
  refine ⟨eLat.summable_iff.mp hsum_lat_k, eDual.summable_iff.mp hsum_dual_m, ?_⟩
  rw [← eLat.tsum_eq, ← eDual.tsum_eq]
  have hL : ∑' k : Fin 8 → ℤ, f (eLat k).1 = (∑' k : Fin 8 → ℤ, g (zVec k)).re := by
    change _ = Complex.reCLM (∑' k : Fin 8 → ℤ, g (zVec k))
    rw [Complex.reCLM.map_tsum hsum_g]
    exact tsum_congr fun k => by simp [eLat, hg_apply, Φ]
  have hR : ∑' m : Fin 8 → ℤ,
      (∫ z : Space, (f z : ℂ) * Complex.exp
        (-2 * (Real.pi : ℂ) * Complex.I *
          ((⟪z.1, (eDual m).1.1⟫ + ⟪z.2, (eDual m).1.2⟫ : ℝ) : ℂ))).re =
      4 * (∑' m : Fin 8 → ℤ, (𝓕 g) (zVec m)).re := by
    change _ = 4 * Complex.reCLM (∑' m : Fin 8 → ℤ, (𝓕 g) (zVec m))
    rw [Complex.reCLM.map_tsum hsum_Fg, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [show (eDual m).1 = Ψ (zVec m) from rfl, hF_eq (zVec m)]
    simp [Complex.mul_re]
  rw [hL, hR, hpoiss]
  ring

end OMA.P_arxiv_2206_15373_R1_H2

theorem OMA.solution : OMA.R_arxiv_2206_15373_R1.H2 :=
  OMA.P_arxiv_2206_15373_R1_H2.main_proof
