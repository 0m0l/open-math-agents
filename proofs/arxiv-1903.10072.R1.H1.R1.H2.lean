import OMAReductions.R_arxiv_1903_10072_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
open MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open OMA.S_arxiv_1903_10072 (Time integrateTime SolvesItô exitTime payoff)
namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H2
-- part A1
theorem fub {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℝ → Ω → ℝ} (hG : Measurable (Function.uncurry G)) (h0 : ∀ r ω, 0 ≤ G r ω)
    {u v c : ℝ} (huv : u ≤ v)
    (hi : ∀ r ∈ Set.Ioc u v, Integrable (G r) P ∧ ∫ ω, G r ω ∂P ≤ c) :
    Integrable (fun ω => ∫ r in u..v, G r ω) P ∧
      ∫ ω, (∫ r in u..v, G r ω) ∂P ≤ c * (v - u) := by
  have hm : AEStronglyMeasurable (Function.uncurry G) ((volume.restrict (Set.Ioc u v)).prod P) :=
    hG.aestronglyMeasurable
  have hint : IntegrableOn (fun r => ∫ ω, G r ω ∂P) (Set.Ioc u v) := by
    refine Measure.integrableOn_of_bounded (M := c) (by simp) ?_ ?_
    · exact (hG.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (h0 r))]
      exact (hi r hr).2
  have hp : Integrable (Function.uncurry G) ((volume.restrict (Set.Ioc u v)).prod P) := by
    rw [integrable_prod_iff hm]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using (hi r hr).1
    · refine hint.congr (ae_of_all _ fun r => ?_)
      exact integral_congr_ae (ae_of_all _ fun ω => (Real.norm_of_nonneg (h0 r ω)).symm)
  simp only [intervalIntegral.integral_of_le huv]
  refine ⟨hp.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hp]
  calc ∫ r in Set.Ioc u v, ∫ ω, G r ω ∂P ≤ ∫ r in Set.Ioc u v, c :=
        setIntegral_mono_on hint (by simp) measurableSet_Ioc fun r hr => (hi r hr).2
    _ = c * (v - u) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv),
          smul_eq_mul, mul_comm]

set_option maxHeartbeats 1000000 in

theorem orthg {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    {u v : ℝ≥0} (huv : u ≤ v) {φ : Ω → ℝ}
    (hφ : StronglyMeasurable[F u] φ) (hi : Integrable (φ * (M v - M u)) P) :
    ∫ ω, φ ω * (M v ω - M u ω) ∂P = 0 := by
  have h1 := condExp_mul_of_stronglyMeasurable_left (m := F u) hφ hi
    ((hM.integrable v).sub (hM.integrable u))
  have h3 : P[M v - M u | F u] =ᵐ[P] 0 := by
    refine (condExp_sub (hM.integrable v) (hM.integrable u) _).trans ?_
    filter_upwards [hM.condExp_ae_eq huv, hM.condExp_ae_eq (le_refl u)] with ω a b
    simp [a, b]
  have h4 : ∫ ω, (P[φ * (M v - M u) | F u]) ω ∂P = ∫ ω, (φ * (M v - M u)) ω ∂P :=
    integral_condExp (F.le u)
  have h5 : ∫ ω, (P[φ * (M v - M u) | F u]) ω ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [h1, h3] with ω a b
      rw [a]; simp [b]
  rw [h5] at h4
  exact h4.symm

/-- The Euler scheme read from the martingale part. -/
theorem euler {g : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (cg : Continuous g)
    (lg : ∀ a b, |g a - g b| ≤ K * |a - b|) {y μ : ℝ≥0 → ℝ} (cy : Continuous y) {x : ℝ}
    (hy : ∀ t : ℝ≥0, μ t = y t - x - ∫ r in (0 : ℝ)..t, g (y r.toNNReal)) (t : ℝ≥0) :
    Filter.Tendsto (fun n : ℕ => μ t + x + Nat.rec (motive := fun _ => ℝ) 0
      (fun k S => S + (t : ℝ) / (n + 1 : ℕ) * g (μ (k * (t / (n + 1 : ℕ))) + x + S)) (n + 1))
      Filter.atTop (nhds (y t)) := by
  have cyr : Continuous fun r : ℝ => y r.toNNReal := cy.comp continuous_real_toNNReal
  rw [Metric.tendsto_atTop]
  intro ε hε
  set E := Real.exp (K * t) with hE
  have E0 : 0 < E := Real.exp_pos _
  set e := ε / (2 * E) with he
  have e0 : 0 < e := by positivity
  have uc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous
    cy.continuousOn
  obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.mp uc e e0
  have ev : ∀ᶠ n : ℕ in Filter.atTop, (t : ℝ) / ((n : ℝ) + 1) < d := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
    rw [mul_zero] at this
    filter_upwards [this.eventually_lt_const hd] with n hn
    rwa [mul_one_div] at hn
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp ev
  refine ⟨n0, fun n hn => ?_⟩
  have hnd := hn0 n hn
  set h : ℝ := (t : ℝ) / (n + 1 : ℕ) with hh
  have hh' : h = (t : ℝ) / ((n : ℝ) + 1) := by rw [hh]; push_cast; ring
  have h0 : 0 ≤ h := by positivity
  set τ : ℕ → ℝ≥0 := fun k => k * (t / (n + 1 : ℕ)) with hτ
  have τc : ∀ k, ((τ k : ℝ≥0) : ℝ) = k * h := fun k => by simp only [hτ, hh]; push_cast; ring
  have τn : τ (n + 1) = t := by
    rw [← NNReal.coe_inj, τc, hh]; push_cast; field_simp
  set S : ℕ → ℝ := fun k => Nat.rec (motive := fun _ => ℝ) 0
      (fun k S => S + h * g (μ (τ k) + x + S)) k with hS
  have Ss : ∀ k, S (k + 1) = S k + h * g (μ (τ k) + x + S k) := fun k => rfl
  set I : ℕ → ℝ := fun k => ∫ r in (0 : ℝ)..τ k, g (y r.toNNReal) with hI
  have ii : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ => g (y r.toNNReal)) volume a b :=
    fun a b => (cg.comp cyr).intervalIntegrable _ _
  have err : ∀ k ≤ n + 1, |S k - I k| + e ≤ (1 + K * h) ^ k * e := by
    intro k
    induction k with
    | zero => intro _; simp [hS, hI, hτ]
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_succ_le hk)
      have τs : ((τ k : ℝ≥0) : ℝ) + h = τ (k + 1) := by rw [τc, τc]; push_cast; ring
      have h2 : I (k + 1) - I k = ∫ r in (τ k : ℝ)..τ (k + 1), g (y r.toNNReal) := by
        simp only [hI]; rw [intervalIntegral.integral_interval_sub_left (ii _ _) (ii _ _)]
      have h3 : μ (τ k) + x + S k = y (τ k) + (S k - I k) := by rw [hy]; simp only [hI]; ring
      have h4 : S (k + 1) - I (k + 1) = (S k - I k) -
          ∫ r in (τ k : ℝ)..τ (k + 1), (g (y r.toNNReal) - g (μ (τ k) + x + S k)) := by
        rw [intervalIntegral.integral_sub (ii _ _) (by simp), intervalIntegral.integral_const,
          ← h2, Ss, ← τs, smul_eq_mul]; ring
      have h5 : ‖∫ r in (τ k : ℝ)..τ (k + 1), (g (y r.toNNReal) - g (μ (τ k) + x + S k))‖ ≤
          K * (e + |S k - I k|) * |((τ (k + 1) : ℝ≥0) : ℝ) - τ k| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
        rw [Set.uIoc_of_le (by rw [← τs]; linarith)] at hr
        rw [Real.norm_eq_abs]
        refine (lg _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
        rw [h3]
        have r0 : 0 ≤ r := (τ k).2.trans hr.1.le
        have hkn : ((τ (k + 1) : ℝ≥0) : ℝ) ≤ t := by
          rw [← τn, τc, τc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h0
        have m1 : r.toNNReal ∈ Set.Icc 0 t := ⟨zero_le, by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ r0]; exact hr.2.trans hkn⟩
        have m2 : τ k ∈ Set.Icc 0 t := ⟨zero_le, by
          rw [← NNReal.coe_le_coe]; linarith [τs]⟩
        have h6 := hd' _ m1 _ m2 (by
          rw [NNReal.dist_eq, Real.coe_toNNReal _ r0, abs_of_nonneg (by linarith [hr.1])]
          linarith [hr.2, τs])
        rw [Real.dist_eq] at h6
        calc |y r.toNNReal - (y (τ k) + (S k - I k))|
            = |(y r.toNNReal - y (τ k)) - (S k - I k)| := by ring_nf
          _ ≤ |y r.toNNReal - y (τ k)| + |S k - I k| := abs_sub _ _
          _ ≤ _ := by linarith
      rw [← τs, add_sub_cancel_left, abs_of_nonneg h0, Real.norm_eq_abs] at h5
      rw [← τs] at h4
      have h7 : |S (k + 1) - I (k + 1)| ≤ |S k - I k| + K * (e + |S k - I k|) * h := by
        rw [h4]; exact (abs_sub _ _).trans (by linarith)
      calc |S (k + 1) - I (k + 1)| + e ≤ (1 + K * h) * (|S k - I k| + e) := by linarith
        _ ≤ (1 + K * h) * ((1 + K * h) ^ k * e) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
  have h1 := err (n + 1) le_rfl
  have h2 : (1 + K * h) ^ (n + 1) ≤ E := by
    have h3 : 1 + K * h ≤ Real.exp (K * h) := by linarith [Real.add_one_le_exp (K * h)]
    calc _ ≤ (Real.exp (K * h)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) h3 _
      _ = _ := by rw [← Real.exp_nat_mul, hE, hh]; congr 1; field_simp
  have h3 : |S (n + 1) - I (n + 1)| < ε := by
    have : (1 + K * h) ^ (n + 1) * e ≤ E * e := mul_le_mul_of_nonneg_right h2 e0.le
    have h4 : E * e = ε / 2 := by rw [he]; field_simp
    linarith
  rw [Real.dist_eq]
  have h4 : μ t + x + S (n + 1) - y t = S (n + 1) - I (n + 1) := by
    rw [hy]; simp only [hI, τn]; ring
  exact (congrArg abs h4).trans_lt h3


section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m}

theorem bmul {w f : Ω → ℝ} {C : ℝ} (hw : AEStronglyMeasurable w P) (hb : ∀ ω, |w ω| ≤ C)
    (hf : Integrable f P) : Integrable (fun ω => w ω * f ω) P :=
  hf.bdd_mul hw (Filter.Eventually.of_forall hb)

theorem aef {u : ℝ≥0} {w : Ω → ℝ} (hw : AEStronglyMeasurable[F u] w P) :
    AEStronglyMeasurable w P := hw.mono (F.le u)

theorem orthA {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    {u v : ℝ≥0} (huv : u ≤ v) {w : Ω → ℝ} (hw : AEStronglyMeasurable[F u] w P)
    (hi : Integrable (fun ω => w ω * (M v ω - M u ω)) P) :
    ∫ ω, w ω * (M v ω - M u ω) ∂P = 0 := by
  obtain ⟨w', h1, h2⟩ := hw
  have e : (fun ω => w ω * (M v ω - M u ω)) =ᵐ[P] fun ω => w' ω * (M v ω - M u ω) := by
    filter_upwards [h2] with ω h; rw [h]
  rw [integral_congr_ae e]
  exact orthg hM huv h1 (hi.congr e)

/-- Covariation of two square integrable martingales over a step. -/
theorem cov {A B C : ℝ≥0 → Ω → ℝ} (hA : Martingale A F P)
    (aB : ∀ t, StronglyMeasurable[F t] (B t))
    (oB : ∀ u v : ℝ≥0, u ≤ v → ∀ w : Ω → ℝ, AEStronglyMeasurable[F u] w P →
      Integrable (fun ω => w ω * (B v ω - B u ω)) P → ∫ ω, w ω * (B v ω - B u ω) ∂P = 0)
    (hC : Martingale (fun t ω => A t ω * B t ω - C t ω) F P)
    (A2 : ∀ t, MemLp (A t) 2 P) (B2 : ∀ t, MemLp (B t) 2 P)
    {u v : ℝ≥0} (huv : u ≤ v) {w : Ω → ℝ} (hw : AEStronglyMeasurable[F u] w P)
    (hb : ∀ ω, |w ω| ≤ 1) :
    ∫ ω, w ω * ((A v ω - A u ω) * (B v ω - B u ω)) ∂P = ∫ ω, w ω * (C v ω - C u ω) ∂P := by
  have wm := aef hw
  have CI : ∀ t, Integrable (C t) P := fun t =>
    (((A2 t).integrable_mul (B2 t)).sub (hC.integrable t)).congr
      (Filter.Eventually.of_forall fun ω => by simp)
  have sm : ∀ {G : ℝ≥0 → Ω → ℝ}, (∀ t, StronglyMeasurable[F t] (G t)) → (∀ t, MemLp (G t) 2 P) →
      AEStronglyMeasurable[F u] (fun ω => w ω * G u ω) P ∧ MemLp (fun ω => w ω * G u ω) 2 P := by
    intro G hG G2
    refine ⟨hw.mul (hG u).aestronglyMeasurable, ?_⟩
    refine (G2 u).of_le (wm.mul (G2 u).1) (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb ω)
  obtain ⟨a1, a2⟩ := sm hA.stronglyMeasurable A2
  obtain ⟨b1, b2⟩ := sm aB B2
  have i1 : Integrable (fun ω => w ω * A u ω * (B v ω - B u ω)) P := a2.integrable_mul ((B2 v).sub (B2 u))
  have i2 : Integrable (fun ω => w ω * B u ω * (A v ω - A u ω)) P := b2.integrable_mul ((A2 v).sub (A2 u))
  have i3 : Integrable (fun ω => w ω * ((A v ω * B v ω - C v ω) - (A u ω * B u ω - C u ω))) P := bmul wm hb ((hC.integrable v).sub (hC.integrable u))
  have i4 : Integrable (fun ω => w ω * (C v ω - C u ω)) P := bmul wm hb ((CI v).sub (CI u))
  have o1 := oB u v huv _ a1 i1
  have o2 := orthA hA huv b1 i2
  have o3 := orthA hC huv hw i3
  have e : ∀ ω, w ω * ((A v ω - A u ω) * (B v ω - B u ω)) =
      (w ω * ((A v ω * B v ω - C v ω) - (A u ω * B u ω - C u ω)) + w ω * (C v ω - C u ω)) -
        (w ω * A u ω * (B v ω - B u ω) + w ω * B u ω * (A v ω - A u ω)) := fun ω => by ring
  simp_rw [e]
  have i12 : Integrable (fun ω => w ω * A u ω * (B v ω - B u ω) + w ω * B u ω * (A v ω - A u ω)) P :=
    i1.add i2
  have i34 : Integrable (fun ω => w ω * ((A v ω * B v ω - C v ω) - (A u ω * B u ω - C u ω)) +
    w ω * (C v ω - C u ω)) P := i3.add i4
  rw [integral_sub i34 i12]
  have h12 : ∫ ω, (w ω * A u ω * (B v ω - B u ω) + w ω * B u ω * (A v ω - A u ω)) ∂P = 0 := by
    rw [integral_add i1 i2]; linarith
  have h34 : ∫ ω, (w ω * ((A v ω * B v ω - C v ω) - (A u ω * B u ω - C u ω)) +
      w ω * (C v ω - C u ω)) ∂P = ∫ ω, w ω * (C v ω - C u ω) ∂P := by
    rw [integral_add i3 i4]; linarith
  rw [h12, h34, sub_zero]

/-- The driver: increments over a step against a weight from the past. -/
theorem bmg {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, StronglyMeasurable (W t)) (hB : IsBrownianReal W P)
    {u v : ℝ≥0} (huv : u ≤ v) {w : Ω → ℝ} {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hw : AEStronglyMeasurable[Filtration.natural W hW u] w P) :
    ∫ ω, w ω * φ (W v ω - W u ω) ∂P = (∫ ω, w ω ∂P) * ∫ ω, φ (W v ω - W u ω) ∂P := by
  obtain ⟨w', h1, h2⟩ := hw
  have e : (fun ω => w ω * φ (W v ω - W u ω)) =ᵐ[P] fun ω => w' ω * φ (W v ω - W u ω) := by
    filter_upwards [h2] with ω h; rw [h]
  rw [integral_congr_ae e, integral_congr_ae h2]
  have ind := hB.toIsPreBrownianReal.indepFun_shift u
  have hle : Filtration.natural W hW u ≤
      MeasurableSpace.comap (fun ω (t : Set.Iic u) => W t ω) inferInstance := by
    refine iSup₂_le fun j hj => ?_
    rintro s ⟨t, ht, rfl⟩
    refine ⟨(fun x : Set.Iic u → ℝ => x ⟨j, hj⟩) ⁻¹' t, measurable_pi_apply _ ?_, rfl⟩
    exact ht
  have ind2 : IndepFun w' (fun ω => φ (W v ω - W u ω)) P := by
    have h3 : IndepFun (fun ω t => W (u + t) ω - W u ω) w' P := by
      rw [IndepFun_iff_Indep] at ind ⊢
      exact indep_of_indep_of_le_right ind (h1.measurable.comap_le.trans hle)
    have h4 := h3.comp (φ := fun x : ℝ≥0 → ℝ => φ (x (v - u))) (ψ := id)
      (hφ.comp (show Measurable fun x : ℝ≥0 → ℝ => x (v - u) from
        measurable_pi_apply (v - u))) measurable_id
    have : ((fun x : ℝ≥0 → ℝ => φ (x (v - u))) ∘ fun ω t => W (u + t) ω - W u ω) =
        fun ω => φ (W v ω - W u ω) := by
      funext ω; simp [add_tsub_cancel_of_le huv]
    rw [this] at h4
    exact h4.symm
  exact ind2.integral_fun_mul_eq_mul_integral
    ((h1.mono ((Filtration.natural W hW).le u)).aestronglyMeasurable)
    ((hφ.comp ((hW v).measurable.sub (hW u).measurable)).aestronglyMeasurable)

theorem bmo {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, StronglyMeasurable (W t)) (hB : IsBrownianReal W P)
    {u v : ℝ≥0} (huv : u ≤ v) {w : Ω → ℝ}
    (hw : AEStronglyMeasurable[Filtration.natural W hW u] w P) :
    ∫ ω, w ω * (W v ω - W u ω) ∂P = 0 := by
  have h := bmg hW hB huv (φ := id) measurable_id hw
  simp only [id] at h
  rw [h, integral_sub (hB.toIsPreBrownianReal.integrable_eval v)
    (hB.toIsPreBrownianReal.integrable_eval u), hB.toIsPreBrownianReal.integral_eval,
    hB.toIsPreBrownianReal.integral_eval]
  simp

theorem bmw {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, StronglyMeasurable (W t)) (hB : IsBrownianReal W P)
    {u v : ℝ≥0} (huv : u ≤ v) {w : Ω → ℝ}
    (hw : AEStronglyMeasurable[Filtration.natural W hW u] w P) :
    ∫ ω, w ω * (W v ω - W u ω) ^ 2 ∂P = ∫ ω, w ω * ((v : ℝ) - u) ∂P := by
  have h := bmg hW hB huv (φ := fun x => x ^ 2) (measurable_id.pow_const 2) hw
  rw [h, integral_mul_const]
  congr 1
  have hl := hB.toIsPreBrownianReal.hasLaw_sub v u
  have h5 : ∫ ω, (W v ω - W u ω) ^ 2 ∂P = Var[W v - W u; P] := by
    rw [variance_eq_integral hl.aemeasurable, hl.integral_eq, integral_id_gaussianReal]
    simp
  rw [h5, hl.variance_eq, variance_id_gaussianReal]
  have : (u : ℝ) ≤ v := by exact_mod_cast huv
  rw [coe_nndist, Real.dist_eq]
  exact abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr huv))

end

section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] in
theorem tiM {G : ℝ → Ω → ℝ} (hG : Measurable (Function.uncurry G)) (u v : ℝ) :
    Measurable fun ω => ∫ r in u..v, G r ω := by
  have h : ∀ a b : ℝ, Measurable fun ω => ∫ r in Set.Ioc a b, G r ω := fun a b =>
    ((hG.comp measurable_swap).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Set.Ioc a b))).measurable
  simp only [intervalIntegral]
  exact (h _ _).sub (h _ _)

theorem tib {q : ℝ → ℝ} {C u v : ℝ} (huv : u ≤ v) (h : ∀ r, |q r| ≤ C) :
    |∫ r in u..v, q r| ≤ C * (v - u) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (f := q) (C := C)
    fun r _ => h r
  rwa [abs_of_nonneg (sub_nonneg.mpr huv)] at this

theorem ibd {φ : Ω → ℝ} {C : ℝ} (hφ : Measurable φ) (hb : ∀ ω, |φ ω| ≤ C) : Integrable φ P :=
  Integrable.of_bound hφ.aestronglyMeasurable C (Filter.Eventually.of_forall hb)

theorem wbd {w φ : Ω → ℝ} {C : ℝ} (hw : ∀ ω, |w ω| ≤ 1) (hi : Integrable φ P)
    (hwm : AEStronglyMeasurable w P) (h : ∫ ω, |φ ω| ∂P ≤ C) : |∫ ω, w ω * φ ω ∂P| ≤ C := by
  refine (abs_integral_le_integral_abs).trans (le_trans ?_ h)
  refine integral_mono (bmul hwm hw hi).abs hi.abs fun ω => ?_
  simp only [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (hw ω)

theorem ju {Y : ℝ≥0 → Ω → ℝ} (cY : ∀ ω, Continuous fun t => Y t ω) (Ym : ∀ t, Measurable (Y t)) :
    Measurable (Function.uncurry fun (r : ℝ) ω => Y r.toNNReal ω) :=
  measurable_uncurry_of_continuous_of_measurable
    (fun ω => (cY ω).comp continuous_real_toNNReal) fun r => Ym _

end

section
variable {Ω : Type} [m : MeasurableSpace Ω]

/-- The driver. -/
structure Wd (P : Measure Ω) (F : Filtration ℝ≥0 m) (W : ℝ≥0 → Ω → ℝ) : Prop where
  W2 : ∀ t, MemLp (W t) 2 P
  aW : ∀ t, StronglyMeasurable[F t] (W t)
  oW : ∀ u v : ℝ≥0, u ≤ v → ∀ w : Ω → ℝ, AEStronglyMeasurable[F u] w P →
    Integrable (fun ω => w ω * (W v ω - W u ω)) P → ∫ ω, w ω * (W v ω - W u ω) ∂P = 0
  qW : ∀ u v : ℝ≥0, u ≤ v → ∀ w : Ω → ℝ, AEStronglyMeasurable[F u] w P → (∀ ω, |w ω| ≤ 1) →
    ∫ ω, w ω * (W v ω - W u ω) ^ 2 ∂P = ∫ ω, w ω * ((v : ℝ) - u) ∂P

/-- A martingale that is the integral of `c (Y)` against the driver. -/
structure Drv (P : Measure Ω) (F : Filtration ℝ≥0 m) (W Y N : ℝ≥0 → Ω → ℝ) (c : ℝ → ℝ)
    (K : ℝ) : Prop where
  cm : Measurable c
  bc : ∀ y, |c y| ≤ K
  Nm : ∀ t, Measurable (N t)
  aN : ∀ t, AEStronglyMeasurable[F t] (N t) P
  N2 : ∀ t, MemLp (N t) 2 P
  oN : ∀ u v : ℝ≥0, u ≤ v → ∀ w : Ω → ℝ, AEStronglyMeasurable[F u] w P →
    Integrable (fun ω => w ω * (N v ω - N u ω)) P → ∫ ω, w ω * (N v ω - N u ω) ∂P = 0
  qN : ∀ u v : ℝ≥0, u ≤ v → ∀ w : Ω → ℝ, AEStronglyMeasurable[F u] w P → (∀ ω, |w ω| ≤ 1) →
    ∫ ω, w ω * (N v ω - N u ω) ^ 2 ∂P =
      ∫ ω, w ω * (∫ r in (u : ℝ)..v, (c (Y r.toNNReal ω)) ^ 2) ∂P
  qC : ∀ u v : ℝ≥0, u ≤ v → ∀ w : Ω → ℝ, AEStronglyMeasurable[F u] w P → (∀ ω, |w ω| ≤ 1) →
    ∫ ω, w ω * ((N v ω - N u ω) * (W v ω - W u ω)) ∂P =
      ∫ ω, w ω * (∫ r in (u : ℝ)..v, c (Y r.toNNReal ω)) ∂P

/-- Clean data of the two equations. -/
structure Dt (P : Measure Ω) (F : Filtration ℝ≥0 m) (W M X Y : ℝ≥0 → Ω → ℝ) (f g p : ℝ → ℝ)
    (K : ℝ) : Prop where
  K1 : 1 ≤ K
  lf : ∀ a b, |f a - f b| ≤ K * |a - b|
  lg : ∀ a b, |g a - g b| ≤ K * |a - b|
  bf : ∀ y, |f y| ≤ K
  bg : ∀ y, |g y| ≤ K
  hp : ∀ y, p y = -1 ∨ p y = 1
  cX : ∀ ω, Continuous fun t => X t ω
  cY : ∀ ω, Continuous fun t => Y t ω
  Ym : ∀ t, Measurable (Y t)
  hM : ∀ t ω, Y t ω = M t ω + ∫ r in (0 : ℝ)..t, g (Y r.toNNReal ω)
  aY : ∀ t, AEStronglyMeasurable[F t] (Y t) P
  dW : Wd P F W
  dM : Drv P F W Y M f K
  dX : Drv P F W Y X p K

end

section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem mk {W X Y : ℝ≥0 → Ω → ℝ} (hW : ∀ t, StronglyMeasurable (W t)) (hB : IsBrownianReal W P)
    {f g p : ℝ → ℝ} (pm : Measurable p) (hp : ∀ y, p y = -1 ∨ p y = 1)
    (hL : ∃ K : NNReal, LipschitzWith K f ∧ LipschitzWith K g ∧ ∀ y, |f y| ≤ K ∧ |g y| ≤ K)
    (hY : SolvesItô P (Filtration.natural W hW) W Y (fun t ω => f (Y t ω)) (fun t ω => g (Y t ω)) 0)
    (hX : SolvesItô P (Filtration.natural W hW) W X (fun t ω => p (Y t ω)) (fun _ _ => 0) 0) :
    ∃ (K : ℝ) (M' X' Y' : ℝ≥0 → Ω → ℝ), Dt P (Filtration.natural W hW) W M' X' Y' f g p K ∧
      ∀ᵐ ω ∂P, (∀ t, X' t ω = X t ω ∧ Y' t ω = Y t ω) ∧ X 0 ω = 0 ∧ Y 0 ω = 0 := by
  obtain ⟨K', Lf, Lg, hb⟩ := hL
  set F := Filtration.natural W hW
  set K : ℝ := max 1 K' with hK
  have K1 : 1 ≤ K := le_max_left _ _
  have KK : (K' : ℝ) ≤ K := le_max_right _ _
  have K0 : 0 ≤ K := by linarith
  have lf : ∀ a b, |f a - f b| ≤ K * |a - b| := fun a b => by
    have h1 : |f a - f b| ≤ K' * |a - b| := by simpa [Real.dist_eq] using Lf.dist_le_mul a b
    exact h1.trans (mul_le_mul_of_nonneg_right KK (abs_nonneg _))
  have lg : ∀ a b, |g a - g b| ≤ K * |a - b| := fun a b => by
    have h1 : |g a - g b| ≤ K' * |a - b| := by simpa [Real.dist_eq] using Lg.dist_le_mul a b
    exact h1.trans (mul_le_mul_of_nonneg_right KK (abs_nonneg _))
  have bf : ∀ y, |f y| ≤ K := fun y => (hb y).1.trans KK
  have bg : ∀ y, |g y| ≤ K := fun y => (hb y).2.trans KK
  have bp : ∀ y, |p y| ≤ 1 := fun y => by rcases hp y with h | h <;> rw [h] <;> norm_num
  have cf := Lf.continuous
  have cg := Lg.continuous
  obtain ⟨hV, hM0, hN0, hC0⟩ := hY
  obtain ⟨hU, hX0, hXX, hXW⟩ := hX
  have e1 : ∀ t ω, integrateTime (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) t ω = 0 := by
    intro t ω; simp [integrateTime]
  have e2 : ∀ t ω, integrateTime (fun r ω' => p (Y r ω') ^ 2) t ω = t := by
    intro t ω
    have : ∀ r ω, p (Y r ω) ^ 2 = 1 := fun r ω => by rcases hp (Y r ω) with h | h <;> rw [h] <;> norm_num
    simp [integrateTime, this]
  simp only [e1, e2, sub_zero] at hX0 hXX hXW
  set M : ℝ≥0 → Ω → ℝ := fun t ω => Y t ω - 0 - integrateTime (fun t ω => g (Y t ω)) t ω with hMd
  -- adapted versions
  let S : ℝ≥0 → ℕ → ℕ → Ω → ℝ := fun t n k ω => Nat.rec (motive := fun _ => ℝ) 0
      (fun k S => S + (t : ℝ) / (n + 1 : ℕ) * g (M (k * (t / (n + 1 : ℕ))) ω + 0 + S)) k
  have Sm : ∀ t n k, k ≤ n + 1 → StronglyMeasurable[F t] (S t n k) := by
    intro t n k
    induction k with
    | zero => intro _; exact stronglyMeasurable_const
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 : (k : ℝ≥0) * (t / (n + 1 : ℕ)) ≤ t := by
        have h3 : (0 : ℝ≥0) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        rw [mul_div_assoc', div_le_iff₀ h3, mul_comm]
        gcongr
        exact Nat.le_of_succ_le hk
      have h3 : StronglyMeasurable[F t] (M (k * (t / (n + 1 : ℕ)))) :=
        (hM0.stronglyAdapted _).mono (F.mono h2)
      exact h1.add (stronglyMeasurable_const.mul
        (cg.comp_stronglyMeasurable ((h3.add stronglyMeasurable_const).add h1)))
  let Z : ℝ≥0 → Ω → ℝ := fun t ω =>
    Filter.limsup (fun n : ℕ => M t ω + 0 + S t n (n + 1) ω) Filter.atTop
  have Zm : ∀ t, StronglyMeasurable[F t] (Z t) := fun t => by
    have h1 : ∀ n : ℕ, Measurable[F t] (fun ω => M t ω + 0 + S t n (n + 1) ω) := fun n =>
      (((hM0.stronglyAdapted t).add stronglyMeasurable_const).add (Sm t n (n + 1) le_rfl)).measurable
    have h2 : Measurable[F t] (Z t) := Measurable.limsup h1
    exact h2.stronglyMeasurable
  have ZV : ∀ ω, (Continuous fun t => Y t ω) → ∀ t, Z t ω = Y t ω := fun ω cω t =>
    (euler K0 cg lg cω (x := 0) (fun t => rfl) t).limsup_eq
  -- everywhere continuous versions
  set bad : Set Ω := {ω | ¬ ((X 0 ω = 0 ∧ Continuous fun t => X t ω) ∧
    (Y 0 ω = 0 ∧ Continuous fun t => Y t ω))} with hbad
  set N := toMeasurable P bad with hNN
  have N0 : P N = 0 := by rw [hNN, measure_toMeasurable]; exact ae_iff.mp (hU.and hV)
  have Nm : MeasurableSet N := measurableSet_toMeasurable _ _
  have Ng : ∀ ω, ω ∉ N → ((X 0 ω = 0 ∧ Continuous fun t => X t ω) ∧
    (Y 0 ω = 0 ∧ Continuous fun t => Y t ω)) := fun ω hω => by
    by_contra hc; exact hω (subset_toMeasurable P bad hc)
  have Nae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.mp N0
  classical
  let Y' : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else Y t ω
  let X' : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else X t ω
  have YV : ∀ ω, ω ∉ N → ∀ t, Y' t ω = Y t ω := fun ω hω t => if_neg hω
  have XV : ∀ ω, ω ∉ N → ∀ t, X' t ω = X t ω := fun ω hω t => if_neg hω
  have cY : ∀ ω, Continuous fun t => Y' t ω := fun ω => by
    by_cases hω : ω ∈ N
    · simp only [Y', if_pos hω]; exact continuous_const
    · simp only [Y', if_neg hω]; exact (Ng ω hω).2.2
  have cX : ∀ ω, Continuous fun t => X' t ω := fun ω => by
    by_cases hω : ω ∈ N
    · simp only [X', if_pos hω]; exact continuous_const
    · simp only [X', if_neg hω]; exact (Ng ω hω).1.2
  have Ym : ∀ t, Measurable (Y' t) := fun t => by
    have : Y' t = fun ω => if ω ∈ N then 0 else Z t ω := by
      funext ω
      by_cases hω : ω ∈ N
      · simp only [Y', if_pos hω]
      · simp only [Y', if_neg hω]; exact (ZV ω (Ng ω hω).2.2 t).symm
    rw [this]
    exact Measurable.ite Nm measurable_const ((Zm t).mono (F.le t)).measurable
  have Xm : ∀ t, Measurable (X' t) := fun t =>
    Measurable.ite Nm measurable_const ((hX0.stronglyMeasurable t).mono (F.le t)).measurable
  have hj := ju cY Ym
  let M' : ℝ≥0 → Ω → ℝ := fun t ω => Y' t ω - ∫ r in (0 : ℝ)..t, g (Y' r.toNNReal ω)
  have hM : ∀ t ω, Y' t ω = M' t ω + ∫ r in (0 : ℝ)..t, g (Y' r.toNNReal ω) := fun t ω => by
    simp only [M']; ring
  have Mm : ∀ t, Measurable (M' t) := fun t =>
    (Ym t).sub (tiM (G := fun r ω => g (Y' r.toNNReal ω)) (cg.measurable.comp hj) _ _)
  have MV : ∀ ω, ω ∉ N → ∀ t, M' t ω = M t ω := fun ω hω t => by
    simp only [M', hMd, YV ω hω, integrateTime, sub_zero]
  have aX : ∀ t, AEStronglyMeasurable[F t] (X' t) P := fun t =>
    ⟨X t, hX0.stronglyMeasurable t, by filter_upwards [Nae] with ω hω using XV ω hω t⟩
  have aY : ∀ t, AEStronglyMeasurable[F t] (Y' t) P := fun t =>
    ⟨Z t, Zm t, by filter_upwards [Nae] with ω hω; rw [YV ω hω, ZV ω (Ng ω hω).2.2]⟩
  have X02 : ∀ t, MemLp (X t) 2 P := fun t => by
    rw [memLp_two_iff_integrable_sq (hX0.integrable t).1]
    exact ((hXX.integrable t).add (integrable_const (t : ℝ))).congr
      (Filter.Eventually.of_forall fun ω => by simp)
  have ab : ∀ {a : ℝ}, |a| ≤ K → |a ^ 2| ≤ K ^ 2 := fun {a} ha => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hN' : ∀ t : ℝ≥0, (fun ω => integrateTime (fun r ω' => f (Y r ω') ^ 2) t ω) =ᵐ[P]
      fun ω => ∫ r in (0 : ℝ)..t, (f (Y' r.toNNReal ω)) ^ 2 := fun t => by
    filter_upwards [Nae] with ω hω
    simp only [YV ω hω, integrateTime]
  have M02 : ∀ t, MemLp (M t) 2 P := fun t => by
    rw [memLp_two_iff_integrable_sq (hM0.integrable t).1]
    have h1 : Integrable (fun ω => ∫ r in (0 : ℝ)..t, (f (Y' r.toNNReal ω)) ^ 2) P :=
      ibd (C := K ^ 2 * (t - 0)) (tiM (G := fun r ω => (f (Y' r.toNNReal ω)) ^ 2)
        ((cf.measurable.comp hj).pow_const 2) _ _) fun ω => tib t.2 fun r => ab (bf _)
    exact ((hN0.integrable t).add (h1.congr (hN' t).symm)).congr
      (Filter.Eventually.of_forall fun ω => by simp)
  have X2 : ∀ t, MemLp (X' t) 2 P := fun t =>
    (memLp_congr_ae (by filter_upwards [Nae] with ω hω using XV ω hω t)).mpr (X02 t)
  have M2 : ∀ t, MemLp (M' t) 2 P := fun t =>
    (memLp_congr_ae (by filter_upwards [Nae] with ω hω using MV ω hω t)).mpr (M02 t)
  have W2 : ∀ t, MemLp (W t) 2 P := fun t =>
    (hB.toIsPreBrownianReal.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have aW : ∀ t, StronglyMeasurable[F t] (W t) := fun t =>
    Filtration.stronglyAdapted_natural hW t
  have oW : ∀ u v : ℝ≥0, u ≤ v → ∀ w : Ω → ℝ, AEStronglyMeasurable[F u] w P →
      Integrable (fun ω => w ω * (W v ω - W u ω)) P → ∫ ω, w ω * (W v ω - W u ω) ∂P = 0 :=
    fun u v huv w hw _ => bmo hW hB huv hw
  have split : ∀ {q : ℝ → ℝ}, Measurable q → (∃ C, ∀ y, |q y| ≤ C) → ∀ ω (u v : ℝ≥0),
      (∫ r in (0 : ℝ)..v, q (Y' r.toNNReal ω)) - ∫ r in (0 : ℝ)..u, q (Y' r.toNNReal ω) =
        ∫ r in (u : ℝ)..v, q (Y' r.toNNReal ω) := by
    rintro q hq ⟨C, hC⟩ ω u v
    have ii : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ => q (Y' r.toNNReal ω)) volume a b := fun a b => by
      refine (intervalIntegrable_const (c := C)).mono_fun'
        (hq.comp ((cY ω).comp continuous_real_toNNReal).measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun r => ?_)
      exact hC _
    exact intervalIntegral.integral_interval_sub_left (ii _ _) (ii _ _)
  have _oX : ∀ u v : ℝ≥0, u ≤ v → ∀ w : Ω → ℝ, AEStronglyMeasurable[F u] w P → (∀ ω, |w ω| ≤ 1) →
      ∫ ω, w ω * (X' v ω - X' u ω) ∂P = 0 := fun u v huv w hw hb1 => by
    rw [← orthA hX0 huv hw (bmul (aef hw) hb1 ((hX0.integrable v).sub (hX0.integrable u)))]
    refine integral_congr_ae ?_
    filter_upwards [Nae] with ω hω
    rw [XV ω hω, XV ω hω]
  have _oM : ∀ u v : ℝ≥0, u ≤ v → ∀ w : Ω → ℝ, AEStronglyMeasurable[F u] w P → (∀ ω, |w ω| ≤ 1) →
      ∫ ω, w ω * (M' v ω - M' u ω) ∂P = 0 := fun u v huv w hw hb1 => by
    rw [← orthA hM0 huv hw (bmul (aef hw) hb1 ((hM0.integrable v).sub (hM0.integrable u)))]
    refine integral_congr_ae ?_
    filter_upwards [Nae] with ω hω
    rw [MV ω hω, MV ω hω]
  have qX : ∀ u v : ℝ≥0, u ≤ v → ∀ w : Ω → ℝ, AEStronglyMeasurable[F u] w P → (∀ ω, |w ω| ≤ 1) →
      ∫ ω, w ω * (X' v ω - X' u ω) ^ 2 ∂P = ∫ ω, w ω * ((v : ℝ) - u) ∂P := fun u v huv w hw hb1 => by
    have hXX' : Martingale (fun t ω => X t ω * X t ω - (fun (t : ℝ≥0) (_ : Ω) => (t : ℝ)) t ω) F P := by
      simpa only [sq] using hXX
    rw [← cov hX0 hX0.stronglyMeasurable (fun u v h w hw hi => orthA hX0 h hw hi) hXX' X02 X02 huv hw hb1]
    refine integral_congr_ae ?_
    filter_upwards [Nae] with ω hω
    rw [XV ω hω, XV ω hω, sq]
  have qM : ∀ u v : ℝ≥0, u ≤ v → ∀ w : Ω → ℝ, AEStronglyMeasurable[F u] w P → (∀ ω, |w ω| ≤ 1) →
      ∫ ω, w ω * (M' v ω - M' u ω) ^ 2 ∂P =
        ∫ ω, w ω * (∫ r in (u : ℝ)..v, (f (Y' r.toNNReal ω)) ^ 2) ∂P := fun u v huv w hw hb1 => by
    have hN1 : Martingale (fun t ω => M t ω * M t ω -
        (fun t ω => integrateTime (fun r ω' => f (Y r ω') ^ 2) t ω) t ω) F P := by
      simpa only [sq] using hN0
    have h1 := cov hM0 hM0.stronglyMeasurable (fun u v h w hw hi => orthA hM0 h hw hi) hN1 M02 M02 huv hw hb1
    refine (integral_congr_ae ?_).trans (h1.trans (integral_congr_ae ?_))
    · filter_upwards [Nae] with ω hω
      rw [MV ω hω, MV ω hω, sq]
    · filter_upwards [hN' u, hN' v] with ω h2 h3
      beta_reduce at h2 h3 ⊢
      rw [h2, h3, split (q := fun y => f y ^ 2) (cf.measurable.pow_const 2) ⟨K ^ 2, fun y => ab (bf y)⟩]
  have qMW : ∀ u v : ℝ≥0, u ≤ v → ∀ w : Ω → ℝ, AEStronglyMeasurable[F u] w P → (∀ ω, |w ω| ≤ 1) →
      ∫ ω, w ω * ((M' v ω - M' u ω) * (W v ω - W u ω)) ∂P =
        ∫ ω, w ω * (∫ r in (u : ℝ)..v, f (Y' r.toNNReal ω)) ∂P := fun u v huv w hw hb1 => by
    have h1 := cov hM0 aW oW hC0 M02 W2 huv hw hb1
    refine (integral_congr_ae ?_).trans (h1.trans (integral_congr_ae ?_))
    · filter_upwards [Nae] with ω hω
      rw [MV ω hω, MV ω hω]
    · filter_upwards [Nae] with ω hω
      simp only [integrateTime, ← YV ω hω]
      rw [split (q := f) cf.measurable ⟨K, bf⟩]
  have qXW : ∀ u v : ℝ≥0, u ≤ v → ∀ w : Ω → ℝ, AEStronglyMeasurable[F u] w P → (∀ ω, |w ω| ≤ 1) →
      ∫ ω, w ω * ((X' v ω - X' u ω) * (W v ω - W u ω)) ∂P =
        ∫ ω, w ω * (∫ r in (u : ℝ)..v, p (Y' r.toNNReal ω)) ∂P := fun u v huv w hw hb1 => by
    have h1 := cov hX0 aW oW hXW X02 W2 huv hw hb1
    refine (integral_congr_ae ?_).trans (h1.trans (integral_congr_ae ?_))
    · filter_upwards [Nae] with ω hω
      rw [XV ω hω, XV ω hω]
    · filter_upwards [Nae] with ω hω
      simp only [integrateTime, ← YV ω hω]
      rw [split (q := p) pm ⟨1, bp⟩]
  have aM : ∀ t, AEStronglyMeasurable[F t] (M' t) P := fun t =>
    ⟨M t, hM0.stronglyMeasurable t, by filter_upwards [Nae] with ω hω using MV ω hω t⟩
  have uX : ∀ u v : ℝ≥0, u ≤ v → ∀ w : Ω → ℝ, AEStronglyMeasurable[F u] w P →
      Integrable (fun ω => w ω * (X' v ω - X' u ω)) P → ∫ ω, w ω * (X' v ω - X' u ω) ∂P = 0 := by
    intro u v huv w hw hi
    have e : (fun ω => w ω * (X' v ω - X' u ω)) =ᵐ[P] fun ω => w ω * (X v ω - X u ω) := by
      filter_upwards [Nae] with ω hω
      rw [XV ω hω, XV ω hω]
    rw [integral_congr_ae e]
    exact orthA hX0 huv hw (hi.congr e)
  have uM : ∀ u v : ℝ≥0, u ≤ v → ∀ w : Ω → ℝ, AEStronglyMeasurable[F u] w P →
      Integrable (fun ω => w ω * (M' v ω - M' u ω)) P → ∫ ω, w ω * (M' v ω - M' u ω) ∂P = 0 := by
    intro u v huv w hw hi
    have e : (fun ω => w ω * (M' v ω - M' u ω)) =ᵐ[P] fun ω => w ω * (M v ω - M u ω) := by
      filter_upwards [Nae] with ω hω
      rw [MV ω hω, MV ω hω]
    rw [integral_congr_ae e]
    exact orthA hM0 huv hw (hi.congr e)
  have pp : ∀ y, p y ^ 2 = 1 := fun y => by rcases hp y with h | h <;> rw [h] <;> norm_num
  refine ⟨K, M', X', Y', ⟨K1, lf, lg, bf, bg, hp, cX, cY, Ym, hM, aY, ⟨W2, aW, oW,
    fun u v huv w hw _ => bmw hW hB huv hw⟩, ⟨cf.measurable, bf, Mm, aM, M2, uM, qM, qMW⟩,
    ⟨pm, fun y => (bp y).trans K1, Xm, aX, X2, uX, fun u v huv w hw hb1 => ?_, qXW⟩⟩, ?_⟩
  · rw [qX u v huv w hw hb1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [pp, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  · filter_upwards [Nae] with ω hω
    exact ⟨fun t => ⟨XV ω hω t, YV ω hω t⟩, (Ng ω hω).1.1, (Ng ω hω).2.1⟩

end


section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {W N Y : ℝ≥0 → Ω → ℝ} {c : ℝ → ℝ} {K : ℝ}

omit [IsProbabilityMeasure P] in
/-- Identities for weights of size one hold for all bounded weights. -/
theorem scl {G : Set (Ω → ℝ)} {A B : Ω → ℝ} (hG : ∀ w ∈ G, ∀ a : ℝ, (fun ω => a * w ω) ∈ G)
    (h : ∀ w ∈ G, (∀ ω, |w ω| ≤ 1) → ∫ ω, w ω * A ω ∂P = ∫ ω, w ω * B ω ∂P)
    {w : Ω → ℝ} (hw : w ∈ G) {C : ℝ} (hC : 0 < C) (hb : ∀ ω, |w ω| ≤ C) :
    ∫ ω, w ω * A ω ∂P = ∫ ω, w ω * B ω ∂P := by
  have h1 := h _ (hG w hw C⁻¹) fun ω => by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hC), inv_mul_le_iff₀ hC, mul_one]; exact hb ω
  simp only [mul_assoc, integral_const_mul] at h1
  exact mul_left_cancel₀ (inv_pos.mpr hC).ne' h1

theorem scl' {u : ℝ≥0} {A B : Ω → ℝ}
    (h : ∀ w : Ω → ℝ, AEStronglyMeasurable[F u] w P → (∀ ω, |w ω| ≤ 1) →
      ∫ ω, w ω * A ω ∂P = ∫ ω, w ω * B ω ∂P)
    {w : Ω → ℝ} (hw : AEStronglyMeasurable[F u] w P) {C : ℝ} (hC : 0 < C) (hb : ∀ ω, |w ω| ≤ C) :
    ∫ ω, w ω * A ω ∂P = ∫ ω, w ω * B ω ∂P :=
  scl (G := {w | AEStronglyMeasurable[F u] w P})
    (fun w hw a => (aestronglyMeasurable_const (b := a)).mul hw) h hw hC hb

omit [IsProbabilityMeasure P] in
theorem lin6 {a b c d e f : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P) (hc : Integrable c P)
    (hd : Integrable d P) (he : Integrable e P) (hf : Integrable f P) :
    ∫ ω, ((((a ω + 2 * b ω) - 2 * c ω) + d ω) - 2 * e ω + f ω) ∂P =
      ((((∫ ω, a ω ∂P) + 2 * ∫ ω, b ω ∂P) - 2 * ∫ ω, c ω ∂P) + ∫ ω, d ω ∂P) - 2 * (∫ ω, e ω ∂P) +
        ∫ ω, f ω ∂P := by
  have k2 : Integrable (fun ω => a ω + 2 * b ω) P := ha.add (hb.const_mul 2)
  have k3 : Integrable (fun ω => (a ω + 2 * b ω) - 2 * c ω) P := k2.sub (hc.const_mul 2)
  have k4 : Integrable (fun ω => ((a ω + 2 * b ω) - 2 * c ω) + d ω) P := k3.add hd
  have k5 : Integrable (fun ω => (((a ω + 2 * b ω) - 2 * c ω) + d ω) - 2 * e ω) P :=
    k4.sub (he.const_mul 2)
  rw [integral_add k5 hf, integral_sub k4 (he.const_mul 2), integral_add k3 hd,
    integral_sub k2 (hc.const_mul 2), integral_add ha (hb.const_mul 2)]
  simp only [integral_const_mul]

/-- One step of the integral against a frozen coefficient. -/
theorem step (dW : Wd P F W) (dN : Drv P F W Y N c K) (K0 : 0 < K)
    (cY : ∀ ω, Continuous fun t => Y t ω) (Ym : ∀ t, Measurable (Y t)) {u v : ℝ≥0} (huv : u ≤ v)
    {w S φ : Ω → ℝ} (hw : AEStronglyMeasurable[F u] w P) (w1 : ∀ ω, |w ω| ≤ 1)
    (hS : AEStronglyMeasurable[F u] S P) (S2 : MemLp S 2 P)
    (hφ : AEStronglyMeasurable[F u] φ P) (bφ : ∀ ω, |φ ω| ≤ K) :
    ∫ ω, w ω * (S ω + (N v ω - N u ω - φ ω * (W v ω - W u ω))) ^ 2 ∂P =
      ∫ ω, w ω * S ω ^ 2 ∂P +
        ∫ ω, w ω * (∫ r in (u : ℝ)..v, (c (Y r.toNNReal ω) - φ ω) ^ 2) ∂P := by
  have wm := aef hw
  have φm := aef hφ
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  have DN : MemLp (fun ω => N v ω - N u ω) 2 P := (dN.N2 v).sub (dN.N2 u)
  have DW : MemLp (fun ω => W v ω - W u ω) 2 P := (dW.W2 v).sub (dW.W2 u)
  have mem : ∀ {a b : Ω → ℝ} {C : ℝ}, AEStronglyMeasurable a P → (∀ ω, |a ω| ≤ C) → MemLp b 2 P →
      MemLp (fun ω => a ω * b ω) 2 P := fun {a b C} ha hb h2 => by
    refine MemLp.of_le_mul (c := C) h2 (ha.mul h2.1) (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb ω) (norm_nonneg _)
  have wφ1 : ∀ ω, |w ω * φ ω| ≤ K := fun ω => by
    rw [abs_mul]
    calc |w ω| * |φ ω| ≤ 1 * K := mul_le_mul (w1 ω) (bφ ω) (abs_nonneg _) zero_le_one
      _ = K := one_mul K
  have wφ2 : ∀ ω, |w ω * φ ω * φ ω| ≤ K * K := fun ω => by
    rw [abs_mul]
    exact mul_le_mul (wφ1 ω) (bφ ω) (abs_nonneg _) K0.le
  have a1 : AEStronglyMeasurable[F u] (fun ω => w ω * S ω) P := hw.mul hS
  have a2 : AEStronglyMeasurable[F u] (fun ω => w ω * φ ω) P := hw.mul hφ
  have a3 : AEStronglyMeasurable[F u] (fun ω => w ω * φ ω * φ ω) P := a2.mul hφ
  have a4 : AEStronglyMeasurable[F u] (fun ω => w ω * S ω * φ ω) P := a1.mul hφ
  have wS : MemLp (fun ω => w ω * S ω) 2 P := mem wm w1 S2
  have wSφ : MemLp (fun ω => w ω * S ω * φ ω) 2 P := by
    refine (mem φm bφ wS).ae_eq (Filter.Eventually.of_forall fun ω => ?_)
    beta_reduce; ring
  have i1 : Integrable (fun ω => w ω * S ω ^ 2) P := bmul wm w1 S2.integrable_sq
  have i2 : Integrable (fun ω => w ω * S ω * (N v ω - N u ω)) P := wS.integrable_mul DN
  have i3 : Integrable (fun ω => w ω * S ω * φ ω * (W v ω - W u ω)) P := wSφ.integrable_mul DW
  have i4 : Integrable (fun ω => w ω * (N v ω - N u ω) ^ 2) P := bmul wm w1 DN.integrable_sq
  have i5 : Integrable (fun ω => w ω * φ ω * ((N v ω - N u ω) * (W v ω - W u ω))) P :=
    bmul (wm.mul φm) wφ1 (DN.integrable_mul DW)
  have i6 : Integrable (fun ω => w ω * φ ω * φ ω * (W v ω - W u ω) ^ 2) P :=
    bmul ((wm.mul φm).mul φm) wφ2 DW.integrable_sq
  have hj := ju cY Ym
  have m1 : Measurable fun ω => ∫ r in (u : ℝ)..v, (c (Y r.toNNReal ω)) ^ 2 :=
    tiM (G := fun r ω => (c (Y r.toNNReal ω)) ^ 2) ((dN.cm.comp hj).pow_const 2) _ _
  have m2 : Measurable fun ω => ∫ r in (u : ℝ)..v, c (Y r.toNNReal ω) :=
    tiM (G := fun r ω => c (Y r.toNNReal ω)) (dN.cm.comp hj) _ _
  have ab : ∀ {a : ℝ}, |a| ≤ K → |a ^ 2| ≤ K ^ 2 := fun {a} ha => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have j1 : Integrable (fun ω => w ω * ∫ r in (u : ℝ)..v, (c (Y r.toNNReal ω)) ^ 2) P :=
    bmul wm w1 (ibd m1 fun ω => tib huv' fun r => ab (dN.bc _))
  have j2 : Integrable (fun ω => w ω * φ ω * ∫ r in (u : ℝ)..v, c (Y r.toNNReal ω)) P :=
    bmul (wm.mul φm) wφ1 (ibd m2 fun ω => tib huv' fun r => dN.bc _)
  have j3 : Integrable (fun ω => w ω * φ ω * φ ω * ((v : ℝ) - u)) P :=
    bmul ((wm.mul φm).mul φm) wφ2 (integrable_const _)
  have o1 := dN.oN u v huv _ a1 i2
  have o2 := dW.oW u v huv _ a4 i3
  have q1 := dN.qN u v huv w hw w1
  have q2 := scl' (dN.qC u v huv) a2 K0 wφ1
  have q3 := scl' (dW.qW u v huv) a3 (mul_pos K0 K0) wφ2
  have inner : ∀ ω, (∫ r in (u : ℝ)..v, (c (Y r.toNNReal ω) - φ ω) ^ 2) =
      (∫ r in (u : ℝ)..v, (c (Y r.toNNReal ω)) ^ 2) - 2 * φ ω * (∫ r in (u : ℝ)..v, c (Y r.toNNReal ω)) +
        φ ω * φ ω * ((v : ℝ) - u) := fun ω => by
    have cm' : Measurable fun r : ℝ => c (Y r.toNNReal ω) :=
      dN.cm.comp ((cY ω).comp continuous_real_toNNReal).measurable
    have k1 : IntervalIntegrable (fun r : ℝ => c (Y r.toNNReal ω)) volume u v :=
      (intervalIntegrable_const (c := K)).mono_fun' cm'.aestronglyMeasurable
        (Filter.Eventually.of_forall fun r => dN.bc _)
    have k2 : IntervalIntegrable (fun r : ℝ => (c (Y r.toNNReal ω)) ^ 2) volume u v :=
      (intervalIntegrable_const (c := K ^ 2)).mono_fun' (cm'.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun r => ab (dN.bc _))
    have e : ∀ r : ℝ, (c (Y r.toNNReal ω) - φ ω) ^ 2 =
        ((c (Y r.toNNReal ω)) ^ 2 - 2 * φ ω * c (Y r.toNNReal ω)) + φ ω * φ ω := fun r => by ring
    simp_rw [e]
    rw [intervalIntegral.integral_add (k2.sub (k1.const_mul _)) intervalIntegrable_const,
      intervalIntegral.integral_sub k2 (k1.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have L : ∀ ω, w ω * (S ω + (N v ω - N u ω - φ ω * (W v ω - W u ω))) ^ 2 =
      ((((w ω * S ω ^ 2 + 2 * (w ω * S ω * (N v ω - N u ω))) - 2 * (w ω * S ω * φ ω * (W v ω - W u ω))) +
        w ω * (N v ω - N u ω) ^ 2) - 2 * (w ω * φ ω * ((N v ω - N u ω) * (W v ω - W u ω)))) +
        w ω * φ ω * φ ω * (W v ω - W u ω) ^ 2 := fun ω => by ring
  have R : ∀ ω, w ω * (∫ r in (u : ℝ)..v, (c (Y r.toNNReal ω) - φ ω) ^ 2) =
      (w ω * (∫ r in (u : ℝ)..v, (c (Y r.toNNReal ω)) ^ 2) -
        2 * (w ω * φ ω * ∫ r in (u : ℝ)..v, c (Y r.toNNReal ω))) +
        w ω * φ ω * φ ω * ((v : ℝ) - u) := fun ω => by rw [inner]; ring
  simp_rw [L, R]
  have l2 : Integrable (fun ω => w ω * (∫ r in (u : ℝ)..v, (c (Y r.toNNReal ω)) ^ 2) -
      2 * (w ω * φ ω * ∫ r in (u : ℝ)..v, c (Y r.toNNReal ω))) P := j1.sub (j2.const_mul 2)
  rw [lin6 i1 i2 i3 i4 i5 i6, integral_add l2 j3, integral_sub j1 (j2.const_mul 2),
    integral_const_mul, o1, o2, q1, q2, q3]
  ring

/-- The Riemann sum of a frozen coefficient. -/
noncomputable def rs (W : ℝ≥0 → Ω → ℝ) (q h : ℝ≥0) (φ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, φ j ω * (W (q + (j + 1 : ℕ) * h) ω - W (q + j * h) ω)

theorem gm (q h : ℝ≥0) {i j : ℕ} (hij : i ≤ j) : q + i * h ≤ q + j * h := by gcongr

theorem sum (dW : Wd P F W) (dN : Drv P F W Y N c K) (K0 : 0 < K)
    (cY : ∀ ω, Continuous fun t => Y t ω) (Ym : ∀ t, Measurable (Y t)) (q h : ℝ≥0)
    {w : Ω → ℝ} (hw : AEStronglyMeasurable[F q] w P) (w1 : ∀ ω, |w ω| ≤ 1)
    {φ : ℕ → Ω → ℝ} (hφ : ∀ j : ℕ, AEStronglyMeasurable[F (q + j * h)] (φ j) P)
    (bφ : ∀ j ω, |φ j ω| ≤ K) (n : ℕ) :
    AEStronglyMeasurable[F (q + n * h)] (fun ω => N (q + n * h) ω - N q ω - rs W q h φ n ω) P ∧
    MemLp (fun ω => N (q + n * h) ω - N q ω - rs W q h φ n ω) 2 P ∧
    ∫ ω, w ω * (N (q + n * h) ω - N q ω - rs W q h φ n ω) ^ 2 ∂P =
      ∑ j ∈ Finset.range n, ∫ ω, w ω * (∫ r in ((q + j * h : ℝ≥0) : ℝ)..((q + (j + 1 : ℕ) * h : ℝ≥0) : ℝ),
        (c (Y r.toNNReal ω) - φ j ω) ^ 2) ∂P := by
  induction n with
  | zero =>
    have e : (fun ω => N (q + (0 : ℕ) * h) ω - N q ω - rs W q h φ 0 ω) = fun _ => 0 := by
      funext ω; simp [rs]
    rw [e]
    refine ⟨aestronglyMeasurable_const, memLp_const _, ?_⟩
    simp [rs]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hle := gm q h (Nat.le_succ n)
    have e : ∀ ω, N (q + (n + 1 : ℕ) * h) ω - N q ω - rs W q h φ (n + 1) ω =
        (N (q + n * h) ω - N q ω - rs W q h φ n ω) +
          (N (q + (n + 1 : ℕ) * h) ω - N (q + n * h) ω -
            φ n ω * (W (q + (n + 1 : ℕ) * h) ω - W (q + n * h) ω)) := fun ω => by
      simp only [rs, Finset.sum_range_succ]; ring
    have bb : MemLp (fun ω => φ n ω * (W (q + (n + 1 : ℕ) * h) ω - W (q + n * h) ω)) 2 P := by
      have DW : MemLp (fun ω => W (q + (n + 1 : ℕ) * h) ω - W (q + n * h) ω) 2 P :=
        (dW.W2 _).sub (dW.W2 _)
      refine MemLp.of_le_mul (c := K) DW ((aef (hφ n)).mul DW.1) (Filter.Eventually.of_forall fun ω => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (bφ n ω) (norm_nonneg _)
    simp_rw [e]
    refine ⟨?_, ?_, ?_⟩
    · exact (h1.mono (F.mono hle)).add (((dN.aN _).sub ((dN.aN _).mono (F.mono hle))).sub
        (((hφ n).mono (F.mono hle)).mul ((dW.aW _).aestronglyMeasurable.sub
          ((dW.aW _).aestronglyMeasurable.mono (F.mono hle)))))
    · exact h2.add (((dN.N2 _).sub (dN.N2 _)).sub bb)
    · rw [step dW dN K0 cY Ym hle (hw.mono (F.mono le_self_add)) w1 h1 h2 (hφ n) (bφ n), h3,
        Finset.sum_range_succ]

end

theorem gridsum (z : ℝ≥0 → ℝ) {N s : ℝ≥0} (hN : 0 < N) (hs : s ≤ N) (n : ℕ) :
    ∃ r, s ≤ r ∧ r ≤ N ∧ (r : ℝ) ≤ s + (N : ℝ) / ((n : ℝ) + 1) ∧
      ∑ k ∈ Finset.range (n + 1), (if s ≤ k * (N / (n + 1 : ℕ)) then
        z ((k + 1 : ℕ) * (N / (n + 1 : ℕ))) - z (k * (N / (n + 1 : ℕ))) else 0) = z N - z r := by
  have n0 : (0 : ℝ≥0) < (n + 1 : ℕ) := by positivity
  set δ : ℝ≥0 := N / (n + 1 : ℕ) with hδ
  have δ0 : 0 < δ := div_pos hN n0
  have Ne : ((n + 1 : ℕ) : ℝ≥0) * δ = N := mul_div_cancel₀ _ n0.ne'
  set a := ⌈s / δ⌉₊ with ha
  have iff : ∀ k : ℕ, s ≤ k * δ ↔ a ≤ k := fun k => by rw [ha, Nat.ceil_le, div_le_iff₀ δ0]
  have an : a ≤ n + 1 := (iff _).mp (by rw [Ne]; exact hs)
  refine ⟨a * δ, (iff a).mpr le_rfl, ?_, ?_, ?_⟩
  · rw [← Ne]; gcongr
  · have h1 := Nat.ceil_lt_add_one (a := s / δ) zero_le
    have h2 : (a : ℝ≥0) * δ ≤ s + δ := by
      calc (a : ℝ≥0) * δ ≤ (s / δ + 1) * δ := by gcongr
        _ = s + δ := by rw [add_mul, div_mul_cancel₀ _ δ0.ne', one_mul]
    have h3 : (((a : ℝ≥0) * δ : ℝ≥0) : ℝ) ≤ ((s + δ : ℝ≥0) : ℝ) := by exact_mod_cast h2
    refine h3.trans (le_of_eq ?_)
    rw [hδ]; push_cast; ring
  · simp_rw [iff]
    rw [← Finset.sum_filter]
    have : (Finset.range (n + 1)).filter (fun k => a ≤ k) = Finset.Ico a (n + 1) := by
      ext k; simp [and_comm]
    rw [this, Finset.sum_Ico_sub (fun k => z ((k : ℕ) * δ)) an, Ne]

theorem gridlim {z : ℝ≥0 → ℝ} (hz : Continuous z) {N s : ℝ≥0} (hN : 0 < N) (hs : s ≤ N) :
    Filter.Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), (if s ≤ k * (N / (n + 1 : ℕ)) then
        z ((k + 1 : ℕ) * (N / (n + 1 : ℕ))) - z (k * (N / (n + 1 : ℕ))) else 0))
      Filter.atTop (nhds (z N - z s)) := by
  choose r h1 _ h3 h4 using fun n => gridsum z hN hs n
  simp_rw [h4]
  refine tendsto_const_nhds.sub ((hz.tendsto s).comp ?_)
  rw [← NNReal.tendsto_coe]
  have h5 : Filter.Tendsto (fun n : ℕ => (s : ℝ) + (N : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds s) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (N : ℝ)).const_add (s : ℝ)
    simpa [div_eq_mul_inv] using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5
    (fun n => by exact_mod_cast h1 n) h3

section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] in
theorem aeLim {t : ℝ≥0} {U : ℕ → Ω → ℝ} {φ : Ω → ℝ} (h : ∀ n, AEStronglyMeasurable[F t] (U n) P)
    (hl : ∀ ω, Filter.Tendsto (fun n => U n ω) Filter.atTop (nhds (φ ω))) :
    AEStronglyMeasurable[F t] φ P := by
  choose G h1 h2 using h
  have h3 : ∀ n : ℕ, Measurable[F t] (G n) := fun n => (h1 n).measurable
  have h4 : Measurable[F t] (fun ω => Filter.limsup (fun n => G n ω) Filter.atTop) := Measurable.limsup h3
  refine ⟨_, h4.stronglyMeasurable, ?_⟩
  filter_upwards [ae_all_iff.mpr h2] with ω a
  exact (((hl ω).congr a).limsup_eq).symm

omit [IsProbabilityMeasure P] in
theorem aeSum {t : ℝ≥0} (n : ℕ) {f : ℕ → Ω → ℝ}
    (h : ∀ k ∈ Finset.range n, AEStronglyMeasurable[F t] (f k) P) :
    AEStronglyMeasurable[F t] (fun ω => ∑ k ∈ Finset.range n, f k ω) P := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact aestronglyMeasurable_const
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun k hk => h k (Finset.mem_range.mpr
      ((Finset.mem_range.mp hk).trans (Nat.lt_succ_self n)))).add
        (h n (Finset.mem_range.mpr (Nat.lt_succ_self n)))

open Classical in
omit [IsProbabilityMeasure P] in
/-- The value of a continuous process at a stopping time is known at that time. -/
theorem valm {Z : ℝ≥0 → Ω → ℝ} (cZ : ∀ ω, Continuous fun t => Z t ω)
    (aZ : ∀ t, AEStronglyMeasurable[F t] (Z t) P) {s : Ω → ℝ≥0} {ζ : Ω → ℝ}
    (hs : ∀ t, AEStronglyMeasurable[F t] (fun ω => if s ω ≤ t then ζ ω else 0) P) (t : ℝ≥0) :
    AEStronglyMeasurable[F t] (fun ω => if s ω ≤ t then ζ ω * Z (s ω) ω else 0) P := by
  rcases eq_zero_or_pos t with rfl | ht
  · refine ((hs 0).mul (aZ 0)).congr (Filter.Eventually.of_forall fun ω => ?_)
    by_cases h : s ω ≤ 0
    · simp only [Pi.mul_apply, if_pos h]; rw [le_antisymm h zero_le]
    · simp only [Pi.mul_apply, if_neg h, zero_mul]
  let τ : ℕ → ℕ → ℝ≥0 := fun n k => k * (t / (n + 1 : ℕ))
  have τN : ∀ n k, k ≤ n + 1 → τ n k ≤ t := fun n k hk => by
    have n0 : ((n + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
    calc τ n k ≤ (n + 1 : ℕ) * (t / (n + 1 : ℕ)) := by simp only [τ]; gcongr
      _ = t := mul_div_cancel₀ _ n0
  let U : ℕ → Ω → ℝ := fun n ω => (if s ω ≤ t then ζ ω else 0) * Z t ω -
    ∑ k ∈ Finset.range (n + 1), (if s ω ≤ τ n k then ζ ω else 0) * (Z (τ n (k + 1)) ω - Z (τ n k) ω)
  have Um : ∀ n, AEStronglyMeasurable[F t] (U n) P := fun n =>
    ((hs t).mul (aZ t)).sub (aeSum _ fun k hk =>
      ((hs _).mono (F.mono (τN n _ (Finset.mem_range.mp hk).le))).mul
        (((aZ _).mono (F.mono (τN n _ (Finset.mem_range.mp hk)))).sub
          ((aZ _).mono (F.mono (τN n _ (Finset.mem_range.mp hk).le)))))
  refine aeLim Um fun ω => ?_
  by_cases h : s ω ≤ t
  · have h1 := ((gridlim (cZ ω) ht h).const_mul (ζ ω)).const_sub (ζ ω * Z t ω)
    rw [show ζ ω * Z t ω - ζ ω * (Z t ω - Z (s ω) ω) = ζ ω * Z (s ω) ω by ring] at h1
    simp only [if_pos h]
    refine h1.congr fun n => ?_
    simp only [U, if_pos h]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [τ]
    split_ifs <;> simp
  · simp only [if_neg h]
    refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n => ?_)
    simp only [U, if_neg h, zero_mul, zero_sub]
    rw [Finset.sum_eq_zero, neg_zero]
    intro k hk
    rw [if_neg fun h2 => h (h2.trans (τN n _ (Finset.mem_range.mp hk).le)), zero_mul]

/-- Events known at a time, up to null sets. -/
def Ae (P : Measure Ω) (F : Filtration ℝ≥0 m) (t : ℝ≥0) (S : Ω → Prop) : Prop :=
  ∃ S' : Set Ω, MeasurableSet[F t] S' ∧ ∀ᵐ ω ∂P, S ω ↔ ω ∈ S'

omit [IsProbabilityMeasure P] in
theorem Ae.mono {s t : ℝ≥0} (hst : s ≤ t) {S : Ω → Prop} (h : Ae P F s S) : Ae P F t S := by
  obtain ⟨A, h1, h2⟩ := h; exact ⟨A, F.mono hst _ h1, h2⟩
omit [IsProbabilityMeasure P] in
theorem Ae.and {t : ℝ≥0} {S T : Ω → Prop} (h : Ae P F t S) (h' : Ae P F t T) :
    Ae P F t fun ω => S ω ∧ T ω := by
  obtain ⟨A, h1, h2⟩ := h; obtain ⟨B, h3, h4⟩ := h'
  refine ⟨A ∩ B, h1.inter h3, ?_⟩
  filter_upwards [h2, h4] with ω a b; rw [a, b]; rfl
omit [IsProbabilityMeasure P] in
theorem Ae.or {t : ℝ≥0} {S T : Ω → Prop} (h : Ae P F t S) (h' : Ae P F t T) :
    Ae P F t fun ω => S ω ∨ T ω := by
  obtain ⟨A, h1, h2⟩ := h; obtain ⟨B, h3, h4⟩ := h'
  refine ⟨A ∪ B, h1.union h3, ?_⟩
  filter_upwards [h2, h4] with ω a b; rw [a, b]; rfl
omit [IsProbabilityMeasure P] in
theorem Ae.not {t : ℝ≥0} {S : Ω → Prop} (h : Ae P F t S) : Ae P F t fun ω => ¬ S ω := by
  obtain ⟨A, h1, h2⟩ := h
  refine ⟨Aᶜ, h1.compl, ?_⟩
  filter_upwards [h2] with ω a; rw [a]; rfl
omit [IsProbabilityMeasure P] in
theorem Ae.all {t : ℝ≥0} {S : ℕ → Ω → Prop} (h : ∀ n, Ae P F t (S n)) : Ae P F t fun ω => ∀ n, S n ω := by
  choose A h1 h2 using h
  refine ⟨⋂ n, A n, MeasurableSet.iInter h1, ?_⟩
  filter_upwards [ae_all_iff.mpr h2] with ω a; simp only [a, Set.mem_iInter]
omit [IsProbabilityMeasure P] in
theorem Ae.ex {t : ℝ≥0} {S : ℕ → Ω → Prop} (h : ∀ n, Ae P F t (S n)) : Ae P F t fun ω => ∃ n, S n ω := by
  choose A h1 h2 using h
  refine ⟨⋃ n, A n, MeasurableSet.iUnion h1, ?_⟩
  filter_upwards [ae_all_iff.mpr h2] with ω a; simp only [a, Set.mem_iUnion]
omit [IsProbabilityMeasure P] in
theorem Ae.const {t : ℝ≥0} (q : Prop) : Ae P F t fun _ : Ω => q := by
  by_cases h : q
  · exact ⟨Set.univ, @MeasurableSet.univ _ (F t), by simp [h]⟩
  · exact ⟨∅, @MeasurableSet.empty _ (F t), by simp [h]⟩
omit [IsProbabilityMeasure P] in
theorem Ae.le {t : ℝ≥0} {φ : Ω → ℝ} (h : AEStronglyMeasurable[F t] φ P) (c : ℝ) :
    Ae P F t fun ω => φ ω ≤ c := by
  obtain ⟨φ', h1, h2⟩ := h
  have h3 : Measurable[F t] φ' := h1.measurable
  refine ⟨{ω | φ' ω ≤ c}, h3 measurableSet_Iic, ?_⟩
  filter_upwards [h2] with ω a; rw [a]
omit [IsProbabilityMeasure P] in
theorem Ae.congr' {t : ℝ≥0} {S T : Ω → Prop} (h : Ae P F t S) (e : ∀ᵐ ω ∂P, S ω ↔ T ω) : Ae P F t T := by
  obtain ⟨A, h1, h2⟩ := h
  exact ⟨A, h1, by filter_upwards [h2, e] with ω a b; rw [← b, a]⟩
omit [IsProbabilityMeasure P] in
theorem Ae.congr {t : ℝ≥0} {S T : Ω → Prop} (h : Ae P F t S) (e : ∀ ω, S ω ↔ T ω) : Ae P F t T := by
  obtain ⟨A, h1, h2⟩ := h
  exact ⟨A, h1, by filter_upwards [h2] with ω a; rw [← e, a]⟩
open Classical in
omit [IsProbabilityMeasure P] in
theorem Ae.ind {t : ℝ≥0} {S : Ω → Prop} (h : Ae P F t S) :
    AEStronglyMeasurable[F t] (fun ω => if S ω then (1 : ℝ) else 0) P := by
  obtain ⟨A, h1, h2⟩ := h
  refine ⟨A.indicator fun _ => 1, stronglyMeasurable_const.indicator h1, ?_⟩
  filter_upwards [h2] with ω a; simp only [a, Set.indicator_apply]

/-- A countable set of times below a time, containing it and dense there. -/
noncomputable def dt (t : ℝ≥0) (n : ℕ) : ℝ≥0 := min t (TopologicalSpace.denseSeq ℝ≥0 n)

theorem dt_le (t : ℝ≥0) (n : ℕ) : dt t n ≤ t := min_le_left _ _

theorem dt_ex {t r : ℝ≥0} (hr : r ≤ t) {O : Set ℝ≥0} (hO : IsOpen O) (h : r ∈ O) :
    ∃ n, dt t n ∈ O ∧ r ≤ dt t n := by
  rcases eq_or_lt_of_le hr with rfl | hlt
  · obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
      isOpen_Ioi (⟨r + 1, by simp⟩ : (Set.Ioi r).Nonempty)
    have : dt r n = r := min_eq_left (le_of_lt hn)
    exact ⟨n, by rwa [this], this.ge⟩
  · obtain ⟨u, hu, hu'⟩ := exists_Ico_subset_of_mem_nhds (hO.mem_nhds h) ⟨t, hlt⟩
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
      isOpen_Ioo (Set.nonempty_Ioo.mpr (lt_min hu hlt) : (Set.Ioo r (min u t)).Nonempty)
    have : dt t n = TopologicalSpace.denseSeq ℝ≥0 n :=
      min_eq_right ((le_of_lt hn.2).trans (min_le_right _ _))
    rw [← this] at hn
    exact ⟨n, hu' ⟨hn.1.le, hn.2.trans_le (min_le_left _ _)⟩, hn.1.le⟩

omit [IsProbabilityMeasure P] in
/-- First time after `s` at which `Ψ` is not positive, with a cap. -/
theorem hit {Ψ : ℝ≥0 → Ω → ℝ} (cΨ : ∀ ω, Continuous fun t => Ψ t ω)
    (aΨ : ∀ t, AEStronglyMeasurable[F t] (Ψ t) P) {s : Ω → ℝ≥0}
    (hs : ∀ t, Ae P F t fun ω => s ω ≤ t) (L : ℝ≥0) :
    ∃ T : Ω → ℝ≥0, (∀ t, Ae P F t fun ω => T ω ≤ t) ∧ ∀ ω, s ω ≤ T ω ∧ T ω ≤ s ω + L ∧
      (∀ r, s ω ≤ r → r < T ω → 0 < Ψ r ω) ∧ (Ψ (T ω) ω ≤ 0 ∨ T ω = s ω + L) := by
  let A : Ω → Set ℝ≥0 := fun ω => {r | s ω ≤ r ∧ (Ψ r ω ≤ 0 ∨ s ω + L ≤ r)}
  have cA : ∀ ω, IsClosed (A ω) := fun ω =>
    isClosed_Ici.inter ((isClosed_le (cΨ ω) continuous_const).union isClosed_Ici)
  have top : ∀ ω, s ω + L ∈ A ω := fun ω => ⟨le_add_of_nonneg_right zero_le, Or.inr le_rfl⟩
  have mem : ∀ ω, sInf (A ω) ∈ A ω := fun ω => (cA ω).csInf_mem ⟨_, top ω⟩ (OrderBot.bddBelow _)
  have le : ∀ ω r, r ∈ A ω → sInf (A ω) ≤ r := fun ω r hr => csInf_le (OrderBot.bddBelow _) hr
  refine ⟨fun ω => sInf (A ω), fun t => ?_, fun ω => ⟨(mem ω).1, le ω _ (top ω), ?_, ?_⟩⟩
  · have e1 : Ae P F t fun ω => s ω + L ≤ t := by
      by_cases h : L ≤ t
      · refine ((hs (t - L)).mono tsub_le_self).congr fun ω => ?_
        exact le_tsub_iff_right h
      · refine (Ae.const False).congr fun ω => ⟨False.elim, fun h' => h ?_⟩
        exact le_trans (le_add_of_nonneg_left zero_le) h'
    have e2 : Ae P F t fun ω => ∀ n : ℕ, ∃ k : ℕ, s ω ≤ dt t k ∧ Ψ (dt t k) ω ≤ 1 / ((n : ℝ) + 1) :=
      Ae.all fun n => Ae.ex fun k => ((hs _).mono (dt_le t k)).and
        (Ae.le ((aΨ _).mono (F.mono (dt_le t k))) _)
    refine (e1.or ((hs t).and e2)).congr fun ω => ⟨?_, fun h => ?_⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact (le ω _ (top ω)).trans h
      · obtain ⟨r0, hr0, hmin⟩ := (isCompact_Icc (a := s ω) (b := t)).exists_isMinOn
          (Set.nonempty_Icc.mpr h1) (cΨ ω).continuousOn
        have : Ψ r0 ω ≤ 0 := by
          refine le_of_forall_pos_le_add fun ε hε => ?_
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          obtain ⟨k, h3, h4⟩ := h2 n
          have := hmin (Set.mem_Icc.mpr ⟨h3, dt_le t k⟩)
          simp only [Set.mem_setOf_eq] at this
          linarith
        exact (le ω r0 ⟨hr0.1, Or.inl this⟩).trans hr0.2
    · obtain ⟨h1, h2 | h2⟩ := mem ω
      · refine Or.inr ⟨h1.trans h, fun n => ?_⟩
        obtain ⟨k, h3, h4⟩ := dt_ex h (isOpen_lt (cΨ ω) continuous_const :
          IsOpen {r | Ψ r ω < 1 / ((n : ℝ) + 1)}) (lt_of_le_of_lt h2 (by positivity))
        exact ⟨k, h1.trans h4, le_of_lt h3⟩
      · exact Or.inl (h2.trans h)
  · intro r h1 h2
    by_contra h3
    exact absurd (le ω r ⟨h1, Or.inl (not_lt.mp h3)⟩) (not_le.mpr h2)
  · rcases (mem ω).2 with h | h
    · exact Or.inl h
    · exact Or.inr (le_antisymm (le ω _ (top ω)) h)

end

namespace B
/-- The martingale characterization of a Brownian motion, without the start. -/
structure BM {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ) : Prop where
  mart : Martingale X F P
  sq : Martingale (fun t ω => X t ω ^ 2 - (t : ℝ)) F P
  cont : ∀ᵐ ω ∂P, Continuous fun t => X t ω

theorem mlt {Ω : Type} {m0 : MeasurableSpace Ω} {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) :
    MeasurableSet {ω | c < |f ω|} := measurableSet_lt measurable_const hf.abs

theorem mle {Ω : Type} {m0 : MeasurableSpace Ω} {f : Ω → ℝ} (hf : Measurable f) (c : ℝ) :
    MeasurableSet {ω | |f ω| ≤ c} := measurableSet_le hf.abs measurable_const

section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}

theorem BM.neg (h : BM P F X) : BM P F (fun t ω => -X t ω) := by
  refine ⟨h.mart.neg, ?_, ?_⟩
  · have := h.sq
    simpa only [neg_sq] using this
  · filter_upwards [h.cont] with ω hω using hω.neg

theorem orth0 {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    {u v : ℝ≥0} (huv : u ≤ v) {φ : Ω → ℝ}
    (hφ : StronglyMeasurable[F u] φ) (hi : Integrable (fun ω => φ ω * (M v ω - M u ω)) P) :
    ∫ ω, φ ω * (M v ω - M u ω) ∂P = 0 := by
  have h1 := condExp_mul_of_stronglyMeasurable_left (m := F u) (g := M v - M u) hφ hi
    ((hM.integrable v).sub (hM.integrable u))
  have h3 : P[M v - M u | F u] =ᵐ[P] 0 := by
    refine (condExp_sub (hM.integrable v) (hM.integrable u) _).trans ?_
    filter_upwards [hM.condExp_ae_eq huv, hM.condExp_ae_eq (le_refl u)] with ω a b
    simp [a, b]
  have h4 : ∫ ω, (P[φ * (M v - M u) | F u]) ω ∂P = ∫ ω, (φ * (M v - M u)) ω ∂P :=
    integral_condExp (F.le u)
  have h5 : ∫ ω, (P[φ * (M v - M u) | F u]) ω ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [h1, h3] with ω a b
      rw [a]; simp [b]
  rw [h5] at h4
  exact h4.symm

theorem BM.sm (h : BM P F X) (t : ℝ≥0) : StronglyMeasurable[F t] (X t) :=
  h.mart.stronglyMeasurable t

theorem BM.sm' (h : BM P F X) {t u : ℝ≥0} (htu : t ≤ u) : StronglyMeasurable[F u] (X t) :=
  (h.mart.stronglyMeasurable t).mono (F.mono htu)

theorem BM.meas (h : BM P F X) (t : ℝ≥0) : Measurable (X t) :=
  ((h.sm t).mono (F.le t)).measurable

theorem BM.l2 (h : BM P F X) (t : ℝ≥0) : MemLp (X t) 2 P := by
  rw [memLp_two_iff_integrable_sq ((h.sm t).mono (F.le t)).aestronglyMeasurable]
  have := (h.sq.integrable t).add (integrable_const (t : ℝ))
  refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
  simp

theorem BM.d2 (h : BM P F X) (u v : ℝ≥0) : MemLp (fun ω => X v ω - X u ω) 2 P :=
  (h.l2 v).sub (h.l2 u)

theorem BM.i2 (h : BM P F X) (u v : ℝ≥0) :
    Integrable (fun ω => (X v ω - X u ω) ^ 2) P := (h.d2 u v).integrable_sq

theorem ind_mul (E : Set Ω) (φ f : Ω → ℝ) :
    E.indicator (fun ω => φ ω * f ω) = fun ω => E.indicator φ ω * f ω := by
  ext ω; by_cases hω : ω ∈ E <;> simp [hω]

theorem set3 {a b d : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P)
    (hd : Integrable d P) (E : Set Ω) (c e : ℝ) :
    ∫ ω in E, (a ω + c * b ω + e * d ω) ∂P =
      ∫ ω in E, a ω ∂P + c * ∫ ω in E, b ω ∂P + e * ∫ ω in E, d ω ∂P := by
  have h1 : IntegrableOn (fun ω => a ω + c * b ω) E P := (ha.add (hb.const_mul c)).integrableOn
  rw [integral_add h1 (hd.const_mul e).integrableOn,
    integral_add ha.integrableOn (hb.const_mul c).integrableOn, integral_const_mul,
    integral_const_mul]

theorem BM.lin (h : BM P F X) {u v : ℝ≥0} (huv : u ≤ v) {E : Set Ω}
    (hE : MeasurableSet[F u] E) {φ : Ω → ℝ} (hφ : StronglyMeasurable[F u] φ)
    (h2 : MemLp φ 2 P) : ∫ ω in E, φ ω * (X v ω - X u ω) ∂P = 0 := by
  rw [← integral_indicator (F.le u _ hE), ind_mul]
  exact orth0 h.mart huv (hφ.indicator hE)
    ((h2.indicator (F.le u _ hE)).integrable_mul (h.d2 u v))

theorem bdd_i {φ f : Ω → ℝ} {C : ℝ} (hφ : AEStronglyMeasurable φ P) (hb : ∀ ω, |φ ω| ≤ C)
    (hf : Integrable f P) : Integrable (fun ω => φ ω * f ω) P :=
  hf.bdd_mul hφ (Filter.Eventually.of_forall hb)

theorem bdd_l2 {φ : Ω → ℝ} {C : ℝ} (hφ : AEStronglyMeasurable φ P) (hb : ∀ ω, |φ ω| ≤ C) :
    MemLp φ 2 P := MemLp.of_bound hφ C (Filter.Eventually.of_forall hb)

theorem BM.quad (h : BM P F X) {u v : ℝ≥0} (huv : u ≤ v) {E : Set Ω}
    (hE : MeasurableSet[F u] E) {φ : Ω → ℝ} (hφ : StronglyMeasurable[F u] φ)
    (hb : ∀ ω, |φ ω| ≤ 1) :
    ∫ ω in E, φ ω * (X v ω - X u ω) ^ 2 ∂P = (v - u : ℝ) * ∫ ω in E, φ ω ∂P := by
  have hm := (hφ.mono (F.le u)).aestronglyMeasurable (μ := P)
  have hE' := F.le u _ hE
  have l2 : MemLp (fun ω => φ ω * X u ω) 2 P := by
    refine (h.l2 u).of_le (hm.mul ((h.sm u).mono (F.le u)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb ω)
  have i1 : Integrable (fun ω => φ ω * ((X v ω ^ 2 - (v : ℝ)) - (X u ω ^ 2 - (u : ℝ)))) P :=
    bdd_i hm hb ((h.sq.integrable v).sub (h.sq.integrable u))
  have e1 : ∫ ω in E, φ ω * ((X v ω ^ 2 - (v : ℝ)) - (X u ω ^ 2 - (u : ℝ))) ∂P = 0 := by
    rw [← integral_indicator hE', ind_mul]
    refine orth0 h.sq huv (hφ.indicator hE) ?_
    rw [← ind_mul]
    exact i1.indicator hE'
  have e2 := h.lin huv hE (hφ.mul (h.sm u)) l2
  have i2 : Integrable (fun ω => (φ * X u) ω * (X v ω - X u ω)) P := l2.integrable_mul (h.d2 u v)
  have i3 : Integrable φ P := (bdd_l2 hm hb).integrable one_le_two
  have : ∀ ω, φ ω * (X v ω - X u ω) ^ 2 =
      φ ω * ((X v ω ^ 2 - (v : ℝ)) - (X u ω ^ 2 - (u : ℝ))) + (-2) * ((φ * X u) ω * (X v ω - X u ω))
        + (v - u : ℝ) * φ ω := by
    intro ω; simp only [Pi.mul_apply]; ring
  simp_rw [this]
  rw [set3 i1 i2 i3, e1, e2]
  ring

theorem BM.quad1 (h : BM P F X) {u v : ℝ≥0} (huv : u ≤ v) {E : Set Ω}
    (hE : MeasurableSet[F u] E) :
    ∫ ω in E, (X v ω - X u ω) ^ 2 ∂P = (v - u : ℝ) * P.real E := by
  have := h.quad huv hE (φ := fun _ => 1) stronglyMeasurable_const (by simp)
  simpa using this

theorem BM.mono (h : BM P F X) {s u v : ℝ≥0} (hsu : s ≤ u) (huv : u ≤ v) {E : Set Ω}
    (hE : MeasurableSet[F u] E) :
    ∫ ω in E, (X u ω - X s ω) ^ 2 ∂P ≤ ∫ ω in E, (X v ω - X s ω) ^ 2 ∂P := by
  have e2 := h.lin huv hE ((h.sm u).sub (h.sm' hsu)) (h.d2 s u)
  have i2 : Integrable (fun ω => (X u - X s) ω * (X v ω - X u ω)) P :=
    (h.d2 s u).integrable_mul (h.d2 u v)
  have : ∀ ω, (X v ω - X s ω) ^ 2 = (X u ω - X s ω) ^ 2 +
      2 * ((X u - X s) ω * (X v ω - X u ω)) + 1 * (X v ω - X u ω) ^ 2 := by
    intro ω; simp only [Pi.sub_apply]; ring
  simp_rw [this]
  rw [set3 (h.i2 s u) i2 (h.i2 u v), e2]
  have : 0 ≤ ∫ ω in E, (X v ω - X u ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  linarith

/-- Discrete maximal inequality on a set of the past. -/
theorem BM.maxd (h : BM P F X) (s δ : ℝ≥0) (n : ℕ) {A : Set Ω} (hA : MeasurableSet[F s] A)
    {r : ℝ} (hr : 0 ≤ r) :
    r ^ 2 * (P.real A - P.real {ω | ω ∈ A ∧ ∀ j ≤ n, |X (s + j * δ) ω - X s ω| ≤ r}) ≤
      n * δ * P.real A := by
  set τ : ℕ → ℝ≥0 := fun i => s + i * δ with hτ
  have τm : Monotone τ := fun a b hab => by
    simp only [hτ]; gcongr
  have τ0 : ∀ i, s ≤ τ i := fun i => le_self_add
  let B : ℕ → Set Ω := fun i => {ω | ω ∈ A ∧ ∀ j ≤ i, |X (τ j) ω - X s ω| ≤ r}
  have hB : ∀ i, MeasurableSet[F (τ i)] (B i) := by
    intro i
    have : B i = A ∩ ⋂ j, ⋂ (_ : j ≤ i), {ω | |X (τ j) ω - X s ω| ≤ r} := by
      ext ω; simp [B]
    rw [this]
    refine (F.mono (τ0 i) _ hA).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_)
    exact mle ((h.sm' (τm hj)).sub (h.sm' (τ0 i))).measurable r
  have hBm : ∀ i, MeasurableSet (B i) := fun i => F.le _ _ (hB i)
  have hsub : ∀ i, B (i + 1) ⊆ B i := fun i ω hω => ⟨hω.1, fun j hj => hω.2 j (by omega)⟩
  have key : ∀ i ≤ n, r ^ 2 * (P.real A - P.real (B i)) ≤
      ∫ ω in A, (X (τ n) ω - X s ω) ^ 2 ∂P - ∫ ω in B i, (X (τ n) ω - X s ω) ^ 2 ∂P := by
    intro i
    induction i with
    | zero =>
      intro _
      have : B 0 = A := by
        ext ω; simp [B, hτ, hr]
      rw [this]; simp
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hC : MeasurableSet[F (τ (i + 1))] (B i \ B (i + 1)) :=
        (F.mono (τm (Nat.le_succ i)) _ (hB i)).diff (hB (i + 1))
      have h2 := h.mono (τ0 (i + 1)) (τm hi) hC
      have h3 : r ^ 2 * P.real (B i \ B (i + 1)) ≤
          ∫ ω in B i \ B (i + 1), (X (τ (i + 1)) ω - X s ω) ^ 2 ∂P := by
        rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
        refine setIntegral_mono_on (integrable_const _).integrableOn (h.i2 _ _).integrableOn
          (F.le _ _ hC) fun ω hω => ?_
        have : r < |X (τ (i + 1)) ω - X s ω| := by
          by_contra hc
          refine hω.2 ⟨hω.1.1, fun j hj => ?_⟩
          rcases Nat.lt_or_ge j (i + 1) with hj' | hj'
          · exact hω.1.2 j (by omega)
          · rw [show j = i + 1 by omega]; exact not_lt.mp hc
        rw [← sq_abs (X (τ (i + 1)) ω - X s ω)]
        exact pow_le_pow_left₀ hr this.le 2
      rw [measureReal_sdiff (hsub i) (hBm (i + 1))] at h3
      rw [setIntegral_sdiff (f := fun ω => (X (τ n) ω - X s ω) ^ 2) (hBm (i + 1))
        (h.i2 _ _).integrableOn (hsub i)] at h2
      linarith
  have h1 := key n le_rfl
  have h2 := h.quad1 (τ0 n) hA
  have h3 : 0 ≤ ∫ ω in B n, (X (τ n) ω - X s ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have h4 : ((τ n : ℝ≥0) : ℝ) - s = n * δ := by simp [hτ]
  rw [h2, h4] at h1
  exact h1.trans (by linarith)

theorem cos_step {x y ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    Real.cos (x + y) ≤ Real.cos x - Real.sin x * y - Real.cos x * y ^ 2 / 2 + ε / 2 * y ^ 2 +
      (if ε < |y| then 4 / ε ^ 2 * y ^ 2 else 0) := by
  have c := abs_le.mp (Real.abs_cos_le_one x)
  have s := abs_le.mp (Real.abs_sin_le_one x)
  split_ifs with hy
  · have h1 : 1 ≤ |y| / ε := (one_le_div he).mpr hy.le
    have h2 : 4 / ε ^ 2 * y ^ 2 = 4 * (|y| / ε) ^ 2 := by rw [div_pow, sq_abs]; ring
    have h3 : |y| ≤ |y| / ε := le_div_self (abs_nonneg _) he he1
    have h4 : y ^ 2 ≤ (|y| / ε) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have h5 : -(Real.sin x * y) ≥ -|y| := by
      have : |Real.sin x * y| ≤ |y| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one x)
      linarith [(abs_le.mp this).2]
    have h6 := Real.cos_le_one (x + y)
    have h7 : Real.cos x * y ^ 2 ≤ y ^ 2 := by nlinarith [sq_nonneg y, Real.cos_le_one x]
    have h8 : 0 ≤ ε / 2 * y ^ 2 := by positivity
    rw [h2]
    nlinarith
  · push Not at hy
    have hy1 := hy.trans he1
    have a := abs_le.mp (Real.cos_bound hy1)
    have b := abs_le.mp (Real.sin_bound hy1)
    have hs := sq_abs y
    have hn := abs_nonneg y
    have e1 : |y| ^ 4 ≤ ε * y ^ 2 := by
      have : |y| ^ 4 = |y| * |y| * |y| ^ 2 := by ring
      rw [this, hs]
      have : |y| * |y| ≤ ε * 1 := mul_le_mul hy hy1 hn he.le
      nlinarith [sq_nonneg y]
    have e2 : |y ^ 3| ≤ ε * y ^ 2 := by
      rw [abs_pow]
      have : |y| ^ 3 = |y| * |y| ^ 2 := by ring
      rw [this, hs]
      exact mul_le_mul_of_nonneg_right hy (sq_nonneg y)
    have e3 := abs_le.mp e2
    have p1 : Real.cos x * (Real.cos y - (1 - y ^ 2 / 2)) ≤ |y| ^ 4 * (5 / 96) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one x)).trans (Real.cos_bound hy1)
    have p2 : -(Real.sin x * (Real.sin y - (y - y ^ 3 / 6))) ≤ |y| ^ 4 / 100 := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one x)).trans
        ((Real.sin_bound hy1).trans ?_)
      have : |y| ^ 5 ≤ |y| ^ 4 := pow_le_pow_of_le_one hn hy1 (by norm_num)
      linarith
    have p3 : Real.sin x * (y ^ 3 / 6) ≤ ε * y ^ 2 / 6 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one x)).trans ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      linarith
    rw [Real.cos_add]
    nlinarith [mul_nonneg he.le (sq_nonneg y)]

/-- One grid step for the cosine, on a set of the past. -/
theorem BM.cos1 (h : BM P F X) {s u v : ℝ≥0} (hsu : s ≤ u) (huv : u ≤ v) {E : Set Ω}
    (hE : MeasurableSet[F u] E) {l ε : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) :
    ∫ ω in E, Real.cos (l * (X v ω - X s ω)) ∂P ≤
      (1 - l ^ 2 * (v - u : ℝ) / 2) * ∫ ω in E, Real.cos (l * (X u ω - X s ω)) ∂P +
        ε / 2 * (l ^ 2 * (v - u : ℝ)) * P.real E +
        4 / ε ^ 2 * l ^ 2 *
          ∫ ω in E ∩ {ω | ε < |l * (X v ω - X u ω)|}, (X v ω - X u ω) ^ 2 ∂P := by
  have hE' := F.le u _ hE
  have mD : ∀ a b, Measurable fun ω => X a ω - X b ω := fun a b => (h.meas a).sub (h.meas b)
  have mJ : MeasurableSet {ω | ε < |l * (X v ω - X u ω)|} :=
    measurableSet_lt measurable_const (((mD v u).const_mul l).abs)
  have mus : Measurable[F u] fun ω => l * (X u ω - X s ω) :=
    (((h.sm u).sub (h.sm' hsu)).measurable).const_mul l
  have sc : StronglyMeasurable[F u] fun ω => Real.cos (l * (X u ω - X s ω)) :=
    (Real.measurable_cos.comp mus).stronglyMeasurable
  have ss : StronglyMeasurable[F u] fun ω => Real.sin (l * (X u ω - X s ω)) :=
    (Real.measurable_sin.comp mus).stronglyMeasurable
  have cb : ∀ ω, |Real.cos (l * (X u ω - X s ω))| ≤ 1 := fun ω => Real.abs_cos_le_one _
  have sb : ∀ ω, |Real.sin (l * (X u ω - X s ω))| ≤ 1 := fun ω => Real.abs_sin_le_one _
  have sc' := (sc.mono (F.le u)).aestronglyMeasurable (μ := P)
  have ss' := (ss.mono (F.le u)).aestronglyMeasurable (μ := P)
  have q1 := h.quad huv hE sc cb
  have q2 := h.quad1 huv hE
  have q3 := h.lin huv hE ss (bdd_l2 ss' sb)
  have i0 : Integrable (fun ω => Real.cos (l * (X u ω - X s ω))) P :=
    (bdd_l2 sc' cb).integrable one_le_two
  have i1 : Integrable (fun ω => Real.sin (l * (X u ω - X s ω)) * (X v ω - X u ω)) P :=
    bdd_i ss' sb ((h.d2 u v).integrable one_le_two)
  have i2 : Integrable (fun ω => Real.cos (l * (X u ω - X s ω)) * (X v ω - X u ω) ^ 2) P :=
    bdd_i sc' cb (h.i2 u v)
  have i3 : Integrable ({ω | ε < |l * (X v ω - X u ω)|}.indicator
      fun ω => (X v ω - X u ω) ^ 2) P := (h.i2 u v).indicator mJ
  have iv : Integrable (fun ω => Real.cos (l * (X v ω - X s ω))) P :=
    (bdd_l2 (Real.measurable_cos.comp ((mD v s).const_mul l)).aestronglyMeasurable
      (fun ω => Real.abs_cos_le_one _)).integrable one_le_two
  have j1 : Integrable (fun ω => Real.cos (l * (X u ω - X s ω)) +
      (-l) * (Real.sin (l * (X u ω - X s ω)) * (X v ω - X u ω)) +
      (-(l ^ 2 / 2)) * (Real.cos (l * (X u ω - X s ω)) * (X v ω - X u ω) ^ 2)) P :=
    (i0.add (i1.const_mul _)).add (i2.const_mul _)
  have hp : ∀ ω, Real.cos (l * (X v ω - X s ω)) ≤
      (Real.cos (l * (X u ω - X s ω)) +
      (-l) * (Real.sin (l * (X u ω - X s ω)) * (X v ω - X u ω)) +
      (-(l ^ 2 / 2)) * (Real.cos (l * (X u ω - X s ω)) * (X v ω - X u ω) ^ 2)) +
      ε / 2 * l ^ 2 * (X v ω - X u ω) ^ 2 +
      4 / ε ^ 2 * l ^ 2 * {ω | ε < |l * (X v ω - X u ω)|}.indicator
        (fun ω => (X v ω - X u ω) ^ 2) ω := by
    intro ω
    have := cos_step (x := l * (X u ω - X s ω)) (y := l * (X v ω - X u ω)) he he1
    rw [show l * (X u ω - X s ω) + l * (X v ω - X u ω) = l * (X v ω - X s ω) by ring] at this
    refine this.trans (le_of_eq ?_)
    by_cases hc : ε < |l * (X v ω - X u ω)|
    · rw [if_pos hc, Set.indicator_of_mem (by exact hc)]; ring
    · rw [if_neg hc, Set.indicator_of_notMem (by exact hc)]; ring
  have j2 := ((j1.add ((h.i2 u v).const_mul (ε / 2 * l ^ 2))).add
    (i3.const_mul (4 / ε ^ 2 * l ^ 2)))
  have := setIntegral_mono (s := E) iv.integrableOn j2.integrableOn hp
  refine this.trans (le_of_eq ?_)
  simp only [Pi.add_apply]
  rw [set3 j1 (h.i2 u v) i3, set3 i0 i1 i2, q1, q2, q3, setIntegral_indicator mJ]
  ring

theorem BM.cosd (h : BM P F X) (s δ : ℝ≥0) (n : ℕ) (hn : 0 < n) {A : Set Ω}
    (hA : MeasurableSet[F s] A) {l ε R : ℝ} (hl : 0 < l) (hld : l ^ 2 * (n * δ) = 1)
    (he : 0 < ε) (he1 : ε ≤ 1) (hR : 0 < R) {J : Set Ω}
    (hJ : J = {ω | ∃ j < n, ε < |l * (X (s + (j + 1 : ℕ) * δ) ω - X (s + j * δ) ω)|}) :
    ∫ ω in A, Real.cos (l * (X (s + n * δ) ω - X s ω)) ∂P ≤
      ((1 - (1 / 2) / (n : ℝ)) ^ n + ε / 2 + 2 * (n * δ / R ^ 2)) * P.real A + 2 * P.real J +
      4 / ε ^ 2 * l ^ 2 * (2 * R ^ 2 * P.real J +
        2 * ∫ ω in J, (X (s + n * δ) ω - X s ω) ^ 2 ∂P) := by
  set τ : ℕ → ℝ≥0 := fun i => s + i * δ with hτ
  have τm : Monotone τ := fun a b hab => by
    simp only [hτ]; gcongr
  have τ0 : ∀ i, s ≤ τ i := fun i => le_self_add
  have τd : ∀ i, ((τ (i + 1) : ℝ≥0) : ℝ) - τ i = δ := fun i => by simp [hτ]; ring
  have mD : ∀ a b, Measurable fun ω => X a ω - X b ω := fun a b => (h.meas a).sub (h.meas b)
  have md : ∀ {i j k : ℕ}, j ≤ i → k ≤ i → Measurable[F (τ i)] fun ω => X (τ j) ω - X (τ k) ω :=
    fun hj hk => ((h.sm' (τm hj)).sub (h.sm' (τm hk))).measurable
  have mds : ∀ {i j : ℕ}, j ≤ i → Measurable[F (τ i)] fun ω => X (τ j) ω - X s ω :=
    fun hj => ((h.sm' (τm hj)).sub (h.sm' (τ0 _))).measurable
  let G : ℕ → Set Ω := fun i => {ω | ∃ j < i, ε < |l * (X (τ (j + 1)) ω - X (τ j) ω)|}
  let V : ℕ → Set Ω := fun i => {ω | ω ∈ A ∧ ∀ j ≤ i, |X (τ j) ω - X s ω| ≤ R}
  have hG : ∀ i, MeasurableSet[F (τ i)] (G i) := by
    intro i
    have : G i = ⋃ j, ⋃ (_ : j < i), {ω | ε < |l * (X (τ (j + 1)) ω - X (τ j) ω)|} := by
      ext ω; simp [G]
    rw [this]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj =>
      mlt ((md hj hj.le).const_mul l) ε
  have hV : ∀ i, MeasurableSet[F (τ i)] (V i) := by
    intro i
    have : V i = A ∩ ⋂ j, ⋂ (_ : j ≤ i), {ω | |X (τ j) ω - X s ω| ≤ R} := by
      ext ω; simp [V]
    rw [this]
    exact (F.mono (τ0 i) _ hA).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj =>
      mle (mds hj) R)
  let B : ℕ → Set Ω := fun i => V i \ G i
  have hB : ∀ i, MeasurableSet[F (τ i)] (B i) := fun i => (hV i).diff (hG i)
  have hBm : ∀ i, MeasurableSet (B i) := fun i => F.le _ _ (hB i)
  have hGm : ∀ i, MeasurableSet (G i) := fun i => F.le _ _ (hG i)
  have hsub : ∀ i, B (i + 1) ⊆ B i := fun i ω hω =>
    ⟨⟨hω.1.1, fun j hj => hω.1.2 j (by omega)⟩, fun ⟨j, hj, hc⟩ => hω.2 ⟨j, by omega, hc⟩⟩
  have hBA : ∀ i, B i ⊆ A := fun i ω hω => hω.1.1
  have gs : ∀ i, G i ⊆ G (i + 1) := fun i ω ⟨j, hj, hc⟩ => ⟨j, by omega, hc⟩
  have hAm := F.le _ _ hA
  let c : ℕ → Ω → ℝ := fun i ω => Real.cos (l * (X (τ i) ω - X s ω))
  have ic : ∀ i, Integrable (c i) P := fun i =>
    (bdd_l2 (Real.measurable_cos.comp ((mD (τ i) s).const_mul l)).aestronglyMeasurable
      (fun ω => Real.abs_cos_le_one _)).integrable one_le_two
  have drop : ∀ i {E E' : Set Ω}, MeasurableSet E' → E' ⊆ E →
      |∫ ω in E, c i ω ∂P - ∫ ω in E', c i ω ∂P| ≤ P.real E - P.real E' := by
    intro i E E' h1 h2
    rw [← setIntegral_sdiff h1 (ic i).integrableOn h2, ← measureReal_sdiff h2 h1]
    have := norm_setIntegral_le_of_norm_le_const (μ := P) (s := E \ E') (f := c i) (C := 1)
      (measure_lt_top _ _) (fun ω _ => Real.abs_cos_le_one _)
    simpa using this
  let Φ : ℕ → ℝ := fun i => 2 * R ^ 2 * P.real (G i) +
    2 * ∫ ω in G i, (X (τ n) ω - X s ω) ^ 2 ∂P
  have hC : 0 ≤ 4 / ε ^ 2 * l ^ 2 := by positivity
  have jump : ∀ i < n, ∫ ω in B i ∩ {ω | ε < |l * (X (τ (i + 1)) ω - X (τ i) ω)|},
      (X (τ (i + 1)) ω - X (τ i) ω) ^ 2 ∂P ≤ Φ (i + 1) - Φ i := by
    intro i hi
    set Q := B i ∩ {ω | ε < |l * (X (τ (i + 1)) ω - X (τ i) ω)|} with hQ
    have mQ : MeasurableSet[F (τ (i + 1))] Q := (F.mono (τm (Nat.le_succ i)) _ (hB i)).inter
      (mlt ((md le_rfl (Nat.le_succ i)).const_mul l) ε)
    have mQ' := F.le _ _ mQ
    have s1 : Q ⊆ G (i + 1) \ G i := fun ω hω => ⟨⟨i, by omega, hω.2⟩, hω.1.2⟩
    have mm := h.mono (τ0 (i + 1)) (τm hi) mQ
    have a1 : ∫ ω in Q, (X (τ (i + 1)) ω - X (τ i) ω) ^ 2 ∂P ≤
        ∫ ω in Q, (2 * R ^ 2 + 2 * (X (τ (i + 1)) ω - X s ω) ^ 2) ∂P := by
      refine setIntegral_mono_on (h.i2 _ _).integrableOn
        ((integrable_const _).add ((h.i2 _ _).const_mul 2)).integrableOn mQ' fun ω hω => ?_
      have b1 : (X (τ i) ω - X s ω) ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hω.1.1.2 i le_rfl) 2
      nlinarith [sq_nonneg ((X (τ (i + 1)) ω - X s ω) + (X (τ i) ω - X s ω))]
    rw [integral_add (integrable_const _).integrableOn ((h.i2 _ _).const_mul 2).integrableOn,
      integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul] at a1
    have a2 : P.real Q ≤ P.real (G (i + 1)) - P.real (G i) := by
      rw [← measureReal_sdiff (gs i) (hGm i)]; exact measureReal_mono s1
    have a3 : ∫ ω in Q, (X (τ n) ω - X s ω) ^ 2 ∂P ≤
        ∫ ω in G (i + 1), (X (τ n) ω - X s ω) ^ 2 ∂P - ∫ ω in G i, (X (τ n) ω - X s ω) ^ 2 ∂P := by
      rw [← setIntegral_sdiff (f := fun ω => (X (τ n) ω - X s ω) ^ 2) (hGm i)
        (h.i2 _ _).integrableOn (gs i)]
      exact setIntegral_mono_set (h.i2 _ _).integrableOn
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) s1.eventuallyLE
    have a4 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 2 * R ^ 2)
    simp only [Φ]
    linarith
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : l ^ 2 * (δ : ℝ) = 1 / n := by
    rw [eq_div_iff n0.ne']; linarith
  set ρ : ℝ := 1 - (1 / 2) / (n : ℝ) with hρ
  have hq : (1 / 2) / (n : ℝ) ≤ 1 / 2 := div_le_self (by norm_num) n1
  have ρ0 : 0 ≤ ρ := by linarith
  have ρ1 : ρ ≤ 1 := by have : 0 ≤ (1 / 2) / (n : ℝ) := by positivity
                        linarith
  have Φ0 : ∀ i, 0 ≤ Φ i := fun i => add_nonneg (by positivity)
    (mul_nonneg zero_le_two (integral_nonneg fun _ => sq_nonneg _))
  have key : ∀ i ≤ n, ∫ ω in B i, c i ω ∂P ≤ ρ ^ i * P.real A + i * (ε / 2 * (1 / n)) * P.real A +
      (P.real A - P.real (B i)) + 4 / ε ^ 2 * l ^ 2 * Φ i := by
    intro i
    induction i with
    | zero =>
      intro _
      have e1 : B 0 = A := by
        ext ω; simp [B, V, G, hτ, hR.le]
      have e2 : ∀ ω, c 0 ω = 1 := by intro ω; simp [c, hτ]
      have := mul_nonneg hC (Φ0 0)
      rw [e1]; simp [e2]; simpa using this
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := h.cos1 (τ0 i) (τm (Nat.le_succ i)) (hB i) (l := l) he he1
      have h3 := jump i (by omega)
      have h4 := (abs_le.mp (drop (i + 1) (hBm (i + 1)) (hsub i))).1
      rw [τd, hd] at h2
      have h5 : 1 - 1 / (n : ℝ) / 2 = ρ := by rw [hρ]; ring
      rw [h5] at h2
      have h6 := mul_le_mul_of_nonneg_left h3 hC
      have h7 := mul_le_mul_of_nonneg_left h1 ρ0
      have h8 : P.real (B i) ≤ P.real A := measureReal_mono (hBA i)
      have h9 : 0 ≤ i * (ε / 2 * (1 / n)) * P.real A + (P.real A - P.real (B i)) +
          4 / ε ^ 2 * l ^ 2 * Φ i :=
        add_nonneg (add_nonneg (by positivity) (by linarith)) (mul_nonneg hC (Φ0 i))
      have h10 := mul_le_mul_of_nonneg_right ρ1 h9
      have h11 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ ε / 2 * (1 / (n : ℝ)))
      push_cast
      rw [pow_succ]
      change ∫ ω in B i, c (i + 1) ω ∂P ≤ ρ * ∫ ω in B i, c i ω ∂P + _ + _ at h2
      linarith
  have k := key n le_rfl
  have hJ' : J = G n := hJ
  have d1 := (abs_le.mp (drop n (hBm n) (hBA n))).2
  have mx := h.maxd s δ n hA hR.le
  have lost : P.real A - P.real (B n) ≤ n * δ / R ^ 2 * P.real A + P.real J := by
    have e1 : P.real (V n) ≤ P.real (B n) + P.real (G n) := by
      refine (measureReal_mono (s₂ := B n ∪ G n) fun ω hω => ?_).trans (measureReal_union_le _ _)
      by_cases hg : ω ∈ G n
      · exact Or.inr hg
      · exact Or.inl ⟨hω, hg⟩
    have e2 : P.real A - P.real (V n) ≤ n * δ / R ^ 2 * P.real A := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
      exact mx
    rw [hJ']; linarith
  have e3 : (n : ℝ) * (ε / 2 * (1 / n)) = ε / 2 := by field_simp
  rw [e3] at k
  have e4 : 4 / ε ^ 2 * l ^ 2 * (2 * R ^ 2 * P.real J +
        2 * ∫ ω in J, (X (s + n * δ) ω - X s ω) ^ 2 ∂P) = 4 / ε ^ 2 * l ^ 2 * Φ n := by rw [hJ']
  rw [e4]
  change ∫ ω in A, c n ω ∂P ≤ _
  linarith

/-- The dyadic grid. -/
theorem grid_n (H : ℝ≥0) (n : ℕ) : ((2 ^ n : ℕ) : ℝ≥0) * (H / ((2 ^ n : ℕ) : ℝ≥0)) = H := by
  have : ((2 ^ n : ℕ) : ℝ≥0) ≠ 0 := by positivity
  field_simp

theorem mesh (H : ℝ≥0) :
    Filter.Tendsto (fun n : ℕ => ((H / ((2 ^ n : ℕ) : ℝ≥0) : ℝ≥0) : ℝ)) Filter.atTop (nhds 0) := by
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)).const_mul (H : ℝ)
  rw [mul_zero] at h1
  refine h1.congr fun n => ?_
  push_cast
  rw [one_div, inv_pow]; rfl

theorem uc {f : ℝ≥0 → ℝ} (hf : Continuous f) (s H : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ j < 2 ^ n, |f (s + (j + 1 : ℕ) * (H / ((2 ^ n : ℕ) : ℝ≥0))) -
      f (s + j * (H / ((2 ^ n : ℕ) : ℝ≥0)))| ≤ ε := by
  have h1 := (isCompact_Icc (a := s) (b := s + H)).uniformContinuousOn_of_continuous
    hf.continuousOn
  rw [Metric.uniformContinuousOn_iff] at h1
  obtain ⟨η, hη, h2⟩ := h1 ε he
  filter_upwards [(mesh H).eventually (gt_mem_nhds hη)] with n hn j hj
  have g := grid_n H n
  set δ := H / ((2 ^ n : ℕ) : ℝ≥0) with hδ
  have b : ∀ k : ℕ, k ≤ 2 ^ n → s + k * δ ∈ Set.Icc s (s + H) := fun k hk => by
    refine ⟨le_self_add, ?_⟩
    conv_rhs => rw [← g]
    gcongr
  have h3 := h2 _ (b (j + 1) hj) _ (b j hj.le) (by
    rw [NNReal.dist_eq]
    push_cast
    rw [show (s : ℝ) + (j + 1) * δ - (s + j * δ) = δ by ring, abs_of_nonneg (NNReal.coe_nonneg δ)]
    exact hn)
  rw [Real.dist_eq] at h3
  exact h3.le

theorem fill {f : ℝ≥0 → ℝ} (hf : Continuous f) {s H : ℝ≥0} {r a : ℝ}
    (h : ∀ n : ℕ, ∀ j : ℕ, j ≤ 2 ^ n → |f (s + j * (H / ((2 ^ n : ℕ) : ℝ≥0))) - a| ≤ r) {u : ℝ≥0}
    (h1 : s ≤ u) (h2 : u ≤ s + H) : |f u - a| ≤ r := by
  rcases eq_or_ne H 0 with h0 | h0
  · have : u = s := le_antisymm (by simpa [h0] using h2) h1
    simpa [this] using h 0 0 (by norm_num)
  have Hp : (0 : ℝ) < H := by exact_mod_cast pos_iff_ne_zero.mpr h0
  let δ : ℕ → ℝ≥0 := fun n => H / ((2 ^ n : ℕ) : ℝ≥0)
  have δp : ∀ n, (0 : ℝ) < δ n := fun n => by
    simp only [δ]; push_cast; positivity
  have g : ∀ n, ((2 ^ n : ℕ) : ℝ) * δ n = H := fun n => by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (grid_n H n)
    push_cast at this ⊢
    simpa [δ] using this
  let k : ℕ → ℕ := fun n => ⌊((u : ℝ) - s) / δ n⌋₊
  have us : (0 : ℝ) ≤ u - s := sub_nonneg.mpr (by exact_mod_cast h1)
  have us2 : (u : ℝ) - s ≤ H := by
    have : (u : ℝ) ≤ s + H := by exact_mod_cast h2
    linarith
  have k1 : ∀ n, (k n : ℝ) * δ n ≤ u - s := fun n => by
    rw [← le_div_iff₀ (δp n)]; exact Nat.floor_le (div_nonneg us (δp n).le)
  have k2 : ∀ n, (u : ℝ) - s < (k n + 1) * δ n := fun n => by
    rw [← div_lt_iff₀ (δp n)]; exact Nat.lt_floor_add_one _
  have k3 : ∀ n, k n ≤ 2 ^ n := fun n => by
    have : (k n : ℝ) * δ n ≤ ((2 ^ n : ℕ) : ℝ) * δ n := by rw [g]; exact (k1 n).trans us2
    exact_mod_cast le_of_mul_le_mul_right this (δp n)
  have lim : Filter.Tendsto (fun n => s + (k n : ℝ≥0) * δ n) Filter.atTop (nhds u) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) (mesh H)
    have a := k1 n
    have b := k2 n
    have e : ((s + (k n : ℝ≥0) * δ n : ℝ≥0) : ℝ) = s + (k n : ℝ) * δ n := by push_cast; rfl
    rw [NNReal.dist_eq, e]
    change _ ≤ ((δ n : ℝ≥0) : ℝ)
    rw [abs_le]
    constructor <;> nlinarith [δp n]
  have l2 := (((hf.tendsto u).comp lim).sub_const a).abs
  exact le_of_tendsto l2 (Filter.Eventually.of_forall fun n => h n _ (k3 n))

theorem BM.cosc (h : BM P F X) (s H : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[F s] A) {l : ℝ} (hl : 0 < l) (hld : l ^ 2 * H = 1) :
    ∫ ω in A, Real.cos (l * (X (s + H) ω - X s ω)) ∂P ≤ 11 / 16 * P.real A := by
  let δ : ℕ → ℝ≥0 := fun n => H / ((2 ^ n : ℕ) : ℝ≥0)
  let J : ℕ → Set Ω := fun n => {ω | ∃ j < 2 ^ n,
    1 / 10 < |l * (X (s + (j + 1 : ℕ) * δ n) ω - X (s + j * δ n) ω)|}
  have mJ : ∀ n, MeasurableSet (J n) := by
    intro n
    have : J n = ⋃ j, ⋃ (_ : j < 2 ^ n),
        {ω | 1 / 10 < |l * (X (s + (j + 1 : ℕ) * δ n) ω - X (s + j * δ n) ω)|} := by
      ext ω; simp [J]
    rw [this]
    exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun hj =>
      mlt (((h.meas _).sub (h.meas _)).const_mul l) _
  have jz : ∀ g : Ω → ℝ, Integrable g P →
      Filter.Tendsto (fun n => ∫ ω in J n, g ω ∂P) Filter.atTop (nhds 0) := by
    intro g hg
    have := tendsto_integral_of_dominated_convergence (μ := P) (F := fun n => (J n).indicator g)
      (f := fun _ => 0) (fun ω => ‖g ω‖) (fun n => (hg.indicator (mJ n)).aestronglyMeasurable)
      hg.norm (fun n => Filter.Eventually.of_forall fun ω => norm_indicator_le_norm_self _ _) (by
        filter_upwards [h.cont] with ω hω
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [uc hω s H (ε := 1 / 10 / l) (by positivity)] with n hn
        rw [Set.indicator_of_notMem]
        rintro ⟨j, hj, hc⟩
        have := hn j hj
        rw [le_div_iff₀ hl] at this
        rw [abs_mul, abs_of_pos hl, mul_comm] at hc
        exact absurd hc (not_lt.mpr this))
    simp only [integral_zero] at this
    refine this.congr fun n => ?_
    rw [integral_indicator (mJ n)]
  have z1 := jz (fun _ => 1) (integrable_const _)
  simp only [setIntegral_const, smul_eq_mul, mul_one] at z1
  have z2 := jz _ (h.i2 s (s + H))
  have H0 : (0 : ℝ) < H := by
    rcases eq_or_ne H 0 with h0 | h0
    · rw [h0] at hld; simp at hld
    · exact_mod_cast pos_iff_ne_zero.mpr h0
  have hexp : Real.exp (-(1 / 2)) ≤ 607 / 1000 := by
    have h1 : Real.exp (-(1 / 2)) ^ 2 = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 := Real.exp_neg_one_lt_d9
    by_contra hc
    push Not at hc
    nlinarith
  have bound : ∀ n, ∫ ω in A, Real.cos (l * (X (s + H) ω - X s ω)) ∂P ≤
      (607 / 1000 + 1 / 20 + 1 / 50) * P.real A + (2 * P.real (J n) +
      4 / (1 / 10) ^ 2 * l ^ 2 * (2 * (10 / l) ^ 2 * P.real (J n) +
        2 * ∫ ω in J n, (X (s + H) ω - X s ω) ^ 2 ∂P)) := by
    intro n
    have g := grid_n H n
    have g' : ((2 ^ n : ℕ) : ℝ) * δ n = H := by
      have := congrArg (fun x : ℝ≥0 => (x : ℝ)) g
      push_cast at this ⊢
      simpa [δ] using this
    have := h.cosd s (δ n) (2 ^ n) (by positivity) hA hl (by rw [g']; exact hld)
      (ε := 1 / 10) (R := 10 / l) (by norm_num) (by norm_num) (by positivity) (J := J n) rfl
    rw [g', show ((2 ^ n : ℕ) : ℝ≥0) * δ n = H from g] at this
    have e1 : (1 - 1 / 2 / ((2 ^ n : ℕ) : ℝ)) ^ (2 ^ n) ≤ Real.exp (-(1 / 2)) :=
      Real.one_sub_div_pow_le_exp_neg (by
        have : (1 : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        linarith)
    have e2 : 2 * ((H : ℝ) / (10 / l) ^ 2) = 1 / 50 := by
      rw [div_pow, div_div_eq_mul_div, mul_comm (H : ℝ), hld]; norm_num
    rw [e2] at this
    have e3 := mul_le_mul_of_nonneg_right (e1.trans hexp) (measureReal_nonneg (μ := P) (s := A))
    linarith
  have lim : Filter.Tendsto (fun n => (607 / 1000 + 1 / 20 + 1 / 50) * P.real A +
      (2 * P.real (J n) + 4 / (1 / 10) ^ 2 * l ^ 2 * (2 * (10 / l) ^ 2 * P.real (J n) +
        2 * ∫ ω in J n, (X (s + H) ω - X s ω) ^ 2 ∂P))) Filter.atTop
      (nhds ((607 / 1000 + 1 / 20 + 1 / 50) * P.real A +
      (2 * 0 + 4 / (1 / 10) ^ 2 * l ^ 2 * (2 * (10 / l) ^ 2 * 0 + 2 * 0)))) :=
    ((z1.const_mul 2).add (((z1.const_mul _).add (z2.const_mul 2)).const_mul _)).const_add _
  have := ge_of_tendsto' lim bound
  have := measureReal_nonneg (μ := P) (s := A)
  linarith

theorem pt (x : ℝ) : x + 7 / 8 - Real.cos x - x ^ 2 / 8 ≤ if 1 / 16 ≤ x then 8 else 0 := by
  have h1 := Real.neg_one_le_cos x
  have h2 := Real.one_sub_sq_div_two_le_cos (x := x)
  split_ifs with h
  · nlinarith [sq_nonneg (x - 4)]
  · push Not at h
    rcases le_total 0 x with h0 | h0
    · nlinarith
    · rcases le_total (-2) x with h3 | h3 <;> nlinarith

theorem BM.half (h : BM P F X) (s H : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[F s] A) {l : ℝ} (hl : 0 < l) (hld : l ^ 2 * H = 1) :
    P.real A / 128 ≤ P.real (A ∩ {ω | 1 / 16 ≤ l * (X (s + H) ω - X s ω)}) := by
  have c := h.cosc s H hA hl hld
  have hs : s ≤ s + H := le_self_add
  have q := h.quad1 hs hA
  have e := h.lin hs hA (φ := fun _ => 1) stronglyMeasurable_const (memLp_const _)
  simp only [one_mul] at e
  have mE : MeasurableSet {ω | 1 / 16 ≤ l * (X (s + H) ω - X s ω)} :=
    measurableSet_le measurable_const (((h.meas _).sub (h.meas _)).const_mul l)
  have i1 : Integrable (fun ω => X (s + H) ω - X s ω) P := (h.d2 _ _).integrable one_le_two
  have i2 : Integrable (fun ω => Real.cos (l * (X (s + H) ω - X s ω))) P :=
    (bdd_l2 (Real.measurable_cos.comp (((h.meas _).sub (h.meas _)).const_mul l)).aestronglyMeasurable
      (fun ω => Real.abs_cos_le_one _)).integrable one_le_two
  have i3 : Integrable (fun ω => 7 / 8 + l * (X (s + H) ω - X s ω) +
      (-1) * Real.cos (l * (X (s + H) ω - X s ω))) P :=
    ((integrable_const _).add (i1.const_mul l)).add (i2.const_mul _)
  have i4 : Integrable ({ω | 1 / 16 ≤ l * (X (s + H) ω - X s ω)}.indicator fun _ => (8 : ℝ)) P :=
    (integrable_const _).indicator mE
  have i5 : Integrable (fun ω => (7 / 8 + l * (X (s + H) ω - X s ω) +
      (-1) * Real.cos (l * (X (s + H) ω - X s ω))) + (-(l ^ 2 / 8)) * (X (s + H) ω - X s ω) ^ 2 +
      0 * (X (s + H) ω - X s ω) ^ 2) P :=
    (i3.add ((h.i2 _ _).const_mul _)).add ((h.i2 _ _).const_mul _)
  have := setIntegral_mono (s := A) i5.integrableOn i4.integrableOn (fun ω => by
    have := pt (l * (X (s + H) ω - X s ω))
    simp only [Set.indicator, Set.mem_ofPred_eq]
    refine le_trans (le_of_eq ?_) this
    ring)
  rw [set3 i3 (h.i2 _ _) (h.i2 _ _), set3 (integrable_const _) i1 i2, setIntegral_indicator mE,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, e, q] at this
  push_cast at this
  have hq : l ^ 2 / 8 * (((s : ℝ) + H - s) * P.real A) = P.real A / 8 := by
    rw [show l ^ 2 / 8 * (((s : ℝ) + H - s) * P.real A) = l ^ 2 * H * P.real A / 8 by ring, hld]
    ring
  linarith

/-- In one step the process goes up by a fixed part of the square root of the time and does
not leave a tube, with a universal conditional probability. -/
theorem BM.stepup (h : BM P F X) (s H : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[F s] A) {l r : ℝ} (hl : 0 < l) (hld : l ^ 2 * H = 1) (hr : 0 < r)
    (hrH : 256 * (H : ℝ) ≤ r ^ 2) :
    ∃ A' ⊆ A, MeasurableSet[F (s + H)] A' ∧ P.real A / 256 ≤ P.real A' ∧
      ∀ ω ∈ A', Continuous (fun t => X t ω) → 1 / 16 ≤ l * (X (s + H) ω - X s ω) ∧
        ∀ u, s ≤ u → u ≤ s + H → |X u ω - X s ω| ≤ r := by
  let δ : ℕ → ℝ≥0 := fun n => H / ((2 ^ n : ℕ) : ℝ≥0)
  have g : ∀ n, ((2 ^ n : ℕ) : ℝ≥0) * δ n = H := fun n => grid_n H n
  have g' : ∀ n, ((2 ^ n : ℕ) : ℝ) * δ n = H := fun n => by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) (g n)
    push_cast at this ⊢
    exact this
  let V : ℕ → Set Ω := fun n => {ω | ω ∈ A ∧ ∀ j : ℕ, j ≤ 2 ^ n → |X (s + j * δ n) ω - X s ω| ≤ r}
  have hs : s ≤ s + H := le_self_add
  have mV : ∀ n, MeasurableSet[F (s + H)] (V n) := by
    intro n
    have : V n = A ∩ ⋂ j : ℕ, ⋂ (_ : j ≤ 2 ^ n), {ω | |X (s + j * δ n) ω - X s ω| ≤ r} := by
      ext ω; simp [V]
    rw [this]
    refine (F.mono hs _ hA).inter (MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => ?_)
    refine mle ((h.sm' ?_).sub (h.sm' hs)).measurable r
    conv_rhs => rw [← g n]
    gcongr
  have aV : Antitone V := by
    refine antitone_nat_of_succ_le fun n ω hω => ⟨hω.1, fun j hj => ?_⟩
    have := hω.2 (2 * j) (by rw [pow_succ]; omega)
    have e : ((2 * j : ℕ) : ℝ≥0) * δ (n + 1) = j * δ n := by
      simp only [δ]; push_cast; rw [pow_succ]; field_simp
    rwa [e] at this
  have mV' : ∀ n, MeasurableSet (V n) := fun n => F.le _ _ (mV n)
  have vn : ∀ n, 255 / 256 * P.real A ≤ P.real (V n) := by
    intro n
    have h1 := h.maxd s (δ n) (2 ^ n) hA hr.le
    rw [g' n] at h1
    have h2 : P.real (V n) ≤ P.real A := measureReal_mono fun ω hω => hω.1
    have h3 := mul_le_mul_of_nonneg_right hrH (sub_nonneg.mpr h2)
    have H0 : (0 : ℝ) < H := by
      rcases eq_or_ne H 0 with h0 | h0
      · rw [h0] at hld; simp at hld
      · exact_mod_cast pos_iff_ne_zero.mpr h0
    have h4 : (H : ℝ) * (256 * (P.real A - P.real (V n))) ≤ H * P.real A := by
      refine le_trans (le_of_eq (by ring)) (h3.trans h1)
    have := le_of_mul_le_mul_left h4 H0
    linarith
  have vi : 255 / 256 * P.real A ≤ P.real (⋂ n, V n) := by
    have t := tendsto_measure_iInter_atTop (μ := P) (fun n => (mV' n).nullMeasurableSet) aV
      ⟨0, measure_ne_top _ _⟩
    have t' := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp t
    exact ge_of_tendsto' t' vn
  refine ⟨(A ∩ {ω | 1 / 16 ≤ l * (X (s + H) ω - X s ω)}) ∩ ⋂ n, V n, fun ω hω => hω.1.1,
    ((F.mono hs _ hA).inter ?_).inter (MeasurableSet.iInter mV), ?_, ?_⟩
  · exact measurableSet_le measurable_const
      ((((h.sm (s + H)).sub (h.sm' hs)).measurable).const_mul l)
  · have h1 := h.half s H hA hl hld
    have mI : MeasurableSet (⋂ n, V n) := MeasurableSet.iInter mV'
    have h2 := measureReal_inter_add_sdiff (μ := P)
      (s := A ∩ {ω | 1 / 16 ≤ l * (X (s + H) ω - X s ω)}) mI
    have h3 : P.real ((A ∩ {ω | 1 / 16 ≤ l * (X (s + H) ω - X s ω)}) \ ⋂ n, V n) ≤
        P.real (A \ ⋂ n, V n) := measureReal_mono fun ω hω => ⟨hω.1.1, hω.2⟩
    have h4 : (⋂ n, V n) ⊆ A := fun ω hω => (Set.mem_iInter.mp hω 0).1
    rw [measureReal_sdiff h4 mI] at h3
    linarith
  · intro ω hω cω
    refine ⟨hω.1.2, fun u h1 h2 => fill cω (H := H) (fun n j hj => ?_) h1 h2⟩
    exact (Set.mem_iInter.mp hω.2 n).2 j hj

theorem BM.stepdown (h : BM P F X) (s H : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[F s] A) {l r : ℝ} (hl : 0 < l) (hld : l ^ 2 * H = 1) (hr : 0 < r)
    (hrH : 256 * (H : ℝ) ≤ r ^ 2) :
    ∃ A' ⊆ A, MeasurableSet[F (s + H)] A' ∧ P.real A / 256 ≤ P.real A' ∧
      ∀ ω ∈ A', Continuous (fun t => X t ω) → l * (X (s + H) ω - X s ω) ≤ -(1 / 16) ∧
        ∀ u, s ≤ u → u ≤ s + H → |X u ω - X s ω| ≤ r := by
  obtain ⟨A', h1, h2, h3, h4⟩ := h.neg.stepup s H hA hl hld hr hrH
  refine ⟨A', h1, h2, h3, fun ω hω cω => ?_⟩
  obtain ⟨a, b⟩ := h4 ω hω cω.neg
  refine ⟨by linarith, fun u hu hu' => ?_⟩
  have := b u hu hu'
  rwa [show -X u ω - -X s ω = -(X u ω - X s ω) by ring, abs_neg] at this


end

theorem ofIto {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W X β : ℝ≥0 → Ω → ℝ} (hβ : ∀ t ω, β t ω = -1 ∨ β t ω = 1)
    (h : SolvesItô P F W X β (fun _ _ => 0) 0) : BM P F X ∧ ∀ᵐ ω ∂P, X 0 ω = 0 := by
  obtain ⟨h1, h2, h3, -⟩ := h
  have e1 : ∀ t ω, integrateTime (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) t ω = 0 := by
    intro t ω; simp [integrateTime]
  have e2 : ∀ t ω, integrateTime (fun r ω' => β r ω' ^ 2) t ω = t := by
    intro t ω
    have : ∀ r ω, β r ω ^ 2 = 1 := fun r ω => by rcases hβ r ω with h | h <;> rw [h] <;> norm_num
    simp [integrateTime, this]
  simp only [e1, e2, sub_zero] at h2 h3
  exact ⟨⟨h2, h3, h1.mono fun ω hω => hω.2⟩, h1.mono fun ω hω => hω.1⟩


end B

namespace Gt

theorem orth {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (h2 : ∀ t, MemLp (M t) 2 P) {u v : ℝ≥0} (huv : u ≤ v) {φ : Ω → ℝ}
    (hφ : StronglyMeasurable[F u] φ) (φ2 : MemLp φ 2 P) :
    ∫ ω, φ ω * (M v ω - M u ω) ∂P = 0 := by
  have hi : Integrable (φ * (M v - M u)) P := φ2.integrable_mul ((h2 v).sub (h2 u))
  have h1 := condExp_mul_of_stronglyMeasurable_left (m := F u) hφ hi
    ((hM.integrable v).sub (hM.integrable u))
  have h3 : P[M v - M u | F u] =ᵐ[P] 0 := by
    refine (condExp_sub (hM.integrable v) (hM.integrable u) _).trans ?_
    filter_upwards [hM.condExp_ae_eq huv, hM.condExp_ae_eq (le_refl u)] with ω a b
    simp [a, b]
  have h4 : ∫ ω, (P[φ * (M v - M u) | F u]) ω ∂P = ∫ ω, (φ * (M v - M u)) ω ∂P :=
    integral_condExp (F.le u)
  have h5 : ∫ ω, (P[φ * (M v - M u) | F u]) ω ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [h1, h3] with ω a b
      rw [a]; simp [b]
  rw [h5] at h4
  exact h4.symm

theorem psi_step (x y η : ℝ) (h : |y - x| ≤ η) :
    (min y 0) ^ 2 ≤ (if x ≤ η then 1 else 0) *
      ((min x 0) ^ 2 + 2 * min x 0 * (y - x) + (y - x) ^ 2) := by
  have h' := abs_le.mp h
  split_ifs with hx
  · rw [one_mul]
    rcases le_total x 0 with h0 | h0 <;> rcases le_total y 0 with h1 | h1
    · rw [min_eq_left h0, min_eq_left h1]; nlinarith
    · rw [min_eq_left h0, min_eq_right h1]; nlinarith [sq_nonneg y]
    · rw [min_eq_right h0, min_eq_left h1]; nlinarith
    · rw [min_eq_right h0, min_eq_right h1]; nlinarith [sq_nonneg (y - x)]
  · push Not at hx
    rw [min_eq_right (by linarith)]; simp

/-- Pathwise estimates on one time step. -/
theorem path_step {f g : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (cf : Continuous f) (cg : Continuous g)
    (lf : ∀ a b, |f a - f b| ≤ K * |a - b|) (lg : ∀ a b, |g a - g b| ≤ K * |a - b|)
    (bg : ∀ a, |g a| ≤ K) {z : ℝ} (fz : f z = 0) (gz : 0 ≤ g z)
    {y : ℝ → ℝ} (cy : Continuous y) {u v : ℝ} (huv : u ≤ v) :
    (2 * min (y u - z) 0 * (∫ r in u..v, g (y r)) ≤
      3 * K * (v - u) * (min (y u - z) 0) ^ 2 + K * ∫ r in u..v, (y r - y u) ^ 2) ∧
    (∫ r in u..v, g (y r)) ^ 2 ≤ K ^ 2 * (v - u) ^ 2 ∧
    (∫ r in u..v, (f (y r)) ^ 2) ≤ 2 * K ^ 2 * (v - u) * (y u - z) ^ 2 +
      2 * K ^ 2 * ∫ r in u..v, (y r - y u) ^ 2 := by
  have i1 : IntervalIntegrable (fun r => (y r - y u) ^ 2) volume u v :=
    (by fun_prop : Continuous fun r => (y r - y u) ^ 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun r => g (y r)) volume u v :=
    (cg.comp cy).intervalIntegrable _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [← intervalIntegral.integral_const_mul]
    have : 3 * K * (v - u) * (min (y u - z) 0) ^ 2 + K * ∫ r in u..v, (y r - y u) ^ 2 =
        ∫ r in u..v, (3 * K * (min (y u - z) 0) ^ 2 + K * (y r - y u) ^ 2) := by
      rw [intervalIntegral.integral_add (by simp) (i1.const_mul K),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
      ring
    rw [this]
    refine intervalIntegral.integral_mono_on huv (i2.const_mul _)
      ((by simp : IntervalIntegrable (fun _ => 3 * K * (min (y u - z) 0) ^ 2) volume u v).add
        (i1.const_mul K)) fun r _ => ?_
    have h1 := (abs_le.mp (lg (y r) z)).1
    have h2 : |y r - z| ≤ |y u - z| + |y r - y u| := by
      calc |y r - z| = |(y u - z) + (y r - y u)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rcases le_total (y u - z) 0 with h0 | h0
    · rw [min_eq_left h0]
      rw [abs_of_nonpos h0] at h2
      have h3 : -(K * (-(y u - z) + |y r - y u|)) ≤ g (y r) := by
        have := mul_le_mul_of_nonneg_left h2 hK; linarith
      have h4 : 2 * (y u - z) * g (y r) ≤ 2 * (y u - z) * -(K * (-(y u - z) + |y r - y u|)) :=
        mul_le_mul_of_nonpos_left h3 (by linarith)
      have h5 : 0 ≤ K * ((y u - z) + |y r - y u|) ^ 2 := mul_nonneg hK (sq_nonneg _)
      have h6 := sq_abs (y r - y u)
      nlinarith
    · rw [min_eq_right h0]
      have := mul_nonneg hK (sq_nonneg (y r - y u))
      simpa using this
  · have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v) (C := K)
      (f := fun r => g (y r)) (fun r _ => bg (y r))
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv)] at h1
    calc _ = |∫ r in u..v, g (y r)| ^ 2 := (sq_abs _).symm
      _ ≤ (K * (v - u)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = _ := by ring
  · have : 2 * K ^ 2 * (v - u) * (y u - z) ^ 2 + 2 * K ^ 2 * ∫ r in u..v, (y r - y u) ^ 2 =
        ∫ r in u..v, (2 * K ^ 2 * (y u - z) ^ 2 + 2 * K ^ 2 * (y r - y u) ^ 2) := by
      rw [intervalIntegral.integral_add (by simp) (i1.const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
      ring
    rw [this]
    refine intervalIntegral.integral_mono_on huv
      ((by fun_prop : Continuous fun r => (f (y r)) ^ 2).intervalIntegrable _ _)
      ((by simp : IntervalIntegrable (fun _ => 2 * K ^ 2 * (y u - z) ^ 2) volume u v).add
        (i1.const_mul _)) fun r _ => ?_
    have h1 := lf (y r) z
    rw [fz, sub_zero] at h1
    have h2 : (f (y r)) ^ 2 ≤ (K * |y r - z|) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow, sq_abs] at h2
    have h3 : (y r - z) ^ 2 ≤ 2 * (y u - z) ^ 2 + 2 * (y r - y u) ^ 2 := by
      nlinarith [sq_nonneg ((y u - z) - (y r - y u))]
    nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg K)]

theorem int5 {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a b c d : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P) (hc : Integrable c P)
    (hd : Integrable d P) (α β γ δ e : ℝ) :
    Integrable (fun ω => α * a ω + β * b ω + γ * c ω + δ * d ω + e) P ∧
    ∫ ω, (α * a ω + β * b ω + γ * c ω + δ * d ω + e) ∂P =
      α * ∫ ω, a ω ∂P + β * ∫ ω, b ω ∂P + γ * ∫ ω, c ω ∂P + δ * ∫ ω, d ω ∂P + e := by
  have h1 : Integrable (fun ω => α * a ω + β * b ω) P := (ha.const_mul α).add (hb.const_mul β)
  have h2 : Integrable (fun ω => α * a ω + β * b ω + γ * c ω) P := h1.add (hc.const_mul γ)
  have h3 : Integrable (fun ω => α * a ω + β * b ω + γ * c ω + δ * d ω) P :=
    h2.add (hd.const_mul δ)
  refine ⟨h3.add (integrable_const e), ?_⟩
  rw [integral_add h3 (integrable_const e), integral_add h2 (hd.const_mul δ),
    integral_add h1 (hc.const_mul γ), integral_add (ha.const_mul α) (hb.const_mul β),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  simp

theorem fub {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : ℝ → Ω → ℝ} (hG : Measurable (Function.uncurry G)) (h0 : ∀ r ω, 0 ≤ G r ω)
    {u v c : ℝ} (huv : u ≤ v)
    (hi : ∀ r ∈ Set.Ioc u v, Integrable (G r) P ∧ ∫ ω, G r ω ∂P ≤ c) :
    Integrable (fun ω => ∫ r in u..v, G r ω) P ∧
      ∫ ω, (∫ r in u..v, G r ω) ∂P ≤ c * (v - u) := by
  have hm : AEStronglyMeasurable (Function.uncurry G) ((volume.restrict (Set.Ioc u v)).prod P) :=
    hG.aestronglyMeasurable
  have hint : IntegrableOn (fun r => ∫ ω, G r ω ∂P) (Set.Ioc u v) := by
    refine Measure.integrableOn_of_bounded (M := c) (by simp) ?_ ?_
    · exact (hG.stronglyMeasurable.integral_prod_right).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (h0 r))]
      exact (hi r hr).2
  have hp : Integrable (Function.uncurry G) ((volume.restrict (Set.Ioc u v)).prod P) := by
    rw [integrable_prod_iff hm]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr using (hi r hr).1
    · refine hint.congr (ae_of_all _ fun r => ?_)
      exact integral_congr_ae (ae_of_all _ fun ω => (Real.norm_of_nonneg (h0 r ω)).symm)
  simp only [intervalIntegral.integral_of_le huv]
  refine ⟨hp.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hp]
  calc ∫ r in Set.Ioc u v, ∫ ω, G r ω ∂P ≤ ∫ r in Set.Ioc u v, c :=
        setIntegral_mono_on hint (by simp) measurableSet_Ioc fun r hr => (hi r hr).2
    _ = c * (v - u) := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr huv),
          smul_eq_mul, mul_comm]

set_option maxHeartbeats 1000000 in
theorem step {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {M Y Z : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    (M2 : ∀ t, MemLp (M t) 2 P) (Y2 : ∀ t, MemLp (Y t) 2 P)
    (Yc : ∀ ω, Continuous fun t => Y t ω) (Ym : ∀ t, Measurable (Y t))
    (Zm : ∀ t, StronglyMeasurable[F t] (Z t)) (ZY : ∀ t, Z t =ᵐ[P] Y t)
    {f g : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (cf : Continuous f) (cg : Continuous g)
    (lf : ∀ a b, |f a - f b| ≤ K * |a - b|) (lg : ∀ a b, |g a - g b| ≤ K * |a - b|)
    (bf : ∀ a, |f a| ≤ K) (bg : ∀ a, |g a| ≤ K) {z : ℝ} (fz : f z = 0) (gz : 0 ≤ g z)
    (hinc : ∀ u v : ℝ≥0, u ≤ v → ∀ᵐ ω ∂P, Y v ω - Y u ω =
      M v ω - M u ω + ∫ r in (u : ℝ)..v, g (Y r.toNNReal ω))
    (hqv : ∀ u v : ℝ≥0, u ≤ v → ∀ φ : Ω → ℝ, StronglyMeasurable[F u] φ →
      (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) → ∫ ω, φ ω * (M v ω - M u ω) ^ 2 ∂P =
        ∫ ω, φ ω * (∫ r in (u : ℝ)..v, (f (Y r.toNNReal ω)) ^ 2) ∂P)
    {u v : ℝ≥0} (huv : u ≤ v) (hv1 : (v : ℝ) - u ≤ 1) {η : ℝ} (hη : 0 < η)
    {b : Ω → ℝ} (bm : StronglyMeasurable[F u] b) (b01 : ∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) :
    ∫ ω, b ω * (if |Z v ω - Z u ω| ≤ η then 1 else 0) * (min (Z v ω - z) 0) ^ 2 ∂P ≤
      (1 + (3 * K + 6 * K ^ 2 + (K + 4 * K ^ 2) * (4 * K ^ 2)) * ((v : ℝ) - u)) *
        ∫ ω, b ω * (min (Z u ω - z) 0) ^ 2 ∂P +
      (3 * K + 6 * K ^ 2 + (K + 4 * K ^ 2) * (4 * K ^ 2)) * ((v : ℝ) - u) *
        (η ^ 2 + ((v : ℝ) - u)) := by
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  set H : ℝ := (v : ℝ) - u with hH
  have H0 : 0 ≤ H := sub_nonneg.mpr huv'
  have ab : ∀ {a : ℝ}, |a| ≤ K → a ^ 2 ≤ K ^ 2 := fun {a} ha => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have yc : ∀ ω, Continuous fun r : ℝ => Y r.toNNReal ω := fun ω =>
    (Yc ω).comp continuous_real_toNNReal
  have ju : Measurable (Function.uncurry fun (r : ℝ) ω => Y r.toNNReal ω) :=
    measurable_uncurry_of_continuous_of_measurable yc fun r => Ym _
  -- quadratic oscillation in one step
  set Q : Ω → ℝ := fun ω => ∫ r in (u : ℝ)..v, (Y r.toNNReal ω - Y u ω) ^ 2 with hQ
  have Q0 : ∀ ω, 0 ≤ Q ω := fun ω =>
    intervalIntegral.integral_nonneg huv' fun r _ => sq_nonneg _
  have dM2 : ∀ s t : ℝ≥0, Integrable (fun ω => (M t ω - M s ω) ^ 2) P := fun s t =>
    ((M2 t).sub (M2 s)).integrable_sq
  have hQi : Integrable Q P ∧ ∫ ω, Q ω ∂P ≤ 4 * K ^ 2 * H * H := by
    refine fub (G := fun r ω => (Y r.toNNReal ω - Y u ω) ^ 2) ?_ (fun _ _ => sq_nonneg _) huv' ?_
    · exact (ju.sub ((Ym u).comp measurable_snd)).pow_const 2
    · intro r hr
      have hr0 : 0 ≤ r := u.2.trans hr.1.le
      have hur : u ≤ r.toNNReal := by
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0]; exact hr.1.le
      have hrc : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal _ hr0
      refine ⟨((Y2 _).sub (Y2 u)).integrable_sq, ?_⟩
      have q1 := hqv u r.toNNReal hur (fun _ => 1) stronglyMeasurable_const (fun _ => by simp)
      simp only [one_mul] at q1
      have q2 : ∫ ω, (∫ s in (u : ℝ)..r.toNNReal, (f (Y s.toNNReal ω)) ^ 2) ∂P ≤ K ^ 2 * H := by
        have : ∀ ω, (∫ s in (u : ℝ)..r.toNNReal, (f (Y s.toNNReal ω)) ^ 2) ≤ K ^ 2 * H := fun ω => by
          rw [hrc]
          calc _ ≤ ∫ s in (u : ℝ)..r, K ^ 2 := intervalIntegral.integral_mono_on hr.1.le
                (((cf.comp (yc ω)).pow 2).intervalIntegrable _ _) (by simp) fun s _ => ab (bf _)
            _ = (r - u) * K ^ 2 := by simp
            _ ≤ _ := by nlinarith [hr.2, sq_nonneg K]
        by_cases hi : Integrable (fun ω => ∫ s in (u : ℝ)..r.toNNReal, (f (Y s.toNNReal ω)) ^ 2) P
        · calc _ ≤ ∫ ω, K ^ 2 * H ∂P := integral_mono hi (integrable_const _) this
            _ = _ := by simp
        · rw [integral_undef hi]; positivity
      calc ∫ ω, (Y r.toNNReal ω - Y u ω) ^ 2 ∂P
          ≤ ∫ ω, (2 * (M r.toNNReal ω - M u ω) ^ 2 + 2 * (K ^ 2 * H)) ∂P := by
            refine integral_mono_ae ((Y2 _).sub (Y2 u)).integrable_sq
              (((dM2 _ _).const_mul 2).add (integrable_const _)) ?_
            filter_upwards [hinc u r.toNNReal hur] with ω hω
            rw [hω]
            have h3 := (path_step hK cf cg lf lg bg fz gz (yc ω)
              (u := u) (v := r.toNNReal) (by exact_mod_cast hur)).2.1
            have h4 : (((r.toNNReal : ℝ≥0) : ℝ) - u) ^ 2 ≤ H := by
              rw [hrc]
              have : r - u ≤ H := by rw [hH]; linarith [hr.2]
              have h5 : 0 ≤ r - u := by linarith [hr.1]
              nlinarith
            nlinarith [mul_le_mul_of_nonneg_left h4 (sq_nonneg K),
              sq_nonneg ((M r.toNNReal ω - M u ω) - ∫ r in (u : ℝ)..r.toNNReal, g (Y r.toNNReal ω))]
        _ = 2 * ∫ ω, (M r.toNNReal ω - M u ω) ^ 2 ∂P + 2 * (K ^ 2 * H) := by
            rw [integral_add ((dM2 _ _).const_mul 2) (integrable_const _), integral_const_mul]
            simp
        _ ≤ 4 * K ^ 2 * H := by rw [q1]; linarith
  -- the weight
  set c : Ω → ℝ := fun ω => b ω * (if Z u ω - z ≤ η then 1 else 0) with hc
  have cm : StronglyMeasurable[F u] c := by
    refine bm.mul (StronglyMeasurable.ite ?_ stronglyMeasurable_const stronglyMeasurable_const)
    have hZ : StronglyMeasurable[F u] (fun ω => Z u ω - z) := (Zm u).sub stronglyMeasurable_const
    exact hZ.measurable measurableSet_Iic
  have c01 : ∀ ω, 0 ≤ c ω ∧ c ω ≤ 1 := fun ω => by
    simp only [hc]; split_ifs <;> simp [(b01 ω).1, (b01 ω).2]
  have cb : ∀ ω, c ω ≤ b ω := fun ω => by
    simp only [hc]; split_ifs <;> simp [(b01 ω).1]
  have Z2 : ∀ t, MemLp (fun ω => Z t ω - z) 2 P := fun t =>
    ((memLp_congr_ae (ZY t)).mpr (Y2 t)).sub (memLp_const z)
  have N2 : ∀ t, MemLp (fun ω => min (Z t ω - z) 0) 2 P := fun t =>
    (Z2 t).mono (((Z2 t).1.inf aestronglyMeasurable_const)) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      rcases le_total (Z t ω - z) 0 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]; simp)
  have bdd : ∀ {a : Ω → ℝ} {φ : Ω → ℝ}, StronglyMeasurable[F u] a → (∀ ω, 0 ≤ a ω ∧ a ω ≤ 1) →
      Integrable φ P → Integrable (fun ω => a ω * φ ω) P := fun {a φ} am a01 hφ =>
    hφ.bdd_mul (c := 1) (am.mono (F.le u)).aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (a01 ω).1]; exact (a01 ω).2)
  have cmin2 : MemLp (fun ω => c ω * min (Z u ω - z) 0) 2 P :=
    (N2 u).mono ((cm.mono (F.le u)).aestronglyMeasurable.mul (N2 u).1) (ae_of_all _ fun ω => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (c01 ω).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (c01 ω).2)
  have hmnm : StronglyMeasurable[F u] (fun ω => min (Z u ω - z) 0) := by
    have hZ : StronglyMeasurable[F u] (fun ω => Z u ω - z) := (Zm u).sub stronglyMeasurable_const
    exact (continuous_id.min continuous_const).comp_stronglyMeasurable hZ
  have I2 : ∫ ω, c ω * min (Z u ω - z) 0 * (M v ω - M u ω) ∂P = 0 :=
    orth hM M2 huv (cm.mul hmnm) cmin2
  have J1 := bdd cm c01 (N2 u).integrable_sq
  have J1' := bdd bm b01 (N2 u).integrable_sq
  have J2 : Integrable (fun ω => c ω * min (Z u ω - z) 0 * (M v ω - M u ω)) P :=
    cmin2.integrable_mul ((M2 v).sub (M2 u))
  have J4 := bdd cm c01 (dM2 u v)
  -- the bracket
  have I4 : ∫ ω, c ω * (M v ω - M u ω) ^ 2 ∂P ≤
      2 * K ^ 2 * H * ∫ ω, c ω * (min (Z u ω - z) 0) ^ 2 ∂P + 2 * K ^ 2 * H * η ^ 2 +
        2 * K ^ 2 * ∫ ω, Q ω ∂P := by
    rw [hqv u v huv c cm c01]
    have hR : Integrable (fun ω => 2 * K ^ 2 * H * (c ω * (min (Z u ω - z) 0) ^ 2) +
        2 * K ^ 2 * H * η ^ 2 + 2 * K ^ 2 * Q ω) P :=
      ((J1.const_mul _).add (integrable_const _)).add (hQi.1.const_mul _)
    have hle : ∀ᵐ ω ∂P, c ω * (∫ r in (u : ℝ)..v, (f (Y r.toNNReal ω)) ^ 2) ≤
        2 * K ^ 2 * H * (c ω * (min (Z u ω - z) 0) ^ 2) +
        2 * K ^ 2 * H * η ^ 2 + 2 * K ^ 2 * Q ω := by
      filter_upwards [ZY u] with ω hω
      have h3 := (path_step hK cf cg lf lg bg fz gz (yc ω) huv').2.2
      simp only [Real.toNNReal_coe] at h3
      rw [← hH, ← hω] at h3
      have h4 : c ω * (Z u ω - z) ^ 2 ≤ c ω * (min (Z u ω - z) 0) ^ 2 + η ^ 2 := by
        by_cases hle : Z u ω - z ≤ η
        · rcases le_total (Z u ω - z) 0 with h0 | h0
          · rw [min_eq_left h0]; nlinarith
          · have : (Z u ω - z) ^ 2 ≤ η ^ 2 := pow_le_pow_left₀ h0 hle 2
            have h7 := mul_le_mul (c01 ω).2 this (sq_nonneg _) zero_le_one
            have h8 := mul_nonneg (c01 ω).1 (sq_nonneg (min (Z u ω - z) 0))
            linarith
        · have : c ω = 0 := by simp only [hc, if_neg hle, mul_zero]
          rw [this]; nlinarith
      have h5 := mul_le_mul_of_nonneg_left h3 (c01 ω).1
      have hQe : Q ω = ∫ r in (u : ℝ)..v, (Y r.toNNReal ω - Z u ω) ^ 2 := by
        simp only [hQ]; rw [hω]
      rw [← hQe] at h5
      have h6 : c ω * (2 * K ^ 2 * Q ω) ≤ 2 * K ^ 2 * Q ω :=
        mul_le_of_le_one_left (mul_nonneg (by positivity) (Q0 ω)) (c01 ω).2
      have h7 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * K ^ 2 * H by positivity)
      nlinarith
    have : ∫ ω, c ω * (∫ r in (u : ℝ)..v, (f (Y r.toNNReal ω)) ^ 2) ∂P ≤
        ∫ ω, (2 * K ^ 2 * H * (c ω * (min (Z u ω - z) 0) ^ 2) +
        2 * K ^ 2 * H * η ^ 2 + 2 * K ^ 2 * Q ω) ∂P :=
      integral_mono_of_nonneg (ae_of_all _ fun ω => mul_nonneg (c01 ω).1
        (intervalIntegral.integral_nonneg huv' fun r _ => sq_nonneg _)) hR hle
    refine this.trans (le_of_eq ?_)
    have e := (int5 J1 hQi.1 (integrable_zero Ω ℝ P) (integrable_zero Ω ℝ P) (2 * K ^ 2 * H)
      (2 * K ^ 2) 0 0 (2 * K ^ 2 * H * η ^ 2)).2
    simp only [zero_mul, add_zero] at e
    rw [show (2 * K ^ 2 * H * ∫ ω, c ω * (min (Z u ω - z) 0) ^ 2 ∂P + 2 * K ^ 2 * H * η ^ 2 +
        2 * K ^ 2 * ∫ ω, Q ω ∂P) = (2 * K ^ 2 * H * ∫ ω, c ω * (min (Z u ω - z) 0) ^ 2 ∂P +
        2 * K ^ 2 * ∫ ω, Q ω ∂P + 2 * K ^ 2 * H * η ^ 2) by ring, ← e]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  have I1 : ∫ ω, c ω * (min (Z u ω - z) 0) ^ 2 ∂P ≤ ∫ ω, b ω * (min (Z u ω - z) 0) ^ 2 ∂P :=
    integral_mono J1 J1' fun ω => mul_le_mul_of_nonneg_right (cb ω) (sq_nonneg _)
  have hR : Integrable (fun ω => (1 + 3 * K * H) * (c ω * (min (Z u ω - z) 0) ^ 2) +
      2 * (c ω * min (Z u ω - z) 0 * (M v ω - M u ω)) + K * Q ω +
      2 * (c ω * (M v ω - M u ω) ^ 2) + 2 * K ^ 2 * H ^ 2) P :=
    (int5 J1 J2 hQi.1 J4 _ _ _ _ _).1
  have hfin : ∫ ω, b ω * (if |Z v ω - Z u ω| ≤ η then 1 else 0) * (min (Z v ω - z) 0) ^ 2 ∂P ≤
      ∫ ω, ((1 + 3 * K * H) * (c ω * (min (Z u ω - z) 0) ^ 2) +
      2 * (c ω * min (Z u ω - z) 0 * (M v ω - M u ω)) + K * Q ω +
      2 * (c ω * (M v ω - M u ω) ^ 2) + 2 * K ^ 2 * H ^ 2) ∂P := by
    refine integral_mono_of_nonneg (ae_of_all _ fun ω => mul_nonneg (mul_nonneg (b01 ω).1
      (by split_ifs <;> norm_num)) (sq_nonneg _)) hR ?_
    filter_upwards [ZY u, ZY v, hinc u v huv] with ω h1 h2 h3
    obtain ⟨h4, h5, -⟩ := path_step hK cf cg lf lg bg fz gz (yc ω) huv'
    simp only [Real.toNNReal_coe] at h4 h5
    have hQe : Q ω = ∫ r in (u : ℝ)..v, (Y r.toNNReal ω - Y u ω) ^ 2 := rfl
    rw [← hQe, ← hH, ← h1] at h4
    rw [← hH] at h5
    rw [← h1, ← h2] at h3
    set A := ∫ r in (u : ℝ)..v, g (Y r.toNNReal ω) with hA
    set dM := M v ω - M u ω with hdM
    set mn := min (Z u ω - z) 0 with hmn
    have key : b ω * (if |Z v ω - Z u ω| ≤ η then 1 else 0) * (min (Z v ω - z) 0) ^ 2 ≤
        c ω * (mn ^ 2 + 2 * mn * (dM + A) + (dM + A) ^ 2) := by
      by_cases hle : |Z v ω - Z u ω| ≤ η
      · have := psi_step (Z u ω - z) (Z v ω - z) η (by simpa using hle)
        rw [sub_sub_sub_cancel_right, h3, ← hmn] at this
        have := mul_le_mul_of_nonneg_left this (b01 ω).1
        simp only [hc, if_pos hle, mul_one]
        rw [mul_assoc]; exact this
      · rw [if_neg hle, mul_zero, zero_mul]
        refine mul_nonneg (c01 ω).1 ?_
        nlinarith [sq_nonneg (mn + (dM + A))]
    refine key.trans ?_
    have hc0 := (c01 ω).1
    have e1 : mn ^ 2 + 2 * mn * (dM + A) + (dM + A) ^ 2 ≤
        (1 + 3 * K * H) * mn ^ 2 + 2 * (mn * dM) + K * Q ω + 2 * dM ^ 2 + 2 * K ^ 2 * H ^ 2 := by
      linarith [sq_nonneg (dM - A)]
    have e2 := mul_le_mul_of_nonneg_left e1 hc0
    have e3 : c ω * (K * Q ω) ≤ K * Q ω :=
      mul_le_of_le_one_left (mul_nonneg hK (Q0 ω)) (c01 ω).2
    have e4 : c ω * (2 * K ^ 2 * H ^ 2) ≤ 2 * K ^ 2 * H ^ 2 :=
      mul_le_of_le_one_left (by positivity) (c01 ω).2
    have e5 : c ω * ((1 + 3 * K * H) * mn ^ 2 + 2 * (mn * dM) + K * Q ω + 2 * dM ^ 2 +
        2 * K ^ 2 * H ^ 2) = (1 + 3 * K * H) * (c ω * mn ^ 2) + 2 * (c ω * mn * dM) +
        c ω * (K * Q ω) + 2 * (c ω * dM ^ 2) + c ω * (2 * K ^ 2 * H ^ 2) := by ring
    linarith
  have hval : ∫ ω, ((1 + 3 * K * H) * (c ω * (min (Z u ω - z) 0) ^ 2) +
      2 * (c ω * min (Z u ω - z) 0 * (M v ω - M u ω)) + K * Q ω +
      2 * (c ω * (M v ω - M u ω) ^ 2) + 2 * K ^ 2 * H ^ 2) ∂P =
      (1 + 3 * K * H) * ∫ ω, c ω * (min (Z u ω - z) 0) ^ 2 ∂P + K * ∫ ω, Q ω ∂P +
      2 * ∫ ω, c ω * (M v ω - M u ω) ^ 2 ∂P + 2 * K ^ 2 * H ^ 2 := by
    rw [(int5 J1 J2 hQi.1 J4 _ _ _ _ _).2, I2, mul_zero, add_zero]
  rw [hval] at hfin
  set a := ∫ ω, c ω * (min (Z u ω - z) 0) ^ 2 ∂P
  set a' := ∫ ω, b ω * (min (Z u ω - z) 0) ^ 2 ∂P
  set q := ∫ ω, Q ω ∂P
  have a0 : 0 ≤ a' := integral_nonneg fun ω => mul_nonneg (b01 ω).1 (sq_nonneg _)
  have k1 : (K + 4 * K ^ 2) * q ≤ (K + 4 * K ^ 2) * (4 * K ^ 2 * H * H) :=
    mul_le_mul_of_nonneg_left hQi.2 (by positivity)
  have k2 : (1 + 3 * K * H + 4 * K ^ 2 * H) * a ≤ (1 + 3 * K * H + 4 * K ^ 2 * H) * a' :=
    mul_le_mul_of_nonneg_left I1 (by positivity)
  have k3 : 0 ≤ (2 * K ^ 2 + (K + 4 * K ^ 2) * (4 * K ^ 2)) * H * a' := by positivity
  have k4 : 0 ≤ (3 * K + 2 * K ^ 2 + (K + 4 * K ^ 2) * (4 * K ^ 2)) * H * η ^ 2 := by positivity
  have k5 : 0 ≤ (3 * K + 4 * K ^ 2) * H * H := by positivity
  linarith

/-- Iteration of a one-step estimate over a fine grid. -/
theorem iter {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Y Z : ℝ≥0 → Ω → ℝ} {z C : ℝ} (hC : 0 ≤ C)
    (Yc : ∀ ω, Continuous fun t => Y t ω)
    (Zm : ∀ t, StronglyMeasurable[F t] (Z t)) (ZY : ∀ t, Z t =ᵐ[P] Y t)
    (Zi : ∀ t, Integrable (fun ω => (min (Z t ω - z) 0) ^ 2) P)
    (hstep : ∀ u v : ℝ≥0, u ≤ v → (v : ℝ) - u ≤ 1 → ∀ η : ℝ, 0 < η → ∀ b : Ω → ℝ,
      StronglyMeasurable[F u] b → (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) →
      ∫ ω, b ω * (if |Z v ω - Z u ω| ≤ η then 1 else 0) * (min (Z v ω - z) 0) ^ 2 ∂P ≤
      (1 + C * ((v : ℝ) - u)) * ∫ ω, b ω * (min (Z u ω - z) 0) ^ 2 ∂P +
        C * ((v : ℝ) - u) * (η ^ 2 + ((v : ℝ) - u)))
    {s t : ℝ≥0} (hst : s ≤ t) {b : Ω → ℝ} (bm : StronglyMeasurable[F s] b)
    (b01 : ∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) :
    ∫ ω, b ω * (min (Z t ω - z) 0) ^ 2 ∂P ≤
      Real.exp (C * ((t : ℝ) - s)) * ∫ ω, b ω * (min (Z s ω - z) 0) ^ 2 ∂P := by
  set T : ℝ := (t : ℝ) - s with hT
  have T0 : 0 ≤ T := sub_nonneg.mpr (by exact_mod_cast hst)
  set a := ∫ ω, b ω * (min (Z s ω - z) 0) ^ 2 ∂P with ha
  have a0 : 0 ≤ a := integral_nonneg fun ω => mul_nonneg (b01 ω).1 (sq_nonneg _)
  let U : ℕ → ℕ → ℝ≥0 := fun n i => s + i * ((t - s) / n)
  have Uc : ∀ n i, ((U n i : ℝ≥0) : ℝ) = s + i * (T / n) := fun n i => by
    simp only [U]; push_cast [NNReal.coe_sub hst]; rfl
  have U0 : ∀ n, U n 0 = s := fun n => by simp [U]
  have Un : ∀ n, 0 < n → U n n = t := fun n hn => by
    rw [← NNReal.coe_inj, Uc]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp; rw [hT]; ring
  have Um : ∀ n i j, i ≤ j → U n i ≤ U n j := fun n i j hij => by
    simp only [U]; gcongr
  have main_est : ∀ η : ℝ, 0 < η →
      ∫ ω, b ω * (min (Z t ω - z) 0) ^ 2 ∂P ≤ Real.exp (C * T) * (a + C * T * η ^ 2) := by
    intro η hη
    let w : ℕ → ℕ → Ω → ℝ := fun n i ω =>
      b ω * ∏ k ∈ Finset.range i, (if |Z (U n (k + 1)) ω - Z (U n k) ω| ≤ η then (1 : ℝ) else 0)
    have w01 : ∀ n i ω, 0 ≤ w n i ω ∧ w n i ω ≤ 1 := fun n i ω => by
      have h1 : 0 ≤ ∏ k ∈ Finset.range i,
          (if |Z (U n (k + 1)) ω - Z (U n k) ω| ≤ η then (1 : ℝ) else 0) :=
        Finset.prod_nonneg fun k _ => by split_ifs <;> norm_num
      have h2 : ∏ k ∈ Finset.range i,
          (if |Z (U n (k + 1)) ω - Z (U n k) ω| ≤ η then (1 : ℝ) else 0) ≤ 1 :=
        Finset.prod_le_one (fun k _ => by split_ifs <;> norm_num)
          fun k _ => by split_ifs <;> norm_num
      exact ⟨mul_nonneg (b01 ω).1 h1, mul_le_one₀ (b01 ω).2 h1 h2⟩
    have ws : ∀ n i ω, w n (i + 1) ω = w n i ω *
        (if |Z (U n (i + 1)) ω - Z (U n i) ω| ≤ η then (1 : ℝ) else 0) := fun n i ω => by
      simp only [w]; rw [Finset.prod_range_succ, mul_assoc]
    have wm : ∀ n i, StronglyMeasurable[F (U n i)] (w n i) := by
      intro n i
      induction i with
      | zero =>
        have e : w n 0 = b := by funext ω; simp [w]
        rw [e, U0]; exact bm
      | succ i ih =>
        have e : w n (i + 1) = fun ω => w n i ω *
          (if |Z (U n (i + 1)) ω - Z (U n i) ω| ≤ η then (1 : ℝ) else 0) := funext (ws n i)
        rw [e]
        refine (ih.mono (F.mono (Um n i (i + 1) (Nat.le_succ i)))).mul
          (StronglyMeasurable.ite ?_ stronglyMeasurable_const stronglyMeasurable_const)
        have h1 : StronglyMeasurable[F (U n (i + 1))]
            (fun ω => |Z (U n (i + 1)) ω - Z (U n i) ω|) := by
          have h2 := (Zm (U n (i + 1))).sub
            ((Zm (U n i)).mono (F.mono (Um n i (i + 1) (Nat.le_succ i))))
          exact continuous_abs.comp_stronglyMeasurable h2
        exact h1.measurable measurableSet_Iic
    have est : ∀ n : ℕ, 0 < n → T / n ≤ 1 → ∀ i, 
        ∫ ω, w n i ω * (min (Z (U n i) ω - z) 0) ^ 2 ∂P ≤
          (1 + C * (T / n)) ^ i * (a + i * (C * (T / n) * (η ^ 2 + T / n))) := by
      intro n hn hn1 i
      have hh : 0 ≤ T / n := by positivity
      induction i with
      | zero => simp [w, U0, ha]
      | succ i ih =>
        have hd : ((U n (i + 1) : ℝ≥0) : ℝ) - U n i = T / n := by
          rw [Uc, Uc]; push_cast; ring
        have h1 := hstep (U n i) (U n (i + 1)) (Um n i (i + 1) (Nat.le_succ i))
          (by rw [hd]; exact hn1) η hη (w n i) (wm n i) (w01 n i)
        rw [hd] at h1
        simp only [ws]
        refine h1.trans ?_
        set q := 1 + C * (T / n) with hq
        have q1 : 1 ≤ q := by rw [hq]; linarith [mul_nonneg hC hh]
        set e := C * (T / n) * (η ^ 2 + T / n) with he
        have e0 : 0 ≤ e := by positivity
        have h2 := mul_le_mul_of_nonneg_left ih (zero_le_one.trans q1)
        have h3 : e ≤ q ^ (i + 1) * e := le_mul_of_one_le_left e0 (one_le_pow₀ q1)
        calc _ ≤ q * (q ^ i * (a + i * e)) + q ^ (i + 1) * e := add_le_add h2 h3
          _ = _ := by push_cast; ring
    have bound : ∀ n : ℕ, 0 < n → T / n ≤ 1 →
        ∫ ω, w n n ω * (min (Z t ω - z) 0) ^ 2 ∂P ≤
          Real.exp (C * T) * (a + C * T * (η ^ 2 + T / n)) := by
      intro n hn hn1
      have h1 := est n hn hn1 n
      rw [Un n hn] at h1
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have h2 : (1 + C * (T / n)) ^ n ≤ Real.exp (C * T) := by
        have h3 : 1 + C * (T / n) ≤ Real.exp (C * (T / n)) := by
          have := Real.add_one_le_exp (C * (T / n)); linarith
        calc _ ≤ (Real.exp (C * (T / n))) ^ n := pow_le_pow_left₀ (by positivity) h3 n
          _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp
      refine h1.trans ?_
      have h4 : (n : ℝ) * (C * (T / n) * (η ^ 2 + T / n)) = C * T * (η ^ 2 + T / n) := by
        field_simp
      rw [h4]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have lim1 : Filter.Tendsto (fun n : ℕ => ∫ ω, w n n ω * (min (Z t ω - z) 0) ^ 2 ∂P)
        Filter.atTop (nhds (∫ ω, b ω * (min (Z t ω - z) 0) ^ 2 ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun ω => (min (Z t ω - z) 0) ^ 2)
        (fun n => ?_) (Zi t) (fun n => ae_of_all _ fun ω => ?_) ?_
      · exact ((wm n n).mono (F.le _)).aestronglyMeasurable.mul (Zi t).1
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (w01 n n ω).1 (sq_nonneg _))]
        exact mul_le_of_le_one_left (sq_nonneg _) (w01 n n ω).2
      · have hall : ∀ᵐ ω ∂P, ∀ n k, Z (U n k) ω = Y (U n k) ω :=
          ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => ZY _
        filter_upwards [hall] with ω hω
        have uc := (isCompact_Icc (a := s) (b := t)).uniformContinuousOn_of_continuous
          (Yc ω).continuousOn
        obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.mp uc η hη
        have ev : ∀ᶠ n : ℕ in Filter.atTop, T / n < d ∧ 0 < n :=
          ((tendsto_const_div_atTop_nhds_zero_nat T).eventually_lt_const hd).and
            (Filter.eventually_gt_atTop 0)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [ev] with n hn
        have : w n n ω = b ω := by
          simp only [w]
          rw [Finset.prod_eq_one, mul_one]
          intro k hk
          rw [if_pos]
          rw [hω, hω]
          have hk' := Finset.mem_range.mp hk
          have m1 : ∀ j ≤ n, U n j ∈ Set.Icc s t := fun j hj =>
            ⟨by rw [← U0 n]; exact Um n 0 j (Nat.zero_le _), by rw [← Un n hn.2]; exact Um n j n hj⟩
          have := hd' _ (m1 (k + 1) hk') _ (m1 k hk'.le) (by
            rw [NNReal.dist_eq, Uc, Uc]
            have e : (s : ℝ) + ((k + 1 : ℕ) : ℝ) * (T / n) - (s + k * (T / n)) = T / n := by
              push_cast; ring
            rw [e, abs_of_nonneg (by positivity)]; exact hn.1)
          rw [Real.dist_eq] at this
          exact this.le
        rw [this]
    have lim2 : Filter.Tendsto (fun n : ℕ => Real.exp (C * T) * (a + C * T * (η ^ 2 + T / n)))
        Filter.atTop (nhds (Real.exp (C * T) * (a + C * T * (η ^ 2 + 0)))) :=
      ((((tendsto_const_div_atTop_nhds_zero_nat T).const_add _).const_mul _).const_add _).const_mul _
    rw [add_zero] at lim2
    refine le_of_tendsto_of_tendsto lim1 lim2 ?_
    filter_upwards [(tendsto_const_div_atTop_nhds_zero_nat T).eventually_lt_const zero_lt_one,
      Filter.eventually_gt_atTop 0] with n h1 h2 using bound n h2 h1.le
  have lim : Filter.Tendsto (fun η : ℝ => Real.exp (C * T) * (a + C * T * η ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (C * T) * (a + C * T * 0 ^ 2))) :=
    ((by fun_prop : Continuous fun η : ℝ => Real.exp (C * T) * (a + C * T * η ^ 2)).tendsto
      0).mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto lim (Filter.eventually_of_mem self_mem_nhdsWithin fun η hη => main_est η hη)
  simpa using this

/-- A weighted contraction of the negative part forces absorption above the level. -/
theorem absorb {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Y Z : ℝ≥0 → Ω → ℝ} {z C : ℝ} (hC : 0 ≤ C)
    (Yc : ∀ ω, Continuous fun t => Y t ω)
    (Zm : ∀ t, StronglyMeasurable[F t] (Z t)) (ZY : ∀ t, Z t =ᵐ[P] Y t)
    (Zi : ∀ t, Integrable (fun ω => (min (Z t ω - z) 0) ^ 2) P)
    (hit : ∀ s t : ℝ≥0, s ≤ t → ∀ b : Ω → ℝ, StronglyMeasurable[F s] b →
      (∀ ω, 0 ≤ b ω ∧ b ω ≤ 1) →
      ∫ ω, b ω * (min (Z t ω - z) 0) ^ 2 ∂P ≤
        Real.exp (C * ((t : ℝ) - s)) * ∫ ω, b ω * (min (Z s ω - z) 0) ^ 2 ∂P) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → z ≤ Y s ω → z ≤ Y t ω := by
  have claim : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ∀ s ≤ t, z ≤ Y s ω → z ≤ Y t ω := by
    intro t
    let τ : ℕ → ℕ → ℝ≥0 := fun n j => j * (t / n)
    let χ : ℕ → ℕ → ℕ → Ω → ℝ := fun k n j ω =>
      if (min (Z (τ n j) ω - z) 0) ^ 2 ≤ 1 / ((k : ℝ) + 1) then 1 else 0
    let R : ℕ → ℕ → ℕ → Ω → ℝ := fun k n j ω => ∏ i ∈ Finset.range j, (1 - χ k n i ω)
    have χ01 : ∀ k n j ω, 0 ≤ χ k n j ω ∧ χ k n j ω ≤ 1 := fun k n j ω => by
      simp only [χ]; split_ifs <;> norm_num
    have R01 : ∀ k n j ω, 0 ≤ R k n j ω ∧ R k n j ω ≤ 1 := fun k n j ω =>
      ⟨Finset.prod_nonneg fun i _ => by linarith [(χ01 k n i ω).2],
        Finset.prod_le_one (fun i _ => by linarith [(χ01 k n i ω).2])
          fun i _ => by linarith [(χ01 k n i ω).1]⟩
    have Rs : ∀ k n j ω, R k n (j + 1) ω = R k n j ω * (1 - χ k n j ω) := fun k n j ω => by
      simp only [R]; rw [Finset.prod_range_succ]
    have τm : ∀ n i j, i ≤ j → τ n i ≤ τ n j := fun n i j hij => by simp only [τ]; gcongr
    have τt : ∀ n j, 0 < n → j ≤ n → τ n j ≤ t := fun n j hn hj => by
      simp only [τ]
      have h1 : (0 : ℝ≥0) < n := by exact_mod_cast hn
      rw [mul_div_assoc', div_le_iff₀ h1, mul_comm]
      gcongr
    have ψm : ∀ r, StronglyMeasurable[F r] (fun ω => (min (Z r ω - z) 0) ^ 2) := fun r =>
      ((by fun_prop : Continuous fun x : ℝ => (min (x - z) 0) ^ 2)).comp_stronglyMeasurable (Zm r)
    have χm : ∀ k n j, StronglyMeasurable[F (τ n j)] (χ k n j) := fun k n j =>
      StronglyMeasurable.ite ((ψm (τ n j)).measurable measurableSet_Iic)
        stronglyMeasurable_const stronglyMeasurable_const
    have Rm : ∀ k n j l, (∀ i < j, i ≤ l) → StronglyMeasurable[F (τ n l)] (R k n j) := by
      intro k n j l
      induction j with
      | zero =>
        intro _
        have e : R k n 0 = fun _ => 1 := by funext ω; simp [R]
        rw [e]; exact stronglyMeasurable_const
      | succ j ih =>
        intro hj
        have e : R k n (j + 1) = fun ω => R k n j ω * (1 - χ k n j ω) := funext (Rs k n j)
        rw [e]
        exact (ih fun i hi => hj i (hi.trans (Nat.lt_succ_self j))).mul
          (stronglyMeasurable_const.sub ((χm k n j).mono (F.mono (τm n j l (hj j (Nat.lt_succ_self j))))))
    have bi : ∀ {a : Ω → ℝ}, StronglyMeasurable a → (∀ ω, 0 ≤ a ω ∧ a ω ≤ 1) →
        Integrable a P ∧ ∀ r, Integrable (fun ω => a ω * (min (Z r ω - z) 0) ^ 2) P :=
      fun {a} am a01 => by
        have hb : ∀ᵐ ω ∂P, ‖a ω‖ ≤ 1 := ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (a01 ω).1]; exact (a01 ω).2
        exact ⟨Integrable.of_bound am.aestronglyMeasurable 1 hb,
          fun r => (Zi r).bdd_mul (c := 1) am.aestronglyMeasurable hb⟩
    have est : ∀ k n, 0 < n → ∀ j ≤ n + 1,
        ∫ ω, (1 - R k n j ω) * (min (Z t ω - z) 0) ^ 2 ∂P ≤
          Real.exp (C * t) * (1 / ((k : ℝ) + 1)) * ∫ ω, (1 - R k n j ω) ∂P := by
      intro k n hn j
      induction j with
      | zero => intro _; simp [R]
      | succ j ih =>
        intro hj
        have hj' : j ≤ n := Nat.le_of_succ_le_succ hj
        have h1 := ih (hj'.trans (Nat.le_succ n))
        set β : Ω → ℝ := fun ω => R k n j ω * χ k n j ω with hβ
        have βm : StronglyMeasurable[F (τ n j)] β := (Rm k n j j fun i hi => hi.le).mul (χm k n j)
        have β01 : ∀ ω, 0 ≤ β ω ∧ β ω ≤ 1 := fun ω =>
          ⟨mul_nonneg (R01 k n j ω).1 (χ01 k n j ω).1,
            mul_le_one₀ (R01 k n j ω).2 (χ01 k n j ω).1 (χ01 k n j ω).2⟩
        have e : ∀ ω, 1 - R k n (j + 1) ω = (1 - R k n j ω) + β ω := fun ω => by
          rw [Rs]; simp only [hβ]; ring
        have r1 := bi (a := fun ω => 1 - R k n j ω)
          (stronglyMeasurable_const.sub ((Rm k n j j fun i hi => hi.le).mono (F.le _)))
          (fun ω => ⟨by linarith [(R01 k n j ω).2], by linarith [(R01 k n j ω).1]⟩)
        have r2 := bi (βm.mono (F.le _)) β01
        have h2 := hit (τ n j) t (τt n j hn hj') β βm β01
        have h3 : ∫ ω, β ω * (min (Z (τ n j) ω - z) 0) ^ 2 ∂P ≤
            1 / ((k : ℝ) + 1) * ∫ ω, β ω ∂P := by
          rw [← integral_const_mul]
          refine integral_mono (r2.2 _) (r2.1.const_mul _) fun ω => ?_
          simp only [hβ, χ]
          split_ifs with hle
          · rw [mul_one, mul_comm]
            exact mul_le_mul_of_nonneg_right hle (R01 k n j ω).1
          · simp
        have h4 : Real.exp (C * ((t : ℝ) - τ n j)) ≤ Real.exp (C * t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [(τ n j).2]) hC)
        have hk : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
        have hβ0 : 0 ≤ ∫ ω, β ω ∂P := integral_nonneg fun ω => (β01 ω).1
        have h5 : ∫ ω, β ω * (min (Z t ω - z) 0) ^ 2 ∂P ≤
            Real.exp (C * t) * (1 / ((k : ℝ) + 1)) * ∫ ω, β ω ∂P := by
          refine h2.trans ((mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le).trans ?_)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right h4 (mul_nonneg hk hβ0)
        simp only [e, add_mul]
        rw [integral_add (r1.2 t) (r2.2 t), integral_add r1.1 r2.1, mul_add]
        exact add_le_add h1 h5
    let X : ℕ → ℕ → Ω → ENNReal := fun k n ω =>
      ENNReal.ofReal ((1 - R k (n + 1) (n + 2) ω) * (min (Z t ω - z) 0) ^ 2)
    have Rm' : ∀ k n j, StronglyMeasurable (fun ω => 1 - R k n j ω) := fun k n j =>
      stronglyMeasurable_const.sub ((Rm k n j j fun i hi => hi.le).mono (F.le _))
    have Xm : ∀ k n, Measurable (X k n) := fun k n =>
      (((Rm' k (n + 1) (n + 2)).mul ((ψm t).mono (F.le _))).measurable).ennreal_ofReal
    have R01' : ∀ k n j ω, 0 ≤ 1 - R k n j ω ∧ 1 - R k n j ω ≤ 1 := fun k n j ω =>
      ⟨by linarith [(R01 k n j ω).2], by linarith [(R01 k n j ω).1]⟩
    have XI : ∀ k n, ∫⁻ ω, X k n ω ∂P ≤ ENNReal.ofReal (Real.exp (C * t) * (1 / ((k : ℝ) + 1))) := by
      intro k n
      have r := bi (Rm' k (n + 1) (n + 2)) (R01' k (n + 1) (n + 2))
      simp only [X]
      rw [← ofReal_integral_eq_lintegral_ofReal (r.2 t)
        (ae_of_all _ fun ω => mul_nonneg (R01' k (n + 1) (n + 2) ω).1 (sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ((est k (n + 1) (Nat.succ_pos n) (n + 2) le_rfl).trans ?_)
      refine mul_le_of_le_one_right (by positivity) ?_
      calc _ ≤ ∫ ω, (1 : ℝ) ∂P := integral_mono r.1 (integrable_const _)
            fun ω => (R01' k (n + 1) (n + 2) ω).2
        _ = 1 := by simp
    let Φ : Ω → ENNReal := fun ω => ⨅ k, Filter.liminf (fun n => X k n ω) Filter.atTop
    have Φm : Measurable Φ := Measurable.iInf fun k => Measurable.liminf (Xm k)
    have ΦI : ∫⁻ ω, Φ ω ∂P = 0 := by
      have h1 : ∀ k : ℕ, ∫⁻ ω, Φ ω ∂P ≤ ENNReal.ofReal (Real.exp (C * t) * (1 / ((k : ℝ) + 1))) := by
        intro k
        calc ∫⁻ ω, Φ ω ∂P ≤ ∫⁻ ω, Filter.liminf (fun n => X k n ω) Filter.atTop ∂P :=
              lintegral_mono fun ω => iInf_le _ k
          _ ≤ Filter.liminf (fun n => ∫⁻ ω, X k n ω ∂P) Filter.atTop := lintegral_liminf_le (Xm k)
          _ ≤ Filter.liminf (fun _ : ℕ => ENNReal.ofReal (Real.exp (C * t) * (1 / ((k : ℝ) + 1))))
              Filter.atTop := Filter.liminf_le_liminf (Filter.Eventually.of_forall (XI k))
          _ = _ := Filter.liminf_const _
      have h2 : Filter.Tendsto (fun k : ℕ => ENNReal.ofReal (Real.exp (C * t) * (1 / ((k : ℝ) + 1))))
          Filter.atTop (nhds (ENNReal.ofReal (Real.exp (C * t) * 0))) :=
        ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _)
      rw [mul_zero, ENNReal.ofReal_zero] at h2
      exact le_antisymm (ge_of_tendsto h2 (Filter.Eventually.of_forall h1)) zero_le
    have Φ0 := (lintegral_eq_zero_iff Φm).mp ΦI
    have hall : ∀ᵐ ω ∂P, ∀ n j, Z (τ n j) ω = Y (τ n j) ω :=
      ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => ZY _
    filter_upwards [Φ0, hall, ZY t] with ω h0 hω ht s hs hz
    by_contra hneg
    push Not at hneg
    have hst : s < t := lt_of_le_of_ne hs (by rintro rfl; exact absurd hz (not_le.mpr hneg))
    have t0 : (0 : ℝ) < t := by exact_mod_cast (zero_le.trans_lt hst)
    have key : ∀ k, Filter.liminf (fun n => X k n ω) Filter.atTop =
        ENNReal.ofReal ((min (Z t ω - z) 0) ^ 2) := by
      intro k
      have cψ : Continuous fun r : ℝ≥0 => (min (Y r ω - z) 0) ^ 2 :=
        (by fun_prop : Continuous fun x : ℝ => (min (x - z) 0) ^ 2).comp (Yc ω)
      have h1 : (min (Y s ω - z) 0) ^ 2 < 1 / ((k : ℝ) + 1) := by
        rw [min_eq_right (by linarith)]
        have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        simpa using this
      obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.mp
        (cψ.continuousAt.eventually_lt continuousAt_const h1)
      have ev : ∀ᶠ n : ℕ in Filter.atTop, (t : ℝ) / ((n : ℝ) + 1) < d := by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
        rw [mul_zero] at this
        filter_upwards [this.eventually_lt_const hd] with n hn
        rwa [mul_one_div] at hn
      have : (fun n => X k n ω) =ᶠ[Filter.atTop] fun _ =>
          ENNReal.ofReal ((min (Z t ω - z) 0) ^ 2) := by
        filter_upwards [ev] with n hn
        have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        set j := ⌊(s : ℝ) * ((n : ℝ) + 1) / t⌋₊ with hj
        have j1 : (j : ℝ) ≤ (s : ℝ) * ((n : ℝ) + 1) / t := Nat.floor_le (by positivity)
        have j2 : (s : ℝ) * ((n : ℝ) + 1) / t < j + 1 := Nat.lt_floor_add_one _
        rw [le_div_iff₀ t0] at j1
        rw [div_lt_iff₀ t0] at j2
        have hst' : (s : ℝ) < t := by exact_mod_cast hst
        have j3 : j < n + 2 := by
          have : (j : ℝ) < (n : ℝ) + 2 := by
            by_contra hc
            push Not at hc
            nlinarith
          exact_mod_cast this
        have hτ : ((τ (n + 1) j : ℝ≥0) : ℝ) = j * t / ((n : ℝ) + 1) := by
          simp only [τ]; push_cast; ring
        have h2 := hd' (y := τ (n + 1) j) (by
          rw [NNReal.dist_eq, hτ, abs_lt]
          constructor
          · have : (s : ℝ) - t / ((n : ℝ) + 1) < j * t / ((n : ℝ) + 1) := by
              rw [lt_div_iff₀ hN, sub_mul, div_mul_cancel₀ _ hN.ne']; linarith
            linarith
          · have : j * t / ((n : ℝ) + 1) ≤ (s : ℝ) := by rw [div_le_iff₀ hN]; exact j1
            linarith)
        have h3 : χ k (n + 1) j ω = 1 := by
          simp only [χ]; rw [if_pos]; rw [hω]; exact h2.le
        have h4 : R k (n + 1) (n + 2) ω = 0 := by
          simp only [R]
          exact Finset.prod_eq_zero (Finset.mem_range.mpr j3) (by rw [h3, sub_self])
        simp only [X]; rw [h4]; simp
      rw [Filter.liminf_congr this]; exact Filter.liminf_const _
    have h5 : Φ ω = ENNReal.ofReal ((min (Z t ω - z) 0) ^ 2) := by
      simp only [Φ, key]; exact ciInf_const
    rw [h5] at h0
    have h6 := ENNReal.ofReal_eq_zero.mp h0
    rw [ht, min_eq_left (by linarith)] at h6
    nlinarith
  have hd : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ s ≤ TopologicalSpace.denseSeq ℝ≥0 n, z ≤ Y s ω →
      z ≤ Y (TopologicalSpace.denseSeq ℝ≥0 n) ω := ae_all_iff.mpr fun n => claim _
  filter_upwards [hd] with ω hω s t hst hz
  by_contra hneg
  push Not at hneg
  have hlt : s < t := lt_of_le_of_ne hst (by rintro rfl; exact absurd hz (not_le.mpr hneg))
  have ho : IsOpen ({r : ℝ≥0 | Y r ω < z} ∩ Set.Ioi s) :=
    (isOpen_lt (Yc ω) continuous_const).inter isOpen_Ioi
  obtain ⟨r, ⟨h1, h2⟩, n, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open ho
    ⟨t, hneg, hlt⟩ |>.elim fun n hn => (⟨_, hn, n, rfl⟩ : ∃ r, r ∈ ({r : ℝ≥0 | Y r ω < z} ∩ Set.Ioi s) ∧
      ∃ n, TopologicalSpace.denseSeq ℝ≥0 n = r)
  exact absurd (hω n s (le_of_lt h2) hz) (not_le.mpr h1)

theorem orthg {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ} (hM : Martingale M F P)
    {u v : ℝ≥0} (huv : u ≤ v) {φ : Ω → ℝ}
    (hφ : StronglyMeasurable[F u] φ) (hi : Integrable (φ * (M v - M u)) P) :
    ∫ ω, φ ω * (M v ω - M u ω) ∂P = 0 := by
  have h1 := condExp_mul_of_stronglyMeasurable_left (m := F u) hφ hi
    ((hM.integrable v).sub (hM.integrable u))
  have h3 : P[M v - M u | F u] =ᵐ[P] 0 := by
    refine (condExp_sub (hM.integrable v) (hM.integrable u) _).trans ?_
    filter_upwards [hM.condExp_ae_eq huv, hM.condExp_ae_eq (le_refl u)] with ω a b
    simp [a, b]
  have h4 : ∫ ω, (P[φ * (M v - M u) | F u]) ω ∂P = ∫ ω, (φ * (M v - M u)) ω ∂P :=
    integral_condExp (F.le u)
  have h5 : ∫ ω, (P[φ * (M v - M u) | F u]) ω ∂P = 0 := by
    rw [integral_congr_ae (g := fun _ => (0 : ℝ))]
    · simp
    · filter_upwards [h1, h3] with ω a b
      rw [a]; simp [b]
  rw [h5] at h4
  exact h4.symm

/-- The Euler scheme read from the martingale part. -/
theorem euler {g : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (cg : Continuous g)
    (lg : ∀ a b, |g a - g b| ≤ K * |a - b|) {y μ : ℝ≥0 → ℝ} (cy : Continuous y) {x : ℝ}
    (hy : ∀ t : ℝ≥0, μ t = y t - x - ∫ r in (0 : ℝ)..t, g (y r.toNNReal)) (t : ℝ≥0) :
    Filter.Tendsto (fun n : ℕ => μ t + x + Nat.rec (motive := fun _ => ℝ) 0
      (fun k S => S + (t : ℝ) / (n + 1 : ℕ) * g (μ (k * (t / (n + 1 : ℕ))) + x + S)) (n + 1))
      Filter.atTop (nhds (y t)) := by
  have cyr : Continuous fun r : ℝ => y r.toNNReal := cy.comp continuous_real_toNNReal
  rw [Metric.tendsto_atTop]
  intro ε hε
  set E := Real.exp (K * t) with hE
  have E0 : 0 < E := Real.exp_pos _
  set e := ε / (2 * E) with he
  have e0 : 0 < e := by positivity
  have uc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous
    cy.continuousOn
  obtain ⟨d, hd, hd'⟩ := Metric.uniformContinuousOn_iff.mp uc e e0
  have ev : ∀ᶠ n : ℕ in Filter.atTop, (t : ℝ) / ((n : ℝ) + 1) < d := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
    rw [mul_zero] at this
    filter_upwards [this.eventually_lt_const hd] with n hn
    rwa [mul_one_div] at hn
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp ev
  refine ⟨n0, fun n hn => ?_⟩
  have hnd := hn0 n hn
  set h : ℝ := (t : ℝ) / (n + 1 : ℕ) with hh
  have hh' : h = (t : ℝ) / ((n : ℝ) + 1) := by rw [hh]; push_cast; ring
  have h0 : 0 ≤ h := by positivity
  set τ : ℕ → ℝ≥0 := fun k => k * (t / (n + 1 : ℕ)) with hτ
  have τc : ∀ k, ((τ k : ℝ≥0) : ℝ) = k * h := fun k => by simp only [hτ, hh]; push_cast; ring
  have τn : τ (n + 1) = t := by
    rw [← NNReal.coe_inj, τc, hh]; push_cast; field_simp
  set S : ℕ → ℝ := fun k => Nat.rec (motive := fun _ => ℝ) 0
      (fun k S => S + h * g (μ (τ k) + x + S)) k with hS
  have Ss : ∀ k, S (k + 1) = S k + h * g (μ (τ k) + x + S k) := fun k => rfl
  set I : ℕ → ℝ := fun k => ∫ r in (0 : ℝ)..τ k, g (y r.toNNReal) with hI
  have ii : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ => g (y r.toNNReal)) volume a b :=
    fun a b => (cg.comp cyr).intervalIntegrable _ _
  have err : ∀ k ≤ n + 1, |S k - I k| + e ≤ (1 + K * h) ^ k * e := by
    intro k
    induction k with
    | zero => intro _; simp [hS, hI, hτ]
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_succ_le hk)
      have τs : ((τ k : ℝ≥0) : ℝ) + h = τ (k + 1) := by rw [τc, τc]; push_cast; ring
      have h2 : I (k + 1) - I k = ∫ r in (τ k : ℝ)..τ (k + 1), g (y r.toNNReal) := by
        simp only [hI]; rw [intervalIntegral.integral_interval_sub_left (ii _ _) (ii _ _)]
      have h3 : μ (τ k) + x + S k = y (τ k) + (S k - I k) := by rw [hy]; simp only [hI]; ring
      have h4 : S (k + 1) - I (k + 1) = (S k - I k) -
          ∫ r in (τ k : ℝ)..τ (k + 1), (g (y r.toNNReal) - g (μ (τ k) + x + S k)) := by
        rw [intervalIntegral.integral_sub (ii _ _) (by simp), intervalIntegral.integral_const,
          ← h2, Ss, ← τs, smul_eq_mul]; ring
      have h5 : ‖∫ r in (τ k : ℝ)..τ (k + 1), (g (y r.toNNReal) - g (μ (τ k) + x + S k))‖ ≤
          K * (e + |S k - I k|) * |((τ (k + 1) : ℝ≥0) : ℝ) - τ k| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => ?_
        rw [Set.uIoc_of_le (by rw [← τs]; linarith)] at hr
        rw [Real.norm_eq_abs]
        refine (lg _ _).trans (mul_le_mul_of_nonneg_left ?_ hK)
        rw [h3]
        have r0 : 0 ≤ r := (τ k).2.trans hr.1.le
        have hkn : ((τ (k + 1) : ℝ≥0) : ℝ) ≤ t := by
          rw [← τn, τc, τc]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) h0
        have m1 : r.toNNReal ∈ Set.Icc 0 t := ⟨zero_le, by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ r0]; exact hr.2.trans hkn⟩
        have m2 : τ k ∈ Set.Icc 0 t := ⟨zero_le, by
          rw [← NNReal.coe_le_coe]; linarith [τs]⟩
        have h6 := hd' _ m1 _ m2 (by
          rw [NNReal.dist_eq, Real.coe_toNNReal _ r0, abs_of_nonneg (by linarith [hr.1])]
          linarith [hr.2, τs])
        rw [Real.dist_eq] at h6
        calc |y r.toNNReal - (y (τ k) + (S k - I k))|
            = |(y r.toNNReal - y (τ k)) - (S k - I k)| := by ring_nf
          _ ≤ |y r.toNNReal - y (τ k)| + |S k - I k| := abs_sub _ _
          _ ≤ _ := by linarith
      rw [← τs, add_sub_cancel_left, abs_of_nonneg h0, Real.norm_eq_abs] at h5
      rw [← τs] at h4
      have h7 : |S (k + 1) - I (k + 1)| ≤ |S k - I k| + K * (e + |S k - I k|) * h := by
        rw [h4]; exact (abs_sub _ _).trans (by linarith)
      calc |S (k + 1) - I (k + 1)| + e ≤ (1 + K * h) * (|S k - I k| + e) := by linarith
        _ ≤ (1 + K * h) * ((1 + K * h) ^ k * e) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by ring
  have h1 := err (n + 1) le_rfl
  have h2 : (1 + K * h) ^ (n + 1) ≤ E := by
    have h3 : 1 + K * h ≤ Real.exp (K * h) := by linarith [Real.add_one_le_exp (K * h)]
    calc _ ≤ (Real.exp (K * h)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) h3 _
      _ = _ := by rw [← Real.exp_nat_mul, hE, hh]; congr 1; field_simp
  have h3 : |S (n + 1) - I (n + 1)| < ε := by
    have : (1 + K * h) ^ (n + 1) * e ≤ E * e := mul_le_mul_of_nonneg_right h2 e0.le
    have h4 : E * e = ε / 2 := by rw [he]; field_simp
    linarith
  rw [Real.dist_eq]
  have h4 : μ t + x + S (n + 1) - y t = S (n + 1) - I (n + 1) := by
    rw [hy]; simp only [hI, τn]; ring
  exact (congrArg abs h4).trans_lt h3

set_option maxHeartbeats 1000000 in
theorem up {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {M V : ℝ≥0 → Ω → ℝ} {f g : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (cf : Continuous f) (cg : Continuous g)
    (lf : ∀ a b, |f a - f b| ≤ K * |a - b|) (lg : ∀ a b, |g a - g b| ≤ K * |a - b|)
    (bf : ∀ a, |f a| ≤ K) (bg : ∀ a, |g a| ≤ K) {z : ℝ} (fz : f z = 0) (gz : 0 ≤ g z)
    (hM : Martingale M F P)
    (hN : Martingale (fun t ω => M t ω ^ 2 - ∫ r in (0 : ℝ)..t, (f (V r.toNNReal ω)) ^ 2) F P)
    (hV : ∀ᵐ ω ∂P, Continuous fun t => V t ω)
    (hdef : ∀ t ω, M t ω = V t ω - 0 - ∫ r in (0 : ℝ)..t, g (V r.toNNReal ω)) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → z ≤ V s ω → z ≤ V t ω := by
  -- adapted versions
  let S : ℝ≥0 → ℕ → ℕ → Ω → ℝ := fun t n k ω => Nat.rec (motive := fun _ => ℝ) 0
      (fun k S => S + (t : ℝ) / (n + 1 : ℕ) * g (M (k * (t / (n + 1 : ℕ))) ω + 0 + S)) k
  have Sm : ∀ t n k, k ≤ n + 1 → StronglyMeasurable[F t] (S t n k) := by
    intro t n k
    induction k with
    | zero => intro _; exact stronglyMeasurable_const
    | succ k ih =>
      intro hk
      have h1 := ih (Nat.le_of_succ_le hk)
      have h2 : (k : ℝ≥0) * (t / (n + 1 : ℕ)) ≤ t := by
        have h3 : (0 : ℝ≥0) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
        rw [mul_div_assoc', div_le_iff₀ h3, mul_comm]
        gcongr
        exact Nat.le_of_succ_le hk
      have h3 : StronglyMeasurable[F t] (M (k * (t / (n + 1 : ℕ)))) :=
        (hM.stronglyAdapted _).mono (F.mono h2)
      exact h1.add (stronglyMeasurable_const.mul
        (cg.comp_stronglyMeasurable ((h3.add stronglyMeasurable_const).add h1)))
  let Z : ℝ≥0 → Ω → ℝ := fun t ω =>
    Filter.limsup (fun n : ℕ => M t ω + 0 + S t n (n + 1) ω) Filter.atTop
  have Zm : ∀ t, StronglyMeasurable[F t] (Z t) := fun t => by
    have h1 : ∀ n : ℕ, Measurable[F t] (fun ω => M t ω + 0 + S t n (n + 1) ω) := fun n =>
      (((hM.stronglyAdapted t).add stronglyMeasurable_const).add (Sm t n (n + 1) le_rfl)).measurable
    have h2 : Measurable[F t] (Z t) := Measurable.limsup h1
    exact h2.stronglyMeasurable
  have ZV : ∀ ω, (Continuous fun t => V t ω) → ∀ t, Z t ω = V t ω := fun ω cω t =>
    (euler hK cg lg cω (x := 0) (fun t => hdef t ω) t).limsup_eq
  -- an everywhere continuous version
  set bad : Set Ω := {ω | ¬ Continuous fun t => V t ω} with hbad
  set N := toMeasurable P bad with hNN
  have N0 : P N = 0 := by rw [hNN, measure_toMeasurable]; exact ae_iff.mp hV
  have Nm : MeasurableSet N := measurableSet_toMeasurable _ _
  have Nc : ∀ ω, ω ∉ N → Continuous fun t => V t ω := fun ω hω => by
    by_contra hc; exact hω (subset_toMeasurable P bad hc)
  have Nae : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.mp N0
  classical
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => if ω ∈ N then 0 else V t ω
  have YV : ∀ ω, ω ∉ N → ∀ t, Y t ω = V t ω := fun ω hω t => if_neg hω
  have Yc : ∀ ω, Continuous fun t => Y t ω := fun ω => by
    by_cases hω : ω ∈ N
    · simp only [Y, if_pos hω]; exact continuous_const
    · simp only [Y, if_neg hω]; exact Nc ω hω
  have Ym : ∀ t, Measurable (Y t) := fun t => by
    have : Y t = fun ω => if ω ∈ N then 0 else Z t ω := by
      funext ω
      by_cases hω : ω ∈ N
      · simp only [Y, if_pos hω]
      · simp only [Y, if_neg hω]; exact (ZV ω (Nc ω hω) t).symm
    rw [this]
    exact Measurable.ite Nm measurable_const ((Zm t).mono (F.le t)).measurable
  have ZY : ∀ t, Z t =ᵐ[P] Y t := fun t => by
    filter_upwards [Nae] with ω hω
    rw [YV ω hω, ZV ω (Nc ω hω)]
  have yc : ∀ ω, Continuous fun r : ℝ => Y r.toNNReal ω := fun ω =>
    (Yc ω).comp continuous_real_toNNReal
  have ju : Measurable (Function.uncurry fun (r : ℝ) ω => Y r.toNNReal ω) :=
    measurable_uncurry_of_continuous_of_measurable yc fun r => Ym _
  have ab : ∀ {a : ℝ}, |a| ≤ K → a ^ 2 ≤ K ^ 2 := fun {a} ha => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  -- integrability of time integrals
  have Af : ∀ u v : ℝ≥0, u ≤ v →
      Integrable (fun ω => ∫ r in (u : ℝ)..v, (f (Y r.toNNReal ω)) ^ 2) P := fun u v huv => by
    refine (fub (G := fun r ω => (f (Y r.toNNReal ω)) ^ 2) (c := K ^ 2) ?_ (fun _ _ => sq_nonneg _)
      (by exact_mod_cast huv) fun r _ => ?_).1
    · exact (cf.measurable.comp ju).pow_const 2
    · have hi : Integrable (fun ω => (f (Y r.toNNReal ω)) ^ 2) P :=
        Integrable.of_bound ((cf.measurable.comp (Ym _)).pow_const 2).aestronglyMeasurable (K ^ 2)
          (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact ab (bf _))
      refine ⟨hi, ?_⟩
      calc _ ≤ ∫ ω, K ^ 2 ∂P := integral_mono hi (integrable_const _) fun ω => ab (bf _)
        _ = _ := by simp
  have Ag : ∀ t : ℝ≥0, MemLp (fun ω => ∫ r in (0 : ℝ)..t, g (Y r.toNNReal ω)) 2 P := fun t => by
    have h1 : Integrable (fun ω => ∫ r in (0 : ℝ)..t, (g (Y r.toNNReal ω) + K)) P := by
      refine (fub (G := fun r ω => g (Y r.toNNReal ω) + K) (c := 2 * K) ?_
        (fun r ω => by linarith [(abs_le.mp (bg (Y r.toNNReal ω))).1]) t.2 fun r _ => ?_).1
      · exact (cg.measurable.comp ju).add_const K
      · have hi : Integrable (fun ω => g (Y r.toNNReal ω) + K) P :=
          (Integrable.of_bound (cg.measurable.comp (Ym _)).aestronglyMeasurable K
            (ae_of_all _ fun ω => bg _)).add (integrable_const K)
        refine ⟨hi, ?_⟩
        calc _ ≤ ∫ ω, 2 * K ∂P := integral_mono hi (integrable_const _) fun ω => by
              have := (abs_le.mp (bg (Y r.toNNReal ω))).2
              simp only; linarith
          _ = _ := by simp
    have h2 : (fun ω => ∫ r in (0 : ℝ)..t, g (Y r.toNNReal ω)) =
        fun ω => (∫ r in (0 : ℝ)..t, (g (Y r.toNNReal ω) + K)) - t * K := by
      funext ω
      have ii : IntervalIntegrable (fun r : ℝ => g (Y r.toNNReal ω)) volume 0 t :=
        (cg.comp (yc ω)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add ii (by simp)]
      simp
    refine MemLp.of_bound (by rw [h2]; exact (h1.sub (integrable_const _)).1) (K * |(t : ℝ) - 0|)
      (ae_of_all _ fun ω => ?_)
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => bg _
  have hN' : ∀ t : ℝ≥0, (fun ω => M t ω ^ 2 - ∫ r in (0 : ℝ)..t, (f (V r.toNNReal ω)) ^ 2) =ᵐ[P]
      fun ω => M t ω ^ 2 - ∫ r in (0 : ℝ)..t, (f (Y r.toNNReal ω)) ^ 2 := fun t => by
    filter_upwards [Nae] with ω hω
    simp only [YV ω hω]
  have Af0 : ∀ t : ℝ≥0, Integrable (fun ω => ∫ r in (0 : ℝ)..t, (f (Y r.toNNReal ω)) ^ 2) P :=
    fun t => by simpa using Af 0 t zero_le
  have Msm : ∀ t, AEStronglyMeasurable (M t) P := fun t => (hM.integrable t).1
  have M2 : ∀ t, MemLp (M t) 2 P := fun t => by
    rw [memLp_two_iff_integrable_sq (Msm t)]
    have h1 := ((hN.integrable t).congr (hN' t)).add (Af0 t)
    refine h1.congr (ae_of_all _ fun ω => ?_)
    simp
  have hdY : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Y t ω = M t ω + ∫ r in (0 : ℝ)..t, g (Y r.toNNReal ω) := by
    filter_upwards [Nae] with ω hω t
    simp only [YV ω hω]
    rw [hdef]; ring
  have Y2 : ∀ t, MemLp (Y t) 2 P := fun t => by
    refine (memLp_congr_ae ?_).mpr ((M2 t).add (Ag t))
    filter_upwards [hdY] with ω hω using hω t
  have hinc : ∀ u v : ℝ≥0, u ≤ v → ∀ᵐ ω ∂P, Y v ω - Y u ω =
      M v ω - M u ω + ∫ r in (u : ℝ)..v, g (Y r.toNNReal ω) := fun u v _ => by
    filter_upwards [hdY] with ω hω
    have ii : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ => g (Y r.toNNReal ω)) volume a b :=
      fun a b => (cg.comp (yc ω)).intervalIntegrable _ _
    rw [hω v, hω u, ← intervalIntegral.integral_add_adjacent_intervals (ii 0 u) (ii u v)]
    ring
  have hqv : ∀ u v : ℝ≥0, u ≤ v → ∀ φ : Ω → ℝ, StronglyMeasurable[F u] φ →
      (∀ ω, 0 ≤ φ ω ∧ φ ω ≤ 1) → ∫ ω, φ ω * (M v ω - M u ω) ^ 2 ∂P =
        ∫ ω, φ ω * (∫ r in (u : ℝ)..v, (f (Y r.toNNReal ω)) ^ 2) ∂P := by
    intro u v huv φ φm φ01
    have φm' : AEStronglyMeasurable φ P := (φm.mono (F.le u)).aestronglyMeasurable
    have φb : ∀ᵐ ω ∂P, ‖φ ω‖ ≤ 1 := ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (φ01 ω).1]; exact (φ01 ω).2
    have φM : MemLp (fun ω => φ ω * M u ω) 2 P :=
      (M2 u).mono (φm'.mul (Msm u)) (by
        filter_upwards [φb] with ω hω
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hω)
    have o1 : ∫ ω, φ ω * M u ω * (M v ω - M u ω) ∂P = 0 := orth hM M2 huv (φm.mul (hM.stronglyAdapted u)) φM
    have i1 : Integrable (fun ω => φ ω * M u ω * (M v ω - M u ω)) P :=
      φM.integrable_mul ((M2 v).sub (M2 u))
    have i2' : Integrable (fun ω => φ ω * ((M v ω ^ 2 - ∫ r in (0 : ℝ)..v, (f (V r.toNNReal ω)) ^ 2) -
          (M u ω ^ 2 - ∫ r in (0 : ℝ)..u, (f (V r.toNNReal ω)) ^ 2))) P :=
      ((hN.integrable v).sub (hN.integrable u)).bdd_mul (c := 1) φm' φb
    have o2 : ∫ ω, φ ω * ((M v ω ^ 2 - ∫ r in (0 : ℝ)..v, (f (V r.toNNReal ω)) ^ 2) -
          (M u ω ^ 2 - ∫ r in (0 : ℝ)..u, (f (V r.toNNReal ω)) ^ 2)) ∂P = 0 :=
      orthg hN huv φm i2'
    have i3 : Integrable (fun ω => φ ω * (∫ r in (u : ℝ)..v, (f (Y r.toNNReal ω)) ^ 2)) P :=
      (Af u v huv).bdd_mul (c := 1) φm' φb
    have e : (fun ω => φ ω * (M v ω - M u ω) ^ 2) =ᵐ[P] fun ω =>
        1 * (φ ω * ((M v ω ^ 2 - ∫ r in (0 : ℝ)..v, (f (V r.toNNReal ω)) ^ 2) -
          (M u ω ^ 2 - ∫ r in (0 : ℝ)..u, (f (V r.toNNReal ω)) ^ 2))) +
        (-2) * (φ ω * M u ω * (M v ω - M u ω)) +
        1 * (φ ω * (∫ r in (u : ℝ)..v, (f (Y r.toNNReal ω)) ^ 2)) + 0 * 0 + 0 := by
      filter_upwards [Nae] with ω hω
      have ii : ∀ a b : ℝ, IntervalIntegrable (fun r : ℝ => (f (Y r.toNNReal ω)) ^ 2) volume a b :=
        fun a b => ((cf.comp (yc ω)).pow 2).intervalIntegrable _ _
      simp only [← YV ω hω]
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 u) (ii u v)]
      ring
    refine (integral_congr_ae e).trans
      ((int5 (P := P) i2' i1 i3 (integrable_zero Ω ℝ P) 1 (-2) 1 0 0).2.trans ?_)
    rw [o1]
    rw [o2]; simp
  have Zi : ∀ t, Integrable (fun ω => (min (Z t ω - z) 0) ^ 2) P := fun t => by
    have Z2 : MemLp (fun ω => Z t ω - z) 2 P :=
      ((memLp_congr_ae (ZY t)).mpr (Y2 t)).sub (memLp_const z)
    exact (Z2.mono (Z2.1.inf aestronglyMeasurable_const) (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      change |min (Z t ω - z) 0| ≤ _
      rcases le_total (Z t ω - z) 0 with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h]; simp)).integrable_sq
  have hC : 0 ≤ 3 * K + 6 * K ^ 2 + (K + 4 * K ^ 2) * (4 * K ^ 2) := by positivity
  have fin := absorb hC Yc Zm ZY Zi fun s t hst b bm b01 =>
    iter hC Yc Zm ZY Zi (fun u v huv hv η hη b bm b01 =>
      step hM M2 Y2 Yc Ym Zm ZY hK cf cg lf lg bf bg fz gz hinc hqv huv hv hη bm b01) hst bm b01
  filter_upwards [fin, Nae] with ω h1 h2 s t hst hz
  rw [← YV ω h2] at hz ⊢
  exact h1 s t hst hz

theorem gate :
  ∀ {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Time → Ω → ℝ) (hW : ∀ t, StronglyMeasurable (W t)),
    IsBrownianReal W P →
      ∀ (f g : ℝ → ℝ),
        (∃ K : NNReal, LipschitzWith K f ∧ LipschitzWith K g ∧
          ∀ y, |f y| ≤ K ∧ |g y| ≤ K) →
        ∀ Y : Time → Ω → ℝ,
          SolvesItô P (Filtration.natural W hW) W Y (fun t ω => f (Y t ω))
            (fun t ω => g (Y t ω)) 0 →
          ∀ z : ℝ, f z = 0 →
            (0 ≤ g z → ∀ᵐ ω ∂P, ∀ s t : Time, s ≤ t → z ≤ Y s ω → z ≤ Y t ω) ∧
            (g z ≤ 0 → ∀ᵐ ω ∂P, ∀ s t : Time, s ≤ t → Y s ω ≤ z → Y t ω ≤ z) := by
  intro Ω mΩ P _ W hW _ f g hLip Y hY z fz
  obtain ⟨K, Lf, Lg, hb⟩ := hLip
  have lf : ∀ a b, |f a - f b| ≤ (K : ℝ) * |a - b| := fun a b => by
    simpa [Real.dist_eq] using Lf.dist_le_mul a b
  have lg : ∀ a b, |g a - g b| ≤ (K : ℝ) * |a - b| := fun a b => by
    simpa [Real.dist_eq] using Lg.dist_le_mul a b
  obtain ⟨h1, h2, h3, -⟩ := hY
  have hc : ∀ᵐ ω ∂P, Continuous fun t => Y t ω := h1.mono fun ω h => h.2
  refine ⟨fun gz => ?_, fun gz => ?_⟩
  · exact up K.2 Lf.continuous Lg.continuous lf lg (fun a => (hb a).1) (fun a => (hb a).2) fz gz
      h2 h3 hc fun t ω => rfl
  · have h2' : Martingale (fun t ω => -(Y t ω - 0 - integrateTime (fun t ω => g (Y t ω)) t ω))
        (Filtration.natural W hW) P := h2.neg
    have h3' : Martingale (fun t ω => (-(Y t ω - 0 - integrateTime (fun t ω => g (Y t ω)) t ω)) ^ 2 -
        ∫ r in (0 : ℝ)..t, (f (- -(Y r.toNNReal ω))) ^ 2) (Filtration.natural W hW) P := by
      simp only [neg_sq, neg_neg]; exact h3
    have := up (V := fun t ω => -(Y t ω)) (f := fun y => f (-y)) (g := fun y => -g (-y)) (z := -z)
      K.2 (Lf.continuous.comp continuous_neg) (Lg.continuous.comp continuous_neg).neg
      (fun a b => by
        refine (lf _ _).trans (le_of_eq ?_)
        rw [← abs_neg (a - b)]; congr 2; ring)
      (fun a b => by
        rw [show -g (-a) - -g (-b) = g (-b) - g (-a) by ring]
        refine (lg _ _).trans (le_of_eq ?_)
        congr 2; ring)
      (fun a => (hb _).1) (fun a => by rw [abs_neg]; exact (hb _).2) (by rw [neg_neg]; exact fz)
      (by rw [neg_neg]; linarith) h2' h3' (hc.mono fun ω h => h.neg) (fun t ω => by
        simp only [neg_neg, intervalIntegral.integral_neg, integrateTime]; ring)
    filter_upwards [this] with ω hω s t hst hs
    have := hω s t hst (by linarith)
    linarith


end Gt


section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {W M X Y : ℝ≥0 → Ω → ℝ} {f g p : ℝ → ℝ} {K : ℝ}

omit [IsProbabilityMeasure P] in
theorem Dt.gi (D : Dt P F W M X Y f g p K) (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun r : ℝ => g (Y r.toNNReal ω)) volume a b := by
  have cg : Continuous g := by
    have : LipschitzWith K.toNNReal g := LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.coe_toNNReal _ (zero_le_one.trans D.K1), Real.dist_eq, Real.dist_eq]; exact D.lg a b
    exact this.continuous
  exact (cg.comp ((D.cY ω).comp continuous_real_toNNReal)).intervalIntegrable _ _

omit [IsProbabilityMeasure P] in
theorem Dt.dY (D : Dt P F W M X Y f g p K) (ω : Ω) (u v : ℝ≥0) :
    Y v ω - Y u ω = (M v ω - M u ω) + ∫ r in (u : ℝ)..v, g (Y r.toNNReal ω) := by
  rw [D.hM v ω, D.hM u ω, ← intervalIntegral.integral_interval_sub_left (D.gi ω 0 v) (D.gi ω 0 u)]
  ring

/-- Weighted mean square of an increment. -/
theorem Dt.inc (D : Dt P F W M X Y f g p K) {u v : ℝ≥0} (huv : u ≤ v) (h1 : (v : ℝ) - u ≤ 1)
    {w : Ω → ℝ} (hw : AEStronglyMeasurable[F u] w P) (w01 : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1) :
    Integrable (fun ω => w ω * (Y v ω - Y u ω) ^ 2) P ∧
    ∫ ω, w ω * (Y v ω - Y u ω) ^ 2 ∂P ≤ 4 * K ^ 2 * ((v : ℝ) - u) * ∫ ω, w ω ∂P := by
  have K1 := D.K1
  have K0 : 0 ≤ K := by linarith
  have wm := aef hw
  have wb : ∀ ω, |w ω| ≤ 1 := fun ω => by rw [abs_of_nonneg (w01 ω).1]; exact (w01 ω).2
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  have d0 : 0 ≤ (v : ℝ) - u := by linarith
  have DM : MemLp (fun ω => M v ω - M u ω) 2 P := (D.dM.N2 v).sub (D.dM.N2 u)
  have wi : Integrable w P := Integrable.of_bound wm 1 (Filter.Eventually.of_forall wb)
  have i1 : Integrable (fun ω => w ω * (M v ω - M u ω) ^ 2) P := bmul wm wb DM.integrable_sq
  have hj := ju D.cY D.Ym
  have ab : ∀ {a : ℝ}, |a| ≤ K → |a ^ 2| ≤ K ^ 2 := fun {a} ha => by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have m1 : Measurable fun ω => ∫ r in (u : ℝ)..v, (f (Y r.toNNReal ω)) ^ 2 :=
    tiM (G := fun r ω => (f (Y r.toNNReal ω)) ^ 2) ((D.dM.cm.comp hj).pow_const 2) _ _
  have b1 : ∀ ω, |∫ r in (u : ℝ)..v, (f (Y r.toNNReal ω)) ^ 2| ≤ K ^ 2 * ((v : ℝ) - u) := fun ω =>
    tib huv' fun r => ab (D.bf _)
  have q1 : ∫ ω, w ω * (M v ω - M u ω) ^ 2 ∂P ≤ K ^ 2 * ((v : ℝ) - u) * ∫ ω, w ω ∂P := by
    rw [D.dM.qN u v huv w hw wb, ← integral_const_mul]
    refine integral_mono (bmul wm wb (ibd m1 b1)) (wi.const_mul _) fun ω => ?_
    beta_reduce
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (b1 ω)) (w01 ω).1
  have pt : ∀ ω, w ω * (Y v ω - Y u ω) ^ 2 ≤
      2 * (w ω * (M v ω - M u ω) ^ 2) + 2 * K ^ 2 * ((v : ℝ) - u) * w ω := fun ω => by
    rw [D.dY ω u v]
    set a := M v ω - M u ω
    set b := ∫ r in (u : ℝ)..v, g (Y r.toNNReal ω)
    have hb : |b| ≤ K * ((v : ℝ) - u) := tib huv' fun r => D.bg _
    have hb2 : b ^ 2 ≤ K ^ 2 * ((v : ℝ) - u) := by
      rw [← sq_abs]
      calc |b| ^ 2 ≤ (K * ((v : ℝ) - u)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
        _ = K ^ 2 * ((v : ℝ) - u) * ((v : ℝ) - u) := by ring
        _ ≤ K ^ 2 * ((v : ℝ) - u) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := mul_one _
    have h3 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * (K ^ 2 * ((v : ℝ) - u)) := by nlinarith [sq_nonneg (a - b)]
    have := mul_le_mul_of_nonneg_left h3 (w01 ω).1
    linarith
  have i2 : Integrable (fun ω => 2 * (w ω * (M v ω - M u ω) ^ 2) + 2 * K ^ 2 * ((v : ℝ) - u) * w ω) P :=
    (i1.const_mul 2).add (wi.const_mul _)
  have i3 : Integrable (fun ω => w ω * (Y v ω - Y u ω) ^ 2) P := by
    refine i2.mono' (wm.mul (((D.Ym v).sub (D.Ym u)).pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (w01 ω).1 (sq_nonneg _))]
    exact pt ω
  refine ⟨i3, (integral_mono i3 i2 pt).trans ?_⟩
  rw [integral_add (i1.const_mul 2) (wi.const_mul _), integral_const_mul, integral_const_mul]
  linarith

/-- A Lipschitz function of the auxiliary state is almost frozen over one step. -/
theorem Dt.fz (D : Dt P F W M X Y f g p K) {ψ : ℝ → ℝ} {L : ℝ} (L0 : 0 ≤ L)
    (lψ : ∀ a b, |ψ a - ψ b| ≤ L * |a - b|) {u v : ℝ≥0} (huv : u ≤ v) (h1 : (v : ℝ) - u ≤ 1)
    {w : Ω → ℝ} (hw : AEStronglyMeasurable[F u] w P) (wm : Measurable w)
    (w01 : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1) :
    Integrable (fun ω => w ω * ∫ r in (u : ℝ)..v, (ψ (Y r.toNNReal ω) - ψ (Y u ω)) ^ 2) P ∧
    ∫ ω, w ω * (∫ r in (u : ℝ)..v, (ψ (Y r.toNNReal ω) - ψ (Y u ω)) ^ 2) ∂P ≤
      L ^ 2 * (4 * K ^ 2 * ((v : ℝ) - u) * ∫ ω, w ω ∂P) * ((v : ℝ) - u) := by
  have cψ : Continuous ψ := by
    have : LipschitzWith L.toNNReal ψ := LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.coe_toNNReal _ L0, Real.dist_eq, Real.dist_eq]; exact lψ a b
    exact this.continuous
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  have hj := ju D.cY D.Ym
  have w0 : 0 ≤ ∫ ω, w ω ∂P := integral_nonneg fun ω => (w01 ω).1
  have hG : Measurable (Function.uncurry fun (r : ℝ) ω => w ω * (ψ (Y r.toNNReal ω) - ψ (Y u ω)) ^ 2) :=
    (wm.comp measurable_snd).mul (((cψ.measurable.comp hj).sub
      (cψ.measurable.comp ((D.Ym u).comp measurable_snd))).pow_const 2)
  have key := fub (P := P) hG (fun r ω => mul_nonneg (w01 ω).1 (sq_nonneg _)) (u := u) (v := v)
    (c := L ^ 2 * (4 * K ^ 2 * ((v : ℝ) - u) * ∫ ω, w ω ∂P)) huv' (fun r hr => by
      have r0 : 0 ≤ r := u.2.trans hr.1.le
      have e : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r r0
      have hur : u ≤ r.toNNReal := by rw [← NNReal.coe_le_coe, e]; exact hr.1.le
      obtain ⟨a, b⟩ := D.inc hur (by rw [e]; linarith [hr.2]) hw w01
      have pt : ∀ ω, w ω * (ψ (Y r.toNNReal ω) - ψ (Y u ω)) ^ 2 ≤
          L ^ 2 * (w ω * (Y r.toNNReal ω - Y u ω) ^ 2) := fun ω => by
        have h3 : (ψ (Y r.toNNReal ω) - ψ (Y u ω)) ^ 2 ≤ L ^ 2 * (Y r.toNNReal ω - Y u ω) ^ 2 := by
          rw [← sq_abs, ← sq_abs (Y r.toNNReal ω - Y u ω), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (lψ _ _) 2
        have := mul_le_mul_of_nonneg_left h3 (w01 ω).1
        linarith
      have i : Integrable (fun ω => w ω * (ψ (Y r.toNNReal ω) - ψ (Y u ω)) ^ 2) P := by
        refine (a.const_mul (L ^ 2)).mono' (wm.mul (((cψ.measurable.comp (D.Ym _)).sub
          (cψ.measurable.comp (D.Ym u))).pow_const 2)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (w01 ω).1 (sq_nonneg _))]
        exact pt ω
      refine ⟨i, (integral_mono i (a.const_mul _) pt).trans ?_⟩
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left (b.trans ?_) (sq_nonneg _)
      rw [e]
      have : r - u ≤ (v : ℝ) - u := by linarith [hr.2]
      have k2 : 0 ≤ 4 * K ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this k2) w0)
  simpa only [intervalIntegral.integral_const_mul] using key

/-- If the auxiliary state is constant on an interval, the martingale part moves as a multiple of
the driver there. -/
theorem Dt.rep (D : Dt P F W M X Y f g p K) {u v : ℝ≥0} (huv : u ≤ v) :
    ∀ᵐ ω ∂P, (∀ r, u ≤ r → r ≤ v → Y r ω = Y u ω) →
      M v ω - M u ω = f (Y u ω) * (W v ω - W u ω) := by
  have K1 := D.K1
  have K0 : 0 < K := by linarith
  have cf : Continuous f := by
    have : LipschitzWith K.toNNReal f := LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.coe_toNNReal _ K0.le, Real.dist_eq, Real.dist_eq]; exact D.lf a b
    exact this.continuous
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  set T : ℝ := (v : ℝ) - u with hT
  have T0 : 0 ≤ T := by linarith
  let h : ℕ → ℝ≥0 := fun n => (v - u) / (n + 1 : ℕ)
  have hn : ∀ n, u + (n + 1 : ℕ) * h n = v := fun n => by
    have : ((n + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
    simp only [h]
    rw [mul_div_cancel₀ _ this, add_tsub_cancel_of_le huv]
  have hr : ∀ n, ((h n : ℝ≥0) : ℝ) = T / (n + 1 : ℕ) := fun n => by
    simp only [h, NNReal.coe_div, NNReal.coe_sub huv]; rfl
  let φ : ℕ → ℕ → Ω → ℝ := fun n j ω => f (Y (u + j * h n) ω)
  let R : ℕ → Ω → ℝ := fun n ω => M v ω - M u ω - rs W u (h n) (φ n) (n + 1) ω
  have key : ∀ n, T ≤ (n + 1 : ℕ) → MemLp (R n) 2 P ∧
      ∫ ω, R n ω ^ 2 ∂P ≤ 4 * K ^ 4 * T ^ 2 / (n + 1 : ℕ) := by
    intro n hTn
    have n0 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    obtain ⟨-, s2, s3⟩ := sum D.dW D.dM K0 D.cY D.Ym u (h n) (w := fun _ => 1)
      aestronglyMeasurable_const (fun _ => by simp) (φ := φ n)
      (fun j => cf.comp_aestronglyMeasurable (D.aY _)) (fun j ω => D.bf _) (n + 1)
    rw [hn n] at s2 s3
    refine ⟨s2, ?_⟩
    simp only [one_mul] at s3
    change ∫ ω, (M v ω - M u ω - rs W u (h n) (φ n) (n + 1) ω) ^ 2 ∂P ≤ _
    rw [s3]
    have each : ∀ j ∈ Finset.range (n + 1), (∫ ω, (∫ r in ((u + j * h n : ℝ≥0) : ℝ)..((u + (j + 1 : ℕ) * h n : ℝ≥0) : ℝ),
        (f (Y r.toNNReal ω) - φ n j ω) ^ 2) ∂P) ≤ 4 * K ^ 4 * (h n : ℝ) ^ 2 := by
      intro j _
      have d : ((u + (j + 1 : ℕ) * h n : ℝ≥0) : ℝ) - ((u + j * h n : ℝ≥0) : ℝ) = h n := by
        push_cast; ring
      have := (D.fz (ψ := f) (L := K) K0.le D.lf (gm u (h n) (Nat.le_succ j)) (by
        rw [d, hr, div_le_one n0]; exact hTn) (w := fun _ => 1) aestronglyMeasurable_const
        measurable_const (fun _ => ⟨zero_le_one, le_rfl⟩)).2
      rw [d] at this
      simp only [one_mul, integral_const, probReal_univ, smul_eq_mul, mul_one] at this
      refine this.trans (le_of_eq ?_)
      ring
    refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hr]
    field_simp
  have tel : ∀ n ω, (∀ r, u ≤ r → r ≤ v → Y r ω = Y u ω) →
      R n ω = M v ω - M u ω - f (Y u ω) * (W v ω - W u ω) := fun n ω hω => by
    simp only [R, rs]
    congr 1
    have : ∀ j ∈ Finset.range (n + 1), φ n j ω * (W (u + (j + 1 : ℕ) * h n) ω - W (u + j * h n) ω) =
        f (Y u ω) * (W (u + (j + 1 : ℕ) * h n) ω - W (u + j * h n) ω) := fun j hj => by
      simp only [φ]
      rw [hω _ le_self_add ((gm u (h n) (Finset.mem_range.mp hj).le).trans (hn n).le)]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum,
      Finset.sum_range_sub (fun j : ℕ => W (u + j * h n) ω), hn n]
    simp
  have null : ∀ e : ℝ, 0 < e → P {ω | (∀ r, u ≤ r → r ≤ v → Y r ω = Y u ω) ∧
      e ≤ (M v ω - M u ω - f (Y u ω) * (W v ω - W u ω)) ^ 2} = 0 := by
    intro e he
    have b : ∀ n : ℕ, T ≤ (n + 1 : ℕ) → P.real {ω | (∀ r, u ≤ r → r ≤ v → Y r ω = Y u ω) ∧
      e ≤ (M v ω - M u ω - f (Y u ω) * (W v ω - W u ω)) ^ 2} ≤ 4 * K ^ 4 * T ^ 2 / (n + 1 : ℕ) / e := by
      intro n hTn
      obtain ⟨a1, a2⟩ := key n hTn
      have := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := fun ω => R n ω ^ 2)
        (Filter.Eventually.of_forall fun ω => sq_nonneg _) a1.integrable_sq e
      rw [le_div_iff₀ he, mul_comm]
      refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) he.le) (this.trans a2)
      rintro ω ⟨h1, h2⟩
      change e ≤ R n ω ^ 2
      rw [tel n ω h1]; exact h2
    have lim : Filter.Tendsto (fun n : ℕ => 4 * K ^ 4 * T ^ 2 / (n + 1 : ℕ) / e) Filter.atTop (𝓝 0) := by
      have h1 := (tendsto_const_div_atTop_nhds_zero_nat (4 * K ^ 4 * T ^ 2)).comp
        (Filter.tendsto_add_atTop_nat 1)
      have h2 := h1.div_const e
      rw [zero_div] at h2
      exact h2
    obtain ⟨n0, hn0⟩ := exists_nat_ge T
    have h0 := ge_of_tendsto lim (Filter.eventually_atTop.mpr ⟨n0, fun n hn => b n (by
      refine hn0.trans ?_; exact_mod_cast hn.trans (Nat.le_succ n))⟩)
    exact (measureReal_eq_zero_iff).mp (le_antisymm h0 measureReal_nonneg)
  have all : ∀ᵐ ω ∂P, ∀ k : ℕ, ¬ ((∀ r, u ≤ r → r ≤ v → Y r ω = Y u ω) ∧
      1 / ((k : ℝ) + 1) ≤ (M v ω - M u ω - f (Y u ω) * (W v ω - W u ω)) ^ 2) :=
    ae_all_iff.mpr fun k => by
      rw [ae_iff]; simp only [not_not]; exact null _ (by positivity)
  filter_upwards [all] with ω hω hc
  by_contra hne
  have pos : 0 < (M v ω - M u ω - f (Y u ω) * (W v ω - W u ω)) ^ 2 := by
    have : M v ω - M u ω - f (Y u ω) * (W v ω - W u ω) ≠ 0 := sub_ne_zero.mpr hne
    positivity
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt pos
  exact hω k ⟨hc, hk.le⟩

end


namespace B
section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}

theorem BM.tubeA (h : BM P F X) (q : ℝ≥0) {A0 : Set Ω} (mA0 : MeasurableSet[F q] A0)
    {ψ : ℝ≥0 → ℝ} {K B l : ℝ}
    (hB : 0 < B) (hψ0 : |ψ 0| ≤ B) (hψ : ∀ u v, u ≤ v → v ≤ 1 → |ψ v - ψ u| ≤ K * (v - u : ℝ))
    {H : ℝ≥0} {N : ℕ} (hN : N * H = 1) (hK : 0 ≤ K) (hl : 0 < l) (hld : l ^ 2 * H = 1)
    (c1 : l * (K * H) ≤ 1 / 16) (c2 : K * H ≤ B / 2) (c3 : 256 * (H : ℝ) ≤ (B / 2) ^ 2) :
    ∀ k ≤ N, ∃ A ⊆ A0, MeasurableSet[F (q + k * H)] A ∧ (1 / 256 : ℝ) ^ k * P.real A0 ≤ P.real A ∧
      ∀ ω ∈ A, Continuous (fun t => X t ω) →
        |X (q + k * H) ω - X q ω - ψ (k * H)| ≤ B ∧
        ∀ u ≤ k * H, |X (q + u) ω - X q ω - ψ u| ≤ 2 * B := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨A0, subset_rfl, F.mono le_self_add _ mA0, by simp, fun ω _ _ => ?_⟩
    have e : |X (q + 0) ω - X q ω - ψ 0| ≤ B := by
      rw [add_zero, sub_self, zero_sub, abs_neg]; exact hψ0
    refine ⟨by simpa using e, fun u hu => ?_⟩
    have : u = 0 := by simpa using hu
    rw [this]; linarith
  | succ k ih =>
    intro hk
    obtain ⟨A, sA, mA, pA, tA⟩ := ih (by omega)
    set s : ℝ≥0 := k * H with hs
    have es : ((k + 1 : ℕ) : ℝ≥0) * H = s + H := by rw [hs]; push_cast; ring
    have s1 : s + H ≤ 1 := by rw [← es, ← hN]; gcongr
    rw [es, ← add_assoc]
    have mL : MeasurableSet[F (q + s)] {ω | X (q + s) ω - X q ω ≤ ψ s} :=
      measurableSet_le ((h.sm (q + s)).measurable.sub (h.sm' le_self_add).measurable) measurable_const
    obtain ⟨U, u1, u2, u3, u4⟩ := h.stepup (q + s) H (mA.inter mL) hl hld (half_pos hB) c3
    obtain ⟨D, d1, d2, d3, d4⟩ := h.stepdown (q + s) H (mA.diff mL) hl hld (half_pos hB) c3
    have dis : Disjoint U D := by
      rw [Set.disjoint_left]
      intro ω a b
      exact (d1 b).2 (u1 a).2
    refine ⟨U ∪ D, Set.union_subset (fun ω a => sA (u1 a).1) (fun ω a => sA (d1 a).1), u2.union d2, ?_, ?_⟩
    · rw [measureReal_union dis (F.le _ _ d2)]
      have := measureReal_inter_add_sdiff (μ := P) (s := A) (F.le _ _ mL)
      rw [pow_succ]
      linarith
    · intro ω hω cω
      have hA : ω ∈ A := by
        rcases hω with a | a
        · exact (u1 a).1
        · exact (d1 a).1
      obtain ⟨t1, t2⟩ := tA ω hA cω
      have t1' := abs_le.mp t1
      have osc : ∀ u, s ≤ u → u ≤ s + H → |ψ u - ψ s| ≤ K * H := fun u hu hu' => by
        refine (hψ s u hu (hu'.trans s1)).trans (mul_le_mul_of_nonneg_left ?_ hK)
        have : (u : ℝ) ≤ s + H := by exact_mod_cast hu'
        linarith
      have move : (∀ u, q + s ≤ u → u ≤ q + s + H → |X u ω - X (q + s) ω| ≤ B / 2) →
          ∀ u ≤ s + H, |X (q + u) ω - X q ω - ψ u| ≤ 2 * B := by
        intro hm u hu
        rcases le_total u s with hus | hus
        · exact t2 u hus
        · have a := abs_le.mp (hm (q + u) (by gcongr) (by rw [add_assoc]; gcongr))
          have b := abs_le.mp (osc u hus hu)
          exact abs_le.mpr ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
      have o := abs_le.mp (osc (s + H) le_self_add le_rfl)
      rcases hω with a | a
      · obtain ⟨q1, q2⟩ := u4 ω a cω
        have hle : X (q + s) ω - X q ω ≤ ψ s := (u1 a).2
        have q3 := abs_le.mp (q2 (q + s + H) le_self_add le_rfl)
        have q4 : K * H ≤ X (q + s + H) ω - X (q + s) ω := le_of_mul_le_mul_left (c1.trans q1) hl
        exact ⟨abs_le.mpr ⟨by linarith [o.2, t1'.1], by linarith [q3.2, o.1]⟩, move q2⟩
      · obtain ⟨q1, q2⟩ := d4 ω a cω
        have hle : ψ s < X (q + s) ω - X q ω := not_le.mp (d1 a).2
        have q3 := abs_le.mp (q2 (q + s + H) le_self_add le_rfl)
        have q4 : K * H ≤ -(X (q + s + H) ω - X (q + s) ω) := by
          refine le_of_mul_le_mul_left (c1.trans ?_) hl
          linarith
        exact ⟨abs_le.mpr ⟨by linarith [q3.1, o.2], by linarith [o.1, t1'.2]⟩, move q2⟩

end

/-- Uniform lower bound for tubes around Lipschitz paths, from any past event. -/
theorem tubeC {K B : ℝ} (hK : 0 ≤ K) (hB : 0 < B) : ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ}, BM P F X → ∀ (q : ℝ≥0) {A0 : Set Ω},
      MeasurableSet[F q] A0 → ∀ ψ : ℝ≥0 → ℝ, ψ 0 = 0 →
      (∀ u v, u ≤ v → v ≤ 1 → |ψ v - ψ u| ≤ K * (v - u : ℝ)) →
      ∃ A ⊆ A0, MeasurableSet A ∧ c * P.real A0 ≤ P.real A ∧
        ∀ ω ∈ A, Continuous (fun t => X t ω) → ∀ u ≤ 1, |X (q + u) ω - X q ω - ψ u| ≤ 2 * B := by
  obtain ⟨N, hN⟩ := exists_nat_ge (1 + (16 * K) ^ 2 + 2 * K / B + 256 / (B / 2) ^ 2)
  have a1 : 0 ≤ (16 * K) ^ 2 := sq_nonneg _
  have a2 : 0 ≤ 2 * K / B := by positivity
  have a3 : 0 ≤ 256 / (B / 2) ^ 2 := by positivity
  have N1 : (1 : ℝ) ≤ N := by linarith
  have N0 : (0 : ℝ) < N := by linarith
  have N0' : (N : ℝ≥0) ≠ 0 := by exact_mod_cast N0.ne'
  have Hc : (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 / N := by push_cast; rw [one_div]
  have sq := Real.sq_sqrt N0.le
  have sp : 0 < Real.sqrt N := Real.sqrt_pos.mpr N0
  refine ⟨(1 / 256 : ℝ) ^ N, by positivity, fun {Ω m P _ F X} hb q A0 mA0 ψ ψ0 hL => ?_⟩
  obtain ⟨A, sA, mA, pA, tA⟩ := hb.tubeA q mA0 (ψ := ψ) (K := K) (B := B) (l := Real.sqrt N)
    (H := (N : ℝ≥0)⁻¹) (N := N) hB (by rw [ψ0, abs_zero]; exact hB.le) hL
    (mul_inv_cancel₀ N0') hK sp (by rw [Hc, sq]; field_simp)
    (by
      have : 16 * K ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith)
      rw [Hc, show Real.sqrt N * (K * (1 / N)) = Real.sqrt N * K / N by ring, div_le_iff₀ N0]
      nlinarith)
    (by
      have : 2 * K / B ≤ N := by linarith
      rw [div_le_iff₀ hB] at this
      rw [Hc, mul_one_div, div_le_iff₀ N0]; linarith)
    (by
      have : 256 / (B / 2) ^ 2 ≤ N := by linarith
      rw [div_le_iff₀ (by positivity)] at this
      rw [Hc, mul_one_div, div_le_iff₀ N0]; linarith) N le_rfl
  rw [mul_inv_cancel₀ N0'] at tA
  exact ⟨A, sA, F.le _ _ mA, pA, fun ω hω cω => (tA ω hω cω).2⟩

end B


section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m}

omit [IsProbabilityMeasure P] in
theorem Ae.nm {t : ℝ≥0} {S : Ω → Prop} (h : Ae P F t S) : NullMeasurableSet {ω | S ω} P := by
  obtain ⟨S', h1, h2⟩ := h
  refine (F.le t _ h1).nullMeasurableSet.congr ?_
  filter_upwards [h2] with ω hω
  exact propext hω.symm

omit [IsProbabilityMeasure P] in
theorem Ae.pre {t : ℝ≥0} {φ : Ω → ℝ} (h : AEStronglyMeasurable[F t] φ P) {s : Set ℝ}
    (hs : MeasurableSet s) : Ae P F t fun ω => φ ω ∈ s := by
  obtain ⟨φ', h1, h2⟩ := h
  refine ⟨φ' ⁻¹' s, h1.measurable hs, ?_⟩
  filter_upwards [h2] with ω hω
  rw [hω]; rfl

omit [IsProbabilityMeasure P] in
theorem Ae.ands {t : ℝ≥0} {S : ℕ → Ω → Prop} {q : ℕ → Prop} (h : ∀ n, Ae P F t (S n)) :
    Ae P F t fun ω => ∃ n, q n ∧ S n ω :=
  Ae.ex fun n => (Ae.const (q n)).and (h n)

/-- An event that is known at a random time. -/
def Ad (P : Measure Ω) (F : Filtration ℝ≥0 m) (S : Ω → ℝ≥0) (A : Ω → Prop) : Prop :=
  ∀ t, Ae P F t fun ω => A ω ∧ S ω ≤ t

omit [IsProbabilityMeasure P] in
theorem Ad.nm {S : Ω → ℝ≥0} {A : Ω → Prop} (h : Ad P F S A) : NullMeasurableSet {ω | A ω} P := by
  have e : {ω | A ω} = ⋃ N : ℕ, {ω | A ω ∧ S ω ≤ N} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    refine ⟨fun h => ?_, fun ⟨_, h⟩ => h.1⟩
    obtain ⟨N, hN⟩ := exists_nat_ge (S ω)
    exact ⟨N, h, hN⟩
  rw [e]
  exact NullMeasurableSet.iUnion fun N => (h N).nm

theorem before {S S' : Ω → ℝ≥0} {A A' : Ω → Prop} {t : ℝ≥0} {ω : Ω} (h : A ω) (h' : A' ω)
    (ht : S' ω ≤ t) : (∃ k, (A ω ∧ S ω ≤ dt t k) ∧ ¬ (A' ω ∧ S' ω ≤ dt t k)) ↔ S ω < S' ω := by
  constructor
  · rintro ⟨k, ⟨-, a⟩, b⟩
    exact a.trans_lt (not_le.mp fun c => b ⟨h', c⟩)
  · intro hlt
    obtain ⟨k, a, b⟩ := dt_ex (hlt.le.trans ht) isOpen_Iio hlt
    exact ⟨k, ⟨h, b⟩, fun c => absurd c.2 (not_le.mpr a)⟩

/-- A lower bound for a gain that holds after each of finitely many random times holds for the
union of the events. -/
theorem first {n : ℕ} {S : ℕ → Ω → ℝ≥0} {A : ℕ → Ω → Prop} (hA : ∀ i, Ad P F (S i) (A i))
    {G : Ω → ENNReal} {c : ENNReal}
    (h : ∀ i, ∀ A' : Ω → Prop, (∀ ω, A' ω → A i ω) → Ad P F (S i) A' →
      c * P {ω | A' ω} ≤ ∫⁻ ω in {ω | A' ω}, G ω ∂P) :
    c * P {ω | ∃ i < n, A i ω} ≤ ∫⁻ ω, G ω ∂P := by
  let A' : ℕ → Ω → Prop := fun i ω => A i ω ∧
    ¬ ∃ j, j < n ∧ A j ω ∧ (S j ω < S i ω ∨ (S j ω = S i ω ∧ j < i))
  have ad : ∀ i, Ad P F (S i) (A' i) := by
    intro i t
    have L : ∀ i j, Ae P F t fun ω => ∃ k, (A j ω ∧ S j ω ≤ dt t k) ∧ ¬ (A i ω ∧ S i ω ≤ dt t k) :=
      fun i j => Ae.ex fun k => ((hA j _).mono (dt_le t k)).and ((hA i _).mono (dt_le t k)).not
    have key := (hA i t).and (Ae.ands (q := fun j => j < n) fun j =>
      (L i j).or ((Ae.const (j < i)).and ((hA j t).and ((L i j).not.and (L j i).not)))).not
    refine key.congr fun ω => ?_
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      refine ⟨⟨a, ?_⟩, b⟩
      rintro ⟨j, h1, h2, h3⟩
      refine c ⟨j, h1, ?_⟩
      rcases h3 with h3 | ⟨h3, h4⟩
      · exact Or.inl ((before h2 a b).mpr h3)
      · refine Or.inr ⟨h4, ⟨h2, h3.le.trans b⟩, ?_, ?_⟩
        · rw [before h2 a b]; exact h3.not_lt
        · rw [before a h2 (h3.le.trans b)]; exact h3.symm.not_lt
    · rintro ⟨⟨a, c⟩, b⟩
      refine ⟨⟨a, b⟩, ?_⟩
      rintro ⟨j, h1, h2⟩
      rcases h2 with h2 | ⟨h2, h3, h4, h5⟩
      · obtain ⟨k, h3, h4⟩ := h2
        exact c ⟨j, h1, h3.1, Or.inl ((before h3.1 a b).mp ⟨k, h3, h4⟩)⟩
      · rw [before h3.1 a b] at h4
        rw [before a h3.1 h3.2] at h5
        exact c ⟨j, h1, h3.1, Or.inr ⟨le_antisymm (not_lt.mp h5) (not_lt.mp h4), h2⟩⟩
  have cov : {ω | ∃ i < n, A i ω} ⊆ ⋃ i ∈ Finset.range n, {ω | A' i ω} := by
    rintro ω ⟨i, h1, h2⟩
    classical
    let s : Finset ℕ := (Finset.range n).filter fun i => A i ω
    have hs : s.Nonempty := ⟨i, by simp [s, h1, h2]⟩
    obtain ⟨k, hk, hmin⟩ := s.exists_min_image (fun i => toLex (S i ω, i)) hs
    have hk' : k < n ∧ A k ω := by simpa [s] using hk
    refine Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk'.1, hk'.2, ?_⟩
    rintro ⟨j, h3, h4, h5⟩
    have := hmin j (by simp [s, h3, h4])
    rw [Prod.Lex.toLex_le_toLex] at this
    simp only at this
    rcases h5 with h5 | ⟨h5, h6⟩
    · rcases this with t | t
      · exact absurd t h5.not_gt
      · exact absurd t.1 h5.ne'
    · rcases this with t | t
      · exact absurd h5 t.ne'
      · exact absurd t.2 (not_le.mpr h6)
  have dis : Set.Pairwise (↑(Finset.range n)) (Function.onFun (AEDisjoint P) fun i => {ω | A' i ω}) := by
    intro i hi j hj hij
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr ?_)
    rintro ω ⟨a, b⟩ ⟨a', b'⟩
    have hi' : i < n := by simpa using hi
    have hj' : j < n := by simpa using hj
    rcases lt_trichotomy (S i ω) (S j ω) with h1 | h1 | h1
    · exact b' ⟨i, hi', a, Or.inl h1⟩
    · rcases lt_or_gt_of_ne hij with h2 | h2
      · exact b' ⟨i, hi', a, Or.inr ⟨h1, h2⟩⟩
      · exact b ⟨j, hj', a', Or.inr ⟨h1.symm, h2⟩⟩
    · exact b ⟨j, hj', a', Or.inl h1⟩
  calc c * P {ω | ∃ i < n, A i ω} ≤ c * ∑ i ∈ Finset.range n, P {ω | A' i ω} := by
        gcongr; exact (measure_mono cov).trans (measure_biUnion_finset_le _ _)
    _ = ∑ i ∈ Finset.range n, c * P {ω | A' i ω} := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.range n, ∫⁻ ω in {ω | A' i ω}, G ω ∂P :=
        Finset.sum_le_sum fun i _ => h i _ (fun ω hω => hω.1) (ad i)
    _ = ∫⁻ ω in ⋃ i ∈ Finset.range n, {ω | A' i ω}, G ω ∂P :=
        (lintegral_biUnion_finset₀ dis (fun i _ => (ad i).nm) _).symm
    _ ≤ ∫⁻ ω, G ω ∂P := setLIntegral_le_lintegral _ _

/-- The same for a countable union. -/
theorem firstU {S : ℕ → Ω → ℝ≥0} {A : ℕ → Ω → Prop} (hA : ∀ i, Ad P F (S i) (A i))
    {G : Ω → ENNReal} {c : ENNReal}
    (h : ∀ i, ∀ A' : Ω → Prop, (∀ ω, A' ω → A i ω) → Ad P F (S i) A' →
      c * P {ω | A' ω} ≤ ∫⁻ ω in {ω | A' ω}, G ω ∂P) :
    c * P {ω | ∃ i, A i ω} ≤ ∫⁻ ω, G ω ∂P := by
  have e : {ω | ∃ i, A i ω} = ⋃ n : ℕ, {ω | ∃ i < n, A i ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨i + 1, i, Nat.lt_succ_self i, hi⟩, fun ⟨_, i, _, hi⟩ => ⟨i, hi⟩⟩
  have mono : Monotone fun n : ℕ => {ω | ∃ i < n, A i ω} := by
    rintro a b hab ω ⟨i, h1, h2⟩
    exact ⟨i, h1.trans_le hab, h2⟩
  rw [e, mono.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n => first hA h

/-- A lower bound for a gain on each piece of a countable partition. -/
theorem pieces {ι : Type} [Countable ι] {A : Ω → Prop} (J : Ω → ι)
    (hJ : ∀ i, NullMeasurableSet {ω | A ω ∧ J ω = i} P) {G : Ω → ENNReal} {c : ENNReal}
    (h : ∀ i, c * P {ω | A ω ∧ J ω = i} ≤ ∫⁻ ω in {ω | A ω ∧ J ω = i}, G ω ∂P) :
    c * P {ω | A ω} ≤ ∫⁻ ω in {ω | A ω}, G ω ∂P := by
  have e : {ω | A ω} = ⋃ i, {ω | A ω ∧ J ω = i} := by
    ext ω; simp
  have dis : Pairwise (Function.onFun (AEDisjoint P) fun i => {ω | A ω ∧ J ω = i}) := by
    intro i j hij
    refine Disjoint.aedisjoint (Set.disjoint_left.mpr ?_)
    rintro ω ⟨_, b⟩ ⟨_, b'⟩
    exact hij (b.symm.trans b')
  rw [e, lintegral_iUnion₀ hJ dis, measure_iUnion₀ dis hJ, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum h

end

section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m}

/-- The state has not left the open interval up to a fixed time. -/
theorem aeIn {X : ℝ≥0 → Ω → ℝ} (cX : ∀ ω, Continuous fun t => X t ω)
    (aX : ∀ t, AEStronglyMeasurable[F t] (X t) P) (t : ℝ≥0) :
    Ae P F t fun ω => ∀ r ≤ t, |X r ω| < 1 := by
  have key : Ae P F t fun ω => ∃ n : ℕ, ∀ k : ℕ, |X (dt t k) ω| ≤ 1 - 1 / ((n : ℝ) + 1) :=
    Ae.ex fun n => Ae.all fun k => (Ae.pre (aX (dt t k)) (s := {x | |x| ≤ 1 - 1 / ((n : ℝ) + 1)})
      (measurableSet_le measurable_abs measurable_const)).mono (dt_le t k)
  refine key.congr fun ω => ?_
  constructor
  · rintro ⟨n, hn⟩ r hr
    by_contra hc
    have pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hO : IsOpen {s | 1 - 1 / ((n : ℝ) + 1) < |X s ω|} := isOpen_lt continuous_const (cX ω).abs
    obtain ⟨k, hk, -⟩ := dt_ex hr hO (show 1 - 1 / ((n : ℝ) + 1) < |X r ω| by
      linarith [not_lt.mp hc])
    exact absurd (hn k) (not_le.mpr hk)
  · intro h
    obtain ⟨r, hr, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
      ⟨0, le_rfl, zero_le⟩ (cX ω).abs.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (h r hr.2))
    refine ⟨n, fun k => ?_⟩
    have : |X (dt t k) ω| ≤ |X r ω| := hmax ⟨zero_le, dt_le t k⟩
    linarith

end


theorem lt_exit {Ω : Type} {X : ℝ≥0 → Ω → ℝ} {ω : Ω} (cX : Continuous fun t => X t ω) {t : ℝ≥0}
    (h : ∀ u ≤ t, |X u ω| < 1) : (t : ENNReal) < exitTime X ω := by
  have hO : IsOpen {r | |X r ω| < 1} := isOpen_lt cX.abs continuous_const
  obtain ⟨u, hu, hu'⟩ := exists_Ico_subset_of_mem_nhds (hO.mem_nhds (h t le_rfl)) ⟨t + 1, by simp⟩
  refine lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hu) (le_sInf ?_)
  rintro r ⟨v, rfl, hv⟩
  rw [ENNReal.coe_le_coe]
  by_contra hc
  rw [not_le] at hc
  rcases le_total v t with h1 | h1
  · exact absurd (h v h1) (not_lt.mpr hv)
  · exact absurd (hu' ⟨h1, hc⟩) (not_lt.mpr hv)

theorem lt_of_exit {Ω : Type} {X : ℝ≥0 → Ω → ℝ} {ω : Ω} {t : ℝ≥0}
    (h : (t : ENNReal) < exitTime X ω) (u : ℝ≥0) (hu : u ≤ t) : |X u ω| < 1 := by
  by_contra hc
  have hle : exitTime X ω ≤ (u : ENNReal) := sInf_le ⟨u, rfl, not_lt.mp hc⟩
  exact absurd (hle.trans (ENNReal.coe_le_coe.mpr hu)) (not_le.mpr h)

/-- The running payoff of a path against the constant control. -/
noncomputable def Pay {Ω : Type} (X Y : ℝ≥0 → Ω → ℝ) (p : ℝ → ℝ) (ω : Ω) : ENNReal :=
  ∫⁻ t in Set.Ici (0 : ℝ), if ENNReal.ofReal t < exitTime X ω then
    ENNReal.ofReal (1 - |X t.toNNReal ω + 1 * p (Y t.toNNReal ω)|) else 0

theorem pI {Ω : Type} {Y : ℝ≥0 → Ω → ℝ} {p : ℝ → ℝ} (pm : Measurable p)
    (hp : ∀ y, p y = -1 ∨ p y = 1) {ω : Ω} (cY : Continuous fun t => Y t ω) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => p (Y t.toNNReal ω)) volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
    (pm.comp (cY.comp continuous_real_toNNReal).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun r => by
      rcases hp (Y r.toNNReal ω) with h | h <;> simp [h])

/-- The payoff is at least the time spent on the wrong side. -/
theorem payLow {Ω : Type} {X Y : ℝ≥0 → Ω → ℝ} {p : ℝ → ℝ} (pm : Measurable p)
    (hp : ∀ y, p y = -1 ∨ p y = 1) {ω : Ω} {q : ℝ≥0} {s a : ℝ} (hs : s = -1 ∨ s = 1) (a0 : 0 ≤ a)
    (cX : Continuous fun t => X t ω) (cY : Continuous fun t => Y t ω)
    (h0 : ∀ r ≤ q, |X r ω| < 1) (h1 : ∀ u ≤ 1, |X (q + u) ω| < 1)
    (h2 : ∀ u : ℝ≥0, 1 / 2 ≤ (u : ℝ) → u ≤ 1 → a ≤ s * X (q + u) ω) :
    ENNReal.ofReal (∫ t in ((q : ℝ) + 1 / 2)..((q : ℝ) + 1), a * ((1 - s * p (Y t.toNNReal ω)) / 2)) ≤
      Pay X Y p ω := by
  have q0 : (0 : ℝ) ≤ q := q.2
  have nn : ∀ t : ℝ, 0 ≤ a * ((1 - s * p (Y t.toNNReal ω)) / 2) := fun t => by
    refine mul_nonneg a0 ?_
    rcases hs with rfl | rfl <;> rcases hp (Y t.toNNReal ω) with h | h <;> rw [h] <;> norm_num
  have ii : IntervalIntegrable (fun t : ℝ => a * ((1 - s * p (Y t.toNNReal ω)) / 2)) volume
      ((q : ℝ) + 1 / 2) ((q : ℝ) + 1) :=
    ((intervalIntegrable_const.sub ((pI pm hp cY _ _).const_mul s)).div_const 2).const_mul a
  rw [intervalIntegral.integral_of_le (by linarith),
    ofReal_integral_eq_lintegral_ofReal ii.1 (Filter.Eventually.of_forall nn)]
  refine le_trans ?_ (lintegral_mono_set (s := Set.Ioc ((q : ℝ) + 1 / 2) ((q : ℝ) + 1))
    fun t ht => Set.mem_Ici.mpr (by linarith [ht.1]))
  refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
  have t0 : 0 ≤ t := by linarith [ht.1]
  have et : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal t t0
  have hqt : q ≤ t.toNNReal := by rw [← NNReal.coe_le_coe, et]; linarith [ht.1]
  obtain ⟨u, hu⟩ := exists_add_of_le hqt
  have eu : (u : ℝ) = t - q := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hu
    push_cast at this
    rw [Real.coe_toNNReal t t0] at this
    linarith
  have u1 : u ≤ 1 := by rw [← NNReal.coe_le_coe, eu]; push_cast; linarith [ht.2]
  have hlt : ENNReal.ofReal t < exitTime X ω := by
    refine lt_exit (t := t.toNNReal) cX fun r hr => ?_
    rcases le_total r q with h | h
    · exact h0 r h
    · obtain ⟨v, rfl⟩ := exists_add_of_le h
      refine h1 v ?_
      rw [hu] at hr
      exact (le_of_add_le_add_left hr).trans u1
  rw [if_pos hlt]
  have b1 := abs_lt.mp (h1 u u1)
  have b2 := h2 u (by rw [eu]; linarith [ht.1]) u1
  rw [hu]
  rcases hs with rfl | rfl <;> rcases hp (Y (q + u) ω) with h | h <;> rw [h]
  · refine le_of_eq_of_le ?_ zero_le
    norm_num
  · apply ENNReal.ofReal_le_ofReal
    rw [abs_of_nonneg (by linarith)]; linarith
  · apply ENNReal.ofReal_le_ofReal
    rw [abs_of_nonpos (by linarith)]; linarith
  · refine le_of_eq_of_le ?_ zero_le
    norm_num


section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The increment of the driver is independent of the past. -/
theorem indW {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, StronglyMeasurable (W t)) (hB : IsBrownianReal W P)
    {u v : ℝ≥0} (huv : u ≤ v) {w : Ω → ℝ} (h1 : StronglyMeasurable[Filtration.natural W hW u] w) :
    IndepFun w (fun ω => W v ω - W u ω) P := by
  have ind := hB.toIsPreBrownianReal.indepFun_shift u
  have hle : Filtration.natural W hW u ≤
      MeasurableSpace.comap (fun ω (t : Set.Iic u) => W t ω) inferInstance := by
    refine iSup₂_le fun j hj => ?_
    rintro s ⟨t, ht, rfl⟩
    refine ⟨(fun x : Set.Iic u → ℝ => x ⟨j, hj⟩) ⁻¹' t, measurable_pi_apply _ ?_, rfl⟩
    exact ht
  have h3 : IndepFun (fun ω t => W (u + t) ω - W u ω) w P := by
    rw [IndepFun_iff_Indep] at ind ⊢
    exact indep_of_indep_of_le_right ind (h1.measurable.comap_le.trans hle)
  have h4 := h3.comp (φ := fun x : ℝ≥0 → ℝ => x (v - u)) (ψ := id)
    (show Measurable fun x : ℝ≥0 → ℝ => x (v - u) from measurable_pi_apply (v - u)) measurable_id
  have : ((fun x : ℝ≥0 → ℝ => x (v - u)) ∘ fun ω t => W (u + t) ω - W u ω) =
      fun ω => W v ω - W u ω := by
    funext ω; simp [add_tsub_cancel_of_le huv]
  rw [this] at h4
  exact h4.symm

/-- The driver is not affine on two adjacent steps. -/
theorem naff {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, StronglyMeasurable (W t)) (hB : IsBrownianReal W P)
    (u : ℝ≥0) {h : ℝ≥0} (h0 : 0 < h) :
    ∀ᵐ ω ∂P, W (u + h) ω - W u ω ≠ W (u + h + h) ω - W (u + h) ω := by
  have aW := Filtration.stronglyAdapted_natural hW
  have ind := indW hW hB (u := u + h) (v := u + h + h) le_self_add
    (w := fun ω => W (u + h) ω - W u ω)
    ((aW (u + h)).sub ((aW u).mono ((Filtration.natural W hW).mono le_self_add)))
  have m1 : Measurable fun ω => W (u + h) ω - W u ω := (hW _).measurable.sub (hW _).measurable
  have m2 : Measurable fun ω => W (u + h + h) ω - W (u + h) ω := (hW _).measurable.sub (hW _).measurable
  have e := (indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable).mp ind
  have law : P.map (fun ω => W (u + h + h) ω - W (u + h) ω) =
      gaussianReal 0 (nndist (u + h + h).1 (u + h).1) :=
    (hB.toIsPreBrownianReal.hasLaw_sub (u + h + h) (u + h)).map_eq
  have hv : nndist (u + h + h).1 (u + h).1 ≠ 0 := by
    rw [ne_eq, nndist_eq_zero]
    intro h1
    have h2 : ((u + h + h : ℝ≥0) : ℝ) = ((u + h : ℝ≥0) : ℝ) := h1
    push_cast at h2
    have : (0 : ℝ) < h := h0
    linarith
  have : NullSingletonClass (P.map (fun ω => W (u + h + h) ω - W (u + h) ω)) := by
    rw [law]; exact nullSingletonClass_gaussianReal hv
  have md : MeasurableSet {x : ℝ × ℝ | x.1 = x.2} := measurableSet_eq_fun measurable_fst measurable_snd
  have : IsProbabilityMeasure (P.map (fun ω => W (u + h + h) ω - W (u + h) ω)) :=
    Measure.isProbabilityMeasure_map m2.aemeasurable
  have z : (P.map fun ω => (W (u + h) ω - W u ω, W (u + h + h) ω - W (u + h) ω))
      {x : ℝ × ℝ | x.1 = x.2} = 0 := by
    rw [e, Measure.measure_prod_null md]
    refine Filter.Eventually.of_forall fun x => ?_
    have : Prod.mk x ⁻¹' {x : ℝ × ℝ | x.1 = x.2} = {x} := by
      ext y; simp [eq_comm]
    beta_reduce
    rw [this]; simp
  rw [Measure.map_apply (m1.prodMk m2) md] at z
  exact measure_eq_zero_iff_ae_notMem.mp z

/-- A level at which both coefficients vanish is absorbing, for all such levels at once. -/
theorem froze {W Y : ℝ≥0 → Ω → ℝ} (hW : ∀ t, StronglyMeasurable (W t)) (hB : IsBrownianReal W P)
    {f g : ℝ → ℝ}
    (hL : ∃ K : NNReal, LipschitzWith K f ∧ LipschitzWith K g ∧ ∀ y, |f y| ≤ K ∧ |g y| ≤ K)
    (hY : SolvesItô P (Filtration.natural W hW) W Y (fun t ω => f (Y t ω)) (fun t ω => g (Y t ω)) 0) :
    ∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → f (Y s ω) = 0 → g (Y s ω) = 0 → Y t ω = Y s ω := by
  have G := Gt.gate P W hW hB f g hL Y hY
  obtain ⟨K, Lf, Lg, -⟩ := hL
  let N : Set ℝ := {z | f z = 0 ∧ g z = 0}
  have cN : IsClosed N := (isClosed_eq Lf.continuous continuous_const).inter
    (isClosed_eq Lg.continuous continuous_const)
  have am : ∀ r : ℝ, (N ∩ Set.Iic r).Nonempty → sSup (N ∩ Set.Iic r) ∈ N ∩ Set.Iic r := fun r h =>
    (cN.inter isClosed_Iic).csSup_mem h ⟨r, fun x hx => hx.2⟩
  have bm : ∀ r : ℝ, (N ∩ Set.Ici r).Nonempty → sInf (N ∩ Set.Ici r) ∈ N ∩ Set.Ici r := fun r h =>
    (cN.inter isClosed_Ici).csInf_mem h ⟨r, fun x hx => hx.2⟩
  have a1 : ∀ᵐ ω ∂P, ∀ r : ℚ, (N ∩ Set.Iic (r : ℝ)).Nonempty → ∀ s t : ℝ≥0, s ≤ t →
      Y s ω ≤ sSup (N ∩ Set.Iic (r : ℝ)) → Y t ω ≤ sSup (N ∩ Set.Iic (r : ℝ)) := by
    refine ae_all_iff.mpr fun r => ?_
    by_cases h : (N ∩ Set.Iic (r : ℝ)).Nonempty
    · have h2 := (am r h).1
      filter_upwards [(G _ h2.1).2 h2.2.le] with ω hω _ using hω
    · exact Filter.Eventually.of_forall fun ω h' => absurd h' h
  have a2 : ∀ᵐ ω ∂P, ∀ r : ℚ, (N ∩ Set.Ici (r : ℝ)).Nonempty → ∀ s t : ℝ≥0, s ≤ t →
      sInf (N ∩ Set.Ici (r : ℝ)) ≤ Y s ω → sInf (N ∩ Set.Ici (r : ℝ)) ≤ Y t ω := by
    refine ae_all_iff.mpr fun r => ?_
    by_cases h : (N ∩ Set.Ici (r : ℝ)).Nonempty
    · have h2 := (bm r h).1
      filter_upwards [(G _ h2.1).1 h2.2.ge] with ω hω _ using hω
    · exact Filter.Eventually.of_forall fun ω h' => absurd h' h
  filter_upwards [a1, a2] with ω h1 h2 s t hst hf hg
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨r, r1, r2⟩ := exists_rat_btwn h
    have hm : Y s ω ∈ N ∩ Set.Ici (r : ℝ) := ⟨⟨hf, hg⟩, r2.le⟩
    have h3 := h2 r ⟨_, hm⟩ s t hst (csInf_le ⟨r, fun x hx => hx.2⟩ hm)
    have h4 : (r : ℝ) ≤ sInf (N ∩ Set.Ici (r : ℝ)) := (bm r ⟨_, hm⟩).2
    linarith
  · obtain ⟨r, r1, r2⟩ := exists_rat_btwn h
    have hm : Y s ω ∈ N ∩ Set.Iic (r : ℝ) := ⟨⟨hf, hg⟩, r1.le⟩
    have h3 := h1 r ⟨_, hm⟩ s t hst (le_csSup ⟨r, fun x hx => hx.2⟩ hm)
    have h4 : sSup (N ∩ Set.Iic (r : ℝ)) ≤ (r : ℝ) := (am r ⟨_, hm⟩).2
    linarith

/-- The auxiliary state is constant on an interval only at a level where both coefficients vanish. -/
theorem constN {F : Filtration ℝ≥0 m} {W M X Y : ℝ≥0 → Ω → ℝ} {f g p : ℝ → ℝ} {K : ℝ}
    (D : Dt P F W M X Y f g p K) (hW : ∀ t, StronglyMeasurable (W t)) (hB : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ q s : ℝ≥0, q < s → (∀ u, q ≤ u → u ≤ s → Y u ω = Y q ω) →
      f (Y q ω) = 0 ∧ g (Y q ω) = 0 := by
  let d := TopologicalSpace.denseSeq ℝ≥0
  let e : ℕ → ℝ≥0 := fun j => 1 / ((j : ℝ≥0) + 1)
  have e0 : ∀ j, 0 < e j := fun j => by positivity
  have a1 : ∀ᵐ ω ∂P, ∀ k j, (∀ r, d k ≤ r → r ≤ d k + e j → Y r ω = Y (d k) ω) →
      M (d k + e j) ω - M (d k) ω = f (Y (d k) ω) * (W (d k + e j) ω - W (d k) ω) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun j => D.rep le_self_add
  have a2 : ∀ᵐ ω ∂P, ∀ k j, (∀ r, d k + e j ≤ r → r ≤ d k + e j + e j → Y r ω = Y (d k + e j) ω) →
      M (d k + e j + e j) ω - M (d k + e j) ω =
        f (Y (d k + e j) ω) * (W (d k + e j + e j) ω - W (d k + e j) ω) :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun j => D.rep le_self_add
  have a3 : ∀ᵐ ω ∂P, ∀ k j, W (d k + e j) ω - W (d k) ω ≠
      W (d k + e j + e j) ω - W (d k + e j) ω :=
    ae_all_iff.mpr fun k => ae_all_iff.mpr fun j => naff hW hB _ (e0 j)
  filter_upwards [a1, a2, a3] with ω h1 h2 h3 q s hqs hc
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (Set.nonempty_Ioo.mpr hqs)
  have hk' : (d k : ℝ) < s := by exact_mod_cast hk.2
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (s - d k) / 2 by linarith)
  have ej : (e j : ℝ) = 1 / ((j : ℝ) + 1) := by simp [e]
  have hs : d k + e j + e j ≤ s := by
    rw [← NNReal.coe_le_coe]; push_cast; rw [ej]; linarith
  have cst : ∀ r, d k ≤ r → r ≤ d k + e j + e j → Y r ω = Y q ω := fun r r1 r2 =>
    hc r (hk.1.le.trans r1) (r2.trans hs)
  have c0 := cst (d k) le_rfl (le_self_add.trans le_self_add)
  have c1 := cst (d k + e j) le_self_add le_self_add
  have c2 := cst (d k + e j + e j) (le_self_add.trans le_self_add) le_rfl
  have b1 := h1 k j fun r r1 r2 => by rw [cst r r1 (r2.trans le_self_add), c0]
  have b2 := h2 k j fun r r1 r2 => by rw [cst r (le_self_add.trans r1) r2, c1]
  rw [c0] at b1
  rw [c1] at b2
  have ig : ∀ u v : ℝ≥0, d k ≤ u → u ≤ v → v ≤ d k + e j + e j →
      (∫ r in (u : ℝ)..v, g (Y r.toNNReal ω)) = g (Y q ω) * ((v : ℝ) - u) := fun u v h1 h2 h3 => by
    have : ∀ r ∈ Set.uIcc (u : ℝ) v, g (Y r.toNNReal ω) = g (Y q ω) := fun r hr => by
      rw [Set.uIcc_of_le (by exact_mod_cast h2)] at hr
      have r0 : 0 ≤ r := u.2.trans hr.1
      rw [cst r.toNNReal (h1.trans (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r r0]; exact hr.1))
        (le_trans (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r r0]; exact hr.2) h3)]
    rw [intervalIntegral.integral_congr this, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have k1 := D.dY ω (d k) (d k + e j)
  have k2 := D.dY ω (d k + e j) (d k + e j + e j)
  rw [c0, c1, b1, ig _ _ le_rfl le_self_add le_self_add] at k1
  rw [c1, c2, b2, ig _ _ le_self_add le_self_add le_rfl] at k2
  push_cast at k1 k2
  have ff : f (Y q ω) = 0 := by
    have : f (Y q ω) * ((W (d k + e j) ω - W (d k) ω) -
        (W (d k + e j + e j) ω - W (d k + e j) ω)) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) (h3 k j)
  refine ⟨ff, ?_⟩
  rw [ff] at k1
  have : g (Y q ω) * (e j : ℝ) = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact h
  · exact absurd (by exact_mod_cast h) (e0 j).ne'

end


/-- After the auxiliary state is frozen the payoff has a uniform lower bound. -/
theorem frozGain {κ : ℝ} (hκ : 0 < κ) : ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, StronglyMeasurable (W t)), IsBrownianReal W P →
      ∀ {M X' Y' X Y : ℝ≥0 → Ω → ℝ} {f g p : ℝ → ℝ} {K : ℝ},
      Dt P (Filtration.natural W hW) W M X' Y' f g p K →
      (∀ᵐ ω ∂P, ∀ t, X' t ω = X t ω ∧ Y' t ω = Y t ω) →
      B.BM P (Filtration.natural W hW) X →
      (∀ᵐ ω ∂P, ∀ s t : ℝ≥0, s ≤ t → f (Y s ω) = 0 → g (Y s ω) = 0 → Y t ω = Y s ω) →
      ∀ (q : ℝ≥0) (A : Ω → Prop), Ae P (Filtration.natural W hW) q A →
      (∀ ω, A ω → (f (Y' q ω) = 0 ∧ g (Y' q ω) = 0) ∧ |X' q ω| ≤ 1 - κ / 2 ∧
        ∀ r ≤ q, |X' r ω| < 1) →
      ENNReal.ofReal c * P {ω | A ω} ≤ ∫⁻ ω in {ω | A ω}, Pay X Y p ω ∂P := by
  set B : ℝ := min κ 1 / 16 with hB
  have mk0 : 0 < min κ 1 := lt_min hκ one_pos
  have B0 : 0 < B := by positivity
  have B1 : 16 * B ≤ κ := by rw [hB]; linarith [min_le_left κ 1]
  have B2 : 16 * B ≤ 1 := by rw [hB]; linarith [min_le_right κ 1]
  obtain ⟨c0, hc0, tube⟩ := OMA.P_arxiv_1903_10072_R1_H1_R1_H2.B.tubeC (K := 6) (B := B) (by norm_num) B0
  refine ⟨1 / 8 * c0, by positivity, ?_⟩
  intro Ω m P _ W hW _ M X' Y' X Y f g p K D hae bmX hfr q A hA hAp
  classical
  refine pieces (fun ω => ((⌊X' q ω / B⌋ : ℤ), decide (p (Y' q ω) = 1))) ?_ ?_
  all_goals rintro ⟨z, b⟩
  all_goals
    have hT : Ae P (Filtration.natural W hW) q fun ω => A ω ∧
        ((⌊X' q ω / B⌋ : ℤ), decide (p (Y' q ω) = 1)) = (z, b) := by
      have s1 : MeasurableSet {x : ℝ | ⌊x / B⌋ = z} :=
        (Int.measurable_floor.comp (measurable_id.div_const B)) (measurableSet_singleton z)
      have s2 : MeasurableSet {y : ℝ | decide (p y = 1) = b} := by
        have s3 : MeasurableSet {y : ℝ | p y = 1} := D.dX.cm (measurableSet_singleton 1)
        cases b
        · convert s3.compl using 1
          ext y; simp
        · convert s3 using 1
          ext y; simp
      refine (hA.and ((Ae.pre (D.dX.aN q) s1).and (Ae.pre (D.aY q) s2))).congr fun ω => ?_
      simp only [Set.mem_setOf_eq, Prod.mk.injEq]
  · exact hT.nm
  · set T : Ω → Prop := fun ω => A ω ∧
        ((⌊X' q ω / B⌋ : ℤ), decide (p (Y' q ω) = 1)) = (z, b) with hTd
    by_cases hne : ∃ ω, T ω
    swap
    · have : {ω | T ω} = ∅ := by
        ext ω; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => hne ⟨ω, h⟩
      rw [this]; simp
    set x : ℝ := z * B with hx
    set σ : ℝ := if b then 1 else -1 with hσ
    have σ1 : σ = -1 ∨ σ = 1 := by cases b <;> simp [hσ]
    have cell : ∀ ω, T ω → x ≤ X' q ω ∧ X' q ω < x + B ∧ p (Y' q ω) = σ := by
      rintro ω ⟨-, h⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain ⟨h3, h4⟩ := Int.floor_eq_iff.mp h1
      rw [le_div_iff₀ B0] at h3
      rw [div_lt_iff₀ B0] at h4
      refine ⟨h3, by rw [hx]; linarith, ?_⟩
      cases b
      · have : p (Y' q ω) ≠ 1 := by simpa using h2
        rw [hσ]; simpa using (D.hp (Y' q ω)).resolve_right this
      · rw [hσ]; simpa using h2
    have xb : |x| ≤ 1 - 7 * B := by
      obtain ⟨ω, hω⟩ := hne
      obtain ⟨h1, h2, -⟩ := cell ω hω
      have h3 := abs_le.mp (hAp ω hω.1).2.1
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have xb' := abs_le.mp xb
    let ψ : ℝ≥0 → ℝ := fun u => min (2 * (u : ℝ)) 1 * (-σ / 2 - x)
    have dl : |-σ / 2 - x| ≤ 3 := by
      rcases σ1 with h | h <;> rw [h] <;> exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨A0, mA0, eA0⟩ := hT
    have PT : P {ω | T ω} = P A0 := measure_congr (by
      filter_upwards [eA0] with ω hω using propext hω)
    obtain ⟨A1, s1, m1, p1, t1⟩ := tube bmX q mA0 ψ (by simp [ψ]) (fun u v huv hv => by
      have h1 : (u : ℝ) ≤ v := by exact_mod_cast huv
      have h2 : |min (2 * (v : ℝ)) 1 - min (2 * (u : ℝ)) 1| ≤ 2 * ((v : ℝ) - u) := by
        rcases le_total (2 * (v : ℝ)) 1 with h | h <;> rcases le_total (2 * (u : ℝ)) 1 with h' | h'
        all_goals first
          | rw [min_eq_left h] | rw [min_eq_right h]
        all_goals first
          | rw [min_eq_left h'] | rw [min_eq_right h']
        all_goals exact abs_le.mpr ⟨by linarith, by linarith⟩
      simp only [ψ]
      rw [← sub_mul, abs_mul]
      calc _ ≤ 2 * ((v : ℝ) - u) * 3 := mul_le_mul h2 dl (abs_nonneg _) (by linarith)
        _ = _ := by ring)
    have good : ∀ᵐ ω ∂P, ω ∈ A1 → T ω ∧ ENNReal.ofReal (1 / 8) ≤ Pay X Y p ω := by
      filter_upwards [eA0, hae, hfr, bmX.cont] with ω h1 h2 h3 h4 hω
      have hTω : T ω := h1.mpr (s1 hω)
      refine ⟨hTω, ?_⟩
      have tb := t1 ω hω h4
      obtain ⟨c1, c2, c3⟩ := cell ω hTω
      obtain ⟨d1, d2, d3⟩ := hAp ω hTω.1
      rw [(h2 q).1] at c1 c2
      rw [(h2 q).2] at c3 d1
      have cY : Continuous fun t => Y t ω := by
        have : (fun t => Y t ω) = fun t => Y' t ω := funext fun t => (h2 t).2.symm
        rw [this]; exact D.cY ω
      have pos : ∀ u ≤ (1 : ℝ≥0), |X (q + u) ω - (x + ψ u)| ≤ 3 * B := fun u hu => by
        have := abs_le.mp (tb u hu)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have key := payLow (p := p) (X := X) (Y := Y) D.dX.cm D.hp (ω := ω) (q := q) (s := -σ) (a := 1 / 4)
        (by rcases σ1 with h | h <;> rw [h] <;> norm_num) (by norm_num) h4 cY
        (fun r hr => by rw [← (h2 r).1]; exact d3 r hr)
        (fun u hu => by
          have h5 := abs_le.mp (pos u hu)
          have m0 : 0 ≤ min (2 * (u : ℝ)) 1 := le_min (by positivity) zero_le_one
          have m1 : min (2 * (u : ℝ)) 1 ≤ 1 := min_le_right _ _
          have h6 : |x + ψ u| ≤ 1 - 7 * B := by
            simp only [ψ]
            set t := min (2 * (u : ℝ)) 1
            have e : x + t * (-σ / 2 - x) = (1 - t) * x + t * (-σ / 2) := by ring
            have y1 : -(1 - 7 * B) ≤ -σ / 2 ∧ -σ / 2 ≤ 1 - 7 * B := by
              rcases σ1 with h | h <;> rw [h] <;> constructor <;> linarith
            rw [e]
            exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_left xb'.1 (sub_nonneg.mpr m1),
              mul_le_mul_of_nonneg_left y1.1 m0], by
              nlinarith [mul_le_mul_of_nonneg_left xb'.2 (sub_nonneg.mpr m1),
              mul_le_mul_of_nonneg_left y1.2 m0]⟩
          have h7 := abs_le.mp h6
          exact abs_lt.mpr ⟨by linarith, by linarith⟩)
        (fun u hu hu' => by
          have h5 := abs_le.mp (pos u hu')
          have : ψ u = -σ / 2 - x := by
            simp only [ψ]; rw [min_eq_right (by linarith), one_mul]
          rw [this] at h5
          rcases σ1 with h | h <;> rw [h] at h5 ⊢ <;> linarith)
      refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) key
      have ee : ∀ t ∈ Set.uIcc ((q : ℝ) + 1 / 2) ((q : ℝ) + 1),
          1 / 4 * ((1 - -σ * p (Y t.toNNReal ω)) / 2) = 1 / 4 := fun t ht => by
        rw [Set.uIcc_of_le (by linarith)] at ht
        have q0 : (0 : ℝ) ≤ q := q.2
        have t0 : 0 ≤ t := by linarith [ht.1]
        have hqt : q ≤ t.toNNReal := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal t t0]; linarith [ht.1]
        rw [h3 q t.toNNReal hqt d1.1 d1.2, c3]
        rcases σ1 with h | h <;> rw [h] <;> norm_num
      rw [intervalIntegral.integral_congr ee, intervalIntegral.integral_const, smul_eq_mul]
      ring
    calc ENNReal.ofReal (1 / 8 * c0) * P {ω | T ω}
        = ENNReal.ofReal (1 / 8) * ENNReal.ofReal (c0 * P.real A0) := by
          rw [PT, ← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), mul_assoc]
      _ ≤ ENNReal.ofReal (1 / 8) * P A1 := by
          gcongr
          rw [← ofReal_measureReal (μ := P) (s := A1)]
          exact ENNReal.ofReal_le_ofReal p1
      _ = ∫⁻ _ in A1, ENNReal.ofReal (1 / 8) ∂P := by rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in A1, Pay X Y p ω ∂P := by
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' m1]
          filter_upwards [good] with ω hω h using (hω h).2
      _ ≤ ∫⁻ ω in {ω | T ω}, Pay X Y p ω ∂P := by
          refine lintegral_mono_set' ?_
          filter_upwards [good] with ω hω h using (hω h).1

theorem fin2 : OMA.R_arxiv_1903_10072_R1_H1_R1.H2 := by
  intro Ω m P _ W hW hB κ hκ
  obtain ⟨c, hc, gain⟩ := frozGain hκ
  refine ⟨ENNReal.ofReal c * ENNReal.ofReal κ,
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' (ENNReal.ofReal_pos.mpr hκ).ne',
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, ?_⟩
  intro p f g pm hp hL X Y hY hX hpay
  obtain ⟨K, M, X', Y', D, hae⟩ := mk hW hB pm hp hL hY hX
  have hfr := froze hW hB hL hY
  obtain ⟨bmX, -⟩ := OMA.P_arxiv_1903_10072_R1_H1_R1_H2.B.ofIto (fun t ω => hp (Y t ω)) hX
  have cN := constN D hW hB
  have cf : Continuous f := hL.choose_spec.1.continuous
  have cg : Continuous g := hL.choose_spec.2.1.continuous
  let d := TopologicalSpace.denseSeq ℝ≥0
  let A : ℕ → Ω → Prop := fun i ω => (f (Y' (d i) ω) = 0 ∧ g (Y' (d i) ω) = 0) ∧
    |X' (d i) ω| ≤ 1 - κ / 2 ∧ ∀ r ≤ d i, |X' r ω| < 1
  have aeA : ∀ i, Ae P (Filtration.natural W hW) (d i) (A i) := by
    intro i
    have s1 : MeasurableSet {y : ℝ | f y = 0 ∧ g y = 0} :=
      ((isClosed_eq cf continuous_const).inter (isClosed_eq cg continuous_const)).measurableSet
    have s2 : MeasurableSet {x : ℝ | |x| ≤ 1 - κ / 2} := measurableSet_le measurable_abs measurable_const
    exact (Ae.pre (D.aY _) s1).and ((Ae.pre (D.dX.aN _) s2).and (aeIn D.cX D.dX.aN _))
  have adA : ∀ (i : ℕ) (B : Ω → Prop), Ae P (Filtration.natural W hW) (d i) B →
      Ad P (Filtration.natural W hW) (fun _ => d i) B := by
    intro i B hB t
    by_cases h : d i ≤ t
    · exact (hB.mono h).congr fun ω => by simp [h]
    · exact (Ae.const False).congr fun ω => by simp [h]
  have main := firstU (P := P) (F := Filtration.natural W hW) (S := fun i _ => d i) (A := A)
    (G := Pay X Y p) (c := ENNReal.ofReal c) (fun i => adA i _ (aeA i)) (by
      intro i A' hA' ad
      refine gain hW hB D (hae.mono fun ω h => h.1) bmX hfr (d i) A' ?_ fun ω h => hA' ω h
      exact (ad (d i)).congr fun ω => by simp)
  have e : payoff P X (fun _ _ => 1) (fun t ω => p (Y t ω)) = ∫⁻ ω, Pay X Y p ω ∂P := rfl
  rw [e] at hpay
  have h1 : P {ω | ∃ i, A i ω} ≤ ENNReal.ofReal κ :=
    (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp
      (main.trans hpay)
  refine (measure_mono_ae ?_).trans h1
  filter_upwards [hae, cN] with ω h2 h3
  rintro ⟨q, s, hqs, hs, hx, hy⟩
  have eY : ∀ t, Y' t ω = Y t ω := fun t => (h2.1 t).2
  have eX : ∀ t, X' t ω = X t ω := fun t => (h2.1 t).1
  have hc : ∀ u, q ≤ u → u ≤ s → Y' u ω = Y' q ω := fun u a b => by rw [eY, eY]; exact hy u a b
  have hO : IsOpen {r | |X' r ω| < 1 - κ / 2} := isOpen_lt (D.cX ω).abs continuous_const
  obtain ⟨u, hu, hsub⟩ := exists_Ico_subset_of_mem_nhds
    (hO.mem_nhds (show |X' q ω| < 1 - κ / 2 by rw [eX]; linarith)) ⟨s, hqs⟩
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
    isOpen_Ioo (Set.nonempty_Ioo.mpr (lt_min hu hqs) : (Set.Ioo q (min u s)).Nonempty)
  have i1 : d i < u := hi.2.trans_le (min_le_left _ _)
  have i2 : d i < s := hi.2.trans_le (min_le_right _ _)
  refine ⟨i, ?_, (hsub ⟨hi.1.le, i1⟩).le, fun r hr => ?_⟩
  · have : Y' (d i) ω = Y' q ω := hc _ hi.1.le i2.le
    change f (Y' (d i) ω) = 0 ∧ g (Y' (d i) ω) = 0
    rw [this]
    exact h3 q s hqs hc
  · rw [eX]; exact lt_of_exit hs r (hr.trans i2.le)


end OMA.P_arxiv_1903_10072_R1_H1_R1_H2

theorem OMA.solution : OMA.R_arxiv_1903_10072_R1_H1_R1.H2 :=
  OMA.P_arxiv_1903_10072_R1_H1_R1_H2.fin2
