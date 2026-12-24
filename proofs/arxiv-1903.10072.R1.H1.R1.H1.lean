import OMAReductions.R_arxiv_1903_10072_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
open MeasureTheory ProbabilityTheory
open scoped NNReal Topology
open OMA.S_arxiv_1903_10072 (Time integrateTime SolvesItô exitTime payoff)
namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1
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

end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1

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
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1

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
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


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
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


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
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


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
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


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
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A functional of finitely many increments after a fixed time is independent of the past and its
law does not depend on that time. -/
theorem lawL {W : ℝ≥0 → Ω → ℝ} (hW : ∀ t, StronglyMeasurable (W t)) (hB : IsBrownianReal W P)
    {Λ : (ℝ≥0 → ℝ) → ℝ} (mΛ : Measurable Λ) {I : Finset ℝ≥0}
    (hI : ∀ w w' : ℝ≥0 → ℝ, (∀ i ∈ I, w i = w' i) → Λ w = Λ w') (q : ℝ≥0) {B : Set Ω}
    (hBm : MeasurableSet[Filtration.natural W hW q] B) :
    ∫ ω in B, Λ (fun u => W (q + u) ω - W q ω) ∂P =
      P.real B * ∫ ω, Λ (fun u => W (0 + u) ω - W 0 ω) ∂P := by
  have mp : ∀ q : ℝ≥0, Measurable fun ω => (fun u => W (q + u) ω - W q ω : ℝ≥0 → ℝ) := fun q =>
    measurable_pi_lambda _ fun u => (hW _).measurable.sub (hW _).measurable
  have ind := hB.toIsPreBrownianReal.indepFun_shift q
  have hle : Filtration.natural W hW q ≤
      MeasurableSpace.comap (fun ω (t : Set.Iic q) => W t ω) inferInstance := by
    refine iSup₂_le fun j hj => ?_
    rintro s ⟨t, ht, rfl⟩
    refine ⟨(fun x : Set.Iic q → ℝ => x ⟨j, hj⟩) ⁻¹' t, measurable_pi_apply _ ?_, rfl⟩
    exact ht
  have B' : MeasurableSet B := (Filtration.natural W hW).le q _ hBm
  let b : Ω → ℝ := B.indicator fun _ => 1
  have bm : StronglyMeasurable[Filtration.natural W hW q] b := stronglyMeasurable_const.indicator hBm
  have h3 : IndepFun (fun ω t => W (q + t) ω - W q ω) b P := by
    rw [IndepFun_iff_Indep] at ind ⊢
    exact indep_of_indep_of_le_right ind (bm.measurable.comap_le.trans hle)
  have h4 := h3.comp (φ := Λ) (ψ := id) mΛ measurable_id
  have h5 := h4.symm.integral_fun_mul_eq_mul_integral
    ((bm.mono ((Filtration.natural W hW).le q)).aestronglyMeasurable)
    ((mΛ.comp (mp q)).aestronglyMeasurable)
  have e1 : ∫ ω in B, Λ (fun u => W (q + u) ω - W q ω) ∂P =
      ∫ ω, (id ∘ b) ω * (Λ ∘ fun ω t => W (q + t) ω - W q ω) ω ∂P := by
    rw [← integral_indicator B']
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ B <;> simp [b, h]
  have e2 : ∫ ω, (id ∘ b) ω ∂P = P.real B := by
    change ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω ∂P = _
    rw [integral_indicator B', setIntegral_const, smul_eq_mul, mul_one]
  rw [e1, h5, e2]
  congr 1
  classical
  let ext : (I → ℝ) → ℝ≥0 → ℝ := fun x t => if h : t ∈ I then x ⟨t, h⟩ else 0
  have mext : Measurable ext := measurable_pi_lambda _ fun t => by
    by_cases h : t ∈ I
    · simp only [ext, dif_pos h]; exact measurable_pi_apply _
    · simp only [ext, dif_neg h]; exact measurable_const
  have key : ∀ q : ℝ≥0, ∫ ω, Λ (fun u => W (q + u) ω - W q ω) ∂P =
      ∫ x, Λ (ext x) ∂(BrownianReal.projectiveFamily I) := fun q => by
    have l := (hB.toIsPreBrownianReal.shift q).hasLaw I
    rw [← l.map_eq, integral_map l.aemeasurable 
      (show Measurable fun x => Λ (ext x) from mΛ.comp mext).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    refine hI _ _ fun i hi => ?_
    simp [ext, hi]
  exact (key q).trans (key 0).symm

end
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m}

/-- A lower bound that holds after all fixed times holds after a bounded random time. -/
theorem pass {S : Ω → ℝ≥0} {A : Ω → Prop} (hA : Ad P F S A) {R : ℝ≥0} (hR : ∀ ω, S ω ≤ R)
    {V : ℝ≥0 → Ω → ℝ} (mV : ∀ q, Measurable (V q)) {C : ℝ} (bV : ∀ q ω, |V q ω| ≤ C)
    (cV : ∀ᵐ ω ∂P, Continuous fun q => V q ω) {Z : Ω → ℝ} (iZ : Integrable Z P) {α : ℝ}
    (h : ∀ q ≤ R + 1, ∀ B : Set Ω, MeasurableSet[F q] B →
      α * P.real B - ∫ ω in B, Z ω ∂P ≤ ∫ ω in B, V q ω ∂P)
    {A' : Set Ω} (mA' : MeasurableSet A') (eA' : ∀ᵐ ω ∂P, A ω ↔ ω ∈ A') :
    α * P.real A' - ∫ ω in A', Z ω ∂P ≤ ∫ ω in A', V (S ω) ω ∂P := by
  classical
  let k : ℕ → Ω → ℕ := fun l ω => ⌈S ω * 2 ^ l⌉₊
  let q : ℕ → ℕ → ℝ≥0 := fun l j => (j : ℝ≥0) / 2 ^ l
  have p0 : ∀ l : ℕ, (0 : ℝ≥0) < 2 ^ l := fun l => by positivity
  have k1 : ∀ l ω, S ω ≤ q l (k l ω) := fun l ω => by
    simp only [q]; rw [le_div_iff₀ (p0 l)]; exact Nat.le_ceil _
  have k2 : ∀ l ω, (q l (k l ω) : ℝ) ≤ S ω + 1 / 2 ^ l := fun l ω => by
    have h1 : ((k l ω : ℕ) : ℝ≥0) ≤ S ω * 2 ^ l + 1 :=
      (Nat.ceil_lt_add_one (show 0 ≤ S ω * 2 ^ l from zero_le)).le
    have h2 : ((k l ω : ℕ) : ℝ) ≤ S ω * 2 ^ l + 1 := by exact_mod_cast h1
    have h3 : (0 : ℝ) < 2 ^ l := by positivity
    simp only [q]; push_cast
    rw [div_le_iff₀ h3, add_mul, div_mul_cancel₀ _ h3.ne']
    exact h2
  have k3 : ∀ l ω, k l ω < ⌈R * 2 ^ l⌉₊ + 1 := fun l ω =>
    Nat.lt_succ_of_le (Nat.ceil_mono (mul_le_mul_left (hR ω) _))
  have qR : ∀ l, ∀ j < ⌈R * 2 ^ l⌉₊ + 1, q l j ≤ R + 1 := fun l j hj => by
    have h1 : (j : ℝ≥0) ≤ ⌈R * 2 ^ l⌉₊ := by exact_mod_cast Nat.lt_succ_iff.mp hj
    have h2 := (Nat.ceil_lt_add_one (show 0 ≤ R * 2 ^ l from zero_le)).le
    simp only [q]
    rw [div_le_iff₀ (p0 l), add_mul, one_mul]
    refine (h1.trans h2).trans ?_
    gcongr
    exact one_le_pow₀ (by norm_num)
  -- events at the grid times
  have ev : ∀ l j, Ae P F (q l j) fun ω => A ω ∧ k l ω = j := by
    intro l j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine (hA (q l 0)).congr fun ω => ?_
      have : k l ω = 0 ↔ S ω ≤ q l 0 := by
        simp only [k, q, Nat.ceil_eq_zero, Nat.cast_zero, zero_div]
        exact ⟨fun h => by
          by_contra hc
          exact absurd h (not_le.mpr (mul_pos (not_le.mp hc) (p0 l))), fun h => by
          rw [le_antisymm h zero_le, zero_mul]⟩
      rw [this]
    · have hle : q l (j - 1) ≤ q l j := by
        simp only [q]; gcongr; exact Nat.sub_le _ _
      refine ((hA (q l j)).and ((hA (q l (j - 1))).mono hle).not).congr fun ω => ?_
      have : k l ω = j ↔ S ω ≤ q l j ∧ ¬ S ω ≤ q l (j - 1) := by
        simp only [k, q]
        rw [le_div_iff₀ (p0 l), le_div_iff₀ (p0 l), ← Nat.ceil_le, ← Nat.ceil_le]
        omega
      rw [this]
      tauto
  choose T mT eT using ev
  have step : ∀ l, α * P.real A' - ∫ ω in A', Z ω ∂P ≤
      ∫ ω in A', V (q l (k l ω)) ω ∂P := by
    intro l
    set n := ⌈R * 2 ^ l⌉₊ + 1 with hn
    have mT' : ∀ j, MeasurableSet (T l j) := fun j => F.le _ _ (mT l j)
    have dec : ∀ (G : ℕ → Ω → ℝ), (∀ j, Integrable (G j) P) →
        ∫ ω in A', G (k l ω) ω ∂P = ∑ j ∈ Finset.range n, ∫ ω in T l j, G j ω ∂P := by
      intro G iG
      rw [← integral_indicator mA']
      simp_rw [← integral_indicator (mT' _)]
      rw [← integral_finsetSum _ fun j _ => (iG j).indicator (mT' j)]
      refine integral_congr_ae ?_
      filter_upwards [eA', ae_all_iff.mpr fun j => eT l j] with ω h1 h2
      by_cases hω : ω ∈ A'
      · rw [Set.indicator_of_mem hω, Finset.sum_eq_single (k l ω)]
        · rw [Set.indicator_of_mem ((h2 _).mp ⟨h1.mpr hω, rfl⟩)]
        · intro j _ hj
          rw [Set.indicator_of_notMem]
          exact fun h3 => hj ((h2 j).mpr h3).2.symm
        · intro h3
          exact absurd (Finset.mem_range.mpr (k3 l ω)) h3
      · rw [Set.indicator_of_notMem hω, Finset.sum_eq_zero]
        intro j _
        rw [Set.indicator_of_notMem]
        exact fun h3 => hω (h1.mp ((h2 j).mpr h3).1)
    have iV : ∀ j, Integrable (V (q l j)) P := fun j => ibd (mV _) (bV _)
    have d1 := dec (fun j => V (q l j)) iV
    have d2 := dec (fun _ => Z) fun _ => iZ
    have d3 := dec (fun _ _ => (1 : ℝ)) fun _ => integrable_const _
    simp only [setIntegral_const, smul_eq_mul, mul_one] at d3
    rw [d1, d2, d3, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j hj => h _ (qR l j (Finset.mem_range.mp hj)) _ (mT l j)
  have mq : ∀ l, AEStronglyMeasurable (fun ω => A'.indicator (fun ω => V (q l (k l ω)) ω) ω) P := by
    intro l
    have : (fun ω => A'.indicator (fun ω => V (q l (k l ω)) ω) ω) =ᵐ[P]
        fun ω => ∑ j ∈ Finset.range (⌈R * 2 ^ l⌉₊ + 1), (T l j).indicator (V (q l j)) ω := by
      filter_upwards [eA', ae_all_iff.mpr fun j => eT l j] with ω h1 h2
      by_cases hω : ω ∈ A'
      · rw [Set.indicator_of_mem hω, Finset.sum_eq_single (k l ω)]
        · rw [Set.indicator_of_mem ((h2 _).mp ⟨h1.mpr hω, rfl⟩)]
        · intro j _ hj
          rw [Set.indicator_of_notMem]
          exact fun h3 => hj ((h2 j).mpr h3).2.symm
        · intro h3
          exact absurd (Finset.mem_range.mpr (k3 l ω)) h3
      · rw [Set.indicator_of_notMem hω, Finset.sum_eq_zero]
        intro j _
        rw [Set.indicator_of_notMem]
        exact fun h3 => hω (h1.mp ((h2 j).mpr h3).1)
    refine AEStronglyMeasurable.congr ?_ this.symm
    exact (Finset.measurable_sum _ fun j _ =>
      (mV _).indicator (F.le _ _ (mT l j))).aestronglyMeasurable
  have C0 : 0 ≤ C := by
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    exact (abs_nonneg _).trans (bV 0 ω)
  have lim : Filter.Tendsto (fun l => ∫ ω in A', V (q l (k l ω)) ω ∂P) Filter.atTop
      (𝓝 (∫ ω in A', V (S ω) ω ∂P)) := by
    simp_rw [← integral_indicator mA']
    refine tendsto_integral_of_dominated_convergence (fun _ => C) mq (integrable_const C) ?_ ?_
    · intro l
      refine Filter.Eventually.of_forall fun ω => ?_
      by_cases hω : ω ∈ A'
      · rw [Set.indicator_of_mem hω]; exact bV _ _
      · rw [Set.indicator_of_notMem hω]; simpa using C0
    · filter_upwards [cV] with ω cω
      by_cases hω : ω ∈ A'
      · simp only [Set.indicator_of_mem hω]
        refine (cω.tendsto (S ω)).comp ?_
        rw [tendsto_iff_dist_tendsto_zero]
        have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
        refine squeeze_zero (fun _ => dist_nonneg) (fun l => ?_) h1
        have a : (S ω : ℝ) ≤ q l (k l ω) := by exact_mod_cast k1 l ω
        rw [NNReal.dist_eq, abs_of_nonneg (by linarith), one_div_pow]
        linarith [k2 l ω]
      · simp only [Set.indicator_of_notMem hω]; exact tendsto_const_nhds
  exact ge_of_tendsto lim (Filter.Eventually.of_forall step)

end
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


theorem lipc {ψ : ℝ → ℝ} {L : ℝ} (L0 : 0 ≤ L) (h : ∀ a b, |ψ a - ψ b| ≤ L * |a - b|) :
    Continuous ψ := by
  have : LipschitzWith L.toNNReal ψ := LipschitzWith.of_dist_le_mul fun a b => by
    rw [Real.coe_toNNReal _ L0, Real.dist_eq, Real.dist_eq]; exact h a b
  exact this.continuous

/-- The Euler scheme read from the increments of a path. -/
noncomputable def yh (f g : ℝ → ℝ) (h : ℝ≥0) (y : ℝ) (w : ℝ≥0 → ℝ) : ℕ → ℝ
  | 0 => y
  | k + 1 => yh f g h y w k + f (yh f g h y w k) * (w ((k + 1 : ℕ) * h) - w (k * h)) +
      g (yh f g h y w k) * h

theorem csI {G : ℝ → ℝ} (cG : Continuous G) {u v : ℝ} (huv : u < v) :
    (∫ r in u..v, G r) ^ 2 ≤ (v - u) * ∫ r in u..v, G r ^ 2 := by
  have d : 0 < v - u := by linarith
  set c := (∫ r in u..v, G r) / (v - u) with hc
  have h1 : 0 ≤ ∫ r in u..v, (G r - c) ^ 2 :=
    intervalIntegral.integral_nonneg huv.le fun r _ => sq_nonneg _
  have i1 : IntervalIntegrable G volume u v := cG.intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun r => G r ^ 2) volume u v := (cG.pow 2).intervalIntegrable _ _
  have e : ∀ r, (G r - c) ^ 2 = (G r ^ 2 - 2 * c * G r) + c ^ 2 := fun r => by ring
  simp_rw [e] at h1
  rw [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at h1
  have e2 : c * (v - u) = ∫ r in u..v, G r := by rw [hc]; field_simp
  have h2 := mul_nonneg d.le h1
  nlinarith [e2]

theorem cerrA {K h a I : ℝ} {k : ℕ}
    (b3 : (1 + 9 * K ^ 2 * h) * a ≤ (1 + 9 * K ^ 2 * h) *
      (4 * K ^ 2 * h * ((1 + 9 * K ^ 2 * h) ^ k - 1) * I))
    (b4 : 0 ≤ K ^ 4 * h ^ 2 * I) :
    (1 + 9 * K ^ 2 * h) * a + 32 * K ^ 4 * h ^ 2 * I ≤
      4 * K ^ 2 * h * ((1 + 9 * K ^ 2 * h) ^ (k + 1) - 1) * I := by
  have e : 4 * K ^ 2 * h * ((1 + 9 * K ^ 2 * h) ^ (k + 1) - 1) * I =
      (1 + 9 * K ^ 2 * h) * (4 * K ^ 2 * h * ((1 + 9 * K ^ 2 * h) ^ k - 1) * I) +
        32 * K ^ 4 * h ^ 2 * I + 4 * (K ^ 4 * h ^ 2 * I) := by
    rw [pow_succ]; ring
  rw [e]; linarith

section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {W M X Y : ℝ≥0 → Ω → ℝ} {f g p : ℝ → ℝ} {K : ℝ}

/-- The Euler scheme that starts at a fixed time from the state at that time. -/
noncomputable def yp (f g : ℝ → ℝ) (W Y : ℝ≥0 → Ω → ℝ) (q h : ℝ≥0) (k : ℕ) (ω : Ω) : ℝ :=
  yh f g h (Y q ω) (fun u => W (q + u) ω - W q ω) k

omit m in
theorem yp_succ (q h : ℝ≥0) (k : ℕ) (ω : Ω) : yp f g W Y q h (k + 1) ω =
    yp f g W Y q h k ω + f (yp f g W Y q h k ω) * (W (q + (k + 1 : ℕ) * h) ω - W (q + k * h) ω) +
      g (yp f g W Y q h k ω) * h := by
  simp only [yp, yh]; ring

theorem Dt.Y2 (D : Dt P F W M X Y f g p K) (t : ℝ≥0) : MemLp (Y t) 2 P := by
  have cg : Continuous g := lipc (zero_le_one.trans D.K1) D.lg
  have hj := ju D.cY D.Ym
  have m1 : Measurable fun ω => ∫ r in (0 : ℝ)..t, g (Y r.toNNReal ω) :=
    tiM (G := fun r ω => g (Y r.toNNReal ω)) (cg.measurable.comp hj) _ _
  have h1 : MemLp (fun ω => ∫ r in (0 : ℝ)..t, g (Y r.toNNReal ω)) 2 P :=
    MemLp.of_bound m1.aestronglyMeasurable (K * (t - 0)) (Filter.Eventually.of_forall fun ω =>
      tib t.2 fun r => D.bg _)
  have e : Y t = fun ω => M t ω + ∫ r in (0 : ℝ)..t, g (Y r.toNNReal ω) := funext (D.hM t)
  rw [e]
  exact (D.dM.N2 t).add h1

omit [IsProbabilityMeasure P] in
theorem Dt.Wm (D : Dt P F W M X Y f g p K) (t : ℝ≥0) : Measurable (W t) :=
  ((D.dW.aW t).mono (F.le t)).measurable

theorem Dt.ypa (D : Dt P F W M X Y f g p K) (q h : ℝ≥0) (k : ℕ) :
    AEStronglyMeasurable[F (q + k * h)] (yp f g W Y q h k) P ∧ MemLp (yp f g W Y q h k) 2 P ∧
      Measurable (yp f g W Y q h k) := by
  have K0 : 0 ≤ K := zero_le_one.trans D.K1
  have cf := lipc K0 D.lf
  have cg := lipc K0 D.lg
  induction k with
  | zero =>
    have e : yp f g W Y q h 0 = Y q := rfl
    rw [e]
    exact ⟨(D.aY q).mono (F.mono le_self_add), D.Y2 q, D.Ym q⟩
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hle := gm q h (Nat.le_succ k)
    have e : yp f g W Y q h (k + 1) = fun ω => yp f g W Y q h k ω + f (yp f g W Y q h k ω) *
        (W (q + (k + 1 : ℕ) * h) ω - W (q + k * h) ω) + g (yp f g W Y q h k ω) * h :=
      funext fun ω => yp_succ q h k ω
    have m1 : Measurable fun ω => W (q + (k + 1 : ℕ) * h) ω - W (q + k * h) ω :=
      (D.Wm _).sub (D.Wm _)
    have DW : MemLp (fun ω => W (q + (k + 1 : ℕ) * h) ω - W (q + k * h) ω) 2 P :=
      (D.dW.W2 _).sub (D.dW.W2 _)
    have b1 : MemLp (fun ω => f (yp f g W Y q h k ω) *
        (W (q + (k + 1 : ℕ) * h) ω - W (q + k * h) ω)) 2 P := by
      refine MemLp.of_le_mul (c := K) DW ((cf.measurable.comp h3).mul m1).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (D.bf _) (norm_nonneg _)
    have b2 : MemLp (fun ω => g (yp f g W Y q h k ω) * h) 2 P := by
      refine MemLp.of_bound ((cg.measurable.comp h3).mul_const _).aestronglyMeasurable (K * h)
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ (h : ℝ) from h.2)]
      exact mul_le_mul_of_nonneg_right (D.bg _) h.2
    rw [e]
    refine ⟨?_, (h2.add b1).add b2, (h3.add ((cf.measurable.comp h3).mul m1)).add
      ((cg.measurable.comp h3).mul_const _)⟩
    have h1' := h1.mono (F.mono hle)
    exact (h1'.add ((cf.comp_aestronglyMeasurable h1').mul ((D.dW.aW _).aestronglyMeasurable.sub
      ((D.dW.aW _).aestronglyMeasurable.mono (F.mono hle))))).add
      ((cg.comp_aestronglyMeasurable h1').mul aestronglyMeasurable_const)

/-- A Lipschitz coefficient at the state against its value at an approximation. -/
theorem Dt.coef (D : Dt P F W M X Y f g p K) {ψ : ℝ → ℝ} {L : ℝ} (L0 : 0 ≤ L)
    (lψ : ∀ a b, |ψ a - ψ b| ≤ L * |a - b|) {u v : ℝ≥0} (huv : u ≤ v) (h1 : (v : ℝ) - u ≤ 1)
    {w : Ω → ℝ} (hw : AEStronglyMeasurable[F u] w P) (wm : Measurable w)
    (w01 : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1) {y : Ω → ℝ} (ym : Measurable y) (y2 : MemLp y 2 P) :
    Integrable (fun ω => w ω * ∫ r in (u : ℝ)..v, (ψ (Y r.toNNReal ω) - ψ (y ω)) ^ 2) P ∧
    ∫ ω, w ω * (∫ r in (u : ℝ)..v, (ψ (Y r.toNNReal ω) - ψ (y ω)) ^ 2) ∂P ≤
      2 * (L ^ 2 * (4 * K ^ 2 * ((v : ℝ) - u) * ∫ ω, w ω ∂P) * ((v : ℝ) - u)) +
      2 * L ^ 2 * ((v : ℝ) - u) * ∫ ω, w ω * (Y u ω - y ω) ^ 2 ∂P := by
  have cψ := lipc L0 lψ
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  have hj := ju D.cY D.Ym
  have wb : ∀ ω, |w ω| ≤ 1 := fun ω => by rw [abs_of_nonneg (w01 ω).1]; exact (w01 ω).2
  obtain ⟨a1, a2⟩ := D.fz L0 lψ huv h1 hw wm w01
  have a3 : Integrable (fun ω => w ω * (Y u ω - y ω) ^ 2) P :=
    bmul (aef hw) wb ((D.Y2 u).sub y2).integrable_sq
  have mG : Measurable fun ω => ∫ r in (u : ℝ)..v, (ψ (Y r.toNNReal ω) - ψ (y ω)) ^ 2 :=
    tiM (G := fun r ω => (ψ (Y r.toNNReal ω) - ψ (y ω)) ^ 2)
      (((cψ.measurable.comp hj).sub (cψ.measurable.comp (ym.comp measurable_snd))).pow_const 2) _ _
  have cr : ∀ ω, Continuous fun r : ℝ => ψ (Y r.toNNReal ω) := fun ω =>
    cψ.comp ((D.cY ω).comp continuous_real_toNNReal)
  have pt : ∀ ω, w ω * (∫ r in (u : ℝ)..v, (ψ (Y r.toNNReal ω) - ψ (y ω)) ^ 2) ≤
      2 * (w ω * ∫ r in (u : ℝ)..v, (ψ (Y r.toNNReal ω) - ψ (Y u ω)) ^ 2) +
        2 * L ^ 2 * ((v : ℝ) - u) * (w ω * (Y u ω - y ω) ^ 2) := fun ω => by
    have i1 : IntervalIntegrable (fun r : ℝ => (ψ (Y r.toNNReal ω) - ψ (y ω)) ^ 2) volume u v :=
      (((cr ω).sub continuous_const).pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun r : ℝ => (ψ (Y r.toNNReal ω) - ψ (Y u ω)) ^ 2) volume u v :=
      (((cr ω).sub continuous_const).pow 2).intervalIntegrable _ _
    have h3 : (ψ (Y u ω) - ψ (y ω)) ^ 2 ≤ L ^ 2 * (Y u ω - y ω) ^ 2 := by
      rw [← sq_abs, ← sq_abs (Y u ω - y ω), ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (lψ _ _) 2
    have h2 : (∫ r in (u : ℝ)..v, (ψ (Y r.toNNReal ω) - ψ (y ω)) ^ 2) ≤
        ∫ r in (u : ℝ)..v, (2 * (ψ (Y r.toNNReal ω) - ψ (Y u ω)) ^ 2 + 2 * (L ^ 2 * (Y u ω - y ω) ^ 2)) := by
      refine intervalIntegral.integral_mono_on huv' i1 ((i2.const_mul 2).add intervalIntegrable_const)
        fun r _ => ?_
      nlinarith [sq_nonneg ((ψ (Y r.toNNReal ω) - ψ (Y u ω)) - (ψ (Y u ω) - ψ (y ω)))]
    rw [intervalIntegral.integral_add (i2.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h2
    have := mul_le_mul_of_nonneg_left h2 (w01 ω).1
    linarith
  have ir : Integrable (fun ω => 2 * (w ω * ∫ r in (u : ℝ)..v, (ψ (Y r.toNNReal ω) - ψ (Y u ω)) ^ 2) +
        2 * L ^ 2 * ((v : ℝ) - u) * (w ω * (Y u ω - y ω) ^ 2)) P :=
    (a1.const_mul 2).add (a3.const_mul _)
  have il : Integrable (fun ω => w ω * ∫ r in (u : ℝ)..v, (ψ (Y r.toNNReal ω) - ψ (y ω)) ^ 2) P := by
    refine ir.mono' (wm.mul mG).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (w01 ω).1
      (intervalIntegral.integral_nonneg huv' fun r _ => sq_nonneg _))]
    exact pt ω
  refine ⟨il, (integral_mono il ir pt).trans ?_⟩
  rw [integral_add (a1.const_mul 2) (a3.const_mul _), integral_const_mul, integral_const_mul]
  linarith

set_option maxHeartbeats 1000000 in
/-- The error of the Euler scheme. -/
theorem Dt.cerr (D : Dt P F W M X Y f g p K) (q : ℝ≥0) {h : ℝ≥0} (h0 : 0 < h) (h1 : h ≤ 1)
    {w : Ω → ℝ} (hw : AEStronglyMeasurable[F q] w P) (wm : Measurable w)
    (w01 : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1) (k : ℕ) :
    ∫ ω, w ω * (Y (q + k * h) ω - yp f g W Y q h k ω) ^ 2 ∂P ≤
      4 * K ^ 2 * h * ((1 + 9 * K ^ 2 * h) ^ k - 1) * ∫ ω, w ω ∂P := by
  have K1 := D.K1
  have K0 : 0 < K := by linarith
  have cf := lipc K0.le D.lf
  have cg := lipc K0.le D.lg
  have h0' : (0 : ℝ) < h := h0
  have h1' : (h : ℝ) ≤ 1 := by exact_mod_cast h1
  have wb : ∀ ω, |w ω| ≤ 1 := fun ω => by rw [abs_of_nonneg (w01 ω).1]; exact (w01 ω).2
  have I0 : 0 ≤ ∫ ω, w ω ∂P := integral_nonneg fun ω => (w01 ω).1
  induction k with
  | zero => simp [yp, yh]
  | succ k ih =>
    obtain ⟨y1, y2, y3⟩ := D.ypa q h k
    set y := yp f g W Y q h k with hy
    set u : ℝ≥0 := q + k * h with hu
    set v : ℝ≥0 := q + (k + 1 : ℕ) * h with hv
    have huv : u ≤ v := gm q h (Nat.le_succ k)
    have d : (v : ℝ) - u = h := by rw [hv, hu]; push_cast; ring
    have hw' : AEStronglyMeasurable[F u] w P := hw.mono (F.mono le_self_add)
    set a := ∫ ω, w ω * (Y u ω - y ω) ^ 2 ∂P with ha
    set I := ∫ ω, w ω ∂P with hI
    obtain ⟨f1, f2⟩ := D.coef K0.le D.lf huv (by rw [d]; exact h1') hw' wm w01 y3 y2
    obtain ⟨g1, g2⟩ := D.coef K0.le D.lg huv (by rw [d]; exact h1') hw' wm w01 y3 y2
    rw [d] at f2 g2
    have S2 : MemLp (fun ω => Y u ω - y ω) 2 P := (D.Y2 u).sub y2
    have st := step D.dW D.dM K0 D.cY D.Ym huv hw' wb (S := fun ω => Y u ω - y ω)
      ((D.aY u).sub y1) S2 (φ := fun ω => f (y ω)) (cf.comp_aestronglyMeasurable y1) fun ω => D.bf _
    let Z : Ω → ℝ := fun ω => Y u ω - y ω + (M v ω - M u ω - f (y ω) * (W v ω - W u ω))
    let G : Ω → ℝ := fun ω => ∫ r in (u : ℝ)..v, (g (Y r.toNNReal ω) - g (y ω)) ^ 2
    have Z2 : MemLp Z 2 P := by
      have DW : MemLp (fun ω => W v ω - W u ω) 2 P := (D.dW.W2 _).sub (D.dW.W2 _)
      have b1 : MemLp (fun ω => f (y ω) * (W v ω - W u ω)) 2 P := by
        refine MemLp.of_le_mul (c := K) DW ((cf.measurable.comp y3).mul
          ((D.Wm v).sub (D.Wm u))).aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (D.bf _) (norm_nonneg _)
      exact S2.add (((D.dM.N2 v).sub (D.dM.N2 u)).sub b1)
    have iZ : Integrable (fun ω => w ω * Z ω ^ 2) P := bmul wm.aestronglyMeasurable wb Z2.integrable_sq
    have e : ∀ ω, Y v ω - yp f g W Y q h (k + 1) ω = Z ω + ∫ r in (u : ℝ)..v, (g (Y r.toNNReal ω) - g (y ω)) := by
      intro ω
      rw [yp_succ, intervalIntegral.integral_sub (D.gi ω _ _) intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, d]
      have := D.dY ω u v
      simp only [Z]
      linarith
    have pt : ∀ ω, w ω * (Y v ω - yp f g W Y q h (k + 1) ω) ^ 2 ≤
        (1 + (h : ℝ)) * (w ω * Z ω ^ 2) + 2 * (w ω * G ω) := fun ω => by
      rw [e]
      have cG : Continuous fun r : ℝ => g (Y r.toNNReal ω) - g (y ω) :=
        (cg.comp ((D.cY ω).comp continuous_real_toNNReal)).sub continuous_const
      have cs := csI cG (show (u : ℝ) < v by linarith)
      rw [d] at cs
      set b := ∫ r in (u : ℝ)..v, (g (Y r.toNNReal ω) - g (y ω))
      have G0 : 0 ≤ G ω := intervalIntegral.integral_nonneg (by linarith) fun r _ => sq_nonneg _
      have cs' : b ^ 2 ≤ h * G ω := cs
      have h3 : (Z ω + b) ^ 2 ≤ (1 + h) * Z ω ^ 2 + 2 * G ω := by
        have h4 : 2 * Z ω * b ≤ h * Z ω ^ 2 + G ω := by
          have h5 : 0 ≤ (h * Z ω - b) ^ 2 := sq_nonneg _
          have h6 : h * (2 * Z ω * b) ≤ h * (h * Z ω ^ 2 + G ω) := by nlinarith
          exact le_of_mul_le_mul_left h6 h0'
        have h7 : b ^ 2 ≤ G ω := cs'.trans (by nlinarith)
        nlinarith
      have := mul_le_mul_of_nonneg_left h3 (w01 ω).1
      linarith
    have ir : Integrable (fun ω => (1 + (h : ℝ)) * (w ω * Z ω ^ 2) + 2 * (w ω * G ω)) P :=
      (iZ.const_mul _).add (g1.const_mul 2)
    have il : Integrable (fun ω => w ω * (Y v ω - yp f g W Y q h (k + 1) ω) ^ 2) P :=
      bmul wm.aestronglyMeasurable wb ((D.Y2 v).sub (D.ypa q h (k + 1)).2.1).integrable_sq
    have key := integral_mono il ir pt
    rw [integral_add (iZ.const_mul _) (g1.const_mul 2), integral_const_mul, integral_const_mul] at key
    have st' : ∫ ω, w ω * Z ω ^ 2 ∂P = a +
        ∫ ω, w ω * (∫ r in (u : ℝ)..v, (f (Y r.toNNReal ω) - f (y ω)) ^ 2) ∂P := st
    have g2' : ∫ ω, w ω * G ω ∂P ≤ 2 * (K ^ 2 * (4 * K ^ 2 * h * I) * h) + 2 * K ^ 2 * h * a := g2
    rw [st'] at key
    have a0 : 0 ≤ a := integral_nonneg fun ω => mul_nonneg (w01 ω).1 (sq_nonneg _)
    set T := 2 * (K ^ 2 * (4 * K ^ 2 * (h : ℝ) * I) * h) + 2 * K ^ 2 * h * a with hT
    have T0 : 0 ≤ T := by positivity
    have b1 : ∫ ω, w ω * (Y v ω - yp f g W Y q h (k + 1) ω) ^ 2 ∂P ≤ (1 + h) * a + 4 * T := by
      refine key.trans ?_
      have c1 := mul_le_mul_of_nonneg_left f2 (show (0 : ℝ) ≤ 1 + h by linarith)
      have c2 : (h : ℝ) * T ≤ T := mul_le_of_le_one_left T0 h1'
      linarith
    refine b1.trans ?_
    have K2 : 1 ≤ K ^ 2 := one_le_pow₀ K1
    have b2 : (1 + (h : ℝ)) * a + 4 * T ≤ (1 + 9 * K ^ 2 * h) * a + 32 * K ^ 4 * h ^ 2 * I := by
      have : (h : ℝ) * a ≤ K ^ 2 * h * a := by
        have := mul_le_mul_of_nonneg_right K2 (mul_nonneg h0'.le a0)
        linarith
      have e : (1 + 9 * K ^ 2 * (h : ℝ)) * a + 32 * K ^ 4 * h ^ 2 * I =
          a + 4 * T + K ^ 2 * h * a := by rw [hT]; ring
      rw [e]; linarith
    refine b2.trans ?_
    have b3 := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ 1 + 9 * K ^ 2 * h by positivity)
    have b4 : 0 ≤ K ^ 4 * (h : ℝ) ^ 2 * I := by positivity
    exact cerrA b3 b4

end
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {W M X Y : ℝ≥0 → Ω → ℝ} {f g p : ℝ → ℝ} {K : ℝ}

theorem powe {K h : ℝ} (h0 : 0 ≤ h) {n k : ℕ} (hk : k ≤ n) (hn : n * h ≤ 1) :
    (1 + 9 * K ^ 2 * h) ^ k ≤ Real.exp (9 * K ^ 2) := by
  have a : 0 ≤ 9 * K ^ 2 * h := by positivity
  have b : 1 + 9 * K ^ 2 * h ≤ Real.exp (9 * K ^ 2 * h) := by
    linarith [Real.add_one_le_exp (9 * K ^ 2 * h)]
  calc (1 + 9 * K ^ 2 * h) ^ k ≤ (Real.exp (9 * K ^ 2 * h)) ^ k := pow_le_pow_left₀ (by linarith) b k
    _ = Real.exp (k * (9 * K ^ 2 * h)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (9 * K ^ 2) := by
      apply Real.exp_le_exp.mpr
      have h1 : (k : ℝ) * h ≤ 1 := by
        have : (k : ℝ) ≤ n := by exact_mod_cast hk
        nlinarith
      nlinarith [sq_nonneg K]

/-- The mean square distance of the sign rule from the approximate rule. -/
noncomputable def Er (p φ : ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ) (y : ℕ → Ω → ℝ) (q h : ℝ≥0) (j : ℕ) (ω : Ω) : ℝ :=
  ∫ r in ((q + j * h : ℝ≥0) : ℝ)..((q + (j + 1 : ℕ) * h : ℝ≥0) : ℝ), (p (Y r.toNNReal ω) - φ (y j ω)) ^ 2

noncomputable def Zr (p φ : ℝ → ℝ) (Y : ℝ≥0 → Ω → ℝ) (a b : ℝ) (ω : Ω) : ℝ :=
  ∫ r in a..b, (p (Y r.toNNReal ω) - φ (Y r.toNNReal ω)) ^ 2

theorem bI {G : ℝ → ℝ} (hG : Measurable G) {C : ℝ} (hC : ∀ r, |G r| ≤ C) (a b : ℝ) :
    IntervalIntegrable G volume a b :=
  (intervalIntegrable_const (c := C)).mono_fun' hG.aestronglyMeasurable
    (Filter.Eventually.of_forall fun r => hC r)

theorem sq4 {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |(a - b) ^ 2| ≤ 4 := by
  have h1 := abs_le.mp ha
  have h2 := abs_le.mp hb
  rw [abs_of_nonneg (sq_nonneg _)]
  nlinarith

omit [IsProbabilityMeasure P] in
theorem Dt.bp (D : Dt P F W M X Y f g p K) (y : ℝ) : |p y| ≤ 1 := by
  rcases D.hp y with h | h <;> rw [h] <;> norm_num

omit [IsProbabilityMeasure P] in
theorem Dt.ErM (D : Dt P F W M X Y f g p K) {φ : ℝ → ℝ} (cφ : Continuous φ) (bφ : ∀ y, |φ y| ≤ 1)
    {y : ℕ → Ω → ℝ} (ym : ∀ j, Measurable (y j)) (q h : ℝ≥0) (j : ℕ) :
    Measurable (Er p φ Y y q h j) ∧ ∀ ω, 0 ≤ Er p φ Y y q h j ω ∧ Er p φ Y y q h j ω ≤ 4 * h := by
  have hj := ju D.cY D.Ym
  have le := gm q h (Nat.le_succ j)
  have le' : ((q + j * h : ℝ≥0) : ℝ) ≤ ((q + (j + 1 : ℕ) * h : ℝ≥0) : ℝ) := by exact_mod_cast le
  refine ⟨tiM (G := fun r ω => (p (Y r.toNNReal ω) - φ (y j ω)) ^ 2)
    (((D.dX.cm.comp hj).sub (cφ.measurable.comp ((ym j).comp measurable_snd))).pow_const 2) _ _,
    fun ω => ⟨intervalIntegral.integral_nonneg le' fun r _ => sq_nonneg _, ?_⟩⟩
  have := tib le' (q := fun r : ℝ => (p (Y r.toNNReal ω) - φ (y j ω)) ^ 2) (C := 4)
    fun r => sq4 (D.bp _) (bφ _)
  refine (le_abs_self _).trans (this.trans (le_of_eq ?_))
  push_cast; ring

omit [IsProbabilityMeasure P] in
theorem Dt.ZrM (D : Dt P F W M X Y f g p K) {φ : ℝ → ℝ} (cφ : Continuous φ) (bφ : ∀ y, |φ y| ≤ 1)
    {a b : ℝ} (hab : a ≤ b) : Measurable (Zr p φ Y a b) ∧
      ∀ ω, 0 ≤ Zr p φ Y a b ω ∧ |Zr p φ Y a b ω| ≤ 4 * (b - a) := by
  have hj := ju D.cY D.Ym
  exact ⟨tiM (G := fun r ω => (p (Y r.toNNReal ω) - φ (Y r.toNNReal ω)) ^ 2)
    (((D.dX.cm.comp hj).sub (cφ.measurable.comp hj)).pow_const 2) _ _,
    fun ω => ⟨intervalIntegral.integral_nonneg hab fun r _ => sq_nonneg _,
      tib hab fun r => sq4 (D.bp _) (bφ _)⟩⟩

omit [IsProbabilityMeasure P] in
theorem Dt.pYm (D : Dt P F W M X Y f g p K) (ω : Ω) : Measurable fun r : ℝ => p (Y r.toNNReal ω) :=
  D.dX.cm.comp ((D.cY ω).comp continuous_real_toNNReal).measurable

/-- The central bound. -/
theorem Dt.cen (D : Dt P F W M X Y f g p K) {φ : ℝ → ℝ} {L : ℝ} (L0 : 0 ≤ L)
    (lφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (bφ : ∀ y, |φ y| ≤ 1) (q : ℝ≥0) {h : ℝ≥0} (h0 : 0 < h)
    {n : ℕ} (hn : (n : ℝ) * h ≤ 1) (h1 : h ≤ 1)
    {w : Ω → ℝ} (hw : AEStronglyMeasurable[F q] w P) (wm : Measurable w)
    (w01 : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1) :
    ∑ j ∈ Finset.range n, ∫ ω, w ω * Er p φ Y (yp f g W Y q h) q h j ω ∂P ≤
      2 * ∫ ω, w ω * Zr p φ Y q (q + n * h : ℝ≥0) ω ∂P +
        16 * L ^ 2 * K ^ 2 * Real.exp (9 * K ^ 2) * h * ∫ ω, w ω ∂P := by
  have cφ := lipc L0 lφ
  have wb : ∀ ω, |w ω| ≤ 1 := fun ω => by rw [abs_of_nonneg (w01 ω).1]; exact (w01 ω).2
  have I0 : 0 ≤ ∫ ω, w ω ∂P := integral_nonneg fun ω => (w01 ω).1
  have h0' : (0 : ℝ) < h := h0
  have h1' : (h : ℝ) ≤ 1 := by exact_mod_cast h1
  set I := ∫ ω, w ω ∂P with hI
  set e := Real.exp (9 * K ^ 2) with he
  have wa := wm.aestronglyMeasurable (μ := P)
  have iZ : ∀ a b : ℝ, a ≤ b → Integrable (fun ω => w ω * Zr p φ Y a b ω) P := fun a b hab =>
    bmul wa wb (ibd (D.ZrM cφ bφ hab).1 fun ω => ((D.ZrM cφ bφ hab).2 ω).2)
  let t : ℕ → ℝ := fun j => ((q + j * h : ℝ≥0) : ℝ)
  have tm : ∀ j, t j ≤ t (j + 1) := fun j => by
    have := gm q h (Nat.le_succ j)
    exact_mod_cast this
  have each : ∀ j ∈ Finset.range n, ∫ ω, w ω * Er p φ Y (yp f g W Y q h) q h j ω ∂P ≤
      2 * ∫ ω, w ω * Zr p φ Y (t j) (t (j + 1)) ω ∂P + 16 * L ^ 2 * K ^ 2 * e * (h : ℝ) ^ 2 * I := by
    intro j hj
    have hj' := (Finset.mem_range.mp hj).le
    obtain ⟨y1, y2, y3⟩ := D.ypa q h j
    have d : ((q + (j + 1 : ℕ) * h : ℝ≥0) : ℝ) - ((q + j * h : ℝ≥0) : ℝ) = h := by push_cast; ring
    obtain ⟨c1, c2⟩ := D.coef L0 lφ (gm q h (Nat.le_succ j)) (by rw [d]; exact h1')
      (hw.mono (F.mono le_self_add)) wm w01 y3 y2
    rw [d] at c2
    have c3 := D.cerr q h0 h1 hw wm w01 j
    have c4 := powe (K := K) h0'.le hj' hn
    have iE : Integrable (fun ω => w ω * Er p φ Y (yp f g W Y q h) q h j ω) P := by
      obtain ⟨m1, m2⟩ := D.ErM cφ bφ (fun j => (D.ypa q h j).2.2) q h j
      exact bmul wa wb (ibd m1 (C := 4 * h) fun ω => by
        rw [abs_of_nonneg (m2 ω).1]; exact (m2 ω).2)
    have pt : ∀ ω, w ω * Er p φ Y (yp f g W Y q h) q h j ω ≤
        2 * (w ω * Zr p φ Y (t j) (t (j + 1)) ω) + 2 * (w ω * ∫ r in ((q + j * h : ℝ≥0) : ℝ)..((q + (j + 1 : ℕ) * h : ℝ≥0) : ℝ), (φ (Y r.toNNReal ω) - φ (yp f g W Y q h j ω)) ^ 2) := fun ω => by
      have cr : Measurable fun r : ℝ => φ (Y r.toNNReal ω) :=
        (cφ.comp ((D.cY ω).comp continuous_real_toNNReal)).measurable
      have i1 := bI (((D.pYm ω).sub_const (φ (yp f g W Y q h j ω))).pow_const 2)
        (fun r => sq4 (D.bp _) (bφ _)) (t j) (t (j + 1))
      have i2 : IntervalIntegrable (fun r : ℝ => (p (Y r.toNNReal ω) - φ (Y r.toNNReal ω)) ^ 2)
        volume (t j) (t (j + 1)) := bI (((D.pYm ω).sub cr).pow_const 2)
        (fun r => sq4 (D.bp _) (bφ _)) (t j) (t (j + 1))
      have i3 := bI ((cr.sub_const (φ (yp f g W Y q h j ω))).pow_const 2)
        (fun r => sq4 (bφ _) (bφ _)) (t j) (t (j + 1))
      have := intervalIntegral.integral_mono_on (tm j) i1 ((i2.const_mul 2).add (i3.const_mul 2))
        fun r _ => by
          nlinarith [sq_nonneg ((p (Y r.toNNReal ω) - φ (Y r.toNNReal ω)) -
            (φ (Y r.toNNReal ω) - φ (yp f g W Y q h j ω)))]
      have e1 := intervalIntegral.integral_add (i2.const_mul 2) (i3.const_mul 2)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at e1
      have h3 := mul_le_mul_of_nonneg_left this (w01 ω).1
      rw [e1] at h3
      refine h3.trans (le_of_eq ?_)
      simp only [Zr, t]; ring
    have h5 := integral_mono iE (((iZ _ _ (tm j)).const_mul 2).add (c1.const_mul 2)) pt
    have e2 := integral_add ((iZ _ _ (tm j)).const_mul 2) (c1.const_mul 2)
    rw [integral_const_mul, integral_const_mul] at e2
    refine h5.trans (e2.le.trans ?_)
    have L2 : 0 ≤ 2 * L ^ 2 * (h : ℝ) := by positivity
    have c5 : ∫ ω, w ω * (Y (q + j * h) ω - yp f g W Y q h j ω) ^ 2 ∂P ≤ 4 * K ^ 2 * h * (e - 1) * I := by
      refine c3.trans ?_
      gcongr
    have c6 := mul_le_mul_of_nonneg_left c5 L2
    have e3 : 2 * (2 * (L ^ 2 * (4 * K ^ 2 * (h : ℝ) * I) * h) + 2 * L ^ 2 * h * (4 * K ^ 2 * h * (e - 1) * I)) =
      16 * L ^ 2 * K ^ 2 * e * (h : ℝ) ^ 2 * I := by ring
    linarith
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← integral_finsetSum _ fun j _ => iZ _ _ (tm j)]
  have e4 : ∀ ω, ∑ j ∈ Finset.range n, w ω * Zr p φ Y (t j) (t (j + 1)) ω =
      w ω * Zr p φ Y q (q + n * h : ℝ≥0) ω := fun ω => by
    have cr : Measurable fun r : ℝ => φ (Y r.toNNReal ω) :=
      (cφ.comp ((D.cY ω).comp continuous_real_toNNReal)).measurable
    rw [← Finset.mul_sum]
    simp only [Zr]
    have ii : ∀ j : ℕ, IntervalIntegrable (fun r : ℝ => (p (Y r.toNNReal ω) - φ (Y r.toNNReal ω)) ^ 2)
        volume (t j) (t (j + 1)) := fun j =>
      bI (((D.pYm ω).sub cr).pow_const 2) (fun r => sq4 (D.bp _) (bφ _)) (t j) (t (j + 1))
    rw [intervalIntegral.sum_integral_adjacent_intervals fun j _ => ii j]
    simp [t]
  simp_rw [e4]
  have e5 : (n : ℝ) * (16 * L ^ 2 * K ^ 2 * e * (h : ℝ) ^ 2 * I) =
      (n * h) * (16 * L ^ 2 * K ^ 2 * e * h * I) := by ring
  rw [e5]
  have pos : 0 ≤ 16 * L ^ 2 * K ^ 2 * e * h * I := by positivity
  nlinarith

end
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


/-- The tube cut-off on finitely many points. -/
noncomputable def rh (B x : ℝ) : ℝ := max 0 ((|x| - 2 * B) / B)

noncomputable def Qn (B : ℝ) (N : ℕ) (v : ℕ → ℝ) : ℝ :=
  max 0 (1 - ∑ k ∈ Finset.range (N + 1), rh B (v k))

theorem rh0 (B x : ℝ) : 0 ≤ rh B x := le_max_left _ _

theorem rhL {B : ℝ} (hB : 0 < B) (x y : ℝ) : |rh B x - rh B y| ≤ |x - y| / B := by
  unfold rh
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  have e : (|x| - 2 * B) / B - (|y| - 2 * B) / B = (|x| - |y|) / B := by ring
  rw [sub_self, abs_zero, e, abs_div, abs_of_pos hB]
  refine max_le (by positivity) ?_
  exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le _ _) hB.le

theorem Qn01 (B : ℝ) (N : ℕ) (v : ℕ → ℝ) : 0 ≤ Qn B N v ∧ Qn B N v ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.range (N + 1)) => rh0 B (v k)])⟩

theorem Qn1 {B : ℝ} (hB : 0 < B) {N : ℕ} {v : ℕ → ℝ} (h : ∀ k ≤ N, |v k| ≤ 2 * B) : Qn B N v = 1 := by
  have : ∑ k ∈ Finset.range (N + 1), rh B (v k) = 0 := Finset.sum_eq_zero fun k hk => by
    unfold rh
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg
      (by linarith [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]) hB.le)
  rw [Qn, this]; norm_num

theorem Qn0 {B : ℝ} (hB : 0 < B) {N : ℕ} {v : ℕ → ℝ} {k : ℕ} (hk : k ≤ N) (h : 3 * B ≤ |v k|) :
    Qn B N v = 0 := by
  have h1 : 1 ≤ rh B (v k) := by
    unfold rh
    refine le_max_of_le_right ?_
    rw [le_div_iff₀ hB]; linarith
  have h2 := Finset.single_le_sum (f := fun k => rh B (v k)) (fun k _ => rh0 B (v k))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  unfold Qn
  exact max_eq_left (by linarith)

theorem QnL {B : ℝ} (hB : 0 < B) (N : ℕ) (v v' : ℕ → ℝ) :
    |Qn B N v - Qn B N v'| ≤ ∑ k ∈ Finset.range (N + 1), |v k - v' k| / B := by
  unfold Qn
  refine (abs_max_sub_max_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (Finset.sum_nonneg fun k _ => by positivity) ?_
  rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_sub_comm (v k)]
  exact rhL hB _ _

theorem Qnc {T : Type} [TopologicalSpace T] {B : ℝ} {N : ℕ} {v : T → ℕ → ℝ}
    (h : ∀ k, Continuous fun t => v t k) : Continuous fun t => Qn B N (v t) := by
  unfold Qn rh
  exact continuous_const.max (continuous_const.sub (continuous_finsetSum _ fun k _ =>
    continuous_const.max (((h k).abs.sub continuous_const).div_const _)))

theorem Qnm {T : Type} [MeasurableSpace T] {B : ℝ} {N : ℕ} {v : T → ℕ → ℝ}
    (h : ∀ k, Measurable fun t => v t k) : Measurable fun t => Qn B N (v t) := by
  unfold Qn rh
  exact measurable_const.max (measurable_const.sub (Finset.measurable_sum _ fun k _ =>
    measurable_const.max (((h k).abs.sub measurable_const).div_const _)))

/-- The functional of the path of the driver that replaces the gain. -/
noncomputable def Lm (f g φ : ℝ → ℝ) (ψ : ℝ≥0 → ℝ) (B s : ℝ) (N J : ℕ) (h : ℝ≥0) (y : ℝ)
    (w : ℝ≥0 → ℝ) : ℝ :=
  Qn B (2 * N) (fun k => ∑ j ∈ Finset.range (k * J), φ (yh f g h y w j) *
      (w ((j + 1 : ℕ) * h) - w (j * h)) - ψ (k * (J * h))) *
    (1 / 2 - s * ∑ j ∈ Finset.Ico (N * J) (2 * N * J), φ (yh f g h y w j) * h)

theorem yhm {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (h : ℝ≥0) (y : ℝ) (k : ℕ) :
    Measurable fun w : ℝ≥0 → ℝ => yh f g h y w k := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    exact (ih.add ((cf.measurable.comp ih).mul ((measurable_pi_apply _).sub (measurable_pi_apply _)))).add
      ((cg.measurable.comp ih).mul_const _)

theorem yhI {f g : ℝ → ℝ} (h : ℝ≥0) (y : ℝ) {n : ℕ} {w w' : ℝ≥0 → ℝ}
    (e : ∀ j ≤ n, w (j * h) = w' (j * h)) (k : ℕ) (hk : k ≤ n) : yh f g h y w k = yh f g h y w' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [yh]
    rw [ih (by omega), e _ hk, e k (by omega)]

theorem Lmm {f g φ : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (cφ : Continuous φ)
    (ψ : ℝ≥0 → ℝ) (B s : ℝ) (N J : ℕ) (h : ℝ≥0) (y : ℝ) : Measurable (Lm f g φ ψ B s N J h y) := by
  have m := yhm cf cg h y
  unfold Lm
  refine (Qnm fun k => ?_).mul (measurable_const.sub (measurable_const.mul
    (Finset.measurable_sum _ fun j _ => (cφ.measurable.comp (m j)).mul_const _)))
  exact (Finset.measurable_sum _ fun j _ => (cφ.measurable.comp (m j)).mul
    ((measurable_pi_apply _).sub (measurable_pi_apply _))).sub_const _

theorem LmI (f g φ : ℝ → ℝ) (ψ : ℝ≥0 → ℝ) (B s : ℝ) (N J : ℕ) (h : ℝ≥0) (y : ℝ)
    (w w' : ℝ≥0 → ℝ) (e : ∀ j ≤ 2 * N * J, w (j * h) = w' (j * h)) :
    Lm f g φ ψ B s N J h y w = Lm f g φ ψ B s N J h y w' := by
  have a := yhI (f := f) (g := g) h y e
  have e1 : Qn B (2 * N) (fun k => ∑ j ∈ Finset.range (k * J), φ (yh f g h y w j) *
      (w ((j + 1 : ℕ) * h) - w (j * h)) - ψ (k * (J * h))) =
      Qn B (2 * N) (fun k => ∑ j ∈ Finset.range (k * J), φ (yh f g h y w' j) *
      (w' ((j + 1 : ℕ) * h) - w' (j * h)) - ψ (k * (J * h))) := by
    have : ∀ k ∈ Finset.range (2 * N + 1), ∑ j ∈ Finset.range (k * J), φ (yh f g h y w j) *
      (w ((j + 1 : ℕ) * h) - w (j * h)) = ∑ j ∈ Finset.range (k * J), φ (yh f g h y w' j) *
      (w' ((j + 1 : ℕ) * h) - w' (j * h)) := fun k hk => by
      have hk' : k * J ≤ 2 * N * J :=
        Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [a j (by omega), e (j + 1) (by omega), e j (by omega)]
    unfold Qn
    rw [Finset.sum_congr rfl fun (k : ℕ) hk => congrArg (fun x => rh B (x - ψ ((k : ℝ≥0) * (J * h)))) (this k hk)]
  unfold Lm
  rw [e1]
  have e2 : ∑ j ∈ Finset.Ico (N * J) (2 * N * J), φ (yh f g h y w j) * (h : ℝ) =
        ∑ j ∈ Finset.Ico (N * J) (2 * N * J), φ (yh f g h y w' j) * (h : ℝ) :=
      Finset.sum_congr rfl fun j hj => by rw [a j (Finset.mem_Ico.mp hj).2.le]
  rw [e2]

theorem occ {s I : ℝ} (hs : s = -1 ∨ s = 1) (h : |I| ≤ 1 / 2) : 0 ≤ 1 / 2 - s * I ∧ 1 / 2 - s * I ≤ 1 := by
  have := abs_le.mp h
  rcases hs with rfl | rfl <;> constructor <;> linarith

theorem ocs {φ : ℝ → ℝ} (bφ : ∀ y, |φ y| ≤ 1) {N J : ℕ} {h : ℝ≥0} (hn : 2 * (N : ℝ) * (J * h) = 1)
    (y : ℕ → ℝ) : |∑ j ∈ Finset.Ico (N * J) (2 * N * J), φ (y j) * h| ≤ 1 / 2 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (h : ℝ) fun j _ => ?_).trans ?_
  · rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (h : ℝ) from h.2)]
    exact mul_le_of_le_one_left h.2 (bφ _)
  · rw [Nat.card_Ico, nsmul_eq_mul]
    have : 2 * N * J - N * J = N * J := by rw [mul_assoc, two_mul]; omega
    rw [this]; push_cast; linarith

theorem Lmb {f g φ : ℝ → ℝ} (bφ : ∀ y, |φ y| ≤ 1) (ψ : ℝ≥0 → ℝ) (B : ℝ) {s : ℝ} (hs : s = -1 ∨ s = 1)
    {N J : ℕ} {h : ℝ≥0} (hn : 2 * (N : ℝ) * (J * h) = 1) (y : ℝ) (w : ℝ≥0 → ℝ) :
    |Lm f g φ ψ B s N J h y w| ≤ 1 := by
  obtain ⟨a1, a2⟩ := occ hs (ocs bφ hn (yh f g h y w))
  obtain ⟨b1, b2⟩ := Qn01 B (2 * N) (fun k => ∑ j ∈ Finset.range (k * J), φ (yh f g h y w j) *
      (w ((j + 1 : ℕ) * h) - w (j * h)) - ψ (k * (J * h)))
  unfold Lm
  rw [abs_of_nonneg (mul_nonneg b1 a1)]
  exact mul_le_one₀ b2 a1 a2

section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {W M X Y : ℝ≥0 → Ω → ℝ} {f g p : ℝ → ℝ} {K : ℝ}

theorem Lmc {f g φ : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (cφ : Continuous φ)
    (ψ : ℝ≥0 → ℝ) (B s : ℝ) (N J : ℕ) (h : ℝ≥0) {y : ℝ≥0 → ℝ} (cy : Continuous y) {w : ℝ≥0 → ℝ}
    (cw : Continuous w) : Continuous fun q => Lm f g φ ψ B s N J h (y q) (fun u => w (q + u) - w q) := by
  have ci : ∀ a : ℝ≥0, Continuous fun q => w (q + a) - w q := fun a =>
    (cw.comp (continuous_id.add continuous_const)).sub cw
  have m : ∀ k, Continuous fun q => yh f g h (y q) (fun u => w (q + u) - w q) k := fun k => by
    induction k with
    | zero => exact cy
    | succ k ih => exact (ih.add ((cf.comp ih).mul ((ci _).sub (ci _)))).add ((cg.comp ih).mul continuous_const)
  unfold Lm
  refine (Qnc fun k => ?_).mul (continuous_const.sub (continuous_const.mul
    (continuous_finsetSum _ fun j _ => (cφ.comp (m j)).mul continuous_const)))
  exact (continuous_finsetSum _ fun j _ => (cφ.comp (m j)).mul ((ci _).sub (ci _))).sub continuous_const

/-- The gain after a time. -/
noncomputable def Gn (p : ℝ → ℝ) (X Y : ℝ≥0 → Ω → ℝ) (ψ : ℝ≥0 → ℝ) (B s : ℝ) (N : ℕ) (θ q : ℝ≥0) (ω : Ω) : ℝ :=
  Qn B (2 * N) (fun k => X (q + k * θ) ω - X q ω - ψ (k * θ)) *
    (1 / 2 - s * ∫ r in ((q : ℝ) + 1 / 2)..((q : ℝ) + 1), p (Y r.toNNReal ω))

omit [IsProbabilityMeasure P] in
theorem Dt.ocp (D : Dt P F W M X Y f g p K) (q : ℝ) (ω : Ω) :
    |∫ r in (q + 1 / 2)..(q + 1), p (Y r.toNNReal ω)| ≤ 1 / 2 := by
  have := tib (show q + 1 / 2 ≤ q + 1 by linarith) (q := fun r : ℝ => p (Y r.toNNReal ω)) (C := 1)
    fun r => D.bp _
  linarith

omit [IsProbabilityMeasure P] in
theorem Dt.Gn01 (D : Dt P F W M X Y f g p K) (ψ : ℝ≥0 → ℝ) (B : ℝ) {s : ℝ} (hs : s = -1 ∨ s = 1)
    (N : ℕ) (θ q : ℝ≥0) (ω : Ω) : 0 ≤ Gn p X Y ψ B s N θ q ω ∧ Gn p X Y ψ B s N θ q ω ≤ 1 := by
  obtain ⟨a1, a2⟩ := occ hs (D.ocp q ω)
  obtain ⟨b1, b2⟩ := Qn01 B (2 * N) (fun k => X (q + k * θ) ω - X q ω - ψ (k * θ))
  exact ⟨mul_nonneg b1 a1, mul_le_one₀ b2 a1 a2⟩

omit [IsProbabilityMeasure P] in
theorem Dt.Gnm (D : Dt P F W M X Y f g p K) (ψ : ℝ≥0 → ℝ) (B s : ℝ) (N : ℕ) (θ q : ℝ≥0) :
    Measurable (Gn p X Y ψ B s N θ q) :=
  (Qnm fun _ => ((D.dX.Nm _).sub (D.dX.Nm _)).sub_const _).mul (measurable_const.sub
    (measurable_const.mul (tiM (G := fun r ω => p (Y r.toNNReal ω))
      (D.dX.cm.comp (ju D.cY D.Ym)) _ _)))

omit [IsProbabilityMeasure P] in
theorem Dt.Gnc (D : Dt P F W M X Y f g p K) (ψ : ℝ≥0 → ℝ) (B s : ℝ) (N : ℕ) (θ : ℝ≥0) (ω : Ω) :
    Continuous fun q => Gn p X Y ψ B s N θ q ω := by
  have ii := bI (D.pYm ω) fun r => D.bp _
  have cp := intervalIntegral.continuous_primitive ii 0
  have e : ∀ q : ℝ≥0, ∫ r in ((q : ℝ) + 1 / 2)..((q : ℝ) + 1), p (Y r.toNNReal ω) =
      (∫ r in (0 : ℝ)..((q : ℝ) + 1), p (Y r.toNNReal ω)) -
        ∫ r in (0 : ℝ)..((q : ℝ) + 1 / 2), p (Y r.toNNReal ω) := fun q =>
    (intervalIntegral.integral_interval_sub_left (ii _ _) (ii _ _)).symm
  unfold Gn
  simp_rw [e]
  refine (Qnc fun k => ((((D.cX ω).comp (continuous_id.add continuous_const)).sub (D.cX ω)).sub
    continuous_const)).mul (continuous_const.sub (continuous_const.mul ((cp.comp ?_).sub (cp.comp ?_))))
  · exact NNReal.continuous_coe.add continuous_const
  · exact NNReal.continuous_coe.add continuous_const

end
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


/-- A sign rule is close in mean square to a Lipschitz rule. -/
theorem lipA {p : ℝ → ℝ} (pm : Measurable p) (hp : ∀ y, p y = -1 ∨ p y = 1) (μ : Measure ℝ)
    [IsFiniteMeasure μ] {η : ℝ} (hη : 0 < η) : ∃ (φ : ℝ → ℝ) (L : ℝ), 0 ≤ L ∧
      (∀ a b, |φ a - φ b| ≤ L * |a - b|) ∧ (∀ y, |φ y| ≤ 1) ∧ ∫ y, (p y - φ y) ^ 2 ∂μ ≤ η := by
  have mS : MeasurableSet {y | p y = 1} := pm (measurableSet_singleton 1)
  obtain ⟨C, hCS, hC, hμ⟩ := mS.exists_isClosed_sdiff_lt (μ := μ) (measure_ne_top _ _)
    (ε := ENNReal.ofReal (η / 8)) (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have δ0 : ∀ n, 0 < δ n := fun n => by positivity
  have δl : Filter.Tendsto δ Filter.atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let τ : ℕ → ℝ → ℝ := fun n y => (thickenedIndicator (δ0 n) C y : ℝ)
  have τ0 : ∀ n y, 0 ≤ τ n y ∧ τ n y ≤ 1 := fun n y =>
    ⟨(thickenedIndicator (δ0 n) C y).2, by exact_mod_cast thickenedIndicator_le_one (δ0 n) C y⟩
  have τl : ∀ y, Filter.Tendsto (fun n => τ n y) Filter.atTop (𝓝 (C.indicator (fun _ => (1 : ℝ)) y)) := by
    intro y
    have h1 := thickenedIndicator_tendsto_indicator_closure δ0 δl C
    rw [tendsto_pi_nhds] at h1
    have h2 := (NNReal.continuous_coe.tendsto _).comp (h1 y)
    rw [hC.closure_eq] at h2
    have e : ((C.indicator (fun _ => (1 : ℝ≥0)) y : ℝ≥0) : ℝ) = C.indicator (fun _ => (1 : ℝ)) y := by
      by_cases hy : y ∈ C <;> simp [hy]
    rw [← e]; exact h2
  have cτ : ∀ n, Continuous (τ n) := fun n =>
    NNReal.continuous_coe.comp (thickenedIndicator (δ0 n) C).continuous
  have mC : Measurable (C.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hC.measurableSet
  let G : ℕ → ℝ → ℝ := fun n y => (p y - (2 * τ n y - 1)) ^ 2
  have Gb : ∀ n y, |G n y| ≤ 4 := fun n y => by
    simp only [G]
    rw [abs_of_nonneg (sq_nonneg _)]
    obtain ⟨a, b⟩ := τ0 n y
    rcases hp y with h | h <;> rw [h] <;> nlinarith
  have lim := tendsto_integral_of_dominated_convergence (μ := μ) (F := G)
    (f := fun y => (p y - (2 * C.indicator (fun _ => (1 : ℝ)) y - 1)) ^ 2) (fun _ => 4)
    (fun n => ((pm.sub (((cτ n).measurable.const_mul 2).sub_const 1)).pow_const 2).aestronglyMeasurable)
    (integrable_const _) (fun n => Filter.Eventually.of_forall fun y => Gb n y)
    (Filter.Eventually.of_forall fun y =>
      (tendsto_const_nhds.sub (((τl y).const_mul 2).sub_const 1)).pow 2)
  have val : ∫ y, (p y - (2 * C.indicator (fun _ => (1 : ℝ)) y - 1)) ^ 2 ∂μ < η := by
    have e : ∀ y, (p y - (2 * C.indicator (fun _ => (1 : ℝ)) y - 1)) ^ 2 =
        ({y | p y = 1} \ C).indicator (fun _ => (4 : ℝ)) y := fun y => by
      by_cases h1 : y ∈ C
      · have h2 : p y = 1 := hCS h1
        rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (fun h => h.2 h1), h2]; norm_num
      · rw [Set.indicator_of_notMem h1]
        by_cases h2 : p y = 1
        · rw [Set.indicator_of_mem (show y ∈ {y | p y = 1} \ C from ⟨h2, h1⟩), h2]; norm_num
        · rw [Set.indicator_of_notMem fun h => h2 h.1, (hp y).resolve_right h2]; norm_num
    simp_rw [e]
    rw [integral_indicator (mS.diff hC.measurableSet), setIntegral_const, smul_eq_mul]
    have : μ.real ({y | p y = 1} \ C) < η / 8 := by
      rw [measureReal_def]
      exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mp hμ
    linarith
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds val)).exists
  refine ⟨fun y => 2 * τ n y - 1, 2 * ((δ n).toNNReal⁻¹ : ℝ≥0), by positivity, fun a b => ?_,
    fun y => ?_, hn.le⟩
  · have h1 := (lipschitzWith_thickenedIndicator (δ0 n) C).dist_le_mul a b
    rw [NNReal.dist_eq, Real.dist_eq] at h1
    have e : 2 * τ n a - 1 - (2 * τ n b - 1) = 2 * (τ n a - τ n b) := by ring
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by norm_num)
  · obtain ⟨a, b⟩ := τ0 n y
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


theorem amg {a δ : ℝ} (hδ : 0 < δ) : |a| ≤ δ + a ^ 2 / δ := by
  have e : δ + a ^ 2 / δ = (δ ^ 2 + a ^ 2) / δ := by field_simp
  rw [e, le_div_iff₀ hδ, ← sq_abs a]
  nlinarith [sq_nonneg (|a| - δ), sq_nonneg (|a|), abs_nonneg a]

section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {W M X Y : ℝ≥0 → Ω → ℝ} {f g p : ℝ → ℝ} {K : ℝ}

/-- The functional after a time, with the start read from the auxiliary state. -/
noncomputable def Lq (f g φ : ℝ → ℝ) (ψ : ℝ≥0 → ℝ) (B s : ℝ) (N J : ℕ) (h : ℝ≥0)
    (W Y : ℝ≥0 → Ω → ℝ) (q : ℝ≥0) (ω : Ω) : ℝ :=
  Lm f g φ ψ B s N J h (Y q ω) (fun u => W (q + u) ω - W q ω)

omit [IsProbabilityMeasure P] in
theorem Lq_eq (f g φ : ℝ → ℝ) (ψ : ℝ≥0 → ℝ) (B s : ℝ) (N J : ℕ) (h q : ℝ≥0) (ω : Ω) :
    Lq f g φ ψ B s N J h W Y q ω =
      Qn B (2 * N) (fun k => rs W q h (fun j ω => φ (yp f g W Y q h j ω)) (k * J) ω - ψ (k * (J * h))) *
        (1 / 2 - s * ∑ j ∈ Finset.Ico (N * J) (2 * N * J), φ (yp f g W Y q h j ω) * h) := by
  unfold Lq Lm rs yp
  simp only [sub_sub_sub_cancel_right]

/-- The occupation part of the error. -/
theorem Dt.oce (D : Dt P F W M X Y f g p K) {φ : ℝ → ℝ} (bφ : ∀ y, |φ y| ≤ 1)
    {N J : ℕ} {h : ℝ≥0} (hn : 2 * (N : ℝ) * (J * h) = 1) (q : ℝ≥0) (y : ℕ → Ω → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (ω : Ω) :
    |(∫ r in ((q : ℝ) + 1 / 2)..((q : ℝ) + 1), p (Y r.toNNReal ω)) -
      ∑ j ∈ Finset.Ico (N * J) (2 * N * J), φ (y j ω) * h| ≤
      δ + (∑ j ∈ Finset.range (2 * N * J), Er p φ Y y q h j ω) / δ := by
  let t : ℕ → ℝ := fun j => ((q + j * h : ℝ≥0) : ℝ)
  have tm : ∀ j, t j ≤ t (j + 1) := fun j => by
    have := gm q h (Nat.le_succ j)
    exact_mod_cast this
  have td : ∀ j, t (j + 1) - t j = h := fun j => by simp only [t]; push_cast; ring
  have t1 : t (N * J) = (q : ℝ) + 1 / 2 := by simp only [t]; push_cast; linarith
  have t2 : t (2 * N * J) = (q : ℝ) + 1 := by simp only [t]; push_cast; linarith
  have ii : ∀ j : ℕ, IntervalIntegrable (fun r : ℝ => p (Y r.toNNReal ω)) volume (t j) (t (j + 1)) :=
    fun j => bI (D.pYm ω) (fun r => D.bp _) _ _
  have le : N * J ≤ 2 * N * J := by rw [mul_assoc, two_mul]; omega
  have E0 : ∀ j, 0 ≤ Er p φ Y y q h j ω := fun j =>
    intervalIntegral.integral_nonneg (tm j) fun r _ => sq_nonneg _
  rw [← t1, ← t2, ← intervalIntegral.sum_integral_adjacent_intervals_Ico le fun j _ => ii j,
    ← Finset.sum_sub_distrib]
  have each : ∀ j ∈ Finset.Ico (N * J) (2 * N * J),
      |(∫ r in t j..t (j + 1), p (Y r.toNNReal ω)) - φ (y j ω) * h| ≤ δ * h + Er p φ Y y q h j ω / δ := by
    intro j _
    have i2 : IntervalIntegrable (fun r : ℝ => (p (Y r.toNNReal ω) - φ (y j ω)) ^ 2) volume (t j) (t (j + 1)) :=
      bI (((D.pYm ω).sub_const _).pow_const 2) (fun r => sq4 (D.bp _) (bφ _)) _ _
    have e : (∫ r in t j..t (j + 1), p (Y r.toNNReal ω)) - φ (y j ω) * h =
        ∫ r in t j..t (j + 1), (p (Y r.toNNReal ω) - φ (y j ω)) := by
      rw [intervalIntegral.integral_sub (ii j) intervalIntegrable_const, intervalIntegral.integral_const,
        td, smul_eq_mul, mul_comm (h : ℝ)]
    rw [e]
    refine (intervalIntegral.abs_integral_le_integral_abs (tm j)).trans ?_
    have := intervalIntegral.integral_mono_on (tm j) ((ii j).sub intervalIntegrable_const).abs
      ((intervalIntegrable_const (c := δ)).add (i2.div_const δ)) fun r _ =>
        amg (a := p (Y r.toNNReal ω) - φ (y j ω)) hδ
    refine this.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_add intervalIntegrable_const (i2.div_const δ),
      intervalIntegral.integral_const, td, smul_eq_mul, intervalIntegral.integral_div, mul_comm]
    rfl
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum each).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, ← Finset.sum_div]
  have e1 : 2 * N * J - N * J = N * J := by rw [mul_assoc, two_mul]; omega
  rw [e1]
  have h1 : ((N * J : ℕ) : ℝ) * (δ * h) ≤ δ := by
    push_cast
    have : (N : ℝ) * J * (δ * h) = δ * (N * (J * h)) := by ring
    rw [this]; nlinarith
  have h2 : ∑ j ∈ Finset.Ico (N * J) (2 * N * J), Er p φ Y y q h j ω ≤
      ∑ j ∈ Finset.range (2 * N * J), Er p φ Y y q h j ω := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => E0 j
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  exact add_le_add h1 (div_le_div_of_nonneg_right h2 hδ.le)

/-- The error of the gain at a fixed time, in the mean. -/
theorem Dt.gap (D : Dt P F W M X Y f g p K) {φ : ℝ → ℝ} {L : ℝ} (L0 : 0 ≤ L)
    (lφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (bφ : ∀ y, |φ y| ≤ 1) (ψ : ℝ≥0 → ℝ) {B s : ℝ} (hB : 0 < B)
    (hs : s = -1 ∨ s = 1) {N J : ℕ} {h : ℝ≥0} (h0 : 0 < h) (h1 : h ≤ 1)
    (hn : 2 * (N : ℝ) * (J * h) = 1) {δ : ℝ} (hδ : 0 < δ) (q : ℝ≥0) {A : Set Ω}
    (hA : MeasurableSet[F q] A) :
    ∫ ω in A, |Gn p X Y ψ B s N (J * h) q ω - Lq f g φ ψ B s N J h W Y q ω| ∂P ≤
      ((2 * N + 1) / B + 1) * δ * P.real A + ((2 * N + 1) / B + 1) / δ *
        (2 * ∫ ω in A, Zr p φ Y q (q + 1) ω ∂P +
          16 * L ^ 2 * K ^ 2 * Real.exp (9 * K ^ 2) * h * P.real A) := by
  have cφ := lipc L0 lφ
  have K0 : 0 < K := zero_lt_one.trans_le D.K1
  have mA : MeasurableSet A := F.le q _ hA
  let w : Ω → ℝ := A.indicator fun _ => 1
  have hw : AEStronglyMeasurable[F q] w P :=
    (stronglyMeasurable_const.indicator hA).aestronglyMeasurable
  have wm : Measurable w := measurable_const.indicator mA
  have w01 : ∀ ω, 0 ≤ w ω ∧ w ω ≤ 1 := fun ω => by
    by_cases h : ω ∈ A <;> simp [w, h]
  have wb : ∀ ω, |w ω| ≤ 1 := fun ω => by rw [abs_of_nonneg (w01 ω).1]; exact (w01 ω).2
  have wi : ∀ G : Ω → ℝ, ∫ ω in A, G ω ∂P = ∫ ω, w ω * G ω ∂P := fun G => by
    rw [← integral_indicator mA]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ A <;> simp [w, h]
  have wI : ∫ ω, w ω ∂P = P.real A := by
    have := wi fun _ => 1
    simpa using this.symm
  set n := 2 * N * J with hnn
  have hn1 : (n : ℝ) * h = 1 := by rw [hnn]; push_cast; linarith
  have cen := D.cen L0 lφ bφ q h0 hn1.le h1 hw wm w01
  have ym : ∀ j, Measurable (yp f g W Y q h j) := fun j => (D.ypa q h j).2.2
  let E : ℕ → Ω → ℝ := Er p φ Y (yp f g W Y q h) q h
  have E0 : ∀ j ω, 0 ≤ E j ω := fun j ω => ((D.ErM cφ bφ ym q h j).2 ω).1
  have iE : ∀ j, Integrable (fun ω => w ω * E j ω) P := fun j => by
    obtain ⟨m1, m2⟩ := D.ErM cφ bφ ym q h j
    exact bmul wm.aestronglyMeasurable wb (ibd m1 (C := 4 * h) fun ω => by
      rw [abs_of_nonneg (m2 ω).1]; exact (m2 ω).2)
  let R : ℕ → Ω → ℝ := fun k ω => X (q + k * h) ω - X q ω - rs W q h (fun j ω => φ (yp f g W Y q h j ω)) k ω
  have hR : ∀ k ≤ n, Integrable (fun ω => w ω * R k ω ^ 2) P ∧
      ∫ ω, w ω * R k ω ^ 2 ∂P ≤ ∑ j ∈ Finset.range n, ∫ ω, w ω * E j ω ∂P := fun k hk => by
    obtain ⟨-, r2, r3⟩ := sum D.dW D.dX K0 D.cY D.Ym q h hw wb
      (φ := fun j ω => φ (yp f g W Y q h j ω)) (fun j => cφ.comp_aestronglyMeasurable (D.ypa q h j).1)
      (fun j ω => (bφ _).trans D.K1) k
    refine ⟨bmul wm.aestronglyMeasurable wb r2.integrable_sq, r3.le.trans ?_⟩
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun j _ _ =>
      integral_nonneg fun ω => mul_nonneg (w01 ω).1 (E0 j ω)
  set S := ∑ j ∈ Finset.range n, ∫ ω, w ω * E j ω ∂P with hS
  have pt : ∀ ω, w ω * |Gn p X Y ψ B s N (J * h) q ω - Lq f g φ ψ B s N J h W Y q ω| ≤
      ((2 * N + 1) / B + 1) * δ * w ω + ((∑ k ∈ Finset.range (2 * N + 1), w ω * R (k * J) ω ^ 2) * (1 / (δ * B)) +
        (∑ j ∈ Finset.range n, w ω * E j ω) * (1 / δ)) := fun ω => by
    have key : |Gn p X Y ψ B s N (J * h) q ω - Lq f g φ ψ B s N J h W Y q ω| ≤
        ((2 * N + 1) / B + 1) * δ + ((∑ k ∈ Finset.range (2 * N + 1), R (k * J) ω ^ 2) * (1 / (δ * B)) +
        (∑ j ∈ Finset.range n, E j ω) * (1 / δ)) := by
      rw [Lq_eq]
      unfold Gn
      set v : ℕ → ℝ := fun k => X (q + k * (J * h)) ω - X q ω - ψ (k * (J * h))
      set v' : ℕ → ℝ := fun k => rs W q h (fun j ω => φ (yp f g W Y q h j ω)) (k * J) ω - ψ (k * (J * h))
      set a := ∫ r in ((q : ℝ) + 1 / 2)..((q : ℝ) + 1), p (Y r.toNNReal ω) with ha
      set b := ∑ j ∈ Finset.Ico (N * J) n, φ (yp f g W Y q h j ω) * (h : ℝ) with hb
      have o1 : |a - b| ≤ δ + (∑ j ∈ Finset.range n, E j ω) / δ := D.oce bφ hn q _ hδ ω
      have o2 := QnL hB (2 * N) v v'
      have o3 : ∑ k ∈ Finset.range (2 * N + 1), |v k - v' k| / B ≤
          ∑ k ∈ Finset.range (2 * N + 1), (δ / B + R (k * J) ω ^ 2 * (1 / (δ * B))) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have e : v k - v' k = R (k * J) ω := by
          simp only [v, v', R]
          rw [show ((k * J : ℕ) : ℝ≥0) * h = k * (J * h) by push_cast; ring]
          ring
        rw [e]
        refine (div_le_div_of_nonneg_right (amg hδ) hB.le).trans (le_of_eq ?_)
        field_simp
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_mul] at o3
      obtain ⟨a1, a2⟩ := occ hs (D.ocp q ω)
      rw [← ha] at a1 a2
      obtain ⟨b1, b2⟩ := Qn01 B (2 * N) v'
      have e : Qn B (2 * N) v * (1 / 2 - s * a) - Qn B (2 * N) v' * (1 / 2 - s * b) =
          (Qn B (2 * N) v - Qn B (2 * N) v') * (1 / 2 - s * a) - Qn B (2 * N) v' * (s * (a - b)) := by ring
      have s1 : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> simp
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, s1, one_mul, abs_of_nonneg a1, abs_of_nonneg b1]
      have c1 := mul_le_of_le_one_right (abs_nonneg (Qn B (2 * N) v - Qn B (2 * N) v')) a2
      have c2 := mul_le_of_le_one_left (abs_nonneg (a - b)) b2
      push_cast at o3
      have e3 : ((2 * N + 1) / B + 1) * δ = (2 * N + 1) * (δ / B) + δ := by ring
      have e4 : (∑ j ∈ Finset.range n, E j ω) * (1 / δ) = (∑ j ∈ Finset.range n, E j ω) / δ := by ring
      rw [e3, e4]
      linarith
    have := mul_le_mul_of_nonneg_left key (w01 ω).1
    refine this.trans (le_of_eq ?_)
    rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  have iR : Integrable (fun ω => ∑ k ∈ Finset.range (2 * N + 1), w ω * R (k * J) ω ^ 2) P :=
    integrable_finsetSum _ fun k hk => (hR _ (Nat.mul_le_mul_right _
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).1
  have iE' : Integrable (fun ω => ∑ j ∈ Finset.range n, w ω * E j ω) P :=
    integrable_finsetSum _ fun j _ => iE j
  have iw : Integrable w P := ibd wm wb
  rw [wi]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
    mul_nonneg (w01 ω).1 (abs_nonneg _)) ((iw.const_mul _).add ((iR.mul_const _).add (iE'.mul_const _)))
    (Filter.Eventually.of_forall pt)).trans ?_
  have e1 := integral_add (iw.const_mul (((2 * N + 1) / B + 1) * δ))
    ((iR.mul_const (1 / (δ * B))).add (iE'.mul_const (1 / δ)))
  have e2 := integral_add (iR.mul_const (1 / (δ * B))) (iE'.mul_const (1 / δ))
  rw [integral_mul_const, integral_mul_const, integral_finsetSum _ fun j _ => iE j,
    integral_finsetSum _ fun k hk => (hR _ (Nat.mul_le_mul_right _
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).1] at e2
  rw [integral_const_mul, wI] at e1
  have b1 : ∑ k ∈ Finset.range (2 * N + 1), ∫ ω, w ω * R (k * J) ω ^ 2 ∂P ≤ (2 * N + 1) * S := by
    refine (Finset.sum_le_card_nsmul _ _ S fun k hk => (hR _ (Nat.mul_le_mul_right _
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).2).trans (le_of_eq ?_)
    rw [Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have e5 : (q + (n : ℕ) * h : ℝ≥0) = ((q : ℝ) + 1 : ℝ) := by push_cast; rw [hn1]
  rw [e5, wI] at cen
  rw [← wi] at cen
  refine (e1.trans (congrArg _ e2)).le.trans ?_
  rw [← hS]
  have b2 := mul_le_mul_of_nonneg_right b1 (show 0 ≤ 1 / (δ * B) by positivity)
  have b3 : ((2 * N + 1) * S) * (1 / (δ * B)) + S * (1 / δ) = ((2 * N + 1) / B + 1) / δ * S := by
    field_simp
  have b4 := mul_le_mul_of_nonneg_left cen (show 0 ≤ ((2 * (N : ℝ) + 1) / B + 1) / δ by positivity)
  linarith

end
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {W M X Y : ℝ≥0 → Ω → ℝ} {f g p : ℝ → ℝ} {K : ℝ}

omit [IsProbabilityMeasure P] in
theorem jm {V : ℝ≥0 → Ω → ℝ} (mV : ∀ q, Measurable (V q)) (cV : ∀ᵐ ω ∂P, Continuous fun q => V q ω)
    {S : Ω → ℝ≥0} (mS : Measurable S) : AEStronglyMeasurable (fun ω => V (S ω) ω) P := by
  classical
  let N := toMeasurable P {ω | ¬ Continuous fun q => V q ω}
  have mN : MeasurableSet N := measurableSet_toMeasurable _ _
  have N0 : P N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp cV
  let V' : ℝ≥0 → Ω → ℝ := fun q => Nᶜ.indicator (V q)
  have h1 : ∀ ω, Continuous fun q => V' q ω := fun ω => by
    by_cases h : ω ∈ N
    · have : (fun q => V' q ω) = fun _ => 0 := funext fun q => by simp [V', h]
      rw [this]; exact continuous_const
    · have : (fun q => V' q ω) = fun q => V q ω := funext fun q => by simp [V', h]
      rw [this]
      by_contra hc
      exact h (subset_toMeasurable P _ hc)
  have h2 := measurable_uncurry_of_continuous_of_measurable h1 fun q => (mV q).indicator mN.compl
  have h3 : Measurable fun ω => V' (S ω) ω := h2.comp (mS.prodMk measurable_id)
  refine h3.aestronglyMeasurable.congr ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp N0] with ω h
  simp [V', h]

theorem Dt.zmu (D : Dt P F W M X Y f g p K) (T : ℝ) (hT : 0 ≤ T) {η : ℝ} (hη : 0 < η) :
    ∃ (φ : ℝ → ℝ) (L : ℝ), 0 ≤ L ∧ (∀ a b, |φ a - φ b| ≤ L * |a - b|) ∧ (∀ y, |φ y| ≤ 1) ∧
      ∫ ω, Zr p φ Y 0 T ω ∂P ≤ η := by
  have hj := ju D.cY D.Ym
  let ν := (volume.restrict (Set.Ioc (0 : ℝ) T)).prod P
  obtain ⟨φ, L, L0, h1, h2, h3⟩ := lipA D.dX.cm D.hp (ν.map (Function.uncurry fun (r : ℝ) ω => Y r.toNNReal ω)) hη
  refine ⟨φ, L, L0, h1, h2, le_trans (le_of_eq ?_) h3⟩
  have mG : Measurable fun y => (p y - φ y) ^ 2 := (D.dX.cm.sub (lipc L0 h1).measurable).pow_const 2
  rw [integral_map (show AEMeasurable _ ν from Measurable.aemeasurable hj) mG.aestronglyMeasurable]
  have iG : Integrable (fun x : ℝ × Ω => (p (Function.uncurry (fun (r : ℝ) ω => Y r.toNNReal ω) x) -
      φ (Function.uncurry (fun (r : ℝ) ω => Y r.toNNReal ω) x)) ^ 2) ν :=
    Integrable.of_bound (mG.comp hj).aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun x => sq4 (D.bp _) (h2 _))
  rw [integral_prod_symm _ iG]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Zr]
  rw [intervalIntegral.integral_of_le hT]
  rfl

omit [IsProbabilityMeasure P] in
theorem Lqm {φ : ℝ → ℝ} (cφ : Continuous φ) (hW : ∀ t, Measurable (W t))
    {q h : ℝ≥0} (hy : ∀ j, Measurable (yp f g W Y q h j)) (ψ : ℝ≥0 → ℝ) (B s : ℝ) (N J : ℕ) :
    Measurable (Lq f g φ ψ B s N J h W Y q) := by
  have e : Lq f g φ ψ B s N J h W Y q = fun ω =>
      Qn B (2 * N) (fun k => rs W q h (fun j ω => φ (yp f g W Y q h j ω)) (k * J) ω - ψ (k * (J * h))) *
        (1 / 2 - s * ∑ j ∈ Finset.Ico (N * J) (2 * N * J), φ (yp f g W Y q h j ω) * h) :=
    funext fun ω => Lq_eq f g φ ψ B s N J h q ω
  rw [e]
  refine (Qnm fun k => ?_).mul (measurable_const.sub (measurable_const.mul
    (Finset.measurable_sum _ fun j _ => (cφ.measurable.comp (hy j)).mul_const _)))
  exact (Finset.measurable_sum _ fun j _ => (cφ.measurable.comp (hy j)).mul
    ((hW _).sub (hW _))).sub_const _

end
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {W M X Y : ℝ≥0 → Ω → ℝ} {f g p : ℝ → ℝ} {K : ℝ}

/-- The error after the random time. -/
theorem Dt.errS (hW : ∀ t, StronglyMeasurable (W t)) (cW : ∀ᵐ ω ∂P, Continuous fun t => W t ω)
    (D : Dt P (Filtration.natural W hW) W M X Y f g p K) {φ : ℝ → ℝ} {L : ℝ} (L0 : 0 ≤ L)
    (lφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|) (bφ : ∀ y, |φ y| ≤ 1) (ψ : ℝ≥0 → ℝ) {B s : ℝ} (B0 : 0 < B)
    (hs : s = -1 ∨ s = 1) {N J : ℕ} {θ h : ℝ≥0} (h0 : 0 < h) (hh1 : h ≤ 1) (hJh : (J : ℝ≥0) * h = θ)
    (hn : 2 * (N : ℝ) * (J * h) = 1) {C C2 δ : ℝ} (hC : C = (2 * N + 1) / B + 1)
    (hC2 : C2 = 16 * L ^ 2 * K ^ 2 * Real.exp (9 * K ^ 2)) (δ0 : 0 < δ) {R : ℝ≥0}
    {S : Ω → ℝ≥0} {A : Ω → Prop} (hA : Ad P (Filtration.natural W hW) S A) (hR : ∀ ω, S ω ≤ R)
    {A' : Set Ω} (mA' : MeasurableSet A') (eA' : ∀ᵐ ω ∂P, A ω ↔ ω ∈ A') :
    ∫ ω in A', |Gn p X Y ψ B s N θ (S ω) ω - Lq f g φ ψ B s N J h W Y (S ω) ω| ∂P ≤
      (C * δ + C / δ * C2 * h) * P.real A' + C / δ * 2 * ∫ ω in A', Zr p φ Y 0 ((R : ℝ) + 2) ω ∂P := by
  set F := Filtration.natural W hW with hF
  have K0 : 0 < K := zero_lt_one.trans_le D.K1
  have cf := lipc K0.le D.lf
  have cg := lipc K0.le D.lg
  have cφ := lipc L0 lφ
  have C0 : 0 < C := by rw [hC]; positivity
  have mW : ∀ t, Measurable (W t) := fun t => (hW t).measurable
  have mZ := D.ZrM cφ bφ (show (0 : ℝ) ≤ R + 2 by positivity)
  have iZ : Integrable (Zr p φ Y 0 ((R : ℝ) + 2)) P := ibd mZ.1 fun ω => (mZ.2 ω).2
  have mL : ∀ q, Measurable (Lq f g φ ψ B s N J h W Y q) := fun q =>
    Lqm cφ mW (fun j => (D.ypa q h j).2.2) ψ B s N J
  have bG : ∀ q ω, |Gn p X Y ψ B s N θ q ω| ≤ 1 := fun q ω => by
    obtain ⟨a, b⟩ := D.Gn01 ψ B hs N θ q ω
    rw [abs_of_nonneg a]; exact b
  have bL : ∀ q ω, |Lq f g φ ψ B s N J h W Y q ω| ≤ 1 := fun q ω => Lmb bφ ψ B hs hn _ _
  have cL : ∀ᵐ ω ∂P, Continuous fun q => Lq f g φ ψ B s N J h W Y q ω := by
    filter_upwards [cW] with ω c
    have := Lmc cf cg cφ ψ B s N J h (y := fun t => Y t ω) (w := fun t => W t ω) (D.cY ω) c
    exact this
  have err := pass hA hR (V := fun q ω => -|Gn p X Y ψ B s N θ q ω - Lq f g φ ψ B s N J h W Y q ω|)
    (fun q => (((D.Gnm ψ B s N θ q).sub (mL q)).abs).neg) (C := 2) (fun q ω => by
      rw [abs_neg, abs_abs]
      exact (abs_sub _ _).trans (by linarith [bG q ω, bL q ω]))
    (by
      filter_upwards [cL] with ω c
      exact ((D.Gnc ψ B s N θ ω).sub c).abs.neg)
    (Z := fun ω => C / δ * 2 * Zr p φ Y 0 ((R : ℝ) + 2) ω) (iZ.const_mul _)
    (α := -(C * δ + C / δ * C2 * h)) (fun q hq E hE => by
      have g1 := D.gap L0 lφ bφ ψ B0 hs h0 hh1 hn δ0 q hE
      rw [hJh, ← hC, ← hC2] at g1
      rw [integral_neg, integral_const_mul]
      have mE : MeasurableSet E := F.le q _ hE
      have hq' : (q : ℝ) ≤ R + 1 := by exact_mod_cast hq
      have g2 : ∫ ω in E, Zr p φ Y q ((q : ℝ) + 1) ω ∂P ≤ ∫ ω in E, Zr p φ Y 0 ((R : ℝ) + 2) ω ∂P := by
        have m1 := D.ZrM cφ bφ (show (q : ℝ) ≤ q + 1 by linarith)
        refine integral_mono (ibd m1.1 fun ω => (m1.2 ω).2).integrableOn iZ.integrableOn fun ω => ?_
        refine intervalIntegral.integral_mono_interval q.2 (by linarith) (by linarith)
          (Filter.Eventually.of_forall fun r => sq_nonneg _) ?_
        exact bI (((D.pYm ω).sub (cφ.comp ((D.cY ω).comp continuous_real_toNNReal)).measurable).pow_const 2)
          (fun r => sq4 (D.bp _) (bφ _)) _ _
      have g3 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ C / δ * 2 by positivity)
      have e : C * δ * P.real E + C / δ * (2 * ∫ ω in E, Zr p φ Y q ((q : ℝ) + 1) ω ∂P + C2 * h * P.real E) =
        (C * δ + C / δ * C2 * h) * P.real E + C / δ * 2 * ∫ ω in E, Zr p φ Y q ((q : ℝ) + 1) ω ∂P := by ring
      have g4 := g1.trans e.le
      linarith) mA' eA'
  rw [integral_neg, integral_const_mul] at err
  linarith

end
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {W M X Y : ℝ≥0 → Ω → ℝ} {f g p : ℝ → ℝ} {K : ℝ}


/-- The replacement functional after the random time. -/
theorem lamS (hW : ∀ t, StronglyMeasurable (W t)) (hB : IsBrownianReal W P) (cf : Continuous f)
    (cg : Continuous g) {φ : ℝ → ℝ} (cφ : Continuous φ) (bφ : ∀ y, |φ y| ≤ 1) (ψ : ℝ≥0 → ℝ) (B : ℝ) {s : ℝ}
    (hs : s = -1 ∨ s = 1) {N J : ℕ} {h : ℝ≥0} (hn : 2 * (N : ℝ) * (J * h) = 1) (z : ℝ)
    {S : Ω → ℝ≥0} {A : Ω → Prop} (hA : Ad P (Filtration.natural W hW) S A) {R : ℝ≥0} (hR : ∀ ω, S ω ≤ R)
    {A' : Set Ω} (mA' : MeasurableSet A') (eA' : ∀ᵐ ω ∂P, A ω ↔ ω ∈ A') :
    ∫ ω in A', Lm f g φ ψ B s N J h z (fun u => W (S ω + u) ω - W (S ω) ω) ∂P =
      P.real A' * ∫ ω, Lm f g φ ψ B s N J h z (fun u => W (0 + u) ω - W 0 ω) ∂P := by
  set F := Filtration.natural W hW with hF
  let Λ := Lm f g φ ψ B s N J h z
  have mΛ : Measurable Λ := Lmm cf cg cφ ψ B s N J h z
  have cW : ∀ᵐ ω ∂P, Continuous fun t => W t ω := hB.cont
  have mW : ∀ t, Measurable (W t) := fun t => (hW t).measurable
  have mΛq : ∀ q, Measurable fun ω => Λ (fun u => W (q + u) ω - W q ω) := fun q =>
    mΛ.comp (measurable_pi_lambda _ fun u => (mW _).sub (mW _))
  have bΛ : ∀ q ω, |Λ (fun u => W (q + u) ω - W q ω)| ≤ 1 := fun q ω => Lmb bφ ψ B hs hn _ _
  have cΛ : ∀ᵐ ω ∂P, Continuous fun q => Λ (fun u => W (q + u) ω - W q ω) := by
    filter_upwards [cW] with ω c
    have := Lmc cf cg cφ ψ B s N J h (y := fun _ => z) (w := fun t => W t ω) continuous_const c
    exact this
  classical
  have law := fun q (E : Set Ω) (hE : MeasurableSet[F q] E) =>
    lawL hW hB mΛ (I := (Finset.range (2 * N * J + 1)).image fun j : ℕ => (j : ℝ≥0) * h)
      (fun w w' e => LmI f g φ ψ B s N J h z w w' fun j hj => e _
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))) q hE
  have up := pass hA hR mΛq bΛ cΛ (Z := fun _ => 0) (integrable_const _)
    (α := ∫ ω, Λ (fun u => W (0 + u) ω - W 0 ω) ∂P) (fun q _ E hE => by
      rw [law q E hE]; simp [mul_comm]) mA' eA'
  have dn := pass hA hR (V := fun q ω => -Λ (fun u => W (q + u) ω - W q ω)) (fun q => (mΛq q).neg)
    (C := 1) (fun q ω => by rw [abs_neg]; exact bΛ q ω)
    (by filter_upwards [cΛ] with ω c using c.neg) (Z := fun _ => 0) (integrable_const _)
    (α := -∫ ω, Λ (fun u => W (0 + u) ω - W 0 ω) ∂P) (fun q _ E hE => by
      rw [integral_neg, law q E hE]; simp [mul_comm]) mA' eA'
  rw [integral_neg] at dn
  simp only [integral_zero, sub_zero] at up dn
  set l := ∫ ω, Λ (fun u => W (0 + u) ω - W 0 ω) ∂P with hl
  change ∫ ω in A', Λ (fun u => W (S ω + u) ω - W (S ω) ω) ∂P = P.real A' * l
  linarith

end
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {W M X Y : ℝ≥0 → Ω → ℝ} {f g p : ℝ → ℝ} {K : ℝ}

set_option maxHeartbeats 400000 in
/-- The strong Markov property for the gain: after a random time at which the auxiliary state has a
fixed value, the mean gain does not depend on the time and the event. -/
theorem Dt.same (hW : ∀ t, StronglyMeasurable (W t)) (hB : IsBrownianReal W P)
    (D : Dt P (Filtration.natural W hW) W M X Y f g p K) (ψ : ℝ≥0 → ℝ) {B s : ℝ} (B0 : 0 < B)
    (hs : s = -1 ∨ s = 1) {N : ℕ} {θ : ℝ≥0} (hθ : 2 * (N : ℝ) * θ = 1) (θ1 : θ ≤ 1) (z : ℝ) (R : ℝ≥0)
    {η : ℝ} (hη : 0 < η) : ∃ l : ℝ, ∀ (S : Ω → ℝ≥0) (A : Ω → Prop), Measurable S →
      Ad P (Filtration.natural W hW) S A → (∀ ω, S ω ≤ R) → (∀ ω, A ω → Y (S ω) ω = z) →
      ∀ A' : Set Ω, MeasurableSet A' → (∀ᵐ ω ∂P, A ω ↔ ω ∈ A') →
        |∫ ω in A', Gn p X Y ψ B s N θ (S ω) ω ∂P - P.real A' * l| ≤ η := by
  set F := Filtration.natural W hW with hF
  have K0 : 0 < K := zero_lt_one.trans_le D.K1
  have cf := lipc K0.le D.lf
  have cg := lipc K0.le D.lg
  have θ0 : 0 < θ := by
    rcases eq_zero_or_pos θ with h | h
    · rw [h] at hθ; simp at hθ
    · exact h
  set C : ℝ := (2 * N + 1) / B + 1 with hC
  have C0 : 0 < C := by positivity
  set δ : ℝ := η / (4 * C) with hδ
  have δ0 : 0 < δ := by positivity
  obtain ⟨φ, L, L0, lφ, bφ, hZ⟩ := D.zmu ((R : ℝ) + 2) (by positivity) (η := η * δ / (8 * C)) (by positivity)
  have cφ := lipc L0 lφ
  set C2 : ℝ := 16 * L ^ 2 * K ^ 2 * Real.exp (9 * K ^ 2) with hC2
  have C20 : 0 ≤ C2 := by positivity
  obtain ⟨J, hJ⟩ := exists_nat_ge (1 + 4 * (C / δ * C2) / η)
  have J1 : (1 : ℝ) ≤ J := le_trans (by
    have : 0 ≤ 4 * (C / δ * C2) / η := by positivity
    linarith) hJ
  have J0 : (0 : ℝ) < J := by linarith
  have J0' : (0 : ℝ≥0) < J := by exact_mod_cast J0
  set h : ℝ≥0 := θ / J with hh
  have h0 : 0 < h := div_pos θ0 J0'
  have hJh : (J : ℝ≥0) * h = θ := mul_div_cancel₀ _ J0'.ne'
  have hh1 : h ≤ θ := div_le_self zero_le (by exact_mod_cast J1)
  have hr : (h : ℝ) = θ / J := by rw [hh]; push_cast; rfl
  have hn : 2 * (N : ℝ) * (J * h) = 1 := by
    have : (J : ℝ) * h = θ := by exact_mod_cast hJh
    rw [this]; exact hθ
  have small : C / δ * C2 * h ≤ η / 4 := by
    have a : 4 * (C / δ * C2) / η ≤ J := by linarith
    rw [div_le_iff₀ hη] at a
    have b : (h : ℝ) ≤ 1 / J := by
      rw [hr]; exact div_le_div_of_nonneg_right (by exact_mod_cast θ1) J0.le
    have c := mul_le_mul_of_nonneg_left b (show 0 ≤ C / δ * C2 by positivity)
    refine c.trans ?_
    rw [mul_one_div, div_le_iff₀ J0]; linarith
  let Λ := Lm f g φ ψ B s N J h z
  refine ⟨∫ ω, Λ (fun u => W (0 + u) ω - W 0 ω) ∂P, ?_⟩
  intro S A mS hA hR hz A' mA' eA'
  have cW : ∀ᵐ ω ∂P, Continuous fun t => W t ω := hB.cont
  have mW : ∀ t, Measurable (W t) := fun t => (hW t).measurable
  have mZ := D.ZrM cφ bφ (show (0 : ℝ) ≤ R + 2 by positivity)
  have iZ : Integrable (Zr p φ Y 0 ((R : ℝ) + 2)) P := ibd mZ.1 fun ω => (mZ.2 ω).2
  have mL : ∀ q, Measurable (Lq f g φ ψ B s N J h W Y q) := fun q =>
    Lqm cφ mW (fun j => (D.ypa q h j).2.2) ψ B s N J
  have bG : ∀ q ω, |Gn p X Y ψ B s N θ q ω| ≤ 1 := fun q ω => by
    obtain ⟨a, b⟩ := D.Gn01 ψ B hs N θ q ω
    rw [abs_of_nonneg a]; exact b
  have bL : ∀ q ω, |Lq f g φ ψ B s N J h W Y q ω| ≤ 1 := fun q ω => Lmb bφ ψ B hs hn _ _
  have cL : ∀ᵐ ω ∂P, Continuous fun q => Lq f g φ ψ B s N J h W Y q ω := by
    filter_upwards [cW] with ω c
    have := Lmc cf cg cφ ψ B s N J h (y := fun t => Y t ω) (w := fun t => W t ω) (D.cY ω) c
    exact this
  set l := ∫ ω, Λ (fun u => W (0 + u) ω - W 0 ω) ∂P with hl
  have sm : ∫ ω in A', Lq f g φ ψ B s N J h W Y (S ω) ω ∂P = P.real A' * l := by
    have e : ∫ ω in A', Lq f g φ ψ B s N J h W Y (S ω) ω ∂P =
        ∫ ω in A', Λ (fun u => W (S ω + u) ω - W (S ω) ω) ∂P := by
      refine setIntegral_congr_ae mA' ?_
      filter_upwards [eA'] with ω h1 h2
      simp only [Lq, Λ]
      rw [hz ω (h1.mpr h2)]
    rw [e]; exact lamS hW hB cf cg cφ bφ ψ B hs hn z hA hR mA' eA'
  have iG : Integrable (fun ω => Gn p X Y ψ B s N θ (S ω) ω) P :=
    Integrable.of_bound (jm (D.Gnm ψ B s N θ) (Filter.Eventually.of_forall fun ω => D.Gnc ψ B s N θ ω) mS) 1
      (Filter.Eventually.of_forall fun ω => bG _ ω)
  have iL : Integrable (fun ω => Lq f g φ ψ B s N J h W Y (S ω) ω) P :=
    Integrable.of_bound (jm mL cL mS) 1 (Filter.Eventually.of_forall fun ω => bL _ ω)
  change |_ - P.real A' * l| ≤ η
  rw [← sm, ← integral_sub iG.integrableOn iL.integrableOn]
  refine (abs_integral_le_integral_abs).trans ?_
  have err := D.errS hW cW L0 lφ bφ ψ B0 hs h0 (hh1.trans θ1) hJh hn hC hC2 δ0 hA hR mA' eA'
  have z1 : ∫ ω in A', Zr p φ Y 0 ((R : ℝ) + 2) ω ∂P ≤ η * δ / (8 * C) :=
    (setIntegral_le_integral iZ (Filter.Eventually.of_forall fun ω => (mZ.2 ω).1)).trans hZ
  have z2 := mul_le_mul_of_nonneg_left z1 (show 0 ≤ C / δ * 2 by positivity)
  have z3 : C / δ * 2 * (η * δ / (8 * C)) = η / 4 := by field_simp; norm_num
  have z4 : C * δ = η / 4 := by rw [hδ]; field_simp
  have pr : P.real A' ≤ 1 := measureReal_le_one
  have p0 : 0 ≤ P.real A' := measureReal_nonneg
  have z5 : (C * δ + C / δ * C2 * h) * P.real A' ≤ η / 2 := by
    refine (mul_le_of_le_one_right (by positivity) pr).trans ?_
    linarith
  linarith

end
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {W M X Y X0 : ℝ≥0 → Ω → ℝ} {f g p : ℝ → ℝ} {K : ℝ}

omit [IsProbabilityMeasure P] in
theorem Dt.payT (D : Dt P F W M X Y f g p K) {ψ : ℝ≥0 → ℝ} {B a s : ℝ} (hs : s = -1 ∨ s = 1)
    (a0 : 0 ≤ a) {q : ℝ≥0} {ω : Ω} (h0 : ∀ r ≤ q, |X r ω| < 1)
    (h1 : ∀ u ≤ (1 : ℝ≥0), |X q ω + ψ u| + 3 * B < 1)
    (h2 : ∀ u : ℝ≥0, 1 / 2 ≤ (u : ℝ) → u ≤ 1 → a + 3 * B ≤ s * (X q ω + ψ u))
    (ht : ∀ u ≤ (1 : ℝ≥0), |X (q + u) ω - X q ω - ψ u| ≤ 3 * B) :
    ENNReal.ofReal (a / 2 * (1 / 2 - s * ∫ r in ((q : ℝ) + 1 / 2)..((q : ℝ) + 1), p (Y r.toNNReal ω))) ≤
      Pay X Y p ω := by
  have key := payLow (p := p) (X := X) (Y := Y) D.dX.cm D.hp (ω := ω) (q := q) hs a0 (D.cX ω) (D.cY ω) h0
    (fun u hu => by
      have a1 := abs_lt.mp (show |X q ω + ψ u| < 1 - 3 * B by linarith [h1 u hu])
      have a2 := abs_le.mp (ht u hu)
      exact abs_lt.mpr ⟨by linarith, by linarith⟩)
    (fun u hu hu' => by
      have a1 := h2 u hu hu'
      have a2 := abs_le.mp (ht u hu')
      rcases hs with h | h <;> rw [h] at a1 ⊢ <;> linarith)
  refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) key
  have ii := bI (D.pYm ω) (fun r => D.bp _) ((q : ℝ) + 1 / 2) ((q : ℝ) + 1)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_sub intervalIntegrable_const (ii.const_mul s),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

/-- The mesh of the tube points. -/
noncomputable def th (N : ℕ) : ℝ≥0 := 1 / (2 * ((N : ℝ≥0) + 1))

theorem th1 (N : ℕ) : 2 * ((N + 1 : ℕ) : ℝ) * th N = 1 := by
  unfold th; push_cast; field_simp

theorem thr (N : ℕ) : (th N : ℝ) = 1 / (2 * ((N : ℝ) + 1)) := by unfold th; push_cast; rfl

theorem th2 (N : ℕ) : th N ≤ 1 := by
  rw [← NNReal.coe_le_coe, thr]
  have : (0 : ℝ) ≤ N := N.cast_nonneg
  push_cast
  rw [div_le_one (by positivity)]; linarith

theorem thk {N k : ℕ} (hk : k ≤ 2 * (N + 1)) : (k : ℝ≥0) * th N ≤ 1 := by
  rw [← NNReal.coe_le_coe]
  push_cast
  have h1 := th1 N
  push_cast at h1
  have h2 : (k : ℝ) ≤ 2 * ((N : ℝ) + 1) := by exact_mod_cast hk
  have h3 := mul_le_mul_of_nonneg_right h2 (th N).2
  exact h3.trans h1.le

/-- Points of the mesh reach each open set. -/
theorem thO {O : Set ℝ≥0} (hO : IsOpen O) {u : ℝ≥0} (hu : u ∈ O) (u1 : u ≤ 1) :
    ∀ᶠ N : ℕ in Filter.atTop, ∃ k ≤ 2 * (N + 1), (k : ℝ≥0) * th N ∈ O := by
  obtain ⟨e, e0, he⟩ := Metric.isOpen_iff.mp hO u hu
  obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt e0
  refine Filter.eventually_atTop.mpr ⟨n0, fun N hN => ?_⟩
  have t0 : (0 : ℝ) < th N := by rw [thr]; positivity
  have te : (th N : ℝ) < e := by
    refine lt_of_le_of_lt ?_ hn0
    rw [thr]
    have a : (n0 : ℝ) ≤ N := by exact_mod_cast hN
    have b : (0 : ℝ) ≤ n0 := n0.cast_nonneg
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h1 := th1 N
  have u0 : (0 : ℝ) ≤ u := u.2
  have f1 := Nat.floor_le (div_nonneg u0 t0.le)
  have f2 := Nat.lt_floor_add_one ((u : ℝ) / th N)
  set k := ⌊(u : ℝ) / th N⌋₊
  rw [le_div_iff₀ t0] at f1
  rw [div_lt_iff₀ t0] at f2
  have u1' : (u : ℝ) ≤ 1 := by exact_mod_cast u1
  refine ⟨k, ?_, he ?_⟩
  · have : (k : ℝ) ≤ (2 * (N + 1) : ℕ) := by
      push_cast; push_cast at h1
      refine le_of_mul_le_mul_right (a := (th N : ℝ)) ?_ t0
      linarith
    exact_mod_cast this
  · rw [Metric.mem_ball, NNReal.dist_eq]
    push_cast
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem Dt.lim (D : Dt P F W M X Y f g p K) {ψ : ℝ≥0 → ℝ} (cψ : Continuous ψ) {B a s : ℝ} (B0 : 0 < B)
    (hs : s = -1 ∨ s = 1) (a0 : 0 < a) {S : Ω → ℝ≥0} (mS : Measurable S) {A : Set Ω}
    (mA : MeasurableSet A) (h0 : ∀ᵐ ω ∂P, ω ∈ A → ∀ r ≤ S ω, |X r ω| < 1)
    (h1 : ∀ᵐ ω ∂P, ω ∈ A → ∀ u ≤ (1 : ℝ≥0), |X (S ω) ω + ψ u| + 3 * B < 1)
    (h2 : ∀ᵐ ω ∂P, ω ∈ A → ∀ u : ℝ≥0, 1 / 2 ≤ (u : ℝ) → u ≤ 1 → a + 3 * B ≤ s * (X (S ω) ω + ψ u))
    {e : ℝ} (e0 : 0 ≤ e) (he : ∫⁻ ω in A, Pay X Y p ω ∂P ≤ ENNReal.ofReal e) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop, ∫ ω in A, Gn p X Y ψ B s (N + 1) (th N) (S ω) ω ∂P ≤ 2 / a * e + η := by
  classical
  let V : ℝ≥0 → Ω → ℝ := fun u ω => X (S ω + u) ω - X (S ω) ω - ψ u
  have cV : ∀ ω, Continuous fun u => V u ω := fun ω =>
    (((D.cX ω).comp (continuous_const.add continuous_id)).sub continuous_const).sub cψ
  have uX := measurable_uncurry_of_continuous_of_measurable D.cX D.dX.Nm
  have mV : ∀ u, Measurable (V u) := fun u =>
    ((uX.comp ((mS.add_const u).prodMk measurable_id)).sub (uX.comp (mS.prodMk measurable_id))).sub_const _
  let T : Set Ω := ⋂ n : ℕ, {ω | |V (dt 1 n) ω| ≤ 3 * B}
  have mT : MeasurableSet T := MeasurableSet.iInter fun n => measurableSet_le (mV _).abs measurable_const
  have T1 : ∀ ω ∈ T, ∀ u ≤ (1 : ℝ≥0), |V u ω| ≤ 3 * B := fun ω hω u hu => by
    by_contra hc
    obtain ⟨n, hn, -⟩ := dt_ex hu (isOpen_lt continuous_const (cV ω).abs : IsOpen {r | 3 * B < |V r ω|})
      (not_le.mp hc)
    have h3 : |V (dt 1 n) ω| ≤ 3 * B := Set.mem_iInter.mp hω n
    exact absurd h3 (not_le.mpr hn)
  let G : ℕ → Ω → ℝ := fun N ω => Gn p X Y ψ B s (N + 1) (th N) (S ω) ω
  have mG : ∀ N, AEStronglyMeasurable (G N) P := fun N =>
    jm (D.Gnm ψ B s (N + 1) (th N)) (Filter.Eventually.of_forall fun ω => D.Gnc ψ B s (N + 1) (th N) ω) mS
  have G01 : ∀ N ω, 0 ≤ G N ω ∧ G N ω ≤ 1 := fun N ω => D.Gn01 ψ B hs _ _ _ ω
  have iG : ∀ N, Integrable (G N) P := fun N => Integrable.of_bound (mG N) 1
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (G01 N ω).1]; exact (G01 N ω).2)
  have G0 : ∀ ω, Filter.Tendsto (fun N => Tᶜ.indicator (G N) ω) Filter.atTop (𝓝 0) := fun ω => by
    by_cases hω : ω ∈ T
    · have : (fun N => Tᶜ.indicator (G N) ω) = fun _ => 0 := funext fun N => by simp [hω]
      rw [this]; exact tendsto_const_nhds
    · obtain ⟨n, hn⟩ : ∃ n : ℕ, 3 * B < |V (dt 1 n) ω| := by
        by_contra hc
        push Not at hc
        exact hω (Set.mem_iInter.mpr hc)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [thO (isOpen_lt continuous_const (cV ω).abs : IsOpen {r | 3 * B < |V r ω|}) hn
        (dt_le 1 n)] with N hN
      obtain ⟨k, hk, hk'⟩ := hN
      rw [Set.indicator_of_mem hω]
      have : Qn B (2 * (N + 1)) (fun k => X (S ω + k * th N) ω - X (S ω) ω - ψ (k * th N)) = 0 :=
        Qn0 B0 hk (le_of_lt hk')
      simp only [G, Gn]
      rw [this, zero_mul]
  have lim := tendsto_integral_of_dominated_convergence (μ := P) (F := fun N => Tᶜ.indicator (G N))
    (f := fun _ => 0) (fun _ => (1 : ℝ)) (fun N => (mG N).indicator mT.compl) (integrable_const _)
    (fun N => Filter.Eventually.of_forall fun ω => by
      by_cases h : ω ∈ T
      · simp [h]
      · rw [Set.indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (G01 N ω).1]; exact (G01 N ω).2)
    (Filter.Eventually.of_forall G0)
  rw [integral_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds hη)] with N hN
  have b1 : ∫ ω in A, Tᶜ.indicator (G N) ω ∂P ≤ η :=
    (setIntegral_le_integral ((iG N).indicator mT.compl) (Filter.Eventually.of_forall fun ω =>
      Set.indicator_nonneg (fun ω _ => (G01 N ω).1) ω)).trans hN.le
  have b2 : ∫ ω in A, T.indicator (G N) ω ∂P ≤ 2 / a * e := by
    have c1 : ENNReal.ofReal (∫ ω in A, a / 2 * T.indicator (G N) ω ∂P) ≤ ENNReal.ofReal e := by
      rw [ofReal_integral_eq_lintegral_ofReal (((iG N).indicator mT).const_mul _).integrableOn
        (Filter.Eventually.of_forall fun ω => mul_nonneg (by positivity)
          (Set.indicator_nonneg (fun ω _ => (G01 N ω).1) ω))]
      refine le_trans (lintegral_mono_ae ?_) he
      rw [ae_restrict_iff' mA]
      filter_upwards [h0, h1, h2] with ω k0 k1 k2 hω
      by_cases hT : ω ∈ T
      · refine le_trans (ENNReal.ofReal_le_ofReal ?_)
          (D.payT hs a0.le (k0 hω) (k1 hω) (k2 hω) (T1 ω hT))
        rw [Set.indicator_of_mem hT]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        obtain ⟨a1, a2⟩ := occ hs (D.ocp (S ω) ω)
        obtain ⟨q1, q2⟩ := Qn01 B (2 * (N + 1)) (fun k => X (S ω + k * th N) ω - X (S ω) ω - ψ (k * th N))
        exact mul_le_of_le_one_left a1 q2
      · rw [Set.indicator_of_notMem hT]; simp
    have c2 := (ENNReal.ofReal_le_ofReal_iff e0).mp c1
    rw [integral_const_mul] at c2
    have e1 : 2 / a * e = 2 / a * e := rfl
    have c3 := mul_le_mul_of_nonneg_left c2 (show 0 ≤ 2 / a by positivity)
    have e2 : 2 / a * (a / 2 * ∫ ω in A, T.indicator (G N) ω ∂P) = ∫ ω in A, T.indicator (G N) ω ∂P := by
      field_simp
    rwa [e2] at c3
  have e3 : ∫ ω in A, G N ω ∂P = ∫ ω in A, T.indicator (G N) ω ∂P + ∫ ω in A, Tᶜ.indicator (G N) ω ∂P := by
    rw [← integral_add ((iG N).indicator mT).integrableOn ((iG N).indicator mT.compl).integrableOn]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    exact (Set.indicator_self_add_compl_apply T (G N) ω).symm
  exact (e3.le.trans (add_le_add b2 b1))

/-- The two gains together are at least the mass of the tube. -/
theorem Dt.mass (D : Dt P F W M X Y f g p K) (hae : ∀ᵐ ω ∂P, ∀ t, X t ω = X0 t ω) (cX0 : ∀ᵐ ω ∂P, Continuous fun t => X0 t ω)
    {ψ : ℝ≥0 → ℝ} {B c : ℝ} (B0 : 0 < B)
    (tube : ∀ (q : ℝ≥0) {A0 : Set Ω}, MeasurableSet[F q] A0 →
      ∃ A ⊆ A0, MeasurableSet A ∧ c * P.real A0 ≤ P.real A ∧
        ∀ ω ∈ A, Continuous (fun t => X0 t ω) → ∀ u ≤ 1, |X0 (q + u) ω - X0 q ω - ψ u| ≤ 2 * B)
    {S : Ω → ℝ≥0} (mS : Measurable S) {A : Ω → Prop} (hA : Ad P F S A) {R : ℝ≥0} (hR : ∀ ω, S ω ≤ R)
    {A' : Set Ω} (mA' : MeasurableSet A') (eA' : ∀ᵐ ω ∂P, A ω ↔ ω ∈ A') (N : ℕ) :
    c * P.real A' ≤ ∫ ω in A', Gn p X Y ψ B 1 (N + 1) (th N) (S ω) ω ∂P +
      ∫ ω in A', Gn p X Y ψ B (-1) (N + 1) (th N) (S ω) ω ∂P := by
  let V : ℝ → ℝ≥0 → Ω → ℝ := fun s q ω => Gn p X Y ψ B s (N + 1) (th N) q ω
  have b01 : ∀ {s : ℝ}, (s = -1 ∨ s = 1) → ∀ q ω, 0 ≤ V s q ω ∧ V s q ω ≤ 1 := fun hs q ω =>
    D.Gn01 ψ B hs _ _ q ω
  have p1 := pass hA hR (V := fun q ω => V 1 q ω + V (-1) q ω)
    (fun q => (D.Gnm ψ B 1 _ _ q).add (D.Gnm ψ B (-1) _ _ q)) (C := 2) (fun q ω => by
      obtain ⟨a1, a2⟩ := b01 (s := 1) (Or.inr rfl) q ω
      obtain ⟨a3, a4⟩ := b01 (s := -1) (Or.inl rfl) q ω
      rw [abs_of_nonneg (by linarith)]; linarith)
    (Filter.Eventually.of_forall fun ω => (D.Gnc ψ B 1 _ _ ω).add (D.Gnc ψ B (-1) _ _ ω))
    (Z := fun _ => 0) (integrable_const _) (α := c) (fun q _ E hE => by
      obtain ⟨E1, s1, m1, p1, t1⟩ := tube q hE
      have mE : MeasurableSet E := F.le q _ hE
      have iV : Integrable (fun ω => V 1 q ω + V (-1) q ω) P :=
        (ibd (D.Gnm ψ B 1 _ _ q) (C := 1) fun ω => by
          rw [abs_of_nonneg (b01 (Or.inr rfl) q ω).1]; exact (b01 (Or.inr rfl) q ω).2).add
        (ibd (D.Gnm ψ B (-1) _ _ q) (C := 1) fun ω => by
          rw [abs_of_nonneg (b01 (Or.inl rfl) q ω).1]; exact (b01 (Or.inl rfl) q ω).2)
      have k1 : ∫ ω in E1, (V 1 q ω + V (-1) q ω) ∂P = P.real E1 := by
        have : ∫ ω in E1, (V 1 q ω + V (-1) q ω) ∂P = ∫ ω in E1, (1 : ℝ) ∂P := by
          refine setIntegral_congr_ae m1 ?_
          filter_upwards [hae, cX0] with ω a1 a2 hω
          have q1 : Qn B (2 * (N + 1)) (fun k => X (q + k * th N) ω - X q ω - ψ (k * th N)) = 1 :=
            Qn1 B0 fun k hk => by
              rw [a1, a1]; exact t1 ω hω a2 _ (thk hk)
          simp only [V, Gn]
          rw [q1]; ring
        rw [this, setIntegral_const, smul_eq_mul, mul_one]
      have k2 : ∫ ω in E1, (V 1 q ω + V (-1) q ω) ∂P ≤ ∫ ω in E, (V 1 q ω + V (-1) q ω) ∂P :=
        setIntegral_mono_set iV.integrableOn (Filter.Eventually.of_forall fun ω =>
          add_nonneg (b01 (Or.inr rfl) q ω).1 (b01 (Or.inl rfl) q ω).1) s1.eventuallyLE
      simp only [integral_zero, sub_zero]
      linarith) mA' eA'
  simp only [integral_zero, sub_zero] at p1
  have iS : ∀ {s : ℝ}, (s = -1 ∨ s = 1) → Integrable (fun ω => V s (S ω) ω) P := fun hs =>
    Integrable.of_bound (jm (D.Gnm ψ B _ _ _) (Filter.Eventually.of_forall fun ω => D.Gnc ψ B _ _ _ ω) mS) 1
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (b01 hs _ ω).1]; exact (b01 hs _ ω).2)
  rw [integral_add (iS (Or.inr rfl)).integrableOn (iS (Or.inl rfl)).integrableOn] at p1
  exact p1

end
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


theorem fina {c a P1 P2 e1 e2 : ℝ} (hc : 0 < c) (ha : 0 < a) (p1 : 0 < P1) (p2 : 0 < P2)
    (h1 : e1 ≤ a * c / 8 * P1) (h2 : e2 ≤ a * c / 8 * P2)
    (h : ∀ η : ℝ, 0 < η → ∃ l : ℝ, c * P1 ≤ (P1 * l + η) + (2 / a * e1 + η) ∧
      P2 * l ≤ (2 / a * e2 + η) + η) : False := by
  have a1 : 2 / a * e1 ≤ c / 4 * P1 := by
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 / a by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp; norm_num
  have a2 : 2 / a * e2 ≤ c / 4 * P2 := by
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 / a by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp; norm_num
  set η : ℝ := min (c * P1 / 16) (c * P2 / 16) with hη
  have η0 : 0 < η := lt_min (by positivity) (by positivity)
  have e1' : η ≤ c * P1 / 16 := min_le_left _ _
  have e2' : η ≤ c * P2 / 16 := min_le_right _ _
  obtain ⟨l, b1, b2⟩ := h η η0
  have l1 : l ≤ 3 * c / 8 := by
    refine le_of_mul_le_mul_left (a := P2) ?_ p2
    linarith
  have l2 := mul_le_mul_of_nonneg_left l1 p1.le
  have : 0 < c * P1 := by positivity
  linarith

/-- The path of the tube. -/
noncomputable def ps (x x' : ℝ) (u : ℝ≥0) : ℝ := min (2 * (u : ℝ)) 1 * (-(x + x') / 2)

theorem psc (x x' : ℝ) : Continuous (ps x x') :=
  ((continuous_const.mul NNReal.continuous_coe).min continuous_const).mul continuous_const

theorem psL {x x' : ℝ} (h : |x| ≤ 1) (h' : |x'| ≤ 1) (u v : ℝ≥0) (huv : u ≤ v) :
    |ps x x' v - ps x x' u| ≤ 2 * (v - u : ℝ) := by
  have h1 : (u : ℝ) ≤ v := by exact_mod_cast huv
  have h2 : |min (2 * (v : ℝ)) 1 - min (2 * (u : ℝ)) 1| ≤ 2 * ((v : ℝ) - u) := by
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
  have h3 : |-(x + x') / 2| ≤ 1 := by
    have a := abs_le.mp h
    have b := abs_le.mp h'
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  unfold ps
  rw [← sub_mul, abs_mul]
  exact (mul_le_mul h2 h3 (abs_nonneg _) (by linarith)).trans (by linarith)

theorem ps_in {x x' r : ℝ} (h : |x| ≤ r) (h' : |x'| ≤ r) (u : ℝ≥0) :
    |x + ps x x' u| ≤ r ∧ |x' + ps x x' u| ≤ r := by
  have m0 : 0 ≤ min (2 * (u : ℝ)) 1 := le_min (by positivity) zero_le_one
  have m1 : min (2 * (u : ℝ)) 1 ≤ 1 := min_le_right _ _
  unfold ps
  set t := min (2 * (u : ℝ)) 1
  have a := abs_le.mp h
  have b := abs_le.mp h'
  have e1 : x + t * (-(x + x') / 2) = (1 - t / 2) * x + t / 2 * (-x') := by ring
  have e2 : x' + t * (-(x + x') / 2) = (1 - t / 2) * x' + t / 2 * (-x) := by ring
  have t1 : 0 ≤ 1 - t / 2 := by linarith
  have t2 : 0 ≤ t / 2 := by linarith
  have k1 := mul_le_mul_of_nonneg_left a.1 t1
  have k2 := mul_le_mul_of_nonneg_left a.2 t1
  have k3 := mul_le_mul_of_nonneg_left b.1 t2
  have k4 := mul_le_mul_of_nonneg_left b.2 t2
  have k5 := mul_le_mul_of_nonneg_left a.1 t2
  have k6 := mul_le_mul_of_nonneg_left a.2 t2
  have k7 := mul_le_mul_of_nonneg_left b.1 t1
  have k8 := mul_le_mul_of_nonneg_left b.2 t1
  rw [e1, e2]
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩

theorem ps_half (x x' : ℝ) {u : ℝ≥0} (h : 1 / 2 ≤ (u : ℝ)) : ps x x' u = -(x + x') / 2 := by
  unfold ps; rw [min_eq_right (by linarith), one_mul]

/-- A visit to a level at which the state lies in a small cell. -/
structure Vis {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X Y : ℝ≥0 → Ω → ℝ) (κ z x : ℝ) (R : ℝ≥0) (S : Ω → ℝ≥0) (A : Ω → Prop) (A' : Set Ω) : Prop where
  mS : Measurable S
  ad : Ad P F S A
  R1 : ∀ ω, S ω ≤ R
  Yz : ∀ ω, A ω → Y (S ω) ω = z
  Xx : ∀ ω, A ω → |X (S ω) ω - x| ≤ κ / 16
  Xb : ∀ ω, A ω → |X (S ω) ω| ≤ 1 - κ
  in1 : ∀ ω, A ω → ∀ r ≤ S ω, |X r ω| < 1
  mA' : MeasurableSet A'
  eA' : ∀ᵐ ω ∂P, A ω ↔ ω ∈ A'

section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {W M X Y X0 : ℝ≥0 → Ω → ℝ} {f g p : ℝ → ℝ} {K : ℝ}

theorem Vis.lim {κ z x R S A A'} (V : Vis P F X Y κ z x R S A A') (hκ : 0 < κ)
    (D : Dt P F W M X Y f g p K) {ψ : ℝ≥0 → ℝ} (cψ : Continuous ψ) {s : ℝ} (hs : s = -1 ∨ s = 1)
    (h1 : ∀ u, |x + ψ u| ≤ 1 - κ / 2) (h2 : ∀ u : ℝ≥0, 1 / 2 ≤ (u : ℝ) → κ / 4 ≤ s * (x + ψ u))
    {e : ℝ} (e0 : 0 ≤ e) (he : ∫⁻ ω in A', Pay X Y p ω ∂P ≤ ENNReal.ofReal e) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∫ ω in A', Gn p X Y ψ (κ / 48) s (N + 1) (th N) (S ω) ω ∂P ≤ 2 / (κ / 8) * e + η := by
  refine D.lim cψ (by positivity) hs (by positivity) V.mS V.mA' ?_ ?_ ?_ e0 he hη
  · filter_upwards [V.eA'] with ω a b using V.in1 ω (a.mpr b)
  · filter_upwards [V.eA'] with ω a b u _
    have k1 := abs_le.mp (V.Xx ω (a.mpr b))
    have k2 := abs_le.mp (h1 u)
    have : |X (S ω) ω + ψ u| ≤ 1 - κ / 2 + κ / 16 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · filter_upwards [V.eA'] with ω a b u hu _
    have k1 := abs_le.mp (V.Xx ω (a.mpr b))
    have k2 := h2 u hu
    rcases hs with h | h <;> rw [h] at k2 ⊢ <;> linarith

/-- Two separated cells over one level cannot both be cheap. -/
theorem two {κ : ℝ} (hκ : 0 < κ) {c : ℝ} (hc : 0 < c) (hW : ∀ t, StronglyMeasurable (W t))
    (hB : IsBrownianReal W P)
    (D : Dt P (Filtration.natural W hW) W M X Y f g p K) (hae : ∀ᵐ ω ∂P, ∀ t, X t ω = X0 t ω)
    (cX0 : ∀ᵐ ω ∂P, Continuous fun t => X0 t ω)
    (tube : ∀ (q : ℝ≥0) {A0 : Set Ω}, MeasurableSet[Filtration.natural W hW q] A0 →
      ∀ ψ : ℝ≥0 → ℝ, ψ 0 = 0 → (∀ u v, u ≤ v → v ≤ 1 → |ψ v - ψ u| ≤ 2 * (v - u : ℝ)) →
      ∃ A ⊆ A0, MeasurableSet A ∧ c * P.real A0 ≤ P.real A ∧
        ∀ ω ∈ A, Continuous (fun t => X0 t ω) → ∀ u ≤ 1, |X0 (q + u) ω - X0 q ω - ψ u| ≤ 2 * (κ / 48))
    {z x x' : ℝ} (hx : |x| ≤ 1 - κ / 2) (hx' : |x'| ≤ 1 - κ / 2) (gap : κ / 2 ≤ x' - x)
    {R R' : ℝ≥0} {S S' : Ω → ℝ≥0} {A B : Ω → Prop} {A' B' : Set Ω}
    (V : Vis P (Filtration.natural W hW) X Y κ z x R S A A')
    (V' : Vis P (Filtration.natural W hW) X Y κ z x' R' S' B B')
    (h1 : ∫⁻ ω in A', Pay X Y p ω ∂P < ENNReal.ofReal (κ / 8 * c / 8) * P A')
    (h2 : ∫⁻ ω in B', Pay X Y p ω ∂P < ENNReal.ofReal (κ / 8 * c / 8) * P B') : False := by
  have pos : ∀ {E : Set Ω}, ∫⁻ ω in E, Pay X Y p ω ∂P < ENNReal.ofReal (κ / 8 * c / 8) * P E →
      0 < P.real E ∧ ∫⁻ ω in E, Pay X Y p ω ∂P ≤ ENNReal.ofReal (κ / 8 * c / 8 * P.real E) := fun {E} h => by
    constructor
    · refine lt_of_le_of_ne measureReal_nonneg fun h0 => ?_
      have : P E = 0 := (measureReal_eq_zero_iff).mp h0.symm
      rw [this, mul_zero] at h
      exact absurd h not_lt_zero
    · rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal]; exact h.le
  obtain ⟨p1, l1⟩ := pos h1
  obtain ⟨p2, l2⟩ := pos h2
  let ψ := ps x x'
  have x1 : |x| ≤ 1 := by linarith
  have x1' : |x'| ≤ 1 := by linarith
  have e1 : ∀ u : ℝ≥0, 1 / 2 ≤ (u : ℝ) → κ / 4 ≤ -1 * (x + ψ u) := fun u hu => by
    simp only [ψ]; rw [ps_half x x' hu]; linarith
  have e2 : ∀ u : ℝ≥0, 1 / 2 ≤ (u : ℝ) → κ / 4 ≤ 1 * (x' + ψ u) := fun u hu => by
    simp only [ψ]; rw [ps_half x x' hu]; linarith
  refine fina hc (a := κ / 8) (by positivity) p1 p2 le_rfl le_rfl fun η hη => ?_
  obtain ⟨N, n1, n2⟩ := ((V.lim hκ D (psc x x') (Or.inl rfl) (fun u => (ps_in hx hx' u).1) e1
    (by positivity) l1 hη).and (V'.lim hκ D (psc x x') (Or.inr rfl) (fun u => (ps_in hx hx' u).2) e2
    (by positivity) l2 hη)).exists
  obtain ⟨l, hl⟩ := Dt.same hW hB D ψ (B := κ / 48) (by positivity) (Or.inr rfl) (th1 N) (th2 N) z
    (max R R') hη
  have s1 := abs_le.mp (hl S A V.mS V.ad (fun ω => (V.R1 ω).trans (le_max_left _ _)) V.Yz A' V.mA' V.eA')
  have s2 := abs_le.mp (hl S' B V'.mS V'.ad (fun ω => (V'.R1 ω).trans (le_max_right _ _)) V'.Yz B' V'.mA' V'.eA')
  have mm := D.mass hae cX0 (ψ := ψ) (B := κ / 48) (by positivity)
    (fun q {A0} hA0 => tube q hA0 ψ (by simp [ψ, ps]) fun u v huv _ => psL x1 x1' u v huv)
    V.mS V.ad V.R1 V.mA' V.eA' N
  exact ⟨l, by linarith [s1.2], by linarith [s2.1]⟩

end
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

namespace OMA.P_arxiv_1903_10072_R1_H1_R1_H1


section
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {W M X Y : ℝ≥0 → Ω → ℝ} {f g p : ℝ → ℝ} {K : ℝ}

/-- The value of a process at a stopping time lies in a set. -/
theorem stp {Z : ℝ≥0 → Ω → ℝ} (cZ : ∀ ω, Continuous fun t => Z t ω)
    (aZ : ∀ t, AEStronglyMeasurable[F t] (Z t) P) {S : Ω → ℝ≥0} (hS : ∀ t, Ae P F t fun ω => S ω ≤ t)
    {s : Set ℝ} (ms : MeasurableSet s) (t : ℝ≥0) : Ae P F t fun ω => Z (S ω) ω ∈ s ∧ S ω ≤ t := by
  classical
  have h1 := valm cZ aZ (s := S) (ζ := fun _ => 1) (fun t => (hS t).ind) t
  refine ((Ae.pre h1 ms).and (hS t)).congr fun ω => ?_
  constructor
  · rintro ⟨a, b⟩
    simp only [if_pos b, one_mul] at a
    exact ⟨a, b⟩
  · rintro ⟨a, b⟩
    refine ⟨?_, b⟩
    simp only [if_pos b, one_mul]
    exact a

/-- The state has not left the open interval up to a stopping time. -/
theorem stIn (cX : ∀ ω, Continuous fun t => X t ω) (aX : ∀ t, AEStronglyMeasurable[F t] (X t) P)
    {S : Ω → ℝ≥0} (hS : ∀ t, Ae P F t fun ω => S ω ≤ t) {R : ℝ≥0} (hR : ∀ ω, S ω ≤ R) (t : ℝ≥0) :
    Ae P F t fun ω => (∀ r ≤ S ω, |X r ω| < 1) ∧ S ω ≤ t := by
  obtain ⟨E, e1, e2⟩ := hit (P := P) (F := F) (Ψ := fun t ω => 1 - |X t ω|)
    (fun ω => continuous_const.sub (cX ω).abs)
    (fun t => aestronglyMeasurable_const.sub (continuous_abs.comp_aestronglyMeasurable (aX t)))
    (s := fun _ => 0) (fun t => (Ae.const True).congr fun ω => by simp) (R + 1)
  have key : ∀ ω, (∀ r ≤ S ω, |X r ω| < 1) ↔ S ω < E ω := fun ω => by
    obtain ⟨-, -, a3, a4⟩ := e2 ω
    constructor
    · intro h
      by_contra hc
      rw [not_lt] at hc
      rcases a4 with a | a
      · linarith [h _ hc]
      · rw [a, zero_add] at hc
        exact absurd (hc.trans (hR ω)) (not_le.mpr (by simp))
    · intro h r hr
      linarith [a3 r zero_le (hr.trans_lt h)]
  have k1 : Ae P F t fun ω => ∃ k, (True ∧ S ω ≤ dt t k) ∧ ¬ (True ∧ E ω ≤ dt t k) :=
    Ae.ex fun k => (((Ae.const True).and (hS _)).and ((Ae.const True).and (e1 _)).not).mono (dt_le t k)
  refine ((hS t).and ((e1 t).not.or ((e1 t).and k1))).congr fun ω => ?_
  rw [key]
  constructor
  · rintro ⟨a, b | ⟨b, c⟩⟩
    · exact ⟨a.trans_lt (not_le.mp b), a⟩
    · exact ⟨(before (A := fun _ => True) (A' := fun _ => True) trivial trivial b).mp c, a⟩
  · rintro ⟨a, b⟩
    refine ⟨b, ?_⟩
    by_cases c : E ω ≤ t
    · exact Or.inr ⟨c, (before (A := fun _ => True) (A' := fun _ => True) trivial trivial c).mpr a⟩
    · exact Or.inl c

/-- A stopping time has a measurable version with the same bound. -/
theorem mver {S : Ω → ℝ≥0} (hS : ∀ t, Ae P F t fun ω => S ω ≤ t) {R : ℝ≥0} (hR : ∀ ω, S ω ≤ R) :
    ∃ S' : Ω → ℝ≥0, Measurable S' ∧ (∀ ω, S' ω ≤ R) ∧ (∀ᵐ ω ∂P, S' ω = S ω) ∧
      ∀ t, Ae P F t fun ω => S' ω ≤ t := by
  have h1 : NullMeasurable S P := by
    have : @Measurable (NullMeasurableSpace Ω P) ℝ≥0 _ _ S := measurable_of_Iic fun t => (hS t).nm
    exact this
  have h2 : AEMeasurable S P := h1.aemeasurable
  have h3 : ∀ᵐ ω ∂P, min (h2.mk S ω) R = S ω := by
    filter_upwards [h2.ae_eq_mk] with ω h
    rw [← h]; exact min_eq_left (hR ω)
  exact ⟨fun ω => min (h2.mk S ω) R, h2.measurable_mk.min measurable_const, fun ω => min_le_right _ _, h3,
    fun t => (hS t).congr' (h3.mono fun ω h => by beta_reduce; rw [h])⟩

omit [IsProbabilityMeasure P] in
theorem Vis.bd {κ z x R S A A'} (V : Vis P F X Y κ z x R S A A') (hκ : 0 < κ) {G : Ω → ENNReal}
    {c : ENNReal} (h : ∫⁻ ω in A', G ω ∂P < c * P A') : |x| ≤ 1 - κ / 2 ∧ ∃ ω, A ω := by
  have : ∃ ω, A ω := by
    by_contra hc
    push Not at hc
    have : P A' = 0 := by
      refine measure_eq_zero_iff_ae_notMem.mpr ?_
      filter_upwards [V.eA'] with ω a b using hc ω (a.mpr b)
    rw [this, mul_zero] at h
    exact absurd h not_lt_zero
  refine ⟨?_, this⟩
  obtain ⟨ω, hω⟩ := this
  have a := abs_le.mp (V.Xx ω hω)
  have b := abs_le.mp (V.Xb ω hω)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Pay_congr {X0 Y0 : ℝ≥0 → Ω → ℝ} {ω : Ω} (h : ∀ t, X t ω = X0 t ω ∧ Y t ω = Y0 t ω) :
    Pay X Y p ω = Pay X0 Y0 p ω := by
  have e : exitTime X ω = exitTime X0 ω := by simp only [exitTime, fun t => (h t).1]
  unfold Pay
  rw [e]
  simp only [fun t => (h t).1, fun t => (h t).2]

end

theorem cellx {κ v : ℝ} (hκ : 0 < κ) {n : ℤ} (h : ⌊v / (κ / 16)⌋ = n) : |v - n * (κ / 16)| ≤ κ / 16 := by
  obtain ⟨h3, h4⟩ := Int.floor_eq_iff.mp h
  have k : 0 < κ / 16 := by positivity
  rw [le_div_iff₀ k] at h3
  rw [div_lt_iff₀ k] at h4
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem fin1 : OMA.R_arxiv_1903_10072_R1_H1_R1.H1 := by
  intro Ω m P _ W hW hB κ hκ
  obtain ⟨c, hc, tube⟩ := OMA.P_arxiv_1903_10072_R1_H1_R1_H1.B.tubeC (K := 2) (B := κ / 48) (by norm_num) (by positivity)
  set c' : ENNReal := ENNReal.ofReal (κ / 8 * c / 8) with hc'
  have c0 : c' ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine ⟨c' * ENNReal.ofReal κ, ENNReal.mul_pos c0 (ENNReal.ofReal_pos.mpr hκ).ne',
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, ?_⟩
  intro p f g pm hp hL X0 Y0 hY hX hpay
  obtain ⟨K, M, X, Y, D, hae⟩ := mk hW hB pm hp hL hY hX
  obtain ⟨bmX, -⟩ := OMA.P_arxiv_1903_10072_R1_H1_R1_H1.B.ofIto (fun t ω => hp (Y0 t ω)) hX
  set F := Filtration.natural W hW with hF
  classical
  let Ch : ℝ → ℤ → Prop := fun z n => ∃ (R : ℝ≥0) (S : Ω → ℝ≥0) (A : Ω → Prop) (A' : Set Ω),
    Vis P F X Y κ z (n * (κ / 16)) R S A A' ∧ ∫⁻ ω in A', Pay X Y p ω ∂P < c' * P A'
  let h : ℝ → ℝ := fun z => if hz : ∃ n, Ch z n then (hz.choose : ℝ) * (κ / 16) else 0
  have hh : ∀ z n, Ch z n → ∃ n0, Ch z n0 ∧ h z = n0 * (κ / 16) := fun z n hn => by
    have hz : ∃ n, Ch z n := ⟨n, hn⟩
    exact ⟨hz.choose, hz.choose_spec, by simp only [h]; rw [dif_pos hz]⟩
  have sep : ∀ z n n', Ch z n → Ch z n' → ¬ κ / 2 ≤ (n' : ℝ) * (κ / 16) - n * (κ / 16) := by
    rintro z n n' ⟨R, S, A, A', V, l⟩ ⟨R', S', B, B', V', l'⟩ hgap
    exact two hκ hc hW hB D (hae.mono fun ω a t => (a.1 t).1) bmX.cont
      (fun q {A0} hA0 ψ ψ0 hψ => tube bmX q hA0 ψ ψ0 hψ) (V.bd hκ l).1 (V'.bd hκ l').1 hgap V V' l l'
  refine ⟨h, ?_⟩
  let d := TopologicalSpace.denseSeq ℝ≥0
  obtain ⟨ix, hix⟩ := exists_surjective_nat (ℚ × ℕ × ℕ)
  have ex : ∀ i : ℕ, ∃ S : Ω → ℝ≥0, Measurable S ∧ (∀ ω, S ω ≤ d (ix i).2.1 + (ix i).2.2) ∧
      (∀ t, Ae P F t fun ω => S ω ≤ t) ∧ ∀ᵐ ω ∂P, d (ix i).2.1 ≤ S ω ∧
        (∀ r, d (ix i).2.1 ≤ r → r < S ω → Y r ω ≠ (ix i).1) ∧
        (Y (S ω) ω = (ix i).1 ∨ S ω = d (ix i).2.1 + (ix i).2.2) := by
    intro i
    obtain ⟨T, t1, t2⟩ := hit (P := P) (F := F) (Ψ := fun t ω => |Y t ω - (ix i).1|)
      (fun ω => ((D.cY ω).sub continuous_const).abs)
      (fun t => continuous_abs.comp_aestronglyMeasurable ((D.aY t).sub aestronglyMeasurable_const))
      (s := fun _ => d (ix i).2.1) (fun t => Ae.const _) ((ix i).2.2 : ℝ≥0)
    obtain ⟨S, s1, s2, s3, s4⟩ := mver t1 fun ω => (t2 ω).2.1
    refine ⟨S, s1, s2, s4, ?_⟩
    filter_upwards [s3] with ω e
    obtain ⟨a1, -, a3, a4⟩ := t2 ω
    rw [e]
    refine ⟨a1, fun r r1 r2 hr => ?_, a4.imp (fun a => ?_) id⟩
    · have this : 0 < |Y r ω - (ix i).1| := a3 r r1 r2
      rw [hr, sub_self, abs_zero] at this
      exact lt_irrefl _ this
    · exact sub_eq_zero.mp (abs_nonpos_iff.mp a)
  choose S S1 S2 S3 S4 using ex
  let A : ℕ → Ω → Prop := fun i ω => Y (S i ω) ω = (ix i).1 ∧ |X (S i ω) ω| ≤ 1 - κ ∧
    κ < |X (S i ω) ω - h (ix i).1| ∧ ∀ r ≤ S i ω, |X r ω| < 1
  have adA : ∀ i, Ad P F (S i) (A i) := fun i t => by
    have k1 := stp D.cY D.aY (S3 i) (measurableSet_singleton ((ix i).1 : ℝ)) t
    have k2 := stp D.cX D.dX.aN (S3 i) (s := {x | |x| ≤ 1 - κ ∧ κ < |x - h (ix i).1|})
      ((measurableSet_le measurable_abs measurable_const).inter
        (measurableSet_lt measurable_const (measurable_id.sub_const _).abs)) t
    have k3 := stIn D.cX D.dX.aN (S3 i) (S2 i) t
    refine (k1.and (k2.and k3)).congr fun ω => ?_
    constructor
    · rintro ⟨⟨a1, -⟩, ⟨a2, -⟩, a3, a4⟩
      exact ⟨⟨a1, a2.1, a2.2, a3⟩, a4⟩
    · rintro ⟨⟨a1, a2, a3, a4⟩, a5⟩
      exact ⟨⟨a1, a5⟩, ⟨⟨a2, a3⟩, a5⟩, a4, a5⟩
  have main := firstU (P := P) (F := F) (S := S) (A := A) adA (G := Pay X Y p) (c := c') (by
    intro i B hB adB
    have adn : ∀ n : ℤ, Ad P F (S i) fun ω => B ω ∧ ⌊X (S i ω) ω / (κ / 16)⌋ = n := fun n t => by
      have ms : MeasurableSet {x : ℝ | ⌊x / (κ / 16)⌋ = n} :=
        (Int.measurable_floor.comp (measurable_id.div_const (κ / 16))) (measurableSet_singleton n)
      refine ((adB t).and (stp D.cX D.dX.aN (S3 i) ms t)).congr fun ω => ?_
      constructor
      · rintro ⟨⟨a1, a2⟩, a3, -⟩; exact ⟨⟨a1, a3⟩, a2⟩
      · rintro ⟨⟨a1, a3⟩, a2⟩; exact ⟨⟨a1, a2⟩, a3, a2⟩
    refine pieces (fun ω => ⌊X (S i ω) ω / (κ / 16)⌋) (fun n => (adn n).nm) fun n => ?_
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨E, mE, eE⟩ := (adn n).nm
    have V : Vis P F X Y κ (ix i).1 (n * (κ / 16)) (d (ix i).2.1 + (ix i).2.2) (S i)
        (fun ω => B ω ∧ ⌊X (S i ω) ω / (κ / 16)⌋ = n) E :=
      ⟨S1 i, adn n, S2 i, fun ω a => (hB ω a.1).1, fun ω a => cellx hκ a.2, fun ω a => (hB ω a.1).2.1,
        fun ω a => (hB ω a.1).2.2.2, mE, eE.mono fun ω a => iff_of_eq a⟩
    rw [setLIntegral_congr eE, measure_congr eE] at hlt
    have ch : Ch (ix i).1 n := ⟨_, _, _, _, V, hlt⟩
    obtain ⟨n0, c1, c2⟩ := hh _ _ ch
    obtain ⟨-, ω, w1, w2⟩ := V.bd hκ hlt
    have a1 := abs_le.mp (cellx hκ w2)
    have a2 := (hB ω w1).2.2.1
    rw [c2] at a2
    rcases lt_abs.mp a2 with a | a
    · exact sep _ _ _ c1 ch (by linarith)
    · exact sep _ _ _ ch c1 (by linarith))
  have e : payoff P X0 (fun _ _ => 1) (fun t ω => p (Y0 t ω)) = ∫⁻ ω, Pay X Y p ω ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with ω a
    exact (Pay_congr (p := p) a.1).symm
  rw [e] at hpay
  have h1 : P {ω | ∃ i, A i ω} ≤ ENNReal.ofReal κ :=
    (ENNReal.mul_le_mul_iff_right c0 ENNReal.ofReal_ne_top).mp (main.trans hpay)
  refine (measure_mono_ae ?_).trans h1
  filter_upwards [hae, ae_all_iff.mpr S4] with ω h2 h3
  rintro ⟨q, s, hqs, hs, ⟨z, hz⟩, hu, x1, x2⟩
  have eY : ∀ t, Y t ω = Y0 t ω := fun t => (h2.1 t).2
  have eX : ∀ t, X t ω = X0 t ω := fun t => (h2.1 t).1
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open
    isOpen_Ioo (Set.nonempty_Ioo.mpr hqs)
  have hk1 : q < d k := hk.1
  have hk2 : d k < s := hk.2
  obtain ⟨R, hR⟩ := exists_nat_gt s
  obtain ⟨i, hi⟩ := hix (z, k, R)
  obtain ⟨b1, b2, b3⟩ := h3 i
  rw [hi] at b1 b2 b3
  simp only at b1 b2 b3
  have es : S i ω = s := by
    refine le_antisymm ?_ ?_
    · by_contra hc
      exact b2 s hk2.le (not_le.mp hc) (by rw [eY]; exact hz)
    · by_contra hc
      rw [not_le] at hc
      rcases b3 with b | b
      · rw [eY] at b
        exact hu _ (hk1.le.trans b1) hc (b.trans hz.symm)
      · rw [b] at hc
        exact absurd (hR.trans_le le_add_self) (not_lt.mpr hc.le)
  refine ⟨i, ?_⟩
  simp only [A]
  rw [es, hi, eX, eY]
  refine ⟨hz, x1, by rw [← hz]; exact x2, fun r hr => ?_⟩
  rw [eX]; exact lt_of_exit hs r hr
end OMA.P_arxiv_1903_10072_R1_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_1903_10072_R1_H1_R1.H1 :=
  OMA.P_arxiv_1903_10072_R1_H1_R1_H1.fin1
