import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/

/-! # A scalar recurrence for the normalized shell occupation -/
-- Credit: @carterleffen

open Filter Finset Real MeasureTheory Set
open scoped Classical ENNReal Topology
namespace OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1

def H1 : Prop :=
 (∀ D : ℝ→ℕ→ℝ→ℝ, (∀ s u,D s 0 u=1) →
 (∀ s n x,D s (n+1) x=1+s*∫ t in (1:ℝ)..max 1 x,D s n (t-1)/max 1 t) →
 let d:=fun s u => D s ⌈u⌉₊ u;
 let p:=d (-1);
 let A:=2*exp eulerMascheroniConstant;
 let L:=fun s:ℝ=>1-(if s ≤ 2 then 0 else A*(d 1 (s-1)-p (s-1))/(2*s));
 let V:=fun s:ℝ=>A*(d 1 (s-1)+p (s-1))/(2*s)-1;
 (∃ δ:ℝ, 0 < δ ∧ δ < 1/2 ∧ ∀ s:ℝ, 1 ≤ s →
 δ*(L s+V s) < L s ∧ L s < (1-δ)*(L s+V s) ∧
 δ*(L s+V s) < V s ∧ V s < (1-δ)*(L s+V s)) ∧
 Tendsto L atTop (𝓝 0) ∧ Tendsto V atTop (𝓝 0) ∧
 (∀ s,0 < p s) ∧ Antitone p ∧ Tendsto p atTop (𝓝 0) ∧
 (∀ c:ℝ,∃ T:ℝ, 2 ≤ T ∧ ∀ u:ℝ,T ≤ u → c ≤ p (u-1)/(u*p u)) ∧
 ∀ c:ℝ,∃ K:ℝ, 0 < K ∧ ∃ T:ℝ, 2 ≤ T ∧ ∀ u:ℝ,T ≤ u → p u ≤ K*exp (-c*u)) →
 (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℕ → Measure ℝ),
 P 0 = Measure.dirac 0 → (∀ n, P (n+1) = (P n).conv μ) →
 (∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k*r} ≠ 1) →
 MemLp id 2 μ → 0 < (∫ x, x ∂μ) →
 (∫⁻ x, ENNReal.ofReal (exp (-(1*x))) ∂μ) < 1 →
 ((∀ H : ℝ → ℝ, Continuous H →
 (∑' k : ℤ, ⨆ x ∈ Set.Icc (k:ℝ) (k+1), ‖H x‖ₑ) ≠ ∞ →
 Tendsto (fun y : ℝ => ∑' n : ℕ, ∫ s, H (y-s) ∂P n)
 atTop (𝓝 ((∫ x, H x)/(∫ x, x ∂μ)))) ∧
 ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Set.Icc y (y+ell)) ≤ ENNReal.ofReal C)) → let Q:=Bool → ℕ → Bool → ℝ → ℝ → ℝ≥0∞
 ∃ q : ℝ → ℝ → Q, ∃ M : ℝ, 0<M ∧ M≤8 ∧
 (∀ a b j n i s R, (if i = true then (95:ℝ)/100 else 198/100) ≤ s → 0 < R →
 q a b j 0 i s R = (if i=j ∧ R∈Set.Icc a b ∧ 2*s<R then 1 else 0) ∧
 q a b j (n+1) i s R =
 ∫⁻ t in Set.Ici (if i then max 2 (s-1) else s-1), ENNReal.ofReal (1/(t+1)) *
 q a b j n (!i) t (R*t/(t+1))) ∧
 ∀ a b : ℝ, a≤b → ∀ j : Bool, ∀ U R : ℝ → ℝ, Tendsto U atTop atTop →
 Tendsto (fun z => R z/U z) atTop (𝓝 2) →
 Tendsto (fun z => ENNReal.ofReal ((U z)^2)*(∑' n : ℕ, q a b j n false (R z/U z) (R z))) atTop
 (𝓝 (ENNReal.ofReal (∫ r in a..b, if j then exp eulerMascheroniConstant/M*(max 0 (r-2))^2/2
 else exp eulerMascheroniConstant/M*max 0 r*max 0 (r/2-2))))

def H2 : Prop :=
  ∀ (q : Bool →  ℕ → Bool → ℝ → ℝ → ℝ≥0∞) (a b : ℝ),
  (∀ j n i s R, (if i = true then (95:ℝ)/100 else 198/100) ≤ s → 0 < R →
   q j 0 i s R = (if i=j ∧ R∈Set.Icc a b ∧ 2*s<R then 1 else 0) ∧
   q j (n+1) i s R =
    ∫⁻ t in Set.Ici (if i then max 2 (s-1) else s-1), ENNReal.ofReal (1/(t+1)) *
      q j n (!i) t (R*t/(t+1))) →
  ∀ j : Bool, ∀ n : ℕ, ∀ R U : ℝ, 2<U → 0<R → 198/100≤R/U →
   q j n false (R/U) R =
    if decide (Odd n)=j then
     volume {y : Fin n → ℝ | Antitone y ∧ (∀ i, 2≤exp (y i) ∧ exp (y i)≤U) ∧
     (∀ i : Fin n, Even (i.val+1) → 2*exp (y i)≤R-∑ k ∈ Finset.univ.filter (· ≤ i),exp (y k)) ∧
     (R-∑ i,exp (y i))∈Set.Icc a b} else 0

theorem main : H1 → H2 → OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 conditions ren
  obtain ⟨q,M,hM,h8,rec,lim⟩ := h1 conditions ren
  refine ⟨M,hM,h8,?_⟩
  intro j h hh K ρ U R hU hR a b hab
  apply (lim a b hab j U R hU hR).congr'
  filter_upwards [hU.eventually_gt_atTop 2,hR.eventually (eventually_gt_nhds
    (show (198:ℝ)/100<2 by norm_num))] with z hz hs
  have hu : 0<U z := by linarith
  have hpos : 0<R z := by
    have := (lt_div_iff₀ hu).mp hs
    nlinarith
  congr 1
  apply tsum_congr
  intro n
  rw [h2 (q a b) a b (rec a b) j n (R z) (U z) hz hpos hs.le]
  subst h
  by_cases hn : decide (Odd n)=j <;> simp [hn]

end OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1


/-!
# Proof of `Erdos687...H1`: Regenerative renewal limit for the scalar recurrence

-- Credit: @longvvy
-/

open Filter Finset Real MeasureTheory Set
open scoped Classical ENNReal Topology

namespace OMA.Erdos687Renewal

/-! ## Section 1: Core Definitions and Elementary Integrals -/

noncomputable def q (a b : ℝ) (j : Bool) : ℕ → Bool → ℝ → ℝ → ℝ≥0∞
  | 0, i, s, R => if i = j ∧ R ∈ Set.Icc a b ∧ 2 * s < R then 1 else 0
  | n + 1, i, s, R =>
    ∫⁻ t in Set.Ici (if i then max 2 (s - 1) else s - 1),
      ENNReal.ofReal (1 / (t + 1)) * q a b j n (!i) t (R * t / (t + 1))

def lo (i : Bool) (s : ℝ) : ℝ :=
  if i then max 2 (s - 1) else s - 1

def tabDom (i : Bool) (s : ℝ) : Set ℝ :=
  if i then Set.Ici (s - 1) else Set.Ioi (max 3 (s - 1))

noncomputable def step (t : ℝ) : ℝ :=
  Real.log (1 + 1 / t)

noncomputable def kerW (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((t + 1) / t ^ 2)

noncomputable def psiT (s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - 1 / s ^ 2)

lemma measurableSet_tabDom (i : Bool) (s : ℝ) : MeasurableSet (tabDom i s) := by
  cases i <;> simp [tabDom]

lemma measurable_step : Measurable step :=
  Real.measurable_log.comp (measurable_const.add (measurable_const.div measurable_id))

lemma measurable_kerW : Measurable kerW :=
  ENNReal.measurable_ofReal.comp
    ((measurable_id.add measurable_const).div (measurable_id.pow_const 2))

lemma measurable_psiT : Measurable psiT :=
  ENNReal.measurable_ofReal.comp
    (measurable_const.sub (measurable_const.div (measurable_id.pow_const 2)))

lemma step_pos {t : ℝ} (ht : 0 < t) : 0 < step t := by
  unfold step
  apply Real.log_pos
  have : 0 < 1 / t := one_div_pos.mpr ht
  linarith

lemma step_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ step t := (step_pos ht).le

lemma step_le_inv {t : ℝ} (ht : 0 < t) : step t ≤ 1 / t := by
  unfold step
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / t by positivity)
  linarith

lemma step_le_log_two {t : ℝ} (ht : 1 ≤ t) : step t ≤ Real.log 2 := by
  unfold step
  apply Real.log_le_log (by positivity)
  have h1 : 1 / t ≤ 1 := (div_le_one (by linarith)).mpr ht
  linarith

lemma kerW_pos {t : ℝ} (ht : 0 < t) : 0 < kerW t := by
  unfold kerW
  rw [ENNReal.ofReal_pos]
  positivity

lemma kerW_ne_top (t : ℝ) : kerW t ≠ ∞ := ENNReal.ofReal_ne_top

lemma psiT_nonneg {s : ℝ} (hs : 1 ≤ s) : 0 ≤ 1 - 1 / s ^ 2 := by
  have h1 : (1 : ℝ) ≤ s ^ 2 := by nlinarith
  have h2 : 1 / s ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr h1
  linarith

/-- Elementary antiderivative: `∫_{a}^{b} (1 - 1 / s^2) ds = (b + 1/b) - (a + 1/a)`. -/
lemma lintegral_psiT_Icc {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫⁻ s in Set.Icc a b, psiT s = ENNReal.ofReal ((b + b⁻¹) - (a + a⁻¹)) := by
  rw [← setLIntegral_congr Ioc_ae_eq_Icc]
  have hcont : ContinuousOn (fun s : ℝ => 1 - 1 / s ^ 2) (Set.Icc a b) := by
    refine continuousOn_const.sub (continuousOn_const.div (continuousOn_pow 2) ?_)
    intro s hs
    have : 0 < s := by linarith [hs.1]
    positivity
  have hnonneg : ∀ s ∈ Set.Ioc a b, 0 ≤ 1 - 1 / s ^ 2 := fun s hs =>
    psiT_nonneg (by linarith [hs.1])
  have hderiv : ∀ s ∈ Set.Icc a b, HasDerivAt (fun x : ℝ => x + x⁻¹) (1 - 1 / s ^ 2) s := by
    intro s hs
    have hs0 : s ≠ 0 := by linarith [hs.1]
    have h1 : HasDerivAt (fun x : ℝ => x) 1 s := hasDerivAt_id s
    have h2 : HasDerivAt (fun x : ℝ => x⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs0
    have hval : 1 + -(s ^ 2)⁻¹ = 1 - 1 / s ^ 2 := by rw [one_div]; ring
    exact hval ▸ h1.add h2
  have hint : IntervalIntegrable (fun s : ℝ => 1 - 1 / s ^ 2) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hval : ∫ s in a..b, (1 - 1 / s ^ 2) = (b + b⁻¹) - (a + a⁻¹) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hderiv s (by rwa [Set.uIcc_of_le hab] at hs)) hint]
  rw [← hval, intervalIntegral.integral_of_le hab]
  unfold psiT
  rw [ofReal_integral_eq_lintegral_ofReal hint.1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using hnonneg s hs

lemma lintegral_psiT_Icc_one_three :
    ∫⁻ s in Set.Icc (1 : ℝ) 3, psiT s = ENNReal.ofReal (4 / 3) := by
  rw [lintegral_psiT_Icc (by norm_num) (by norm_num)]
  congr 1; norm_num

/-- Elementary antiderivative: `∫_{a}^{b} (t + 1) / t^2 dt = log(b / a) + 1/a - 1/b`. -/
lemma lintegral_kerW_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ t in Set.Icc a b, kerW t = ENNReal.ofReal (Real.log (b / a) + a⁻¹ - b⁻¹) := by
  rw [← setLIntegral_congr Ioc_ae_eq_Icc]
  have hcont : ContinuousOn (fun t : ℝ => (t + 1) / t ^ 2) (Set.Icc a b) := by
    refine (continuousOn_id.add continuousOn_const).div (continuousOn_pow 2) ?_
    intro t ht
    have : 0 < t := by linarith [ht.1]
    positivity
  have hnonneg : ∀ t ∈ Set.Ioc a b, 0 ≤ (t + 1) / t ^ 2 := fun t ht => by
    have : 0 < t := by linarith [ht.1]
    positivity
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun x : ℝ => Real.log x - x⁻¹) ((t + 1) / t ^ 2) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have h2 : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht0
    have hval : t⁻¹ - -(t ^ 2)⁻¹ = (t + 1) / t ^ 2 := by field_simp; ring
    exact hval ▸ h1.sub h2
  have hint : IntervalIntegrable (fun t : ℝ => (t + 1) / t ^ 2) volume a b :=
    hcont.intervalIntegrable_of_Icc hab
  have hval : ∫ t in a..b, (t + 1) / t ^ 2 = Real.log (b / a) + a⁻¹ - b⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv t (by rwa [Set.uIcc_of_le hab] at ht)) hint]
    have hb : 0 < b := lt_of_lt_of_le ha hab
    rw [Real.log_div hb.ne' ha.ne']
    ring
  rw [← hval, intervalIntegral.integral_of_le hab]
  unfold kerW
  rw [ofReal_integral_eq_lintegral_ofReal hint.1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht using hnonneg t ht

/-- Tail integral: `∫_{a}^{∞} ((t + 1) / t^2) * t^{-3} dt = 1/(3 a^3) + 1/(4 a^4)`. -/
lemma lintegral_kerW_mul_inv_cube {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Set.Ioi a, ENNReal.ofReal (((t + 1) / t ^ 2) * (1 / t ^ 3)) =
      ENNReal.ofReal (1 / (3 * a ^ 3) + 1 / (4 * a ^ 4)) := by
  let F : ℝ → ℝ := fun x => -(1 / (3 * x ^ 3) + 1 / (4 * x ^ 4))
  let f : ℝ → ℝ := fun t => ((t + 1) / t ^ 2) * (1 / t ^ 3)
  have hderiv : ∀ t ∈ Set.Ici a, HasDerivAt F (f t) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.out]
    have h1 : HasDerivAt (fun x : ℝ => (3 * x ^ 3)⁻¹) (-(3 * (3 * t ^ 2)) / (3 * t ^ 3) ^ 2) t := by
      have hpow : HasDerivAt (fun x : ℝ => 3 * x ^ 3) (3 * (3 * t ^ 2)) t := by
        simpa using (hasDerivAt_pow 3 t).const_mul (3 : ℝ)
      exact hpow.inv (by positivity)
    have h2 : HasDerivAt (fun x : ℝ => (4 * x ^ 4)⁻¹) (-(4 * (4 * t ^ 3)) / (4 * t ^ 4) ^ 2) t := by
      have hpow : HasDerivAt (fun x : ℝ => 4 * x ^ 4) (4 * (4 * t ^ 3)) t := by
        simpa using (hasDerivAt_pow 4 t).const_mul (4 : ℝ)
      exact hpow.inv (by positivity)
    have h3 : HasDerivAt (fun x : ℝ => -((3 * x ^ 3)⁻¹ + (4 * x ^ 4)⁻¹))
        (-(-(3 * (3 * t ^ 2)) / (3 * t ^ 3) ^ 2 + -(4 * (4 * t ^ 3)) / (4 * t ^ 4) ^ 2)) t :=
      (h1.add h2).neg
    convert h3 using 1
    · ext x; simp [F, one_div]
    · simp only [f]; field_simp; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => 1 / (3 * x ^ 3)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 3))
    have h2 : Tendsto (fun x : ℝ => 1 / (4 * x ^ 4)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 4))
    simpa [F] using (h1.add h2).neg
  have hnonneg : ∀ t ∈ Set.Ioi a, 0 ≤ f t := fun t ht => by
    have : 0 < t := lt_trans ha ht
    simp only [f]; positivity
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun t ht => hnonneg t ht) hlim
  have hf_int := integrableOn_Ioi_deriv_of_nonneg' hderiv (fun t ht => hnonneg t ht) hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int]
  · rw [hint]; simp [F]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hnonneg t ht

/-- Tail integral: `∫_{a}^{∞} c * t^{-3} dt = c / (2 a^2)`. -/
lemma lintegral_const_mul_inv_cube {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    ∫⁻ t in Set.Ioi a, ENNReal.ofReal (c / t ^ 3) = ENNReal.ofReal (c / (2 * a ^ 2)) := by
  let F : ℝ → ℝ := fun x => -(c / (2 * x ^ 2))
  have hderiv : ∀ t ∈ Set.Ici a, HasDerivAt F (c / t ^ 3) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.out]
    have hpow : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
    have h1 : HasDerivAt (fun x : ℝ => (-c) * (2 * x ^ 2)⁻¹)
        ((-c) * (-(2 * (2 * t)) / (2 * t ^ 2) ^ 2)) t :=
      (hpow.inv (by positivity)).const_mul (-c)
    convert h1 using 1
    · ext x; simp [F, div_eq_mul_inv]
    · field_simp
  have hlim : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => c / (2 * x ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    simpa [F] using h1.neg
  have hnn : ∀ t ∈ Set.Ioi a, 0 ≤ c / t ^ 3 := fun t ht => by
    have : 0 < t := lt_trans ha ht
    positivity
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnn hlim
  have hf_int := integrableOn_Ioi_deriv_of_nonneg' hderiv hnn hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int]
  · rw [hint]; simp [F]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hnn t ht

lemma log_le_sq_sub_one_div_two {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x ^ 2 - 1) / (2 * x) := by
  let g : ℝ → ℝ := fun t => (t ^ 2 - 1) / (2 * t) - Real.log t
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt g ((t - 1) ^ 2 / (2 * t ^ 2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.out]
    have h1 : HasDerivAt (fun u : ℝ => u / 2 - (2 * u)⁻¹) (1 / 2 - -(2 * 1) / (2 * t) ^ 2) t := by
      have ha : HasDerivAt (fun u : ℝ => u / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
      have hb : HasDerivAt (fun u : ℝ => (2 * u)⁻¹) (-(2 * 1) / (2 * t) ^ 2) t :=
        ((hasDerivAt_id t).const_mul (2 : ℝ)).inv (by positivity)
      exact ha.sub hb
    have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have h3 : HasDerivAt (fun u : ℝ => u / 2 - (2 * u)⁻¹ - Real.log u)
        ((1 / 2 - -(2 * 1) / (2 * t) ^ 2) - t⁻¹) t := h1.sub h2
    have hEq : (fun u : ℝ => u / 2 - (2 * u)⁻¹ - Real.log u) =ᶠ[𝓝 t] g := by
      filter_upwards [eventually_ne_nhds ht0] with u hu
      simp only [g]; field_simp
    have h4 := h3.congr_of_eventuallyEq hEq.symm
    have hval : 1 / 2 - -(2 * 1) / (2 * t) ^ 2 - t⁻¹ = (t - 1) ^ 2 / (2 * t ^ 2) := by
      field_simp; ring
    rwa [hval] at h4
  have hmono : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv t (Set.mem_Ici.mpr (le_of_lt ht))).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t (Set.mem_Ici.mpr (le_of_lt ht))).deriv]
      positivity
  have h0 : g 1 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, one_pow, sub_self, zero_div, Real.log_one] at h0
  linarith

/-! ## Section 2: Spatial Operators, Exact Left Invariant Density `ψ`, and Lyapunov Contraction -/

noncomputable def K (f : Bool → ℝ → ℝ≥0∞) (i : Bool) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (lo i s), kerW t * f (!i) t

noncomputable def Ktab (f : Bool → ℝ → ℝ≥0∞) (i : Bool) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in tabDom i s, kerW t * f (!i) t

noncomputable def Khit (f : Bool → ℝ → ℝ≥0∞) (i : Bool) (s : ℝ) : ℝ≥0∞ :=
  if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * f true t

noncomputable def pairPsiOut (f : Bool → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ s in Set.Ici (2 : ℝ), f false s) +
  (∫⁻ s in Set.Ioi (3 : ℝ), psiT s * f true s)

noncomputable def pairPsiIn (f : Bool → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s in Set.Icc (1 : ℝ) 3, psiT s * f true s

noncomputable def pairPsi (f : Bool → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ s in Set.Ici (2 : ℝ), f false s) +
  (∫⁻ s in Set.Ici (1 : ℝ), psiT s * f true s)

noncomputable def pairNu0 (f : Bool → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (2 : ℝ), kerW t * f false t

lemma Ici_one_eq_union : Set.Ici (1 : ℝ) = Set.Icc 1 3 ∪ Set.Ioi 3 := by
  ext x
  simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
  constructor
  · intro h
    by_cases h3 : x ≤ 3
    · exact Or.inl ⟨h, h3⟩
    · exact Or.inr (lt_of_not_ge h3)
  · rintro (⟨h, _⟩ | h)
    · exact h
    · linarith

lemma pairPsi_eq_add (f : Bool → ℝ → ℝ≥0∞) :
    pairPsi f = pairPsiOut f + pairPsiIn f := by
  unfold pairPsi pairPsiOut pairPsiIn
  have hdisj : Disjoint (Set.Icc (1 : ℝ) 3) (Set.Ioi 3) :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
  rw [Ici_one_eq_union, lintegral_union measurableSet_Ioi hdisj]
  abel

lemma Ktab_mono {f g : Bool → ℝ → ℝ≥0∞} (h : ∀ i s, f i s ≤ g i s) (i : Bool) (s : ℝ) :
    Ktab f i s ≤ Ktab g i s :=
  lintegral_mono fun t => by gcongr; exact h (!i) t

lemma Khit_mono {f g : Bool → ℝ → ℝ≥0∞} (h : ∀ i s, f i s ≤ g i s) (i : Bool) (s : ℝ) :
    Khit f i s ≤ Khit g i s := by
  cases i
  · exact lintegral_mono fun t => by gcongr; exact h true t
  · simp [Khit]

lemma Ktab_add (f g : Bool → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) (i : Bool) (s : ℝ) :
    Ktab (fun b x => f b x + g b x) i s = Ktab f i s + Ktab g i s := by
  unfold Ktab
  simp_rw [mul_add]
  exact lintegral_add_left (measurable_kerW.mul (hf (!i))) _

lemma Ktab_const_mul {c : ℝ≥0∞} (hc : c ≠ ∞) (f : Bool → ℝ → ℝ≥0∞) (i : Bool) (s : ℝ) :
    Ktab (fun b x => c * f b x) i s = c * Ktab f i s := by
  unfold Ktab
  have : ∀ t, kerW t * (c * f (!i) t) = c * (kerW t * f (!i) t) := fun t => by ring
  simp_rw [this]
  exact lintegral_const_mul' c _ hc

lemma measurable_Ktab {f : Bool → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (i : Bool) :
    Measurable (Ktab f i) := by
  have hEq : Ktab f i = fun s => ∫⁻ t, (if t ∈ tabDom i s then kerW t * f (!i) t else 0) ∂volume := by
    ext s
    unfold Ktab
    rw [← lintegral_indicator (measurableSet_tabDom i s)]
    rfl
  rw [hEq]
  refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
    (f := fun p : ℝ × ℝ => if p.2 ∈ tabDom i p.1 then kerW p.2 * f (!i) p.2 else 0) ?_
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ tabDom i p.1} := by
    cases i
    · change MeasurableSet {p : ℝ × ℝ | max 3 (p.1 - 1) < p.2}
      exact measurableSet_lt
        (measurable_const.max (measurable_fst.sub measurable_const)) measurable_snd
    · change MeasurableSet {p : ℝ × ℝ | p.1 - 1 ≤ p.2}
      exact measurableSet_le (measurable_fst.sub measurable_const) measurable_snd
  exact Measurable.ite hset
    ((measurable_kerW.comp measurable_snd).mul ((hf (!i)).comp measurable_snd))
    measurable_const

/-- Exact adjoint identity on `i = false` restricted to any measurable set `S ⊆ [1, ∞)`. -/
lemma lintegral_false_swap {g : ℝ → ℝ≥0∞} (hg : Measurable g) {S : Set ℝ}
    (hS : MeasurableSet S) (hS1 : S ⊆ Set.Ici (1 : ℝ)) :
    (∫⁻ s in Set.Ici (2 : ℝ), ∫⁻ t in S ∩ Set.Ici (s - 1), kerW t * g t) =
      ∫⁻ t in S, psiT t * g t := by
  let F : ℝ → ℝ → ℝ≥0∞ := fun s t =>
    if t ∈ S ∧ s - 1 ≤ t then kerW t * g t else 0
  have h1 : ∀ s : ℝ, ∫⁻ t in S ∩ Set.Ici (s - 1), kerW t * g t = ∫⁻ t, F s t := by
    intro s
    rw [← lintegral_indicator (hS.inter measurableSet_Ici)]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ S ∧ s - 1 ≤ t
    · rw [Set.indicator_of_mem (show t ∈ S ∩ Set.Ici (s - 1) from ht)]; simp only [F, if_pos ht]
    · rw [Set.indicator_of_notMem (show t ∉ S ∩ Set.Ici (s - 1) from ht)]; simp only [F, if_neg ht]
  simp_rw [h1]
  have hset : MeasurableSet {p : ℝ × ℝ | p.2 ∈ S ∧ p.1 - 1 ≤ p.2} :=
    (hS.preimage measurable_snd).inter
      (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd)
  have hmeas : Measurable (Function.uncurry F) :=
    Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul (hg.comp measurable_snd))
      measurable_const
  rw [lintegral_lintegral_swap hmeas.aemeasurable]
  rw [← lintegral_indicator hS]
  refine lintegral_congr fun t => ?_
  by_cases ht : t ∈ S
  · simp only [Set.indicator_of_mem ht]
    have ht1 : 1 ≤ t := hS1 ht
    have ht0 : 0 < t := by linarith
    have hslice : (fun s => F s t) = Set.indicator (Set.Iic (t + 1)) (fun _ => kerW t * g t) := by
      ext s
      by_cases hs : s ≤ t + 1
      · have hs' : s - 1 ≤ t := by linarith
        rw [Set.indicator_of_mem (show s ∈ Set.Iic (t + 1) from hs)]
        simp only [F, if_pos (And.intro ht hs')]
      · have hs' : ¬ s - 1 ≤ t := by linarith
        rw [Set.indicator_of_notMem (show s ∉ Set.Iic (t + 1) from hs)]
        simp only [F, if_neg (show ¬(t ∈ S ∧ s - 1 ≤ t) from fun h => hs' h.2)]
    rw [hslice, lintegral_indicator measurableSet_Iic, setLIntegral_const]
    rw [Measure.restrict_apply measurableSet_Iic]
    have hinter : Set.Iic (t + 1) ∩ Set.Ici (2 : ℝ) = Set.Icc 2 (t + 1) := by
      ext s; simp [and_comm]
    rw [hinter, Real.volume_Icc, mul_right_comm]
    congr 1
    unfold kerW psiT
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
    ring
  · simp only [Set.indicator_of_notMem ht]
    have hzero : ∀ s, F s t = 0 := fun s => by simp [F, ht]
    simp [hzero]

lemma pairPsiOut_Khit {f : Bool → ℝ → ℝ≥0∞} (hf : Measurable (f true)) :
    pairPsiOut (Khit f) = pairPsiIn f := by
  unfold pairPsiOut pairPsiIn Khit
  simp only [↓reduceIte, mul_zero, lintegral_zero, add_zero]
  rw [setLIntegral_congr_fun measurableSet_Ici (fun s hs => by
    have : Set.Icc (s - 1) 3 = Set.Icc (1 : ℝ) 3 ∩ Set.Ici (s - 1) := by
      ext t; simp only [Set.mem_Icc, Set.mem_inter_iff, Set.mem_Ici]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith [hs.out], h2⟩, h1⟩
      · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
    rw [this])]
  exact lintegral_false_swap hf measurableSet_Icc (fun _ ht => ht.1)

lemma pairPsiOut_eq_nu0_add_Ktab {f : Bool → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    pairPsiOut f = ENNReal.ofReal (4 / 3) * pairNu0 f + pairPsiOut (Ktab f) := by
  -- Part 1: ∫_{s ≥ 2} Ktab f false s = ∫_{t > 3} psiT t * f true t
  have hPart1 : (∫⁻ s in Set.Ici (2 : ℝ), Ktab f false s) =
      ∫⁻ t in Set.Ioi (3 : ℝ), psiT t * f true t := by
    have hEq : ∀ s ∈ Set.Ici (2 : ℝ), Ktab f false s =
        ∫⁻ t in Set.Ioi (3 : ℝ) ∩ Set.Ici (s - 1), kerW t * f true t := by
      intro s _
      unfold Ktab tabDom
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have hdiff : (Set.Ioi (max (3 : ℝ) (s - 1)) : Set ℝ) =ᵐ[volume]
          (Set.Ioi (3 : ℝ) ∩ Set.Ici (s - 1) : Set ℝ) := by
        have hsub1 : Set.Ioi (max (3 : ℝ) (s - 1)) \ (Set.Ioi (3 : ℝ) ∩ Set.Ici (s - 1)) = ∅ := by
          ext t
          simp only [Set.mem_sdiff, Set.mem_Ioi, Set.mem_inter_iff, Set.mem_Ici, max_lt_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨h1, h2⟩, h3⟩
          exact h3 ⟨h1, h2.le⟩
        have hsub2 : (Set.Ioi (3 : ℝ) ∩ Set.Ici (s - 1)) \ Set.Ioi (max (3 : ℝ) (s - 1)) ⊆ {s - 1} := by
          intro t ht
          simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici, max_lt_iff,
            not_and, not_lt, Set.mem_singleton_iff] at ht ⊢
          exact le_antisymm (ht.2 ht.1.1) ht.1.2
        exact MeasureTheory.ae_eq_set.mpr
          ⟨by rw [hsub1]; simp, measure_mono_null hsub2 (Real.volume_singleton)⟩
      exact setLIntegral_congr hdiff
    rw [setLIntegral_congr_fun measurableSet_Ici hEq]
    exact lintegral_false_swap (hf true) measurableSet_Ioi (fun _ ht => by
      simp only [Set.mem_Ioi] at ht; simp only [Set.mem_Ici]; linarith)
  -- Part 2: (4/3) * pairNu0 f + ∫_{s > 3} psiT s * Ktab f true s = ∫_{t ≥ 2} f false t
  have hPart2 : ENNReal.ofReal (4 / 3) * pairNu0 f +
      (∫⁻ s in Set.Ioi (3 : ℝ), psiT s * Ktab f true s) =
      ∫⁻ t in Set.Ici (2 : ℝ), f false t := by
    have hIn : ENNReal.ofReal (4 / 3) * pairNu0 f =
        ∫⁻ s in Set.Icc (1 : ℝ) 3, psiT s * pairNu0 f := by
      rw [lintegral_mul_const _ measurable_psiT, lintegral_psiT_Icc_one_three]
    rw [hIn]
    have hComb : (∫⁻ s in Set.Icc (1 : ℝ) 3, psiT s * pairNu0 f) +
        (∫⁻ s in Set.Ioi (3 : ℝ), psiT s * Ktab f true s) =
        ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ∫⁻ t in Set.Ici (max 2 (s - 1)), kerW t * f false t := by
      have hdisj : Disjoint (Set.Icc (1 : ℝ) 3) (Set.Ioi 3) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
      rw [Ici_one_eq_union, lintegral_union measurableSet_Ioi hdisj]
      congr 1
      · refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
        have hmax : max (2 : ℝ) (s - 1) = 2 := max_eq_left (by linarith [hs.2])
        rw [hmax]; rfl
      · refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
        have hmax : max (2 : ℝ) (s - 1) = s - 1 := max_eq_right (by linarith [hs.out])
        rw [hmax]; rfl
    rw [hComb]
    let F : ℝ → ℝ → ℝ≥0∞ := fun s t =>
      if 2 ≤ t ∧ s - 1 ≤ t then psiT s * (kerW t * f false t) else 0
    have h1 : ∀ s : ℝ, psiT s * (∫⁻ t in Set.Ici (max 2 (s - 1)), kerW t * f false t) =
        ∫⁻ t, F s t := by
      intro s
      rw [← lintegral_const_mul (psiT s) (f := fun t => kerW t * f false t)
        (measurable_kerW.mul (hf false))]
      rw [← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun t => ?_
      by_cases ht : 2 ≤ t ∧ s - 1 ≤ t
      · rw [Set.indicator_of_mem (Set.mem_Ici.mpr (max_le ht.1 ht.2))]
        simp only [F, if_pos ht]
      · rw [Set.indicator_of_notMem (by simp only [Set.mem_Ici, max_le_iff]; exact ht)]
        simp only [F, if_neg ht]
    simp_rw [h1]
    have hset : MeasurableSet {p : ℝ × ℝ | 2 ≤ p.2 ∧ p.1 - 1 ≤ p.2} :=
      (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd)
    have hmeas : Measurable (Function.uncurry F) :=
      Measurable.ite hset ((measurable_psiT.comp measurable_fst).mul
        ((measurable_kerW.comp measurable_snd).mul ((hf false).comp measurable_snd)))
        measurable_const
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    rw [← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    by_cases ht : 2 ≤ t
    · simp only [Set.indicator_of_mem (show t ∈ Set.Ici (2 : ℝ) from ht)]
      have hslice : (fun s => F s t) =
          Set.indicator (Set.Iic (t + 1)) (fun s => psiT s * (kerW t * f false t)) := by
        ext s
        by_cases hs : s ≤ t + 1
        · have hs' : s - 1 ≤ t := by linarith
          rw [Set.indicator_of_mem (show s ∈ Set.Iic (t + 1) from hs)]
          simp only [F, if_pos (And.intro ht hs')]
        · have hs' : ¬ s - 1 ≤ t := by linarith
          rw [Set.indicator_of_notMem (show s ∉ Set.Iic (t + 1) from hs)]
          simp only [F, if_neg (show ¬(2 ≤ t ∧ s - 1 ≤ t) from fun h => hs' h.2)]
      rw [hslice, lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
      have hinter : Set.Iic (t + 1) ∩ Set.Ici (1 : ℝ) = Set.Icc 1 (t + 1) := by
        ext s; simp [and_comm]
      rw [hinter, lintegral_mul_const _ measurable_psiT]
      rw [lintegral_psiT_Icc (by norm_num) (by linarith)]
      rw [← mul_assoc]
      have hcancel : ENNReal.ofReal ((t + 1 + (t + 1)⁻¹) - (1 + (1 : ℝ)⁻¹)) * kerW t = 1 := by
        unfold kerW
        have hpos1 : 0 ≤ (t + 1 + (t + 1)⁻¹) - (1 + (1 : ℝ)⁻¹) := by
          have : 0 < t + 1 := by linarith
          have : 0 ≤ (t + 1)⁻¹ := by positivity
          linarith
        rw [← ENNReal.ofReal_mul hpos1]
        have hval : ((t + 1 + (t + 1)⁻¹) - (1 + (1 : ℝ)⁻¹)) * ((t + 1) / t ^ 2) = 1 := by
          field_simp; ring
        rw [hval, ENNReal.ofReal_one]
      rw [hcancel, one_mul]
    · simp only [Set.indicator_of_notMem (show t ∉ Set.Ici (2 : ℝ) from ht)]
      have hzero : ∀ s, F s t = 0 := fun s => by simp [F, ht]
      simp [hzero]
  unfold pairPsiOut
  rw [← hPart2, ← hPart1]
  abel

/-! ### Elementary Lyapunov Function and Contraction of `Ktab` -/

noncomputable def lyapW (i : Bool) (s : ℝ) : ℝ≥0∞ :=
  if i then
    if 3 < s then ENNReal.ofReal ((21 / 10) * (3 / s) ^ 3) else 0
  else
    if s ≤ 4 then 1 else ENNReal.ofReal ((4 / s) ^ 3)

lemma measurable_lyapW (i : Bool) : Measurable (lyapW i) := by
  cases i
  · unfold lyapW; simp only [Bool.false_eq_true, ↓reduceIte]
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (ENNReal.measurable_ofReal.comp ((measurable_const.div measurable_id).pow_const 3))
  · unfold lyapW; simp only [↓reduceIte]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (ENNReal.measurable_ofReal.comp
        (measurable_const.mul ((measurable_const.div measurable_id).pow_const 3)))
      measurable_const

lemma Ktab_lyapW_le (i : Bool) (s : ℝ) (hs : if i then 3 < s else 2 ≤ s) :
    Ktab lyapW i s ≤ ENNReal.ofReal (19 / 20) * lyapW i s := by
  cases i
  · -- Case i = false, s ≥ 2
    simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
    unfold Ktab tabDom
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    set a := max (3 : ℝ) (s - 1)
    have ha3 : 3 ≤ a := le_max_left 3 (s - 1)
    have ha0 : 0 < a := by linarith
    have hfun : ∀ t ∈ Set.Ioi a, kerW t * lyapW true t =
        ENNReal.ofReal ((21 / 10) * 3 ^ 3) * ENNReal.ofReal (((t + 1) / t ^ 2) * (1 / t ^ 3)) := by
      intro t ht
      have ht3 : 3 < t := lt_of_le_of_lt ha3 ht
      have ht0 : 0 < t := by linarith
      unfold kerW lyapW
      simp only [ht3, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    rw [setLIntegral_congr_fun measurableSet_Ioi hfun]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [lintegral_kerW_mul_inv_cube ha0]
    rw [← ENNReal.ofReal_mul (by positivity)]
    by_cases hs4 : s ≤ 4
    · have ha_eq : a = 3 := max_eq_left (by linarith)
      unfold lyapW
      simp only [Bool.false_eq_true, ↓reduceIte, hs4, mul_one]
      rw [ha_eq]
      apply ENNReal.ofReal_le_ofReal
      norm_num
    · replace hs4 : 4 < s := lt_of_not_ge hs4
      have ha_eq : a = s - 1 := max_eq_right (by linarith)
      unfold lyapW
      simp only [Bool.false_eq_true, ↓reduceIte, not_le.mpr hs4]
      rw [← ENNReal.ofReal_mul (by norm_num), ha_eq]
      apply ENNReal.ofReal_le_ofReal
      have hs1 : 3 < s - 1 := by linarith
      have hs0 : 0 < s := by linarith
      have hrat : s / (s - 1) ≤ 4 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hpow : (s / (s - 1)) ^ 3 ≤ (4 / 3) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hrat 3
      have hmul : (21 / 10 : ℝ) * 3 ^ 3 * (1 / (3 * (s - 1) ^ 3) + 1 / (4 * (s - 1) ^ 4)) =
          (4 / s) ^ 3 * ((21 / 10) * (3 / 4) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1)))) := by
        field_simp
      rw [hmul]
      have hcoeff : (21 / 10 : ℝ) * (3 / 4) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1))) ≤ 19 / 20 := by
        have h1 : 1 / 3 + 1 / (4 * (s - 1)) ≤ 1 / 3 + 1 / (4 * 3) := by
          have : 1 / (4 * (s - 1)) ≤ 1 / (4 * 3) :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        calc (21 / 10 : ℝ) * (3 / 4) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1)))
            ≤ (21 / 10) * (3 / 4) ^ 3 * (4 / 3) ^ 3 * (1 / 3 + 1 / (4 * 3)) := by gcongr
          _ ≤ 19 / 20 := by norm_num
      have hpos4s : 0 ≤ (4 / s) ^ 3 := by positivity
      nlinarith
  · -- Case i = true, s > 3
    simp only [↓reduceIte] at hs ⊢
    unfold Ktab tabDom
    simp only [↓reduceIte, Bool.not_true]
    rw [← setLIntegral_congr Ioi_ae_eq_Ici]
    by_cases hs5 : 5 ≤ s
    · -- s ≥ 5: s - 1 ≥ 4
      have hs1 : 4 ≤ s - 1 := by linarith
      have hfun : ∀ t ∈ Set.Ioi (s - 1), kerW t * lyapW false t =
          ENNReal.ofReal (4 ^ 3) * ENNReal.ofReal (((t + 1) / t ^ 2) * (1 / t ^ 3)) := by
        intro t ht
        have ht4 : ¬ t ≤ 4 := not_le.mpr (lt_of_le_of_lt hs1 ht)
        have ht0 : 0 < t := by linarith [ht.out]
        unfold kerW lyapW
        simp only [Bool.false_eq_true, ↓reduceIte, ht4]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hfun]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [lintegral_kerW_mul_inv_cube (by linarith)]
      rw [← ENNReal.ofReal_mul (by positivity)]
      unfold lyapW
      simp only [hs, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hrat : s / (s - 1) ≤ 5 / 4 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have hpow : (s / (s - 1)) ^ 3 ≤ (5 / 4) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hrat 3
      have hmul : (4 : ℝ) ^ 3 * (1 / (3 * (s - 1) ^ 3) + 1 / (4 * (s - 1) ^ 4)) =
          (3 / s) ^ 3 * ((4 / 3) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1)))) := by
        have hs0 : s ≠ 0 := by linarith
        have hs10 : s - 1 ≠ 0 := by linarith
        field_simp
      rw [hmul]
      have hcoeff : (4 / 3 : ℝ) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1))) ≤
          19 / 20 * (21 / 10) := by
        have h1 : 1 / 3 + 1 / (4 * (s - 1)) ≤ 1 / 3 + 1 / (4 * 4) := by
          have : 1 / (4 * (s - 1)) ≤ 1 / (4 * 4) :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        calc (4 / 3 : ℝ) ^ 3 * (s / (s - 1)) ^ 3 * (1 / 3 + 1 / (4 * (s - 1)))
            ≤ (4 / 3) ^ 3 * (5 / 4) ^ 3 * (1 / 3 + 1 / (4 * 4)) := by gcongr
          _ ≤ 19 / 20 * (21 / 10) := by norm_num
      have hpos3s : 0 ≤ (3 / s) ^ 3 := by positivity
      nlinarith
    · -- 3 < s < 5: split Ioi (s - 1) = Ioc (s - 1) 4 ∪ Ioi 4
      replace hs5 : s < 5 := lt_of_not_ge hs5
      have hunion : Set.Ioi (s - 1) = Set.Ioc (s - 1) 4 ∪ Set.Ioi 4 := by
        ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro h
          by_cases h4 : t ≤ 4
          · exact Or.inl ⟨h, h4⟩
          · exact Or.inr (lt_of_not_ge h4)
        · rintro (⟨h, _⟩ | h)
          · exact h
          · linarith
      have hdisj : Disjoint (Set.Ioc (s - 1) 4) (Set.Ioi 4) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
      rw [hunion, lintegral_union measurableSet_Ioi hdisj]
      have hpiece1 : (∫⁻ t in Set.Ioc (s - 1) 4, kerW t * lyapW false t) =
          ENNReal.ofReal (Real.log (4 / (s - 1)) + (s - 1)⁻¹ - (4 : ℝ)⁻¹) := by
        have hEq : ∀ t ∈ Set.Ioc (s - 1) 4, kerW t * lyapW false t = kerW t := fun t ht => by
          unfold lyapW; simp [ht.2]
        rw [setLIntegral_congr_fun measurableSet_Ioc hEq]
        rw [setLIntegral_congr Ioc_ae_eq_Icc]
        exact lintegral_kerW_Icc (by linarith) (by linarith)
      have hpiece2 : (∫⁻ t in Set.Ioi (4 : ℝ), kerW t * lyapW false t) =
          ENNReal.ofReal (19 / 48) := by
        have hfun : ∀ t ∈ Set.Ioi (4 : ℝ), kerW t * lyapW false t =
            ENNReal.ofReal (4 ^ 3) * ENNReal.ofReal (((t + 1) / t ^ 2) * (1 / t ^ 3)) := by
          intro t ht
          have ht4 : ¬ t ≤ 4 := not_le.mpr ht
          have ht0 : 0 < t := by linarith [ht.out]
          unfold kerW lyapW
          simp only [Bool.false_eq_true, ↓reduceIte, ht4]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        rw [setLIntegral_congr_fun measurableSet_Ioi hfun]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rw [lintegral_kerW_mul_inv_cube (by norm_num)]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; norm_num
      rw [hpiece1, hpiece2]
      have hnn1 : 0 ≤ Real.log (4 / (s - 1)) + (s - 1)⁻¹ - (4 : ℝ)⁻¹ := by
        have hlog : 0 ≤ Real.log (4 / (s - 1)) :=
          Real.log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
        have hinv : (4 : ℝ)⁻¹ ≤ (s - 1)⁻¹ :=
          inv_anti₀ (by linarith) (by linarith)
        linarith
      rw [← ENNReal.ofReal_add hnn1 (by norm_num)]
      unfold lyapW
      simp only [hs, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hlog : Real.log (4 / (s - 1)) ≤ 2 / (s - 1) - (s - 1) / 8 := by
        have hx : 1 ≤ 4 / (s - 1) := (one_le_div (by linarith)).mpr (by linarith)
        have h := log_le_sq_sub_one_div_two hx
        have hEq : ((4 / (s - 1)) ^ 2 - 1) / (2 * (4 / (s - 1))) = 2 / (s - 1) - (s - 1) / 8 := by
          have : s - 1 ≠ 0 := by linarith
          field_simp; ring
        linarith
      have hpoly : 3 / (s - 1) - (s - 1) / 8 + 7 / 48 ≤ 19 / 20 * (21 / 10 * (3 / s) ^ 3) := by
        have hs0 : 0 < s := by linarith
        have hs10 : 0 < s - 1 := by linarith
        have hden : 0 < 9600 * (s - 1) * s ^ 3 := by positivity
        rw [← sub_nonneg]
        have hEq : 19 / 20 * (21 / 10 * (3 / s) ^ 3) - (3 / (s - 1) - (s - 1) / 8 + 7 / 48) =
            ((19413 / 2 : ℝ) * (5 - s) ^ 5 + 41364 * (s - 3) * (5 - s) ^ 4 +
              53766 * (s - 3) ^ 2 * (5 - s) ^ 3 + 19229 * (s - 3) ^ 3 * (5 - s) ^ 2 +
              (2367 / 2) * (s - 3) ^ 4 * (5 - s) + 5263 * (s - 3) ^ 5) /
              (9600 * (s - 1) * s ^ 3) := by
          field_simp; ring
        rw [hEq]
        have hu : 0 ≤ s - 3 := by linarith
        have hv : 0 ≤ 5 - s := by linarith
        positivity
      have hinv_eq : (s - 1)⁻¹ = 1 / (s - 1) := (one_div _).symm
      have h3 : 2 / (s - 1) + 1 / (s - 1) = 3 / (s - 1) := by ring
      linarith

lemma Ktab_iter_lyapW_le (n : ℕ) (i : Bool) (s : ℝ) (hs : if i then 3 < s else 2 ≤ s) :
    (Ktab^[n] lyapW) i s ≤ (ENNReal.ofReal (19 / 20)) ^ n * lyapW i s := by
  induction n generalizing i s with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hpow_ne : (ENNReal.ofReal (19 / 20)) ^ n ≠ ∞ :=
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    calc Ktab (Ktab^[n] lyapW) i s
        ≤ Ktab (fun b t => (ENNReal.ofReal (19 / 20)) ^ n * lyapW b t) i s := by
          unfold Ktab
          refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
          gcongr
          apply ih (!i) t
          cases i
          · simp only [Bool.not_false, ↓reduceIte]
            simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht
            exact ht.1
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
            simp only [↓reduceIte] at hs
            linarith
      _ = (ENNReal.ofReal (19 / 20)) ^ n * Ktab lyapW i s := Ktab_const_mul hpow_ne _ _ _
      _ ≤ (ENNReal.ofReal (19 / 20)) ^ n * (ENNReal.ofReal (19 / 20) * lyapW i s) := by
          gcongr; exact Ktab_lyapW_le i s hs
      _ = (ENNReal.ofReal (19 / 20)) ^ (n + 1) * lyapW i s := by rw [pow_succ]; ring

lemma pairPsiOut_lyapW_lt_top : pairPsiOut lyapW < ∞ := by
  unfold pairPsiOut
  apply ENNReal.add_lt_top.mpr
  constructor
  · have hunion : Set.Ici (2 : ℝ) = Set.Icc 2 4 ∪ Set.Ioi 4 := by
      ext x; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
      constructor
      · intro h
        by_cases h4 : x ≤ 4
        · exact Or.inl ⟨h, h4⟩
        · exact Or.inr (lt_of_not_ge h4)
      · rintro (⟨h, _⟩ | h)
        · exact h
        · linarith
    have hdisj : Disjoint (Set.Icc (2 : ℝ) 4) (Set.Ioi 4) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    rw [hunion, lintegral_union measurableSet_Ioi hdisj]
    apply ENNReal.add_lt_top.mpr
    constructor
    · have h1 : ∀ s ∈ Set.Icc (2 : ℝ) 4, lyapW false s = 1 := fun s hs => by
        unfold lyapW; simp [hs.2]
      rw [setLIntegral_congr_fun measurableSet_Icc h1, setLIntegral_one, Real.volume_Icc]
      exact ENNReal.ofReal_lt_top
    · have hEq : ∀ t ∈ Set.Ioi (4 : ℝ), lyapW false t = ENNReal.ofReal (64 / t ^ 3) := fun t ht => by
        unfold lyapW; simp only [Bool.false_eq_true, ↓reduceIte, not_le.mpr ht.out]
        congr 1; ring
      rw [setLIntegral_congr_fun measurableSet_Ioi hEq]
      rw [lintegral_const_mul_inv_cube (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_lt_top
  · have hle : ∫⁻ s in Set.Ioi (3 : ℝ), psiT s * lyapW true s ≤
        ∫⁻ s in Set.Ioi (3 : ℝ), ENNReal.ofReal ((567 / 10 : ℝ) / s ^ 3) := by
      refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
      have hs3 : 3 < s := hs
      unfold lyapW psiT
      simp only [hs3, ↓reduceIte]
      have hpsi : ENNReal.ofReal (1 - 1 / s ^ 2) ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have : 0 ≤ 1 / s ^ 2 := by positivity
        linarith
      have hEq : (21 / 10 : ℝ) * (3 / s) ^ 3 = (567 / 10 : ℝ) / s ^ 3 := by ring
      rw [hEq]
      calc ENNReal.ofReal (1 - 1 / s ^ 2) * ENNReal.ofReal ((567 / 10 : ℝ) / s ^ 3)
          ≤ 1 * ENNReal.ofReal ((567 / 10 : ℝ) / s ^ 3) := by gcongr
        _ = ENNReal.ofReal ((567 / 10 : ℝ) / s ^ 3) := one_mul _
    refine lt_of_le_of_lt hle ?_
    rw [lintegral_const_mul_inv_cube (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_lt_top

lemma pairNu0_lyapW_lt_top : pairNu0 lyapW < ∞ := by
  have hle : pairNu0 lyapW ≤ pairPsiOut lyapW := by
    unfold pairNu0 pairPsiOut
    refine le_trans ?_ le_self_add
    refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
    have ht2 : 2 ≤ t := ht
    have hk : kerW t ≤ 1 := by
      unfold kerW
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_one (by positivity)]
      nlinarith
    calc kerW t * lyapW false t ≤ 1 * lyapW false t := by gcongr
      _ = lyapW false t := one_mul _
  exact lt_of_le_of_lt hle pairPsiOut_lyapW_lt_top

/-- Master Green's sum identity: for any measurable `f` dominated by `C * lyapW` outside `A`,
    `∑' m, pairNu0 (Ktab^[m] f) = (3 / 4) * pairPsiOut f`. -/
lemma tsum_pairNu0_Ktab {f : Bool → ℝ → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    {C : ℝ≥0∞} (hC : C ≠ ∞) (hdom : ∀ i s, (if i then 3 < s else 2 ≤ s) → f i s ≤ C * lyapW i s) :
    (∑' m : ℕ, pairNu0 (Ktab^[m] f)) = ENNReal.ofReal (3 / 4) * pairPsiOut f := by
  have hmeas_iter : ∀ n i, Measurable ((Ktab^[n] f) i) := by
    intro n
    induction n with
    | zero => exact hf
    | succ n ih =>
      intro i
      rw [Function.iterate_succ_apply']
      exact measurable_Ktab ih i
  have hdom_iter : ∀ n i s, (if i then 3 < s else 2 ≤ s) →
      (Ktab^[n] f) i s ≤ C * ((ENNReal.ofReal (19 / 20)) ^ n * lyapW i s) := by
    intro n
    induction n with
    | zero => intro i s hs; simpa using hdom i s hs
    | succ n ih =>
      intro i s hs
      rw [Function.iterate_succ_apply']
      have hpow_ne : (ENNReal.ofReal (19 / 20)) ^ n ≠ ∞ :=
        ENNReal.pow_ne_top ENNReal.ofReal_ne_top
      calc Ktab (Ktab^[n] f) i s
          ≤ Ktab (fun b t => C * ((ENNReal.ofReal (19 / 20)) ^ n * lyapW b t)) i s := by
            unfold Ktab
            refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
            gcongr
            apply ih (!i) t
            cases i
            · simp only [Bool.not_false, ↓reduceIte]
              simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht
              exact ht.1
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
              simp only [↓reduceIte] at hs; linarith
        _ = C * ((ENNReal.ofReal (19 / 20)) ^ n * Ktab lyapW i s) := by
            rw [Ktab_const_mul hC, Ktab_const_mul hpow_ne]
        _ ≤ C * ((ENNReal.ofReal (19 / 20)) ^ n * (ENNReal.ofReal (19 / 20) * lyapW i s)) := by
            gcongr; exact Ktab_lyapW_le i s hs
        _ = C * ((ENNReal.ofReal (19 / 20)) ^ (n + 1) * lyapW i s) := by rw [pow_succ]; ring
  have htele : ∀ N : ℕ, pairPsiOut f =
      ENNReal.ofReal (4 / 3) * (∑ m ∈ Finset.range N, pairNu0 (Ktab^[m] f)) +
      pairPsiOut (Ktab^[N] f) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, add_assoc]
      have hstep := pairPsiOut_eq_nu0_add_Ktab (hmeas_iter N)
      rw [Function.iterate_succ_apply', ← hstep]
      exact ih
  have hrem_le : ∀ N : ℕ, pairPsiOut (Ktab^[N] f) ≤
      C * (ENNReal.ofReal (19 / 20)) ^ N * pairPsiOut lyapW := by
    intro N
    unfold pairPsiOut
    have hCN : C * (ENNReal.ofReal (19 / 20)) ^ N ≠ ∞ :=
      ENNReal.mul_ne_top hC (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    have h1 : (∫⁻ s in Set.Ici (2 : ℝ), (Ktab^[N] f) false s) ≤
        C * (ENNReal.ofReal (19 / 20)) ^ N * (∫⁻ s in Set.Ici (2 : ℝ), lyapW false s) := by
      rw [← lintegral_const_mul' _ _ hCN]
      refine setLIntegral_mono' measurableSet_Ici fun s hs => ?_
      simpa [mul_assoc] using hdom_iter N false s hs
    have h2 : (∫⁻ s in Set.Ioi (3 : ℝ), psiT s * (Ktab^[N] f) true s) ≤
        C * (ENNReal.ofReal (19 / 20)) ^ N * (∫⁻ s in Set.Ioi (3 : ℝ), psiT s * lyapW true s) := by
      rw [← lintegral_const_mul' _ _ hCN]
      refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
      have hdom' := hdom_iter N true s hs
      calc psiT s * (Ktab^[N] f) true s
          ≤ psiT s * (C * ((ENNReal.ofReal (19 / 20)) ^ N * lyapW true s)) := by gcongr
        _ = C * (ENNReal.ofReal (19 / 20)) ^ N * (psiT s * lyapW true s) := by ring
    rw [mul_add]
    exact add_le_add h1 h2
  have hrem_zero : Tendsto (fun N => pairPsiOut (Ktab^[N] f)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le) hrem_le
    have hpow : Tendsto (fun N : ℕ => (ENNReal.ofReal (19 / 20)) ^ N) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
        rw [← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num))
    have h1 := ENNReal.Tendsto.const_mul hpow (Or.inr hC)
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr pairPsiOut_lyapW_lt_top.ne)
    simpa using h2
  have hsum_lim : Tendsto (fun N => ENNReal.ofReal (4 / 3) * (∑ m ∈ Finset.range N, pairNu0 (Ktab^[m] f)))
      atTop (𝓝 (ENNReal.ofReal (4 / 3) * (∑' m : ℕ, pairNu0 (Ktab^[m] f)))) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_nat_tsum _) (Or.inr ENNReal.ofReal_ne_top)
  have hboth : Tendsto (fun N => ENNReal.ofReal (4 / 3) * (∑ m ∈ Finset.range N, pairNu0 (Ktab^[m] f)) +
      pairPsiOut (Ktab^[N] f)) atTop (𝓝 (ENNReal.ofReal (4 / 3) * (∑' m : ℕ, pairNu0 (Ktab^[m] f)) + 0)) :=
    hsum_lim.add hrem_zero
  have hconst : Tendsto (fun _ : ℕ => pairPsiOut f) atTop (𝓝 (pairPsiOut f)) := tendsto_const_nhds
  have hEq43 : pairPsiOut f = ENNReal.ofReal (4 / 3) * (∑' m : ℕ, pairNu0 (Ktab^[m] f)) := by
    have := tendsto_nhds_unique hconst (hboth.congr fun N => (htele N).symm)
    simpa using this
  rw [hEq43, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-! ## Section 3: First-Hit Measures, Renewal Measure `μ`, `hRen` Hypotheses, and `M ≤ 8` -/

lemma ennreal_tsum_eq_zero_add (f : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, f n) = f 0 + ∑' n : ℕ, f (n + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun n => ?_
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ', add_comm]
      exact le_iSup (fun k => f 0 + ∑ i ∈ Finset.range k, f (i + 1)) n
  · refine iSup_le fun n => ?_
    have h : f 0 + ∑ i ∈ Finset.range n, f (i + 1) = ∑ i ∈ Finset.range (n + 1), f i := by
      rw [Finset.sum_range_succ', add_comm]
    rw [h]
    exact le_iSup (fun k => ∑ i ∈ Finset.range k, f i) (n + 1)

/-- Recursive raw set-function for first-hit log-decrement distribution (before wrapping as Measure). -/
noncomputable def hitFun : ℕ → Bool → ℝ → Set ℝ → ℝ≥0∞
  | 0, true, _, _ => 0
  | 0, false, s, E => ∫⁻ t in Set.Icc (s - 1) 3, kerW t * E.indicator 1 (step t)
  | n + 1, i, s, E =>
    ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' E)

lemma measurable_hitFun_shift (n : ℕ) (i : Bool) {E : Set ℝ} (hE : MeasurableSet E) :
    Measurable (fun p : ℝ × ℝ => hitFun n i p.1 ((fun x => x + p.2) ⁻¹' E)) := by
  induction n generalizing i with
  | zero =>
    cases i
    · have hEq : (fun p : ℝ × ℝ => hitFun 0 false p.1 ((fun x => x + p.2) ⁻¹' E)) =
          fun p => ∫⁻ t, (if p.1 - 1 ≤ t ∧ t ≤ 3 then kerW t * E.indicator 1 (step t + p.2) else 0) ∂volume := by
        ext p
        unfold hitFun
        rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun t => ?_
        by_cases ht : p.1 - 1 ≤ t ∧ t ≤ 3
        · rw [Set.indicator_of_mem (show t ∈ Set.Icc (p.1 - 1) 3 from ht), if_pos ht]
          simp [Set.indicator_apply]
        · rw [Set.indicator_of_notMem (show t ∉ Set.Icc (p.1 - 1) 3 from ht), if_neg ht]
      rw [hEq]
      refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
        (f := fun q : (ℝ × ℝ) × ℝ => if q.1.1 - 1 ≤ q.2 ∧ q.2 ≤ 3 then kerW q.2 * E.indicator 1 (step q.2 + q.1.2) else 0) ?_
      have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 - 1 ≤ q.2 ∧ q.2 ≤ 3} :=
        (measurableSet_le ((measurable_fst.comp measurable_fst).sub measurable_const) measurable_snd).inter
          (measurableSet_le measurable_snd measurable_const)
      have hind : Measurable (fun q : (ℝ × ℝ) × ℝ => E.indicator (1 : ℝ → ℝ≥0∞) (step q.2 + q.1.2)) :=
        (measurable_const.indicator hE).comp
          ((measurable_step.comp measurable_snd).add (measurable_snd.comp measurable_fst))
      exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul hind) measurable_const
    · simp [hitFun]
  | succ n ih =>
    have hEq : (fun p : ℝ × ℝ => hitFun (n + 1) i p.1 ((fun x => x + p.2) ⁻¹' E)) =
        fun p => ∫⁻ t, (if t ∈ tabDom i p.1 then
          kerW t * hitFun n (!i) t ((fun x => x + (step t + p.2)) ⁻¹' E) else 0) ∂volume := by
      ext p
      change ∫⁻ t in tabDom i p.1, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' ((fun x => x + p.2) ⁻¹' E)) = _
      rw [← lintegral_indicator (measurableSet_tabDom i p.1)]
      refine lintegral_congr fun t => ?_
      have hpre : (fun x => x + step t) ⁻¹' ((fun x => x + p.2) ⁻¹' E) =
          (fun x => x + (step t + p.2)) ⁻¹' E := by
        ext x; simp [add_assoc]
      by_cases ht : t ∈ tabDom i p.1
      · rw [Set.indicator_of_mem ht, if_pos ht, hpre]
      · rw [Set.indicator_of_notMem ht, if_neg ht]
    rw [hEq]
    refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
      (f := fun q : (ℝ × ℝ) × ℝ => if q.2 ∈ tabDom i q.1.1 then
        kerW q.2 * hitFun n (!i) q.2 ((fun x => x + (step q.2 + q.1.2)) ⁻¹' E) else 0) ?_
    have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ∈ tabDom i q.1.1} := by
      cases i
      · change MeasurableSet {q : (ℝ × ℝ) × ℝ | max 3 (q.1.1 - 1) < q.2}
        exact measurableSet_lt
          (measurable_const.max ((measurable_fst.comp measurable_fst).sub measurable_const))
          measurable_snd
      · change MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 - 1 ≤ q.2}
        exact measurableSet_le ((measurable_fst.comp measurable_fst).sub measurable_const) measurable_snd
    have hrec : Measurable (fun q : (ℝ × ℝ) × ℝ =>
        hitFun n (!i) q.2 ((fun x => x + (step q.2 + q.1.2)) ⁻¹' E)) :=
      (ih (!i)).comp (measurable_snd.prodMk
        ((measurable_step.comp measurable_snd).add (measurable_snd.comp measurable_fst)))
    exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul hrec) measurable_const

lemma measurable_hitFun_step (n : ℕ) (i : Bool) {E : Set ℝ} (hE : MeasurableSet E) :
    Measurable (fun t : ℝ => hitFun n i t ((fun x => x + step t) ⁻¹' E)) :=
  (measurable_hitFun_shift n i hE).comp (measurable_id.prodMk measurable_step)

lemma hitFun_empty (n : ℕ) (i : Bool) (s : ℝ) : hitFun n i s ∅ = 0 := by
  induction n generalizing i s with
  | zero => cases i <;> simp [hitFun]
  | succ n ih =>
    unfold hitFun
    simp [Set.preimage_empty, ih]

lemma hitFun_iUnion (n : ℕ) (i : Bool) (s : ℝ) {f : ℕ → Set ℝ}
    (hf : ∀ k, MeasurableSet (f k)) (hd : Pairwise (Function.onFun Disjoint f)) :
    hitFun n i s (⋃ k, f k) = ∑' k, hitFun n i s (f k) := by
  induction n generalizing i s f with
  | zero =>
    cases i
    · unfold hitFun
      have h1 : ∀ t, kerW t * (⋃ k, f k).indicator (1 : ℝ → ℝ≥0∞) (step t) =
          ∑' k, kerW t * (f k).indicator 1 (step t) := by
        intro t
        have hind : (⋃ k, f k).indicator (1 : ℝ → ℝ≥0∞) (step t) =
            ∑' k, (f k).indicator (1 : ℝ → ℝ≥0∞) (step t) := by
          by_cases hmem : step t ∈ ⋃ k, f k
          · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hmem
            rw [Set.indicator_of_mem hmem, tsum_eq_single k₀]
            · simp [Set.indicator_of_mem hk₀]
            · intro k hk
              have hnot : step t ∉ f k := fun h =>
                Set.disjoint_left.mp (hd hk) h hk₀
              exact Set.indicator_of_notMem hnot _
          · rw [Set.indicator_of_notMem hmem]
            symm; refine ENNReal.tsum_eq_zero.mpr fun k => ?_
            exact Set.indicator_of_notMem (fun hk => hmem (Set.mem_iUnion.mpr ⟨k, hk⟩)) _
        rw [hind, ← ENNReal.tsum_mul_left]
      simp_rw [h1]
      exact lintegral_tsum fun k =>
        (measurable_kerW.mul ((measurable_const.indicator (hf k)).comp measurable_step)).aemeasurable
    · simp [hitFun]
  | succ n ih =>
    change ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (⋃ k, f k)) =
      ∑' k, ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (f k))
    have h1 : ∀ t, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (⋃ k, f k)) =
        ∑' k, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (f k)) := by
      intro t
      rw [Set.preimage_iUnion, ih (!i) t
        (fun k => (hf k).preimage (measurable_add_const (step t)))
        (fun k l hkl => (hd hkl).preimage _), ← ENNReal.tsum_mul_left]
    simp_rw [h1]
    exact lintegral_tsum fun k =>
      (measurable_kerW.mul (measurable_hitFun_step n (!i) (hf k))).aemeasurable

noncomputable def hitMeas (n : ℕ) (i : Bool) (s : ℝ) : Measure ℝ :=
  Measure.ofMeasurable (fun E _ => hitFun n i s E) (hitFun_empty n i s)
    (fun _ hf hd => hitFun_iUnion n i s hf hd)

lemma hitMeas_apply (n : ℕ) (i : Bool) (s : ℝ) {E : Set ℝ} (hE : MeasurableSet E) :
    hitMeas n i s E = hitFun n i s E :=
  Measure.ofMeasurable_apply E hE

/-- General helper: if a measure `ν` satisfies `ν E = ∫⁻ t in S, w t * κ t E` on measurable sets,
    then `∫⁻ x, g x ∂ν = ∫⁻ t in S, w t * ∫⁻ x, g x ∂(κ t)` for all measurable `g`. -/
lemma lintegral_eq_setLIntegral_kernel {ν : Measure ℝ} {S : Set ℝ} {w : ℝ → ℝ≥0∞}
    {κ : ℝ → Measure ℝ} (hw : Measurable w)
    (hmeas : ∀ E, MeasurableSet E → Measurable (fun t => κ t E))
    (happly : ∀ E, MeasurableSet E → ν E = ∫⁻ t in S, w t * κ t E)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂ν = ∫⁻ t in S, w t * ∫⁻ x, g x ∂(κ t) := by
  have hsf : ∀ f : SimpleFunc ℝ ℝ≥0∞,
      ∫⁻ x, f x ∂ν = ∫⁻ t in S, w t * ∫⁻ x, f x ∂(κ t) := by
    intro f
    refine SimpleFunc.induction ?_ ?_ f
    · intro c E hE
      have hcoe : (SimpleFunc.piecewise E hE (SimpleFunc.const ℝ c) (SimpleFunc.const ℝ 0) : ℝ → ℝ≥0∞) =
          E.indicator (fun _ => c) := by
        ext x; by_cases hx : x ∈ E <;> simp [hx]
      rw [hcoe, lintegral_indicator_const hE, happly E hE]
      have h2 : ∀ t, ∫⁻ x, E.indicator (fun _ => c) x ∂(κ t) = c * κ t E := fun t =>
        lintegral_indicator_const hE c
      simp_rw [h2]
      have h3 : ∀ t, w t * (c * κ t E) = c * (w t * κ t E) := fun t => by ring
      simp_rw [h3]
      rw [lintegral_const_mul c (f := fun t => w t * κ t E) (hw.mul (hmeas E hE))]
    · intro f1 f2 _ ih1 ih2
      simp only [SimpleFunc.coe_add, Pi.add_apply]
      rw [lintegral_add_left f1.measurable, ih1, ih2]
      have h2 : ∀ t, ∫⁻ x, (f1 x + f2 x) ∂(κ t) = (∫⁻ x, f1 x ∂(κ t)) + (∫⁻ x, f2 x ∂(κ t)) :=
        fun t => lintegral_add_left f1.measurable _
      simp_rw [h2, mul_add]
      have hf1_m : Measurable (fun t => ∫⁻ x, f1 x ∂(κ t)) := by
        have hsum : (fun t => ∫⁻ x, f1 x ∂(κ t)) =
            fun t => ∑ c ∈ f1.range, c * κ t (f1 ⁻¹' {c}) := by
          ext t; exact SimpleFunc.lintegral_eq_lintegral f1 (κ t)
        rw [hsum]
        exact Finset.measurable_sum _ fun c _ =>
          measurable_const.mul (hmeas _ (f1.measurableSet_fiber c))
      exact (lintegral_add_left (f := fun t => w t * ∫⁻ x, f1 x ∂(κ t)) (hw.mul hf1_m) _).symm
  have hsup := SimpleFunc.iSup_eapprox_apply hg
  have hmono := SimpleFunc.monotone_eapprox g
  calc ∫⁻ x, g x ∂ν
      = ∫⁻ x, ⨆ n, (SimpleFunc.eapprox g n : ℝ → ℝ≥0∞) x ∂ν := by
        refine lintegral_congr fun x => (hsup x).symm
    _ = ⨆ n, ∫⁻ x, SimpleFunc.eapprox g n x ∂ν :=
        lintegral_iSup (fun n => (SimpleFunc.eapprox g n).measurable) hmono
    _ = ⨆ n, ∫⁻ t in S, w t * ∫⁻ x, SimpleFunc.eapprox g n x ∂(κ t) := by
        simp_rw [hsf]
    _ = ∫⁻ t in S, ⨆ n, w t * ∫⁻ x, SimpleFunc.eapprox g n x ∂(κ t) := by
        symm
        refine lintegral_iSup ?_ (fun m n hmn t => by gcongr; exact hmono hmn _)
        intro n
        refine hw.mul ?_
        have hsum : (fun t => ∫⁻ x, SimpleFunc.eapprox g n x ∂(κ t)) =
            fun t => ∑ c ∈ (SimpleFunc.eapprox g n).range,
              c * κ t ((SimpleFunc.eapprox g n) ⁻¹' {c}) := by
          ext t; exact SimpleFunc.lintegral_eq_lintegral _ _
        rw [hsum]
        exact Finset.measurable_sum _ fun c _ =>
          measurable_const.mul (hmeas _ ((SimpleFunc.eapprox g n).measurableSet_fiber c))
    _ = ∫⁻ t in S, w t * ∫⁻ x, g x ∂(κ t) := by
        refine lintegral_congr fun t => ?_
        rw [← ENNReal.mul_iSup]
        congr 1
        rw [← lintegral_iSup (fun n => (SimpleFunc.eapprox g n).measurable) hmono]
        exact lintegral_congr fun x => hsup x

lemma lintegral_hitMeas_zero_false (s : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(hitMeas 0 false s) = ∫⁻ t in Set.Icc (s - 1) 3, kerW t * g (step t) := by
  have h1 := lintegral_eq_setLIntegral_kernel
    (ν := hitMeas 0 false s) (S := Set.Icc (s - 1) 3) (w := kerW)
    (κ := fun t => Measure.dirac (step t)) measurable_kerW
    (fun E hE => by
      have : (fun t => Measure.dirac (step t) E) = fun t => E.indicator 1 (step t) := by
        ext t; exact Measure.dirac_apply' _ hE
      rw [this]
      exact (measurable_const.indicator hE).comp measurable_step)
    (fun E hE => by
      rw [hitMeas_apply _ _ _ hE]
      unfold hitFun
      refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      rw [Measure.dirac_apply' _ hE])
    hg
  rw [h1]
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  rw [lintegral_dirac' _ hg]

lemma lintegral_hitMeas_zero_true (s : ℝ) {g : ℝ → ℝ≥0∞} :
    ∫⁻ x, g x ∂(hitMeas 0 true s) = 0 := by
  have h0 : hitMeas 0 true s = 0 := by
    ext E hE; rw [hitMeas_apply _ _ _ hE]; simp [hitFun]
  rw [h0, lintegral_zero_measure]

lemma lintegral_hitMeas_succ (n : ℕ) (i : Bool) (s : ℝ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(hitMeas (n + 1) i s) =
      ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, g (x + step t) ∂(hitMeas n (!i) t) := by
  have h1 := lintegral_eq_setLIntegral_kernel
    (ν := hitMeas (n + 1) i s) (S := tabDom i s) (w := kerW)
    (κ := fun t => (hitMeas n (!i) t).map (fun x => x + step t)) measurable_kerW
    (fun E hE => by
      have : (fun t => (hitMeas n (!i) t).map (fun x => x + step t) E) =
          fun t => hitFun n (!i) t ((fun x => x + step t) ⁻¹' E) := by
        ext t
        rw [Measure.map_apply (measurable_add_const (step t)) hE,
          hitMeas_apply _ _ _ (hE.preimage (measurable_add_const (step t)))]
      rw [this]
      exact measurable_hitFun_step n (!i) hE)
    (fun E hE => by
      rw [hitMeas_apply _ _ _ hE]
      change ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' E) = _
      refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
      rw [Measure.map_apply (measurable_add_const (step t)) hE,
        hitMeas_apply _ _ _ (hE.preimage (measurable_add_const (step t)))])
    hg
  rw [h1]
  refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
  rw [lintegral_map hg (measurable_add_const (step t))]

/-- The `(n + 2)`-step return measure to `A` starting from `A`. -/
noncomputable def muStep (n : ℕ) : Measure ℝ :=
  Measure.ofMeasurable
    (fun E _ => ∫⁻ t in Set.Ici (2 : ℝ), kerW t * hitFun n false t ((fun x => x + step t) ⁻¹' E))
    (by simp [hitFun_empty])
    (fun f hf hd => by
      have h1 : ∀ t, kerW t * hitFun n false t ((fun x => x + step t) ⁻¹' (⋃ k, f k)) =
          ∑' k, kerW t * hitFun n false t ((fun x => x + step t) ⁻¹' (f k)) := by
        intro t
        rw [Set.preimage_iUnion, hitFun_iUnion n false t
          (fun k => (hf k).preimage (measurable_add_const (step t)))
          (fun k l hkl => (hd hkl).preimage _), ← ENNReal.tsum_mul_left]
      simp_rw [h1]
      exact lintegral_tsum fun k =>
        (measurable_kerW.mul (measurable_hitFun_step n false (hf k))).aemeasurable)

lemma muStep_apply (n : ℕ) {E : Set ℝ} (hE : MeasurableSet E) :
    muStep n E = ∫⁻ t in Set.Ici (2 : ℝ), kerW t * hitMeas n false t ((fun x => x + step t) ⁻¹' E) := by
  unfold muStep
  rw [Measure.ofMeasurable_apply E hE]
  refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [hitMeas_apply _ _ _ (hE.preimage (measurable_add_const (step t)))]

lemma lintegral_muStep (n : ℕ) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂(muStep n) =
      ∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∫⁻ x, g (x + step t) ∂(hitMeas n false t) := by
  have h1 := lintegral_eq_setLIntegral_kernel
    (ν := muStep n) (S := Set.Ici (2 : ℝ)) (w := kerW)
    (κ := fun t => (hitMeas n false t).map (fun x => x + step t)) measurable_kerW
    (fun E hE => by
      have : (fun t => (hitMeas n false t).map (fun x => x + step t) E) =
          fun t => hitFun n false t ((fun x => x + step t) ⁻¹' E) := by
        ext t
        rw [Measure.map_apply (measurable_add_const (step t)) hE,
          hitMeas_apply _ _ _ (hE.preimage (measurable_add_const (step t)))]
      rw [this]
      exact measurable_hitFun_step n false hE)
    (fun E hE => by
      rw [muStep_apply n hE]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      rw [Measure.map_apply (measurable_add_const (step t)) hE])
    hg
  rw [h1]
  refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [lintegral_map hg (measurable_add_const (step t))]

/-- Total first-hit measure from `(i, s)` into `A`. -/
noncomputable def hitTotal (i : Bool) (s : ℝ) : Measure ℝ :=
  Measure.sum (fun n => hitMeas n i s)

/-- The renewal probability measure `μ` of log-decrements between visits to `A`. -/
noncomputable def muRen : Measure ℝ :=
  Measure.sum muStep

lemma hitMeas_univ (n : ℕ) (i : Bool) (s : ℝ) :
    hitMeas n i s Set.univ = (Ktab^[n] (Khit (fun _ _ => 1))) i s := by
  induction n generalizing i s with
  | zero =>
    rw [hitMeas_apply _ _ _ MeasurableSet.univ]
    cases i <;> simp [hitFun, Khit]
  | succ n ih =>
    rw [hitMeas_apply _ _ _ MeasurableSet.univ, Function.iterate_succ_apply']
    change ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' Set.univ) =
      ∫⁻ t in tabDom i s, kerW t * (Ktab^[n] (Khit (fun _ _ => 1))) (!i) t
    refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
    rw [Set.preimage_univ, ← hitMeas_apply _ _ _ MeasurableSet.univ, ih]

lemma muStep_univ (n : ℕ) :
    muStep n Set.univ = pairNu0 (Ktab^[n] (Khit (fun _ _ => 1))) := by
  rw [muStep_apply n MeasurableSet.univ]
  unfold pairNu0
  refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
  rw [Set.preimage_univ, hitMeas_univ]

lemma Khit_one_le_lyapW (i : Bool) (s : ℝ) (hs : if i then 3 < s else 2 ≤ s) :
    Khit (fun _ _ => 1) i s ≤ ENNReal.ofReal (Real.log 3 + 2 / 3) * lyapW i s := by
  cases i
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs
    unfold Khit
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
    by_cases hs4 : s ≤ 4
    · unfold lyapW
      simp only [Bool.false_eq_true, ↓reduceIte, hs4, mul_one]
      have hsub : Set.Icc (s - 1) 3 ⊆ Set.Icc (1 : ℝ) 3 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
      calc ∫⁻ t in Set.Icc (s - 1) 3, kerW t
          ≤ ∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t := lintegral_mono_set hsub
        _ = ENNReal.ofReal (Real.log 3 + 2 / 3) := by
            rw [lintegral_kerW_Icc (by norm_num) (by norm_num)]
            congr 1; norm_num; ring
    · have hempty : Set.Icc (s - 1) 3 = ∅ := Set.Icc_eq_empty (by linarith)
      rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
      exact bot_le
  · simp [Khit]

lemma measurable_Khit_one (i : Bool) : Measurable (Khit (fun _ _ => 1) i) := by
  cases i
  · have hEq : Khit (fun _ _ => 1) false =
        fun s => ∫⁻ t, (if s - 1 ≤ t ∧ t ≤ 3 then kerW t else 0) ∂volume := by
      ext s
      unfold Khit
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun t => ?_
      by_cases ht : s - 1 ≤ t ∧ t ≤ 3
      · rw [Set.indicator_of_mem (show t ∈ Set.Icc (s - 1) 3 from ht), if_pos ht]
      · rw [Set.indicator_of_notMem (show t ∉ Set.Icc (s - 1) 3 from ht), if_neg ht]
    rw [hEq]
    refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
      (f := fun p : ℝ × ℝ => if p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3 then kerW p.2 else 0) ?_
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3} :=
      (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    exact Measurable.ite hset (measurable_kerW.comp measurable_snd) measurable_const
  · unfold Khit; simp only [↓reduceIte]; exact measurable_const

/-- `muRen` is a probability measure: `muRen Set.univ = 1`. -/
local instance isProbabilityMeasure_muRen : IsProbabilityMeasure muRen := by
  constructor
  unfold muRen
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [muStep_univ]
  rw [tsum_pairNu0_Ktab measurable_Khit_one ENNReal.ofReal_ne_top Khit_one_le_lyapW]
  rw [pairPsiOut_Khit measurable_const]
  unfold pairPsiIn
  simp only [mul_one]
  rw [lintegral_psiT_Icc_one_three, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

lemma hitMeas_support (n : ℕ) (i : Bool) (s : ℝ) (hs : if i then 3 < s else 2 ≤ s) :
    hitMeas n i s (Set.Ioc 0 ((n + 1 : ℝ) * Real.log 2))ᶜ = 0 := by
  induction n generalizing i s with
  | zero =>
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs
      have hmeas : MeasurableSet (Set.Ioc 0 ((↑(0 : ℕ) + 1 : ℝ) * Real.log 2))ᶜ :=
        measurableSet_Ioc.compl
      rw [hitMeas_apply _ _ _ hmeas]
      unfold hitFun
      have h0 : ∀ t ∈ Set.Icc (s - 1) 3,
          kerW t * (Set.Ioc 0 ((↑(0 : ℕ) + 1 : ℝ) * Real.log 2))ᶜ.indicator 1 (step t) = 0 := by
        intro t ht
        have ht1 : 1 ≤ t := by linarith [ht.1]
        have hmem : step t ∈ Set.Ioc 0 ((↑(0 : ℕ) + 1 : ℝ) * Real.log 2) :=
          ⟨step_pos (t := t) (by linarith), by simpa using step_le_log_two ht1⟩
        rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hmem), mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Icc h0, lintegral_zero]
    · rw [hitMeas_apply _ _ _ measurableSet_Ioc.compl]; simp [hitFun]
  | succ n ih =>
    have hmeas : MeasurableSet (Set.Ioc 0 ((↑(n + 1) + 1 : ℝ) * Real.log 2))ᶜ :=
      measurableSet_Ioc.compl
    rw [hitMeas_apply _ _ _ hmeas]
    change ∫⁻ t in tabDom i s, kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (Set.Ioc 0 ((↑(n + 1) + 1 : ℝ) * Real.log 2))ᶜ) = 0
    have h0 : ∀ t ∈ tabDom i s,
        kerW t * hitFun n (!i) t ((fun x => x + step t) ⁻¹' (Set.Ioc 0 ((↑(n + 1) + 1 : ℝ) * Real.log 2))ᶜ) = 0 := by
      intro t ht
      have hdom' : if !i then 3 < t else 2 ≤ t := by
        cases i
        · simp only [Bool.not_false, ↓reduceIte]
          simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht
          exact ht.1
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
          simp only [↓reduceIte] at hs; linarith
      have ht1 : 1 ≤ t := by
        cases i
        · simp only [Bool.not_false, ↓reduceIte] at hdom'; linarith
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdom'; linarith
      have hsub : (fun x => x + step t) ⁻¹' (Set.Ioc 0 ((↑(n + 1) + 1 : ℝ) * Real.log 2))ᶜ ⊆
          (Set.Ioc 0 ((n + 1 : ℝ) * Real.log 2))ᶜ := by
        intro x hx
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ioc] at hx ⊢
        intro hmem
        apply hx
        have hs1 := step_pos (t := t) (by linarith)
        have hs2 := step_le_log_two ht1
        refine ⟨by linarith [hmem.1], ?_⟩
        have hcast : ((↑(n + 1) + 1 : ℝ) * Real.log 2) = (↑n + 1 : ℝ) * Real.log 2 + Real.log 2 := by
          push_cast; ring
        linarith [hmem.2]
      rw [← hitMeas_apply _ _ _ (hmeas.preimage (measurable_add_const (step t)))]
      have hle : hitMeas n (!i) t ((fun x => x + step t) ⁻¹' (Set.Ioc 0 ((↑(n + 1) + 1 : ℝ) * Real.log 2))ᶜ) ≤
          hitMeas n (!i) t (Set.Ioc 0 ((n + 1 : ℝ) * Real.log 2))ᶜ := measure_mono hsub
      rw [ih (!i) t hdom'] at hle
      rw [nonpos_iff_eq_zero.mp hle, mul_zero]
    rw [setLIntegral_congr_fun (measurableSet_tabDom i s) h0, lintegral_zero]

lemma muStep_support (n : ℕ) :
    muStep n (Set.Ioc 0 ((n + 2 : ℝ) * Real.log 2))ᶜ = 0 := by
  have hmeas : MeasurableSet (Set.Ioc 0 ((n + 2 : ℝ) * Real.log 2))ᶜ := measurableSet_Ioc.compl
  rw [muStep_apply n hmeas]
  have h0 : ∀ t ∈ Set.Ici (2 : ℝ),
      kerW t * hitMeas n false t ((fun x => x + step t) ⁻¹' (Set.Ioc 0 ((n + 2 : ℝ) * Real.log 2))ᶜ) = 0 := by
    intro t ht
    have ht2 : 2 ≤ t := ht
    have hsub : (fun x => x + step t) ⁻¹' (Set.Ioc 0 ((n + 2 : ℝ) * Real.log 2))ᶜ ⊆
        (Set.Ioc 0 ((n + 1 : ℝ) * Real.log 2))ᶜ := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_Ioc] at hx ⊢
      intro hmem
      apply hx
      have hs1 := step_pos (t := t) (by linarith)
      have hs2 := step_le_log_two (t := t) (by linarith)
      refine ⟨by linarith [hmem.1], ?_⟩
      have hcast : ((↑n + 2 : ℝ) * Real.log 2) = (↑n + 1 : ℝ) * Real.log 2 + Real.log 2 := by ring
      linarith [hmem.2]
    have hle := measure_mono (μ := hitMeas n false t) hsub
    rw [hitMeas_support n false t ht2] at hle
    rw [nonpos_iff_eq_zero.mp hle, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ici h0, lintegral_zero]

lemma muRen_Iic_zero : muRen (Set.Iic (0 : ℝ)) = 0 := by
  unfold muRen
  rw [Measure.sum_apply _ measurableSet_Iic]
  have h0 : ∀ n : ℕ, muStep n (Set.Iic (0 : ℝ)) = 0 := by
    intro n
    have hsub : Set.Iic (0 : ℝ) ⊆ (Set.Ioc 0 ((n + 2 : ℝ) * Real.log 2))ᶜ := by
      intro x hx hmem; exact not_lt_of_ge hx hmem.1
    exact measure_mono_null hsub (muStep_support n)
  simp [h0]

lemma muRen_ae_pos : ∀ᵐ x ∂muRen, 0 < x := by
  rw [ae_iff]
  have : {x : ℝ | ¬ 0 < x} = Set.Iic (0 : ℝ) := by ext x; simp
  rw [this]
  exact muRen_Iic_zero

lemma muStep_univ_le (n : ℕ) :
    muStep n Set.univ ≤ ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n * pairNu0 lyapW := by
  rw [muStep_univ]
  have hdom : ∀ i s, (if i then 3 < s else 2 ≤ s) →
      (Ktab^[n] (Khit (fun _ _ => 1))) i s ≤
        ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n * lyapW i s := by
    induction n with
    | zero => intro i s hs; simpa using Khit_one_le_lyapW i s hs
    | succ n ih =>
      intro i s hs
      rw [Function.iterate_succ_apply']
      have hc : ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      calc Ktab (Ktab^[n] (Khit (fun _ _ => 1))) i s
          ≤ Ktab (fun b t => (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) * lyapW b t) i s := by
            unfold Ktab
            refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
            gcongr
            apply ih (!i) t
            cases i
            · simp only [Bool.not_false, ↓reduceIte]
              simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht
              exact ht.1
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
              simp only [↓reduceIte] at hs; linarith
        _ = (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) * Ktab lyapW i s :=
            Ktab_const_mul hc _ _ _
        _ ≤ (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) *
              (ENNReal.ofReal (19 / 20) * lyapW i s) := by gcongr; exact Ktab_lyapW_le i s hs
        _ = ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ (n + 1) * lyapW i s := by
            rw [pow_succ]; ring
  unfold pairNu0
  have hc : ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  rw [← lintegral_const_mul' _ _ hc]
  refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
  calc kerW t * (Ktab^[n] (Khit (fun _ _ => 1))) false t
      ≤ kerW t * (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n * lyapW false t) := by
        gcongr; exact hdom false t ht
    _ = ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n * (kerW t * lyapW false t) := by
        ring

/-- `id ∈ L²(muRen)` from geometric decay of `muStep n Set.univ` and `X ≤ (n + 2) * log 2`. -/
lemma memLp_id_two_muRen : MemLp (id : ℝ → ℝ) 2 muRen := by
  refine ⟨aestronglyMeasurable_id, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, id_eq]
  unfold muRen
  rw [lintegral_sum_measure]
  have hterm : ∀ n : ℕ, (∫⁻ x, ‖x‖ₑ ^ 2 ∂(muStep n)) ≤
      ENNReal.ofReal (((n + 2 : ℝ) * Real.log 2) ^ 2 * (Real.log 3 + 2 / 3)) *
        (ENNReal.ofReal (19 / 20)) ^ n * pairNu0 lyapW := by
    intro n
    have hae : ∀ᵐ x ∂(muStep n), ‖x‖ₑ ^ 2 ≤ ENNReal.ofReal (((n + 2 : ℝ) * Real.log 2) ^ 2) := by
      have h0 := muStep_support n
      rw [ae_iff]
      refine measure_mono_null ?_ h0
      intro x hx hmem
      apply hx
      have hnn : 0 ≤ x := hmem.1.le
      have hle : x ≤ (n + 2 : ℝ) * Real.log 2 := hmem.2
      rw [Real.enorm_eq_ofReal hnn, ← ENNReal.ofReal_pow hnn]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hnn hle 2)
    calc ∫⁻ x, ‖x‖ₑ ^ 2 ∂(muStep n)
        ≤ ∫⁻ _, ENNReal.ofReal (((n + 2 : ℝ) * Real.log 2) ^ 2) ∂(muStep n) :=
          lintegral_mono_ae hae
      _ = ENNReal.ofReal (((n + 2 : ℝ) * Real.log 2) ^ 2) * muStep n Set.univ :=
          lintegral_const _
      _ ≤ ENNReal.ofReal (((n + 2 : ℝ) * Real.log 2) ^ 2) *
            (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n * pairNu0 lyapW) := by
          gcongr; exact muStep_univ_le n
      _ = ENNReal.ofReal (((n + 2 : ℝ) * Real.log 2) ^ 2 * (Real.log 3 + 2 / 3)) *
            (ENNReal.ofReal (19 / 20)) ^ n * pairNu0 lyapW := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ pairNu0_lyapW_lt_top
  -- Show ∑' n, ((n + 2) * log 2)^2 * (log 3 + 2/3) * (19/20)^n < ∞
  have hsum_real : Summable (fun n : ℕ =>
      (((n + 2 : ℝ) * Real.log 2) ^ 2 * (Real.log 3 + 2 / 3)) * (19 / 20 : ℝ) ^ n) := by
    have h2 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * (19 / 20 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num)
    have h1 : Summable (fun n : ℕ => (n : ℝ) * (19 / 20 : ℝ) ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(19 / 20 : ℝ)‖ < 1)
    have h0 : Summable (fun n : ℕ => (19 / 20 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have hcomb : Summable (fun n : ℕ => ((n + 2 : ℝ) ^ 2) * (19 / 20 : ℝ) ^ n) := by
      have := (h2.add (h1.mul_left 4)).add (h0.mul_left 4)
      refine this.congr fun n => ?_
      ring
    have hmul := hcomb.mul_left (Real.log 2 ^ 2 * (Real.log 3 + 2 / 3))
    refine hmul.congr fun n => ?_
    ring
  have htsum_eq : (∑' n : ℕ, ENNReal.ofReal (((n + 2 : ℝ) * Real.log 2) ^ 2 * (Real.log 3 + 2 / 3)) *
        (ENNReal.ofReal (19 / 20)) ^ n) =
      ENNReal.ofReal (∑' n : ℕ, (((n + 2 : ℝ) * Real.log 2) ^ 2 * (Real.log 3 + 2 / 3)) * (19 / 20 : ℝ) ^ n) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by
      have hlog3 : 0 ≤ Real.log 3 + 2 / 3 := by
        have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num); linarith
      positivity) hsum_real]
    refine tsum_congr fun n => ?_
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by
      have hlog3 : 0 ≤ Real.log 3 + 2 / 3 := by
        have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num); linarith
      positivity)]
  rw [htsum_eq]
  exact ENNReal.ofReal_lt_top

lemma integrable_id_muRen : Integrable (fun x : ℝ => x) muRen :=
  memLp_id_two_muRen.integrable (by norm_num)

lemma integral_muRen_pos : 0 < ∫ x, x ∂muRen := by
  have h1 : 0 < ∫⁻ x, ENNReal.ofReal x ∂muRen := by
    have hne : ∫⁻ x, ENNReal.ofReal x ∂muRen ≠ 0 := by
      intro h0
      rw [lintegral_eq_zero_iff ENNReal.measurable_ofReal] at h0
      have hboth := muRen_ae_pos.and h0
      have hemp : (Set.univ : Set ℝ) =ᵐ[muRen] (∅ : Set ℝ) := by
        filter_upwards [hboth] with x ⟨hpos, hzero⟩
        have : 0 < ENNReal.ofReal x := ENNReal.ofReal_pos.mpr hpos
        simp [hzero] at this
      have h10 : muRen Set.univ = 0 := by rw [measure_congr hemp]; simp
      simp [measure_univ] at h10
    exact pos_iff_ne_zero.mpr hne
  have hEq : ENNReal.ofReal (∫ x, x ∂muRen) = ∫⁻ x, ENNReal.ofReal x ∂muRen :=
    ofReal_integral_eq_lintegral_ofReal integrable_id_muRen (muRen_ae_pos.mono fun _ h => h.le)
  rw [← hEq] at h1
  exact ENNReal.ofReal_pos.mp h1

lemma lintegral_exp_neg_muRen_lt_one :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂muRen) < 1 := by
  -- Use muStep 0 on t₀ ∈ [2, 3], t₁ ∈ [2, 3]: step t₀ + step t₁ ≥ 2 * log (4/3) > 0
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(1 * x)))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)
  -- Split as ∫_{x ≤ 0} + ∫_{x > 0}; actually just note exp(-x) ≤ 1 a.e. and < 1 on a positive-measure set!
  have hae_lt : ∀ᵐ x ∂muRen, ENNReal.ofReal (Real.exp (-(1 * x))) < 1 := by
    filter_upwards [muRen_ae_pos] with x hx
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hae_le : ∀ᵐ x ∂muRen, ENNReal.ofReal (Real.exp (-(1 * x))) ≤ 1 :=
    hae_lt.mono fun _ h => h.le
  -- Check ∫⁻ (1 - exp(-x)) > 0!
  have hdiff_pos : 0 < ∫⁻ x, (1 - ENNReal.ofReal (Real.exp (-(1 * x)))) ∂muRen := by
    rw [pos_iff_ne_zero]
    intro h0
    rw [lintegral_eq_zero_iff (f := fun x => 1 - ENNReal.ofReal (Real.exp (-(1 * x))))
      (measurable_const.sub hmeas)] at h0
    have hboth := hae_lt.and h0
    have hemp : (Set.univ : Set ℝ) =ᵐ[muRen] (∅ : Set ℝ) := by
      filter_upwards [hboth] with x ⟨hlt, hsub⟩
      have hpos : 0 < 1 - ENNReal.ofReal (Real.exp (-(1 * x))) := tsub_pos_of_lt hlt
      have hsub' : 1 - ENNReal.ofReal (Real.exp (-(1 * x))) = 0 := hsub
      rw [hsub'] at hpos
      exact absurd hpos (lt_irrefl _)
    have h10 : muRen Set.univ = 0 := by rw [measure_congr hemp]; simp
    simp [measure_univ] at h10
  have hsum : (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂muRen) +
      (∫⁻ x, (1 - ENNReal.ofReal (Real.exp (-(1 * x)))) ∂muRen) = 1 := by
    rw [← lintegral_add_left (f := fun x => ENNReal.ofReal (Real.exp (-(1 * x)))) hmeas]
    have hEq : (fun x => ENNReal.ofReal (Real.exp (-(1 * x))) +
        (1 - ENNReal.ofReal (Real.exp (-(1 * x))))) =ᵐ[muRen] fun _ => (1 : ℝ≥0∞) := by
      filter_upwards [hae_le] with x hx
      exact add_tsub_cancel_of_le hx
    rw [lintegral_congr_ae hEq, lintegral_const, one_mul, measure_univ]
  have hfin : (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂muRen) ≠ ∞ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ ENNReal.one_lt_top)
    calc ∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂muRen
        ≤ ∫⁻ _, (1 : ℝ≥0∞) ∂muRen := lintegral_mono_ae hae_le
      _ = 1 := by simp
  -- a + b = 1, b > 0 => a < 1
  by_contra hge
  push Not at hge
  have h1 : 1 < (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂muRen) +
      (∫⁻ x, (1 - ENNReal.ofReal (Real.exp (-(1 * x)))) ∂muRen) := by
    calc (1 : ℝ≥0∞) = 1 + 0 := (add_zero 1).symm
      _ < (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂muRen) +
          (∫⁻ x, (1 - ENNReal.ofReal (Real.exp (-(1 * x)))) ∂muRen) :=
        ENNReal.add_lt_add_of_le_of_lt ENNReal.one_ne_top hge hdiff_pos
  exact (ne_of_lt h1) hsum.symm

/-- Non-lattice condition: `muRen` puts mass `< 1` on any arithmetic progression `a + ℤ * r`. -/
lemma muRen_non_lattice (a r : ℝ) :
    muRen {x : ℝ | ∃ k : ℤ, x = a + (k : ℝ) * r} ≠ 1 := by
  let S : Set ℝ := {x : ℝ | ∃ k : ℤ, x = a + (k : ℝ) * r}
  have hS_cnt : S.Countable := by
    have : S = Set.range (fun k : ℤ => a + (k : ℝ) * r) := by
      ext x; simp [S, eq_comm]
    rw [this]; exact Set.countable_range _
  have hS_meas : MeasurableSet S := hS_cnt.measurableSet
  -- First, muStep 0 S = 0 because for fixed t₀, t₁ ↦ step t₀ + step t₁ is injective on (0, ∞)
  have h0 : muStep 0 S = 0 := by
    rw [muStep_apply 0 hS_meas]
    have hz : ∀ t₀ ∈ Set.Ici (2 : ℝ),
        kerW t₀ * hitMeas 0 false t₀ ((fun x => x + step t₀) ⁻¹' S) = 0 := by
      intro t₀ ht₀
      rw [hitMeas_apply _ _ _ (hS_meas.preimage (measurable_add_const (step t₀)))]
      unfold hitFun
      have hpre_cnt : (Set.Icc (t₀ - 1) 3 ∩ (fun t₁ => step t₁ + step t₀) ⁻¹' S).Countable := by
        refine (Set.countable_range (fun k : ℤ => 1 / (Real.exp (a + (k : ℝ) * r - step t₀) - 1))).mono ?_
        rintro t₁ ⟨ht₁_icc, k, hk⟩
        refine ⟨k, ?_⟩
        have ht₁_pos : 0 < t₁ := by linarith [ht₁_icc.1, ht₀.out]
        dsimp only at hk
        have hstep : Real.log (1 + 1 / t₁) = a + (k : ℝ) * r - step t₀ := by
          change step t₁ = _; linarith
        have hexp : 1 + 1 / t₁ = Real.exp (a + (k : ℝ) * r - step t₀) := by
          rw [← hstep, Real.exp_log (by positivity)]
        have hsub : Real.exp (a + (k : ℝ) * r - step t₀) - 1 = 1 / t₁ := by linarith
        dsimp only
        rw [hsub, one_div_one_div]
      have hnull : volume (Set.Icc (t₀ - 1) 3 ∩ (fun t₁ => step t₁ + step t₀) ⁻¹' S) = 0 :=
        hpre_cnt.measure_zero volume
      have hae : (fun t₁ => kerW t₁ * ((fun x => x + step t₀) ⁻¹' S).indicator 1 (step t₁))
          =ᵐ[volume.restrict (Set.Icc (t₀ - 1) 3)] fun _ => 0 := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
        have hcompl : ∀ᵐ t₁ ∂volume, t₁ ∉ Set.Icc (t₀ - 1) 3 ∩ (fun t₁ => step t₁ + step t₀) ⁻¹' S := by
          rw [ae_iff]
          convert hnull using 2
          ext x; simp [and_assoc]
        filter_upwards [hcompl] with t₁ ht₁ hmem
        have hnot : step t₁ + step t₀ ∉ S := fun h => ht₁ ⟨hmem, h⟩
        simp [Set.indicator_of_notMem (show step t₁ ∉ (fun x => x + step t₀) ⁻¹' S from hnot)]
      rw [lintegral_congr_ae hae, lintegral_zero, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ici hz, lintegral_zero]
  -- Second, muStep 0 Set.univ > 0 (on t₀ ∈ [2, 3], t₁ ∈ [2, 3])
  have hpos : 0 < muStep 0 Set.univ := by
    rw [muStep_univ]
    unfold pairNu0 Khit
    simp only [Function.iterate_zero, id_eq, Bool.false_eq_true, ↓reduceIte, mul_one]
    have hlow : ∀ t₀ ∈ Set.Icc (2 : ℝ) 3,
        ENNReal.ofReal (4 / 9) * ENNReal.ofReal (4 / 9) ≤
          kerW t₀ * ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ := by
      intro t₀ ht₀
      have hk0 : ENNReal.ofReal (4 / 9) ≤ kerW t₀ := by
        unfold kerW; apply ENNReal.ofReal_le_ofReal
        have ht0_pos : 0 < t₀ := by linarith [ht₀.1]
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        nlinarith [ht₀.1, ht₀.2]
      have hint : ENNReal.ofReal (4 / 9) ≤ ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ := by
        have hsub : Set.Icc (2 : ℝ) 3 ⊆ Set.Icc (t₀ - 1) 3 := fun t ht => ⟨by linarith [ht.1, ht₀.2], ht.2⟩
        calc ENNReal.ofReal (4 / 9)
            = ∫⁻ _ in Set.Icc (2 : ℝ) 3, ENNReal.ofReal (4 / 9) := by
              rw [setLIntegral_const, Real.volume_Icc]; norm_num
          _ ≤ ∫⁻ t₁ in Set.Icc (2 : ℝ) 3, kerW t₁ := by
              refine setLIntegral_mono' measurableSet_Icc fun t₁ ht₁ => ?_
              unfold kerW; apply ENNReal.ofReal_le_ofReal
              have ht1_pos : 0 < t₁ := by linarith [ht₁.1]
              rw [div_le_div_iff₀ (by norm_num) (by positivity)]
              nlinarith [ht₁.1, ht₁.2]
          _ ≤ ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ := lintegral_mono_set hsub
      exact mul_le_mul' hk0 hint
    have hsub23 : Set.Icc (2 : ℝ) 3 ⊆ Set.Ici (2 : ℝ) := fun t ht => ht.1
    have hge : ENNReal.ofReal (4 / 9) * ENNReal.ofReal (4 / 9) ≤
        ∫⁻ t₀ in Set.Ici (2 : ℝ), kerW t₀ * ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ := by
      calc ENNReal.ofReal (4 / 9) * ENNReal.ofReal (4 / 9)
          = ∫⁻ _ in Set.Icc (2 : ℝ) 3, ENNReal.ofReal (4 / 9) * ENNReal.ofReal (4 / 9) := by
            rw [setLIntegral_const, Real.volume_Icc]; norm_num
        _ ≤ ∫⁻ t₀ in Set.Icc (2 : ℝ) 3, kerW t₀ * ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ :=
            setLIntegral_mono' measurableSet_Icc hlow
        _ ≤ ∫⁻ t₀ in Set.Ici (2 : ℝ), kerW t₀ * ∫⁻ t₁ in Set.Icc (t₀ - 1) 3, kerW t₁ :=
            lintegral_mono_set hsub23
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      (ENNReal.ofReal_pos.mpr (by norm_num)).ne') hge
  -- Therefore muRen S ≤ 1 - muStep 0 Set.univ < 1
  have hlt : muRen S < 1 := by
    unfold muRen
    rw [Measure.sum_apply _ hS_meas, ennreal_tsum_eq_zero_add, h0, zero_add]
    have hle : (∑' n : ℕ, muStep (n + 1) S) ≤ ∑' n : ℕ, muStep (n + 1) Set.univ :=
      ENNReal.tsum_le_tsum fun n => measure_mono (Set.subset_univ _)
    have htot : muStep 0 Set.univ + ∑' n : ℕ, muStep (n + 1) Set.univ = 1 := by
      rw [← ennreal_tsum_eq_zero_add (fun n => muStep n Set.univ), ← Measure.sum_apply _ MeasurableSet.univ]
      exact isProbabilityMeasure_muRen.measure_univ
    refine lt_of_le_of_lt hle ?_
    have hfin : (∑' n : ℕ, muStep (n + 1) Set.univ) ≠ ∞ := by
      intro hinf; rw [hinf, add_top] at htot; exact ENNReal.top_ne_one htot
    calc ∑' n : ℕ, muStep (n + 1) Set.univ
        = 0 + ∑' n : ℕ, muStep (n + 1) Set.univ := (zero_add _).symm
      _ < muStep 0 Set.univ + ∑' n : ℕ, muStep (n + 1) Set.univ :=
          ENNReal.add_lt_add_right hfin hpos
      _ = 1 := htot
  exact ne_of_lt hlt

/-! ### Kac Formula for `∫ x ∂muRen` and Elementary Proof of `0 < M ∧ M ≤ 8` -/

lemma hitTotal_univ_eq (i : Bool) (s : ℝ) :
    hitTotal i s Set.univ = ∑' n : ℕ, (Ktab^[n] (Khit (fun _ _ => 1))) i s := by
  unfold hitTotal
  rw [Measure.sum_apply _ MeasurableSet.univ]
  exact tsum_congr fun n => hitMeas_univ n i s

lemma hitTotal_univ_le_lyapW (i : Bool) (s : ℝ) (hs : if i then 3 < s else 2 ≤ s) :
    hitTotal i s Set.univ ≤ ENNReal.ofReal (20 * (Real.log 3 + 2 / 3)) * lyapW i s := by
  rw [hitTotal_univ_eq]
  have hterm : ∀ n : ℕ, (Ktab^[n] (Khit (fun _ _ => 1))) i s ≤
      ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n * lyapW i s := by
    intro n
    induction n generalizing i s with
    | zero => simpa using Khit_one_le_lyapW i s hs
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      have hc : ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      calc Ktab (Ktab^[n] (Khit (fun _ _ => 1))) i s
          ≤ Ktab (fun b t => (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) * lyapW b t) i s := by
            unfold Ktab
            refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
            gcongr; apply ih (!i) t
            cases i
            · simp only [Bool.not_false, ↓reduceIte]
              simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht
              exact ht.1
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
              simp only [↓reduceIte] at hs; linarith
        _ = (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) * Ktab lyapW i s :=
            Ktab_const_mul hc _ _ _
        _ ≤ (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) *
              (ENNReal.ofReal (19 / 20) * lyapW i s) := by gcongr; exact Ktab_lyapW_le i s hs
        _ = ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ (n + 1) * lyapW i s := by
            rw [pow_succ]; ring
  calc ∑' n : ℕ, (Ktab^[n] (Khit (fun _ _ => 1))) i s
      ≤ ∑' n : ℕ, (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) * lyapW i s :=
        ENNReal.tsum_le_tsum hterm
    _ = (ENNReal.ofReal (Real.log 3 + 2 / 3) * ∑' n : ℕ, (ENNReal.ofReal (19 / 20)) ^ n) * lyapW i s := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal (20 * (Real.log 3 + 2 / 3)) * lyapW i s := by
        congr 1
        rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
        have h1 : (1 : ℝ) - 19 / 20 = 1 / 20 := by norm_num
        rw [h1, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by
          have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num); linarith)]
        congr 1; ring

lemma hitTotal_false_two_pos : 0 < hitTotal false 2 Set.univ := by
  rw [hitTotal_univ_eq]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum 0)
  simp only [Function.iterate_zero, id_eq, Khit, Bool.false_eq_true, ↓reduceIte, mul_one]
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [h1, lintegral_kerW_Icc (by norm_num) (by norm_num)]
  rw [ENNReal.ofReal_pos]
  have : 0 < Real.log (3 / 1) := Real.log_pos (by norm_num)
  linarith

lemma hitTotal_false_two_ne_top : hitTotal false 2 Set.univ ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt (hitTotal_univ_le_lyapW false 2 (by norm_num)) ?_)
  unfold lyapW; simp only [Bool.false_eq_true, ↓reduceIte, show (2 : ℝ) ≤ 4 by norm_num, mul_one]
  exact ENNReal.ofReal_lt_top

lemma hitTotal_false_two_decomp :
    hitTotal false 2 Set.univ =
      ENNReal.ofReal (Real.log 3 + 2 / 3) +
      ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * hitTotal true t Set.univ := by
  rw [hitTotal_univ_eq, ennreal_tsum_eq_zero_add]
  congr 1
  · simp only [Function.iterate_zero, id_eq, Khit, Bool.false_eq_true, ↓reduceIte, mul_one]
    have h1 : (2 : ℝ) - 1 = 1 := by norm_num
    rw [h1, lintegral_kerW_Icc (by norm_num) (by norm_num)]
    congr 1; norm_num; ring
  · have hstep : ∀ n : ℕ, (Ktab^[n + 1] (Khit (fun _ _ => 1))) false 2 =
        ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * (Ktab^[n] (Khit (fun _ _ => 1))) true t := by
      intro n
      rw [Function.iterate_succ_apply']
      unfold Ktab tabDom
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have : max (3 : ℝ) (2 - 1) = 3 := max_eq_left (by norm_num)
      rw [this]
    simp_rw [hstep]
    have hmeas_iter : ∀ n i, Measurable ((Ktab^[n] (Khit (fun _ _ => 1))) i) := by
      intro n; induction n with
      | zero => exact measurable_Khit_one
      | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ktab ih i
    rw [← lintegral_tsum (f := fun n t => kerW t * (Ktab^[n] (Khit (fun _ _ => 1))) true t)
      (fun n => (measurable_kerW.mul (hmeas_iter n true)).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [hitTotal_univ_eq, ← ENNReal.tsum_mul_left]

lemma measurable_hitTotal_univ (i : Bool) : Measurable (fun s => hitTotal i s Set.univ) := by
  have hEq : (fun s => hitTotal i s Set.univ) = fun s => ∑' n : ℕ, (Ktab^[n] (Khit (fun _ _ => 1))) i s := by
    ext s; exact hitTotal_univ_eq i s
  rw [hEq]
  clear hEq
  refine Measurable.tsum fun n => ?_
  induction n generalizing i with
  | zero => exact measurable_Khit_one i
  | succ n ih => rw [Function.iterate_succ_apply']; exact measurable_Ktab ih i

/-- Exact Kac identity for the mean log-decrement `∫⁻ x, ENNReal.ofReal x ∂muRen`. -/
lemma kac_formula_muRen :
    ENNReal.ofReal (4 / 3) * (∫⁻ x, ENNReal.ofReal x ∂muRen) =
      pairPsiIn (fun _ t => ENNReal.ofReal (step t)) +
      pairPsiOut (fun i t => ENNReal.ofReal (step t) * hitTotal i t Set.univ) := by
  let m : ℕ → Bool → ℝ → ℝ≥0∞ := fun n i s => ∫⁻ x, ENNReal.ofReal x ∂(hitMeas n i s)
  let M_hit : Bool → ℝ → ℝ≥0∞ := fun i s => ∑' n : ℕ, m n i s
  let u : ℕ → Bool → ℝ → ℝ≥0∞ := fun n i s => hitMeas n i s Set.univ
  let U : Bool → ℝ → ℝ≥0∞ := fun i s => hitTotal i s Set.univ
  have hm0 : ∀ i s, m 0 i s = Khit (fun _ t => ENNReal.ofReal (step t)) i s := by
    intro i s
    cases i
    · exact lintegral_hitMeas_zero_false s ENNReal.measurable_ofReal
    · simp [m, Khit, lintegral_hitMeas_zero_true]
  have hm_succ : ∀ n i s, (if i then 3 < s else 2 ≤ s) →
      m (n + 1) i s = Ktab (fun b t => ENNReal.ofReal (step t) * u n b t) i s + Ktab (m n) i s := by
    intro n i s hs
    simp only [m]
    rw [lintegral_hitMeas_succ n i s ENNReal.measurable_ofReal]
    have hsplit : ∀ t ∈ tabDom i s,
        ∫⁻ x, ENNReal.ofReal (x + step t) ∂(hitMeas n (!i) t) =
          ENNReal.ofReal (step t) * u n (!i) t + m n (!i) t := by
      intro t ht
      have hdom' : if !i then 3 < t else 2 ≤ t := by
        cases i
        · simp only [Bool.not_false, ↓reduceIte]
          simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht
          exact ht.1
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
          simp only [↓reduceIte] at hs; linarith
      have ht0 : 0 < t := by
        cases i
        · simp only [Bool.not_false, ↓reduceIte] at hdom'; linarith
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdom'; linarith
      have hae : ∀ᵐ x ∂(hitMeas n (!i) t), 0 ≤ x := by
        rw [ae_iff]
        have hsub : {x : ℝ | ¬ 0 ≤ x} ⊆ (Set.Ioc 0 ((n + 1 : ℝ) * Real.log 2))ᶜ := by
          intro x hx hmem; exact hx hmem.1.le
        exact measure_mono_null hsub (hitMeas_support n (!i) t hdom')
      have hEq : (fun x => ENNReal.ofReal (x + step t)) =ᵐ[hitMeas n (!i) t]
          fun x => ENNReal.ofReal (step t) + ENNReal.ofReal x := by
        filter_upwards [hae] with x hx
        rw [ENNReal.ofReal_add hx (step_nonneg ht0), add_comm]
      rw [lintegral_congr_ae hEq, lintegral_add_left measurable_const, lintegral_const]
    rw [setLIntegral_congr_fun (measurableSet_tabDom i s) (fun t ht => by rw [hsplit t ht, mul_add])]
    have hmi : ∀ k b, Measurable ((Ktab^[k] (Khit (fun _ _ => 1))) b) := by
      intro k; induction k with
      | zero => exact measurable_Khit_one
      | succ k ih => intro b; rw [Function.iterate_succ_apply']; exact measurable_Ktab ih b
    have hm_u : Measurable (fun t => kerW t * (ENNReal.ofReal (step t) * u n (!i) t)) := by
      have hEq : (fun t => kerW t * (ENNReal.ofReal (step t) * u n (!i) t)) =
          fun t => kerW t * (ENNReal.ofReal (step t) * (Ktab^[n] (Khit (fun _ _ => 1))) (!i) t) := by
        ext t; rw [show u n (!i) t = (Ktab^[n] (Khit (fun _ _ => 1))) (!i) t from hitMeas_univ n (!i) t]
      rw [hEq]
      exact measurable_kerW.mul ((ENNReal.measurable_ofReal.comp measurable_step).mul (hmi n (!i)))
    exact lintegral_add_left (f := fun t => kerW t * (ENNReal.ofReal (step t) * u n (!i) t)) hm_u _
  -- Measurability of m n
  have hm_meas : ∀ n i, Measurable (m n i) := by
    intro n
    induction n with
    | zero =>
      intro i
      cases i
      · have hEq : m 0 false = fun s => ∫⁻ t, (if s - 1 ≤ t ∧ t ≤ 3 then kerW t * ENNReal.ofReal (step t) else 0) ∂volume := by
          ext s; rw [hm0]; unfold Khit; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun t => ?_
          by_cases ht : s - 1 ≤ t ∧ t ≤ 3
          · rw [Set.indicator_of_mem (show t ∈ Set.Icc (s - 1) 3 from ht), if_pos ht]
          · rw [Set.indicator_of_notMem (show t ∉ Set.Icc (s - 1) 3 from ht), if_neg ht]
        rw [hEq]
        refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
          (f := fun p : ℝ × ℝ => if p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3 then kerW p.2 * ENNReal.ofReal (step p.2) else 0) ?_
        have hset : MeasurableSet {p : ℝ × ℝ | p.1 - 1 ≤ p.2 ∧ p.2 ≤ 3} :=
          (measurableSet_le (measurable_fst.sub measurable_const) measurable_snd).inter
            (measurableSet_le measurable_snd measurable_const)
        exact Measurable.ite hset
          ((measurable_kerW.comp measurable_snd).mul ((ENNReal.measurable_ofReal.comp measurable_step).comp measurable_snd))
          measurable_const
      · have : m 0 true = fun _ => 0 := by ext s; simp [m, lintegral_hitMeas_zero_true]
        rw [this]; exact measurable_const
    | succ n ih =>
      -- On the full ℝ, use measurable_hitMeas directly via SimpleFunc eapprox?
      -- Even easier: m (n+1) i s = ∫⁻ t in tabDom i s, kerW t * (∫⁻ x, ofReal(x + step t) d(hitMeas n (!i) t))
      -- Actually we only need measurability of m (n+1) i on ℝ: express via eapprox of ENNReal.ofReal!
      intro i
      have hEq : m (n + 1) i = fun s => ⨆ k : ℕ,
          ∑ c ∈ (SimpleFunc.eapprox (fun x : ℝ => ENNReal.ofReal x) k).range,
            c * hitFun (n + 1) i s ((SimpleFunc.eapprox (fun x : ℝ => ENNReal.ofReal x) k) ⁻¹' {c}) := by
        ext s
        simp only [m]
        have hsup := SimpleFunc.iSup_eapprox_apply (ENNReal.measurable_ofReal.comp measurable_id)
        have hmono := SimpleFunc.monotone_eapprox (fun x : ℝ => ENNReal.ofReal x)
        calc ∫⁻ x, ENNReal.ofReal x ∂(hitMeas (n + 1) i s)
            = ∫⁻ x, ⨆ k, SimpleFunc.eapprox (fun x : ℝ => ENNReal.ofReal x) k x ∂(hitMeas (n + 1) i s) :=
              lintegral_congr fun x => (hsup x).symm
          _ = ⨆ k, ∫⁻ x, SimpleFunc.eapprox (fun x : ℝ => ENNReal.ofReal x) k x ∂(hitMeas (n + 1) i s) :=
              lintegral_iSup (fun k => (SimpleFunc.eapprox _ k).measurable) hmono
          _ = _ := by
              refine iSup_congr fun k => ?_
              rw [SimpleFunc.lintegral_eq_lintegral]
              refine Finset.sum_congr rfl fun c _ => ?_
              rw [hitMeas_apply _ _ _ ((SimpleFunc.eapprox _ k).measurableSet_fiber c)]
      rw [hEq]
      refine Measurable.iSup fun k => Finset.measurable_sum _ fun c _ => measurable_const.mul ?_
      have h0 := (measurable_hitFun_shift (n + 1) i
        ((SimpleFunc.eapprox (fun x : ℝ => ENNReal.ofReal x) k).measurableSet_fiber c)).comp
        (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))
      convert h0 using 1
      ext s; simp
  have hM_meas : ∀ i, Measurable (M_hit i) := fun i => Measurable.tsum fun n => hm_meas n i
  -- Fixed-point equation for M_hit on domain
  have hM_eq : ∀ i s, (if i then 3 < s else 2 ≤ s) →
      M_hit i s = Khit (fun _ t => ENNReal.ofReal (step t)) i s +
        Ktab (fun b t => ENNReal.ofReal (step t) * U b t) i s + Ktab M_hit i s := by
    intro i s hs
    simp only [M_hit]
    rw [ennreal_tsum_eq_zero_add, hm0]
    have hsum : (∑' n : ℕ, m (n + 1) i s) =
        Ktab (fun b t => ENNReal.ofReal (step t) * U b t) i s + Ktab M_hit i s := by
      have h1 : (∑' n : ℕ, m (n + 1) i s) =
          (∑' n : ℕ, Ktab (fun b t => ENNReal.ofReal (step t) * u n b t) i s) +
          (∑' n : ℕ, Ktab (m n) i s) := by
        rw [← ENNReal.tsum_add]
        exact tsum_congr fun n => hm_succ n i s hs
      rw [h1]
      congr 1
      · unfold Ktab
        have hmi : ∀ k b, Measurable ((Ktab^[k] (Khit (fun _ _ => 1))) b) := by
          intro k; induction k with
          | zero => exact measurable_Khit_one
          | succ k ih => intro b; rw [Function.iterate_succ_apply']; exact measurable_Ktab ih b
        have hm_u : ∀ n, Measurable (fun t => kerW t * (ENNReal.ofReal (step t) * u n (!i) t)) := fun n => by
          have hEq : (fun t => kerW t * (ENNReal.ofReal (step t) * u n (!i) t)) =
              fun t => kerW t * (ENNReal.ofReal (step t) * (Ktab^[n] (Khit (fun _ _ => 1))) (!i) t) := by
            ext t; rw [show u n (!i) t = (Ktab^[n] (Khit (fun _ _ => 1))) (!i) t from hitMeas_univ n (!i) t]
          rw [hEq]
          exact measurable_kerW.mul ((ENNReal.measurable_ofReal.comp measurable_step).mul (hmi n (!i)))
        rw [← lintegral_tsum (f := fun n t => kerW t * (ENNReal.ofReal (step t) * u n (!i) t))
          (fun n => (hm_u n).aemeasurable)]
        refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
        have hU : U (!i) t = ∑' n : ℕ, u n (!i) t := by
          simp only [U, u, hitTotal]; exact Measure.sum_apply _ MeasurableSet.univ
        dsimp only
        rw [hU, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      · unfold Ktab
        rw [← lintegral_tsum (f := fun n t => kerW t * m n (!i) t)
          (fun n => (measurable_kerW.mul (hm_meas n (!i))).aemeasurable)]
        refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
        rw [← ENNReal.tsum_mul_left]
    rw [hsum, add_assoc]
  -- Express ∫⁻ x, ofReal x ∂muRen = pairNu0 (step * U) + pairNu0 M_hit
  have hmu_eq : (∫⁻ x, ENNReal.ofReal x ∂muRen) =
      pairNu0 (fun b t => ENNReal.ofReal (step t) * U b t) + pairNu0 M_hit := by
    unfold muRen
    rw [lintegral_sum_measure]
    have hmi : ∀ k b, Measurable ((Ktab^[k] (Khit (fun _ _ => 1))) b) := by
      intro k; induction k with
      | zero => exact measurable_Khit_one
      | succ k ih => intro b; rw [Function.iterate_succ_apply']; exact measurable_Ktab ih b
    have hstep : ∀ n : ℕ, (∫⁻ x, ENNReal.ofReal x ∂(muStep n)) =
        pairNu0 (fun b t => ENNReal.ofReal (step t) * u n b t) + pairNu0 (m n) := by
      intro n
      rw [lintegral_muStep n ENNReal.measurable_ofReal]
      have hsplit : ∀ t ∈ Set.Ici (2 : ℝ),
          ∫⁻ x, ENNReal.ofReal (x + step t) ∂(hitMeas n false t) =
            ENNReal.ofReal (step t) * u n false t + m n false t := by
        intro t ht
        have hae : ∀ᵐ x ∂(hitMeas n false t), 0 ≤ x := by
          rw [ae_iff]
          have hsub : {x : ℝ | ¬ 0 ≤ x} ⊆ (Set.Ioc 0 ((n + 1 : ℝ) * Real.log 2))ᶜ := by
            intro x hx hmem; exact hx hmem.1.le
          exact measure_mono_null hsub (hitMeas_support n false t ht)
        have hEq : (fun x => ENNReal.ofReal (x + step t)) =ᵐ[hitMeas n false t]
            fun x => ENNReal.ofReal (step t) + ENNReal.ofReal x := by
          filter_upwards [hae] with x hx
          rw [ENNReal.ofReal_add hx (step_nonneg (by linarith [ht.out])), add_comm]
        rw [lintegral_congr_ae hEq, lintegral_add_left measurable_const, lintegral_const]
      rw [setLIntegral_congr_fun measurableSet_Ici (fun t ht => by rw [hsplit t ht, mul_add])]
      have hm_u : Measurable (fun t => kerW t * (ENNReal.ofReal (step t) * u n false t)) := by
        have hEq : (fun t => kerW t * (ENNReal.ofReal (step t) * u n false t)) =
            fun t => kerW t * (ENNReal.ofReal (step t) * (Ktab^[n] (Khit (fun _ _ => 1))) false t) := by
          ext t; rw [show u n false t = (Ktab^[n] (Khit (fun _ _ => 1))) false t from hitMeas_univ n false t]
        rw [hEq]
        exact measurable_kerW.mul ((ENNReal.measurable_ofReal.comp measurable_step).mul (hmi n false))
      exact lintegral_add_left (f := fun t => kerW t * (ENNReal.ofReal (step t) * u n false t)) hm_u _
    have h1 : (∑' n : ℕ, ∫⁻ x, ENNReal.ofReal x ∂(muStep n)) =
        (∑' n : ℕ, pairNu0 (fun b t => ENNReal.ofReal (step t) * u n b t)) +
        (∑' n : ℕ, pairNu0 (m n)) := by
      rw [← ENNReal.tsum_add]
      exact tsum_congr hstep
    rw [h1]
    congr 1
    · unfold pairNu0
      have hm_u : ∀ n, Measurable (fun t => kerW t * (ENNReal.ofReal (step t) * u n false t)) := fun n => by
        have hEq : (fun t => kerW t * (ENNReal.ofReal (step t) * u n false t)) =
            fun t => kerW t * (ENNReal.ofReal (step t) * (Ktab^[n] (Khit (fun _ _ => 1))) false t) := by
          ext t; rw [show u n false t = (Ktab^[n] (Khit (fun _ _ => 1))) false t from hitMeas_univ n false t]
        rw [hEq]; exact measurable_kerW.mul ((ENNReal.measurable_ofReal.comp measurable_step).mul (hmi n false))
      rw [← lintegral_tsum (f := fun n t => kerW t * (ENNReal.ofReal (step t) * u n false t))
        (fun n => (hm_u n).aemeasurable)]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      have hU : U false t = ∑' n : ℕ, u n false t := by
        simp only [U, u, hitTotal]; exact Measure.sum_apply _ MeasurableSet.univ
      dsimp only
      rw [hU, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    · unfold pairNu0
      rw [← lintegral_tsum (f := fun n t => kerW t * m n false t)
        (fun n => (measurable_kerW.mul (hm_meas n false)).aemeasurable)]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      rw [← ENNReal.tsum_mul_left]
  -- Finiteness of pairPsiOut M_hit (using m n ≤ (n+1) * log 2 * u n)
  have hM_fin : pairPsiOut M_hit < ∞ := by
    have hbound : ∀ i s, (if i then 3 < s else 2 ≤ s) →
        M_hit i s ≤ ENNReal.ofReal (400 * Real.log 2 * (Real.log 3 + 2 / 3)) * lyapW i s := by
      intro i s hs
      have hterm : ∀ n : ℕ, m n i s ≤
          ENNReal.ofReal ((n + 1 : ℝ) * Real.log 2) * u n i s := by
        intro n
        have hae : ∀ᵐ x ∂(hitMeas n i s), ENNReal.ofReal x ≤ ENNReal.ofReal ((n + 1 : ℝ) * Real.log 2) := by
          rw [ae_iff]
          refine measure_mono_null ?_ (hitMeas_support n i s hs)
          intro x hx hmem; exact hx (ENNReal.ofReal_le_ofReal hmem.2)
        calc m n i s ≤ ∫⁻ _, ENNReal.ofReal ((n + 1 : ℝ) * Real.log 2) ∂(hitMeas n i s) :=
              lintegral_mono_ae hae
          _ = ENNReal.ofReal ((n + 1 : ℝ) * Real.log 2) * u n i s := lintegral_const _
      -- Bound (n+1) * (19/20)^n: ∑ (n+1) * r^n = 1/(1-r)^2 = 400!
      have hterm2 : ∀ n : ℕ, m n i s ≤
          ENNReal.ofReal (Real.log 2 * (Real.log 3 + 2 / 3)) *
            (ENNReal.ofReal ((n + 1 : ℝ) * (19 / 20 : ℝ) ^ n)) * lyapW i s := by
        intro n
        have hu_le : u n i s ≤ ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n * lyapW i s := by
          rw [show u n i s = (Ktab^[n] (Khit (fun _ _ => 1))) i s from hitMeas_univ n i s]
          clear hterm
          induction n generalizing i s with
          | zero => simpa using Khit_one_le_lyapW i s hs
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            have hc : ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n ≠ ∞ :=
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
            calc Ktab (Ktab^[n] (Khit (fun _ _ => 1))) i s
                ≤ Ktab (fun b t => (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) * lyapW b t) i s := by
                  unfold Ktab
                  refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
                  gcongr; apply ih (!i) t
                  cases i
                  · simp only [Bool.not_false, ↓reduceIte]
                    simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht
                    exact ht.1
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
                    simp only [↓reduceIte] at hs; linarith
              _ = (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) * Ktab lyapW i s :=
                  Ktab_const_mul hc _ _ _
              _ ≤ (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n) *
                    (ENNReal.ofReal (19 / 20) * lyapW i s) := by gcongr; exact Ktab_lyapW_le i s hs
              _ = ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ (n + 1) * lyapW i s := by
                  rw [pow_succ]; ring
        calc m n i s
            ≤ ENNReal.ofReal ((n + 1 : ℝ) * Real.log 2) *
                (ENNReal.ofReal (Real.log 3 + 2 / 3) * (ENNReal.ofReal (19 / 20)) ^ n * lyapW i s) := by
              refine le_trans (hterm n) ?_; gcongr
          _ = ENNReal.ofReal (Real.log 2 * (Real.log 3 + 2 / 3)) *
                ENNReal.ofReal ((n + 1 : ℝ) * (19 / 20 : ℝ) ^ n) * lyapW i s := by
              rw [← ENNReal.ofReal_pow (by norm_num)]
              have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
              have hlog3 : 0 ≤ Real.log 3 + 2 / 3 := by
                have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num); linarith
              rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 2; ring
      -- Wait: replace mul_le_mul_left' with gcongr, and sum (n+1)*(19/20)^n = 400!
      have hgeom2 : HasSum (fun n : ℕ => (n + 1 : ℝ) * (19 / 20 : ℝ) ^ n) 400 := by
        have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (19 / 20 : ℝ)) (by norm_num)
        have h0 := hasSum_geometric_of_lt_one (r := (19 / 20 : ℝ)) (by norm_num) (by norm_num)
        have hadd : HasSum (fun n : ℕ => (n : ℝ) * (19 / 20 : ℝ) ^ n + (19 / 20 : ℝ) ^ n)
            ((19 / 20 : ℝ) / (1 - 19 / 20) ^ 2 + (1 - 19 / 20)⁻¹) := h.add h0
        have hval : (19 / 20 : ℝ) / (1 - 19 / 20) ^ 2 + (1 - 19 / 20)⁻¹ = 400 := by norm_num
        rw [hval] at hadd
        exact hadd.congr_fun fun n => by ring
      calc M_hit i s
          ≤ ∑' n : ℕ, (ENNReal.ofReal (Real.log 2 * (Real.log 3 + 2 / 3)) *
              ENNReal.ofReal ((n + 1 : ℝ) * (19 / 20 : ℝ) ^ n)) * lyapW i s :=
            ENNReal.tsum_le_tsum hterm2
        _ = (ENNReal.ofReal (Real.log 2 * (Real.log 3 + 2 / 3)) *
              ∑' n : ℕ, ENNReal.ofReal ((n + 1 : ℝ) * (19 / 20 : ℝ) ^ n)) * lyapW i s := by
            rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
        _ = ENNReal.ofReal (400 * Real.log 2 * (Real.log 3 + 2 / 3)) * lyapW i s := by
            congr 1
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hgeom2.summable, hgeom2.tsum_eq]
            have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            have hlog3 : 0 ≤ Real.log 3 + 2 / 3 := by
              have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num); linarith
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
    have hle : pairPsiOut M_hit ≤
        ENNReal.ofReal (400 * Real.log 2 * (Real.log 3 + 2 / 3)) * pairPsiOut lyapW := by
      unfold pairPsiOut
      rw [mul_add]
      apply add_le_add
      · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact setLIntegral_mono' measurableSet_Ici fun s hs => hbound false s hs
      · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
        calc psiT s * M_hit true s
            ≤ psiT s * (ENNReal.ofReal (400 * Real.log 2 * (Real.log 3 + 2 / 3)) * lyapW true s) := by
              gcongr; exact hbound true s hs
          _ = ENNReal.ofReal (400 * Real.log 2 * (Real.log 3 + 2 / 3)) * (psiT s * lyapW true s) := by ring
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top pairPsiOut_lyapW_lt_top)
  -- Now the 4-line Kac cancellation!
  have h1 := pairPsiOut_eq_nu0_add_Ktab hM_meas
  have h2 : pairPsiOut M_hit =
      pairPsiOut (Khit (fun _ t => ENNReal.ofReal (step t))) +
      pairPsiOut (Ktab (fun b t => ENNReal.ofReal (step t) * U b t)) +
      pairPsiOut (Ktab M_hit) := by
    unfold pairPsiOut
    have hf_eq : ∀ s ∈ Set.Ici (2 : ℝ), M_hit false s =
        Khit (fun _ t => ENNReal.ofReal (step t)) false s +
        Ktab (fun b t => ENNReal.ofReal (step t) * U b t) false s +
        Ktab M_hit false s := fun s hs => hM_eq false s hs
    have ht_eq : ∀ s ∈ Set.Ioi (3 : ℝ), psiT s * M_hit true s =
        psiT s * Khit (fun _ t => ENNReal.ofReal (step t)) true s +
        psiT s * Ktab (fun b t => ENNReal.ofReal (step t) * U b t) true s +
        psiT s * Ktab M_hit true s := fun s hs => by rw [hM_eq true s hs, mul_add, mul_add]
    rw [setLIntegral_congr_fun measurableSet_Ici hf_eq,
      setLIntegral_congr_fun measurableSet_Ioi ht_eq]
    have hm1 : Measurable (Khit (fun _ t => ENNReal.ofReal (step t)) false) := by
      have : Khit (fun _ t => ENNReal.ofReal (step t)) false = m 0 false := by ext s; rw [hm0]
      rw [this]; exact hm_meas 0 false
    have hm2 : Measurable (Ktab (fun b t => ENNReal.ofReal (step t) * U b t) false) :=
      measurable_Ktab (fun b => (ENNReal.measurable_ofReal.comp measurable_step).mul (measurable_hitTotal_univ b)) false
    have hm3 : Measurable (Khit (fun _ t => ENNReal.ofReal (step t)) true) := by
      unfold Khit; simp only [↓reduceIte]; exact measurable_const
    have hm4 : Measurable (Ktab (fun b t => ENNReal.ofReal (step t) * U b t) true) :=
      measurable_Ktab (fun b => (ENNReal.measurable_ofReal.comp measurable_step).mul (measurable_hitTotal_univ b)) true
    rw [lintegral_add_left (f := fun s => Khit (fun _ t => ENNReal.ofReal (step t)) false s +
        Ktab (fun b t => ENNReal.ofReal (step t) * U b t) false s) (hm1.add hm2),
      lintegral_add_left (f := fun s => Khit (fun _ t => ENNReal.ofReal (step t)) false s) hm1]
    rw [lintegral_add_left (f := fun s => psiT s * Khit (fun _ t => ENNReal.ofReal (step t)) true s +
        psiT s * Ktab (fun b t => ENNReal.ofReal (step t) * U b t) true s)
        ((measurable_psiT.mul hm3).add (measurable_psiT.mul hm4)),
      lintegral_add_left (f := fun s => psiT s * Khit (fun _ t => ENNReal.ofReal (step t)) true s)
        (measurable_psiT.mul hm3)]
    abel
  have hKtab_fin : pairPsiOut (Ktab M_hit) ≠ ∞ := by
    intro hinf; rw [hinf, add_top] at h1; exact hM_fin.ne h1
  have hcancel : ENNReal.ofReal (4 / 3) * pairNu0 M_hit =
      pairPsiOut (Khit (fun _ t => ENNReal.ofReal (step t))) +
      pairPsiOut (Ktab (fun b t => ENNReal.ofReal (step t) * U b t)) :=
    (ENNReal.add_left_inj hKtab_fin).mp (h1.symm.trans h2)
  rw [hmu_eq, mul_add, hcancel, pairPsiOut_Khit (ENNReal.measurable_ofReal.comp measurable_step)]
  have h3 : pairPsiOut (fun b t => ENNReal.ofReal (step t) * U b t) =
      ENNReal.ofReal (4 / 3) * pairNu0 (fun b t => ENNReal.ofReal (step t) * U b t) +
      pairPsiOut (Ktab (fun b t => ENNReal.ofReal (step t) * U b t)) :=
    pairPsiOut_eq_nu0_add_Ktab
      (fun b => (ENNReal.measurable_ofReal.comp measurable_step).mul (measurable_hitTotal_univ b))
  calc ENNReal.ofReal (4 / 3) * pairNu0 (fun b t => ENNReal.ofReal (step t) * U b t) +
        (pairPsiIn (fun _ t => ENNReal.ofReal (step t)) +
         pairPsiOut (Ktab (fun b t => ENNReal.ofReal (step t) * U b t)))
      = pairPsiIn (fun _ t => ENNReal.ofReal (step t)) +
        (ENNReal.ofReal (4 / 3) * pairNu0 (fun b t => ENNReal.ofReal (step t) * U b t) +
         pairPsiOut (Ktab (fun b t => ENNReal.ofReal (step t) * U b t))) := by abel
    _ = pairPsiIn (fun _ t => ENNReal.ofReal (step t)) +
        pairPsiOut (fun i t => ENNReal.ofReal (step t) * hitTotal i t Set.univ) := by rw [← h3]

/-- Elementary integral `∫_1^3 (1/t - 1/t^3) dt = log 3 - 4/9`. -/
lemma lintegral_inv_sub_inv_cube_one_three :
    ∫⁻ t in Set.Icc (1 : ℝ) 3, ENNReal.ofReal (1 / t - 1 / t ^ 3) =
      ENNReal.ofReal (Real.log 3 - 4 / 9) := by
  rw [← setLIntegral_congr Ioc_ae_eq_Icc]
  have hcont : ContinuousOn (fun t : ℝ => 1 / t - 1 / t ^ 3) (Set.Icc (1 : ℝ) 3) := by
    refine (continuousOn_const.div continuousOn_id fun t ht => ?_).sub
      (continuousOn_const.div (continuousOn_pow 3) fun t ht => ?_)
    · change t ≠ 0; linarith [ht.1]
    · have h0 : 0 < t := by linarith [ht.1]
      exact pow_ne_zero 3 h0.ne'
  have hderiv : ∀ t ∈ Set.Icc (1 : ℝ) 3,
      HasDerivAt (fun x : ℝ => Real.log x + (2 * x ^ 2)⁻¹) (1 / t - 1 / t ^ 3) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
    have hpow : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (2 * t)) t := by
      simpa using (hasDerivAt_pow 2 t).const_mul (2 : ℝ)
    have h2 := hpow.inv (by positivity)
    have hval : t⁻¹ + -(2 * (2 * t)) / (2 * t ^ 2) ^ 2 = 1 / t - 1 / t ^ 3 := by
      field_simp; ring
    exact hval ▸ h1.add h2
  have hint : IntervalIntegrable (fun t : ℝ => 1 / t - 1 / t ^ 3) volume 1 3 :=
    hcont.intervalIntegrable_of_Icc (by norm_num : (1 : ℝ) ≤ 3)
  have hval : ∫ t in (1 : ℝ)..3, (1 / t - 1 / t ^ 3) = Real.log 3 - 4 / 9 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hderiv t (by rwa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at ht)) hint]
    rw [Real.log_one]; norm_num; ring
  rw [← hval, intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3)]
  rw [ofReal_integral_eq_lintegral_ofReal hint.1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht1 : 1 ≤ t := ht.1.le
  have ht_le_cube : t ≤ t ^ 3 := by nlinarith [sq_nonneg (t - 1)]
  have hinv : 1 / t ^ 3 ≤ 1 / t := one_div_le_one_div_of_le (by linarith) ht_le_cube
  show 0 ≤ 1 / t - 1 / t ^ 3
  linarith

/-- Key bound: `(4 / 3) * ∫ x ∂muRen ≤ (hitTotal false 2 Set.univ).toReal`. -/
lemma four_thirds_integral_muRen_le_u2 :
    (4 / 3 : ℝ) * (∫ x, x ∂muRen) ≤ (hitTotal false 2 Set.univ).toReal := by
  have hle_enn : ENNReal.ofReal (4 / 3) * (∫⁻ x, ENNReal.ofReal x ∂muRen) ≤
      hitTotal false 2 Set.univ := by
    rw [kac_formula_muRen]
    unfold pairPsiIn pairPsiOut
    -- Bound 1: ∫_{t ≥ 2} step t * U(false, t) ≤ ∫_{t ≥ 2} kerW t * U(false, t) = muRen Set.univ = 1
    have hB1 : (∫⁻ t in Set.Ici (2 : ℝ), ENNReal.ofReal (step t) * hitTotal false t Set.univ) ≤ 1 := by
      have h1 : (∫⁻ t in Set.Ici (2 : ℝ), ENNReal.ofReal (step t) * hitTotal false t Set.univ) ≤
          pairNu0 (fun i t => hitTotal i t Set.univ) := by
        unfold pairNu0
        refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
        gcongr
        unfold kerW
        apply ENNReal.ofReal_le_ofReal
        have ht0 : 0 < t := by linarith [ht.out]
        calc step t ≤ 1 / t := step_le_inv ht0
          _ ≤ (t + 1) / t ^ 2 := by rw [div_le_div_iff₀ ht0 (by positivity)]; nlinarith
      have h2 : pairNu0 (fun i t => hitTotal i t Set.univ) = 1 := by
        have hmu := isProbabilityMeasure_muRen.measure_univ
        unfold muRen at hmu
        rw [Measure.sum_apply _ MeasurableSet.univ] at hmu
        simp_rw [muStep_univ] at hmu
        rw [← hmu]
        unfold pairNu0
        have hmi : ∀ n b, Measurable ((Ktab^[n] (Khit (fun _ _ => 1))) b) := by
          intro n; induction n with
          | zero => exact measurable_Khit_one
          | succ n ih => intro b; rw [Function.iterate_succ_apply']; exact measurable_Ktab ih b
        rw [← lintegral_tsum (f := fun n t => kerW t * (Ktab^[n] (Khit (fun _ _ => 1))) false t)
          (fun n => (measurable_kerW.mul (hmi n false)).aemeasurable)]
        refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
        dsimp only
        rw [hitTotal_univ_eq, ← ENNReal.tsum_mul_left]
      exact h2 ▸ h1
    -- Bound 2: ∫_{1}^{3} psiT t * step t ≤ log 3 - 4/9
    have hB2 : (∫⁻ t in Set.Icc (1 : ℝ) 3, psiT t * ENNReal.ofReal (step t)) ≤
        ENNReal.ofReal (Real.log 3 - 4 / 9) := by
      rw [← lintegral_inv_sub_inv_cube_one_three]
      refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
      have ht1 : 1 ≤ t := ht.1
      have ht0 : 0 < t := by linarith
      unfold psiT
      rw [← ENNReal.ofReal_mul (psiT_nonneg ht1)]
      apply ENNReal.ofReal_le_ofReal
      calc (1 - 1 / t ^ 2) * step t
          ≤ (1 - 1 / t ^ 2) * (1 / t) := mul_le_mul_of_nonneg_left (step_le_inv ht0) (psiT_nonneg ht1)
        _ = 1 / t - 1 / t ^ 3 := by field_simp
    -- Bound 3: ∫_{t > 3} psiT t * (step t * U(true, t)) ≤ ∫_{t > 3} kerW t * U(true, t)
    have hB3 : (∫⁻ t in Set.Ioi (3 : ℝ), psiT t * (ENNReal.ofReal (step t) * hitTotal true t Set.univ)) ≤
        ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * hitTotal true t Set.univ := by
      refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := by linarith [ht.out]
      have ht1 : 1 ≤ t := by linarith [ht.out]
      rw [← mul_assoc]
      gcongr
      unfold psiT kerW
      rw [← ENNReal.ofReal_mul (psiT_nonneg ht1)]
      apply ENNReal.ofReal_le_ofReal
      calc (1 - 1 / t ^ 2) * step t
          ≤ (1 - 1 / t ^ 2) * (1 / t) := mul_le_mul_of_nonneg_left (step_le_inv ht0) (psiT_nonneg ht1)
        _ ≤ (t + 1) / t ^ 2 := by
            have h1 : (1 - 1 / t ^ 2) * (1 / t) = ((t - 1) / t) * ((t + 1) / t ^ 2) := by
              field_simp; ring
            rw [h1]
            have h2 : (t - 1) / t ≤ 1 := (div_le_one ht0).mpr (by linarith)
            have h3 : 0 ≤ (t + 1) / t ^ 2 := by positivity
            nlinarith
    -- Combine: (log 3 - 4/9) + 1 + tail ≤ (log 3 + 2/3) + tail = hitTotal false 2 Set.univ!
    have hnum : ENNReal.ofReal (Real.log 3 - 4 / 9) + 1 ≤ ENNReal.ofReal (Real.log 3 + 2 / 3) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add ?_ (by norm_num)]
      · apply ENNReal.ofReal_le_ofReal; linarith
      · -- 4/9 < log 3 since exp(4/9) < 3 (actually (3/2) < 3 and log 3 > log 2 > 0.69 > 4/9)
        have h2 : (1 : ℝ) + 4 / 9 ≤ 3 := by norm_num
        -- Wait: log 3 = -log(1/3) ≥ 1 - 1/3 = 2/3 > 4/9!
        have hlog3 : 2 / 3 ≤ Real.log 3 := by
          have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)
          rw [one_div, Real.log_inv] at h
          linarith
        linarith
    rw [hitTotal_false_two_decomp]
    calc (∫⁻ t in Set.Icc (1 : ℝ) 3, psiT t * ENNReal.ofReal (step t)) +
          ((∫⁻ t in Set.Ici (2 : ℝ), ENNReal.ofReal (step t) * hitTotal false t Set.univ) +
           ∫⁻ t in Set.Ioi (3 : ℝ), psiT t * (ENNReal.ofReal (step t) * hitTotal true t Set.univ))
        ≤ ENNReal.ofReal (Real.log 3 - 4 / 9) + (1 + ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * hitTotal true t Set.univ) :=
          add_le_add hB2 (add_le_add hB1 hB3)
      _ = (ENNReal.ofReal (Real.log 3 - 4 / 9) + 1) +
          ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * hitTotal true t Set.univ := by rw [add_assoc]
      _ ≤ ENNReal.ofReal (Real.log 3 + 2 / 3) +
          ∫⁻ t in Set.Ioi (3 : ℝ), kerW t * hitTotal true t Set.univ := by gcongr
  have hEq : ENNReal.ofReal (∫ x, x ∂muRen) = ∫⁻ x, ENNReal.ofReal x ∂muRen :=
    ofReal_integral_eq_lintegral_ofReal integrable_id_muRen (muRen_ae_pos.mono fun _ h => h.le)
  rw [← hEq, ← ENNReal.ofReal_mul (by norm_num)] at hle_enn
  rw [← ENNReal.ofReal_toReal hitTotal_false_two_ne_top] at hle_enn
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hle_enn

noncomputable def M_val : ℝ :=
  Real.exp Real.eulerMascheroniConstant * (16 / 3) * (∫ x, x ∂muRen) /
    (hitTotal false 2 Set.univ).toReal

lemma M_val_pos : 0 < M_val := by
  unfold M_val
  have hu2 : 0 < (hitTotal false 2 Set.univ).toReal :=
    ENNReal.toReal_pos hitTotal_false_two_pos.ne' hitTotal_false_two_ne_top
  have hmu := integral_muRen_pos
  have hexp := Real.exp_pos Real.eulerMascheroniConstant
  positivity

lemma M_val_le_eight : M_val ≤ 8 := by
  unfold M_val
  have hu2 : 0 < (hitTotal false 2 Set.univ).toReal :=
    ENNReal.toReal_pos hitTotal_false_two_pos.ne' hitTotal_false_two_ne_top
  have hbound := four_thirds_integral_muRen_le_u2
  have hexp_lt : Real.exp Real.eulerMascheroniConstant < 2 := by
    have h1 : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
    have h2 : Real.exp Real.eulerMascheroniConstant < Real.exp (2 / 3) := Real.exp_lt_exp.mpr h1
    have h3 : Real.exp (2 / 3) ^ 3 < 2 ^ 3 := by
      have h23 : Real.exp (2 / 3) ^ 3 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
        congr 1; norm_num
      rw [h23]
      have he1 := Real.exp_one_lt_d9
      have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      nlinarith
    have h4 : Real.exp (2 / 3) < 2 := by
      by_contra hge
      push Not at hge
      have : (2 : ℝ) ^ 3 ≤ Real.exp (2 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
      linarith
    linarith
  rw [div_le_iff₀ hu2]
  have hexp0 : 0 ≤ Real.exp Real.eulerMascheroniConstant := (Real.exp_pos _).le
  have hstep : Real.exp Real.eulerMascheroniConstant * (16 / 3) * (∫ x, x ∂muRen) =
      4 * Real.exp Real.eulerMascheroniConstant * ((4 / 3) * (∫ x, x ∂muRen)) := by ring
  rw [hstep]
  calc 4 * Real.exp Real.eulerMascheroniConstant * ((4 / 3) * (∫ x, x ∂muRen))
      ≤ 4 * Real.exp Real.eulerMascheroniConstant * (hitTotal false 2 Set.univ).toReal := by gcongr
    _ ≤ 4 * 2 * (hitTotal false 2 Set.univ).toReal := by gcongr
    _ = 8 * (hitTotal false 2 Set.univ).toReal := by ring

/-! ## Section 4: Temporal-Spatial Renewal Decomposition and Smooth Limit Theorem -/

noncomputable def Tfull (f : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (lo i s), kerW t * f (!i) t (y - step t)

noncomputable def Ttab (f : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in tabDom i s, kerW t * f (!i) t (y - step t)

noncomputable def Thit (f : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * f true t (y - step t)

lemma Tfull_mono {f g : Bool → ℝ → ℝ → ℝ≥0∞} (h : ∀ i s y, f i s y ≤ g i s y) (i : Bool) (s y : ℝ) :
    Tfull f i s y ≤ Tfull g i s y :=
  lintegral_mono fun t => by gcongr; exact h (!i) t (y - step t)

lemma Ttab_mono {f g : Bool → ℝ → ℝ → ℝ≥0∞} (h : ∀ i s y, f i s y ≤ g i s y) (i : Bool) (s y : ℝ) :
    Ttab f i s y ≤ Ttab g i s y :=
  lintegral_mono fun t => by gcongr; exact h (!i) t (y - step t)

lemma Thit_mono {f g : Bool → ℝ → ℝ → ℝ≥0∞} (h : ∀ i s y, f i s y ≤ g i s y) (i : Bool) (s y : ℝ) :
    Thit f i s y ≤ Thit g i s y := by
  cases i
  · exact lintegral_mono fun t => by gcongr; exact h true t (y - step t)
  · simp [Thit]

lemma Tfull_split_false (f : Bool → ℝ → ℝ → ℝ≥0∞) (s y : ℝ) :
    Tfull f false s y = Thit f false s y + Ttab f false s y := by
  unfold Tfull Thit Ttab lo tabDom
  simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
  by_cases hs : s - 1 ≤ 3
  · have hmax : max (3 : ℝ) (s - 1) = 3 := max_eq_left hs
    rw [hmax]
    have hunion : Set.Ici (s - 1) = Set.Icc (s - 1) 3 ∪ Set.Ioi 3 := by
      ext t; simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
      constructor
      · intro h
        by_cases h3 : t ≤ 3
        · exact Or.inl ⟨h, h3⟩
        · exact Or.inr (lt_of_not_ge h3)
      · rintro (⟨h, _⟩ | h)
        · exact h
        · linarith
    have hdisj : Disjoint (Set.Icc (s - 1) 3) (Set.Ioi 3) :=
      Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2
    rw [hunion, lintegral_union measurableSet_Ioi hdisj]
  · replace hs : 3 < s - 1 := lt_of_not_ge hs
    have hmax : max (3 : ℝ) (s - 1) = s - 1 := max_eq_right hs.le
    have hemp : Set.Icc (s - 1) 3 = ∅ := Set.Icc_eq_empty (by linarith)
    rw [hmax, hemp, Measure.restrict_empty, lintegral_zero_measure, zero_add]
    exact (setLIntegral_congr Ioi_ae_eq_Ici).symm

lemma Tfull_true_le_three (f : Bool → ℝ → ℝ → ℝ≥0∞) {s : ℝ} (hs : s ≤ 3) (y : ℝ) :
    Tfull f true s y = ∫⁻ t in Set.Ici (2 : ℝ), kerW t * f false t (y - step t) := by
  unfold Tfull lo
  simp only [↓reduceIte, Bool.not_true]
  rw [max_eq_left (by linarith)]

lemma Tfull_true_gt_three (f : Bool → ℝ → ℝ → ℝ≥0∞) {s : ℝ} (hs : 3 < s) (y : ℝ) :
    Tfull f true s y = Ttab f true s y := by
  unfold Tfull Ttab lo tabDom
  simp only [↓reduceIte, Bool.not_true]
  rw [max_eq_right (by linarith)]

lemma measurable_Tfull {f : Bool → ℝ → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (Function.uncurry (f i))) (i : Bool) :
    Measurable (Function.uncurry (Tfull f i)) := by
  have hEq : Function.uncurry (Tfull f i) =
      fun p : ℝ × ℝ => ∫⁻ t, (if lo i p.1 ≤ t then kerW t * f (!i) t (p.2 - step t) else 0) ∂volume := by
    ext ⟨s, y⟩
    change Tfull f i s y = _
    unfold Tfull
    rw [← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    by_cases ht : lo i s ≤ t
    · rw [Set.indicator_of_mem (show t ∈ Set.Ici (lo i s) from ht), if_pos ht]
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ici (lo i s) from ht), if_neg ht]
  rw [hEq]
  refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
    (f := fun q : (ℝ × ℝ) × ℝ => if lo i q.1.1 ≤ q.2 then kerW q.2 * f (!i) q.2 (q.1.2 - step q.2) else 0) ?_
  have hlo : Measurable (fun q : (ℝ × ℝ) × ℝ => lo i q.1.1) := by
    cases i
    · exact (measurable_fst.comp measurable_fst).sub measurable_const
    · exact measurable_const.max ((measurable_fst.comp measurable_fst).sub measurable_const)
  have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | lo i q.1.1 ≤ q.2} :=
    measurableSet_le hlo measurable_snd
  have hbody : Measurable (fun q : (ℝ × ℝ) × ℝ => f (!i) q.2 (q.1.2 - step q.2)) :=
    (hf (!i)).comp (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).sub (measurable_step.comp measurable_snd)))
  exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul hbody) measurable_const

lemma measurable_Ttab {f : Bool → ℝ → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (Function.uncurry (f i))) (i : Bool) :
    Measurable (Function.uncurry (Ttab f i)) := by
  have hEq : Function.uncurry (Ttab f i) =
      fun p : ℝ × ℝ => ∫⁻ t, (if t ∈ tabDom i p.1 then kerW t * f (!i) t (p.2 - step t) else 0) ∂volume := by
    ext ⟨s, y⟩
    change Ttab f i s y = _
    unfold Ttab
    rw [← lintegral_indicator (measurableSet_tabDom i s)]
    refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ tabDom i s
    · rw [Set.indicator_of_mem ht, if_pos ht]
    · rw [Set.indicator_of_notMem ht, if_neg ht]
  rw [hEq]
  refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
    (f := fun q : (ℝ × ℝ) × ℝ => if q.2 ∈ tabDom i q.1.1 then kerW q.2 * f (!i) q.2 (q.1.2 - step q.2) else 0) ?_
  have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.2 ∈ tabDom i q.1.1} := by
    cases i
    · change MeasurableSet {q : (ℝ × ℝ) × ℝ | max 3 (q.1.1 - 1) < q.2}
      exact measurableSet_lt
        (measurable_const.max ((measurable_fst.comp measurable_fst).sub measurable_const))
        measurable_snd
    · change MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 - 1 ≤ q.2}
      exact measurableSet_le ((measurable_fst.comp measurable_fst).sub measurable_const) measurable_snd
  have hbody : Measurable (fun q : (ℝ × ℝ) × ℝ => f (!i) q.2 (q.1.2 - step q.2)) :=
    (hf (!i)).comp (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).sub (measurable_step.comp measurable_snd)))
  exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul hbody) measurable_const

lemma measurable_Thit {f : Bool → ℝ → ℝ → ℝ≥0∞}
    (hf : ∀ i, Measurable (Function.uncurry (f i))) (i : Bool) :
    Measurable (Function.uncurry (Thit f i)) := by
  cases i
  · have hEq : Function.uncurry (Thit f false) =
        fun p : ℝ × ℝ => ∫⁻ t, (if p.1 - 1 ≤ t ∧ t ≤ 3 then kerW t * f true t (p.2 - step t) else 0) ∂volume := by
      ext ⟨s, y⟩
      change Thit f false s y = _
      unfold Thit
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun t => ?_
      by_cases ht : s - 1 ≤ t ∧ t ≤ 3
      · rw [Set.indicator_of_mem (show t ∈ Set.Icc (s - 1) 3 from ht), if_pos ht]
      · rw [Set.indicator_of_notMem (show t ∉ Set.Icc (s - 1) 3 from ht), if_neg ht]
    rw [hEq]
    refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
      (f := fun q : (ℝ × ℝ) × ℝ => if q.1.1 - 1 ≤ q.2 ∧ q.2 ≤ 3 then kerW q.2 * f true q.2 (q.1.2 - step q.2) else 0) ?_
    have hset : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 - 1 ≤ q.2 ∧ q.2 ≤ 3} :=
      (measurableSet_le ((measurable_fst.comp measurable_fst).sub measurable_const) measurable_snd).inter
        (measurableSet_le measurable_snd measurable_const)
    have hbody : Measurable (fun q : (ℝ × ℝ) × ℝ => f true q.2 (q.1.2 - step q.2)) :=
      (hf true).comp (measurable_snd.prodMk ((measurable_snd.comp measurable_fst).sub (measurable_step.comp measurable_snd)))
    exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul hbody) measurable_const
  · change Measurable (fun _ : ℝ × ℝ => (0 : ℝ≥0∞))
    exact measurable_const

/-- Link `q` to `Tfull` via `R = exp y` and scaling by `R^2 = exp (2 * y)`. -/
noncomputable def f0_ind (a b : ℝ) (j : Bool) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  if i = j ∧ Real.exp y ∈ Set.Icc a b ∧ 2 * s < Real.exp y then ENNReal.ofReal (Real.exp (2 * y)) else 0

lemma exp_sub_step {t y : ℝ} (ht : 0 < t) :
    Real.exp (y - step t) = Real.exp y * t / (t + 1) := by
  unfold step
  rw [Real.exp_sub, Real.exp_log (by positivity)]
  field_simp

lemma exp_two_sub_step {t y : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (Real.exp (2 * y)) * ENNReal.ofReal (1 / (t + 1)) =
      kerW t * ENNReal.ofReal (Real.exp (2 * (y - step t))) := by
  unfold kerW
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have h1 : Real.exp (2 * (y - step t)) = (Real.exp (y - step t)) ^ 2 := by
    rw [← Real.exp_nat_mul]; push_cast; rfl
  have h2 : Real.exp (2 * y) = (Real.exp y) ^ 2 := by
    rw [← Real.exp_nat_mul]; push_cast; rfl
  rw [h1, h2, exp_sub_step ht]
  field_simp

lemma q_scaled_eq_Tfull (a b : ℝ) (j : Bool) (n : ℕ) (i : Bool) (s y : ℝ)
    (hs : if i then (1 / 2 : ℝ) ≤ s else (3 / 2 : ℝ) ≤ s) :
    ENNReal.ofReal (Real.exp (2 * y)) * q a b j n i s (Real.exp y) =
      (Tfull^[n] (f0_ind a b j)) i s y := by
  induction n generalizing i s y with
  | zero =>
    simp only [Function.iterate_zero, id_eq, q, f0_ind]
    split_ifs <;> simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ENNReal.ofReal (Real.exp (2 * y)) *
      (∫⁻ t in Set.Ici (lo i s), ENNReal.ofReal (1 / (t + 1)) * q a b j n (!i) t (Real.exp y * t / (t + 1))) =
      ∫⁻ t in Set.Ici (lo i s), kerW t * (Tfull^[n] (f0_ind a b j)) (!i) t (y - step t)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
    have ht_dom : if !i then (1 / 2 : ℝ) ≤ t else (3 / 2 : ℝ) ≤ t := by
      cases i
      · simp only [Bool.not_false, ↓reduceIte]
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        simp only [lo, Bool.false_eq_true, ↓reduceIte, Set.mem_Ici] at ht
        linarith
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        simp only [lo, ↓reduceIte, Set.mem_Ici, max_le_iff] at ht
        linarith
    have ht0 : 0 < t := by
      cases i
      · simp only [Bool.not_false, ↓reduceIte] at ht_dom; linarith
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ht_dom; linarith
    rw [← mul_assoc, exp_two_sub_step ht0, mul_assoc, ← exp_sub_step ht0, ih (!i) t (y - step t) ht_dom]

/-! ### Exact Renewal Decomposition for Arbitrary Measurable `f0` -/

noncomputable def F_total (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, (Tfull^[n] f0) i s y

noncomputable def G_tot (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (2 : ℝ), kerW t * F_total f0 false t (y - step t)

noncomputable def R_tab (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, (Ttab^[n] f0) i s y

noncomputable def H_hit (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, (Ttab^[n] (Thit f0)) i s y

noncomputable def H_cyc (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ici (2 : ℝ), kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))

noncomputable def S_ren (P : ℕ → Measure ℝ) (f0 : Bool → ℝ → ℝ → ℝ≥0∞) (y : ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ∫⁻ x, H_cyc f0 (y - x) ∂(P k)

lemma measurable_H_cyc {f0 : Bool → ℝ → ℝ → ℝ≥0∞}
    (hf0 : ∀ i, Measurable (Function.uncurry (f0 i))) :
    Measurable (H_cyc f0) := by
  have hm_tab : ∀ n i, Measurable (Function.uncurry ((Ttab^[n] f0) i)) := by
    intro n; induction n with
    | zero => exact hf0
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ttab ih i
  have hm_hit : ∀ n i, Measurable (Function.uncurry ((Ttab^[n] (Thit f0)) i)) := by
    intro n; induction n with
    | zero => exact measurable_Thit hf0
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ttab ih i
  have hm_R : Measurable (Function.uncurry (R_tab f0 false)) :=
    Measurable.tsum fun n => hm_tab n false
  have hm_H : Measurable (Function.uncurry (H_hit f0 false)) :=
    Measurable.tsum fun n => hm_hit n false
  have hEq : H_cyc f0 = fun y => ∫⁻ t, (if (2 : ℝ) ≤ t then
      kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t)) else 0) ∂volume := by
    ext y; unfold H_cyc
    rw [← lintegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    by_cases ht : (2 : ℝ) ≤ t
    · rw [Set.indicator_of_mem (show t ∈ Set.Ici (2 : ℝ) from ht), if_pos ht]
    · rw [Set.indicator_of_notMem (show t ∉ Set.Ici (2 : ℝ) from ht), if_neg ht]
  rw [hEq]
  refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
    (f := fun q : ℝ × ℝ => if (2 : ℝ) ≤ q.2 then
      kerW q.2 * (R_tab f0 false q.2 (q.1 - step q.2) + H_hit f0 false q.2 (q.1 - step q.2)) else 0) ?_
  have hset : MeasurableSet {q : ℝ × ℝ | (2 : ℝ) ≤ q.2} :=
    measurableSet_le measurable_const measurable_snd
  have harg : Measurable (fun q : ℝ × ℝ => (q.2, q.1 - step q.2)) :=
    measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd))
  exact Measurable.ite hset
    ((measurable_kerW.comp measurable_snd).mul ((hm_R.comp harg).add (hm_H.comp harg)))
    measurable_const

lemma isProbabilityMeasure_P (P : ℕ → Measure ℝ) (hP0 : P 0 = Measure.dirac 0)
    (hPsucc : ∀ k, P (k + 1) = (P k).conv muRen) (k : ℕ) :
    IsProbabilityMeasure (P k) := by
  induction k with
  | zero => rw [hP0]; infer_instance
  | succ k ih => rw [hPsucc k]; infer_instance

lemma measurable_S_ren (P : ℕ → Measure ℝ) (hP0 : P 0 = Measure.dirac 0)
    (hPsucc : ∀ k, P (k + 1) = (P k).conv muRen)
    {f0 : Bool → ℝ → ℝ → ℝ≥0∞} (hf0 : ∀ i, Measurable (Function.uncurry (f0 i))) :
    Measurable (S_ren P f0) := by
  have hmH := measurable_H_cyc hf0
  refine Measurable.tsum fun k => ?_
  have : IsProbabilityMeasure (P k) := isProbabilityMeasure_P P hP0 hPsucc k
  exact Measurable.lintegral_prod_right' (ν := P k)
    (f := fun p : ℝ × ℝ => H_cyc f0 (p.1 - p.2))
    (hmH.comp (measurable_fst.sub measurable_snd))

lemma S_ren_eq (P : ℕ → Measure ℝ) (hP0 : P 0 = Measure.dirac 0)
    (hPsucc : ∀ k, P (k + 1) = (P k).conv muRen)
    {f0 : Bool → ℝ → ℝ → ℝ≥0∞} (hf0 : ∀ i, Measurable (Function.uncurry (f0 i))) (y : ℝ) :
    S_ren P f0 y = H_cyc f0 y + ∫⁻ x, S_ren P f0 (y - x) ∂muRen := by
  have hmH := measurable_H_cyc hf0
  unfold S_ren
  rw [ennreal_tsum_eq_zero_add]
  congr 1
  · rw [hP0, lintegral_dirac' (f := fun x => H_cyc f0 (y - x)) _ (hmH.comp (measurable_const_sub y)), sub_zero]
  · have hstep : ∀ k : ℕ, (∫⁻ x, H_cyc f0 (y - x) ∂(P (k + 1))) =
        ∫⁻ z, (∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k)) ∂muRen := by
      intro k
      have : IsProbabilityMeasure (P k) := isProbabilityMeasure_P P hP0 hPsucc k
      rw [hPsucc k, Measure.lintegral_conv (f := fun x => H_cyc f0 (y - x)) (hmH.comp (measurable_const_sub y))]
      have hmeas2 : Measurable (Function.uncurry fun x z : ℝ => H_cyc f0 (y - (x + z))) :=
        hmH.comp (measurable_const.sub (measurable_fst.add measurable_snd))
      rw [lintegral_lintegral_swap hmeas2.aemeasurable]
      refine lintegral_congr fun z => lintegral_congr fun x => ?_
      congr 1; ring
    simp_rw [hstep]
    rw [← lintegral_tsum (f := fun k z => ∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k))]
    intro k
    have : IsProbabilityMeasure (P k) := isProbabilityMeasure_P P hP0 hPsucc k
    exact (Measurable.lintegral_prod_right' (ν := P k)
      (f := fun p : ℝ × ℝ => H_cyc f0 ((y - p.1) - p.2))
      (hmH.comp ((measurable_const.sub measurable_fst).sub measurable_snd))).aemeasurable

/-- Exact fixed-point identity: `F_total f0 i s y = R_tab + H_hit + ∫ S_ren ∂(hitTotal i s)` outside `A`,
    and `G_tot f0 y = S_ren P f0 y` everywhere! -/
lemma F_total_renewal_eq (P : ℕ → Measure ℝ) (hP0 : P 0 = Measure.dirac 0)
    (hPsucc : ∀ k, P (k + 1) = (P k).conv muRen)
    {f0 : Bool → ℝ → ℝ → ℝ≥0∞} (hf0 : ∀ i, Measurable (Function.uncurry (f0 i))) :
    (∀ y : ℝ, G_tot f0 y = S_ren P f0 y) ∧
    (∀ i s y, (i = false ∨ 3 < s) →
      F_total f0 i s y = R_tab f0 i s y + H_hit f0 i s y + ∫⁻ x, S_ren P f0 (y - x) ∂(hitTotal i s)) := by
  have hmS := measurable_S_ren P hP0 hPsucc hf0
  have hm_full : ∀ n i, Measurable (Function.uncurry ((Tfull^[n] f0) i)) := by
    intro n; induction n with
    | zero => exact hf0
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Tfull ih i
  have hm_tab : ∀ n i, Measurable (Function.uncurry ((Ttab^[n] f0) i)) := by
    intro n; induction n with
    | zero => exact hf0
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ttab ih i
  have hm_hit : ∀ n i, Measurable (Function.uncurry ((Ttab^[n] (Thit f0)) i)) := by
    intro n; induction n with
    | zero => exact measurable_Thit hf0
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ttab ih i
  have hm_F : ∀ i, Measurable (Function.uncurry (F_total f0 i)) := fun i =>
    Measurable.tsum fun n => hm_full n i
  have hm_R : ∀ i, Measurable (Function.uncurry (R_tab f0 i)) := fun i =>
    Measurable.tsum fun n => hm_tab n i
  have hm_H : ∀ i, Measurable (Function.uncurry (H_hit f0 i)) := fun i =>
    Measurable.tsum fun n => hm_hit n i
  have hm_G : Measurable (G_tot f0) := by
    have hEq : G_tot f0 = fun y => ∫⁻ t, (if (2 : ℝ) ≤ t then kerW t * F_total f0 false t (y - step t) else 0) ∂volume := by
      ext y; unfold G_tot
      rw [← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun t => ?_
      by_cases ht : (2 : ℝ) ≤ t
      · rw [Set.indicator_of_mem (show t ∈ Set.Ici (2 : ℝ) from ht), if_pos ht]
      · rw [Set.indicator_of_notMem (show t ∉ Set.Ici (2 : ℝ) from ht), if_neg ht]
    rw [hEq]
    refine Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ))
      (f := fun q : ℝ × ℝ => if (2 : ℝ) ≤ q.2 then kerW q.2 * F_total f0 false q.2 (q.1 - step q.2) else 0) ?_
    have hset : MeasurableSet {q : ℝ × ℝ | (2 : ℝ) ≤ q.2} := measurableSet_le measurable_const measurable_snd
    have harg : Measurable (fun q : ℝ × ℝ => (q.2, q.1 - step q.2)) :=
      measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd))
    exact Measurable.ite hset ((measurable_kerW.comp measurable_snd).mul ((hm_F false).comp harg)) measurable_const
  -- Helper: measurable (fun t => ∫⁻ x, g (y - step t - x) ∂(hitMeas n i t))
  have hm_int_hit : ∀ (g : ℝ → ℝ≥0∞), Measurable g → ∀ n i y,
      Measurable (fun t : ℝ => ∫⁻ x, g (y - step t - x) ∂(hitMeas n i t)) := by
    intro g hg n i y
    have hEq : (fun t : ℝ => ∫⁻ x, g (y - step t - x) ∂(hitMeas n i t)) = fun t =>
        ⨆ k : ℕ, ∑ c ∈ (SimpleFunc.eapprox g k).range,
          c * hitFun n i t ((fun x => x + step t) ⁻¹' ((fun z => y - z) ⁻¹' ((SimpleFunc.eapprox g k) ⁻¹' {c}))) := by
      ext t
      have hsup := SimpleFunc.iSup_eapprox_apply hg
      have hmono := SimpleFunc.monotone_eapprox g
      calc ∫⁻ x, g (y - step t - x) ∂(hitMeas n i t)
          = ∫⁻ x, ⨆ k, SimpleFunc.eapprox g k (y - step t - x) ∂(hitMeas n i t) :=
            lintegral_congr fun x => (hsup _).symm
        _ = ⨆ k, ∫⁻ x, SimpleFunc.eapprox g k (y - step t - x) ∂(hitMeas n i t) :=
            lintegral_iSup (fun k => (SimpleFunc.eapprox g k).measurable.comp
              (measurable_const.sub measurable_id)) (fun a b hab x => hmono hab _)
        _ = _ := by
            refine iSup_congr fun k => ?_
            have hmap : ∫⁻ x, SimpleFunc.eapprox g k (y - step t - x) ∂(hitMeas n i t) =
                ∫⁻ z, SimpleFunc.eapprox g k z ∂((hitMeas n i t).map (fun x => y - step t - x)) :=
              (lintegral_map (SimpleFunc.eapprox g k).measurable (measurable_const_sub (y - step t))).symm
            rw [hmap, SimpleFunc.lintegral_eq_lintegral]
            refine Finset.sum_congr rfl fun c _ => ?_
            congr 1
            have hfib := (SimpleFunc.eapprox g k).measurableSet_fiber c
            rw [Measure.map_apply (measurable_const_sub (y - step t)) hfib]
            have hpre : (fun x => y - step t - x) ⁻¹' ((SimpleFunc.eapprox g k) ⁻¹' {c}) =
                (fun x => x + step t) ⁻¹' ((fun z => y - z) ⁻¹' ((SimpleFunc.eapprox g k) ⁻¹' {c})) := by
              ext x; simp only [Set.mem_preimage]; rw [show y - step t - x = y - (x + step t) by ring]
            rw [hpre, hitMeas_apply _ _ _ ((hfib.preimage (measurable_const_sub y)).preimage (measurable_add_const (step t)))]
    rw [hEq]
    refine Measurable.iSup fun k => Finset.measurable_sum _ fun c _ => measurable_const.mul ?_
    exact measurable_hitFun_step n i (((SimpleFunc.eapprox g k).measurableSet_fiber c).preimage
      (measurable_const_sub y))
  -- Define candidate fixed point B
  let B : Bool → ℝ → ℝ → ℝ≥0∞ := fun i s y =>
    if i = true ∧ s ≤ 3 then f0 true s y + S_ren P f0 y
    else R_tab f0 i s y + H_hit f0 i s y + ∫⁻ x, S_ren P f0 (y - x) ∂(hitTotal i s)
  -- Helper: ∫⁻ x, S (y - x) ∂(hitTotal i s) satisfies the recurrence
  have hHitRec : ∀ (g : ℝ → ℝ≥0∞), Measurable g → ∀ i s y,
      (i = false ∨ 3 < s) →
      (∫⁻ x, g (y - x) ∂(hitTotal i s)) =
        (if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * g (y - step t)) +
        ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, g (y - step t - x) ∂(hitTotal (!i) t) := by
    intro g hg i s y _
    unfold hitTotal
    rw [lintegral_sum_measure, ennreal_tsum_eq_zero_add]
    congr 1
    · cases i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact lintegral_hitMeas_zero_false (g := fun x => g (y - x)) s (hg.comp (measurable_const_sub y))
      · simp only [↓reduceIte, lintegral_hitMeas_zero_true]
    · have hstep : ∀ n : ℕ, (∫⁻ x, g (y - x) ∂(hitMeas (n + 1) i s)) =
          ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, g (y - step t - x) ∂(hitMeas n (!i) t) := by
        intro n
        rw [lintegral_hitMeas_succ (g := fun x => g (y - x)) n i s (hg.comp (measurable_const_sub y))]
        refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
        congr 1; refine lintegral_congr fun x => ?_; congr 1; ring
      simp_rw [hstep]
      rw [← lintegral_tsum (f := fun n t => kerW t * ∫⁻ x, g (y - step t - x) ∂(hitMeas n (!i) t))
        (fun n => (measurable_kerW.mul (hm_int_hit g hg n (!i) y)).aemeasurable)]
      refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
      rw [lintegral_sum_measure, ← ENNReal.tsum_mul_left]
  -- Helper: ∫⁻ t in Ici 2, kerW t * ∫⁻ x, g (y - step t - x) ∂(hitTotal false t) = ∫⁻ x, g (y - x) ∂muRen
  have hMuRec : ∀ (g : ℝ → ℝ≥0∞), Measurable g → ∀ y,
      (∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∫⁻ x, g (y - step t - x) ∂(hitTotal false t)) =
        ∫⁻ x, g (y - x) ∂muRen := by
    intro g hg y
    unfold muRen
    rw [lintegral_sum_measure]
    have hstep : ∀ n : ℕ, (∫⁻ x, g (y - x) ∂(muStep n)) =
        ∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∫⁻ x, g (y - step t - x) ∂(hitMeas n false t) := by
      intro n
      rw [lintegral_muStep (g := fun x => g (y - x)) n (hg.comp (measurable_const_sub y))]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      congr 1; refine lintegral_congr fun x => ?_; congr 1; ring
    simp_rw [hstep]
    rw [← lintegral_tsum (f := fun n t => kerW t * ∫⁻ x, g (y - step t - x) ∂(hitMeas n false t))
      (fun n => (measurable_kerW.mul (hm_int_hit g hg n false y)).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
    unfold hitTotal
    rw [lintegral_sum_measure, ← ENNReal.tsum_mul_left]
  -- Helper: R_tab and H_hit recurrences
  have hR_eq : ∀ i s y, R_tab f0 i s y = f0 i s y + Ttab (R_tab f0) i s y := by
    intro i s y
    unfold R_tab
    rw [ennreal_tsum_eq_zero_add]
    congr 1
    have hstep : ∀ n, (Ttab^[n + 1] f0) i s y =
        ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] f0) (!i) t (y - step t) := fun n => by
      rw [Function.iterate_succ_apply']; rfl
    simp_rw [hstep]
    change ∑' n : ℕ, ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] f0) (!i) t (y - step t) =
      ∫⁻ t in tabDom i s, kerW t * ∑' n : ℕ, (Ttab^[n] f0) (!i) t (y - step t)
    rw [← lintegral_tsum (f := fun n t => kerW t * (Ttab^[n] f0) (!i) t (y - step t))
      (fun n => (measurable_kerW.mul ((hm_tab n (!i)).comp
        (measurable_id.prodMk (measurable_const.sub measurable_step)))).aemeasurable)]
    refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
    rw [← ENNReal.tsum_mul_left]
  have hH_eq : ∀ i s y, H_hit f0 i s y = Thit f0 i s y + Ttab (H_hit f0) i s y := by
    intro i s y
    unfold H_hit
    rw [ennreal_tsum_eq_zero_add]
    congr 1
    have hstep : ∀ n, (Ttab^[n + 1] (Thit f0)) i s y =
        ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] (Thit f0)) (!i) t (y - step t) := fun n => by
      rw [Function.iterate_succ_apply']; rfl
    simp_rw [hstep]
    change ∑' n : ℕ, ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] (Thit f0)) (!i) t (y - step t) =
      ∫⁻ t in tabDom i s, kerW t * ∑' n : ℕ, (Ttab^[n] (Thit f0)) (!i) t (y - step t)
    rw [← lintegral_tsum (f := fun n t => kerW t * (Ttab^[n] (Thit f0)) (!i) t (y - step t))
      (fun n => (measurable_kerW.mul ((hm_hit n (!i)).comp
        (measurable_id.prodMk (measurable_const.sub measurable_step)))).aemeasurable)]
    refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
    rw [← ENNReal.tsum_mul_left]
  have hF_eq : ∀ i s y, F_total f0 i s y = f0 i s y + Tfull (F_total f0) i s y := by
    intro i s y
    unfold F_total
    rw [ennreal_tsum_eq_zero_add]
    congr 1
    have hstep : ∀ n, (Tfull^[n + 1] f0) i s y =
        ∫⁻ t in Set.Ici (lo i s), kerW t * (Tfull^[n] f0) (!i) t (y - step t) := fun n => by
      rw [Function.iterate_succ_apply']; rfl
    simp_rw [hstep]
    change ∑' n : ℕ, ∫⁻ t in Set.Ici (lo i s), kerW t * (Tfull^[n] f0) (!i) t (y - step t) =
      ∫⁻ t in Set.Ici (lo i s), kerW t * ∑' n : ℕ, (Tfull^[n] f0) (!i) t (y - step t)
    rw [← lintegral_tsum (f := fun n t => kerW t * (Tfull^[n] f0) (!i) t (y - step t))
      (fun n => (measurable_kerW.mul ((hm_full n (!i)).comp
        (measurable_id.prodMk (measurable_const.sub measurable_step)))).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
    rw [← ENNReal.tsum_mul_left]
  -- Step A: Show f0 + Tfull B = B everywhere!
  have hB_fp : ∀ i s y, f0 i s y + Tfull B i s y = B i s y := by
    intro i s y
    by_cases hA : i = true ∧ s ≤ 3
    · rcases hA with ⟨rfl, hs3⟩
      simp only [B, hs3, and_self, ↓reduceIte]
      rw [Tfull_true_le_three B hs3]
      congr 1
      have harg : ∀ t ∈ Set.Ici (2 : ℝ), kerW t * B false t (y - step t) =
          kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t)) +
          kerW t * ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal false t) := by
        intro t _; simp only [B, Bool.false_eq_true, false_and, ↓reduceIte, mul_add]
      rw [setLIntegral_congr_fun measurableSet_Ici harg]
      have hm1 : Measurable (fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) :=
        measurable_kerW.mul (((hm_R false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))).add
          ((hm_H false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))
      rw [lintegral_add_left (f := fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) hm1]
      rw [hMuRec (S_ren P f0) hmS y]
      exact (S_ren_eq P hP0 hPsucc hf0 y).symm
    · have hout : i = false ∨ 3 < s := by
        cases i
        · exact Or.inl rfl
        · exact Or.inr (lt_of_not_ge fun h => hA ⟨rfl, h⟩)
      simp only [B, hA, ↓reduceIte]
      -- Split Tfull B into Thit B + Ttab B
      have hT_eq : Tfull B i s y =
          (if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * (f0 true t (y - step t) + S_ren P f0 (y - step t))) +
          ∫⁻ t in tabDom i s, kerW t * (R_tab f0 (!i) t (y - step t) + H_hit f0 (!i) t (y - step t) +
            ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal (!i) t)) := by
        cases i
        · rw [Tfull_split_false B s y]
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          congr 1
          · unfold Thit; simp only [Bool.false_eq_true, ↓reduceIte]
            refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
            simp only [B, ht.2, and_self, ↓reduceIte]
          · unfold Ttab
            simp only [Bool.not_false]
            refine setLIntegral_congr_fun (measurableSet_tabDom false s) fun t ht => ?_
            simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi] at ht
            have ht3 : ¬ t ≤ 3 := not_le.mpr (lt_of_le_of_lt (le_max_left 3 (s - 1)) ht)
            simp only [B, ht3, and_false, ↓reduceIte]
        · have hs3 : 3 < s := hout.resolve_left (by simp)
          rw [Tfull_true_gt_three B hs3]
          simp only [↓reduceIte, zero_add, Bool.not_true]
          unfold Ttab
          simp only [Bool.not_true]
          refine setLIntegral_congr_fun (measurableSet_tabDom true s) fun t _ => ?_
          simp only [B, Bool.false_eq_true, false_and, ↓reduceIte]
      rw [hT_eq]
      -- Split both integrals into their 2 and 3 pieces!
      have h1 : (if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * (f0 true t (y - step t) + S_ren P f0 (y - step t))) =
          Thit f0 i s y + (if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * S_ren P f0 (y - step t)) := by
        cases i
        · simp only [Bool.false_eq_true, ↓reduceIte, Thit]
          simp_rw [mul_add]
          exact lintegral_add_left (f := fun t => kerW t * f0 true t (y - step t))
            (measurable_kerW.mul ((hf0 true).comp (measurable_id.prodMk (measurable_const.sub measurable_step)))) _
        · simp [Thit]
      have h2 : (∫⁻ t in tabDom i s, kerW t * (R_tab f0 (!i) t (y - step t) + H_hit f0 (!i) t (y - step t) +
            ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal (!i) t))) =
          Ttab (R_tab f0) i s y + Ttab (H_hit f0) i s y +
          ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal (!i) t) := by
        simp_rw [mul_add]
        have hmR' : Measurable (fun t => kerW t * R_tab f0 (!i) t (y - step t)) :=
          measurable_kerW.mul ((hm_R (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step)))
        have hmH' : Measurable (fun t => kerW t * H_hit f0 (!i) t (y - step t)) :=
          measurable_kerW.mul ((hm_H (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step)))
        rw [lintegral_add_left (f := fun t => kerW t * R_tab f0 (!i) t (y - step t) + kerW t * H_hit f0 (!i) t (y - step t))
          (hmR'.add hmH'), lintegral_add_left (f := fun t => kerW t * R_tab f0 (!i) t (y - step t)) hmR']
        rfl
      rw [h1, h2]
      calc f0 i s y + ((Thit f0 i s y + (if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * S_ren P f0 (y - step t))) +
            (Ttab (R_tab f0) i s y + Ttab (H_hit f0) i s y +
              ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal (!i) t)))
          = (f0 i s y + Ttab (R_tab f0) i s y) + (Thit f0 i s y + Ttab (H_hit f0) i s y) +
            ((if i then 0 else ∫⁻ t in Set.Icc (s - 1) 3, kerW t * S_ren P f0 (y - step t)) +
              ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal (!i) t)) := by abel
        _ = R_tab f0 i s y + H_hit f0 i s y + ∫⁻ x, S_ren P f0 (y - x) ∂(hitTotal i s) := by
            rw [← hR_eq, ← hH_eq, ← hHitRec (S_ren P f0) hmS i s y hout]
  -- Step B: F_total ≤ B everywhere (by 3-line induction on partial sums!)
  have hF_le_B : ∀ i s y, F_total f0 i s y ≤ B i s y := by
    have hpart : ∀ N i s y, (∑ n ∈ Finset.range N, (Tfull^[n] f0) i s y) ≤ B i s y := by
      intro N
      induction N with
      | zero => intro i s y; simp
      | succ N ih =>
        intro i s y
        rw [Finset.sum_range_succ']
        simp only [Function.iterate_zero, id_eq]
        rw [add_comm]
        calc f0 i s y + ∑ k ∈ Finset.range N, (Tfull^[k + 1] f0) i s y
            = f0 i s y + Tfull (fun b t z => ∑ k ∈ Finset.range N, (Tfull^[k] f0) b t z) i s y := by
              congr 1
              have hstep : ∀ k, (Tfull^[k + 1] f0) i s y =
                  ∫⁻ t in Set.Ici (lo i s), kerW t * (Tfull^[k] f0) (!i) t (y - step t) := fun k => by
                rw [Function.iterate_succ_apply']; rfl
              simp_rw [hstep]
              change ∑ k ∈ Finset.range N, ∫⁻ t in Set.Ici (lo i s), kerW t * (Tfull^[k] f0) (!i) t (y - step t) =
                ∫⁻ t in Set.Ici (lo i s), kerW t * ∑ k ∈ Finset.range N, (Tfull^[k] f0) (!i) t (y - step t)
              rw [← lintegral_finsetSum (f := fun k t => kerW t * (Tfull^[k] f0) (!i) t (y - step t)) _
                (fun k _ => measurable_kerW.mul
                  ((hm_full k (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))]
              refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
              rw [Finset.mul_sum]
          _ ≤ f0 i s y + Tfull B i s y := by gcongr; exact Tfull_mono ih i s y
          _ = B i s y := hB_fp i s y
    intro i s y
    unfold F_total
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun N => hpart N i s y
  -- Step C: Lower bound: S_ren ≤ G_tot and B ≤ F_total!
  have hG_A : ∀ s y, s ≤ 3 → F_total f0 true s y = f0 true s y + G_tot f0 y := by
    intro s y hs3
    rw [hF_eq, Tfull_true_le_three _ hs3]
    rfl
  have hLower_out : ∀ i s y, (i = false ∨ 3 < s) →
      R_tab f0 i s y + H_hit f0 i s y + ∫⁻ x, G_tot f0 (y - x) ∂(hitTotal i s) ≤ F_total f0 i s y := by
    have hpart : ∀ N i s y, (i = false ∨ 3 < s) →
        (∑ n ∈ Finset.range N, (Ttab^[n] f0) i s y) +
        (∑ n ∈ Finset.range N, (Ttab^[n] (Thit f0)) i s y) +
        (∑ n ∈ Finset.range N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas n i s)) ≤ F_total f0 i s y := by
      intro N
      induction N with
      | zero => intro i s y _; simp
      | succ N ih =>
        intro i s y hout
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Function.iterate_zero, id_eq]
        -- Combine step-0 terms and step-(k+1) terms via Tfull!
        have hstepR : (∑ k ∈ Finset.range N, (Ttab^[k + 1] f0) i s y) =
            Ttab (fun b t z => ∑ k ∈ Finset.range N, (Ttab^[k] f0) b t z) i s y := by
          have hs' : ∀ k, (Ttab^[k + 1] f0) i s y =
              ∫⁻ t in tabDom i s, kerW t * (Ttab^[k] f0) (!i) t (y - step t) := fun k => by
            rw [Function.iterate_succ_apply']; rfl
          simp_rw [hs']
          change ∑ k ∈ Finset.range N, ∫⁻ t in tabDom i s, kerW t * (Ttab^[k] f0) (!i) t (y - step t) =
            ∫⁻ t in tabDom i s, kerW t * ∑ k ∈ Finset.range N, (Ttab^[k] f0) (!i) t (y - step t)
          rw [← lintegral_finsetSum (f := fun k t => kerW t * (Ttab^[k] f0) (!i) t (y - step t)) _
            (fun k _ => measurable_kerW.mul
              ((hm_tab k (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))]
          refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => by rw [Finset.mul_sum]
        have hstepH : (∑ k ∈ Finset.range N, (Ttab^[k + 1] (Thit f0)) i s y) =
            Ttab (fun b t z => ∑ k ∈ Finset.range N, (Ttab^[k] (Thit f0)) b t z) i s y := by
          have hs' : ∀ k, (Ttab^[k + 1] (Thit f0)) i s y =
              ∫⁻ t in tabDom i s, kerW t * (Ttab^[k] (Thit f0)) (!i) t (y - step t) := fun k => by
            rw [Function.iterate_succ_apply']; rfl
          simp_rw [hs']
          change ∑ k ∈ Finset.range N, ∫⁻ t in tabDom i s, kerW t * (Ttab^[k] (Thit f0)) (!i) t (y - step t) =
            ∫⁻ t in tabDom i s, kerW t * ∑ k ∈ Finset.range N, (Ttab^[k] (Thit f0)) (!i) t (y - step t)
          rw [← lintegral_finsetSum (f := fun k t => kerW t * (Ttab^[k] (Thit f0)) (!i) t (y - step t)) _
            (fun k _ => measurable_kerW.mul
              ((hm_hit k (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))]
          refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => by rw [Finset.mul_sum]
        have hstepG : (∑ k ∈ Finset.range N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas (k + 1) i s)) =
            ∫⁻ t in tabDom i s, kerW t * ∑ k ∈ Finset.range N, ∫⁻ x, G_tot f0 (y - step t - x) ∂(hitMeas k (!i) t) := by
          have hs' : ∀ k, (∫⁻ x, G_tot f0 (y - x) ∂(hitMeas (k + 1) i s)) =
              ∫⁻ t in tabDom i s, kerW t * ∫⁻ x, G_tot f0 (y - step t - x) ∂(hitMeas k (!i) t) := by
            intro k
            rw [lintegral_hitMeas_succ (g := fun x => G_tot f0 (y - x)) k i s (hm_G.comp (measurable_const_sub y))]
            refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
            congr 1; refine lintegral_congr fun x => ?_; congr 1; ring
          simp_rw [hs']
          rw [← lintegral_finsetSum (f := fun k t => kerW t * ∫⁻ x, G_tot f0 (y - step t - x) ∂(hitMeas k (!i) t))
            _ (fun k _ => measurable_kerW.mul (hm_int_hit (G_tot f0) hm_G k (!i) y))]
          refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => by rw [Finset.mul_sum]
        have htab_le : (∑ k ∈ Finset.range N, (Ttab^[k + 1] f0) i s y) +
            (∑ k ∈ Finset.range N, (Ttab^[k + 1] (Thit f0)) i s y) +
            (∑ k ∈ Finset.range N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas (k + 1) i s)) ≤
            Ttab (F_total f0) i s y := by
          rw [hstepR, hstepH, hstepG]
          change (∫⁻ t in tabDom i s, kerW t * ∑ k ∈ Finset.range N, (Ttab^[k] f0) (!i) t (y - step t)) +
            (∫⁻ t in tabDom i s, kerW t * ∑ k ∈ Finset.range N, (Ttab^[k] (Thit f0)) (!i) t (y - step t)) +
            (∫⁻ t in tabDom i s, kerW t * ∑ k ∈ Finset.range N, ∫⁻ x, G_tot f0 (y - step t - x) ∂(hitMeas k (!i) t)) ≤
            ∫⁻ t in tabDom i s, kerW t * F_total f0 (!i) t (y - step t)
          have hm1 : Measurable (fun t => kerW t * ∑ k ∈ Finset.range N, (Ttab^[k] f0) (!i) t (y - step t)) :=
            measurable_kerW.mul (Finset.measurable_sum _ fun k _ =>
              (hm_tab k (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step)))
          have hm2 : Measurable (fun t => kerW t * ∑ k ∈ Finset.range N, (Ttab^[k] (Thit f0)) (!i) t (y - step t)) :=
            measurable_kerW.mul (Finset.measurable_sum _ fun k _ =>
              (hm_hit k (!i)).comp (measurable_id.prodMk (measurable_const.sub measurable_step)))
          rw [← lintegral_add_left (f := fun t => kerW t * ∑ k ∈ Finset.range N, (Ttab^[k] f0) (!i) t (y - step t)) hm1,
            ← lintegral_add_left (f := fun t => kerW t * (∑ k ∈ Finset.range N, (Ttab^[k] f0) (!i) t (y - step t)) +
              kerW t * (∑ k ∈ Finset.range N, (Ttab^[k] (Thit f0)) (!i) t (y - step t))) (hm1.add hm2)]
          refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
          rw [← mul_add, ← mul_add]
          gcongr
          apply ih (!i) t (y - step t)
          cases i
          · right; simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht; exact ht.1
          · left; rfl
        have hhit0 : Thit f0 i s y + (∫⁻ x, G_tot f0 (y - x) ∂(hitMeas 0 i s)) = Thit (F_total f0) i s y := by
          cases i
          · rw [lintegral_hitMeas_zero_false (g := fun x => G_tot f0 (y - x)) s (hm_G.comp (measurable_const_sub y))]
            unfold Thit; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← lintegral_add_left (f := fun t => kerW t * f0 true t (y - step t))
              (measurable_kerW.mul ((hf0 true).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))]
            refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
            rw [← mul_add, ← hG_A t (y - step t) ht.2]
          · simp [Thit, lintegral_hitMeas_zero_true]
        have hfull : f0 i s y + (Thit (F_total f0) i s y + Ttab (F_total f0) i s y) = F_total f0 i s y := by
          rw [hF_eq i s y]
          congr 1
          cases i
          · exact (Tfull_split_false (F_total f0) s y).symm
          · have hs3 : 3 < s := hout.resolve_left (by simp)
            simp [Thit, Tfull_true_gt_three _ hs3]
        calc (∑ k ∈ Finset.range N, (Ttab^[k + 1] f0) i s y) + f0 i s y +
              ((∑ k ∈ Finset.range N, (Ttab^[k + 1] (Thit f0)) i s y) + Thit f0 i s y) +
              ((∑ k ∈ Finset.range N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas (k + 1) i s)) +
                ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas 0 i s))
            = f0 i s y + ((Thit f0 i s y + ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas 0 i s)) +
                ((∑ k ∈ Finset.range N, (Ttab^[k + 1] f0) i s y) +
                 (∑ k ∈ Finset.range N, (Ttab^[k + 1] (Thit f0)) i s y) +
                 (∑ k ∈ Finset.range N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas (k + 1) i s)))) := by abel
          _ ≤ f0 i s y + (Thit (F_total f0) i s y + Ttab (F_total f0) i s y) := by
              rw [hhit0]; gcongr
          _ = F_total f0 i s y := hfull
    intro i s y hout
    unfold R_tab H_hit hitTotal
    rw [lintegral_sum_measure, ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
    rw [ENNReal.add_iSup]
    refine iSup_le fun N3 => ?_
    rw [ENNReal.iSup_add, ENNReal.iSup_add]
    refine iSup_le fun N1 => ?_
    rw [ENNReal.add_iSup, ENNReal.iSup_add]
    refine iSup_le fun N2 => ?_
    let N := max N1 (max N2 N3)
    have hmono : ∀ (u : ℕ → ℝ≥0∞) {a b : ℕ}, a ≤ b → ∑ k ∈ Finset.range a, u k ≤ ∑ k ∈ Finset.range b, u k :=
      fun u _ _ hab => Finset.sum_le_sum_of_subset (Finset.range_mono hab)
    calc (∑ k ∈ Finset.range N1, (Ttab^[k] f0) i s y) +
          (∑ k ∈ Finset.range N2, (Ttab^[k] (Thit f0)) i s y) +
          (∑ k ∈ Finset.range N3, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas k i s))
        ≤ (∑ k ∈ Finset.range N, (Ttab^[k] f0) i s y) +
          (∑ k ∈ Finset.range N, (Ttab^[k] (Thit f0)) i s y) +
          (∑ k ∈ Finset.range N, ∫⁻ x, G_tot f0 (y - x) ∂(hitMeas k i s)) := by
          gcongr
          · exact le_max_left N1 (max N2 N3)
          · exact le_trans (le_max_left N2 N3) (le_max_right N1 (max N2 N3))
          · exact le_trans (le_max_right N2 N3) (le_max_right N1 (max N2 N3))
      _ ≤ F_total f0 i s y := hpart N i s y hout
  -- Integrate hLower_out over t ∈ Ici 2 to get H_cyc + G_tot * muRen ≤ G_tot
  have hG_super : ∀ y, H_cyc f0 y + ∫⁻ x, G_tot f0 (y - x) ∂muRen ≤ G_tot f0 y := by
    intro y
    rw [← hMuRec (G_tot f0) hm_G y]
    unfold H_cyc G_tot
    have hm1 : Measurable (fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) :=
      measurable_kerW.mul (((hm_R false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))).add
        ((hm_H false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))
    rw [← lintegral_add_left (f := fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) hm1]
    refine setLIntegral_mono' measurableSet_Ici fun t _ => ?_
    rw [← mul_add]
    gcongr
    exact hLower_out false t (y - step t) (Or.inl rfl)
  -- Hence S_ren ≤ G_tot
  have hS_le_G : ∀ y, S_ren P f0 y ≤ G_tot f0 y := by
    have hpart : ∀ N y, (∑ k ∈ Finset.range N, ∫⁻ x, H_cyc f0 (y - x) ∂(P k)) ≤ G_tot f0 y := by
      intro N
      induction N with
      | zero => intro y; simp
      | succ N ih =>
        intro y
        rw [Finset.sum_range_succ', add_comm, hP0,
          lintegral_dirac' (f := fun x => H_cyc f0 (y - x)) _
            ((measurable_H_cyc hf0).comp (measurable_const_sub y)), sub_zero]
        have hstep : (∑ k ∈ Finset.range N, ∫⁻ x, H_cyc f0 (y - x) ∂(P (k + 1))) =
            ∫⁻ z, (∑ k ∈ Finset.range N, ∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k)) ∂muRen := by
          have hmH := measurable_H_cyc hf0
          have hs' : ∀ k, (∫⁻ x, H_cyc f0 (y - x) ∂(P (k + 1))) =
              ∫⁻ z, (∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k)) ∂muRen := by
            intro k
            have : IsProbabilityMeasure (P k) := isProbabilityMeasure_P P hP0 hPsucc k
            rw [hPsucc k, Measure.lintegral_conv (f := fun x => H_cyc f0 (y - x)) (hmH.comp (measurable_const_sub y))]
            have hmeas2 : Measurable (Function.uncurry fun x z : ℝ => H_cyc f0 (y - (x + z))) :=
              hmH.comp (measurable_const.sub (measurable_fst.add measurable_snd))
            rw [lintegral_lintegral_swap hmeas2.aemeasurable]
            refine lintegral_congr fun z => lintegral_congr fun x => ?_; congr 1; ring
          simp_rw [hs']
          rw [← lintegral_finsetSum (f := fun k z => ∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k)) _ (fun k _ => by
            have : IsProbabilityMeasure (P k) := isProbabilityMeasure_P P hP0 hPsucc k
            exact Measurable.lintegral_prod_right' (ν := P k)
              (f := fun p : ℝ × ℝ => H_cyc f0 ((y - p.1) - p.2))
              (hmH.comp ((measurable_const.sub measurable_fst).sub measurable_snd)))]
        rw [hstep]
        calc H_cyc f0 y + ∫⁻ z, (∑ k ∈ Finset.range N, ∫⁻ x, H_cyc f0 ((y - z) - x) ∂(P k)) ∂muRen
            ≤ H_cyc f0 y + ∫⁻ z, G_tot f0 (y - z) ∂muRen := by
              gcongr with z; exact ih (y - z)
          _ ≤ G_tot f0 y := hG_super y
    intro y
    unfold S_ren
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun N => hpart N y
  -- And G_tot ≤ S_ren from hF_le_B!
  have hG_le_S : ∀ y, G_tot f0 y ≤ S_ren P f0 y := by
    intro y
    have hA : F_total f0 true 2 y ≤ B true 2 y := hF_le_B true 2 y
    -- Actually directly integrate hF_le_B false t over Ici 2!
    unfold G_tot
    calc ∫⁻ t in Set.Ici (2 : ℝ), kerW t * F_total f0 false t (y - step t)
        ≤ ∫⁻ t in Set.Ici (2 : ℝ), kerW t * B false t (y - step t) :=
          setLIntegral_mono' measurableSet_Ici fun t _ => by gcongr; exact hF_le_B false t (y - step t)
      _ = H_cyc f0 y + ∫⁻ x, S_ren P f0 (y - x) ∂muRen := by
          have harg : ∀ t ∈ Set.Ici (2 : ℝ), kerW t * B false t (y - step t) =
              kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t)) +
              kerW t * ∫⁻ x, S_ren P f0 (y - step t - x) ∂(hitTotal false t) := by
            intro t _; simp only [B, Bool.false_eq_true, false_and, ↓reduceIte, mul_add]
          rw [setLIntegral_congr_fun measurableSet_Ici harg]
          have hm1 : Measurable (fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) :=
            measurable_kerW.mul (((hm_R false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))).add
              ((hm_H false).comp (measurable_id.prodMk (measurable_const.sub measurable_step))))
          rw [lintegral_add_left (f := fun t => kerW t * (R_tab f0 false t (y - step t) + H_hit f0 false t (y - step t))) hm1]
          rw [hMuRec (S_ren P f0) hmS y]
          rfl
      _ = S_ren P f0 y := (S_ren_eq P hP0 hPsucc hf0 y).symm
  have hGS : ∀ y, G_tot f0 y = S_ren P f0 y := fun y => le_antisymm (hG_le_S y) (hS_le_G y)
  refine ⟨hGS, fun i s y hout => ?_⟩
  apply le_antisymm
  · have h := hF_le_B i s y
    have hnotA : ¬ (i = true ∧ s ≤ 3) := by
      rintro ⟨rfl, hs3⟩; rcases hout with h | h <;> [simp at h; linarith]
    simpa [B, hnotA] using h
  · have h := hLower_out i s y hout
    simpa [hGS] using h

/-! ### Section 4B: Smooth Compactly-Supported Test Functions & Limit via `hRen` -/

structure SmoothF0 where
  g : Bool → ℝ → ℝ → ℝ
  hcont : ∀ i, Continuous (fun p : ℝ × ℝ => g i p.1 p.2)
  hnn : ∀ i s y, 0 ≤ g i s y
  y_lo : ℝ
  y_hi : ℝ
  S_hi : ℝ
  B0 : ℝ
  hB0 : 0 ≤ B0
  hylo_le : y_lo ≤ y_hi
  hS_hi : 4 ≤ S_hi
  hbound : ∀ i s y, g i s y ≤ B0
  hsupp_y : ∀ i s y, y ∉ Set.Icc y_lo y_hi → g i s y = 0
  hsupp_s : ∀ i s y, S_hi < s → g i s y = 0

noncomputable def SmoothF0.f (sf : SmoothF0) (i : Bool) (s y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (sf.g i s y)

noncomputable def SmoothF0.C0 (sf : SmoothF0) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * sf.B0 * (sf.S_hi / 3) ^ 3)

lemma SmoothF0.C0_ne_top (sf : SmoothF0) : sf.C0 ≠ ∞ := ENNReal.ofReal_ne_top

lemma SmoothF0.measurable_f (sf : SmoothF0) (i : Bool) :
    Measurable (Function.uncurry (sf.f i)) :=
  ENNReal.measurable_ofReal.comp (sf.hcont i).measurable

lemma SmoothF0.f_le_C0_lyapW (sf : SmoothF0) (i : Bool) (s y : ℝ)
    (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) :
    sf.f i s y ≤ sf.C0 * lyapW i s := by
  by_cases hS : sf.S_hi < s
  · unfold SmoothF0.f; rw [sf.hsupp_s i s y hS, ENNReal.ofReal_zero]; exact bot_le
  · push Not at hS
    have hB0 := sf.hB0
    have hShi := sf.hS_hi
    have h4 : (1 : ℝ) ≤ sf.S_hi / 3 := by linarith
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs
      unfold SmoothF0.f SmoothF0.C0 lyapW
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hs4 : s ≤ 4
      · simp only [hs4, ↓reduceIte, mul_one]
        apply ENNReal.ofReal_le_ofReal
        have h1 : (1 : ℝ) ≤ (sf.S_hi / 3) ^ 3 := one_le_pow₀ h4
        calc sf.g false s y ≤ sf.B0 := sf.hbound _ _ _
          _ ≤ 4 * sf.B0 * (sf.S_hi / 3) ^ 3 := by nlinarith
      · simp only [hs4, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hs0 : 0 < s := by linarith
        have hrat : 1 ≤ (sf.S_hi / 3) * (4 / s) := by
          rw [mul_div_assoc', div_mul_eq_mul_div, one_le_div (by positivity)]
          nlinarith
        have hpow : (1 : ℝ) ≤ (sf.S_hi / 3) ^ 3 * (4 / s) ^ 3 := by
          rw [← mul_pow]; exact one_le_pow₀ hrat
        calc sf.g false s y ≤ sf.B0 := sf.hbound _ _ _
          _ ≤ 4 * sf.B0 * (sf.S_hi / 3) ^ 3 * (4 / s) ^ 3 := by nlinarith
    · simp only [↓reduceIte] at hs
      unfold SmoothF0.f SmoothF0.C0 lyapW
      simp only [hs, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hs0 : 0 < s := by linarith
      have hrat : 1 ≤ (sf.S_hi / 3) * (3 / s) := by
        have : (sf.S_hi / 3) * (3 / s) = sf.S_hi / s := by field_simp
        rw [this, one_le_div hs0]; exact hS
      have hpow : (1 : ℝ) ≤ (sf.S_hi / 3) ^ 3 * (3 / s) ^ 3 := by
        rw [← mul_pow]; exact one_le_pow₀ hrat
      calc sf.g true s y ≤ sf.B0 := sf.hbound _ _ _
        _ ≤ 4 * sf.B0 * (sf.S_hi / 3) ^ 3 * (21 / 10 * (3 / s) ^ 3) := by nlinarith

lemma SmoothF0.Thit_le_C0_lyapW (sf : SmoothF0) (i : Bool) (s y : ℝ)
    (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) :
    Thit sf.f i s y ≤ sf.C0 * lyapW i s := by
  cases i
  · simp only [Bool.false_eq_true, ↓reduceIte] at hs
    unfold Thit
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hs4 : s ≤ 4
    · unfold SmoothF0.C0 lyapW
      simp only [Bool.false_eq_true, ↓reduceIte, hs4, mul_one]
      have hsub : Set.Icc (s - 1) 3 ⊆ Set.Icc (1 / 2 : ℝ) 3 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
      calc ∫⁻ t in Set.Icc (s - 1) 3, kerW t * sf.f true t (y - step t)
          ≤ ∫⁻ t in Set.Icc (s - 1) 3, kerW t * ENNReal.ofReal sf.B0 := by
            refine setLIntegral_mono' measurableSet_Icc fun t _ => ?_
            gcongr; exact ENNReal.ofReal_le_ofReal (sf.hbound _ _ _)
        _ ≤ ∫⁻ t in Set.Icc (1 / 2 : ℝ) 3, kerW t * ENNReal.ofReal sf.B0 := lintegral_mono_set hsub
        _ = (∫⁻ t in Set.Icc (1 / 2 : ℝ) 3, kerW t) * ENNReal.ofReal sf.B0 :=
            lintegral_mul_const _ measurable_kerW
        _ = ENNReal.ofReal ((Real.log 6 + 5 / 3) * sf.B0) := by
            rw [lintegral_kerW_Icc (by norm_num) (by norm_num)]
            have h6 : (3 : ℝ) / (1 / 2) = 6 := by norm_num
            rw [h6, ← ENNReal.ofReal_mul (by
              have : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num); linarith)]
            congr 1; ring
        _ ≤ ENNReal.ofReal (4 * sf.B0 * (sf.S_hi / 3) ^ 3) := by
            apply ENNReal.ofReal_le_ofReal
            have hlog6 : Real.log 6 ≤ 2 := by
              -- log 6 ≤ (6/e^2)? Simpler: 6 < 2.7^2 = 7.29 < exp(2)!
              rw [Real.log_le_iff_le_exp (by norm_num)]
              have he := Real.exp_one_gt_d9
              have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
              rw [h2]; nlinarith
            have hB0 := sf.hB0
            have hShi := sf.hS_hi
            have hpow : (1 : ℝ) ≤ (sf.S_hi / 3) ^ 3 := one_le_pow₀ (by linarith)
            nlinarith
    · have hemp : Set.Icc (s - 1) 3 = ∅ := Set.Icc_eq_empty (by linarith)
      rw [hemp, Measure.restrict_empty, lintegral_zero_measure]; exact bot_le
  · simp [Thit]

lemma SmoothF0.Ttab_iter_le (sf : SmoothF0) {g0 : Bool → ℝ → ℝ → ℝ≥0∞}
    (hg0 : ∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → g0 i s y ≤ sf.C0 * lyapW i s)
    (n : ℕ) (i : Bool) (s y : ℝ) (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) :
    (Ttab^[n] g0) i s y ≤ sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n * lyapW i s := by
  induction n generalizing i s y with
  | zero => simpa using hg0 i s y hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hc : sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n ≠ ∞ :=
      ENNReal.mul_ne_top sf.C0_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    calc Ttab (Ttab^[n] g0) i s y
        ≤ Ktab (fun b t => (sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n) * lyapW b t) i s := by
          unfold Ttab Ktab
          refine setLIntegral_mono' (measurableSet_tabDom i s) fun t ht => ?_
          gcongr
          apply ih (!i) t (y - step t)
          cases i
          · simp only [Bool.not_false, ↓reduceIte]
            simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht
            exact ht.1
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
            simp only [↓reduceIte] at hs; linarith
      _ = sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n * Ktab lyapW i s := Ktab_const_mul hc _ _ _
      _ ≤ sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n * (ENNReal.ofReal (19 / 20) * lyapW i s) := by
          gcongr
          cases i
          · -- Even for 3/2 ≤ s ≤ 2, tabDom false s = Ioi (max 3 (s - 1)) = Ioi 3 = tabDom false 2 and lyapW false s = 1 = lyapW false 2!
            by_cases hs2 : 2 ≤ s
            · exact Ktab_lyapW_le false s hs2
            · simp only [Bool.false_eq_true, ↓reduceIte] at hs
              have hEqK : Ktab lyapW false s = Ktab lyapW false 2 := by
                unfold Ktab tabDom
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
                rw [max_eq_left (by linarith), max_eq_left (by norm_num)]
              have hEqW : lyapW false s = lyapW false 2 := by
                unfold lyapW; simp [show s ≤ 4 by linarith, show (2 : ℝ) ≤ 4 by norm_num]
              rw [hEqK, hEqW]
              exact Ktab_lyapW_le false 2 (by norm_num)
          · exact Ktab_lyapW_le true s hs
      _ = sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (n + 1) * lyapW i s := by rw [pow_succ]; ring

lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.exp_one_gt_d9; linarith

lemma log_three_lt_two : Real.log 3 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]; nlinarith

lemma SmoothF0.Ttab_iter_eq_zero_of_lt (sf : SmoothF0) {g0 : Bool → ℝ → ℝ → ℝ≥0∞}
    (hlo : ∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → y < sf.y_lo → g0 i s y = 0)
    (n : ℕ) (i : Bool) (s y : ℝ) (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) (hy : y < sf.y_lo) :
    (Ttab^[n] g0) i s y = 0 := by
  induction n generalizing i s y with
  | zero => exact hlo i s y hs hy
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t) = 0
    have h0 : ∀ t ∈ tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t) = 0 := by
      intro t ht
      have hdom' : if !i then 3 < t else (3 / 2 : ℝ) ≤ t := by
        cases i
        · simp only [Bool.not_false, ↓reduceIte]
          simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht; exact ht.1
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
          simp only [↓reduceIte] at hs; linarith
      have ht0 : 0 < t := by
        cases i
        · simp only [Bool.not_false, ↓reduceIte] at hdom'; linarith
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdom'; linarith
      rw [ih (!i) t (y - step t) hdom' (by linarith [step_pos ht0]), mul_zero]
    rw [setLIntegral_congr_fun (measurableSet_tabDom i s) h0, lintegral_zero]

lemma SmoothF0.Ttab_iter_eq_zero_of_gt (sf : SmoothF0) {g0 : Bool → ℝ → ℝ → ℝ≥0∞} {c : ℝ}
    (hhi : ∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → sf.y_hi + c < y → g0 i s y = 0)
    (n : ℕ) (i : Bool) (s y : ℝ) (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s)
    (hy : sf.y_hi + c + (n : ℝ) < y) :
    (Ttab^[n] g0) i s y = 0 := by
  induction n generalizing i s y with
  | zero => exact hhi i s y hs (by simpa using hy)
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t) = 0
    have h0 : ∀ t ∈ tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t) = 0 := by
      intro t ht
      have hdom' : if !i then 3 < t else (3 / 2 : ℝ) ≤ t := by
        cases i
        · simp only [Bool.not_false, ↓reduceIte]
          simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht; exact ht.1
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
          simp only [↓reduceIte] at hs; linarith
      have ht1 : 1 ≤ t := by
        cases i
        · simp only [Bool.not_false, ↓reduceIte] at hdom'; linarith
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdom'; linarith
      have hst : step t ≤ 1 := (step_le_log_two ht1).trans log_two_lt_one.le
      rw [ih (!i) t (y - step t) hdom' (by push_cast at hy; linarith), mul_zero]
    rw [setLIntegral_congr_fun (measurableSet_tabDom i s) h0, lintegral_zero]

lemma SmoothF0.Thit_eq_zero_of_lt (sf : SmoothF0) (i : Bool) (s y : ℝ)
    (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) (hy : y < sf.y_lo) :
    Thit sf.f i s y = 0 := by
  cases i
  · unfold Thit; simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    have h0 : ∀ t ∈ Set.Icc (s - 1) 3, kerW t * sf.f true t (y - step t) = 0 := by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hnot : y - step t ∉ Set.Icc sf.y_lo sf.y_hi := fun h => by linarith [h.1, step_pos ht0]
      unfold SmoothF0.f; rw [sf.hsupp_y true t (y - step t) hnot, ENNReal.ofReal_zero, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Icc h0, lintegral_zero]
  · simp [Thit]

lemma SmoothF0.Thit_eq_zero_of_gt (sf : SmoothF0) (i : Bool) (s y : ℝ)
    (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) (hy : sf.y_hi + 2 < y) :
    Thit sf.f i s y = 0 := by
  cases i
  · unfold Thit; simp only [Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    have h0 : ∀ t ∈ Set.Icc (s - 1) 3, kerW t * sf.f true t (y - step t) = 0 := by
      intro t ht
      have ht12 : (1 / 2 : ℝ) ≤ t := by linarith [ht.1]
      have hst : step t ≤ 2 := by
        have h1 : 1 + 1 / t ≤ 3 := by
          have : 1 / t ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          linarith
        exact (Real.log_le_log (by positivity) h1).trans log_three_lt_two.le
      have hnot : y - step t ∉ Set.Icc sf.y_lo sf.y_hi := fun h => by linarith [h.2]
      unfold SmoothF0.f; rw [sf.hsupp_y true t (y - step t) hnot, ENNReal.ofReal_zero, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Icc h0, lintegral_zero]
  · simp [Thit]

lemma ennreal_tsum_shift (f : ℕ → ℝ≥0∞) (N : ℕ) (h0 : ∀ n < N, f n = 0) :
    (∑' n : ℕ, f n) = ∑' k : ℕ, f (k + N) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  apply le_antisymm
  · refine iSup_le fun m => ?_
    by_cases hm : m ≤ N
    · rw [Finset.sum_eq_zero (fun n hn => h0 n (lt_of_lt_of_le (Finset.mem_range.mp hn) hm))]; exact bot_le
    · push Not at hm
      have hsub : ∑ n ∈ Finset.range m, f n = ∑ k ∈ Finset.range (m - N), f (k + N) := by
        have hmk : m = N + (m - N) := by omega
        conv_lhs => rw [hmk]
        rw [Finset.sum_range_add,
          Finset.sum_eq_zero (fun n hn => h0 n (Finset.mem_range.mp hn)), zero_add]
        exact Finset.sum_congr rfl fun k _ => by rw [add_comm]
      rw [hsub]
      exact le_iSup (fun r => ∑ k ∈ Finset.range r, f (k + N)) (m - N)
  · refine iSup_le fun m => ?_
    have hsub : ∑ k ∈ Finset.range m, f (k + N) = ∑ n ∈ Finset.range (m + N), f n := by
      rw [show m + N = N + m by omega, Finset.sum_range_add,
        Finset.sum_eq_zero (fun n hn => h0 n (Finset.mem_range.mp hn)), zero_add]
      exact Finset.sum_congr rfl fun k _ => by rw [add_comm]
    rw [hsub]
    exact le_iSup (fun r => ∑ n ∈ Finset.range r, f n) (m + N)

/-- Exponential tail bound for `R_tab + H_hit` uniformly in `s`! -/
lemma SmoothF0.R_tab_add_H_hit_le (sf : SmoothF0) (i : Bool) (s y : ℝ)
    (hs : if i then 3 < s else (3 / 2 : ℝ) ≤ s) :
    R_tab sf.f i s y + H_hit sf.f i s y ≤
      ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 3)⌋₊) * lyapW i s := by
  set N := ⌊max 0 (y - sf.y_hi - 3)⌋₊
  have htail : ∀ (g0 : Bool → ℝ → ℝ → ℝ≥0∞),
      (∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → g0 i s y ≤ sf.C0 * lyapW i s) →
      (∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → sf.y_hi + 2 < y → g0 i s y = 0) →
      (∑' n : ℕ, (Ttab^[n] g0) i s y) ≤
        ENNReal.ofReal 20 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s := by
    intro g0 hg0 hhi
    have hsplit : (∑' n : ℕ, (Ttab^[n] g0) i s y) =
        ∑' k : ℕ, (Ttab^[k + N] g0) i s y := by
      refine ennreal_tsum_shift (fun n => (Ttab^[n] g0) i s y) N fun n hn => ?_
      apply sf.Ttab_iter_eq_zero_of_gt hhi n i s y hs
      have h1 : (n + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
      have hN : (N : ℝ) ≤ max 0 (y - sf.y_hi - 3) := Nat.floor_le (le_max_left _ _)
      have hpos : 0 < (N : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hmax : max 0 (y - sf.y_hi - 3) = y - sf.y_hi - 3 := by
        rcases le_total 0 (y - sf.y_hi - 3) with h | h
        · exact max_eq_right h
        · rw [max_eq_left h] at hN; linarith
      linarith
    rw [hsplit]
    calc ∑' k : ℕ, (Ttab^[k + N] g0) i s y
        ≤ ∑' k : ℕ, (sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s) * (ENNReal.ofReal (19 / 20)) ^ k := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          calc (Ttab^[k + N] g0) i s y
              ≤ sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (k + N) * lyapW i s :=
                sf.Ttab_iter_le hg0 (k + N) i s y hs
            _ = (sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s) * (ENNReal.ofReal (19 / 20)) ^ k := by
                rw [pow_add]; ring
      _ = (sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s) * ∑' k : ℕ, (ENNReal.ofReal (19 / 20)) ^ k :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal 20 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s := by
          rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
          have h1 : (1 : ℝ) - 19 / 20 = 1 / 20 := by norm_num
          rw [h1, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
          have h20 : ((1 / 20 : ℝ)⁻¹) = 20 := by norm_num
          rw [h20]; ring
  have h1 := htail sf.f sf.f_le_C0_lyapW (fun i s y _ hy => by
    unfold SmoothF0.f; rw [sf.hsupp_y i s y (fun h => by linarith [h.2]), ENNReal.ofReal_zero])
  have h2 := htail (Thit sf.f) sf.Thit_le_C0_lyapW sf.Thit_eq_zero_of_gt
  calc R_tab sf.f i s y + H_hit sf.f i s y
      ≤ ENNReal.ofReal 20 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s +
        ENNReal.ofReal 20 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s := add_le_add h1 h2
    _ = (ENNReal.ofReal 20 + ENNReal.ofReal 20) * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s := by ring
    _ = ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ N * lyapW i s := by
        rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num

lemma SmoothF0.H_cyc_eq_zero_of_lt (sf : SmoothF0) {y : ℝ} (hy : y < sf.y_lo) :
    H_cyc sf.f y = 0 := by
  unfold H_cyc
  have h0 : ∀ t ∈ Set.Ici (2 : ℝ),
      kerW t * (R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t)) = 0 := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.out]
    have ht32 : (3 / 2 : ℝ) ≤ t := by linarith [ht.out]
    have hy' : y - step t < sf.y_lo := by linarith [step_pos ht0]
    have hR : R_tab sf.f false t (y - step t) = 0 := by
      unfold R_tab; refine ENNReal.tsum_eq_zero.mpr fun n =>
        sf.Ttab_iter_eq_zero_of_lt (fun i s z _ hz => by
          unfold SmoothF0.f; rw [sf.hsupp_y i s z (fun h => by linarith [h.1]), ENNReal.ofReal_zero])
          n false t (y - step t) ht32 hy'
    have hH : H_hit sf.f false t (y - step t) = 0 := by
      unfold H_hit; refine ENNReal.tsum_eq_zero.mpr fun n =>
        sf.Ttab_iter_eq_zero_of_lt sf.Thit_eq_zero_of_lt n false t (y - step t) ht32 hy'
    rw [hR, hH, add_zero, mul_zero]
  rw [setLIntegral_congr_fun measurableSet_Ici h0, lintegral_zero]

lemma SmoothF0.H_cyc_le (sf : SmoothF0) (y : ℝ) :
    H_cyc sf.f y ≤
      ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 4)⌋₊) * pairNu0 lyapW := by
  unfold H_cyc pairNu0
  have hc : ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 4)⌋₊) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top sf.C0_ne_top)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  rw [← lintegral_const_mul' _ _ hc]
  refine setLIntegral_mono' measurableSet_Ici fun t ht => ?_
  have ht32 : (3 / 2 : ℝ) ≤ t := by linarith [ht.out]
  have hst : step t ≤ 1 := (step_le_log_two (by linarith [ht.out])).trans log_two_lt_one.le
  have hNle : ⌊max 0 (y - sf.y_hi - 4)⌋₊ ≤ ⌊max 0 ((y - step t) - sf.y_hi - 3)⌋₊ :=
    Nat.floor_mono (max_le_max_left 0 (by linarith))
  have hpow : (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 ((y - step t) - sf.y_hi - 3)⌋₊) ≤
      (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 4)⌋₊) :=
    pow_le_pow_of_le_one (bot_le) (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)) hNle
  calc kerW t * (R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t))
      ≤ kerW t * (ENNReal.ofReal 40 * sf.C0 *
          (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 ((y - step t) - sf.y_hi - 3)⌋₊) * lyapW false t) := by
        gcongr; exact sf.R_tab_add_H_hit_le false t (y - step t) ht32
    _ ≤ kerW t * (ENNReal.ofReal 40 * sf.C0 *
          (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 4)⌋₊) * lyapW false t) := by gcongr
    _ = ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y - sf.y_hi - 4)⌋₊) *
          (kerW t * lyapW false t) := by ring

lemma SmoothF0.H_cyc_ne_top (sf : SmoothF0) (y : ℝ) : H_cyc sf.f y ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt (sf.H_cyc_le y) ?_)
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top sf.C0_ne_top.lt_top)
      (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top)
    pairNu0_lyapW_lt_top

/-- Helper for proving continuity of `y ↦ (∫⁻ t in S, F y t).toReal` via dominated convergence. -/
lemma continuous_toReal_setLIntegral {S : Set ℝ} (hS : MeasurableSet S)
    {F : ℝ → ℝ → ℝ≥0∞} {bound : ℝ → ℝ≥0∞}
    (hb_meas : Measurable bound) (hb_int : ∫⁻ t in S, bound t < ∞)
    (hF_meas : ∀ y, Measurable (F y))
    (hF_le : ∀ y t, t ∈ S → F y t ≤ bound t)
    (hF_cont : ∀ t ∈ S, Continuous (fun y => (F y t).toReal)) :
    Continuous (fun y => (∫⁻ t in S, F y t).toReal) := by
  have hb_ae_ne_top : ∀ᵐ t ∂(volume.restrict S), bound t ≠ ∞ :=
    ae_lt_top hb_meas hb_int.ne |>.mono fun _ h => h.ne
  have hb_int_real : Integrable (fun t => (bound t).toReal) (volume.restrict S) :=
    integrable_toReal_of_lintegral_ne_top hb_meas.aemeasurable hb_int.ne
  have hEq : ∀ y, (∫⁻ t in S, F y t).toReal = ∫ t in S, (F y t).toReal := by
    intro y
    have hF_ae_ne_top : ∀ᵐ t ∂(volume.restrict S), F y t ≠ ∞ := by
      filter_upwards [ae_restrict_mem hS, hb_ae_ne_top] with t ht hbt
      exact ne_top_of_le_ne_top hbt (hF_le y t ht)
    have hF_int_real : Integrable (fun t => (F y t).toReal) (volume.restrict S) := by
      refine hb_int_real.mono' ((hF_meas y).ennreal_toReal.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hS, hb_ae_ne_top] with t ht hbt
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono hbt (hF_le y t ht)
    have hof : ∫⁻ t in S, F y t = ENNReal.ofReal (∫ t in S, (F y t).toReal) := by
      rw [ofReal_integral_eq_lintegral_ofReal hF_int_real (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
      refine lintegral_congr_ae ?_
      filter_upwards [hF_ae_ne_top] with t ht
      exact (ENNReal.ofReal_toReal ht).symm
    rw [hof, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
  simp_rw [hEq]
  refine MeasureTheory.continuous_of_dominated (bound := fun t => (bound t).toReal)
    (fun y => (hF_meas y).ennreal_toReal.aestronglyMeasurable)
    (fun y => ?_) hb_int_real ?_
  · filter_upwards [ae_restrict_mem hS, hb_ae_ne_top] with t ht hbt
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono hbt (hF_le y t ht)
  · filter_upwards [ae_restrict_mem hS] with t ht using hF_cont t ht

/-- Continuity of `y ↦ (H_cyc sf.f y).toReal`. -/
lemma SmoothF0.continuous_H_cyc_toReal (sf : SmoothF0) :
    Continuous (fun y : ℝ => (H_cyc sf.f y).toReal) := by
  have htab_cont : ∀ (g0 : Bool → ℝ → ℝ → ℝ≥0∞),
      (∀ i, Measurable (Function.uncurry (g0 i))) →
      (∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → g0 i s y ≤ sf.C0 * lyapW i s) →
      (∀ i s, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → Continuous (fun y => (g0 i s y).toReal)) →
      ∀ n i s, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) →
        Continuous (fun y => ((Ttab^[n] g0) i s y).toReal) := by
    intro g0 hg0_m hg0_le hg0_c n
    induction n with
    | zero => exact hg0_c
    | succ n ih =>
      intro i s hs
      have hEq : (fun y => ((Ttab^[n + 1] g0) i s y).toReal) =
          fun y => (∫⁻ t in tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t)).toReal := by
        ext y; rw [Function.iterate_succ_apply']; rfl
      rw [hEq]
      have hm_n : ∀ k b, Measurable (Function.uncurry ((Ttab^[k] g0) b)) := by
        intro k; induction k with
        | zero => exact hg0_m
        | succ k ihk => intro b; rw [Function.iterate_succ_apply']; exact measurable_Ttab ihk b
      have hc_ne : sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n ≠ ∞ :=
        ENNReal.mul_ne_top sf.C0_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      have hb_int : ∫⁻ t in tabDom i s, kerW t * (sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n * lyapW (!i) t) < ∞ := by
        have h1 : (∫⁻ t in tabDom i s, kerW t * (sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n * lyapW (!i) t)) =
            sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n * Ktab lyapW i s := by
          exact Ktab_const_mul hc_ne lyapW i s
        rw [h1]
        have hW_ne : lyapW i s ≠ ∞ := by
          cases i <;> unfold lyapW <;> split_ifs <;> simp
        refine ENNReal.mul_lt_top hc_ne.lt_top ?_
        cases i
        · by_cases hs2 : 2 ≤ s
          · exact lt_of_le_of_lt (Ktab_lyapW_le false s hs2) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW_ne.lt_top)
          · simp only [Bool.false_eq_true, ↓reduceIte] at hs
            have hEqK : Ktab lyapW false s = Ktab lyapW false 2 := by
              unfold Ktab tabDom; simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
              rw [max_eq_left (by linarith), max_eq_left (by norm_num)]
            rw [hEqK]
            exact lt_of_le_of_lt (Ktab_lyapW_le false 2 (by norm_num))
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by unfold lyapW; norm_num))
        · exact lt_of_le_of_lt (Ktab_lyapW_le true s hs) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hW_ne.lt_top)
      refine continuous_toReal_setLIntegral (measurableSet_tabDom i s)
        (measurable_kerW.mul (measurable_const.mul (measurable_lyapW (!i)))) hb_int
        (fun y => measurable_kerW.mul ((hm_n n (!i)).comp
          (measurable_id.prodMk (measurable_const.sub measurable_step))))
        (fun y t ht => mul_le_mul' le_rfl (by
          apply sf.Ttab_iter_le hg0_le n (!i) t (y - step t)
          cases i
          · simp only [Bool.not_false, ↓reduceIte]
            simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht; exact ht.1
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
            simp only [↓reduceIte] at hs; linarith))
        (fun t ht => by
          have hdom' : if !i then 3 < t else (3 / 2 : ℝ) ≤ t := by
            cases i
            · simp only [Bool.not_false, ↓reduceIte]
              simp only [tabDom, Bool.false_eq_true, ↓reduceIte, Set.mem_Ioi, max_lt_iff] at ht; exact ht.1
            · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              simp only [tabDom, ↓reduceIte, Set.mem_Ici] at ht
              simp only [↓reduceIte] at hs; linarith
          have hmul : (fun y => (kerW t * (Ttab^[n] g0) (!i) t (y - step t)).toReal) =
              fun y => (kerW t).toReal * ((Ttab^[n] g0) (!i) t (y - step t)).toReal := by
            ext y; exact ENNReal.toReal_mul
          rw [hmul]
          exact continuous_const.mul ((ih (!i) t hdom').comp (continuous_id.sub continuous_const)))
  -- Continuity of Thit sf.f
  have hThit_cont : ∀ i s, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) →
      Continuous (fun y => (Thit sf.f i s y).toReal) := by
    intro i s hs
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs
      have hEq : (fun y => (Thit sf.f false s y).toReal) =
          fun y => (∫⁻ t in Set.Icc (s - 1) 3, kerW t * sf.f true t (y - step t)).toReal := rfl
      rw [hEq]
      have hb_int : ∫⁻ t in Set.Icc (s - 1) 3, kerW t * ENNReal.ofReal sf.B0 < ∞ := by
        rw [lintegral_mul_const _ measurable_kerW]
        refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
        have hsub : Set.Icc (s - 1) 3 ⊆ Set.Icc (1 / 2 : ℝ) 3 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
        refine lt_of_le_of_lt (lintegral_mono_set hsub) ?_
        rw [lintegral_kerW_Icc (by norm_num) (by norm_num)]; exact ENNReal.ofReal_lt_top
      refine continuous_toReal_setLIntegral measurableSet_Icc
        (measurable_kerW.mul measurable_const) hb_int
        (fun y => measurable_kerW.mul ((sf.measurable_f true).comp
          (measurable_id.prodMk (measurable_const.sub measurable_step))))
        (fun y t _ => mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (sf.hbound _ _ _)))
        (fun t _ => by
          have hmul : (fun y => (kerW t * sf.f true t (y - step t)).toReal) =
              fun y => (kerW t).toReal * sf.g true t (y - step t) := by
            ext y; rw [ENNReal.toReal_mul]; unfold SmoothF0.f; rw [ENNReal.toReal_ofReal (sf.hnn _ _ _)]
          rw [hmul]
          exact continuous_const.mul ((sf.hcont true).comp
            (continuous_const.prodMk (continuous_id.sub continuous_const))))
    · simp [Thit]; exact continuous_const
  -- Continuity of R_tab + H_hit via Weierstrass M-test (`continuous_tsum`)!
  have hsum_cont : ∀ (g0 : Bool → ℝ → ℝ → ℝ≥0∞),
      (∀ i, Measurable (Function.uncurry (g0 i))) →
      (∀ i s y, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → g0 i s y ≤ sf.C0 * lyapW i s) →
      (∀ i s, (if i then 3 < s else (3 / 2 : ℝ) ≤ s) → Continuous (fun y => (g0 i s y).toReal)) →
      ∀ s, (2 : ℝ) ≤ s → Continuous (fun y => (∑' n : ℕ, (Ttab^[n] g0) false s y).toReal) := by
    intro g0 hg0_m hg0_le hg0_c s hs
    have hs32 : (3 / 2 : ℝ) ≤ s := by linarith
    have hW_ne : lyapW false s ≠ ∞ := by unfold lyapW; split_ifs <;> simp
    have htoReal : ∀ y, (∑' n : ℕ, (Ttab^[n] g0) false s y).toReal =
        ∑' n : ℕ, ((Ttab^[n] g0) false s y).toReal := by
      intro y
      refine ENNReal.tsum_toReal_eq fun n => ?_
      refine ne_of_lt (lt_of_le_of_lt (sf.Ttab_iter_le hg0_le n false s y hs32) ?_)
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top sf.C0_ne_top.lt_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top) hW_ne.lt_top
    simp_rw [htoReal]
    refine continuous_tsum (u := fun n => (sf.C0.toReal * (lyapW false s).toReal) * (19 / 20 : ℝ) ^ n)
      (fun n => htab_cont g0 hg0_m hg0_le hg0_c n false s hs32)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      (fun n y => ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    have hfin : sf.C0 * (ENNReal.ofReal (19 / 20)) ^ n * lyapW false s ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top sf.C0_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hW_ne
    have hle := ENNReal.toReal_mono hfin (sf.Ttab_iter_le hg0_le n false s y hs32)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)] at hle
    linarith
  have hR_cont : ∀ t ∈ Set.Ici (2 : ℝ), Continuous (fun y => (R_tab sf.f false t y).toReal) :=
    fun t ht => hsum_cont sf.f sf.measurable_f sf.f_le_C0_lyapW (fun i s _ => by
      have : (fun y => (sf.f i s y).toReal) = fun y => sf.g i s y := by
        ext y; exact ENNReal.toReal_ofReal (sf.hnn _ _ _)
      rw [this]
      exact (sf.hcont i).comp (continuous_const.prodMk continuous_id)) t ht
  have hH_cont : ∀ t ∈ Set.Ici (2 : ℝ), Continuous (fun y => (H_hit sf.f false t y).toReal) :=
    fun t ht => hsum_cont (Thit sf.f) (measurable_Thit sf.measurable_f) sf.Thit_le_C0_lyapW hThit_cont t ht
  -- Finally integrate over t ∈ Ici 2!
  unfold H_cyc
  have hb_int : ∫⁻ t in Set.Ici (2 : ℝ), kerW t * (ENNReal.ofReal 40 * sf.C0 * lyapW false t) < ∞ := by
    have hc : ENNReal.ofReal 40 * sf.C0 ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top sf.C0_ne_top
    have h1 : (∫⁻ t in Set.Ici (2 : ℝ), kerW t * (ENNReal.ofReal 40 * sf.C0 * lyapW false t)) =
        ENNReal.ofReal 40 * sf.C0 * pairNu0 lyapW := by
      unfold pairNu0
      rw [← lintegral_const_mul' _ _ hc]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => by ring
    rw [h1]
    exact ENNReal.mul_lt_top hc.lt_top pairNu0_lyapW_lt_top
  have hm_tab : ∀ n i, Measurable (Function.uncurry ((Ttab^[n] sf.f) i)) := by
    intro n; induction n with
    | zero => exact sf.measurable_f
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ttab ih i
  have hm_hit : ∀ n i, Measurable (Function.uncurry ((Ttab^[n] (Thit sf.f)) i)) := by
    intro n; induction n with
    | zero => exact measurable_Thit sf.measurable_f
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ttab ih i
  have hm_R : Measurable (Function.uncurry (R_tab sf.f false)) := Measurable.tsum fun n => hm_tab n false
  have hm_H : Measurable (Function.uncurry (H_hit sf.f false)) := Measurable.tsum fun n => hm_hit n false
  refine continuous_toReal_setLIntegral measurableSet_Ici
    (measurable_kerW.mul (measurable_const.mul (measurable_lyapW false))) hb_int
    (fun y => measurable_kerW.mul (((hm_R.comp (measurable_id.prodMk (measurable_const.sub measurable_step))).add
      (hm_H.comp (measurable_id.prodMk (measurable_const.sub measurable_step))))))
    (fun y t ht => mul_le_mul' le_rfl (by
      have ht32 : (3 / 2 : ℝ) ≤ t := by linarith [ht.out]
      have h1 := sf.R_tab_add_H_hit_le false t (y - step t) ht32
      have hpow : (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y - step t - sf.y_hi - 3)⌋₊) ≤ 1 :=
        pow_le_one₀ bot_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
      calc R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t)
          ≤ ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y - step t - sf.y_hi - 3)⌋₊) * lyapW false t := h1
        _ ≤ ENNReal.ofReal 40 * sf.C0 * 1 * lyapW false t := by gcongr
        _ = ENNReal.ofReal 40 * sf.C0 * lyapW false t := by rw [mul_one]))
    (fun t ht => by
      have ht32 : (3 / 2 : ℝ) ≤ t := by linarith [ht.out]
      have hW_ne : lyapW false t ≠ ∞ := by unfold lyapW; split_ifs <;> simp
      have hfinR : ∀ z, R_tab sf.f false t z ≠ ∞ := fun z => ne_of_lt (lt_of_le_of_lt
        (le_trans le_self_add (sf.R_tab_add_H_hit_le false t z ht32))
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top sf.C0_ne_top.lt_top)
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top) hW_ne.lt_top))
      have hfinH : ∀ z, H_hit sf.f false t z ≠ ∞ := fun z => ne_of_lt (lt_of_le_of_lt
        (le_trans le_add_self (sf.R_tab_add_H_hit_le false t z ht32))
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top sf.C0_ne_top.lt_top)
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top) hW_ne.lt_top))
      have hEq : (fun y => (kerW t * (R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t))).toReal) =
          fun y => (kerW t).toReal * ((R_tab sf.f false t (y - step t)).toReal + (H_hit sf.f false t (y - step t)).toReal) := by
        ext y; rw [ENNReal.toReal_mul, ENNReal.toReal_add (hfinR _) (hfinH _)]
      rw [hEq]
      exact continuous_const.mul
        (((hR_cont t ht).comp (continuous_id.sub continuous_const)).add
         ((hH_cont t ht).comp (continuous_id.sub continuous_const))))

/-- Direct Riemann Integrability (`∑' k : ℤ, ⨆ x ∈ [k, k+1], ‖(H_cyc sf.f x).toReal‖ₑ ≠ ∞`). -/
lemma SmoothF0.H_cyc_dri (sf : SmoothF0) :
    (∑' k : ℤ, ⨆ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖(H_cyc sf.f x).toReal‖ₑ) ≠ ∞ := by
  let M_const : ℝ≥0∞ := ENNReal.ofReal 40 * sf.C0 * pairNu0 lyapW
  have hM_lt : M_const < ∞ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top sf.C0_ne_top.lt_top) pairNu0_lyapW_lt_top
  let k0 : ℤ := ⌊sf.y_lo⌋ - 2
  let k1 : ℤ := ⌈sf.y_hi + 4⌉
  have hterm : ∀ k : ℤ,
      (⨆ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖(H_cyc sf.f x).toReal‖ₑ) ≤
        if k < k0 then 0
        else if k ≤ k1 then M_const
        else M_const * (ENNReal.ofReal (19 / 20)) ^ (k - k1).toNat := by
    intro k
    refine iSup_le fun x => iSup_le fun hx => ?_
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (sf.H_cyc_ne_top x)]
    split_ifs with hlt hle
    · have hx_lt : x < sf.y_lo := by
        have h1 : (k : ℝ) + 1 ≤ (⌊sf.y_lo⌋ : ℝ) - 1 := by
          exact_mod_cast (show k + 1 ≤ ⌊sf.y_lo⌋ - 1 by omega)
        have h2 : (⌊sf.y_lo⌋ : ℝ) ≤ sf.y_lo := Int.floor_le sf.y_lo
        linarith [hx.2]
      rw [sf.H_cyc_eq_zero_of_lt hx_lt]
    · calc H_cyc sf.f x
          ≤ ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (x - sf.y_hi - 4)⌋₊) * pairNu0 lyapW :=
            sf.H_cyc_le x
        _ ≤ ENNReal.ofReal 40 * sf.C0 * 1 * pairNu0 lyapW := by
            gcongr
            exact pow_le_one₀ bot_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
        _ = M_const := by simp [M_const]
    · push Not at hle
      have hN : (k - k1).toNat ≤ ⌊max 0 (x - sf.y_hi - 4)⌋₊ := by
        rw [Nat.le_floor_iff (le_max_left _ _)]
        refine le_trans ?_ (le_max_right 0 _)
        have hk1 : sf.y_hi + 4 ≤ (k1 : ℝ) := Int.le_ceil _
        have hdiff : ((k - k1).toNat : ℝ) = (k : ℝ) - (k1 : ℝ) := by
          have hnn : (0 : ℤ) ≤ k - k1 := by omega
          have := Int.toNat_of_nonneg hnn
          exact_mod_cast (by omega : ((k - k1).toNat : ℤ) = k - k1)
        linarith [hx.1]
      have h19 : ENNReal.ofReal (19 / 20) ≤ 1 := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      calc H_cyc sf.f x
          ≤ ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (x - sf.y_hi - 4)⌋₊) * pairNu0 lyapW :=
            sf.H_cyc_le x
        _ ≤ ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (k - k1).toNat * pairNu0 lyapW :=
            mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_of_le_one bot_le h19 hN)) le_rfl
        _ = M_const * (ENNReal.ofReal (19 / 20)) ^ (k - k1).toNat := by simp only [M_const]; ring
  refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_)
  let Fset : Finset ℤ := Finset.Icc k0 k1
  have hsplit : (∑' k : ℤ, if k < k0 then (0 : ℝ≥0∞) else if k ≤ k1 then M_const
      else M_const * (ENNReal.ofReal (19 / 20)) ^ (k - k1).toNat) ≤
      (∑' k : ℤ, if k ∈ Fset then M_const else 0) +
      (∑' k : ℤ, if k1 < k then M_const * (ENNReal.ofReal (19 / 20)) ^ (k - k1).toNat else 0) := by
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun k => ?_
    by_cases h1 : k < k0
    · simp [h1]
    · by_cases h2 : k ≤ k1
      · have hmem : k ∈ Fset := Finset.mem_Icc.mpr ⟨not_lt.mp h1, h2⟩
        simp [h1, h2, hmem, not_lt.mpr h2]
      · have hgt : k1 < k := lt_of_not_ge h2
        have hnot : k ∉ Fset := fun hm => h2 (Finset.mem_Icc.mp hm).2
        simp [h1, h2, hgt, hnot]
  refine lt_of_le_of_lt hsplit (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
  · rw [tsum_eq_sum (s := Fset) (fun k hk => by simp [hk])]
    exact ENNReal.sum_lt_top.mpr fun k hk => by simp [hk, hM_lt]
  · let e : ℕ ↪ ℤ := ⟨fun n => k1 + 1 + (n : ℤ), fun a b hab => by dsimp only at hab; omega⟩
    have hle_nat : (∑' k : ℤ, if k1 < k then M_const * (ENNReal.ofReal (19 / 20)) ^ (k - k1).toNat else 0) ≤
        ∑' n : ℕ, M_const * (ENNReal.ofReal (19 / 20)) ^ (n + 1) := by
      have heq : (∑' n : ℕ, M_const * (ENNReal.ofReal (19 / 20)) ^ (n + 1)) =
          ∑' k : ℤ, if k1 < k then M_const * (ENNReal.ofReal (19 / 20)) ^ (k - k1).toNat else 0 := by
        symm
        refine tsum_eq_tsum_of_ne_zero_bij (fun ⟨n, _⟩ => e n) ?_ ?_ ?_
        · rintro ⟨a, _⟩ ⟨b, _⟩ hab; ext; exact e.injective hab
        · intro k hk
          simp only [Function.mem_support, ne_eq] at hk
          have hgt : k1 < k := by by_contra h; simp [h] at hk
          refine ⟨⟨(k - k1 - 1).toNat, ?_⟩, ?_⟩
          · simp only [Function.mem_support, ne_eq]
            have hEqk : (k - k1 - 1).toNat + 1 = (k - k1).toNat := by omega
            rw [if_pos hgt] at hk
            rwa [hEqk]
          · change k1 + 1 + ((k - k1 - 1).toNat : ℤ) = k; omega
        · rintro ⟨n, _⟩
          have hgt : k1 < e n := by change k1 < k1 + 1 + (n : ℤ); omega
          have hsub : (e n - k1).toNat = n + 1 := by change (k1 + 1 + (n : ℤ) - k1).toNat = n + 1; omega
          simp [hgt, hsub]
      rw [heq]
    refine lt_of_le_of_lt hle_nat ?_
    rw [ENNReal.tsum_mul_left]
    refine ENNReal.mul_lt_top hM_lt ?_
    calc ∑' n : ℕ, (ENNReal.ofReal (19 / 20)) ^ (n + 1)
        ≤ ∑' n : ℕ, (ENNReal.ofReal (19 / 20)) ^ n :=
          ENNReal.tsum_le_tsum fun n => pow_le_pow_of_le_one bot_le
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)) (Nat.le_succ n)
      _ < ∞ := by
          rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]
          have h1 : (1 : ℝ) - 19 / 20 = 1 / 20 := by norm_num
          rw [h1, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
          exact ENNReal.ofReal_lt_top

/-- Exact `lintegral` of `H_cyc sf.f` over `ℝ`: equals `(3 / 4) * pairPsi (fun i s => ∫⁻ y, sf.f i s y)`. -/
lemma SmoothF0.lintegral_H_cyc (sf : SmoothF0) :
    (∫⁻ y, H_cyc sf.f y) = ENNReal.ofReal (3 / 4) * pairPsi (fun i s => ∫⁻ y, sf.f i s y) := by
  have hm_tab : ∀ n i, Measurable (Function.uncurry ((Ttab^[n] sf.f) i)) := by
    intro n; induction n with
    | zero => exact sf.measurable_f
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ttab ih i
  have hm_hit : ∀ n i, Measurable (Function.uncurry ((Ttab^[n] (Thit sf.f)) i)) := by
    intro n; induction n with
    | zero => exact measurable_Thit sf.measurable_f
    | succ n ih => intro i; rw [Function.iterate_succ_apply']; exact measurable_Ttab ih i
  -- Step 1: ∫⁻ y, (Ttab^[n] g0) i s y = (Ktab^[n] (fun b t => ∫⁻ y, g0 b t y)) i s
  have hTtab_int : ∀ (g0 : Bool → ℝ → ℝ → ℝ≥0∞), (∀ i, Measurable (Function.uncurry (g0 i))) →
      ∀ n i s, (∫⁻ y, (Ttab^[n] g0) i s y) = (Ktab^[n] (fun b t => ∫⁻ y, g0 b t y)) i s := by
    intro g0 hg0 n
    have hm_n : ∀ k b, Measurable (Function.uncurry ((Ttab^[k] g0) b)) := by
      intro k; induction k with
      | zero => exact hg0
      | succ k ihk => intro b; rw [Function.iterate_succ_apply']; exact measurable_Ttab ihk b
    induction n with
    | zero => intro i s; rfl
    | succ n ih =>
      intro i s
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change (∫⁻ y, ∫⁻ t in tabDom i s, kerW t * (Ttab^[n] g0) (!i) t (y - step t)) =
        ∫⁻ t in tabDom i s, kerW t * (Ktab^[n] (fun b t => ∫⁻ y, g0 b t y)) (!i) t
      have hmeas2 : Measurable (Function.uncurry fun y t : ℝ => kerW t * (Ttab^[n] g0) (!i) t (y - step t)) :=
        (measurable_kerW.comp measurable_snd).mul
          ((hm_n n (!i)).comp (measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd))))
      rw [lintegral_lintegral_swap hmeas2.aemeasurable]
      refine setLIntegral_congr_fun (measurableSet_tabDom i s) fun t _ => ?_
      rw [lintegral_const_mul' _ _ (kerW_ne_top t), lintegral_sub_right_eq_self (f := (Ttab^[n] g0) (!i) t) (step t), ih]
  -- Step 2: ∫⁻ y, Thit sf.f i s y = Khit (fun b t => ∫⁻ y, sf.f b t y) i s
  have hThit_int : ∀ i s, (∫⁻ y, Thit sf.f i s y) = Khit (fun b t => ∫⁻ y, sf.f b t y) i s := by
    intro i s
    cases i
    · unfold Thit Khit; simp only [Bool.false_eq_true, ↓reduceIte]
      have hmeas2 : Measurable (Function.uncurry fun y t : ℝ => kerW t * sf.f true t (y - step t)) :=
        (measurable_kerW.comp measurable_snd).mul
          ((sf.measurable_f true).comp (measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd))))
      rw [lintegral_lintegral_swap hmeas2.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      rw [lintegral_const_mul' _ _ (kerW_ne_top t), lintegral_sub_right_eq_self (f := sf.f true t) (step t)]
    · simp [Thit, Khit]
  -- Step 3: Swap ∫⁻ y and H_cyc
  have hm_R : Measurable (Function.uncurry (R_tab sf.f false)) := Measurable.tsum fun n => hm_tab n false
  have hm_H : Measurable (Function.uncurry (H_hit sf.f false)) := Measurable.tsum fun n => hm_hit n false
  have hmeas_cyc : Measurable (Function.uncurry fun y t : ℝ =>
      kerW t * (R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t))) :=
    (measurable_kerW.comp measurable_snd).mul
      (((hm_R.comp (measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd)))).add
        (hm_H.comp (measurable_snd.prodMk (measurable_fst.sub (measurable_step.comp measurable_snd))))))
  unfold H_cyc
  rw [lintegral_lintegral_swap hmeas_cyc.aemeasurable]
  have hslice : ∀ t ∈ Set.Ici (2 : ℝ),
      (∫⁻ y, kerW t * (R_tab sf.f false t (y - step t) + H_hit sf.f false t (y - step t))) =
        kerW t * (∑' n, (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t) +
        kerW t * (∑' n, (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t) := by
    intro t _
    rw [lintegral_const_mul' _ _ (kerW_ne_top t)]
    rw [lintegral_add_left (f := fun y => R_tab sf.f false t (y - step t))
      (hm_R.comp (measurable_const.prodMk (measurable_id.sub measurable_const)))]
    rw [lintegral_sub_right_eq_self (f := R_tab sf.f false t) (step t),
      lintegral_sub_right_eq_self (f := H_hit sf.f false t) (step t), mul_add]
    congr 2
    · unfold R_tab
      rw [lintegral_tsum (f := fun n y => (Ttab^[n] sf.f) false t y)
        (fun n => ((hm_tab n false).comp (measurable_const.prodMk measurable_id)).aemeasurable)]
      exact tsum_congr fun n => hTtab_int sf.f sf.measurable_f n false t
    · unfold H_hit
      rw [lintegral_tsum (f := fun n y => (Ttab^[n] (Thit sf.f)) false t y)
        (fun n => ((hm_hit n false).comp (measurable_const.prodMk measurable_id)).aemeasurable)]
      refine tsum_congr fun n => ?_
      rw [hTtab_int (Thit sf.f) (measurable_Thit sf.measurable_f) n false t]
      have hfn : (fun b s => ∫⁻ y, Thit sf.f b s y) = Khit (fun b s => ∫⁻ y, sf.f b s y) := by
        ext b s; exact hThit_int b s
      rw [hfn]
  rw [setLIntegral_congr_fun measurableSet_Ici hslice]
  have hm_int_f : ∀ i, Measurable (fun s => ∫⁻ y, sf.f i s y) := fun i =>
    Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ)) (sf.measurable_f i)
  have hm_Khit_f : ∀ i, Measurable (Khit (fun b s => ∫⁻ y, sf.f b s y) i) := fun i => by
    have : Khit (fun b s => ∫⁻ y, sf.f b s y) i = fun s => ∫⁻ y, Thit sf.f i s y := by
      ext s; exact (hThit_int i s).symm
    rw [this]
    exact Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ)) (measurable_Thit sf.measurable_f i)
  have hmi1 : ∀ n b, Measurable ((Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) b) := by
    intro n; induction n with
    | zero => exact hm_int_f
    | succ n ih => intro b; rw [Function.iterate_succ_apply']; exact measurable_Ktab ih b
  have hmi2 : ∀ n b, Measurable ((Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) b) := by
    intro n; induction n with
    | zero => exact hm_Khit_f
    | succ n ih => intro b; rw [Function.iterate_succ_apply']; exact measurable_Ktab ih b
  rw [lintegral_add_left (f := fun t => kerW t * ∑' n, (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t)
    (measurable_kerW.mul (Measurable.tsum fun n => hmi1 n false))]
  have hdom_f : ∀ i s, (if i then 3 < s else 2 ≤ s) →
      (∫⁻ y, sf.f i s y) ≤ (ENNReal.ofReal (sf.y_hi - sf.y_lo) * sf.C0) * lyapW i s := by
    intro i s hs
    have hhs : if i then 3 < s else (3 / 2 : ℝ) ≤ s := by
      cases i
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢; linarith
      · exact hs
    calc ∫⁻ y, sf.f i s y
        = ∫⁻ y in Set.Icc sf.y_lo sf.y_hi, sf.f i s y := by
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ Set.Icc sf.y_lo sf.y_hi
          · rw [Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy]; unfold SmoothF0.f; rw [sf.hsupp_y i s y hy, ENNReal.ofReal_zero]
      _ ≤ ∫⁻ _ in Set.Icc sf.y_lo sf.y_hi, sf.C0 * lyapW i s :=
          setLIntegral_mono' measurableSet_Icc fun y _ => sf.f_le_C0_lyapW i s y hhs
      _ = (ENNReal.ofReal (sf.y_hi - sf.y_lo) * sf.C0) * lyapW i s := by
          rw [setLIntegral_const, Real.volume_Icc]; ring
  have hdom_hit : ∀ i s, (if i then 3 < s else 2 ≤ s) →
      Khit (fun b s => ∫⁻ y, sf.f b s y) i s ≤
        (ENNReal.ofReal (sf.y_hi - sf.y_lo + 2) * sf.C0) * lyapW i s := by
    intro i s hs
    have hhs : if i then 3 < s else (3 / 2 : ℝ) ≤ s := by
      cases i
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢; linarith
      · exact hs
    rw [← hThit_int i s]
    calc ∫⁻ y, Thit sf.f i s y
        = ∫⁻ y in Set.Icc sf.y_lo (sf.y_hi + 2), Thit sf.f i s y := by
          rw [← lintegral_indicator measurableSet_Icc]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ Set.Icc sf.y_lo (sf.y_hi + 2)
          · rw [Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy]
            simp only [Set.mem_Icc, not_and_or, not_le] at hy
            rcases hy with h | h
            · exact sf.Thit_eq_zero_of_lt i s y hhs h
            · exact sf.Thit_eq_zero_of_gt i s y hhs h
      _ ≤ ∫⁻ _ in Set.Icc sf.y_lo (sf.y_hi + 2), sf.C0 * lyapW i s :=
          setLIntegral_mono' measurableSet_Icc fun y _ => sf.Thit_le_C0_lyapW i s y hhs
      _ = (ENNReal.ofReal (sf.y_hi - sf.y_lo + 2) * sf.C0) * lyapW i s := by
          rw [setLIntegral_const, Real.volume_Icc]
          have hsub : sf.y_hi + 2 - sf.y_lo = sf.y_hi - sf.y_lo + 2 := by ring
          rw [hsub]; ring
  have h1 : (∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∑' n, (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t) =
      ENNReal.ofReal (3 / 4) * pairPsiOut (fun i s => ∫⁻ y, sf.f i s y) := by
    have hswap : (∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∑' n, (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t) =
        ∑' n, pairNu0 (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) := by
      have hmul : ∀ t, kerW t * ∑' n, (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t =
          ∑' n, kerW t * (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t := fun t =>
        ENNReal.tsum_mul_left.symm
      simp_rw [hmul]
      exact lintegral_tsum (f := fun n t => kerW t * (Ktab^[n] (fun b s => ∫⁻ y, sf.f b s y)) false t)
        (fun n => (measurable_kerW.mul (hmi1 n false)).aemeasurable)
    rw [hswap]
    exact tsum_pairNu0_Ktab hm_int_f (ENNReal.mul_ne_top ENNReal.ofReal_ne_top sf.C0_ne_top) hdom_f
  have h2 : (∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∑' n, (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t) =
      ENNReal.ofReal (3 / 4) * pairPsiIn (fun i s => ∫⁻ y, sf.f i s y) := by
    have hswap : (∫⁻ t in Set.Ici (2 : ℝ), kerW t * ∑' n, (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t) =
        ∑' n, pairNu0 (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) := by
      have hmul : ∀ t, kerW t * ∑' n, (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t =
          ∑' n, kerW t * (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t := fun t =>
        ENNReal.tsum_mul_left.symm
      simp_rw [hmul]
      exact lintegral_tsum (f := fun n t => kerW t * (Ktab^[n] (Khit (fun b s => ∫⁻ y, sf.f b s y))) false t)
        (fun n => (measurable_kerW.mul (hmi2 n false)).aemeasurable)
    rw [hswap, tsum_pairNu0_Ktab hm_Khit_f (ENNReal.mul_ne_top ENNReal.ofReal_ne_top sf.C0_ne_top) hdom_hit,
      pairPsiOut_Khit (hm_int_f true)]
  rw [h1, h2, ← mul_add, ← pairPsi_eq_add]

/-- For `s ≤ 4` and `n ≥ 1`, `hitMeas (n + 1) false s = hitMeas (n + 1) false 2` identically! -/
lemma hitMeas_succ_false_eq_two (n : ℕ) {s : ℝ} (hs : s ≤ 4) :
    hitMeas (n + 1) false s = hitMeas (n + 1) false 2 := by
  ext E hE
  rw [hitMeas_apply _ _ _ hE, hitMeas_apply _ _ _ hE]
  change ∫⁻ t in tabDom false s, kerW t * hitFun n true t ((fun x => x + step t) ⁻¹' E) =
    ∫⁻ t in tabDom false 2, kerW t * hitFun n true t ((fun x => x + step t) ⁻¹' E)
  unfold tabDom
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [max_eq_left (by linarith), max_eq_left (by norm_num)]

/-- The main smooth limit theorem: given the Key Renewal Theorem `hRen`, for any `sf : SmoothF0`,
    `F_total sf.f false (s z) (y z)` converges to `u(false, 2) * (3 / 4) * pairPsi(∫ sf.f) / E_X`! -/
lemma SmoothF0.tendsto_F_total
    (hRen : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℕ → Measure ℝ),
      P 0 = Measure.dirac 0 → (∀ n, P (n + 1) = (P n).conv μ) →
      (∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k * r} ≠ 1) →
      MemLp id 2 μ → 0 < (∫ x, x ∂μ) →
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂μ) < 1 →
      ((∀ H : ℝ → ℝ, Continuous H →
        (∑' k : ℤ, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1), ‖H x‖ₑ) ≠ ∞ →
        Tendsto (fun y : ℝ => ∑' n : ℕ, ∫ s, H (y - s) ∂P n)
          atTop (𝓝 ((∫ x, H x) / (∫ x, x ∂μ)))) ∧
       ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Set.Icc y (y + ell)) ≤ ENNReal.ofReal C))
    (sf : SmoothF0) (s y : ℝ → ℝ) (hy : Tendsto y atTop atTop) (hs : Tendsto s atTop (𝓝 2)) :
    Tendsto (fun z => F_total sf.f false (s z) (y z)) atTop
      (𝓝 (hitTotal false 2 Set.univ *
        ENNReal.ofReal ((3 / 4) * (pairPsi (fun i t => ∫⁻ u, sf.f i t u)).toReal / (∫ x, x ∂muRen)))) := by
  let P : ℕ → Measure ℝ := Nat.rec (Measure.dirac 0) (fun _ Q => Q.conv muRen)
  have hP0 : P 0 = Measure.dirac 0 := rfl
  have hPsucc : ∀ n, P (n + 1) = (P n).conv muRen := fun _ => rfl
  have hRen_app := hRen muRen P hP0 hPsucc muRen_non_lattice memLp_id_two_muRen
    integral_muRen_pos lintegral_exp_neg_muRen_lt_one
  rcases hRen_app with ⟨hKRT, hUnif⟩
  obtain ⟨hGS, hF_decomp⟩ := F_total_renewal_eq P hP0 hPsucc sf.measurable_f
  let H_real : ℝ → ℝ := fun x => (H_cyc sf.f x).toReal
  -- Step 1: Uniform bound on G_tot sf.f y using hUnif 1 and DRI!
  obtain ⟨C1, hC1⟩ := hUnif 1
  let D_sum : ℝ≥0∞ := ∑' k : ℤ, ⨆ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real x‖ₑ
  have hD_fin : D_sum ≠ ∞ := sf.H_cyc_dri
  let C_G : ℝ≥0∞ := ENNReal.ofReal C1 * D_sum
  have hCG_ne : C_G ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD_fin
  have hG_le_CG : ∀ w : ℝ, G_tot sf.f w ≤ C_G := by
    intro w
    rw [hGS w]
    unfold S_ren
    rw [← lintegral_sum_measure]
    -- Cover ℝ by ⋃ k : ℤ, Icc (w - (k + 1)) (w - k)
    have hcov : (Set.univ : Set ℝ) ⊆ ⋃ k : ℤ, Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)) := by
      intro x _
      refine Set.mem_iUnion.mpr ⟨⌊w - x⌋, ?_⟩
      have h1 : (⌊w - x⌋ : ℝ) ≤ w - x := Int.floor_le (w - x)
      have h2 : w - x < (⌊w - x⌋ : ℝ) + 1 := Int.lt_floor_add_one (w - x)
      exact ⟨by linarith, by linarith⟩
    calc ∫⁻ x, H_cyc sf.f (w - x) ∂(Measure.sum P)
        = ∫⁻ x in Set.univ, H_cyc sf.f (w - x) ∂(Measure.sum P) := by rw [Measure.restrict_univ]
      _ ≤ ∫⁻ x in ⋃ k : ℤ, Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)), H_cyc sf.f (w - x) ∂(Measure.sum P) :=
          lintegral_mono_set hcov
      _ ≤ ∑' k : ℤ, ∫⁻ x in Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)), H_cyc sf.f (w - x) ∂(Measure.sum P) :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℤ, (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) * ENNReal.ofReal C1 := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          calc ∫⁻ x in Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)), H_cyc sf.f (w - x) ∂(Measure.sum P)
              ≤ ∫⁻ _ in Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)),
                  (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) ∂(Measure.sum P) := by
                refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
                have hmem : w - x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
                have hEqH : H_cyc sf.f (w - x) = ‖H_real (w - x)‖ₑ := by
                  simp only [H_real, Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (sf.H_cyc_ne_top _)]
                rw [hEqH]
                exact le_iSup₂_of_le (w - x) hmem le_rfl
            _ = (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) *
                  Measure.sum P (Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ))) :=
                setLIntegral_const _ _
            _ ≤ (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) * ENNReal.ofReal C1 := by
                gcongr
                have hEqI : Set.Icc (w - ((k : ℝ) + 1)) (w - (k : ℝ)) =
                    Set.Icc (w - ((k : ℝ) + 1)) ((w - ((k : ℝ) + 1)) + 1) := by congr 1; ring
                rw [hEqI]
                exact hC1 (w - ((k : ℝ) + 1))
      _ = C_G := by rw [ENNReal.tsum_mul_right, mul_comm]
  -- Step 2: Limit of G_tot sf.f w as w → ∞ using hKRT!
  have hG_lim : Tendsto (fun w : ℝ => G_tot sf.f w) atTop
      (𝓝 (ENNReal.ofReal ((3 / 4) * (pairPsi (fun i t => ∫⁻ u, sf.f i t u)).toReal / (∫ x, x ∂muRen)))) := by
    have hKRT_sf := hKRT H_real sf.continuous_H_cyc_toReal sf.H_cyc_dri
    -- Show G_tot sf.f w = ENNReal.ofReal (∑' n, ∫ x, H_real (w - x) ∂(P n))
    have hEqG : ∀ w : ℝ, G_tot sf.f w = ENNReal.ofReal (∑' n : ℕ, ∫ x, H_real (w - x) ∂(P n)) := by
      intro w
      rw [hGS w]
      unfold S_ren
      have hterm : ∀ n : ℕ, ∫⁻ x, H_cyc sf.f (w - x) ∂(P n) = ENNReal.ofReal (∫ x, H_real (w - x) ∂(P n)) := by
        intro n
        have : IsProbabilityMeasure (P n) := isProbabilityMeasure_P P hP0 hPsucc n
        have hint : Integrable (fun x => H_real (w - x)) (P n) := by
          refine integrable_toReal_of_lintegral_ne_top
            ((measurable_H_cyc sf.measurable_f).comp (measurable_const_sub w)).aemeasurable ?_
          have hfin : ENNReal.ofReal 40 * sf.C0 * pairNu0 lyapW ≠ ∞ :=
            ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top sf.C0_ne_top) pairNu0_lyapW_lt_top.ne
          refine ne_of_lt (lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hfin))
          calc ∫⁻ x, H_cyc sf.f (w - x) ∂(P n)
              ≤ ∫⁻ _, ENNReal.ofReal 40 * sf.C0 * pairNu0 lyapW ∂(P n) := by
                refine lintegral_mono fun x => ?_
                calc H_cyc sf.f (w - x)
                    ≤ ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 ((w - x) - sf.y_hi - 4)⌋₊) * pairNu0 lyapW :=
                      sf.H_cyc_le (w - x)
                  _ ≤ ENNReal.ofReal 40 * sf.C0 * 1 * pairNu0 lyapW := by
                      gcongr
                      exact pow_le_one₀ bot_le (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num))
                  _ = ENNReal.ofReal 40 * sf.C0 * pairNu0 lyapW := by rw [mul_one]
            _ = ENNReal.ofReal 40 * sf.C0 * pairNu0 lyapW := by rw [lintegral_const, measure_univ, mul_one]
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
        refine lintegral_congr fun x => (ENNReal.ofReal_toReal (sf.H_cyc_ne_top _)).symm
      have hsumm : Summable (fun n : ℕ => ∫ x, H_real (w - x) ∂(P n)) := by
        refine ENNReal.summable_toReal (f := fun n => ∫⁻ x, H_cyc sf.f (w - x) ∂(P n)) ?_ |>.congr fun n => ?_
        · change S_ren P sf.f w ≠ ∞
          rw [← hGS w]; exact ne_top_of_le_ne_top hCG_ne (hG_le_CG w)
        · rw [hterm n, ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg)]
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => ENNReal.toReal_nonneg) hsumm]
      exact tsum_congr hterm
    -- Show ∫ x, H_real x = (3 / 4) * (pairPsi (fun i t => ∫⁻ u, sf.f i t u)).toReal
    have hIntH : ∫ x, H_real x = (3 / 4 : ℝ) * (pairPsi (fun i t => ∫⁻ u, sf.f i t u)).toReal := by
      have hfin_int : ∫⁻ x, H_cyc sf.f x < ∞ := by
        -- From sf.H_cyc_dri: ∫⁻ x, H_cyc sf.f x ≤ D_sum < ∞!
        have hcov : (Set.univ : Set ℝ) ⊆ ⋃ k : ℤ, Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
          intro x _; exact Set.mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
        calc ∫⁻ x, H_cyc sf.f x
            = ∫⁻ x in Set.univ, H_cyc sf.f x := by rw [Measure.restrict_univ]
          _ ≤ ∫⁻ x in ⋃ k : ℤ, Set.Icc (k : ℝ) ((k : ℝ) + 1), H_cyc sf.f x := lintegral_mono_set hcov
          _ ≤ ∑' k : ℤ, ∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1), H_cyc sf.f x := lintegral_iUnion_le _ _
          _ ≤ D_sum := by
              refine ENNReal.tsum_le_tsum fun k => ?_
              calc ∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1), H_cyc sf.f x
                  ≤ ∫⁻ _ in Set.Icc (k : ℝ) ((k : ℝ) + 1),
                      (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) := by
                    refine setLIntegral_mono' measurableSet_Icc fun x hx => ?_
                    have hEqH : H_cyc sf.f x = ‖H_real x‖ₑ := by
                      simp only [H_real, Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
                        ENNReal.ofReal_toReal (sf.H_cyc_ne_top _)]
                    rw [hEqH]; exact le_iSup₂_of_le x hx le_rfl
                _ = (⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ) * volume (Set.Icc (k : ℝ) ((k : ℝ) + 1)) :=
                    setLIntegral_const _ _
                _ = ⨆ z ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), ‖H_real z‖ₑ := by
                    rw [Real.volume_Icc]; norm_num
          _ < ∞ := hD_fin.lt_top
      have hH_int : Integrable H_real volume :=
        integrable_toReal_of_lintegral_ne_top (measurable_H_cyc sf.measurable_f).aemeasurable hfin_int.ne
      have hof := ofReal_integral_eq_lintegral_ofReal hH_int (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
      have hEq1 : (∫⁻ x, ENNReal.ofReal (H_real x)) = ∫⁻ x, H_cyc sf.f x :=
        lintegral_congr fun x => ENNReal.ofReal_toReal (sf.H_cyc_ne_top x)
      rw [hEq1, sf.lintegral_H_cyc] at hof
      have hpsi_ne : pairPsi (fun i t => ∫⁻ u, sf.f i t u) ≠ ∞ := by
        intro hinf; rw [hinf, ENNReal.mul_top (by norm_num)] at hof
        exact ENNReal.ofReal_ne_top hof
      have hto := congrArg ENNReal.toReal hof
      rw [ENNReal.toReal_ofReal (integral_nonneg fun _ => ENNReal.toReal_nonneg),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hto
      exact hto
    simp_rw [hEqG]
    rw [← hIntH]
    exact (ENNReal.continuous_ofReal.tendsto _).comp hKRT_sf
  -- Step 3: Dominated convergence on the fixed finite measure `hitTotal false 2`!
  let L_lim : ℝ≥0∞ :=
    ENNReal.ofReal ((3 / 4) * (pairPsi (fun i t => ∫⁻ u, sf.f i t u)).toReal / (∫ x, x ∂muRen))
  have hMain_lim : Tendsto (fun z => ∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false 2)) atTop
      (𝓝 (hitTotal false 2 Set.univ * L_lim)) := by
    have hbound_int : (∫⁻ _ : ℝ, C_G ∂(hitTotal false 2)) ≠ ∞ := by
      rw [lintegral_const]
      exact ENNReal.mul_ne_top hCG_ne hitTotal_false_two_ne_top
    have hmeas_G : ∀ z, Measurable (fun x => G_tot sf.f (y z - x)) := fun z => by
      have hEq : (fun x => G_tot sf.f (y z - x)) = fun x => S_ren P sf.f (y z - x) := by
        ext x; exact hGS (y z - x)
      rw [hEq]
      exact (measurable_S_ren P hP0 hPsucc sf.measurable_f).comp (measurable_const_sub (y z))
    refine Filter.tendsto_of_seq_tendsto fun u hu => ?_
    have hconv := MeasureTheory.tendsto_lintegral_of_dominated_convergence
      (μ := hitTotal false 2) (F := fun n x => G_tot sf.f (y (u n) - x)) (f := fun _ => L_lim)
      (bound := fun _ => C_G)
      (fun n => hmeas_G (u n)) (fun n => ae_of_all _ fun x => hG_le_CG (y (u n) - x)) hbound_int
      (ae_of_all _ fun x => hG_lim.comp (by
        simpa [sub_eq_add_neg] using Filter.Tendsto.atTop_add (hy.comp hu) tendsto_const_nhds))
    simpa [Function.comp_def, lintegral_const, mul_comm] using hconv
  -- Step 4: Bound |F_total sf.f false (s z) (y z) - ∫ G ∂(hitTotal false 2)| by R_tab + H_hit + 10 * C_G * |s z - 2| → 0!
  have hErr_zero : Tendsto (fun z =>
      (R_tab sf.f false (s z) (y z) + H_hit sf.f false (s z) (y z)) +
      ENNReal.ofReal (10 * |s z - 2|) * C_G) atTop (𝓝 0) := by
    have h1 : Tendsto (fun z => R_tab sf.f false (s z) (y z) + H_hit sf.f false (s z) (y z)) atTop (𝓝 0) := by
      have hub : Tendsto (fun z => ENNReal.ofReal 40 * sf.C0 * (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y z - sf.y_hi - 3)⌋₊)) atTop (𝓝 0) := by
        have hsub_top : Tendsto (fun z => y z - sf.y_hi - 3) atTop atTop := by
          have : (fun z => y z - sf.y_hi - 3) = fun z => y z + (-sf.y_hi - 3) := by ext z; ring
          rw [this]; exact Filter.Tendsto.atTop_add hy tendsto_const_nhds
        have hfloor : Tendsto (fun z => ⌊max 0 (y z - sf.y_hi - 3)⌋₊) atTop atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro N
          obtain ⟨M, hM⟩ := Filter.tendsto_atTop_atTop.mp hsub_top (N : ℝ)
          refine ⟨M, fun z hz => Nat.le_floor (le_trans (hM z hz) (le_max_right 0 _))⟩
        have hpow : Tendsto (fun z => (ENNReal.ofReal (19 / 20)) ^ (⌊max 0 (y z - sf.y_hi - 3)⌋₊)) atTop (𝓝 0) :=
          (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
            rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr (by norm_num))).comp hfloor
        have hmul := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal 40 * sf.C0) hpow
          (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top sf.C0_ne_top))
        simpa [mul_zero] using hmul
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub
        (Eventually.of_forall fun _ => bot_le) ?_
      filter_upwards [hs.eventually (eventually_gt_nhds (show (3 / 2 : ℝ) < 2 by norm_num)),
          hs.eventually (eventually_lt_nhds (show (2 : ℝ) < 4 by norm_num))] with z hz1 hz2
      have h := sf.R_tab_add_H_hit_le false (s z) (y z) hz1.le
      have hW : lyapW false (s z) = 1 := by unfold lyapW; simp [hz2.le]
      simpa [hW] using h
    have h2 : Tendsto (fun z => ENNReal.ofReal (10 * |s z - 2|) * C_G) atTop (𝓝 0) := by
      have habs : Tendsto (fun z => 10 * |s z - 2|) atTop (𝓝 0) := by
        simpa using (hs.sub_const 2).abs.const_mul (10 : ℝ)
      have hof : Tendsto (fun z => ENNReal.ofReal (10 * |s z - 2|)) atTop (𝓝 0) := by
        have := (ENNReal.continuous_ofReal.tendsto 0).comp habs
        simpa only [ENNReal.ofReal_zero, Function.comp_def] using this
      simpa using ENNReal.Tendsto.mul_const hof (Or.inr hCG_ne)
    simpa using h1.add h2
  -- Sandwich F_total between (Main - err) and (Main + err)!
  have hDiff : ∀ᶠ z in atTop,
      (∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false 2)) ≤
        F_total sf.f false (s z) (y z) + ENNReal.ofReal (10 * |s z - 2|) * C_G ∧
      F_total sf.f false (s z) (y z) ≤
        (∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false 2)) +
        ((R_tab sf.f false (s z) (y z) + H_hit sf.f false (s z) (y z)) +
          ENNReal.ofReal (10 * |s z - 2|) * C_G) := by
    filter_upwards [hs.eventually (eventually_gt_nhds (show (3 / 2 : ℝ) < 2 by norm_num)),
      hs.eventually (eventually_lt_nhds (show (2 : ℝ) < 5 / 2 by norm_num))] with z hz1 hz2
    have hdec := hF_decomp false (s z) (y z) (Or.inl rfl)
    simp_rw [← hGS] at hdec
    -- Split hitTotal = hitMeas 0 + ∑' n, hitMeas (n + 1)
    have htot_eq : ∀ u : ℝ, (∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false u)) =
        (∫⁻ t in Set.Icc (u - 1) 3, kerW t * G_tot sf.f (y z - step t)) +
        ∑' n : ℕ, ∫⁻ x, G_tot sf.f (y z - x) ∂(hitMeas (n + 1) false u) := by
      intro u
      unfold hitTotal
      rw [lintegral_sum_measure, ennreal_tsum_eq_zero_add]
      congr 1
      have hmG : Measurable (G_tot sf.f) := by
        have : G_tot sf.f = S_ren P sf.f := funext hGS
        rw [this]; exact measurable_S_ren P hP0 hPsucc sf.measurable_f
      exact lintegral_hitMeas_zero_false (g := fun x => G_tot sf.f (y z - x)) u
        (hmG.comp (measurable_const_sub (y z)))
    have htail_eq : (∑' n : ℕ, ∫⁻ x, G_tot sf.f (y z - x) ∂(hitMeas (n + 1) false (s z))) =
        ∑' n : ℕ, ∫⁻ x, G_tot sf.f (y z - x) ∂(hitMeas (n + 1) false 2) :=
      tsum_congr fun n => by rw [hitMeas_succ_false_eq_two n (by linarith)]
    -- Compare ∫_{Icc (s z - 1) 3} and ∫_{Icc 1 3}
    have hker_le : ∀ t, (1 / 2 : ℝ) ≤ t → kerW t ≤ ENNReal.ofReal 10 := by
      intro t ht
      unfold kerW; apply ENNReal.ofReal_le_ofReal
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have h0_cmp :
        (∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)) ≤
          (∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)) +
          ENNReal.ofReal (10 * |s z - 2|) * C_G ∧
        (∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)) ≤
          (∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)) +
          ENNReal.ofReal (10 * |s z - 2|) * C_G := by
      by_cases hle2 : s z ≤ 2
      · have hsub : Set.Icc (1 : ℝ) 3 ⊆ Set.Icc (s z - 1) 3 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
        have hunion : Set.Icc (s z - 1) 3 ⊆ Set.Icc (s z - 1) 1 ∪ Set.Icc (1 : ℝ) 3 := by
          intro t ht
          by_cases ht1 : t ≤ 1
          · exact Or.inl ⟨ht.1, ht1⟩
          · exact Or.inr ⟨le_of_not_ge ht1, ht.2⟩
        have hrem : (∫⁻ t in Set.Icc (s z - 1) 1, kerW t * G_tot sf.f (y z - step t)) ≤
            ENNReal.ofReal (10 * |s z - 2|) * C_G := by
          calc ∫⁻ t in Set.Icc (s z - 1) 1, kerW t * G_tot sf.f (y z - step t)
              ≤ ∫⁻ _ in Set.Icc (s z - 1) 1, ENNReal.ofReal 10 * C_G :=
                setLIntegral_mono' measurableSet_Icc fun t ht =>
                  mul_le_mul' (hker_le t (by linarith [ht.1])) (hG_le_CG _)
            _ = ENNReal.ofReal 10 * C_G * ENNReal.ofReal (1 - (s z - 1)) := by
                rw [setLIntegral_const, Real.volume_Icc]
            _ = ENNReal.ofReal (10 * |s z - 2|) * C_G := by
                rw [mul_right_comm, ← ENNReal.ofReal_mul (by norm_num)]
                congr 2; rw [abs_of_nonpos (by linarith)]; ring
        refine ⟨le_trans (lintegral_mono_set hsub) le_self_add, ?_⟩
        calc ∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)
            ≤ ∫⁻ t in Set.Icc (s z - 1) 1 ∪ Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t) :=
              lintegral_mono_set hunion
          _ ≤ (∫⁻ t in Set.Icc (s z - 1) 1, kerW t * G_tot sf.f (y z - step t)) +
              (∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)) :=
              lintegral_union_le _ _ _
          _ ≤ (∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)) +
              ENNReal.ofReal (10 * |s z - 2|) * C_G := by rw [add_comm]; gcongr
      · have hge2 : 2 ≤ s z := le_of_not_ge hle2
        have hsub : Set.Icc (s z - 1) 3 ⊆ Set.Icc (1 : ℝ) 3 := fun t ht => ⟨by linarith [ht.1], ht.2⟩
        have hunion : Set.Icc (1 : ℝ) 3 ⊆ Set.Icc 1 (s z - 1) ∪ Set.Icc (s z - 1) 3 := by
          intro t ht
          by_cases ht1 : t ≤ s z - 1
          · exact Or.inl ⟨ht.1, ht1⟩
          · exact Or.inr ⟨le_of_not_ge ht1, ht.2⟩
        have hrem : (∫⁻ t in Set.Icc 1 (s z - 1), kerW t * G_tot sf.f (y z - step t)) ≤
            ENNReal.ofReal (10 * |s z - 2|) * C_G := by
          calc ∫⁻ t in Set.Icc 1 (s z - 1), kerW t * G_tot sf.f (y z - step t)
              ≤ ∫⁻ _ in Set.Icc 1 (s z - 1), ENNReal.ofReal 10 * C_G :=
                setLIntegral_mono' measurableSet_Icc fun t ht =>
                  mul_le_mul' (hker_le t (by linarith [ht.1])) (hG_le_CG _)
            _ = ENNReal.ofReal 10 * C_G * ENNReal.ofReal ((s z - 1) - 1) := by
                rw [setLIntegral_const, Real.volume_Icc]
            _ = ENNReal.ofReal (10 * |s z - 2|) * C_G := by
                rw [mul_right_comm, ← ENNReal.ofReal_mul (by norm_num)]
                congr 2; rw [abs_of_nonneg (by linarith)]; ring
        refine ⟨?_, le_trans (lintegral_mono_set hsub) le_self_add⟩
        calc ∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)
            ≤ ∫⁻ t in Set.Icc 1 (s z - 1) ∪ Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t) :=
              lintegral_mono_set hunion
          _ ≤ (∫⁻ t in Set.Icc 1 (s z - 1), kerW t * G_tot sf.f (y z - step t)) +
              (∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)) :=
              lintegral_union_le _ _ _
          _ ≤ (∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)) +
              ENNReal.ofReal (10 * |s z - 2|) * C_G := by rw [add_comm]; gcongr
    rw [hdec, htot_eq (s z), htot_eq 2, htail_eq, show (2 : ℝ) - 1 = 1 by norm_num]
    set I0 := ∫⁻ t in Set.Icc (1 : ℝ) 3, kerW t * G_tot sf.f (y z - step t)
    set Is := ∫⁻ t in Set.Icc (s z - 1) 3, kerW t * G_tot sf.f (y z - step t)
    set It := ∑' n : ℕ, ∫⁻ x, G_tot sf.f (y z - x) ∂(hitMeas (n + 1) false 2)
    set RH := R_tab sf.f false (s z) (y z) + H_hit sf.f false (s z) (y z)
    set E := ENNReal.ofReal (10 * |s z - 2|) * C_G
    constructor
    · calc I0 + It
          ≤ (Is + E) + It := add_le_add_left h0_cmp.1 It
        _ = (Is + It) + E := by abel
        _ ≤ (RH + (Is + It)) + E := add_le_add_left le_add_self E
    · calc RH + (Is + It)
          ≤ RH + ((I0 + E) + It) := add_le_add_right (add_le_add_left h0_cmp.2 It) RH
        _ = (I0 + It) + (RH + E) := by abel
  -- Conclude Tendsto using squeeze in ℝ≥0∞!
  have hLower_lim : Tendsto (fun z => (∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false 2)) -
      ENNReal.ofReal (10 * |s z - 2|) * C_G) atTop (𝓝 (hitTotal false 2 Set.univ * L_lim)) := by
    have h2 : Tendsto (fun z => ENNReal.ofReal (10 * |s z - 2|) * C_G) atTop (𝓝 0) := by
      have habs : Tendsto (fun z => 10 * |s z - 2|) atTop (𝓝 0) := by
        simpa using (hs.sub_const 2).abs.const_mul (10 : ℝ)
      have hof : Tendsto (fun z => ENNReal.ofReal (10 * |s z - 2|)) atTop (𝓝 0) := by
        have := (ENNReal.continuous_ofReal.tendsto 0).comp habs
        simpa only [ENNReal.ofReal_zero, Function.comp_def] using this
      simpa using ENNReal.Tendsto.mul_const hof (Or.inr hCG_ne)
    simpa using ENNReal.Tendsto.sub hMain_lim h2 (Or.inr ENNReal.zero_ne_top)
  have hUpper_lim : Tendsto (fun z => (∫⁻ x, G_tot sf.f (y z - x) ∂(hitTotal false 2)) +
      ((R_tab sf.f false (s z) (y z) + H_hit sf.f false (s z) (y z)) +
        ENNReal.ofReal (10 * |s z - 2|) * C_G)) atTop (𝓝 (hitTotal false 2 Set.univ * L_lim)) := by
    simpa using hMain_lim.add hErr_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower_lim hUpper_lim ?_ ?_
  · filter_upwards [hDiff] with z hz
    exact tsub_le_iff_right.mpr hz.1
  · filter_upwards [hDiff] with z hz
    exact hz.2

/-! ## Section 5: Smooth Sandwiching, Boundary Cases, and Final Theorem -/

lemma F_total_mono {f0 g0 : Bool → ℝ → ℝ → ℝ≥0∞} (h : ∀ i s y, f0 i s y ≤ g0 i s y)
    (i : Bool) (s y : ℝ) : F_total f0 i s y ≤ F_total g0 i s y := by
  unfold F_total
  refine ENNReal.tsum_le_tsum fun n => ?_
  induction n generalizing i s y with
  | zero => exact h i s y
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Tfull_mono ih i s y

/-! ### Section 5.1: Reduction of `b ≤ 2` and `a ≤ 2 ≤ b` -/

lemma q_eq_zero_of_domain {a b : ℝ} (hb : b ≤ 2) (j : Bool) (n : ℕ) (i : Bool) (s R : ℝ)
    (hs : if i then (1 : ℝ) ≤ s else (2 : ℝ) ≤ s) :
    q a b j n i s R = 0 := by
  induction n generalizing i s R with
  | zero =>
    unfold q
    rw [if_neg]
    rintro ⟨_, ⟨_, hRb⟩, h2s⟩
    cases i
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs; linarith
    · simp only [↓reduceIte] at hs; linarith
  | succ n ih =>
    unfold q
    have hzero : ∀ t ∈ Set.Ici (if i then max 2 (s - 1) else s - 1),
        ENNReal.ofReal (1 / (t + 1)) * q a b j n (!i) t (R * t / (t + 1)) = 0 := by
      intro t ht
      rw [Set.mem_Ici] at ht
      have ht_dom : if !i then (1 : ℝ) ≤ t else (2 : ℝ) ≤ t := by
        cases i
        · simp only [Bool.false_eq_true, ↓reduceIte] at hs ht
          simp only [Bool.not_false, ↓reduceIte]; linarith
        · simp only [↓reduceIte, max_le_iff] at ht
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; linarith
      rw [ih (!i) t (R * t / (t + 1)) ht_dom, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ici hzero, lintegral_zero]

lemma q_eq_zero_of_le_two {a b : ℝ} (hb : b ≤ 2) (j : Bool) (n : ℕ) {s R : ℝ}
    (hs : (3 / 2 : ℝ) ≤ s) (hR : 6 < R) :
    q a b j n false s R = 0 := by
  cases n with
  | zero =>
    unfold q; rw [if_neg]; rintro ⟨_, ⟨_, hRb⟩, _⟩; linarith
  | succ n =>
    cases n with
    | zero =>
      simp only [q, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      have hzero : ∀ t ∈ Set.Ici (s - 1),
          ENNReal.ofReal (1 / (t + 1)) *
            (if true = j ∧ R * t / (t + 1) ∈ Set.Icc a b ∧ 2 * t < R * t / (t + 1) then 1 else 0) = 0 := by
        intro t ht
        rw [Set.mem_Ici] at ht
        have ht12 : (1 / 2 : ℝ) ≤ t := by linarith
        have hgt2 : 2 < R * t / (t + 1) := by
          rw [lt_div_iff₀ (by linarith)]
          nlinarith
        rw [if_neg (by rintro ⟨_, ⟨_, hRb⟩, _⟩; linarith), mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ici hzero, lintegral_zero]
    | succ n =>
      simp only [q, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
      have hzero : ∀ t ∈ Set.Ici (s - 1),
          ENNReal.ofReal (1 / (t + 1)) *
            ∫⁻ u in Set.Ici (max 2 (t - 1)), ENNReal.ofReal (1 / (u + 1)) *
              q a b j n false u (R * t / (t + 1) * u / (u + 1)) = 0 := by
        intro t _
        have hinner : ∀ u ∈ Set.Ici (max 2 (t - 1)),
            ENNReal.ofReal (1 / (u + 1)) * q a b j n false u (R * t / (t + 1) * u / (u + 1)) = 0 := by
          intro u hu
          rw [Set.mem_Ici, max_le_iff] at hu
          rw [q_eq_zero_of_domain hb j n false u _ (by simpa using hu.1), mul_zero]
        rw [setLIntegral_congr_fun measurableSet_Ici hinner, lintegral_zero, mul_zero]
      rw [setLIntegral_congr_fun measurableSet_Ici hzero, lintegral_zero]

lemma q_eq_of_domain {a b : ℝ} (ha : a ≤ 2) (j : Bool) (n : ℕ) (i : Bool) (s R : ℝ)
    (hs : if i then (1 : ℝ) ≤ s else (2 : ℝ) ≤ s) :
    q a b j n i s R = q 2 b j n i s R := by
  induction n generalizing i s R with
  | zero =>
    unfold q
    have hiff : (i = j ∧ R ∈ Set.Icc a b ∧ 2 * s < R) ↔ (i = j ∧ R ∈ Set.Icc 2 b ∧ 2 * s < R) := by
      have hs1 : (1 : ℝ) ≤ s := by
        cases i
        · simp only [Bool.false_eq_true, ↓reduceIte] at hs; linarith
        · simp only [↓reduceIte] at hs; exact hs
      constructor
      · rintro ⟨hij, ⟨_, hRb⟩, h2s⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2s⟩
      · rintro ⟨hij, ⟨h2R, hRb⟩, h2s⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2s⟩
    simp only [hiff]
  | succ n ih =>
    unfold q
    refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
    rw [Set.mem_Ici] at ht
    have ht_dom : if !i then (1 : ℝ) ≤ t else (2 : ℝ) ≤ t := by
      cases i
      · simp only [Bool.false_eq_true, ↓reduceIte] at hs ht
        simp only [Bool.not_false, ↓reduceIte]; linarith
      · simp only [↓reduceIte, max_le_iff] at ht
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; linarith
    rw [ih (!i) t (R * t / (t + 1)) ht_dom]

lemma q_eq_of_le_two {a b : ℝ} (ha : a ≤ 2) (j : Bool) (n : ℕ) {s R : ℝ}
    (hs : (3 / 2 : ℝ) ≤ s) (hR : 6 < R) :
    q a b j n false s R = q 2 b j n false s R := by
  cases n with
  | zero =>
    unfold q
    have hiff : (false = j ∧ R ∈ Set.Icc a b ∧ 2 * s < R) ↔ (false = j ∧ R ∈ Set.Icc 2 b ∧ 2 * s < R) := by
      constructor
      · rintro ⟨hij, ⟨_, hRb⟩, h2s⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2s⟩
      · rintro ⟨hij, ⟨h2R, hRb⟩, h2s⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2s⟩
    simp only [hiff]
  | succ n =>
    cases n with
    | zero =>
      simp only [q, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
      rw [Set.mem_Ici] at ht
      have ht12 : (1 / 2 : ℝ) ≤ t := by linarith
      have hgt2 : 2 < R * t / (t + 1) := by
        rw [lt_div_iff₀ (by linarith)]
        nlinarith
      have hiff : (true = j ∧ R * t / (t + 1) ∈ Set.Icc a b ∧ 2 * t < R * t / (t + 1)) ↔
          (true = j ∧ R * t / (t + 1) ∈ Set.Icc 2 b ∧ 2 * t < R * t / (t + 1)) := by
        constructor
        · rintro ⟨hij, ⟨_, hRb⟩, h2t⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2t⟩
        · rintro ⟨hij, ⟨_, hRb⟩, h2t⟩; exact ⟨hij, ⟨by linarith, hRb⟩, h2t⟩
      simp only [hiff]
    | succ n =>
      simp only [q, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true]
      refine setLIntegral_congr_fun measurableSet_Ici fun t _ => ?_
      congr 1
      refine setLIntegral_congr_fun measurableSet_Ici fun u hu => ?_
      rw [Set.mem_Ici, max_le_iff] at hu
      rw [q_eq_of_domain ha j n false u _ (by simpa using hu.1)]

/-! ### Section 5.2: Piecewise-Linear Ramp Functions & Smooth Sandwiches `sfHi` / `sfLo` -/

noncomputable def rampUp (u v x : ℝ) : ℝ :=
  max 0 (min 1 ((x - u) / (v - u)))

noncomputable def rampDown (u v x : ℝ) : ℝ :=
  max 0 (min 1 ((v - x) / (v - u)))

lemma continuous_rampUp (u v : ℝ) : Continuous (rampUp u v) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const (v - u)))

lemma continuous_rampDown (u v : ℝ) : Continuous (rampDown u v) :=
  continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id).div_const (v - u)))

lemma rampUp_nonneg (u v x : ℝ) : 0 ≤ rampUp u v x := le_max_left 0 _
lemma rampDown_nonneg (u v x : ℝ) : 0 ≤ rampDown u v x := le_max_left 0 _

lemma rampUp_le_one (u v x : ℝ) : rampUp u v x ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 _)

lemma rampDown_le_one (u v x : ℝ) : rampDown u v x ≤ 1 :=
  max_le (by norm_num) (min_le_left 1 _)

lemma rampUp_eq_zero {u v x : ℝ} (huv : u < v) (hx : x ≤ u) : rampUp u v x = 0 := by
  unfold rampUp
  have h1 : (x - u) / (v - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (by linarith), max_eq_left h1]

lemma rampUp_eq_one {u v x : ℝ} (huv : u < v) (hx : v ≤ x) : rampUp u v x = 1 := by
  unfold rampUp
  have h1 : 1 ≤ (x - u) / (v - u) := (one_le_div (by linarith)).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right (by norm_num)]

lemma rampDown_eq_one {u v x : ℝ} (huv : u < v) (hx : x ≤ u) : rampDown u v x = 1 := by
  unfold rampDown
  have h1 : 1 ≤ (v - x) / (v - u) := (one_le_div (by linarith)).mpr (by linarith)
  rw [min_eq_left h1, max_eq_right (by norm_num)]

lemma rampDown_eq_zero {u v x : ℝ} (huv : u < v) (hx : v ≤ x) : rampDown u v x = 0 := by
  unfold rampDown
  have h1 : (v - x) / (v - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  rw [min_eq_right (by linarith), max_eq_left h1]

noncomputable def phiHi (a b ε r : ℝ) : ℝ :=
  rampUp (a - ε) a r * rampDown b (b + ε) r

noncomputable def chiHi (ε d : ℝ) : ℝ :=
  rampUp (-ε) 0 d

noncomputable def phiLo (a b ε r : ℝ) : ℝ :=
  if a + 2 * ε < b then rampUp a (a + ε) r * rampDown (b - ε) b r else 0

noncomputable def chiLo (ε d : ℝ) : ℝ :=
  rampUp 0 ε d

noncomputable def sfHi (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) : SmoothF0 where
  g := fun i s y => if i = j then Real.exp (2 * y) * phiHi a b ε (Real.exp y) * chiHi ε (Real.exp y - 2 * s) else 0
  hcont := fun i => by
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      have h1 : Continuous (fun p : ℝ × ℝ => Real.exp (2 * p.2)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_snd)
      have h2 : Continuous (fun p : ℝ × ℝ => phiHi a b ε (Real.exp p.2)) :=
        ((continuous_rampUp (a - ε) a).mul (continuous_rampDown b (b + ε))).comp
          (Real.continuous_exp.comp continuous_snd)
      have h3 : Continuous (fun p : ℝ × ℝ => chiHi ε (Real.exp p.2 - 2 * p.1)) :=
        (continuous_rampUp (-ε) 0).comp ((Real.continuous_exp.comp continuous_snd).sub (continuous_const.mul continuous_fst))
      exact (h1.mul h2).mul h3
    · simp only [hij, ↓reduceIte]; exact continuous_const
  hnn := fun i s y => by
    split_ifs
    · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _)))
        (rampUp_nonneg _ _ _)
    · exact le_rfl
  y_lo := Real.log (3 / 2)
  y_hi := Real.log (b + 1)
  S_hi := max 4 (b + 4)
  B0 := (b + 1) ^ 2
  hB0 := by positivity
  hylo_le := Real.log_le_log (by norm_num) (by linarith)
  hS_hi := le_max_left 4 _
  hbound := fun i s y => by
    split_ifs
    · by_cases hy : Real.exp y ≤ b + 1
      · have hphi : phiHi a b ε (Real.exp y) ≤ 1 := by
          unfold phiHi; nlinarith [rampUp_nonneg (a - ε) a (Real.exp y), rampUp_le_one (a - ε) a (Real.exp y),
            rampDown_nonneg b (b + ε) (Real.exp y), rampDown_le_one b (b + ε) (Real.exp y)]
        have hchi : chiHi ε (Real.exp y - 2 * s) ≤ 1 := rampUp_le_one _ _ _
        have hexp2 : Real.exp (2 * y) = (Real.exp y) ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; rfl
        have hsq : Real.exp (2 * y) ≤ (b + 1) ^ 2 := by
          rw [hexp2]; exact pow_le_pow_left₀ (Real.exp_pos y).le hy 2
        have hnn1 : 0 ≤ Real.exp (2 * y) * phiHi a b ε (Real.exp y) :=
          mul_nonneg (Real.exp_pos _).le (mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _))
        calc Real.exp (2 * y) * phiHi a b ε (Real.exp y) * chiHi ε (Real.exp y - 2 * s)
            ≤ Real.exp (2 * y) * phiHi a b ε (Real.exp y) * 1 := by gcongr
          _ ≤ Real.exp (2 * y) * 1 * 1 := by gcongr
          _ = Real.exp (2 * y) := by ring
          _ ≤ (b + 1) ^ 2 := hsq
      · push Not at hy
        have hzero : rampDown b (b + ε) (Real.exp y) = 0 := rampDown_eq_zero (by linarith) (by linarith)
        simp only [phiHi, hzero, mul_zero, zero_mul]
        positivity
    · positivity
  hsupp_y := fun i s y hy => by
    split_ifs
    · rw [Set.mem_Icc, not_and_or] at hy
      rcases hy with hlt | hgt
      · push Not at hlt
        have hexp : Real.exp y < 3 / 2 := by
          have := Real.exp_lt_exp.mpr hlt; rwa [Real.exp_log (by norm_num)] at this
        have hz : rampUp (a - ε) a (Real.exp y) = 0 := rampUp_eq_zero (by linarith) (by linarith)
        simp [phiHi, hz]
      · push Not at hgt
        have hexp : b + 1 < Real.exp y := by
          have := Real.exp_lt_exp.mpr hgt; rwa [Real.exp_log (by linarith)] at this
        have hz : rampDown b (b + ε) (Real.exp y) = 0 := rampDown_eq_zero (by linarith) (by linarith)
        simp [phiHi, hz]
    · rfl
  hsupp_s := fun i s y hs => by
    split_ifs
    · by_cases hy : Real.exp y ≤ b + 1
      · have hs' : b + 4 < s := lt_of_le_of_lt (le_max_right 4 (b + 4)) hs
        have hz : chiHi ε (Real.exp y - 2 * s) = 0 := rampUp_eq_zero (by linarith) (by linarith)
        simp [hz]
      · push Not at hy
        have hz : rampDown b (b + ε) (Real.exp y) = 0 := rampDown_eq_zero (by linarith) (by linarith)
        simp [phiHi, hz]
    · rfl

noncomputable def sfLo (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool) (ε : ℝ)
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) : SmoothF0 where
  g := fun i s y => if i = j then Real.exp (2 * y) * phiLo a b ε (Real.exp y) * chiLo ε (Real.exp y - 2 * s) else 0
  hcont := fun i => by
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      have h1 : Continuous (fun p : ℝ × ℝ => Real.exp (2 * p.2)) :=
        Real.continuous_exp.comp (continuous_const.mul continuous_snd)
      have h2 : Continuous (fun p : ℝ × ℝ => phiLo a b ε (Real.exp p.2)) := by
        unfold phiLo
        by_cases hgap : a + 2 * ε < b
        · simp only [hgap, ↓reduceIte]
          exact ((continuous_rampUp a (a + ε)).mul (continuous_rampDown (b - ε) b)).comp
            (Real.continuous_exp.comp continuous_snd)
        · simp only [hgap, ↓reduceIte]; exact continuous_const
      have h3 : Continuous (fun p : ℝ × ℝ => chiLo ε (Real.exp p.2 - 2 * p.1)) :=
        (continuous_rampUp 0 ε).comp ((Real.continuous_exp.comp continuous_snd).sub (continuous_const.mul continuous_fst))
      exact (h1.mul h2).mul h3
    · simp only [hij, ↓reduceIte]; exact continuous_const
  hnn := fun i s y => by
    split_ifs
    · have hphi_nn : 0 ≤ phiLo a b ε (Real.exp y) := by
        unfold phiLo; split_ifs
        · exact mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _)
        · exact le_rfl
      exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hphi_nn) (rampUp_nonneg _ _ _)
    · exact le_rfl
  y_lo := Real.log (3 / 2)
  y_hi := Real.log (b + 1)
  S_hi := max 4 (b + 4)
  B0 := (b + 1) ^ 2
  hB0 := by positivity
  hylo_le := Real.log_le_log (by norm_num) (by linarith)
  hS_hi := le_max_left 4 _
  hbound := fun i s y => by
    split_ifs
    · by_cases hy : Real.exp y ≤ b + 1
      · have hphi_nn : 0 ≤ phiLo a b ε (Real.exp y) := by
          unfold phiLo; split_ifs
          · exact mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _)
          · exact le_rfl
        have hphi : phiLo a b ε (Real.exp y) ≤ 1 := by
          unfold phiLo; split_ifs
          · nlinarith [rampUp_nonneg a (a + ε) (Real.exp y), rampUp_le_one a (a + ε) (Real.exp y),
              rampDown_nonneg (b - ε) b (Real.exp y), rampDown_le_one (b - ε) b (Real.exp y)]
          · norm_num
        have hchi : chiLo ε (Real.exp y - 2 * s) ≤ 1 := rampUp_le_one _ _ _
        have hexp2 : Real.exp (2 * y) = (Real.exp y) ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; rfl
        have hsq : Real.exp (2 * y) ≤ (b + 1) ^ 2 := by
          rw [hexp2]; exact pow_le_pow_left₀ (Real.exp_pos y).le hy 2
        have hnn1 : 0 ≤ Real.exp (2 * y) * phiLo a b ε (Real.exp y) := mul_nonneg (Real.exp_pos _).le hphi_nn
        calc Real.exp (2 * y) * phiLo a b ε (Real.exp y) * chiLo ε (Real.exp y - 2 * s)
            ≤ Real.exp (2 * y) * phiLo a b ε (Real.exp y) * 1 := by gcongr
          _ ≤ Real.exp (2 * y) * 1 * 1 := by gcongr
          _ = Real.exp (2 * y) := by ring
          _ ≤ (b + 1) ^ 2 := hsq
      · push Not at hy
        have hzero : phiLo a b ε (Real.exp y) = 0 := by
          unfold phiLo; split_ifs
          · rw [rampDown_eq_zero (by linarith) (by linarith), mul_zero]
          · rfl
        simp only [hzero, mul_zero, zero_mul]
        positivity
    · positivity
  hsupp_y := fun i s y hy => by
    split_ifs
    · rw [Set.mem_Icc, not_and_or] at hy
      rcases hy with hlt | hgt
      · push Not at hlt
        have hexp : Real.exp y < 3 / 2 := by
          have := Real.exp_lt_exp.mpr hlt; rwa [Real.exp_log (by norm_num)] at this
        have hz : phiLo a b ε (Real.exp y) = 0 := by
          unfold phiLo; split_ifs
          · rw [rampUp_eq_zero (by linarith) (by linarith), zero_mul]
          · rfl
        simp [hz]
      · push Not at hgt
        have hexp : b + 1 < Real.exp y := by
          have := Real.exp_lt_exp.mpr hgt; rwa [Real.exp_log (by linarith)] at this
        have hz : phiLo a b ε (Real.exp y) = 0 := by
          unfold phiLo; split_ifs
          · rw [rampDown_eq_zero (by linarith) (by linarith), mul_zero]
          · rfl
        simp [hz]
    · rfl
  hsupp_s := fun i s y hs => by
    split_ifs
    · by_cases hy : Real.exp y ≤ b + 1
      · have hs' : b + 4 < s := lt_of_le_of_lt (le_max_right 4 (b + 4)) hs
        have hz : chiLo ε (Real.exp y - 2 * s) = 0 := rampUp_eq_zero hε0 (by linarith)
        simp [hz]
      · push Not at hy
        have hz : phiLo a b ε (Real.exp y) = 0 := by
          unfold phiLo; split_ifs
          · rw [rampDown_eq_zero (by linarith) (by linarith), mul_zero]
          · rfl
        simp [hz]
    · rfl

lemma f0_ind_le_sfHi {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (i : Bool) (s y : ℝ) :
    f0_ind a b j i s y ≤ (sfHi a b ha hab j ε hε0 hε).f i s y := by
  unfold f0_ind SmoothF0.f sfHi
  dsimp only
  split_ifs with h1 h2
  · apply ENNReal.ofReal_le_ofReal
    have hp1 : rampUp (a - ε) a (Real.exp y) = 1 := rampUp_eq_one (by linarith) h1.2.1.1
    have hp2 : rampDown b (b + ε) (Real.exp y) = 1 := rampDown_eq_one (by linarith) h1.2.1.2
    have hc : chiHi ε (Real.exp y - 2 * s) = 1 := rampUp_eq_one (by linarith) (by linarith [h1.2.2])
    simp [phiHi, hp1, hp2, hc]
  · exfalso; exact h2 h1.1
  · exact bot_le
  · exact bot_le

lemma sfLo_le_f0_ind {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool) {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε ≤ 1 / 4) (i : Bool) (s y : ℝ) :
    (sfLo a b ha hab j ε hε0 hε).f i s y ≤ f0_ind a b j i s y := by
  unfold f0_ind SmoothF0.f sfLo
  dsimp only
  by_cases hcond : i = j ∧ Real.exp y ∈ Set.Icc a b ∧ 2 * s < Real.exp y
  · rw [if_pos hcond.1, if_pos hcond]
    apply ENNReal.ofReal_le_ofReal
    have hphi_nn : 0 ≤ phiLo a b ε (Real.exp y) := by
      unfold phiLo; split_ifs
      · exact mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _)
      · exact le_rfl
    have hphi_le : phiLo a b ε (Real.exp y) ≤ 1 := by
      unfold phiLo; split_ifs
      · nlinarith [rampUp_nonneg a (a + ε) (Real.exp y), rampUp_le_one a (a + ε) (Real.exp y),
          rampDown_nonneg (b - ε) b (Real.exp y), rampDown_le_one (b - ε) b (Real.exp y)]
      · norm_num
    have hchi_le : chiLo ε (Real.exp y - 2 * s) ≤ 1 := rampUp_le_one _ _ _
    have hnn1 : 0 ≤ Real.exp (2 * y) * phiLo a b ε (Real.exp y) := mul_nonneg (Real.exp_pos _).le hphi_nn
    calc Real.exp (2 * y) * phiLo a b ε (Real.exp y) * chiLo ε (Real.exp y - 2 * s)
        ≤ Real.exp (2 * y) * phiLo a b ε (Real.exp y) * 1 := by gcongr
      _ ≤ Real.exp (2 * y) * 1 * 1 := by gcongr
      _ = Real.exp (2 * y) := by ring
  · rw [if_neg hcond]
    by_cases hij : i = j
    · rw [if_pos hij]
      have hzero : Real.exp (2 * y) * phiLo a b ε (Real.exp y) * chiLo ε (Real.exp y - 2 * s) = 0 := by
        by_cases hmem : Real.exp y ∈ Set.Icc a b
        · have h2s : Real.exp y ≤ 2 * s := by
            by_contra hlt; push Not at hlt; exact hcond ⟨hij, hmem, hlt⟩
          have hc : chiLo ε (Real.exp y - 2 * s) = 0 := rampUp_eq_zero hε0 (by linarith)
          rw [hc, mul_zero]
        · rw [Set.mem_Icc, not_and_or] at hmem
          have hp : phiLo a b ε (Real.exp y) = 0 := by
            unfold phiLo; split_ifs
            · rcases hmem with hlt | hgt
              · push Not at hlt; rw [rampUp_eq_zero (by linarith) hlt.le, zero_mul]
              · push Not at hgt; rw [rampDown_eq_zero (by linarith) hgt.le, mul_zero]
            · rfl
          rw [hp, mul_zero, zero_mul]
      rw [hzero, ENNReal.ofReal_zero]
    · rw [if_neg hij, ENNReal.ofReal_zero]

/-! ### Section 5.3: Change of Variables `r = exp y` and `pairPsi` Limit -/

lemma lintegral_exp_subst (φ χ : ℝ → ℝ) (s : ℝ) :
    ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (2 * y) * φ (Real.exp y) * χ (Real.exp y - 2 * s)) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * φ r * χ (r - 2 * s)) := by
  have himg : Real.exp '' Set.univ = Set.Ioi (0 : ℝ) := Set.image_univ.trans Real.range_exp
  rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ
    (fun y _ => (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn]
  rw [Measure.restrict_univ]
  refine lintegral_congr fun y => ?_
  rw [abs_of_pos (Real.exp_pos y), ← ENNReal.ofReal_mul (Real.exp_pos y).le]
  congr 1
  have hexp2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by rw [two_mul, Real.exp_add]
  rw [hexp2]; ring

noncomputable def targetInt (a b : ℝ) (j : Bool) : ℝ :=
  ∫ r in a..b, if j then (max 0 (r - 2)) ^ 2 / 2 else max 0 r * max 0 (r / 2 - 2)

lemma psiT_le_one (s : ℝ) : psiT s ≤ 1 := by
  unfold psiT
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  have : 0 ≤ 1 / s ^ 2 := by positivity
  linarith

lemma tendsto_pairPsi_approx {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool)
    (φ χ : ℕ → ℝ → ℝ)
    (hφ_cont : ∀ k, Continuous (φ k)) (hχ_cont : ∀ k, Continuous (χ k))
    (hφ_nn : ∀ k r, 0 ≤ φ k r) (hφ_le : ∀ k r, φ k r ≤ 1)
    (_hχ_nn : ∀ k d, 0 ≤ χ k d) (hχ_le : ∀ k d, χ k d ≤ 1)
    (hφ_supp : ∀ k r, r ∉ Set.Icc (3 / 2 : ℝ) (b + 1) → φ k r = 0)
    (hχ_supp : ∀ k d, d ≤ -1 → χ k d = 0)
    (hφ_lim : ∀ r, r ≠ a → r ≠ b →
      Tendsto (fun k => φ k r) atTop (𝓝 (if r ∈ Set.Icc a b then (1 : ℝ) else 0)))
    (hχ_lim : ∀ d, d ≠ 0 →
      Tendsto (fun k => χ k d) atTop (𝓝 (if 0 < d then (1 : ℝ) else 0))) :
    Tendsto (fun k => pairPsi (fun i s =>
      ∫⁻ y : ℝ, if i = j then ENNReal.ofReal (Real.exp (2 * y) * φ k (Real.exp y) * χ k (Real.exp y - 2 * s)) else 0))
      atTop (𝓝 (ENNReal.ofReal (targetInt a b j))) := by
  have hae_ab : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))), r ≠ a ∧ r ≠ b := by
    refine ae_restrict_of_ae ?_
    have hzero : volume ({a, b} : Set ℝ) = 0 := by
      rw [Set.insert_eq]
      exact measure_union_null Real.volume_singleton Real.volume_singleton
    have hcomp : ({r : ℝ | r ≠ a ∧ r ≠ b}ᶜ : Set ℝ) = {a, b} := by
      ext r; simp [or_iff_not_imp_left]
    exact MeasureTheory.mem_ae_iff.mpr (by rw [hcomp]; exact hzero)
  have hS_bd : ∀ k r, r ∈ Set.Icc (3 / 2 : ℝ) (b + 1) → ∀ s, b + 2 < s → χ k (r - 2 * s) = 0 := by
    intro k r hr s hs
    exact hχ_supp k (r - 2 * s) (by linarith [hr.2])
  cases j
  · -- Case `j = false`
    have hsimp : ∀ k, pairPsi (fun i s =>
        ∫⁻ y : ℝ, if i = false then ENNReal.ofReal (Real.exp (2 * y) * φ k (Real.exp y) * χ k (Real.exp y - 2 * s)) else 0) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * φ k r) *
          ∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s)) := by
      intro k
      unfold pairPsi
      simp only [↓reduceIte, Bool.true_eq_false, lintegral_zero, mul_zero, add_zero]
      have h1 : ∀ s : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (2 * y) * φ k (Real.exp y) * χ k (Real.exp y - 2 * s))) =
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * φ k r * χ k (r - 2 * s)) :=
        fun s => lintegral_exp_subst (φ k) (χ k) s
      simp_rw [h1]
      have hmeas2 : Measurable (Function.uncurry fun s r : ℝ => ENNReal.ofReal (r * φ k r * χ k (r - 2 * s))) :=
        ENNReal.measurable_ofReal.comp
          (((measurable_snd.mul ((hφ_cont k).measurable.comp measurable_snd)).mul
            ((hχ_cont k).measurable.comp (measurable_snd.sub (measurable_const.mul measurable_fst)))))
      rw [MeasureTheory.lintegral_lintegral_swap hmeas2.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ici fun s _ => ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (le_of_lt hr) (hφ_nn k r))]
    simp_rw [hsimp]
    -- Outer DCT over `Set.Ioi 0`
    let bd : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (3 / 2 : ℝ) (b + 1)) (fun _ => ENNReal.ofReal ((b + 1) * b))
    have hbd_ne : (∫⁻ r in Set.Ioi (0 : ℝ), bd r) ≠ ∞ := ne_of_lt <|
      calc ∫⁻ r in Set.Ioi (0 : ℝ), bd r
          ≤ ∫⁻ r, bd r := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ENNReal.ofReal ((b + 1) * b) * volume (Set.Icc (3 / 2 : ℝ) (b + 1)) :=
            lintegral_indicator_const measurableSet_Icc _
        _ < ∞ := by
            rw [Real.volume_Icc]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hmeas_out : ∀ k, Measurable (fun r : ℝ =>
        ENNReal.ofReal (r * φ k r) * ∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))) := fun k => by
      refine (ENNReal.measurable_ofReal.comp (measurable_id.mul (hφ_cont k).measurable)).mul ?_
      exact Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ici (2 : ℝ)))
        (f := fun p : ℝ × ℝ => ENNReal.ofReal (χ k (p.1 - 2 * p.2)))
        (ENNReal.measurable_ofReal.comp ((hχ_cont k).measurable.comp (measurable_fst.sub (measurable_const.mul measurable_snd))))
    have hle_bd : ∀ k, ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ENNReal.ofReal (r * φ k r) * (∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))) ≤ bd r := by
      intro k
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_
      by_cases hmem : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1)
      · dsimp only [bd]; rw [Set.indicator_of_mem hmem]
        have hinner : (∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))) ≤ ENNReal.ofReal b := by
          have hsub : (∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))) ≤
              ∫⁻ s in Set.Icc (2 : ℝ) (b + 2), 1 := by
            rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Icc]
            refine lintegral_mono fun s => ?_
            by_cases hs2 : (2 : ℝ) ≤ s
            · rw [Set.indicator_of_mem (show s ∈ Set.Ici (2 : ℝ) from hs2)]
              by_cases hsb : s ≤ b + 2
              · rw [Set.indicator_of_mem (show s ∈ Set.Icc (2 : ℝ) (b + 2) from ⟨hs2, hsb⟩)]
                rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hχ_le k _)
              · push Not at hsb
                rw [hS_bd k r hmem s hsb, ENNReal.ofReal_zero]; exact bot_le
            · rw [Set.indicator_of_notMem (show s ∉ Set.Ici (2 : ℝ) from hs2)]; exact bot_le
          calc ∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))
              ≤ ∫⁻ _ in Set.Icc (2 : ℝ) (b + 2), (1 : ℝ≥0∞) := hsub
            _ = ENNReal.ofReal b := by rw [setLIntegral_const, one_mul, Real.volume_Icc]; congr 1; ring
        have h1 : ENNReal.ofReal (r * φ k r) ≤ ENNReal.ofReal (b + 1) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [hmem.1, hmem.2, hφ_nn k r, hφ_le k r]
        calc ENNReal.ofReal (r * φ k r) * (∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s)))
            ≤ ENNReal.ofReal (b + 1) * ENNReal.ofReal b := mul_le_mul' h1 hinner
          _ = ENNReal.ofReal ((b + 1) * b) := (ENNReal.ofReal_mul (by linarith)).symm
      · rw [hφ_supp k r hmem, mul_zero, ENNReal.ofReal_zero, zero_mul]; exact bot_le
    have hpt : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Tendsto (fun k => ENNReal.ofReal (r * φ k r) * ∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s)))
          atTop (𝓝 (if r ∈ Set.Icc a b then ENNReal.ofReal (max 0 r * max 0 (r / 2 - 2)) else 0)) := by
      filter_upwards [hae_ab, ae_restrict_mem measurableSet_Ioi] with r ⟨hra, hrb⟩ hr0
      rw [Set.mem_Ioi] at hr0
      by_cases hmem : r ∈ Set.Icc a b
      · rw [if_pos hmem]
        have hφ1 : Tendsto (fun k => ENNReal.ofReal (r * φ k r)) atTop (𝓝 (ENNReal.ofReal r)) := by
          have h1 := ((hφ_lim r hra hrb).const_mul r)
          simp only [hmem, ↓reduceIte, mul_one] at h1
          exact (ENNReal.continuous_ofReal.tendsto r).comp h1
        -- Inner DCT over `Set.Ici 2`
        have hmem_big : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1) := ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        have hinner_lim : Tendsto (fun k => ∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s)))
            atTop (𝓝 (ENNReal.ofReal (max 0 (r / 2 - 2)))) := by
          let bdi : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (2 : ℝ) (b + 2)) (fun _ => 1)
          have hbdi_ne : (∫⁻ s in Set.Ici (2 : ℝ), bdi s) ≠ ∞ := ne_of_lt <|
            calc ∫⁻ s in Set.Ici (2 : ℝ), bdi s
                ≤ ∫⁻ s, bdi s := lintegral_mono' Measure.restrict_le_self le_rfl
              _ = 1 * volume (Set.Icc (2 : ℝ) (b + 2)) := lintegral_indicator_const measurableSet_Icc 1
              _ < ∞ := by rw [one_mul, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
          have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Ici (2 : ℝ))), s ≠ r / 2 := by
            refine ae_restrict_of_ae ?_
            exact MeasureTheory.mem_ae_iff.mpr (by simp [Real.volume_singleton])
          have hconv := MeasureTheory.tendsto_lintegral_of_dominated_convergence
            (μ := volume.restrict (Set.Ici (2 : ℝ)))
            (F := fun k s => ENNReal.ofReal (χ k (r - 2 * s)))
            (f := fun s => if 2 * s < r then (1 : ℝ≥0∞) else 0)
            (bound := bdi)
            (fun k => ENNReal.measurable_ofReal.comp ((hχ_cont k).measurable.comp (measurable_const.sub (measurable_const.mul measurable_id))))
            (fun k => ae_restrict_of_forall_mem measurableSet_Ici fun s hs => by
              dsimp only [bdi]
              by_cases hsb : s ≤ b + 2
              · rw [Set.indicator_of_mem (show s ∈ Set.Icc (2 : ℝ) (b + 2) from ⟨hs, hsb⟩)]
                rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hχ_le k _)
              · push Not at hsb
                rw [hS_bd k r hmem_big s hsb, ENNReal.ofReal_zero]; exact bot_le)
            hbdi_ne
            (by
              filter_upwards [hae_s] with s hs
              have hne : r - 2 * s ≠ 0 := by intro heq; apply hs; linarith
              have hlim := (ENNReal.continuous_ofReal.tendsto _).comp (hχ_lim (r - 2 * s) hne)
              have hiff : (0 < r - 2 * s) ↔ (2 * s < r) := by constructor <;> intro h <;> linarith
              simpa [Function.comp_def, hiff, apply_ite ENNReal.ofReal] using hlim)
          have hval : (∫⁻ s in Set.Ici (2 : ℝ), if 2 * s < r then (1 : ℝ≥0∞) else 0) =
              ENNReal.ofReal (max 0 (r / 2 - 2)) := by
            have hEq : (∫⁻ s in Set.Ici (2 : ℝ), if 2 * s < r then (1 : ℝ≥0∞) else 0) =
                volume (Set.Ico (2 : ℝ) (r / 2)) := by
              rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator_one measurableSet_Ico]
              refine lintegral_congr fun s => ?_
              by_cases hs : (2 : ℝ) ≤ s
              · rw [Set.indicator_of_mem (show s ∈ Set.Ici (2 : ℝ) from hs)]
                by_cases hlt : 2 * s < r
                · rw [if_pos hlt, Set.indicator_of_mem (show s ∈ Set.Ico (2 : ℝ) (r / 2) from ⟨hs, by linarith⟩)]; rfl
                · rw [if_neg hlt, Set.indicator_of_notMem (by simp only [Set.mem_Ico, not_and_or]; right; linarith)]
              · rw [Set.indicator_of_notMem (show s ∉ Set.Ici (2 : ℝ) from hs),
                  Set.indicator_of_notMem (by simp only [Set.mem_Ico, not_and_or]; left; exact hs)]
            rw [hEq, Real.volume_Ico]
            by_cases hr4 : 0 ≤ r / 2 - 2
            · rw [max_eq_right hr4]
            · push Not at hr4; rw [max_eq_left hr4.le, ENNReal.ofReal_of_nonpos hr4.le, ENNReal.ofReal_zero]
          rwa [hval] at hconv
        have hmul := ENNReal.Tendsto.mul hφ1 (Or.inr ENNReal.ofReal_ne_top) hinner_lim (Or.inr ENNReal.ofReal_ne_top)
        have heq : ENNReal.ofReal r * ENNReal.ofReal (max 0 (r / 2 - 2)) =
            ENNReal.ofReal (max 0 r * max 0 (r / 2 - 2)) := by
          rw [← ENNReal.ofReal_mul (le_of_lt hr0), max_eq_right (le_of_lt hr0)]
        rwa [heq] at hmul
      · rw [if_neg hmem]
        by_cases hmem_big : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1)
        · have hφ0 : Tendsto (fun k => ENNReal.ofReal (r * φ k r)) atTop (𝓝 0) := by
            have h1 := ((hφ_lim r hra hrb).const_mul r)
            simp only [hmem, ↓reduceIte, mul_zero] at h1
            simpa [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
          have hbd_in : ∀ k, (∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))) ≤ ENNReal.ofReal b := fun k => by
            have hsub : (∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))) ≤
                ∫⁻ _ in Set.Icc (2 : ℝ) (b + 2), (1 : ℝ≥0∞) := by
              rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Icc]
              refine lintegral_mono fun s => ?_
              by_cases hs2 : (2 : ℝ) ≤ s
              · rw [Set.indicator_of_mem (show s ∈ Set.Ici (2 : ℝ) from hs2)]
                by_cases hsb : s ≤ b + 2
                · rw [Set.indicator_of_mem (show s ∈ Set.Icc (2 : ℝ) (b + 2) from ⟨hs2, hsb⟩)]
                  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hχ_le k _)
                · push Not at hsb
                  rw [hS_bd k r hmem_big s hsb, ENNReal.ofReal_zero]; exact bot_le
              · rw [Set.indicator_of_notMem (show s ∉ Set.Ici (2 : ℝ) from hs2)]; exact bot_le
            calc ∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))
                ≤ ∫⁻ _ in Set.Icc (2 : ℝ) (b + 2), (1 : ℝ≥0∞) := hsub
              _ = ENNReal.ofReal b := by rw [setLIntegral_const, one_mul, Real.volume_Icc]; congr 1; ring
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using ENNReal.Tendsto.mul_const (b := ENNReal.ofReal b) hφ0 (Or.inr ENNReal.ofReal_ne_top))
            (fun _ => bot_le) (fun k => mul_le_mul' le_rfl (hbd_in k))
        · have hconst0 : (fun k => ENNReal.ofReal (r * φ k r) * ∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s))) =
              fun _ => 0 := by ext k; rw [hφ_supp k r hmem_big, mul_zero, ENNReal.ofReal_zero, zero_mul]
          rw [hconst0]; exact tendsto_const_nhds
    have hlim := MeasureTheory.tendsto_lintegral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun k r => ENNReal.ofReal (r * φ k r) * ∫⁻ s in Set.Ici (2 : ℝ), ENNReal.ofReal (χ k (r - 2 * s)))
      (f := fun r => if r ∈ Set.Icc a b then ENNReal.ofReal (max 0 r * max 0 (r / 2 - 2)) else 0)
      (bound := bd) hmeas_out hle_bd hbd_ne hpt
    -- Compute the limit integral
    have hval : (∫⁻ r in Set.Ioi (0 : ℝ), if r ∈ Set.Icc a b then ENNReal.ofReal (max 0 r * max 0 (r / 2 - 2)) else 0) =
        ENNReal.ofReal (targetInt a b false) := by
      have hEq1 : (∫⁻ r in Set.Ioi (0 : ℝ), if r ∈ Set.Icc a b then ENNReal.ofReal (max 0 r * max 0 (r / 2 - 2)) else 0) =
          ∫⁻ r in Set.Icc a b, ENNReal.ofReal (max 0 r * max 0 (r / 2 - 2)) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun r => ?_
        by_cases hmem : r ∈ Set.Icc a b
        · have hr0 : r ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; linarith [hmem.1]
          rw [Set.indicator_of_mem hr0, if_pos hmem, Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]
          by_cases hr0 : r ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hr0, if_neg hmem]
          · rw [Set.indicator_of_notMem hr0]
      rw [hEq1, ← setLIntegral_congr Ioc_ae_eq_Icc]
      unfold targetInt
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [intervalIntegral.integral_of_le hab]
      have hcont : Continuous (fun r : ℝ => max 0 r * max 0 (r / 2 - 2)) :=
        (continuous_const.max continuous_id).mul (continuous_const.max ((continuous_id.div_const 2).sub continuous_const))
      have hint : IntegrableOn (fun r : ℝ => max 0 r * max 0 (r / 2 - 2)) (Set.Ioc a b) volume :=
        (hcont.integrableOn_Icc (a := a) (b := b)).mono_set Set.Ioc_subset_Icc_self
      exact (ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun r => mul_nonneg (le_max_left 0 r) (le_max_left 0 _))).symm
    rwa [hval] at hlim
  · -- Case `j = true`
    have hsimp : ∀ k, pairPsi (fun i s =>
        ∫⁻ y : ℝ, if i = true then ENNReal.ofReal (Real.exp (2 * y) * φ k (Real.exp y) * χ k (Real.exp y - 2 * s)) else 0) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * φ k r) *
          ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s)) := by
      intro k
      unfold pairPsi
      simp only [Bool.false_eq_true, ↓reduceIte, lintegral_zero, zero_add]
      have h1 : ∀ s : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (2 * y) * φ k (Real.exp y) * χ k (Real.exp y - 2 * s))) =
          ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * φ k r * χ k (r - 2 * s)) :=
        fun s => lintegral_exp_subst (φ k) (χ k) s
      simp_rw [h1]
      have h2 : ∀ s : ℝ, psiT s * (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r * φ k r * χ k (r - 2 * s))) =
          ∫⁻ r in Set.Ioi (0 : ℝ), psiT s * ENNReal.ofReal (r * φ k r * χ k (r - 2 * s)) :=
        fun s => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      simp_rw [h2]
      have hmeas2 : Measurable (Function.uncurry fun s r : ℝ => psiT s * ENNReal.ofReal (r * φ k r * χ k (r - 2 * s))) :=
        (measurable_psiT.comp measurable_fst).mul
          (ENNReal.measurable_ofReal.comp
            ((measurable_snd.mul ((hφ_cont k).measurable.comp measurable_snd)).mul
              ((hχ_cont k).measurable.comp (measurable_snd.sub (measurable_const.mul measurable_fst)))))
      rw [MeasureTheory.lintegral_lintegral_swap hmeas2.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ici fun s _ => ?_
      rw [mul_left_comm, ← ENNReal.ofReal_mul (mul_nonneg (le_of_lt hr) (hφ_nn k r))]
    simp_rw [hsimp]
    -- Outer DCT over `Set.Ioi 0`
    let bd : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (3 / 2 : ℝ) (b + 1)) (fun _ => ENNReal.ofReal ((b + 1) ^ 2))
    have hbd_ne : (∫⁻ r in Set.Ioi (0 : ℝ), bd r) ≠ ∞ := ne_of_lt <|
      calc ∫⁻ r in Set.Ioi (0 : ℝ), bd r
          ≤ ∫⁻ r, bd r := lintegral_mono' Measure.restrict_le_self le_rfl
        _ = ENNReal.ofReal ((b + 1) ^ 2) * volume (Set.Icc (3 / 2 : ℝ) (b + 1)) :=
            lintegral_indicator_const measurableSet_Icc _
        _ < ∞ := by
            rw [Real.volume_Icc]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hmeas_out : ∀ k, Measurable (fun r : ℝ =>
        ENNReal.ofReal (r * φ k r) * ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s))) := fun k => by
      refine (ENNReal.measurable_ofReal.comp (measurable_id.mul (hφ_cont k).measurable)).mul ?_
      exact Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ici (1 : ℝ)))
        (f := fun p : ℝ × ℝ => psiT p.2 * ENNReal.ofReal (χ k (p.1 - 2 * p.2)))
        ((measurable_psiT.comp measurable_snd).mul
          (ENNReal.measurable_ofReal.comp ((hχ_cont k).measurable.comp (measurable_fst.sub (measurable_const.mul measurable_snd)))))
    have hinner_bd : ∀ k r, r ∈ Set.Icc (3 / 2 : ℝ) (b + 1) →
        (∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s))) ≤ ENNReal.ofReal (b + 1) := by
      intro k r hmem
      have hsub : (∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s))) ≤
          ∫⁻ _ in Set.Icc (1 : ℝ) (b + 2), (1 : ℝ≥0∞) := by
        rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_mono fun s => ?_
        by_cases hs1 : (1 : ℝ) ≤ s
        · rw [Set.indicator_of_mem (show s ∈ Set.Ici (1 : ℝ) from hs1)]
          by_cases hsb : s ≤ b + 2
          · rw [Set.indicator_of_mem (show s ∈ Set.Icc (1 : ℝ) (b + 2) from ⟨hs1, hsb⟩)]
            calc psiT s * ENNReal.ofReal (χ k (r - 2 * s))
                ≤ 1 * ENNReal.ofReal 1 := mul_le_mul' (psiT_le_one s) (ENNReal.ofReal_le_ofReal (hχ_le k _))
              _ = 1 := by simp
          · push Not at hsb
            rw [hS_bd k r hmem s hsb, ENNReal.ofReal_zero, mul_zero]; exact bot_le
        · rw [Set.indicator_of_notMem (show s ∉ Set.Ici (1 : ℝ) from hs1)]; exact bot_le
      calc ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s))
          ≤ ∫⁻ _ in Set.Icc (1 : ℝ) (b + 2), (1 : ℝ≥0∞) := hsub
        _ = ENNReal.ofReal (b + 1) := by rw [setLIntegral_const, one_mul, Real.volume_Icc]; congr 1; ring
    have hle_bd : ∀ k, ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        ENNReal.ofReal (r * φ k r) * (∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s))) ≤ bd r := by
      intro k
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun r _ => ?_
      by_cases hmem : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1)
      · dsimp only [bd]; rw [Set.indicator_of_mem hmem]
        have h1 : ENNReal.ofReal (r * φ k r) ≤ ENNReal.ofReal (b + 1) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [hmem.1, hmem.2, hφ_nn k r, hφ_le k r]
        calc ENNReal.ofReal (r * φ k r) * (∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s)))
            ≤ ENNReal.ofReal (b + 1) * ENNReal.ofReal (b + 1) := mul_le_mul' h1 (hinner_bd k r hmem)
          _ = ENNReal.ofReal ((b + 1) ^ 2) := by rw [← ENNReal.ofReal_mul (by linarith), sq]
      · rw [hφ_supp k r hmem, mul_zero, ENNReal.ofReal_zero, zero_mul]; exact bot_le
    have hpt : ∀ᵐ r ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        Tendsto (fun k => ENNReal.ofReal (r * φ k r) * ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s)))
          atTop (𝓝 (if r ∈ Set.Icc a b then ENNReal.ofReal ((max 0 (r - 2)) ^ 2 / 2) else 0)) := by
      filter_upwards [hae_ab, ae_restrict_mem measurableSet_Ioi] with r ⟨hra, hrb⟩ hr0
      rw [Set.mem_Ioi] at hr0
      by_cases hmem : r ∈ Set.Icc a b
      · rw [if_pos hmem]
        have hr2 : (2 : ℝ) ≤ r := le_trans ha hmem.1
        have hφ1 : Tendsto (fun k => ENNReal.ofReal (r * φ k r)) atTop (𝓝 (ENNReal.ofReal r)) := by
          have h1 := ((hφ_lim r hra hrb).const_mul r)
          simp only [hmem, ↓reduceIte, mul_one] at h1
          exact (ENNReal.continuous_ofReal.tendsto r).comp h1
        have hmem_big : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1) := ⟨by linarith, by linarith [hmem.2]⟩
        have hinner_lim : Tendsto (fun k => ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s)))
            atTop (𝓝 (ENNReal.ofReal ((r / 2 + (r / 2)⁻¹) - (1 + 1⁻¹)))) := by
          let bdi : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (1 : ℝ) (b + 2)) (fun _ => 1)
          have hbdi_ne : (∫⁻ s in Set.Ici (1 : ℝ), bdi s) ≠ ∞ := ne_of_lt <|
            calc ∫⁻ s in Set.Ici (1 : ℝ), bdi s
                ≤ ∫⁻ s, bdi s := lintegral_mono' Measure.restrict_le_self le_rfl
              _ = 1 * volume (Set.Icc (1 : ℝ) (b + 2)) := lintegral_indicator_const measurableSet_Icc 1
              _ < ∞ := by rw [one_mul, Real.volume_Icc]; exact ENNReal.ofReal_lt_top
          have hae_s : ∀ᵐ s ∂(volume.restrict (Set.Ici (1 : ℝ))), s ≠ r / 2 := by
            refine ae_restrict_of_ae ?_
            exact MeasureTheory.mem_ae_iff.mpr (by simp [Real.volume_singleton])
          have hconv := MeasureTheory.tendsto_lintegral_of_dominated_convergence
            (μ := volume.restrict (Set.Ici (1 : ℝ)))
            (F := fun k s => psiT s * ENNReal.ofReal (χ k (r - 2 * s)))
            (f := fun s => psiT s * (if 2 * s < r then (1 : ℝ≥0∞) else 0))
            (bound := bdi)
            (fun k => measurable_psiT.mul
              (ENNReal.measurable_ofReal.comp ((hχ_cont k).measurable.comp (measurable_const.sub (measurable_const.mul measurable_id)))))
            (fun k => ae_restrict_of_forall_mem measurableSet_Ici fun s hs => by
              dsimp only [bdi]
              by_cases hsb : s ≤ b + 2
              · rw [Set.indicator_of_mem (show s ∈ Set.Icc (1 : ℝ) (b + 2) from ⟨hs, hsb⟩)]
                calc psiT s * ENNReal.ofReal (χ k (r - 2 * s))
                    ≤ 1 * ENNReal.ofReal 1 := mul_le_mul' (psiT_le_one s) (ENNReal.ofReal_le_ofReal (hχ_le k _))
                  _ = 1 := by simp
              · push Not at hsb
                rw [hS_bd k r hmem_big s hsb, ENNReal.ofReal_zero, mul_zero]; exact bot_le)
            hbdi_ne
            (by
              filter_upwards [hae_s] with s hs
              have hne : r - 2 * s ≠ 0 := by intro heq; apply hs; linarith
              have hlim := (ENNReal.continuous_ofReal.tendsto _).comp (hχ_lim (r - 2 * s) hne)
              have hiff : (0 < r - 2 * s) ↔ (2 * s < r) := by constructor <;> intro h <;> linarith
              have hlim' : Tendsto (fun k => ENNReal.ofReal (χ k (r - 2 * s))) atTop (𝓝 (if 2 * s < r then (1 : ℝ≥0∞) else 0)) := by
                simpa [Function.comp_def, hiff, apply_ite ENNReal.ofReal] using hlim
              exact ENNReal.Tendsto.const_mul hlim' (Or.inr ENNReal.ofReal_ne_top))
          have hval : (∫⁻ s in Set.Ici (1 : ℝ), psiT s * (if 2 * s < r then (1 : ℝ≥0∞) else 0)) =
              ENNReal.ofReal ((r / 2 + (r / 2)⁻¹) - (1 + 1⁻¹)) := by
            have hEq : (∫⁻ s in Set.Ici (1 : ℝ), psiT s * (if 2 * s < r then (1 : ℝ≥0∞) else 0)) =
                ∫⁻ s in Set.Ico (1 : ℝ) (r / 2), psiT s := by
              rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ico]
              refine lintegral_congr fun s => ?_
              by_cases hs : (1 : ℝ) ≤ s
              · rw [Set.indicator_of_mem (show s ∈ Set.Ici (1 : ℝ) from hs)]
                by_cases hlt : 2 * s < r
                · rw [if_pos hlt, mul_one, Set.indicator_of_mem (show s ∈ Set.Ico (1 : ℝ) (r / 2) from ⟨hs, by linarith⟩)]
                · rw [if_neg hlt, mul_zero, Set.indicator_of_notMem (by simp only [Set.mem_Ico, not_and_or]; right; linarith)]
              · rw [Set.indicator_of_notMem (show s ∉ Set.Ici (1 : ℝ) from hs),
                  Set.indicator_of_notMem (by simp only [Set.mem_Ico, not_and_or]; left; exact hs)]
            rw [hEq, setLIntegral_congr Ico_ae_eq_Icc, lintegral_psiT_Icc le_rfl (by linarith)]
          rwa [hval] at hconv
        have hmul := ENNReal.Tendsto.mul hφ1 (Or.inr ENNReal.ofReal_ne_top) hinner_lim (Or.inr ENNReal.ofReal_ne_top)
        have heq : ENNReal.ofReal r * ENNReal.ofReal ((r / 2 + (r / 2)⁻¹) - (1 + 1⁻¹)) =
            ENNReal.ofReal ((max 0 (r - 2)) ^ 2 / 2) := by
          rw [← ENNReal.ofReal_mul (le_of_lt hr0), max_eq_right (by linarith)]
          congr 1; field_simp; ring
        rwa [heq] at hmul
      · rw [if_neg hmem]
        by_cases hmem_big : r ∈ Set.Icc (3 / 2 : ℝ) (b + 1)
        · have hφ0 : Tendsto (fun k => ENNReal.ofReal (r * φ k r)) atTop (𝓝 0) := by
            have h1 := ((hφ_lim r hra hrb).const_mul r)
            simp only [hmem, ↓reduceIte, mul_zero] at h1
            simpa [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h1
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (by simpa using ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (b + 1)) hφ0 (Or.inr ENNReal.ofReal_ne_top))
            (fun _ => bot_le) (fun k => mul_le_mul' le_rfl (hinner_bd k r hmem_big))
        · have hconst0 : (fun k => ENNReal.ofReal (r * φ k r) * ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s))) =
              fun _ => 0 := by ext k; rw [hφ_supp k r hmem_big, mul_zero, ENNReal.ofReal_zero, zero_mul]
          rw [hconst0]; exact tendsto_const_nhds
    have hlim := MeasureTheory.tendsto_lintegral_of_dominated_convergence
      (μ := volume.restrict (Set.Ioi (0 : ℝ)))
      (F := fun k r => ENNReal.ofReal (r * φ k r) * ∫⁻ s in Set.Ici (1 : ℝ), psiT s * ENNReal.ofReal (χ k (r - 2 * s)))
      (f := fun r => if r ∈ Set.Icc a b then ENNReal.ofReal ((max 0 (r - 2)) ^ 2 / 2) else 0)
      (bound := bd) hmeas_out hle_bd hbd_ne hpt
    have hval : (∫⁻ r in Set.Ioi (0 : ℝ), if r ∈ Set.Icc a b then ENNReal.ofReal ((max 0 (r - 2)) ^ 2 / 2) else 0) =
        ENNReal.ofReal (targetInt a b true) := by
      have hEq1 : (∫⁻ r in Set.Ioi (0 : ℝ), if r ∈ Set.Icc a b then ENNReal.ofReal ((max 0 (r - 2)) ^ 2 / 2) else 0) =
          ∫⁻ r in Set.Icc a b, ENNReal.ofReal ((max 0 (r - 2)) ^ 2 / 2) := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Icc]
        refine lintegral_congr fun r => ?_
        by_cases hmem : r ∈ Set.Icc a b
        · have hr0 : r ∈ Set.Ioi (0 : ℝ) := by simp only [Set.mem_Ioi]; linarith [hmem.1]
          rw [Set.indicator_of_mem hr0, if_pos hmem, Set.indicator_of_mem hmem]
        · rw [Set.indicator_of_notMem hmem]
          by_cases hr0 : r ∈ Set.Ioi (0 : ℝ)
          · rw [Set.indicator_of_mem hr0, if_neg hmem]
          · rw [Set.indicator_of_notMem hr0]
      rw [hEq1, ← setLIntegral_congr Ioc_ae_eq_Icc]
      unfold targetInt
      simp only [↓reduceIte]
      rw [intervalIntegral.integral_of_le hab]
      have hcont : Continuous (fun r : ℝ => (max 0 (r - 2)) ^ 2 / 2) :=
        (((continuous_const.max (continuous_id.sub continuous_const)).pow 2).div_const 2)
      have hint : IntegrableOn (fun r : ℝ => (max 0 (r - 2)) ^ 2 / 2) (Set.Ioc a b) volume :=
        (hcont.integrableOn_Icc (a := a) (b := b)).mono_set Set.Ioc_subset_Icc_self
      exact (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun r => by positivity)).symm
    rwa [hval] at hlim

/-! ### Section 5.4: Final Limit Theorem for All `a ≤ b` -/

lemma exp_gamma_div_M_val :
    Real.exp Real.eulerMascheroniConstant / M_val =
      (3 / 16) * (hitTotal false 2 Set.univ).toReal / (∫ x, x ∂muRen) := by
  unfold M_val
  have hu2 : (hitTotal false 2 Set.univ).toReal ≠ 0 :=
    (ENNReal.toReal_pos hitTotal_false_two_pos.ne' hitTotal_false_two_ne_top).ne'
  have hmu : (∫ x, x ∂muRen) ≠ 0 := integral_muRen_pos.ne'
  have hexp : Real.exp Real.eulerMascheroniConstant ≠ 0 := (Real.exp_pos _).ne'
  field_simp

lemma tendsto_main_ge_two
    (hRen : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℕ → Measure ℝ),
      P 0 = Measure.dirac 0 → (∀ n, P (n + 1) = (P n).conv μ) →
      (∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k * r} ≠ 1) →
      MemLp id 2 μ → 0 < (∫ x, x ∂μ) →
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂μ) < 1 →
      ((∀ H : ℝ → ℝ, Continuous H →
        (∑' k : ℤ, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1), ‖H x‖ₑ) ≠ ∞ →
        Tendsto (fun y : ℝ => ∑' n : ℕ, ∫ s, H (y - s) ∂P n)
          atTop (𝓝 ((∫ x, H x) / (∫ x, x ∂μ)))) ∧
       ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Set.Icc y (y + ell)) ≤ ENNReal.ofReal C))
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) (j : Bool) (U R : ℝ → ℝ)
    (hU : Tendsto U atTop atTop) (hRU : Tendsto (fun z => R z / U z) atTop (𝓝 2)) :
    Tendsto (fun z => ENNReal.ofReal ((U z) ^ 2) * (∑' n : ℕ, q a b j n false (R z / U z) (R z))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant / M_val * targetInt a b j))) := by
  have hR_top : Tendsto R atTop atTop := by
    have hmul : Tendsto (fun z => (R z / U z) * U z) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop (by norm_num) hRU hU
    refine hmul.congr' ?_
    filter_upwards [hU.eventually_gt_atTop 0] with z hz
    exact div_mul_cancel₀ (R z) hz.ne'
  have hlogR_top : Tendsto (fun z => Real.log (R z)) atTop atTop :=
    Real.tendsto_log_atTop.comp hR_top
  have hUR_sq : Tendsto (fun z => ENNReal.ofReal ((U z / R z) ^ 2)) atTop (𝓝 (ENNReal.ofReal (1 / 4))) := by
    have hinv : Tendsto (fun z => (R z / U z)⁻¹) atTop (𝓝 (2 : ℝ)⁻¹) := hRU.inv₀ (by norm_num)
    have hsq : Tendsto (fun z => (U z / R z) ^ 2) atTop (𝓝 (1 / 4 : ℝ)) := by
      have h1 := hinv.pow 2
      have hEq : (fun z => ((R z / U z)⁻¹) ^ 2) = fun z => (U z / R z) ^ 2 := by
        ext z; rw [inv_div]
      rw [hEq] at h1
      simpa [show ((2 : ℝ)⁻¹) ^ 2 = 1 / 4 by norm_num] using h1
    exact (ENNReal.continuous_ofReal.tendsto (1 / 4)).comp hsq
  -- Rewrite LHS eventually as `ENNReal.ofReal ((U z / R z) ^ 2) * F_total (f0_ind a b j) false (R z / U z) (log (R z))`
  let g : ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal ((U z) ^ 2) * (∑' n : ℕ, q a b j n false (R z / U z) (R z))
  have hg_ev : ∀ᶠ z in atTop,
      g z = ENNReal.ofReal ((U z / R z) ^ 2) * F_total (f0_ind a b j) false (R z / U z) (Real.log (R z)) := by
    filter_upwards [hR_top.eventually_gt_atTop 0,
      hRU.eventually (eventually_gt_nhds (show (3 / 2 : ℝ) < 2 by norm_num))] with z hRz hs
    dsimp only [g, F_total]
    have hR2 : (R z) ^ 2 = Real.exp (2 * Real.log (R z)) := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hRz, Real.rpow_two]
    have hfactor : ENNReal.ofReal ((U z) ^ 2) = ENNReal.ofReal ((U z / R z) ^ 2) * ENNReal.ofReal (Real.exp (2 * Real.log (R z))) := by
      rw [← hR2, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    rw [hfactor, mul_assoc, ← ENNReal.tsum_mul_left]
    congr 1
    refine tsum_congr fun n => ?_
    have hq := q_scaled_eq_Tfull a b j n false (R z / U z) (Real.log (R z)) (by simpa using hs.le)
    rwa [Real.exp_log hRz] at hq
  -- Sequence ε_k = 1 / (4 * (k + 1)) → 0
  let ε : ℕ → ℝ := fun k => 1 / (4 * ((k : ℝ) + 1))
  have hε0 : ∀ k, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have hε_le : ∀ k, ε k ≤ 1 / 4 := fun k => by
    dsimp only [ε]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
    have h2 : Tendsto (fun k : ℕ => 4 * ((k : ℝ) + 1)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) h1
    exact tendsto_const_nhds.div_atTop h2
  -- Define L_lo k, L_hi k and the target limit L
  let L_hi : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (1 / 4) * (hitTotal false 2 Set.univ *
      ENNReal.ofReal ((3 / 4) * (pairPsi (fun i t => ∫⁻ u, (sfHi a b ha hab j (ε k) (hε0 k) (hε_le k)).f i t u)).toReal /
        (∫ x, x ∂muRen)))
  let L_lo : ℕ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (1 / 4) * (hitTotal false 2 Set.univ *
      ENNReal.ofReal ((3 / 4) * (pairPsi (fun i t => ∫⁻ u, (sfLo a b ha hab j (ε k) (hε0 k) (hε_le k)).f i t u)).toReal /
        (∫ x, x ∂muRen)))
  let L : ℝ≥0∞ := ENNReal.ofReal (Real.exp Real.eulerMascheroniConstant / M_val * targetInt a b j)
  -- For each k, L_lo k ≤ liminf g and limsup g ≤ L_hi k
  have hlo_le : ∀ k, L_lo k ≤ Filter.liminf g atTop := fun k => by
    have hlim_lo := ENNReal.Tendsto.mul hUR_sq (Or.inr (ENNReal.mul_ne_top hitTotal_false_two_ne_top ENNReal.ofReal_ne_top))
      ((sfLo a b ha hab j (ε k) (hε0 k) (hε_le k)).tendsto_F_total hRen (fun z => R z / U z) (fun z => Real.log (R z))
        hlogR_top hRU) (Or.inr ENNReal.ofReal_ne_top)
    dsimp only [L_lo]
    rw [← hlim_lo.liminf_eq]
    refine Filter.liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hg_ev] with z hz
    rw [hz]
    exact mul_le_mul' le_rfl (F_total_mono (sfLo_le_f0_ind ha hab j (hε0 k) (hε_le k)) false _ _)
  have hle_hi : ∀ k, Filter.limsup g atTop ≤ L_hi k := fun k => by
    have hlim_hi := ENNReal.Tendsto.mul hUR_sq (Or.inr (ENNReal.mul_ne_top hitTotal_false_two_ne_top ENNReal.ofReal_ne_top))
      ((sfHi a b ha hab j (ε k) (hε0 k) (hε_le k)).tendsto_F_total hRen (fun z => R z / U z) (fun z => Real.log (R z))
        hlogR_top hRU) (Or.inr ENNReal.ofReal_ne_top)
    dsimp only [L_hi]
    rw [← hlim_hi.limsup_eq]
    refine Filter.limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hg_ev] with z hz
    rw [hz]
    exact mul_le_mul' le_rfl (F_total_mono (f0_ind_le_sfHi ha hab j (hε0 k) (hε_le k)) false _ _)
  -- Check L_lo k → L and L_hi k → L
  have hTarget_nn : 0 ≤ targetInt a b j := by
    unfold targetInt
    refine intervalIntegral.integral_nonneg hab fun r _ => ?_
    cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact mul_nonneg (le_max_left 0 r) (le_max_left 0 _)
    · positivity
  have hL_eq : L = ENNReal.ofReal (1 / 4) * (hitTotal false 2 Set.univ *
      ENNReal.ofReal ((3 / 4) * targetInt a b j / (∫ x, x ∂muRen))) := by
    dsimp only [L]
    rw [← ENNReal.ofReal_toReal hitTotal_false_two_ne_top,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    rw [exp_gamma_div_M_val]
    ring
  have hconv_scale : ∀ (Pseq : ℕ → ℝ≥0∞), Tendsto Pseq atTop (𝓝 (ENNReal.ofReal (targetInt a b j))) →
      Tendsto (fun k => ENNReal.ofReal (1 / 4) * (hitTotal false 2 Set.univ *
        ENNReal.ofReal ((3 / 4) * (Pseq k).toReal / (∫ x, x ∂muRen)))) atTop (𝓝 L) := by
    intro Pseq hPseq
    rw [hL_eq]
    have htoReal : Tendsto (fun k => (Pseq k).toReal) atTop (𝓝 (targetInt a b j)) := by
      have h1 := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp hPseq
      simpa [Function.comp_def, ENNReal.toReal_ofReal hTarget_nn] using h1
    have hsc : Tendsto (fun k => (3 / 4 : ℝ) * (Pseq k).toReal / (∫ x, x ∂muRen)) atTop
        (𝓝 ((3 / 4 : ℝ) * targetInt a b j / (∫ x, x ∂muRen))) :=
      (htoReal.const_mul (3 / 4)).div_const (∫ x, x ∂muRen)
    have hof : Tendsto (fun k => ENNReal.ofReal ((3 / 4) * (Pseq k).toReal / (∫ x, x ∂muRen))) atTop
        (𝓝 (ENNReal.ofReal ((3 / 4) * targetInt a b j / (∫ x, x ∂muRen)))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp hsc
    exact ENNReal.Tendsto.const_mul
      (ENNReal.Tendsto.const_mul hof (Or.inr hitTotal_false_two_ne_top))
      (Or.inr ENNReal.ofReal_ne_top)
  have hL_hi_lim : Tendsto L_hi atTop (𝓝 L) := by
    refine hconv_scale _ ?_
    have hpair := tendsto_pairPsi_approx ha hab j
      (fun k => phiHi a b (ε k)) (fun k => chiHi (ε k))
      (fun k => (continuous_rampUp (a - ε k) a).mul (continuous_rampDown b (b + ε k)))
      (fun k => continuous_rampUp (-ε k) 0)
      (fun k r => mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _))
      (fun k r => by
        unfold phiHi
        nlinarith [rampUp_nonneg (a - ε k) a r, rampUp_le_one (a - ε k) a r,
          rampDown_nonneg b (b + ε k) r, rampDown_le_one b (b + ε k) r])
      (fun k d => rampUp_nonneg _ _ _)
      (fun k d => rampUp_le_one _ _ _)
      (fun k r hr => by
        rw [Set.mem_Icc, not_and_or] at hr
        unfold phiHi
        rcases hr with hlt | hgt
        · push Not at hlt; rw [rampUp_eq_zero (by linarith [hε0 k]) (by linarith [hε_le k]), zero_mul]
        · push Not at hgt; rw [rampDown_eq_zero (by linarith [hε0 k]) (by linarith [hε_le k]), mul_zero])
      (fun k d hd => rampUp_eq_zero (by linarith [hε0 k]) (by linarith [hε_le k]))
      (fun r hra hrb => by
        by_cases hmem : r ∈ Set.Icc a b
        · rw [if_pos hmem]
          have h1 : (fun k => phiHi a b (ε k) r) = fun _ => 1 := by
            ext k; unfold phiHi
            rw [rampUp_eq_one (by linarith [hε0 k]) hmem.1, rampDown_eq_one (by linarith [hε0 k]) hmem.2, mul_one]
          rw [h1]; exact tendsto_const_nhds
        · rw [if_neg hmem]
          rw [Set.mem_Icc, not_and_or] at hmem
          refine tendsto_const_nhds.congr' ?_
          rcases hmem with hlt | hgt
          · push Not at hlt
            filter_upwards [hε_lim.eventually (eventually_lt_nhds (show (0 : ℝ) < a - r by linarith))] with k hk
            unfold phiHi; rw [rampUp_eq_zero (by linarith [hε0 k]) (by linarith), zero_mul]
          · push Not at hgt
            filter_upwards [hε_lim.eventually (eventually_lt_nhds (show (0 : ℝ) < r - b by linarith))] with k hk
            unfold phiHi; rw [rampDown_eq_zero (by linarith [hε0 k]) (by linarith), mul_zero])
      (fun d hd => by
        by_cases hpos : 0 < d
        · rw [if_pos hpos]
          have h1 : (fun k => chiHi (ε k) d) = fun _ => 1 := by
            ext k; exact rampUp_eq_one (by linarith [hε0 k]) hpos.le
          rw [h1]; exact tendsto_const_nhds
        · rw [if_neg hpos]
          have hneg : d < 0 := lt_of_le_of_ne (not_lt.mp hpos) hd
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hε_lim.eventually (eventually_lt_nhds (show (0 : ℝ) < -d by linarith))] with k hk
          exact (rampUp_eq_zero (by linarith [hε0 k]) (by linarith)).symm)
    refine hpair.congr fun k => ?_
    congr 1; ext i s; refine lintegral_congr fun y => ?_
    unfold SmoothF0.f sfHi; dsimp only; split_ifs <;> simp
  have hL_lo_lim : Tendsto L_lo atTop (𝓝 L) := by
    refine hconv_scale _ ?_
    have hpair := tendsto_pairPsi_approx ha hab j
      (fun k => phiLo a b (ε k)) (fun k => chiLo (ε k))
      (fun k => by
        unfold phiLo; by_cases hgap : a + 2 * ε k < b
        · simp only [hgap, ↓reduceIte]; exact (continuous_rampUp a (a + ε k)).mul (continuous_rampDown (b - ε k) b)
        · simp only [hgap, ↓reduceIte]; exact continuous_const)
      (fun k => continuous_rampUp 0 (ε k))
      (fun k r => by unfold phiLo; split_ifs; exact mul_nonneg (rampUp_nonneg _ _ _) (rampDown_nonneg _ _ _); exact le_rfl)
      (fun k r => by
        unfold phiLo; split_ifs
        · nlinarith [rampUp_nonneg a (a + ε k) r, rampUp_le_one a (a + ε k) r,
            rampDown_nonneg (b - ε k) b r, rampDown_le_one (b - ε k) b r]
        · norm_num)
      (fun k d => rampUp_nonneg _ _ _)
      (fun k d => rampUp_le_one _ _ _)
      (fun k r hr => by
        rw [Set.mem_Icc, not_and_or] at hr
        unfold phiLo; split_ifs
        · rcases hr with hlt | hgt
          · push Not at hlt; rw [rampUp_eq_zero (by linarith [hε0 k]) (by linarith), zero_mul]
          · push Not at hgt; rw [rampDown_eq_zero (by linarith [hε0 k]) (by linarith), mul_zero]
        · rfl)
      (fun k d hd => rampUp_eq_zero (hε0 k) (by linarith))
      (fun r hra hrb => by
        by_cases hmem : r ∈ Set.Icc a b
        · rw [if_pos hmem]
          have ha_lt : a < r := lt_of_le_of_ne hmem.1 hra.symm
          have hr_lt : r < b := lt_of_le_of_ne hmem.2 hrb
          have hmin_pos : 0 < min (r - a) (b - r) := lt_min (by linarith) (by linarith)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hε_lim.eventually (eventually_lt_nhds hmin_pos)] with k hk
          have h1 : ε k < r - a := lt_of_lt_of_le hk (min_le_left _ _)
          have h2 : ε k < b - r := lt_of_lt_of_le hk (min_le_right _ _)
          unfold phiLo
          rw [if_pos (by linarith), rampUp_eq_one (by linarith [hε0 k]) (by linarith),
            rampDown_eq_one (by linarith [hε0 k]) (by linarith), mul_one]
        · rw [if_neg hmem]
          rw [Set.mem_Icc, not_and_or] at hmem
          have h0 : (fun k => phiLo a b (ε k) r) = fun _ => 0 := by
            ext k; unfold phiLo; split_ifs
            · rcases hmem with hlt | hgt
              · push Not at hlt; rw [rampUp_eq_zero (by linarith [hε0 k]) hlt.le, zero_mul]
              · push Not at hgt; rw [rampDown_eq_zero (by linarith [hε0 k]) hgt.le, mul_zero]
            · rfl
          rw [h0]; exact tendsto_const_nhds)
      (fun d hd => by
        by_cases hpos : 0 < d
        · rw [if_pos hpos]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [hε_lim.eventually (eventually_lt_nhds hpos)] with k hk
          exact (rampUp_eq_one (hε0 k) hk.le).symm
        · rw [if_neg hpos]
          have h0 : (fun k => chiLo (ε k) d) = fun _ => 0 := by
            ext k; exact rampUp_eq_zero (hε0 k) (not_lt.mp hpos)
          rw [h0]; exact tendsto_const_nhds)
    refine hpair.congr fun k => ?_
    congr 1; ext i s; refine lintegral_congr fun y => ?_
    unfold SmoothF0.f sfLo; dsimp only; split_ifs <;> simp
  -- Conclude via liminf / limsup squeeze in ℝ≥0∞!
  have hL_le_liminf : L ≤ Filter.liminf g atTop :=
    le_of_tendsto hL_lo_lim (Eventually.of_forall hlo_le)
  have hlimsup_le_L : Filter.limsup g atTop ≤ L :=
    ge_of_tendsto hL_hi_lim (Eventually.of_forall hle_hi)
  exact tendsto_of_le_liminf_of_limsup_le hL_le_liminf hlimsup_le_L

lemma targetInt_eq_zero_of_le_two {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 2) (j : Bool) :
    targetInt a b j = 0 := by
  unfold targetInt
  rw [intervalIntegral.integral_of_le hab]
  refine setIntegral_eq_zero_of_forall_eq_zero fun r hr => ?_
  have hr2 : r ≤ 2 := le_trans hr.2 hb
  cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [max_eq_left (by linarith : r / 2 - 2 ≤ 0), mul_zero]
  · rw [max_eq_left (by linarith : r - 2 ≤ 0)]; ring

lemma targetInt_eq_of_le_two {a b : ℝ} (ha : a ≤ 2) (j : Bool) :
    targetInt a b j = targetInt 2 b j := by
  have hcont : Continuous (fun r : ℝ =>
      if j then (max 0 (r - 2)) ^ 2 / 2 else max 0 r * max 0 (r / 2 - 2)) := by
    cases j <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (continuous_const.max continuous_id).mul (continuous_const.max ((continuous_id.div_const 2).sub continuous_const))
    · exact ((continuous_const.max (continuous_id.sub continuous_const)).pow 2).div_const 2
  unfold targetInt
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable a 2) (hcont.intervalIntegrable 2 b)]
  have h0 : (∫ r in a..2, if j then (max 0 (r - 2)) ^ 2 / 2 else max 0 r * max 0 (r / 2 - 2)) = 0 :=
    targetInt_eq_zero_of_le_two ha le_rfl j
  rw [h0, zero_add]

lemma tendsto_main_all
    (hRen : ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ] (P : ℕ → Measure ℝ),
      P 0 = Measure.dirac 0 → (∀ n, P (n + 1) = (P n).conv μ) →
      (∀ a r : ℝ, μ {x : ℝ | ∃ k : ℤ, x = a + k * r} ≠ 1) →
      MemLp id 2 μ → 0 < (∫ x, x ∂μ) →
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(1 * x))) ∂μ) < 1 →
      ((∀ H : ℝ → ℝ, Continuous H →
        (∑' k : ℤ, ⨆ x ∈ Set.Icc (k : ℝ) (k + 1), ‖H x‖ₑ) ≠ ∞ →
        Tendsto (fun y : ℝ => ∑' n : ℕ, ∫ s, H (y - s) ∂P n)
          atTop (𝓝 ((∫ x, H x) / (∫ x, x ∂μ)))) ∧
       ∀ ell : ℝ, ∃ C : ℝ, ∀ y, Measure.sum P (Set.Icc y (y + ell)) ≤ ENNReal.ofReal C))
    (a b : ℝ) (hab : a ≤ b) (j : Bool) (U R : ℝ → ℝ)
    (hU : Tendsto U atTop atTop) (hRU : Tendsto (fun z => R z / U z) atTop (𝓝 2)) :
    Tendsto (fun z => ENNReal.ofReal ((U z) ^ 2) * (∑' n : ℕ, q a b j n false (R z / U z) (R z))) atTop
      (𝓝 (ENNReal.ofReal (∫ r in a..b, if j then Real.exp Real.eulerMascheroniConstant / M_val * (max 0 (r - 2)) ^ 2 / 2
        else Real.exp Real.eulerMascheroniConstant / M_val * max 0 r * max 0 (r / 2 - 2)))) := by
  have hInt_eq : (∫ r in a..b, if j then Real.exp Real.eulerMascheroniConstant / M_val * (max 0 (r - 2)) ^ 2 / 2
        else Real.exp Real.eulerMascheroniConstant / M_val * max 0 r * max 0 (r / 2 - 2)) =
      Real.exp Real.eulerMascheroniConstant / M_val * targetInt a b j := by
    unfold targetInt
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext r; cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  rw [hInt_eq]
  have hR_top : Tendsto R atTop atTop := by
    have hmul : Tendsto (fun z => (R z / U z) * U z) atTop atTop :=
      Filter.Tendsto.pos_mul_atTop (by norm_num) hRU hU
    refine hmul.congr' ?_
    filter_upwards [hU.eventually_gt_atTop 0] with z hz
    exact div_mul_cancel₀ (R z) hz.ne'
  by_cases hb2 : b ≤ 2
  · rw [targetInt_eq_zero_of_le_two hab hb2 j, mul_zero, ENNReal.ofReal_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hR_top.eventually_gt_atTop 6,
      hRU.eventually (eventually_gt_nhds (show (3 / 2 : ℝ) < 2 by norm_num))] with z hRz hs
    have h0 : ∀ n, q a b j n false (R z / U z) (R z) = 0 := fun n => q_eq_zero_of_le_two hb2 j n hs.le hRz
    simp [h0]
  · push Not at hb2
    by_cases ha2 : 2 ≤ a
    · exact tendsto_main_ge_two hRen ha2 hab j U R hU hRU
    · push Not at ha2
      rw [targetInt_eq_of_le_two ha2.le j]
      refine (tendsto_main_ge_two hRen le_rfl hb2.le j U R hU hRU).congr' ?_
      filter_upwards [hR_top.eventually_gt_atTop 6,
        hRU.eventually (eventually_gt_nhds (show (3 / 2 : ℝ) < 2 by norm_num))] with z hRz hs
      congr 1
      refine tsum_congr fun n => (q_eq_of_le_two ha2.le j n hs.le hRz).symm

end OMA.Erdos687Renewal

theorem Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_case1Proof :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro _ hRen
  refine ⟨OMA.Erdos687Renewal.q, OMA.Erdos687Renewal.M_val,
    OMA.Erdos687Renewal.M_val_pos, OMA.Erdos687Renewal.M_val_le_eight, ?_, ?_⟩
  · intro a b j n i s R _ _
    exact ⟨rfl, rfl⟩
  · intro a b hab j U R hU hRU
    exact OMA.Erdos687Renewal.tendsto_main_all hRen a b hab j U R hU hRU


/-!
# Proof of `Erdos687...H2`: Shell occupation volume via scalar recurrence

We prove by induction on `n` (strengthened to arbitrary parity bit `i : Bool` and `0 < U`)
that the scalar integral recurrence `q j n i (R / U) R` equals the `n`-dimensional Lebesgue
volume of the antitone shell-occupation polytope in log-coordinates when `target n i = j ∧ 2 < U`,
and `0` otherwise. Each induction step uses Tonelli (`Measure.prod_apply` via
`volume_preserving_piFinSuccAbove`) and the 1D change of variables `t = R * exp (-y₀) - 1`
(`lintegral_image_eq_lintegral_abs_deriv_mul`), whose Jacobian `R * exp (-y₀) = t + 1` cancels
the weight `1 / (t + 1)` exactly.
-/

open Filter Finset Real MeasureTheory Set
open scoped Classical ENNReal Topology

namespace OMA.Erdos687ShellVolume

private def goodSet (a b : ℝ) (n : ℕ) (i : Bool) (R U : ℝ) : Set (Fin n → ℝ) :=
  {y | Antitone y ∧ (∀ k : Fin n, 2 ≤ exp (y k) ∧ exp (y k) ≤ U) ∧
    (∀ k : Fin n, decide (Odd k.val) = !i →
      2 * exp (y k) ≤ R - ∑ m ∈ Finset.univ.filter (· ≤ k), exp (y m)) ∧
    (R - ∑ k : Fin n, exp (y k)) ∈ Set.Icc a b}

private def target (n : ℕ) (i : Bool) : Bool :=
  if decide (Odd n) then !i else i

private lemma target_zero (i : Bool) : target 0 i = i := by
  simp [target]

private lemma target_succ (n : ℕ) (i : Bool) : target (n + 1) i = target n (!i) := by
  simp only [target]
  by_cases h : Odd n
  · have h' : ¬ Odd (n + 1) := by rwa [Nat.odd_add_one, not_not]
    simp [h, h']
  · have h' : Odd (n + 1) := by rwa [Nat.odd_add_one]
    simp [h, h']

private lemma target_false (n : ℕ) : target n false = decide (Odd n) := by
  simp only [target]
  by_cases h : Odd n <;> simp [h]

private lemma measurableSet_goodSet (a b : ℝ) (n : ℕ) (i : Bool) (R U : ℝ) :
    MeasurableSet (goodSet a b n i R U) := by
  have hAnti : MeasurableSet {y : Fin n → ℝ | Antitone y} := by
    have : {y : Fin n → ℝ | Antitone y} =
        ⋂ p : Fin n × Fin n, if p.1 ≤ p.2 then {y : Fin n → ℝ | y p.2 ≤ y p.1} else Set.univ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro hy p
        split_ifs with hle
        · exact hy hle
        · trivial
      · intro hy k l hkl
        have := hy (k, l)
        simpa [hkl] using this
    rw [this]
    refine MeasurableSet.iInter fun p => ?_
    split_ifs
    · exact isClosed_le (continuous_apply p.2) (continuous_apply p.1) |>.measurableSet
    · exact MeasurableSet.univ
  have hBnd : MeasurableSet {y : Fin n → ℝ | ∀ k : Fin n, 2 ≤ exp (y k) ∧ exp (y k) ≤ U} := by
    have : {y : Fin n → ℝ | ∀ k : Fin n, 2 ≤ exp (y k) ∧ exp (y k) ≤ U} =
        ⋂ k : Fin n, ({y : Fin n → ℝ | 2 ≤ exp (y k)} ∩ {y : Fin n → ℝ | exp (y k) ≤ U}) := by
      ext y; simp
    rw [this]
    refine MeasurableSet.iInter fun k => MeasurableSet.inter ?_ ?_
    · exact (isClosed_le continuous_const (continuous_exp.comp (continuous_apply k))).measurableSet
    · exact (isClosed_le (continuous_exp.comp (continuous_apply k)) continuous_const).measurableSet
  have hEven : MeasurableSet {y : Fin n → ℝ | ∀ k : Fin n, decide (Odd k.val) = !i →
      2 * exp (y k) ≤ R - ∑ m ∈ Finset.univ.filter (· ≤ k), exp (y m)} := by
    have : {y : Fin n → ℝ | ∀ k : Fin n, decide (Odd k.val) = !i →
        2 * exp (y k) ≤ R - ∑ m ∈ Finset.univ.filter (· ≤ k), exp (y m)} =
        ⋂ k : Fin n, if decide (Odd k.val) = !i then
          {y : Fin n → ℝ | 2 * exp (y k) ≤ R - ∑ m ∈ Finset.univ.filter (· ≤ k), exp (y m)}
        else Set.univ := by
      ext y
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro hy k; split_ifs with hk; exact hy k hk; trivial
      · intro hy k hk; have := hy k; simpa [hk] using this
    rw [this]
    refine MeasurableSet.iInter fun k => ?_
    split_ifs
    · refine (isClosed_le ?_ ?_).measurableSet
      · exact continuous_const.mul (continuous_exp.comp (continuous_apply k))
      · exact continuous_const.sub (continuous_finset_sum _ fun m _ => continuous_exp.comp (continuous_apply m))
    · exact MeasurableSet.univ
  have hIcc : MeasurableSet {y : Fin n → ℝ | (R - ∑ k : Fin n, exp (y k)) ∈ Set.Icc a b} := by
    have hcont : Continuous (fun y : Fin n → ℝ => R - ∑ k : Fin n, exp (y k)) :=
      continuous_const.sub (continuous_finset_sum _ fun k _ => continuous_exp.comp (continuous_apply k))
    exact measurableSet_Icc.preimage hcont.measurable
  exact hAnti.inter (hBnd.inter (hEven.inter hIcc))

private lemma sum_filter_le_succ {n : ℕ} (f : Fin (n + 1) → ℝ) (k : Fin n) :
    ∑ m ∈ Finset.univ.filter (· ≤ k.succ), f m =
      f 0 + ∑ m ∈ Finset.univ.filter (· ≤ k), f m.succ := by
  have h1 : ∑ m ∈ Finset.univ.filter (· ≤ k.succ), f m =
      ∑ m : Fin (n + 1), if m ≤ k.succ then f m else 0 := by
    rw [Finset.sum_filter]
  have h2 : ∑ m ∈ Finset.univ.filter (· ≤ k), f m.succ =
      ∑ m : Fin n, if m ≤ k then f m.succ else 0 := by
    rw [Finset.sum_filter]
  rw [h1, h2, Fin.sum_univ_succ]
  simp only [Fin.zero_le, ↓reduceIte, Fin.succ_le_succ_iff]

private lemma sum_filter_le_zero {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ m ∈ Finset.univ.filter (· ≤ (0 : Fin (n + 1))), f m = f 0 := by
  have : Finset.univ.filter (· ≤ (0 : Fin (n + 1))) = {0} := by
    ext m
    simp [Fin.le_zero_iff]
  rw [this, Finset.sum_singleton]

private lemma antitone_cons_iff {n : ℕ} (y0 : ℝ) (y' : Fin n → ℝ) :
    Antitone (Fin.cons y0 y' : Fin (n + 1) → ℝ) ↔ Antitone y' ∧ ∀ k : Fin n, y' k ≤ y0 := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, fun k => ?_⟩
    · simpa using h (Fin.succ_le_succ_iff.mpr hab)
    · simpa using h (Fin.zero_le k.succ)
  · rintro ⟨h', htop⟩ a b
    refine Fin.cases ?_ (fun a' => ?_) a
    · refine Fin.cases ?_ (fun b' => ?_) b
      · intro _; simp
      · intro _; simpa using htop b'
    · refine Fin.cases ?_ (fun b' => ?_) b
      · intro hab; exfalso; exact (Fin.succ_ne_zero a') (Fin.le_zero_iff.mp hab)
      · intro hab; exact h' (Fin.succ_le_succ_iff.mp hab)

private lemma fiber_goodSet (a b : ℝ) (n : ℕ) (i : Bool) (R U y0 : ℝ) :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    {y' : Fin n → ℝ | e.symm (y0, y') ∈ goodSet a b (n + 1) i R U} =
      if 2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0) then
        goodSet a b n (!i) (R - exp y0) (exp y0)
      else ∅ := by
  intro e
  have he_eq : ∀ y' : Fin n → ℝ, e.symm (y0, y') = Fin.cons (α := fun _ => ℝ) y0 y' := by
    intro y'
    funext k
    change (Fin.insertNth (α := fun _ => ℝ) 0 y0 y') k = Fin.cons (α := fun _ => ℝ) y0 y' k
    rw [Fin.insertNth_zero]
    rfl
  split_ifs with hy0
  · obtain ⟨h2, hU, hcond⟩ := hy0
    ext y'
    simp only [Set.mem_setOf_eq, he_eq, goodSet]
    constructor
    · rintro ⟨hAnti, hBnd, hEven, hIcc⟩
      rw [antitone_cons_iff] at hAnti
      refine ⟨hAnti.1, ?_, ?_, ?_⟩
      · intro k
        have hk := hBnd k.succ
        simp only [Fin.cons_succ] at hk
        exact ⟨hk.1, Real.exp_le_exp.mpr (hAnti.2 k)⟩
      · intro k hk
        have hk' : decide (Odd k.succ.val) = !i := by
          simp only [Fin.val_succ, Nat.odd_add_one]
          cases hi : i <;> simp_all
        have hE := hEven k.succ hk'
        simp only [Fin.cons_succ] at hE
        rw [sum_filter_le_succ] at hE
        simp only [Fin.cons_zero, Fin.cons_succ] at hE
        linarith
      · rw [Fin.sum_univ_succ] at hIcc
        simp only [Fin.cons_zero, Fin.cons_succ] at hIcc
        simpa [sub_sub] using hIcc
    · rintro ⟨hAnti', hBnd', hEven', hIcc'⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [antitone_cons_iff]
        exact ⟨hAnti', fun k => Real.exp_le_exp.mp (hBnd' k).2⟩
      · intro k
        refine Fin.cases ?_ (fun k' => ?_) k
        · simpa using ⟨h2, hU⟩
        · simp only [Fin.cons_succ]
          exact ⟨(hBnd' k').1, (hBnd' k').2.trans hU⟩
      · intro k
        refine Fin.cases ?_ (fun k' => ?_) k
        · intro hk
          have hi : i = true := by
            cases i
            · exfalso; simp at hk
            · rfl
          rw [sum_filter_le_zero]
          simpa using hcond hi
        · intro hk
          simp only [Fin.cons_succ]
          rw [sum_filter_le_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          have hk' : decide (Odd k'.val) = !(!i) := by
            simp only [Fin.val_succ, Nat.odd_add_one] at hk
            cases hi : i <;> simp_all
          have hE := hEven' k' hk'
          linarith
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        simpa [sub_sub] using hIcc'
  · ext y'
    simp only [Set.mem_setOf_eq, he_eq, Set.mem_empty_iff_false, iff_false, goodSet]
    rintro ⟨_, hBnd, hEven, _⟩
    apply hy0
    refine ⟨?_, ?_, ?_⟩
    · exact (hBnd 0).1
    · exact (hBnd 0).2
    · intro hi
      have hk : decide (Odd (0 : Fin (n + 1)).val) = !i := by simp [hi]
      have hE := hEven 0 hk
      rw [sum_filter_le_zero] at hE
      simpa using hE

private lemma volume_goodSet_succ (a b : ℝ) (n : ℕ) (i : Bool) (R U : ℝ) :
    volume (goodSet a b (n + 1) i R U) =
      ∫⁻ y0 in {y0 : ℝ | 2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0)},
        volume (goodSet a b n (!i) (R - exp y0) (exp y0)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have hE : MeasurableSet (goodSet a b (n + 1) i R U) :=
    measurableSet_goodSet a b (n + 1) i R U
  have hpre : MeasurableSet (e.symm ⁻¹' goodSet a b (n + 1) i R U) :=
    hE.preimage e.symm.measurable
  have hvol : volume (goodSet a b (n + 1) i R U) =
      (volume.prod volume) (e.symm ⁻¹' goodSet a b (n + 1) i R U) := by
    rw [← hmp.symm.measure_preimage hE.nullMeasurableSet]
  rw [hvol, Measure.prod_apply hpre]
  let S : Set ℝ := {y0 : ℝ | 2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0)}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {y0 : ℝ | 2 ≤ exp y0} :=
      (isClosed_le continuous_const continuous_exp).measurableSet
    have h2 : MeasurableSet {y0 : ℝ | exp y0 ≤ U} :=
      (isClosed_le continuous_exp continuous_const).measurableSet
    have h3 : MeasurableSet {y0 : ℝ | i = true → 2 * exp y0 ≤ R - exp y0} := by
      cases i
      · simp [MeasurableSet.univ]
      · simp only [true_implies]
        exact (isClosed_le (continuous_const.mul continuous_exp)
          (continuous_const.sub continuous_exp)).measurableSet
    exact h1.inter (h2.inter h3)
  rw [← lintegral_indicator hS]
  congr 1
  funext y0
  change volume {y' : Fin n → ℝ | e.symm (y0, y') ∈ goodSet a b (n + 1) i R U} = _
  rw [fiber_goodSet]
  by_cases hy0 : y0 ∈ S
  · rw [Set.indicator_of_mem hy0,
      if_pos (show 2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0) from hy0)]
  · rw [Set.indicator_of_notMem hy0,
      if_neg (show ¬ (2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0)) from hy0),
      measure_empty]

private lemma main_ind (q : Bool → ℕ → Bool → ℝ → ℝ → ℝ≥0∞) (a b : ℝ)
    (hrec : ∀ j n i s R, (if i = true then (95 : ℝ) / 100 else 198 / 100) ≤ s → 0 < R →
      q j 0 i s R = (if i = j ∧ R ∈ Set.Icc a b ∧ 2 * s < R then 1 else 0) ∧
      q j (n + 1) i s R =
        ∫⁻ t in Set.Ici (if i then max 2 (s - 1) else s - 1), ENNReal.ofReal (1 / (t + 1)) *
          q j n (!i) t (R * t / (t + 1)))
    (j : Bool) :
    ∀ n : ℕ, ∀ (i : Bool) (R U : ℝ),
      0 < U → 0 < R → (if i = true then (95 : ℝ) / 100 else 198 / 100) ≤ R / U →
      q j n i (R / U) R =
        if target n i = j ∧ 2 < U then volume (goodSet a b n i R U) else 0 := by
  intro n
  induction n with
  | zero =>
    intro i R U hU hR hs
    rw [(hrec j 0 i (R / U) R hs hR).1, target_zero]
    have h2 : (2 * (R / U) < R) ↔ (2 < U) := by
      rw [mul_div_assoc', div_lt_iff₀ hU]
      constructor <;> intro h <;> nlinarith
    simp only [h2]
    by_cases hcond : i = j ∧ 2 < U
    · rcases hcond with ⟨rfl, h2U⟩
      simp only [h2U, and_true, true_and, ↓reduceIte]
      by_cases hIcc : R ∈ Set.Icc a b
      · simp only [hIcc, ↓reduceIte]
        have hgs : goodSet a b 0 i R U = Set.univ := by
          ext y
          simp only [goodSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          refine ⟨fun x _ _ => Fin.elim0 x, fun k => Fin.elim0 k, fun k => Fin.elim0 k, ?_⟩
          simpa using hIcc
        rw [hgs]
        change (1 : ℝ≥0∞) = (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ
        simp [Measure.pi_univ]
      · simp only [hIcc, ↓reduceIte]
        have hgs : goodSet a b 0 i R U = ∅ := by
          ext y
          simp [goodSet, hIcc]
        rw [hgs, measure_empty]
    · have hcond' : ¬ (i = j ∧ R ∈ Set.Icc a b ∧ 2 < U) := fun h => hcond ⟨h.1, h.2.2⟩
      rw [if_neg hcond', if_neg hcond]
  | succ n ih =>
    intro i R U hU hR hs
    rw [(hrec j n i (R / U) R hs hR).2]
    let L : ℝ := if i then max 2 (R / U - 1) else R / U - 1
    have ht_dom : ∀ t ∈ Set.Ici L,
        (if (!i) = true then (95 : ℝ) / 100 else 198 / 100) ≤ t ∧ 0 < t ∧ 0 < t + 1 := by
      intro t ht
      simp only [Set.mem_Ici, L] at ht
      cases i
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hs ht ⊢
        exact ⟨by linarith, by linarith, by linarith⟩
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at hs ht ⊢
        have h2 : (2 : ℝ) ≤ t := (le_max_left 2 _).trans ht
        exact ⟨by linarith, by linarith, by linarith⟩
    have hstep : ∫⁻ t in Set.Ici L, ENNReal.ofReal (1 / (t + 1)) *
        q j n (!i) t (R * t / (t + 1)) =
      ∫⁻ t in Set.Ici L, ENNReal.ofReal (1 / (t + 1)) *
        (if target n (!i) = j ∧ 2 < R / (t + 1) then
          volume (goodSet a b n (!i) (R * t / (t + 1)) (R / (t + 1))) else 0) := by
      refine setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_
      obtain ⟨ht_lo, ht_pos, ht1_pos⟩ := ht_dom t ht
      have hU' : 0 < R / (t + 1) := div_pos hR ht1_pos
      have hR' : 0 < R * t / (t + 1) := div_pos (mul_pos hR ht_pos) ht1_pos
      have hratio : (R * t / (t + 1)) / (R / (t + 1)) = t := by
        field_simp [hR.ne', ht1_pos.ne']
      have hih := ih (!i) (R * t / (t + 1)) (R / (t + 1)) hU' hR' (by rwa [hratio])
      rw [hratio] at hih
      rw [hih]
    rw [hstep, target_succ]
    by_cases htj : target n (!i) = j
    · by_cases h2U : 2 < U
      · simp only [htj, h2U, and_self, true_and, ↓reduceIte]
        have hT_eq : {t : ℝ | t ∈ Set.Ici L ∧ 2 < R / (t + 1)} = Set.Ico L (R / 2 - 1) := by
          ext t
          simp only [Set.mem_setOf_eq, Set.mem_Ici, Set.mem_Ico]
          constructor
          · rintro ⟨htL, h2t⟩
            have ht1 : 0 < t + 1 := (ht_dom t htL).2.2
            rw [lt_div_iff₀ ht1] at h2t
            exact ⟨htL, by linarith⟩
          · rintro ⟨htL, htR⟩
            have ht1 : 0 < t + 1 := (ht_dom t htL).2.2
            refine ⟨htL, ?_⟩
            rw [lt_div_iff₀ ht1]
            linarith
        have hcut : ∫⁻ t in Set.Ici L, ENNReal.ofReal (1 / (t + 1)) *
            (if 2 < R / (t + 1) then volume (goodSet a b n (!i) (R * t / (t + 1)) (R / (t + 1))) else 0) =
          ∫⁻ t in Set.Ico L (R / 2 - 1), ENNReal.ofReal (1 / (t + 1)) *
            volume (goodSet a b n (!i) (R * t / (t + 1)) (R / (t + 1))) := by
          rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Ico]
          congr 1
          funext t
          by_cases htL : t ∈ Set.Ici L
          · by_cases h2t : 2 < R / (t + 1)
            · have htmem : t ∈ Set.Ico L (R / 2 - 1) := by
                rw [← hT_eq]; exact ⟨htL, h2t⟩
              simp [Set.indicator_of_mem htL, Set.indicator_of_mem htmem, h2t]
            · have htmem : t ∉ Set.Ico L (R / 2 - 1) := by
                rw [← hT_eq]; intro h; exact h2t h.2
              simp [Set.indicator_of_mem htL, Set.indicator_of_notMem htmem, h2t]
          · have htmem : t ∉ Set.Ico L (R / 2 - 1) := fun h => htL h.1
            simp [Set.indicator_of_notMem htL, Set.indicator_of_notMem htmem]
        rw [hcut]
        -- Change of variables: φ(y0) = R * exp (-y0) - 1
        let φ : ℝ → ℝ := fun y0 => R * exp (-y0) - 1
        let S₀ : Set ℝ := {y0 : ℝ | 2 < exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0)}
        let S : Set ℝ := {y0 : ℝ | 2 ≤ exp y0 ∧ exp y0 ≤ U ∧ (i = true → 2 * exp y0 ≤ R - exp y0)}
        have hS₀_meas : MeasurableSet S₀ := by
          have h1 : MeasurableSet {y0 : ℝ | 2 < exp y0} :=
            (isOpen_lt continuous_const continuous_exp).measurableSet
          have h2 : MeasurableSet {y0 : ℝ | exp y0 ≤ U} :=
            (isClosed_le continuous_exp continuous_const).measurableSet
          have h3 : MeasurableSet {y0 : ℝ | i = true → 2 * exp y0 ≤ R - exp y0} := by
            cases i
            · simp [MeasurableSet.univ]
            · simp only [true_implies]
              exact (isClosed_le (continuous_const.mul continuous_exp)
                (continuous_const.sub continuous_exp)).measurableSet
          exact h1.inter (h2.inter h3)
        have himg : φ '' S₀ = Set.Ico L (R / 2 - 1) := by
          ext t
          simp only [Set.mem_image, Set.mem_Ico, S₀, Set.mem_setOf_eq, φ]
          constructor
          · rintro ⟨y0, ⟨h2y, hyU, hyi⟩, rfl⟩
            have hexp : 0 < exp y0 := exp_pos y0
            have hinv : R * exp (-y0) = R / exp y0 := by rw [exp_neg, div_eq_mul_inv]
            refine ⟨?_, ?_⟩
            · simp only [L]
              cases i
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have : R / U ≤ R / exp y0 := div_le_div_of_nonneg_left hR.le hexp hyU
                linarith
              · simp only [↓reduceIte]
                have h1 : R / U ≤ R / exp y0 := div_le_div_of_nonneg_left hR.le hexp hyU
                have h2 : (3 : ℝ) ≤ R / exp y0 := by
                  rw [le_div_iff₀ hexp]; linarith [hyi rfl]
                exact max_le (by linarith) (by linarith)
            · have : R / exp y0 < R / 2 := div_lt_div_of_pos_left hR (by norm_num) h2y
              linarith
          · rintro ⟨htL, htR⟩
            have ht1 : 0 < t + 1 := (ht_dom t htL).2.2
            have hxpos : 0 < R / (t + 1) := div_pos hR ht1
            refine ⟨Real.log (R / (t + 1)), ?_, ?_⟩
            · rw [Real.exp_log hxpos]
              refine ⟨?_, ?_, ?_⟩
              · rw [lt_div_iff₀ ht1]; linarith
              · rw [div_le_iff₀ ht1]
                have hRU : R / U - 1 ≤ t := by
                  simp only [L] at htL
                  cases i
                  · simpa using htL
                  · exact (le_max_right 2 _).trans htL
                have hRU' : R / U ≤ t + 1 := by linarith
                have := (div_le_iff₀ hU).mp hRU'
                linarith
              · intro hi
                subst hi
                simp only [L, ↓reduceIte] at htL
                have h2t : (2 : ℝ) ≤ t := (le_max_left 2 _).trans htL
                have : 3 * (R / (t + 1)) ≤ R := by
                  rw [mul_div_assoc', div_le_iff₀ ht1]
                  nlinarith
                linarith
            · rw [Real.exp_neg, Real.exp_log hxpos]
              field_simp [hR.ne', ht1.ne']
              ring
        have hderiv : ∀ y0 ∈ S₀, HasDerivWithinAt φ (-(R * exp (-y0))) S₀ y0 := by
          intro y0 _
          have h1 : HasDerivAt (fun x : ℝ => -x) (-1) y0 := (hasDerivAt_id y0).neg
          have h2 : HasDerivAt (fun x : ℝ => exp (-x)) (exp (-y0) * (-1)) y0 :=
            (hasDerivAt_exp (-y0)).comp y0 h1
          have h3 : HasDerivAt (fun x : ℝ => R * exp (-x) - 1) (R * (exp (-y0) * (-1))) y0 :=
            (h2.const_mul R).sub_const 1
          have h4 : R * (exp (-y0) * (-1)) = -(R * exp (-y0)) := by ring
          rw [h4] at h3
          exact h3.hasDerivWithinAt
        have hinj : Set.InjOn φ S₀ := by
          intro x _ y _ hxy
          dsimp [φ] at hxy
          have h1 : R * exp (-x) = R * exp (-y) := by linarith
          have h2 : exp (-x) = exp (-y) := mul_left_cancel₀ hR.ne' h1
          have h3 : -x = -y := Real.exp_injective h2
          linarith
        rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul hS₀_meas hderiv hinj]
        have hsimp : ∫⁻ y0 in S₀, ENNReal.ofReal |-(R * exp (-y0))| *
            (ENNReal.ofReal (1 / (φ y0 + 1)) *
              volume (goodSet a b n (!i) (R * φ y0 / (φ y0 + 1)) (R / (φ y0 + 1)))) =
          ∫⁻ y0 in S₀, volume (goodSet a b n (!i) (R - exp y0) (exp y0)) := by
          refine setLIntegral_congr_fun hS₀_meas fun y0 _ => ?_
          have hpos : 0 < R * exp (-y0) := mul_pos hR (exp_pos (-y0))
          have hφ1 : φ y0 + 1 = R * exp (-y0) := by dsimp [φ]; ring
          have hR' : R * φ y0 / (φ y0 + 1) = R - exp y0 := by
            rw [hφ1]
            dsimp [φ]
            have hexp : exp (-y0) * exp y0 = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
            field_simp [hR.ne', (exp_pos (-y0)).ne']
            nlinarith [hexp]
          have hU' : R / (φ y0 + 1) = exp y0 := by
            rw [hφ1, exp_neg]
            field_simp [hR.ne', (exp_pos y0).ne']
          rw [hR', hU', abs_neg, abs_of_pos hpos, hφ1, ← mul_assoc,
            ← ENNReal.ofReal_mul hpos.le, mul_one_div_cancel hpos.ne',
            ENNReal.ofReal_one, one_mul]
        rw [hsimp, volume_goodSet_succ]
        -- S and S₀ differ only at {Real.log 2}, which has measure 0!
        have hdiff : S =ᵐ[volume] S₀ := by
          refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr (measure_singleton (Real.log 2))) ?_
          intro y0 hy0
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy0
          have hne : exp y0 ≠ 2 := by
            intro heq
            apply hy0
            rw [← Real.log_exp y0, heq]
          change (y0 ∈ S) = (y0 ∈ S₀)
          apply propext
          simp only [S, S₀, Set.mem_setOf_eq]
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨lt_of_le_of_ne h1 hne.symm, h2, h3⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1.le, h2, h3⟩
        exact setLIntegral_congr hdiff.symm
      · simp only [htj, h2U, true_and, and_false, ↓reduceIte]
        have hzero : ∀ t ∈ Set.Ici L, ENNReal.ofReal (1 / (t + 1)) *
            (if 2 < R / (t + 1) then
              volume (goodSet a b n (!i) (R * t / (t + 1)) (R / (t + 1))) else 0) = 0 := by
          intro t ht
          have ht1 : 0 < t + 1 := (ht_dom t ht).2.2
          have hRU : R / U - 1 ≤ t := by
            simp only [Set.mem_Ici, L] at ht
            cases i
            · simpa using ht
            · exact (le_max_right 2 _).trans ht
          have hle : R / (t + 1) ≤ U := by
            rw [div_le_iff₀ ht1]
            have := (div_le_iff₀ hU).mp (show R / U ≤ t + 1 by linarith)
            linarith
          have hnot : ¬ (2 < R / (t + 1)) := by linarith
          simp [hnot]
        rw [setLIntegral_congr_fun measurableSet_Ici hzero, lintegral_zero]
    · simp only [htj, false_and, ↓reduceIte, mul_zero, lintegral_zero]

end OMA.Erdos687ShellVolume

theorem Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_case2Proof :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro q a b hrec j n R U h2U hR hs
  have hU : 0 < U := by linarith
  have h := OMA.Erdos687ShellVolume.main_ind q a b hrec j n false R U hU hR (by simpa using hs)
  rw [OMA.Erdos687ShellVolume.target_false] at h
  rw [h]
  simp only [h2U, and_true]
  congr 2
  ext y
  simp only [OMA.Erdos687ShellVolume.goodSet, Set.mem_setOf_eq, Bool.not_false]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun k hk => h3 k ?_, h4⟩
    have : Odd k.val := by rwa [Nat.even_add_one, Nat.not_even_iff_odd] at hk
    simp [this]
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, fun k hk => h3 k ?_, h4⟩
    have : Odd k.val := by simpa using hk
    rwa [Nat.even_add_one, Nat.not_even_iff_odd]


theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.main Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_case1Proof Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_case2Proof
