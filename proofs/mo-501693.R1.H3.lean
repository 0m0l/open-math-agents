import OMAReductions.R_mo_501693_R1
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

-- Step mo-501693.R1.H3. Take iid standard Gaussians ω 0, ω 1, ω 2, ... (infinite product measure).
-- X m: every coordinate equals ω 0, so max |X m| = |ω 0| and P(max ≤ 1/2) is a fixed p > 0.
-- Y m: number the 2^m indices 0, ..., 2^m - 1; index n gets a ω 0 ± b ω (n/2 + 1), sign + for even n,
-- with b = 1/√m, a = √(1 - b²). Unit variances, entrywise covariance gap ≤ 2/m.
-- The pair (2k, 2k+1) forces b |ω (k+1)| ≤ 1/2, so P(max |Y m| ≤ 1/2) ≤ P(|g| ≤ √m/2)^(2^(m-1))
-- ≤ exp(-2^(m-1) φ(√m/2 + 1)) → 0, using P(|g| > s) ≥ φ(s + 1) and (√m/2 + 1)²/2 ≤ m/4 + 1.

open MeasureTheory ProbabilityTheory Filter Topology

namespace OMA.M501693c

noncomputable def P0 : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1)

lemma P0_prob : IsProbabilityMeasure P0 := by
  unfold P0; infer_instance

lemma map_coord (k : ℕ) : P0.map (fun ω => ω k) = gaussianReal 0 1 :=
  Measure.infinitePi_map_eval _ k

lemma gauss_coord (k : ℕ) : HasGaussianLaw (fun ω : ℕ → ℝ => ω k) P0 :=
  HasLaw.hasGaussianLaw ⟨(measurable_pi_apply k).aemeasurable, map_coord k⟩

lemma memLp_coord (k : ℕ) : MemLp (fun ω : ℕ → ℝ => ω k) 2 P0 :=
  (gauss_coord k).memLp_two

lemma integral_coord (k : ℕ) : ∫ ω, ω k ∂P0 = 0 := by
  have h := integral_map (μ := P0) (measurable_pi_apply k).aemeasurable
    (f := fun x : ℝ => x) (by fun_prop)
  rw [map_coord] at h
  rw [← h, integral_id_gaussianReal]

lemma var_coord (k : ℕ) : Var[fun ω : ℕ → ℝ => ω k; P0] = 1 := by
  have h := variance_map (μ := P0) (X := fun x : ℝ => x) (Y := fun ω : ℕ → ℝ => ω k)
    (by fun_prop) (measurable_pi_apply k).aemeasurable
  rw [map_coord, variance_fun_id_gaussianReal] at h
  simpa [Function.comp_def] using h.symm

lemma indep_coord : iIndepFun (fun k (ω : ℕ → ℝ) => ω k) P0 := by
  unfold P0
  exact iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
    (fun _ => measurable_id)

lemma cov_coord (k l : ℕ) :
    cov[fun ω : ℕ → ℝ => ω k, fun ω => ω l; P0] = if k = l then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [covariance_self (measurable_pi_apply k).aemeasurable, var_coord]
  · exact (indep_coord.indepFun h).covariance_eq_zero (memLp_coord k) (memLp_coord l)

lemma integral_lin (a c : ℝ) (k : ℕ) : ∫ ω, (a * ω 0 + c * ω k) ∂P0 = 0 := by
  have := P0_prob
  rw [integral_add (((memLp_coord 0).integrable one_le_two).const_mul a)
      (((memLp_coord k).integrable one_le_two).const_mul c),
    integral_const_mul, integral_const_mul, integral_coord, integral_coord]
  ring

lemma cov_lin (a1 b1 a2 b2 : ℝ) {k1 k2 : ℕ} (h1 : k1 ≠ 0) (h2 : k2 ≠ 0) :
    cov[fun ω : ℕ → ℝ => a1 * ω 0 + b1 * ω k1, fun ω => a2 * ω 0 + b2 * ω k2; P0] =
      a1 * a2 + b1 * b2 * (if k1 = k2 then 1 else 0) := by
  have := P0_prob
  have m0 := memLp_coord 0
  have mk1 := memLp_coord k1
  have mk2 := memLp_coord k2
  have e1 : (fun ω : ℕ → ℝ => a1 * ω 0 + b1 * ω k1) =
      (fun ω => a1 * ω 0) + (fun ω => b1 * ω k1) := rfl
  have e2 : (fun ω : ℕ → ℝ => a2 * ω 0 + b2 * ω k2) =
      (fun ω => a2 * ω 0) + (fun ω => b2 * ω k2) := rfl
  rw [e1, e2, covariance_add_left (m0.const_mul a1) (mk1.const_mul b1)
      ((m0.const_mul a2).add (mk2.const_mul b2)),
    covariance_add_right (m0.const_mul a1) (m0.const_mul a2) (mk2.const_mul b2),
    covariance_add_right (mk1.const_mul b1) (m0.const_mul a2) (mk2.const_mul b2)]
  simp only [covariance_const_mul_left, covariance_const_mul_right, cov_coord,
    if_neg (Ne.symm h2), if_neg h1]
  split_ifs <;> ring

noncomputable def e (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  Fintype.equivFinOfCardEq (by simp)

noncomputable def cidx (m : ℕ) (i : Fin m → Bool) : ℕ := (e m i : ℕ) / 2 + 1

noncomputable def sg (m : ℕ) (i : Fin m → Bool) : ℝ := if (e m i : ℕ) % 2 = 0 then 1 else -1

noncomputable def bb (m : ℕ) : ℝ := 1 / Real.sqrt m

noncomputable def aa (m : ℕ) : ℝ := Real.sqrt (1 - bb m ^ 2)

noncomputable def Xf (m : ℕ) (ω : ℕ → ℝ) (_ : Fin m → Bool) : ℝ := ω 0

noncomputable def Yf (m : ℕ) (ω : ℕ → ℝ) (i : Fin m → Bool) : ℝ :=
  aa m * ω 0 + (bb m * sg m i) * ω (cidx m i)

lemma cidx_ne (m : ℕ) (i : Fin m → Bool) : cidx m i ≠ 0 := by
  unfold cidx; omega

lemma cidx_lt (m : ℕ) (i : Fin m → Bool) : cidx m i < 2 ^ m + 1 := by
  have := (e m i).isLt
  unfold cidx; omega

lemma sg_cases (m : ℕ) (i : Fin m → Bool) : sg m i = 1 ∨ sg m i = -1 := by
  unfold sg; split_ifs <;> simp

lemma bb_sq (m : ℕ) : bb m ^ 2 = 1 / m := by
  unfold bb; rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

lemma aa_sq (m : ℕ) (hm : 0 < m) : aa m ^ 2 = 1 - 1 / m := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
  unfold aa; rw [Real.sq_sqrt (by rw [bb_sq]; linarith), bb_sq]

lemma gauss_X (m : ℕ) : HasGaussianLaw (Xf m) P0 := by
  let Lc : ℝ →L[ℝ] ((Fin m → Bool) → ℝ) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ ℝ)
  refine ((gauss_coord 0).map_fun Lc).congr (Eventually.of_forall fun ω => ?_)
  funext i
  simp [Lc, Xf]

lemma gauss_Y (m : ℕ) : HasGaussianLaw (Yf m) P0 := by
  have := P0_prob
  have hind : iIndepFun (fun (j : Fin (2 ^ m + 1)) (ω : ℕ → ℝ) => ω j) P0 :=
    indep_coord.precomp Fin.val_injective
  have hV : HasGaussianLaw (fun ω : ℕ → ℝ => fun j : Fin (2 ^ m + 1) => ω j) P0 :=
    iIndepFun.hasGaussianLaw (fun j => gauss_coord j) hind
  let Lm : (Fin (2 ^ m + 1) → ℝ) →L[ℝ] ((Fin m → Bool) → ℝ) :=
    ContinuousLinearMap.pi (fun i =>
      aa m • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 ^ m + 1) => ℝ) 0 +
      (bb m * sg m i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 ^ m + 1) => ℝ)
        ⟨cidx m i, cidx_lt m i⟩)
  refine (hV.map_fun Lm).congr (Eventually.of_forall fun ω => ?_)
  funext i
  simp [Lm, Yf, smul_eq_mul]

lemma upper (m : ℕ) (hm : 1 ≤ m) :
    P0.real {ω | OMA.S_mo_501693.absoluteMaximum (Yf m ω) ≤ 1 / 2} ≤
      Real.exp (-(((2 ^ (m - 1) : ℕ) : ℝ) * gaussianPDFReal 0 1 (Real.sqrt m / 2 + 1))) := by
  have := P0_prob
  set s : ℝ := Real.sqrt m / 2 with hs
  have hsq0 : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hsqpos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmpos
  have hb : bb m * Real.sqrt m = 1 := by unfold bb; field_simp
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    simp [pow_succ]; ring
  set K := 2 ^ (m - 1) with hK
  set S : Finset ℕ := (Finset.range K).image (· + 1) with hS
  set T : Set (ℕ → ℝ) := Set.pi (S : Set ℕ) (fun _ => Set.Icc (-s) s) with hT
  -- step 1: the event forces |ω (k+1)| ≤ s for k < K
  have h1 : {ω : ℕ → ℝ | OMA.S_mo_501693.absoluteMaximum (Yf m ω) ≤ 1 / 2} ⊆ T := by
    intro ω hω
    simp only [Set.mem_setOf_eq, OMA.S_mo_501693.absoluteMaximum] at hω
    rw [hT, Set.mem_pi]
    intro j hj
    rw [hS, Finset.coe_image, Finset.coe_range] at hj
    obtain ⟨k, hk, rfl⟩ := hj
    have hk' : k < K := hk
    have hlt1 : 2 * k < 2 ^ m := by omega
    have hlt2 : 2 * k + 1 < 2 ^ m := by omega
    obtain ⟨i, hi⟩ : ∃ i, e m i = ⟨2 * k, hlt1⟩ := ⟨_, (e m).apply_symm_apply _⟩
    obtain ⟨i', hi'⟩ : ∃ i, e m i = ⟨2 * k + 1, hlt2⟩ := ⟨_, (e m).apply_symm_apply _⟩
    have hc1 : cidx m i = k + 1 := by simp only [cidx, hi]; omega
    have hc2 : cidx m i' = k + 1 := by simp only [cidx, hi']; omega
    have hs1 : sg m i = 1 := by simp only [sg, hi]; rw [if_pos (by omega)]
    have hs2 : sg m i' = -1 := by simp only [sg, hi']; rw [if_neg (by omega)]
    have hY1 : |Yf m ω i| ≤ 1 / 2 :=
      le_trans (Finset.le_sup' (fun i => |Yf m ω i|) (Finset.mem_univ i)) hω
    have hY2 : |Yf m ω i'| ≤ 1 / 2 :=
      le_trans (Finset.le_sup' (fun i => |Yf m ω i|) (Finset.mem_univ i')) hω
    simp only [Yf, hc1, hc2, hs1, hs2] at hY1 hY2
    rw [abs_le] at hY1 hY2
    have hu1 : bb m * ω (k + 1) ≤ 1 / 2 := by nlinarith [hY1.1, hY1.2, hY2.1, hY2.2]
    have hu2 : -(1 / 2) ≤ bb m * ω (k + 1) := by nlinarith [hY1.1, hY1.2, hY2.1, hY2.2]
    have hω' : ω (k + 1) = (bb m * ω (k + 1)) * Real.sqrt m := by
      calc ω (k + 1) = (bb m * Real.sqrt m) * ω (k + 1) := by rw [hb, one_mul]
        _ = _ := by ring
    rw [Set.mem_Icc, hs]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hu2 hsq0]
    · nlinarith [mul_le_mul_of_nonneg_right hu1 hsq0]
  -- step 2: product formula
  have hcard : S.card = K := by
    rw [hS, Finset.card_image_of_injective _ (add_left_injective 1), Finset.card_range]
  have h2 : P0.real T = ((gaussianReal 0 1).real (Set.Icc (-s) s)) ^ K := by
    rw [measureReal_def, hT, P0,
      Measure.infinitePi_pi (fun _ : ℕ => gaussianReal 0 1) (fun _ _ => measurableSet_Icc),
      Finset.prod_const, hcard, ENNReal.toReal_pow, ← measureReal_def]
  -- step 3: one Gaussian factor
  set φ := gaussianPDFReal 0 1 (s + 1) with hφ
  have hq : φ ≤ (gaussianReal 0 1).real (Set.Ioc s (s + 1)) := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
        (fun x _ => gaussianPDFReal_nonneg 0 1 x))]
    calc φ = ∫ _ in Set.Ioc s (s + 1), φ := by
          rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith)]; simp
      _ ≤ ∫ x in Set.Ioc s (s + 1), gaussianPDFReal 0 1 x := by
          apply setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
            (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc
          intro x hx
          have hx2 : x ^ 2 ≤ (s + 1) ^ 2 := by nlinarith [hx.1, hx.2]
          rw [hφ]
          unfold gaussianPDFReal
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          simp only [sub_zero, NNReal.coe_one, mul_one]
          linarith
  have hdisj : Disjoint (Set.Icc (-s) s) (Set.Ioc s (s + 1)) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact absurd hx.2 (not_le.mpr hx'.1)
  have hun := measureReal_union (μ := gaussianReal 0 1) hdisj measurableSet_Ioc
  have hle : (gaussianReal 0 1).real (Set.Icc (-s) s ∪ Set.Ioc s (s + 1)) ≤ 1 :=
    measureReal_le_one
  have hG : (gaussianReal 0 1).real (Set.Icc (-s) s) ≤ Real.exp (-φ) := by
    have := Real.one_sub_le_exp_neg φ
    linarith
  calc P0.real {ω | OMA.S_mo_501693.absoluteMaximum (Yf m ω) ≤ 1 / 2}
      ≤ P0.real T := measureReal_mono h1
    _ = ((gaussianReal 0 1).real (Set.Icc (-s) s)) ^ K := h2
    _ ≤ (Real.exp (-φ)) ^ K := pow_le_pow_left₀ measureReal_nonneg hG K
    _ = Real.exp (-(((K : ℕ) : ℝ) * φ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

lemma lower (m : ℕ) (hm : 1 ≤ m) :
    (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1) / 2 * (2 * Real.exp (-(1 / 4))) ^ m ≤
      ((2 ^ (m - 1) : ℕ) : ℝ) * gaussianPDFReal 0 1 (Real.sqrt m / 2 + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hsq : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = ((n + 1 : ℕ) : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  set r := Real.sqrt ((n + 1 : ℕ) : ℝ) with hr
  set c := (Real.sqrt (2 * Real.pi))⁻¹ with hc
  have hexp : Real.exp (-1) * Real.exp (-(1 / 4)) ^ (n + 1) ≤ Real.exp (-(r / 2 + 1) ^ 2 / 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast at hsq ⊢
    nlinarith [sq_nonneg (r - 2)]
  have hpdf : gaussianPDFReal 0 1 (r / 2 + 1) = c * Real.exp (-(r / 2 + 1) ^ 2 / 2) := by
    unfold gaussianPDFReal
    simp only [sub_zero, NNReal.coe_one, mul_one, hc]
  rw [hpdf]
  have hcast : ((2 ^ (n + 1 - 1) : ℕ) : ℝ) = 2 ^ n := by simp
  rw [hcast]
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  calc c * Real.exp (-1) / 2 * (2 * Real.exp (-(1 / 4))) ^ (n + 1)
      = 2 ^ n * (c * (Real.exp (-1) * Real.exp (-(1 / 4)) ^ (n + 1))) := by ring
    _ ≤ 2 ^ n * (c * Real.exp (-(r / 2 + 1) ^ 2 / 2)) := by gcongr

end OMA.M501693c

open OMA.M501693c in
theorem OMA.solution : OMA.R_mo_501693_R1.H3 := by
  unfold OMA.R_mo_501693_R1.H3 OMA.S_mo_501693.GrowingDimension
  have hP := P0_prob
  refine ⟨P0, Xf, Yf, fun m => 2 / (m : ℝ), 1 / 2,
    (gaussianReal 0 1).real (Set.Icc (-(1 / 2)) (1 / 2)), hP, ?_, ?_, ?_, ?_, ?_⟩
  · -- p > 0
    rw [measureReal_def]
    apply ENNReal.toReal_pos
    · intro h
      have h' := gaussianReal_absolutelyContinuous' (0 : ℝ) (one_ne_zero) h
      rw [Real.volume_Icc] at h'
      norm_num at h'
    · exact measure_ne_top _ _
  · exact tendsto_const_div_atTop_nhds_zero_nat 2
  · intro m hm
    refine ⟨gauss_X m, gauss_Y m, fun i => ⟨?_, ?_, ?_, ?_⟩, fun i j => ?_⟩
    · simp only [Xf]; exact integral_coord 0
    · simp only [Yf]; exact integral_lin _ _ _
    · simp only [Xf]; rw [cov_coord]; simp
    · simp only [Yf]
      rw [cov_lin _ _ _ _ (cidx_ne m i) (cidx_ne m i), if_pos rfl]
      have ha := aa_sq m hm
      have hb := bb_sq m
      rcases sg_cases m i with h | h <;> rw [h] <;> nlinarith
    · simp only [Xf, Yf]
      rw [cov_lin _ _ _ _ (cidx_ne m i) (cidx_ne m j), cov_coord, if_pos rfl]
      have ha := aa_sq m hm
      have hb := bb_sq m
      have hm' : (0 : ℝ) < 1 / (m : ℝ) := by positivity
      rw [show (2 : ℝ) / (m : ℝ) = 2 * (1 / (m : ℝ)) by ring, abs_le]
      rcases sg_cases m i with h1 | h1 <;> rcases sg_cases m j with h2 | h2 <;>
        rw [h1, h2] <;> split_ifs <;> constructor <;> nlinarith
  · -- X probability is constant
    intro m
    have hset : {ω : ℕ → ℝ | OMA.S_mo_501693.absoluteMaximum (Xf m ω) ≤ 1 / 2} =
        (fun ω : ℕ → ℝ => ω 0) ⁻¹' Set.Icc (-(1 / 2)) (1 / 2) := by
      ext ω
      simp [OMA.S_mo_501693.absoluteMaximum, Xf, Finset.sup'_const, abs_le]
    rw [hset, measureReal_def, measureReal_def, ← map_coord 0,
      Measure.map_apply (measurable_pi_apply 0) measurableSet_Icc]
  · -- Y probability tends to 0
    have hR : 1 < 2 * Real.exp (-(1 / 4)) := by
      have := Real.add_one_le_exp (-(1 / 4))
      linarith
    have hC : 0 < (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-1) / 2 := by positivity
    have hKq : Tendsto (fun m : ℕ => ((2 ^ (m - 1) : ℕ) : ℝ) *
        gaussianPDFReal 0 1 (Real.sqrt m / 2 + 1)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_
        ((tendsto_pow_atTop_atTop_of_one_lt hR).const_mul_atTop hC)
      filter_upwards [eventually_ge_atTop 1] with m hm
      exact lower m hm
    have hE := Real.tendsto_exp_neg_atTop_nhds_zero.comp hKq
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hE ?_ ?_
    · exact Eventually.of_forall fun m => measureReal_nonneg
    · filter_upwards [eventually_ge_atTop 1] with m hm
      exact upper m hm
