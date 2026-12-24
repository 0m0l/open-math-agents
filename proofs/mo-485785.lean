import OMAStatements.S_mo_485785
import Mathlib

namespace OMA.W2637

open MeasureTheory ProbabilityTheory

lemma stein_leb (v : ℝ) (hv : 0 < v) (h h' : ℝ → ℝ) (B : ℝ)
    (hd : ∀ s, HasDerivAt h (h' s) s) (hb : ∀ s, |h s| ≤ B) (hb' : ∀ s, |h' s| ≤ B)
    (hm' : Measurable h') :
    ∫ s, s * h s * Real.exp (-s ^ 2 / (2 * v)) = v * ∫ s, h' s * Real.exp (-s ^ 2 / (2 * v)) := by
  have hcont : Continuous h := continuous_iff_continuousAt.2 fun s => (hd s).continuousAt
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hb 0)
  have he : ∀ s : ℝ, Real.exp (-s ^ 2 / (2 * v)) = Real.exp (-(1 / (2 * v)) * s ^ 2) := by
    intro s; congr 1; ring
  have hv2 : 0 < 1 / (2 * v) := by positivity
  have i0 : Integrable fun s : ℝ => Real.exp (-s ^ 2 / (2 * v)) := by
    simp_rw [he]; exact integrable_exp_neg_mul_sq hv2
  have i1 : Integrable fun s : ℝ => s * Real.exp (-s ^ 2 / (2 * v)) := by
    simp_rw [he]; exact integrable_mul_exp_neg_mul_sq hv2
  have ecm : Measurable fun s : ℝ => Real.exp (-s ^ 2 / (2 * v)) := by fun_prop
  have j0 : Integrable fun s : ℝ => h s * Real.exp (-s ^ 2 / (2 * v)) := by
    refine Integrable.mono' (i0.const_mul B) (hcont.measurable.mul ecm).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hb s) (Real.exp_pos _).le
  have j1 : Integrable fun s : ℝ => h' s * Real.exp (-s ^ 2 / (2 * v)) := by
    refine Integrable.mono' (i0.const_mul B) (hm'.mul ecm).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (hb' s) (Real.exp_pos _).le
  have j2 : Integrable fun s : ℝ => s * h s * Real.exp (-s ^ 2 / (2 * v)) := by
    refine Integrable.mono' (i1.norm.const_mul B)
      ((measurable_id.mul hcont.measurable).mul ecm).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun s => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have := hb s
    have h1 : 0 ≤ |s| * |Real.exp (-s ^ 2 / (2 * v))| := by positivity
    nlinarith [abs_nonneg s, abs_nonneg (h s)]
  have key := integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun s : ℝ => h s * Real.exp (-s ^ 2 / (2 * v)))
    (f' := fun s : ℝ => h' s * Real.exp (-s ^ 2 / (2 * v))
        - (1 / v) * (s * h s * Real.exp (-s ^ 2 / (2 * v))))
    (fun s => by
      have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s ^ 2 / (2 * v)))
          (Real.exp (-s ^ 2 / (2 * v)) * (-(2 * s) / (2 * v))) s := by
        have : HasDerivAt (fun s : ℝ => -s ^ 2 / (2 * v)) (-(2 * s) / (2 * v)) s := by
          have := ((hasDerivAt_pow 2 s).neg).div_const (2 * v)
          simpa using this
        exact this.exp
      have h3 : HasDerivAt (fun s : ℝ => h s * Real.exp (-s ^ 2 / (2 * v))) _ s := (hd s).mul h2
      refine h3.congr_deriv ?_
      field_simp
      ring)
    (j1.sub (j2.const_mul _)) j0
  rw [integral_sub j1 (j2.const_mul _), integral_const_mul] at key
  have : ∫ s, s * h s * Real.exp (-s ^ 2 / (2 * v))
      = v * ((1 / v) * ∫ s, s * h s * Real.exp (-s ^ 2 / (2 * v))) := by
    rw [← mul_assoc, mul_one_div_cancel hv.ne', one_mul]
  rw [this]; congr 1; linarith

lemma stein_gauss (v : NNReal) (h h' : ℝ → ℝ) (B : ℝ)
    (hd : ∀ s, HasDerivAt h (h' s) s) (hb : ∀ s, |h s| ≤ B) (hb' : ∀ s, |h' s| ≤ B)
    (hm' : Measurable h') :
    ∫ s, s * h s ∂(gaussianReal 0 v) = v * ∫ s, h' s ∂(gaussianReal 0 v) := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have hvp : (0 : ℝ) < v := by positivity
    rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv]
    simp only [gaussianPDFReal_def, sub_zero, smul_eq_mul]
    have e1 : ∀ s : ℝ, (√(2 * Real.pi * v))⁻¹ * Real.exp (-s ^ 2 / (2 * v)) * (s * h s)
        = (√(2 * Real.pi * v))⁻¹ * (s * h s * Real.exp (-s ^ 2 / (2 * v))) := by
      intro s; ring
    have e2 : ∀ s : ℝ, (√(2 * Real.pi * v))⁻¹ * Real.exp (-s ^ 2 / (2 * v)) * (h' s)
        = (√(2 * Real.pi * v))⁻¹ * (h' s * Real.exp (-s ^ 2 / (2 * v))) := by
      intro s; ring
    simp_rw [e1, e2, integral_const_mul]
    rw [stein_leb v hvp h h' B hd hb hb' hm']
    ring

end OMA.W2637
namespace OMA.W2637

open MeasureTheory ProbabilityTheory

lemma stein_pair {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {E : Type*} [MeasurableSpace E] (R : Ω → E) (U : Ω → ℝ) (hR : Measurable R)
    (hU : Measurable U) (hind : IndepFun R U P) (v : NNReal) (hlaw : P.map U = gaussianReal 0 v)
    (F F' : E → ℝ → ℝ) (B : ℝ)
    (hF : Measurable (fun z : E × ℝ => F z.1 z.2))
    (hF' : Measurable (fun z : E × ℝ => F' z.1 z.2))
    (hd : ∀ r s, HasDerivAt (F r) (F' r s) s)
    (hb : ∀ r s, |F r s| ≤ B) (hb' : ∀ r s, |F' r s| ≤ B) :
    ∫ ω, U ω * F (R ω) (U ω) ∂P = v * ∫ ω, F' (R ω) (U ω) ∂P := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hb (R (Classical.choice
    (nonempty_of_isProbabilityMeasure P))) 0)
  have hmap : P.map (fun ω => (R ω, U ω)) = (P.map R).prod (gaussianReal 0 v) := by
    rw [← hlaw]
    exact hind.map_prod_eq_prod_map_map hR.aemeasurable hU.aemeasurable
  have hRU : Measurable fun ω => (R ω, U ω) := hR.prodMk hU
  have m1 : Measurable (fun z : E × ℝ => z.2 * F z.1 z.2) := measurable_snd.mul hF
  have e1 : ∫ ω, U ω * F (R ω) (U ω) ∂P
      = ∫ z, z.2 * F z.1 z.2 ∂(P.map (fun ω => (R ω, U ω))) :=
    (integral_map hRU.aemeasurable m1.aestronglyMeasurable).symm
  have e2 : ∫ ω, F' (R ω) (U ω) ∂P
      = ∫ z, F' z.1 z.2 ∂(P.map (fun ω => (R ω, U ω))) :=
    (integral_map hRU.aemeasurable hF'.aestronglyMeasurable).symm
  have : IsProbabilityMeasure (P.map R) := Measure.isProbabilityMeasure_map hR.aemeasurable
  have iid : Integrable (fun z : E × ℝ => z.2) ((P.map R).prod (gaussianReal 0 v)) := by
    have h1 : Integrable (fun s : ℝ => s) (gaussianReal 0 v) := by
      have := (memLp_id_gaussianReal (μ := 0) (v := v) 1).integrable le_rfl
      exact this
    exact h1.comp_snd (P.map R)
  have I1 : Integrable (fun z : E × ℝ => z.2 * F z.1 z.2) ((P.map R).prod (gaussianReal 0 v)) := by
    refine Integrable.mono' (iid.norm.const_mul B) m1.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have := hb z.1 z.2
    nlinarith [abs_nonneg z.2, abs_nonneg (F z.1 z.2)]
  have I2 : Integrable (fun z : E × ℝ => F' z.1 z.2) ((P.map R).prod (gaussianReal 0 v)) := by
    refine Integrable.mono' (integrable_const B) hF'.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun z => hb' z.1 z.2
  rw [e1, e2, hmap, integral_prod _ I1, integral_prod _ I2, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
  exact stein_gauss v (F r) (F' r) B (hd r) (hb r) (hb' r)
    (hF'.comp (measurable_const.prodMk measurable_id))

end OMA.W2637
namespace OMA.W2637

open MeasureTheory ProbabilityTheory

noncomputable def S {n : ℕ} (β : ℝ) (x : Fin n → ℝ) : ℝ := ∑ j, Real.exp (β * x j)

noncomputable def p {n : ℕ} (β : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ := Real.exp (β * x i) / S β x

lemma S_pos {n : ℕ} (β : ℝ) (x : Fin n → ℝ) (i : Fin n) : 0 < S β x :=
  lt_of_lt_of_le (Real.exp_pos (β * x i))
    (Finset.single_le_sum (f := fun j => Real.exp (β * x j))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i))

lemma p_nonneg {n : ℕ} (β : ℝ) (x : Fin n → ℝ) (i : Fin n) : 0 ≤ p β x i :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

lemma p_le_one {n : ℕ} (β : ℝ) (x : Fin n → ℝ) (i : Fin n) : p β x i ≤ 1 :=
  div_le_one_of_le₀ (Finset.single_le_sum (f := fun j => Real.exp (β * x j))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i))
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

lemma p_sum {n : ℕ} (β : ℝ) (x : Fin n → ℝ) (i : Fin n) : ∑ j, p β x j = 1 := by
  unfold p
  rw [← Finset.sum_div]
  exact div_self (S_pos β x i).ne'

lemma p_meas {n : ℕ} (β : ℝ) (i : Fin n) : Measurable fun x : Fin n → ℝ => p β x i := by
  unfold p S
  fun_prop

lemma alg1 (N S T β ci : ℝ) (hS : S ≠ 0) :
    (N * (β * ci) * S - N * (β * T)) / S ^ 2 = β * (ci * (N / S) - N / S * (T / S)) := by
  field_simp

lemma p_deriv {n : ℕ} (β : ℝ) (c r : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun s : ℝ => p β (fun j => r j + c j * s) i)
      (β * (c i * p β (fun j => r j + c j * s) i
        - p β (fun j => r j + c j * s) i * ∑ j, c j * p β (fun j => r j + c j * s) j)) s := by
  have hnum : ∀ j, HasDerivAt (fun s : ℝ => Real.exp (β * (r j + c j * s)))
      (Real.exp (β * (r j + c j * s)) * (β * c j)) s := by
    intro j
    have h1 : HasDerivAt (fun s : ℝ => β * (r j + c j * s)) (β * c j) s := by
      have := ((((hasDerivAt_id s).const_mul (c j)).const_add (r j)).const_mul β)
      simpa using this
    exact h1.exp
  have hden := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hnum j)
  have hS := S_pos β (fun j => r j + c j * s) i
  have hdiv := (hnum i).fun_div hden (ne_of_gt hS)
  refine hdiv.congr_deriv ?_
  have t1 : ∑ j, Real.exp (β * (r j + c j * s)) * (β * c j)
      = β * ∑ j, c j * Real.exp (β * (r j + c j * s)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have t2 : ∑ j, c j * p β (fun j => r j + c j * s) j
      = (∑ j, c j * Real.exp (β * (r j + c j * s))) / S β (fun j => r j + c j * s) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ => by unfold p; ring
  rw [t1, t2]
  exact alg1 _ _ _ _ _ hS.ne'

lemma ibp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (X : Ω → (Fin n → ℝ)) (hXm : Measurable X) (hX : HasGaussianLaw X P)
    (hc : ∀ i : Fin n, ∫ ω, X ω i ∂P = 0) (β : ℝ) (i : Fin n) :
    ∫ ω, X ω i * p β (X ω) i ∂P
      = ∫ ω, β * ((∫ ω, X ω i * X ω i ∂P) * p β (X ω) i
          - ∑ j, (∫ ω, X ω i * X ω j ∂P) * (p β (X ω) i * p β (X ω) j)) ∂P := by
  have hXi : ∀ j : Fin n, HasGaussianLaw (fun ω => X ω j) P := fun j =>
    hX.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)
  have hL2 : ∀ j : Fin n, MemLp (fun ω => X ω j) 2 P := fun j => (hXi j).memLp_two
  have hcov : ∀ j k : Fin n, cov[fun ω => X ω j, fun ω => X ω k; P]
      = ∫ ω, X ω j * X ω k ∂P := by
    intro j k
    rw [covariance_eq_sub (hL2 j) (hL2 k)]
    simp [hc]
  set σ : Fin n → ℝ := fun j => ∫ ω, X ω i * X ω j ∂P with hσ
  have hvar : Var[fun ω => X ω i; P] = σ i := by
    rw [← covariance_self (hXi i).aemeasurable, hcov]
  set v : NNReal := Var[fun ω => X ω i; P].toNNReal with hvdef
  have hv : (v : ℝ) = σ i := by
    rw [hvdef, Real.coe_toNNReal _ (variance_nonneg _ _), hvar]
  have hlaw : P.map (fun ω => X ω i) = gaussianReal 0 v := by
    have := (hXi i).map_eq_gaussianReal
    rw [show ∫ ω, (fun ω => X ω i) ω ∂P = 0 from hc i] at this
    exact this
  obtain ⟨c, hcs⟩ : ∃ c : Fin n → ℝ, ∀ j, c j * σ i = σ j := by
    by_cases h0 : σ i = 0
    · refine ⟨0, fun j => ?_⟩
      have hae : (fun ω => X ω i * X ω i) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω => mul_self_nonneg _)
          ((hL2 i).integrable_mul (hL2 i))).1 h0
      have : σ j = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [hae] with ω hω
        have h1 : X ω i = 0 := mul_self_eq_zero.1 hω
        simp [h1]
      simp [this]
    · exact ⟨fun j => σ j / σ i, fun j => div_mul_cancel₀ _ h0⟩
  let L : (Fin n → ℝ) →L[ℝ] (Unit → ℝ) × (Fin n → ℝ) :=
    (ContinuousLinearMap.pi (fun _ : Unit =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)).prod
      (ContinuousLinearMap.pi (fun j : Fin n =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
          - c j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i))
  have hG : HasGaussianLaw (fun ω => ((fun _ : Unit => X ω i),
      (fun j : Fin n => X ω j - c j * X ω i))) P := hX.map L
  have hind0 := HasGaussianLaw.indepFun_of_covariance_eval
    (X := fun (_ : Unit) ω => X ω i) (Y := fun (j : Fin n) ω => X ω j - c j * X ω i) hG
    (fun _ j => by
      rw [covariance_fun_sub_right (hL2 i) (hL2 j) ((hL2 i).const_mul (c j)),
        covariance_const_mul_right, hcov, hcov]
      linarith [hcs j])
  have hind : IndepFun (fun ω (j : Fin n) => X ω j - c j * X ω i) (fun ω => X ω i) P :=
    (hind0.comp (φ := fun f : Unit → ℝ => f ()) (ψ := id)
      (measurable_pi_apply _) measurable_id).symm
  have hRm : Measurable (fun ω (j : Fin n) => X ω j - c j * X ω i) := by fun_prop
  have hUm : Measurable (fun ω => X ω i) := by fun_prop
  have key := stein_pair P (fun ω (j : Fin n) => X ω j - c j * X ω i) (fun ω => X ω i) hRm hUm
    hind v hlaw
    (fun r s => p β (fun j => r j + c j * s) i)
    (fun r s => β * (c i * p β (fun j => r j + c j * s) i
        - p β (fun j => r j + c j * s) i * ∑ j, c j * p β (fun j => r j + c j * s) j))
    (1 + |β| * (|c i| + ∑ j, |c j|))
    (by unfold p S; fun_prop) (by unfold p S; fun_prop)
    (fun r s => p_deriv β c r i s)
    (fun r s => by
      rw [abs_of_nonneg (p_nonneg _ _ _)]
      have := p_le_one β (fun j => r j + c j * s) i
      have h2 : 0 ≤ |β| * (|c i| + ∑ j, |c j|) := by positivity
      linarith)
    (fun r s => by
      rw [abs_mul]
      have hp0 := p_nonneg β (fun j => r j + c j * s) i
      have hp1 := p_le_one β (fun j => r j + c j * s) i
      have h1 : |c i * p β (fun j => r j + c j * s) i| ≤ |c i| := by
        rw [abs_mul, abs_of_nonneg hp0]
        exact mul_le_of_le_one_right (abs_nonneg _) hp1
      have h2 : |∑ j, c j * p β (fun j => r j + c j * s) j| ≤ ∑ j, |c j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_of_nonneg (p_nonneg _ _ _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (p_le_one _ _ _)
      have h3 : |p β (fun j => r j + c j * s) i * ∑ j, c j * p β (fun j => r j + c j * s) j|
          ≤ ∑ j, |c j| := by
        rw [abs_mul, abs_of_nonneg hp0]
        calc p β (fun j => r j + c j * s) i * |∑ j, c j * p β (fun j => r j + c j * s) j|
            ≤ 1 * |∑ j, c j * p β (fun j => r j + c j * s) j| :=
              mul_le_mul_of_nonneg_right hp1 (abs_nonneg _)
          _ ≤ ∑ j, |c j| := by rw [one_mul]; exact h2
      have h4 := abs_sub (c i * p β (fun j => r j + c j * s) i)
        (p β (fun j => r j + c j * s) i * ∑ j, c j * p β (fun j => r j + c j * s) j)
      have h5 : |β| * |c i * p β (fun j => r j + c j * s) i
          - p β (fun j => r j + c j * s) i * ∑ j, c j * p β (fun j => r j + c j * s) j|
          ≤ |β| * (|c i| + ∑ j, |c j|) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      linarith)
  have hx : ∀ ω, (fun j : Fin n => (X ω j - c j * X ω i) + c j * X ω i) = X ω := by
    intro ω; ext j; ring
  simp only [hx] at key
  rw [key, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  have hsum : ∑ j, σ j * (p β (X ω) i * p β (X ω) j)
      = σ i * (p β (X ω) i * ∑ j, c j * p β (X ω) j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hcs j]; ring
  show (v : ℝ) * (β * (c i * p β (X ω) i - p β (X ω) i * ∑ j, c j * p β (X ω) j))
    = β * (σ i * p β (X ω) i - ∑ j, σ j * (p β (X ω) i * p β (X ω) j))
  rw [hsum, hv]
  linear_combination β * p β (X ω) i * hcs i

end OMA.W2637
namespace OMA.W2637

open MeasureTheory ProbabilityTheory

lemma soft_le_sup {n : ℕ} (hn : 0 < n) (β : ℝ) (x : Fin n → ℝ) :
    ∑ i, x i * p β x i
      ≤ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => x i) := by
  set M := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => x i) with hM
  have hxM : ∀ j, x j ≤ M := fun j =>
    Finset.le_sup' (fun i : Fin n => x i) (Finset.mem_univ j)
  calc ∑ i, x i * p β x i ≤ ∑ i, M * p β x i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hxM i) (p_nonneg _ _ _)
    _ = M := by rw [← Finset.mul_sum, p_sum β x ⟨0, hn⟩, mul_one]

lemma S_ge {n : ℕ} (β : ℝ) (x : Fin n → ℝ) (m : ℝ) (hm : ∑ j, (β * x j - m) = 0) :
    (n : ℝ) * Real.exp m ≤ S β x := by
  have h1 : ∀ j, Real.exp m * (1 + (β * x j - m)) ≤ Real.exp (β * x j) := by
    intro j
    have h2 := Real.add_one_le_exp (β * x j - m)
    have e : Real.exp (β * x j) = Real.exp m * Real.exp (β * x j - m) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos m).le
  calc (n : ℝ) * Real.exp m = ∑ j : Fin n, Real.exp m * (1 + (β * x j - m)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hm]
        simp
        ring
    _ ≤ S β x := Finset.sum_le_sum fun j _ => h1 j

lemma gap {n : ℕ} (hn : 0 < n) (hn2 : 2 ≤ n) (β : ℝ) (hβ : 0 ≤ β) (x : Fin n → ℝ) :
    (Real.log n + β * ((∑ j, x j) / n)
        - β * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => x i))
      / (4 * Real.log n) ≤ 1 - ∑ i, p β x i ^ 2 := by
  set M := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => x i) with hM
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => x i)
  have hxM : ∀ j, x j ≤ M := fun j =>
    Finset.le_sup' (fun i : Fin n => x i) (Finset.mem_univ j)
  have hS := S_pos β x i0
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  set t := Real.exp (β * M) / S β x with ht
  have htpos : 0 < t := div_pos (Real.exp_pos _) hS
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hS, hM, hi0]
    exact Finset.single_le_sum (f := fun j => Real.exp (β * x j))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i0)
  have hpt : ∀ i, p β x i ≤ t := fun i =>
    div_le_div_of_nonneg_right
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hxM i) hβ)) hS.le
  have hq : ∑ i, p β x i ^ 2 ≤ t := by
    calc ∑ i, p β x i ^ 2 ≤ ∑ i, p β x i * t :=
          Finset.sum_le_sum fun i _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_left (hpt i) (p_nonneg _ _ _)
      _ = t := by rw [← Finset.sum_mul, p_sum β x i0, one_mul]
  have hL : (1 : ℝ) / 2 < Real.log n := by
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2R
    linarith
  have havg : (∑ j, x j) / n ≤ M := by
    rw [div_le_iff₀ hnR]
    calc ∑ j, x j ≤ ∑ j : Fin n, M := Finset.sum_le_sum fun j _ => hxM j
      _ = M * n := by simp [mul_comm]
  have hSge : (n : ℝ) * Real.exp (β * ((∑ j, x j) / n)) ≤ S β x := by
    apply S_ge
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp
    field_simp
    ring
  have hlogS : Real.log n + β * ((∑ j, x j) / n) ≤ Real.log (S β x) := by
    have := Real.log_le_log (by positivity) hSge
    rwa [Real.log_mul hnR.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have hlogt : Real.log t = β * M - Real.log (S β x) := by
    rw [ht, Real.log_div (Real.exp_pos _).ne' hS.ne', Real.log_exp]
  have hWL : β * ((∑ j, x j) / n) ≤ β * M := mul_le_mul_of_nonneg_left havg hβ
  rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * Real.log n)]
  by_cases hth : t ≤ 1 / 2
  · nlinarith
  · rw [not_le] at hth
    have h1 := Real.one_sub_inv_le_log_of_pos htpos
    have h2 : t⁻¹ * t = 1 := inv_mul_cancel₀ htpos.ne'
    have h3 : t⁻¹ < 2 := by
      by_contra hcon
      rw [not_lt] at hcon
      nlinarith
    have h4 : t⁻¹ - 1 ≤ 2 * (1 - t) := by nlinarith
    nlinarith

lemma quad {n : ℕ} (q : Fin n → ℝ) (σ : Fin n → Fin n → ℝ) (hq0 : ∀ i, 0 ≤ q i)
    (hq1 : ∑ i, q i = 1) (a2 : ℝ)
    (h : ∀ i j, i ≠ j → a2 ≤ σ i i + σ j j - 2 * σ i j) :
    a2 / 2 * (1 - ∑ i, q i ^ 2) ≤ ∑ i, (σ i i * q i - ∑ j, σ i j * (q i * q j)) := by
  have e1 : ∑ i, (σ i i * q i - ∑ j, σ i j * (q i * q j))
      = ∑ i, ∑ j, (1 / 2) * (q i * q j * (σ i i + σ j j - 2 * σ i j)) := by
    have a1 : ∀ i, ∑ j, (1 / 2) * (q i * q j * (σ i i + σ j j - 2 * σ i j))
        = (1 / 2) * (σ i i * q i) + (1 / 2) * (q i * ∑ j, q j * σ j j)
          - ∑ j, σ i j * (q i * q j) := by
      intro i
      have : ∀ j, (1 / 2) * (q i * q j * (σ i i + σ j j - 2 * σ i j))
          = (1 / 2) * (σ i i * q i) * q j + (1 / 2) * q i * (q j * σ j j)
            - σ i j * (q i * q j) := by
        intro j; ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hq1]
      ring
    simp_rw [a1]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, hq1]
    have : ∑ j, q j * σ j j = ∑ i, σ i i * q i := Finset.sum_congr rfl fun j _ => by ring
    rw [this]
    ring
  have e2 : 1 - ∑ i, q i ^ 2 = ∑ i, ∑ j, (if i = j then 0 else q i * q j) := by
    have a1 : ∀ i, ∑ j, (if i = j then 0 else q i * q j) = q i - q i ^ 2 := by
      intro i
      have : ∀ j, (if i = j then 0 else q i * q j)
          = q i * q j - (if i = j then q i * q j else 0) := by
        intro j; split_ifs <;> ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hq1, Finset.sum_ite_eq]
      simp
      ring
    simp_rw [a1]
    rw [Finset.sum_sub_distrib, hq1]
  rw [e1, e2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with hij
  · subst hij
    have : σ i i + σ i i - 2 * σ i i = 0 := by ring
    rw [this]; simp
  · have h1 := h i j hij
    have h2 : 0 ≤ q i * q j := mul_nonneg (hq0 i) (hq0 j)
    nlinarith

end OMA.W2637
namespace OMA.W2637

open MeasureTheory ProbabilityTheory

lemma sup_meas {n : ℕ} (hn : 0 < n) :
    Measurable fun x : Fin n → ℝ =>
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => x i) := by
  have h := Finset.measurable_sup' (s := (Finset.univ : Finset (Fin n)))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (f := fun (i : Fin n) (x : Fin n → ℝ) => x i)
    (fun i _ => measurable_pi_apply i)
  have e : (fun x : Fin n → ℝ =>
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => x i))
      = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          (fun (i : Fin n) (x : Fin n → ℝ) => x i) := by
    funext x
    exact (Finset.sup'_apply (C := fun _ : Fin n → ℝ => ℝ) (s := Finset.univ)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun (i : Fin n) (x : Fin n → ℝ) => x i) x).symm
  rw [e]; exact h

lemma core {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) (X : Ω → (Fin n → ℝ)) (hXm : Measurable X) (hX : HasGaussianLaw X P)
    (hc : ∀ i : Fin n, ∫ ω, X ω i ∂P = 0) (a : ℝ) (ha : 0 < a)
    (hsep : ∀ i j : Fin n, i ≠ j → a ^ 2 ≤ ∫ ω, (X ω i - X ω j) ^ 2 ∂P) :
    (1 / 9 : ℝ) * a * Real.sqrt (Real.log (n : ℝ)) ≤
      ∫ ω, Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => X ω i) ∂P := by
  have hXi : ∀ j : Fin n, HasGaussianLaw (fun ω => X ω j) P := fun j =>
    hX.map_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j)
  have hL2 : ∀ j : Fin n, MemLp (fun ω => X ω j) 2 P := fun j => (hXi j).memLp_two
  have hint : ∀ j : Fin n, Integrable (fun ω => X ω j) P := fun j => (hXi j).integrable
  have hprod : ∀ j k : Fin n, Integrable (fun ω => X ω j * X ω k) P := fun j k =>
    (hL2 j).integrable_mul (hL2 k)
  set Mf : Ω → ℝ := fun ω =>
    Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => X ω i) with hMf
  have hMm : Measurable Mf := (sup_meas hn).comp hXm
  have hMint : Integrable Mf P := by
    refine Integrable.mono' (integrable_finsetSum Finset.univ (fun j _ => (hint j).norm))
      hMm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ)
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i : Fin n => X ω i)
    show ‖Mf ω‖ ≤ ∑ j, ‖X ω j‖
    rw [hMf]
    simp only
    rw [hi0]
    exact Finset.single_le_sum (f := fun j => ‖X ω j‖) (fun j _ => norm_nonneg _)
      (Finset.mem_univ i0)
  have hM0 : 0 ≤ ∫ ω, Mf ω ∂P := by
    rw [← hc ⟨0, hn⟩]
    exact integral_mono (hint _) hMint fun ω =>
      Finset.le_sup' (fun i : Fin n => X ω i) (Finset.mem_univ _)
  by_cases hn2 : 2 ≤ n
  swap
  · have h1 : n = 1 := by omega
    subst h1
    simpa using hM0
  have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnR : (0 : ℝ) < n := by linarith
  set L := Real.log (n : ℝ) with hLdef
  have hL : (1 : ℝ) / 2 < L := by
    have h1 := Real.log_two_gt_d9
    have h2 : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2R
    linarith
  have hLpos : 0 < L := by linarith
  set s := Real.sqrt L with hs
  have hspos : 0 < s := Real.sqrt_pos.2 hLpos
  have hs2 : s ^ 2 = L := Real.sq_sqrt hLpos.le
  set β := s / a with hβ
  have hβpos : 0 < β := div_pos hspos ha
  set σ : Fin n → Fin n → ℝ := fun i j => ∫ ω, X ω i * X ω j ∂P with hσ
  have hd : ∀ i j : Fin n, i ≠ j → a ^ 2 ≤ σ i i + σ j j - 2 * σ i j := by
    intro i j hij
    have h1 := hsep i j hij
    have e : ∫ ω, (X ω i - X ω j) ^ 2 ∂P = σ i i + σ j j - 2 * σ i j := by
      have : ∀ ω, (X ω i - X ω j) ^ 2
          = X ω i * X ω i + X ω j * X ω j - 2 * (X ω i * X ω j) := by
        intro ω; ring
      simp_rw [this]
      rw [integral_sub (show Integrable (fun ω => X ω i * X ω i + X ω j * X ω j) P from
          (hprod i i).add (hprod j j)) ((hprod i j).const_mul 2),
        integral_add (hprod i i) (hprod j j), integral_const_mul]
    rw [e] at h1; exact h1
  have hpm : ∀ i : Fin n, Measurable fun ω => p β (X ω) i := fun i => (p_meas β i).comp hXm
  set c0 := β * (a ^ 2 / 2) / (4 * L) with hc0
  have hc0pos : 0 < c0 := by positivity
  -- pointwise lower bound
  have hpw : ∀ ω, c0 * L + c0 * β / n * (∑ j, X ω j) - c0 * β * Mf ω
      ≤ ∑ i, β * (σ i i * p β (X ω) i - ∑ j, σ i j * (p β (X ω) i * p β (X ω) j)) := by
    intro ω
    have h1 := quad (fun i => p β (X ω) i) σ (fun i => p_nonneg _ _ _)
      (p_sum β (X ω) ⟨0, hn⟩) (a ^ 2) hd
    have h2 := gap hn hn2 β hβpos.le (X ω)
    rw [← Finset.mul_sum]
    have h3 : c0 * L + c0 * β / n * (∑ j, X ω j) - c0 * β * Mf ω
        = β * (a ^ 2 / 2 * ((L + β * ((∑ j, X ω j) / n) - β * Mf ω) / (4 * L))) := by
      rw [hc0]; field_simp
    rw [h3]
    refine mul_le_mul_of_nonneg_left ?_ hβpos.le
    refine le_trans (mul_le_mul_of_nonneg_left h2 (by positivity)) h1
  -- integrability
  have hXp : ∀ i : Fin n, Integrable (fun ω => X ω i * p β (X ω) i) P := by
    intro i
    refine Integrable.mono' (hint i).norm (((measurable_pi_apply i).comp hXm).mul (hpm i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul, Real.norm_eq_abs (p β (X ω) i), abs_of_nonneg (p_nonneg _ _ _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (p_le_one _ _ _)
  have hG : ∀ i : Fin n, Integrable (fun ω => β * (σ i i * p β (X ω) i
      - ∑ j, σ i j * (p β (X ω) i * p β (X ω) j))) P := by
    intro i
    have hm : Measurable (fun ω => β * (σ i i * p β (X ω) i
        - ∑ j, σ i j * (p β (X ω) i * p β (X ω) j))) :=
      (((hpm i).const_mul _).sub (Finset.measurable_fun_sum _
        (fun j _ => ((hpm i).mul (hpm j)).const_mul _))).const_mul β
    refine Integrable.mono' (integrable_const (β * (|σ i i| + ∑ j, |σ i j|)))
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hβpos]
    refine mul_le_mul_of_nonneg_left ?_ hβpos.le
    have hp0 := p_nonneg β (X ω) i
    have hp1 := p_le_one β (X ω) i
    have h1 : |σ i i * p β (X ω) i| ≤ |σ i i| := by
      rw [abs_mul, abs_of_nonneg hp0]
      exact mul_le_of_le_one_right (abs_nonneg _) hp1
    have h2 : |∑ j, σ i j * (p β (X ω) i * p β (X ω) j)| ≤ ∑ j, |σ i j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_of_nonneg (mul_nonneg hp0 (p_nonneg _ _ _))]
      refine mul_le_of_le_one_right (abs_nonneg _) ?_
      calc p β (X ω) i * p β (X ω) j ≤ 1 * 1 :=
            mul_le_mul hp1 (p_le_one _ _ _) (p_nonneg _ _ _) zero_le_one
        _ = 1 := one_mul 1
    have h4 := abs_sub (σ i i * p β (X ω) i) (∑ j, σ i j * (p β (X ω) i * p β (X ω) j))
    linarith
  have hsumX : Integrable (fun ω => ∑ j, X ω j) P :=
    integrable_finsetSum Finset.univ (fun j _ => hint j)
  -- chain of integrals
  have step1 : ∫ ω, ∑ i, X ω i * p β (X ω) i ∂P ≤ ∫ ω, Mf ω ∂P :=
    integral_mono (integrable_finsetSum Finset.univ (fun i _ => hXp i)) hMint
      fun ω => soft_le_sup hn β (X ω)
  have step2 : ∫ ω, ∑ i, X ω i * p β (X ω) i ∂P
      = ∫ ω, ∑ i, β * (σ i i * p β (X ω) i
          - ∑ j, σ i j * (p β (X ω) i * p β (X ω) j)) ∂P := by
    rw [integral_finsetSum Finset.univ (fun i _ => hXp i),
      integral_finsetSum Finset.univ (fun i _ => hG i)]
    exact Finset.sum_congr rfl fun i _ => ibp P X hXm hX hc β i
  have step3 : ∫ ω, (c0 * L + c0 * β / n * (∑ j, X ω j) - c0 * β * Mf ω) ∂P
      ≤ ∫ ω, ∑ i, β * (σ i i * p β (X ω) i
          - ∑ j, σ i j * (p β (X ω) i * p β (X ω) j)) ∂P :=
    integral_mono (((integrable_const _).add (hsumX.const_mul _)).sub (hMint.const_mul _))
      (integrable_finsetSum Finset.univ (fun i _ => hG i)) hpw
  have step4 : ∫ ω, (c0 * L + c0 * β / n * (∑ j, X ω j) - c0 * β * Mf ω) ∂P
      = c0 * L - c0 * β * ∫ ω, Mf ω ∂P := by
    rw [integral_sub (show Integrable (fun ω => c0 * L + c0 * β / n * (∑ j, X ω j)) P from
        (integrable_const _).add (hsumX.const_mul _)) (hMint.const_mul _),
      integral_add (integrable_const _) (hsumX.const_mul _), integral_const_mul,
      integral_const_mul, integral_finsetSum Finset.univ (fun j _ => hint j)]
    simp [hc]
    exact integral_const_mul _ _
  have e1 : c0 * L = a * s / 8 := by
    rw [hc0, hβ, ← hs2]; field_simp; ring
  have e2 : c0 * β = 1 / 8 := by
    rw [hc0, hβ, ← hs2]; field_simp; ring
  have fin : a * s / 8 - 1 / 8 * ∫ ω, Mf ω ∂P ≤ ∫ ω, Mf ω ∂P := by
    rw [← e1, ← e2, ← step4]
    exact le_trans step3 (step2 ▸ step1)
  show 1 / 9 * a * s ≤ ∫ ω, Mf ω ∂P
  linarith

end OMA.W2637

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_485785.main := by
  refine ⟨1 / 9, by norm_num, ?_⟩
  intro n hn Ω _ P _ X hX hc a ha hsep
  have hae : AEMeasurable X P := hX.aemeasurable
  have hG : IsGaussian (P.map X) := hX.isGaussian_map
  have hprob : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hae
  have hid : HasGaussianLaw (fun x : Fin n → ℝ => x) (P.map X) := IsGaussian.hasGaussianLaw_id
  have key := OMA.W2637.core (P.map X) hn (fun x : Fin n → ℝ => x) measurable_id hid
    (fun i => by
      rw [integral_map hae (measurable_pi_apply i).aestronglyMeasurable]
      exact hc i)
    a ha
    (fun i j hij => by
      have hm : Measurable fun x : Fin n → ℝ => (x i - x j) ^ 2 := by fun_prop
      rw [integral_map hae hm.aestronglyMeasurable]
      exact hsep i j hij)
  rw [integral_map hae (OMA.W2637.sup_meas hn).aestronglyMeasurable] at key
  exact key
