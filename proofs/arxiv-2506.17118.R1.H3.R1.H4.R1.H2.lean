import OMAReductions.R_arxiv_2506_17118_R1_H3_R1_H4_R1
import Mathlib

open OMA.S_arxiv_2506_17118 Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology Classical

private theorem score_moment {n k : ℕ} (hk : 0 < k) (I J : Finset (Fin n))
    (hi : I.card = k) (hj : J.card = k) :
    let L (A : GaussianMatrix n) := Real.sqrt n * ((∑ i ∈ I, ∑ j ∈ J, A (i,j))/(k:ℝ)^2)
    Integrable L (standardLaw n) ∧ Integrable (fun A => L A ^6) (standardLaw n) ∧
    (∫ A, L A ^6 ∂standardLaw n) =
      (∫ x : ℝ, x^6 ∂gaussianReal 0 1) * ((n:ℝ)/(k:ℝ)^2)^3 := by
  intro L
  have : IsProbabilityMeasure (standardLaw n) := by unfold standardLaw; infer_instance
  let f (z : Fin n × Fin n) (A : GaussianMatrix n) := A z
  have mf (z) : Measurable (f z) := measurable_pi_apply _
  have indep : iIndepFun f (standardLaw n) :=
    iIndepFun_pi (Ω := fun _ => ℝ) (μ := fun _ : Fin n × Fin n => gaussianReal 0 1)
      (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have add (s : Finset (Fin n × Fin n)) :
      (standardLaw n).map (∑ j ∈ s, f j) = gaussianReal 0 (s.card : ℝ≥0) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [sum_empty,card_empty,Nat.cast_zero,gaussianReal_zero_var]
      change (standardLaw n).map (fun _ => (0:ℝ)) = _
      simpa only [this.measure_univ,one_smul] using Measure.map_const (standardLaw n) (0:ℝ)
    | @insert j s hj ih =>
      rw [sum_insert hj,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one]
      have e : (standardLaw n).map (f j) = gaussianReal 0 1 :=
        (measurePreserving_eval (α := fun _ => ℝ)
          (fun _ : Fin n × Fin n => gaussianReal 0 1) j).map_eq
      rw [add_comm]
      simpa only [zero_add] using gaussianReal_add_gaussianReal_of_indepFun
        (indep.indepFun_finsetSum_of_notMem (fun _ => mf _) hj) ih e
  let P := I ×ˢ J
  have law : HasLaw (fun A : GaussianMatrix n => ∑ j ∈ P, A j)
      (gaussianReal 0 P.card) (standardLaw n) := by
    have he : (fun A : GaussianMatrix n => ∑ j ∈ P, A j) = ∑ j ∈ P, f j := by
      funext A
      simp [f]
    exact ⟨(Finset.measurable_sum P fun j _ => mf j).aemeasurable,by rw [he]; exact add P⟩
  have v : NNReal.mk ((k:ℝ)^2) (sq_nonneg _) = P.card := by
    ext
    simp [P,hi,hj,pow_two]
  let Y (A : GaussianMatrix n) := (∑ j ∈ P, A j)/(k:ℝ)
  have hc : 0 < P.card := by simp [P,hi,hj,hk]
  have h : HasLaw Y (gaussianReal 0 1) (standardLaw n) := by
    have r := gaussianReal_div_const law (k:ℝ)
    rw [zero_div,v,div_self (by positivity)] at r
    exact r
  have lp : MemLp Y (↑(6:ℕ)) (standardLaw n) := by
    apply (memLp_map_measure_iff (show Measurable (id : ℝ → ℝ) from measurable_id).aestronglyMeasurable
      h.aemeasurable).mp
    rw [h.map_eq]
    exact IsGaussian.memLp_id _ _ (by norm_num)
  have ip : Integrable (fun A => Y A ^ 6) (standardLaw n) := by
    simpa only [Real.norm_eq_abs,(show Even 6 from by decide).pow_abs] using
      lp.integrable_norm_pow (by decide)
  have e : L = fun A => (Real.sqrt n / k) * Y A := by
    funext A
    unfold L Y P
    rw [sum_product]
    field_simp
  rw [e]
  refine ⟨(lp.integrable (by norm_num)).const_mul _,?_,?_⟩
  · simp only [mul_pow]
    exact ip.const_mul _
  · have t : (∫ A, (Y A)^6 ∂standardLaw n) = ∫ x : ℝ, x^6 ∂gaussianReal 0 1 :=
      h.integral_comp (f := fun x : ℝ => x^6) (by fun_prop)
    simp only [mul_pow]
    rw [integral_const_mul,t,mul_comm]
    congr 1
    rw [show 6 = 2 * 3 from rfl, pow_mul,div_pow,Real.sq_sqrt (by positivity)]

private theorem log_integrable {n : ℕ} {ι : Type} (S : Finset ι) (hs : S.Nonempty)
    {q : ℝ} (hq : 0 < q) (L : ι → GaussianMatrix n → ℝ) (hl : ∀ i, Continuous (L i))
    (hi : ∀ i ∈ S, Integrable (L i) (standardLaw n)) :
    Integrable (fun A => Real.log (∑ i ∈ S, Real.exp (q * L i A))) (standardLaw n) := by
  have : IsProbabilityMeasure (standardLaw n) := by unfold standardLaw; infer_instance
  let Z (A : GaussianMatrix n) := ∑ i ∈ S, Real.exp (q * L i A)
  have hz (A) : 0 < Z A := sum_pos (fun _ _ => Real.exp_pos _) hs
  have cz : Continuous Z := by unfold Z; fun_prop
  have ht := integrable_finsetSum S (f := fun i A => |L i A|) (fun i h => (hi i h).abs)
  apply ((integrable_const (Real.log S.card)).add (ht.const_mul q)).mono'
    (cz.log (fun A => (hz A).ne')).aestronglyMeasurable
  filter_upwards with A
  let u := q * (∑ i ∈ S, |L i A|)
  have b (i) (h : i ∈ S) : |q * L i A| ≤ u := by
    rw [abs_mul,abs_of_pos hq]
    exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun j => |L j A|)
      (fun _ _ => abs_nonneg _) h) hq.le
  have hc : (1:ℝ) ≤ S.card := by exact_mod_cast hs.card_pos
  rw [Real.norm_eq_abs]
  change |Real.log (Z A)| ≤ Real.log S.card + u
  apply abs_le.mpr
  constructor
  · obtain ⟨i,hi⟩ := hs
    have low : Real.exp (q * L i A) ≤ Z A :=
      single_le_sum (f := fun j => Real.exp (q * L j A)) (fun _ _ => (Real.exp_pos _).le) hi
    have m := Real.log_le_log (Real.exp_pos _) low
    rw [Real.log_exp] at m
    linarith [(abs_le.mp (b i hi)).1,Real.log_nonneg hc]
  · rw [Real.log_le_iff_le_exp (hz A),Real.exp_add,Real.exp_log (by linarith : 0 < (S.card:ℝ))]
    calc
      Z A ≤ ∑ _i ∈ S, Real.exp u := sum_le_sum fun i h => Real.exp_le_exp.mpr (abs_le.mp (b i h)).2
      _ = _ := by simp

private theorem weighted_six {n : ℕ} {ι : Type} (S : Finset ι) (V : ℝ)
    (L : ι → GaussianMatrix n → ℝ)
    (hi : ∀ i ∈ S, Integrable (fun B => L i B ^6) (standardLaw n))
    (hv : ∀ i ∈ S, (∫ B, L i B ^6 ∂standardLaw n) ≤ V)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) (hs : ∑ i ∈ S, w i = 1) :
    (∫⁻ B, ENNReal.ofReal ((∑ i ∈ S, w i * L i B)^6) ∂standardLaw n) ≤ ENNReal.ofReal V := by
  have hcv : ConvexOn ℝ Set.univ (fun x : ℝ => x^6) := (show Even 6 from by decide).convexOn_pow
  have ht (i) (h : i ∈ S) : Integrable (fun B => w i * L i B ^ 6) (standardLaw n) :=
    (hi i h).const_mul _
  calc
    _ ≤ ∫⁻ B, ENNReal.ofReal (∑ i ∈ S, w i * L i B ^ 6) ∂standardLaw n := by
      apply lintegral_mono
      intro B
      apply ENNReal.ofReal_le_ofReal
      simpa only [smul_eq_mul] using hcv.map_sum_le (p := fun i => L i B) hw hs
        (fun _ _ => Set.mem_univ _)
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum S ht)
        (Eventually.of_forall fun B => sum_nonneg fun i h => mul_nonneg (hw i h) (by positivity)),
        integral_finsetSum S ht]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ ∑ i ∈ S, w i * V := by
          apply sum_le_sum
          intro i h
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (hv i h) (hw i h)
        _ = V := by rw [← sum_mul,hs,one_mul]

private theorem log_partition {n : ℕ} {ι : Type} (S : Finset ι)
    (q V : ℝ) (hq : 0 < q) (L : ι → GaussianMatrix n → ℝ)
    (hl : ∀ i, Continuous (L i))
    (hd : ∀ i, ∀ z : GaussianMatrix n × GaussianMatrix n, ∀ t : ℝ,
      HasDerivAt (fun s => L i ((ContinuousLinearMap.rotation s) z).1)
        (L i ((ContinuousLinearMap.rotation t) z).2) t)
    (hm : ∀ i ∈ S, Integrable (L i) (standardLaw n) ∧
      Integrable (fun B => L i B ^6) (standardLaw n) ∧
      (∫ B, L i B ^6 ∂standardLaw n) ≤ V) :
    let F (A : GaussianMatrix n) := q⁻¹ * Real.log (∑ i ∈ S, Real.exp (q * L i A))
    ∃ G : GaussianMatrix n × GaussianMatrix n → ℝ, Continuous F ∧ Continuous G ∧
    Integrable F (standardLaw n) ∧
    (∀ z : GaussianMatrix n × GaussianMatrix n, ∀ t : ℝ,
      HasDerivAt (fun s => F ((ContinuousLinearMap.rotation s) z).1)
        (G ((ContinuousLinearMap.rotation t) z)) t) ∧
    ∀ A, ∫⁻ B, ENNReal.ofReal ((G (A,B))^6) ∂standardLaw n ≤ ENNReal.ofReal V := by
  intro F
  by_cases hs : S.Nonempty
  · let Z (A : GaussianMatrix n) := ∑ i ∈ S, Real.exp (q * L i A)
    have hz (A) : 0 < Z A := sum_pos (fun _ _ => Real.exp_pos _) hs
    have cz : Continuous Z := by unfold Z; fun_prop
    let w (A) (i) := Real.exp (q * L i A) / Z A
    have cw (i) : Continuous (fun A => w A i) :=
      Continuous.div (by fun_prop) cz fun A => (hz A).ne'
    let G (z : GaussianMatrix n × GaussianMatrix n) := ∑ i ∈ S, w z.1 i * L i z.2
    refine ⟨G, continuous_const.mul (cz.log fun A => (hz A).ne'), ?_,
      (log_integrable S hs hq L hl (fun i h => (hm i h).1)).const_mul _, ?_, ?_⟩
    · exact continuous_finsetSum S fun i _ =>
        ((cw i).comp continuous_fst).mul ((hl i).comp continuous_snd)
    · intro z t
      have d := HasDerivAt.fun_sum (u := S)
        (fun i _ => ((hd i z t).const_mul q).exp)
      have j := (d.log (hz ((ContinuousLinearMap.rotation t) z).1).ne').const_mul q⁻¹
      convert j using 1 <;> try rfl
      unfold G w Z
      rw [sum_div,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [div_mul_eq_mul_div,← mul_div_assoc]
      congr 1
      field_simp
    · intro A
      exact weighted_six S V L (fun i h => (hm i h).2.1) (fun i h => (hm i h).2.2)
        (w A) (fun i _ => div_nonneg (Real.exp_pos _).le (hz A).le)
        (by unfold w; rw [← sum_div]; exact div_self (hz A).ne')
  · refine ⟨fun _ => 0, ?_⟩
    simp [F,not_nonempty_iff_eq_empty.mp hs]
    exact ⟨continuous_const,continuous_const,fun t => hasDerivAt_const t _⟩

theorem OMA.solution : OMA.R_arxiv_2506_17118_R1_H3_R1_H4_R1.H2 := by
  let m := ∫ x : ℝ, x^6 ∂gaussianReal 0 1
  have hn : 0 ≤ m := integral_nonneg fun _ => by positivity
  refine ⟨m + 1, by positivity, ?_⟩
  intro n k hk hkn T ht S F
  have hn' := hk.trans_le hkn
  let U := (S ×ˢ S).filter fun z => (z.1 ∩ z.2).card = k * k / n
  let L (z : Finset (Fin n) × Finset (Fin n)) (A : GaussianMatrix n) :=
    Real.sqrt n * ((∑ i ∈ z.1, ∑ j ∈ z.2, A (i,j))/(k:ℝ)^2)
  have he : F = fun A => ((n:ℝ)/T)⁻¹ * Real.log (∑ z ∈ U, Real.exp (((n:ℝ)/T) * L z A)) := by
    funext A
    unfold F U
    rw [sum_filter,sum_product,inv_div]
  rw [he]
  refine log_partition U _ _ (by positivity) L (by intro i; unfold L; fun_prop) ?_ ?_
  · intro p z t
    unfold L
    simp only [ContinuousLinearMap.rotation_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact ((HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((Real.hasDerivAt_cos t).mul_const (z.1 (i,j))).add
        ((Real.hasDerivAt_sin t).mul_const (z.2 (i,j)))).div_const _).const_mul _
  · intro z hz
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hz).1
    obtain ⟨a,b,c⟩ := score_moment hk z.1 z.2 (mem_powersetCard.mp hi).2
      (mem_powersetCard.mp hj).2
    exact ⟨a,b,c.trans_le (mul_le_mul_of_nonneg_right (show m ≤ m + 1 by linarith)
      (by positivity))⟩
