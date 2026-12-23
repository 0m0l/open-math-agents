import OMAStatements.S_mo_236296

/-!
# A self-adjusting walk with reflected increment laws
Credit: @Oceanswave

The quadratic drift identity controls the sum of the first absolute moments.
When the two increments are reflections in law, folding the walk at zero gives
a transition which preserves the Lipschitz constant. This makes the first
absolute moments subadditive. Pairing times j and n-j turns the drift identity
into the conjectured bound at every time. For arbitrary increments the second
moment also controls the full initial interval n α² ≤ α² + σ².
-/

namespace OMA.R_mo_236296_R1

open MeasureTheory ProbabilityTheory Set
open OMA.S_mo_236296
open scoped ENNReal

/-- Each transition adds the increment to an independent draw from a restricted law. -/
lemma branch (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsProbabilityMeasure ν]
    (hx : MemLp (fun x : ℝ => x) 2 μ) (hy : MemLp (fun y : ℝ => y) 2 ν) :
    let T := Measure.map (fun p : ℝ × ℝ => p.1 + p.2) (μ.prod ν)
    Integrable (fun x : ℝ => x ^ 2) T ∧
      (∫ z, z^2 ∂T) = (∫ x, x^2 ∂μ) + 2*(∫ x, x ∂μ)*(∫ y, y ∂ν) +
        μ.real univ * (∫ y, y^2 ∂ν) := by
  dsimp only
  have hx2 := (memLp_two_iff_integrable_sq hx.1).mp hx
  have hy2 := (memLp_two_iff_integrable_sq hy.1).mp hy
  have hi := (hx.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).mul_prod
    (hy.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2))
  have ha := hx2.comp_fst ν
  have hb := hy2.comp_snd μ
  have he : (fun q : ℝ × ℝ => (q.1+q.2)^2) =
      fun q => (q.1^2 + 2 * (q.1*q.2)) + q.2^2 := by funext q; ring
  have hi2 := hi.const_mul 2
  have hp : Integrable (fun q : ℝ × ℝ => (q.1+q.2)^2) (μ.prod ν) := by
    rw [he]
    exact (ha.add hi2).add hb
  refine ⟨(integrable_map_measure (by fun_prop) (by fun_prop)).mpr hp, ?_⟩
  rw [integral_map (by fun_prop) (by fun_prop)]
  change (∫ q : ℝ × ℝ, (q.1 + q.2)^2 ∂μ.prod ν) = _
  have hadd := integral_add (ha.add hi2) hb
  simp only [Pi.add_apply] at hadd
  rw [he,hadd,integral_add ha hi2,integral_const_mul,
    integral_prod_mul (μ := μ) (ν := ν) (fun x : ℝ => x) (fun y : ℝ => y),
    integral_fun_fst (fun x : ℝ => x^2),integral_fun_snd (fun y : ℝ => y^2)]
  simp [smul_eq_mul]
  ring

lemma mass (A B : ProbabilityMeasure ℝ) (n : ℕ) :
    IsProbabilityMeasure (walkLaw A B n) := by
  induction n with
  | zero => change IsProbabilityMeasure (Measure.dirac (0 : ℝ)); infer_instance
  | succ n ih =>
    let := ih
    constructor
    simp only [walkLaw,Measure.add_apply,
      Measure.map_apply (by fun_prop : Measurable (fun p : ℝ × ℝ => p.1+p.2)) MeasurableSet.univ,
      preimage_univ]
    rw [← univ_prod_univ,Measure.prod_prod,Measure.prod_prod]
    simp only [measure_univ,mul_one,Measure.restrict_apply_univ]
    rw [← compl_Ici,measure_add_measure_compl measurableSet_Ici,measure_univ]

lemma squareIntegrable (A B : ProbabilityMeasure ℝ)
    (hA : MemLp (fun x : ℝ => x) 2 (A : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (B : Measure ℝ)) (n : ℕ) :
    MemLp (fun x : ℝ => x) 2 (walkLaw A B n) := by
  induction n with
  | zero =>
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    exact integrable_dirac (by simp)
  | succ n ih =>
    let := mass A B n
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    rw [walkLaw,integrable_add_measure]
    exact ⟨(branch _ _ (ih.mono_measure Measure.restrict_le_self) hA).1,
      (branch _ _ (ih.mono_measure Measure.restrict_le_self) hB).1⟩


/-- Second moment lost to the drift is exactly twice the mean absolute displacement times α. -/
lemma balance (A B : ProbabilityMeasure ℝ) (α σ : ℝ)
    (hA : MemLp (fun x : ℝ => x) 2 (A : Measure ℝ))
    (hB : MemLp (fun x : ℝ => x) 2 (B : Measure ℝ))
    (a : (∫ x, x ∂(A : Measure ℝ)) = -α) (b : (∫ x, x ∂(B : Measure ℝ)) = α)
    (va : variance (fun x : ℝ => x) A = σ^2) (vb : variance (fun x : ℝ => x) B = σ^2)
    (n : ℕ) :
    (∫ x, x^2 ∂walkLaw A B (n+1)) =
      (∫ x, x^2 ∂walkLaw A B n) + (α^2+σ^2) - 2*α*(∫ x, |x| ∂walkLaw A B n) := by
  let μ := walkLaw A B n
  let := mass A B n
  have hx := squareIntegrable A B hA hB n
  have hi : Integrable (fun x : ℝ => x) μ := hx.integrable (by norm_num)
  have hsq : Integrable (fun x : ℝ => x^2) μ := (memLp_two_iff_integrable_sq hx.1).mp hx
  have ha := branch (μ.restrict (Ici 0)) A (hx.mono_measure Measure.restrict_le_self) hA
  have hb := branch (μ.restrict (Iio 0)) B (hx.mono_measure Measure.restrict_le_self) hB
  have eA : (∫ x, x^2 ∂(A : Measure ℝ)) = α^2 + σ^2 := by
    rw [variance_eq_sub hA] at va
    change (∫ x, x^2 ∂(A : Measure ℝ)) - (∫ x, x ∂(A : Measure ℝ))^2 = _ at va
    rw [a] at va
    linarith
  have eB : (∫ x, x^2 ∂(B : Measure ℝ)) = α^2 + σ^2 := by
    rw [variance_eq_sub hB] at vb
    change (∫ x, x^2 ∂(B : Measure ℝ)) - (∫ x, x ∂(B : Measure ℝ))^2 = _ at vb
    rw [b] at vb
    linarith
  have htotal := integral_add_compl measurableSet_Ici hsq (s := Ici 0)
  rw [compl_Ici] at htotal
  have hweight := measureReal_add_measureReal_compl (μ := μ) (s := Ici 0) measurableSet_Ici
  rw [compl_Ici,probReal_univ] at hweight
  have hpos : (∫ x in Ici 0, |x| ∂μ) = ∫ x in Ici 0, x ∂μ :=
    setIntegral_congr_fun measurableSet_Ici (fun x hx => abs_of_nonneg hx)
  have hneg : (∫ x in Iio 0, |x| ∂μ) = -(∫ x in Iio 0, x ∂μ) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Iio (fun x hx => abs_of_neg hx)
  have habs := integral_add_compl (s := Ici 0) measurableSet_Ici hi.abs
  rw [compl_Ici,hpos,hneg] at habs
  rw [walkLaw,integral_add_measure ha.1 hb.1,ha.2,hb.2,a,b,eA,eB]
  simp only [measureReal_restrict_apply_univ]
  change (∫ x in Ici 0, x^2 ∂μ) + 2 * (∫ x in Ici 0, x ∂μ) * -α + μ.real (Ici 0) * _ +
      ((∫ x in Iio 0, x^2 ∂μ) + 2 * (∫ x in Iio 0, x ∂μ) * α + μ.real (Iio 0) * _) = _
  change _ = (∫ x, x^2 ∂μ) + (α^2+σ^2) - 2*α*(∫ x, |x| ∂μ)
  rw [← htotal,← habs,show μ.real (Iio 0) = 1-μ.real (Ici 0) by linarith]
  ring


lemma oscillation {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (x y : ℝ) :
    |f x - f y| ≤ |x-y| := by simpa [Real.dist_eq] using hf.dist_le_mul x y

lemma testIntegrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : Ω → ℝ} (hg : Integrable g μ) {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    Integrable (fun w => f (g w)) μ := by
  refine (hg.abs.add (integrable_const |f 0|)).mono' (hf.continuous.comp_aestronglyMeasurable hg.1) ?_
  filter_upwards with w
  calc
    ‖f (g w)‖ = |(f (g w)-f 0) + f 0| := by rw [sub_add_cancel,Real.norm_eq_abs]
    _ ≤ |f (g w)-f 0| + |f 0| := abs_add_le _ _
    _ ≤ |g w| + |f 0| := by simpa using add_le_add_right (oscillation hf (g w) 0) |f 0|

lemma averagedLip (A : ProbabilityMeasure ℝ) (hA : Integrable (fun x : ℝ => x) A)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    LipschitzWith 1 (fun r : ℝ => ∫ y, f |r+y| ∂(A : Measure ℝ)) := by
  refine LipschitzWith.of_dist_le_mul fun r s => ?_
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  have hi (t : ℝ) : Integrable (fun y : ℝ => f |t+y|) A :=
    testIntegrable ((integrable_const t).add hA).abs hf
  rw [← integral_sub (hi r) (hi s),← Real.norm_eq_abs]
  have bound := norm_integral_le_of_norm_le_const (μ := (A : Measure ℝ)) (C := |r-s|) (f := fun y : ℝ => f |r+y| - f |s+y|)
  apply le_trans (bound ?_)
  · simp
  · filter_upwards with y
    rw [Real.norm_eq_abs]
    exact (oscillation hf _ _).trans (by simpa using abs_abs_sub_abs_le_abs_sub (r+y) (s+y))

/-- For reflected increment laws, folding at zero gives one common transition
on distances for both signs of the initial position. -/
lemma foldedStep (A B : ProbabilityMeasure ℝ)
    (hA : Integrable (fun x : ℝ => x) A) (hB : Integrable (fun x : ℝ => x) B)
    (mirror : (B : Measure ℝ) = Measure.map (fun x : ℝ => -x) (A : Measure ℝ))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hg : Integrable (fun x : ℝ => x) μ)
    {f : ℝ → ℝ} (hf : LipschitzWith 1 f) :
    let W := Measure.map (fun p : ℝ × ℝ => p.1 + p.2) ((μ.restrict (Ici 0)).prod A) +
      Measure.map (fun p : ℝ × ℝ => p.1 + p.2) ((μ.restrict (Iio 0)).prod B)
    (∫ z, f |z| ∂W) = ∫ z, (∫ y, f (abs (|z| + y)) ∂(A : Measure ℝ)) ∂μ := by
  dsimp only
  have ff : Continuous (fun z : ℝ => f |z|) := hf.continuous.comp continuous_abs
  have hi (s : Set ℝ) (ν : ProbabilityMeasure ℝ) (hv : Integrable (fun x : ℝ => x) ν) :
      Integrable (fun p : ℝ × ℝ => f |p.1+p.2|) ((μ.restrict s).prod ν) :=
    testIntegrable (((hg.mono_measure Measure.restrict_le_self).comp_fst (ν : Measure ℝ)).add
      (hv.comp_snd (μ.restrict s))).abs hf
  have im (s : Set ℝ) (ν : ProbabilityMeasure ℝ) (hv : Integrable (fun x : ℝ => x) ν) :
      Integrable (fun z : ℝ => f |z|) (Measure.map (fun p : ℝ × ℝ => p.1 + p.2) ((μ.restrict s).prod ν)) :=
    (integrable_map_measure ff.aestronglyMeasurable (by fun_prop)).mpr (hi s ν hv)
  rw [integral_add_measure (im _ A hA) (im _ B hB),integral_map (by fun_prop) ff.aestronglyMeasurable,
    integral_map (by fun_prop) ff.aestronglyMeasurable,integral_prod _ (hi _ A hA),integral_prod _ (hi _ B hB)]
  have hint := testIntegrable hg.abs (averagedLip A hA hf)
  have hadd := integral_add_compl (s := Ici 0) measurableSet_Ici hint
  rw [compl_Ici] at hadd
  rw [← hadd]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ici
    intro x hx
    simp [abs_of_nonneg (show 0 ≤ x from hx)]
  · apply setIntegral_congr_fun measurableSet_Iio
    intro x hx
    dsimp only [Function.comp_apply]
    rw [mirror,integral_map (by fun_prop) (by exact (ff.comp (continuous_const.add continuous_id)).aestronglyMeasurable)]
    apply integral_congr_ae
    filter_upwards with y
    rw [abs_of_neg (show x < 0 from hx)]
    congr 1
    rw [← abs_neg (x + -y)]
    ring_nf


lemma shifted (A B : ProbabilityMeasure ℝ) (hA : MemLp (fun x : ℝ => x) 2 A)
    (hB : MemLp (fun x : ℝ => x) 2 B)
    (mirror : (B : Measure ℝ) = Measure.map (fun x : ℝ => -x) (A : Measure ℝ))
    (k n : ℕ) (f : ℝ → ℝ) (hf : LipschitzWith 1 f) :
    (∫ x, f |x| ∂walkLaw A B (k+n)) ≤
      (∫ x, f |x| ∂walkLaw A B n) + (∫ x, |x| ∂walkLaw A B k) := by
  have hA' := hA.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hB' := hB.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have step (m : ℕ) (g : ℝ → ℝ) (h : LipschitzWith 1 g) :
      (∫ x, g |x| ∂walkLaw A B (m+1)) =
      ∫ x, (∫ y, g (abs (|x| + y)) ∂(A : Measure ℝ)) ∂walkLaw A B m := by
    let := mass A B m
    exact foldedStep A B hA' hB' mirror _ ((squareIntegrable A B hA hB m).integrable (by norm_num)) h
  induction n generalizing f with
  | zero =>
    let := mass A B k
    have hi := (squareIntegrable A B hA hB k).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    simp only [Nat.add_zero,walkLaw,integral_dirac,abs_zero]
    calc
      _ ≤ ∫ x, f 0 + |x| ∂walkLaw A B k := by
        apply integral_mono (testIntegrable hi.abs hf) ((integrable_const _).add hi.abs)
        intro x
        have := (le_abs_self (f |x| - f 0)).trans (oscillation hf |x| 0)
        simp only [sub_zero,abs_abs] at this
        change f |x| ≤ f 0 + |x|
        linarith
      _ = _ := by rw [integral_add (integrable_const _) hi.abs]; simp
  | succ n ih =>
    rw [Nat.add_succ,step (k+n) f hf,step n f hf]
    exact ih _ (averagedLip A hA' hf)

/-- Summing the drift estimate bounds every Cesàro mean. Subadditivity lets us
pair each time j with n-j to obtain the same pointwise bound with factor two. -/
lemma subadditive_bound (m e : ℕ → ℝ) (a s : ℝ) (ha : 0 < a) (he0 : e 0 = 0)
    (he : ∀ n, 0 ≤ e n) (hstep : ∀ n, e (n+1) = e n + s - 2*a*m n)
    (hsub : ∀ k j, m (k+j) ≤ m k + m j) (n : ℕ) : m n ≤ s/a := by
  have tel (t : ℕ) : 2*a * (∑ j ∈ Finset.range t, m j) = (t : ℝ)*s - e t := by
    induction t with
    | zero => simp [he0]
    | succ t ih => rw [Finset.sum_range_succ,mul_add,ih,hstep,Nat.cast_succ]; ring
  have hs := Finset.sum_le_sum (s := Finset.range (n+1)) (f := fun _ => m n)
    (g := fun j => m j + m (n-j)) (fun j hj => by
      have h := hsub j (n-j)
      rwa [Nat.add_sub_of_le (by have := Finset.mem_range.mp hj; omega)] at h)
  rw [Finset.sum_add_distrib] at hs
  have reflect := Finset.sum_range_reflect m (n+1)
  simp only [Nat.add_sub_cancel] at reflect
  rw [reflect] at hs
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_succ] at hs
  have hmul := mul_le_mul_of_nonneg_left hs ha.le
  have ht := tel (n+1)
  rw [Nat.cast_succ] at ht
  have hn : (0 : ℝ) < (n : ℝ)+1 := by positivity
  apply (le_div_iff₀ ha).2
  apply le_of_mul_le_mul_left (a := (n : ℝ)+1) _ hn
  nlinarith only [hmul,ht,he (n+1)]

lemma symmetric_bound (A B : ProbabilityMeasure ℝ) (α σ : ℝ) (hα : 0 < α)
    (hA : MemLp (fun x : ℝ => x) 2 A) (hB : MemLp (fun x : ℝ => x) 2 B)
    (a : (∫ x, x ∂(A : Measure ℝ)) = -α) (b : (∫ x, x ∂(B : Measure ℝ)) = α)
    (va : variance (fun x : ℝ => x) A = σ^2) (vb : variance (fun x : ℝ => x) B = σ^2)
    (mirror : (B : Measure ℝ) = Measure.map (fun x : ℝ => -x) (A : Measure ℝ)) (n : ℕ) :
    (∫ x, |x| ∂walkLaw A B n) ≤ (α^2+σ^2)/α := by
  refine subadditive_bound _ (fun j => ∫ x, x^2 ∂walkLaw A B j) α (α^2+σ^2) hα
    (by simp [walkLaw]) (fun j => integral_nonneg (fun _ => sq_nonneg _))
    (balance A B α σ hA hB a b va vb) ?_ n
  intro k j
  simpa only [id_eq, add_comm] using shifted A B hA hB mirror k j id LipschitzWith.id


lemma early_bound (A B : ProbabilityMeasure ℝ) (α σ : ℝ) (hα : 0 < α)
    (hA : MemLp (fun x : ℝ => x) 2 A) (hB : MemLp (fun x : ℝ => x) 2 B)
    (a : (∫ x, x ∂(A : Measure ℝ)) = -α) (b : (∫ x, x ∂(B : Measure ℝ)) = α)
    (va : variance (fun x : ℝ => x) A = σ^2) (vb : variance (fun x : ℝ => x) B = σ^2)
    (n : ℕ) (hn : (n : ℝ)*α^2 ≤ α^2+σ^2) :
    (∫ x, |x| ∂walkLaw A B n) ≤ (α^2+σ^2)/α := by
  let := mass A B n
  have hE (j : ℕ) : (∫ x, x^2 ∂walkLaw A B j) ≤ (j : ℝ)*(α^2+σ^2) := by
    induction j with
    | zero => simp [walkLaw]
    | succ j ih =>
      rw [balance A B α σ hA hB a b va vb, Nat.cast_succ]
      have hnon : 0 ≤ ∫ x, |x| ∂walkLaw A B j := integral_nonneg (fun x : ℝ => abs_nonneg x)
      nlinarith [mul_nonneg hα.le hnon]
  have jensen := variance_nonneg (fun x : ℝ => |x|) (walkLaw A B n)
  have hLp : MemLp (fun x : ℝ => |x|) 2 (walkLaw A B n) := (squareIntegrable A B hA hB n).abs
  rw [variance_eq_sub hLp] at jensen
  change 0 ≤ (∫ x, |x|^2 ∂walkLaw A B n) - (∫ x, |x| ∂walkLaw A B n)^2 at jensen
  simp only [sq_abs] at jensen
  have hbound := mul_le_mul_of_nonneg_right (show (∫ x, |x| ∂walkLaw A B n)^2 ≤
      (n : ℝ)*(α^2+σ^2) by linarith [hE n]) (sq_nonneg α)
  have hn' := mul_le_mul_of_nonneg_right hn (show 0 ≤ α^2+σ^2 by positivity)
  apply (le_div_iff₀ hα).2
  have hsq : ((∫ x, |x| ∂walkLaw A B n)*α)^2 ≤ (α^2+σ^2)^2 := by nlinarith only [hbound,hn']
  exact le_of_not_gt (fun h => (not_lt_of_ge hsq) (sq_lt_sq' (by nlinarith [sq_nonneg α,sq_nonneg σ]) h))

/-- Bound the one-step loss of second moment for unequal inward jump laws. -/
def H1 : Prop := ∀ (A B : ProbabilityMeasure ℝ) (α σ : ℝ), 0 < α → 0 ≤ σ →
    MemLp (fun x : ℝ => x) 2 A → MemLp (fun x : ℝ => x) 2 B →
    (∫ x, x ∂(A : Measure ℝ)) = -α → (∫ x, x ∂(B : Measure ℝ)) = α →
    variance (fun x : ℝ => x) A = σ^2 → variance (fun x : ℝ => x) B = σ^2 →
    (B : Measure ℝ) ≠ Measure.map (fun x : ℝ => -x) (A : Measure ℝ) →
    ((∀ᵐ x ∂(A : Measure ℝ), x ≤ 0) ∧ (∀ᵐ x ∂(B : Measure ℝ), 0 ≤ x)) → ∀ n : ℕ, α^2+σ^2 < (n : ℝ)*α^2 →
    (∫ x, x^2 ∂walkLaw A B n) ≤ (∫ x, x^2 ∂walkLaw A B (n+1)) + (α^2+σ^2)

/-- The corresponding loss bound when the walk can jump farther from zero on a branch. -/
def H2 : Prop := ∀ (A B : ProbabilityMeasure ℝ) (α σ : ℝ), 0 < α → 0 ≤ σ →
    MemLp (fun x : ℝ => x) 2 A → MemLp (fun x : ℝ => x) 2 B →
    (∫ x, x ∂(A : Measure ℝ)) = -α → (∫ x, x ∂(B : Measure ℝ)) = α →
    variance (fun x : ℝ => x) A = σ^2 → variance (fun x : ℝ => x) B = σ^2 →
    (B : Measure ℝ) ≠ Measure.map (fun x : ℝ => -x) (A : Measure ℝ) →
    ¬ ((∀ᵐ x ∂(A : Measure ℝ), x ≤ 0) ∧ (∀ᵐ x ∂(B : Measure ℝ), 0 ≤ x)) → ∀ n : ℕ, α^2+σ^2 < (n : ℝ)*α^2 →
    (∫ x, x^2 ∂walkLaw A B n) ≤ (∫ x, x^2 ∂walkLaw A B (n+1)) + (α^2+σ^2)

theorem main : H1 → H2 → type_of% @OMA.S_mo_236296.main := by
  intro inward outward A B α σ hα hσ hA hB a b va vb n
  by_cases mirror : (B : Measure ℝ) = Measure.map (fun x : ℝ => -x) (A : Measure ℝ)
  · exact symmetric_bound A B α σ hα hA hB a b va vb mirror n
  by_cases early : (n : ℝ)*α^2 ≤ α^2+σ^2
  · exact early_bound A B α σ hα hA hB a b va vb n early
  have loss : (∫ x, x^2 ∂walkLaw A B n) ≤
      (∫ x, x^2 ∂walkLaw A B (n+1)) + (α^2+σ^2) := by
    by_cases h : (∀ᵐ x ∂(A : Measure ℝ), x ≤ 0) ∧ (∀ᵐ x ∂(B : Measure ℝ), 0 ≤ x)
    · exact inward A B α σ hα hσ hA hB a b va vb mirror h n (lt_of_not_ge early)
    · exact outward A B α σ hα hσ hA hB a b va vb mirror h n (lt_of_not_ge early)
  rw [balance A B α σ hA hB a b va vb] at loss
  apply (le_div_iff₀ hα).2
  linarith

end OMA.R_mo_236296_R1
