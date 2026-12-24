import OMAStatements.S_mo_395942

namespace OMA.S_mo_395942
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section

private instance triProb {E : Type} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (tripleLaw P) := by unfold tripleLaw; infer_instance

private instance blockProb (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (blockLaw P) := by unfold blockLaw; infer_instance

private theorem med_meas {E : Type} [MeasurableSpace E] {f : E → ℝ} (hf : Measurable f) :
    Measurable (medOf f) := by unfold medOf median; fun_prop

private theorem median_bound (a b c : ℝ) :
    (median a b c)^2 ≤ |a| * |b| + |a| * |c| + |b| * |c| := by
  have mid (x y z : ℝ) (hxy : x ≤ y) (hyz : y ≤ z) :
      y^2 ≤ |x| * |y| + |x| * |z| + |y| * |z| := by
    have hx := abs_nonneg x
    have hy := abs_nonneg y
    have hz := abs_nonneg z
    by_cases h : 0 ≤ y
    · have e : |y| ≤ |z| := by rw [abs_of_nonneg h]; exact hyz.trans (le_abs_self _)
      nlinarith [mul_le_mul_of_nonneg_left e hy, mul_nonneg hx hy, mul_nonneg hx hz, sq_abs y]
    · have e : |y| ≤ |x| := by rw [abs_of_nonpos (by linarith)]; exact (neg_le_neg hxy).trans (neg_le_abs _)
      nlinarith [mul_le_mul_of_nonneg_right e hy, mul_nonneg hx hz, mul_nonneg hy hz, sq_abs y]
  unfold median
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    rcases le_total b c with h' | h'
    · rw [min_eq_left h', max_eq_right h]; exact mid a b c h h'
    · rw [min_eq_right h']
      rcases le_total a c with t | t
      · rw [max_eq_right t]; linarith only [mid a c b t h']
      · rw [max_eq_left t]; linarith only [mid c a b t h]
  · rw [min_eq_right h, max_eq_left h]
    rcases le_total a c with h' | h'
    · rw [min_eq_left h', max_eq_right h]; linarith only [mid b a c h h']
    · rw [min_eq_right h']
      rcases le_total b c with t | t
      · rw [max_eq_right t]; linarith only [mid b c a t h']
      · rw [max_eq_left t]; linarith only [mid c b a t h]

private theorem med_L2 {E : Type} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    {f : E → ℝ} (hm : Measurable f) (hi : Integrable f P) :
    MemLp (medOf f) 2 (tripleLaw P) := by
  apply (memLp_two_iff_integrable_sq (med_meas hm).aestronglyMeasurable).2
  have ha : Integrable (fun x => |f x|) P := hi.abs
  apply ((ha.mul_prod (ha.comp_fst P)).add (ha.mul_prod (ha.comp_snd P)) |>.add
      ((ha.mul_prod ha).comp_snd P)).mono'
      ((med_meas hm).pow_const 2).aestronglyMeasurable
  filter_upwards with x
  simpa [Real.norm_eq_abs, medOf] using
    median_bound (f x.1) (f x.2.1) (f x.2.2)

private theorem map_three {E : Type} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    {f : E → ℝ} (h : Measurable f) :
    ∫ x, medOf f x ∂tripleLaw P = ∫ x, medOf id x ∂tripleLaw (P.map f) := by
  rw [tripleLaw, tripleLaw, Measure.map_prod_map P P h h,
    Measure.map_prod_map P (P.prod P) h (h.prodMap h)]
  rw [integral_map (h.prodMap (h.prodMap h)).aemeasurable (med_meas measurable_id).aestronglyMeasurable]
  rfl

private theorem med_affine (c b : ℝ) (hc : 0 ≤ c) (v : Triple ℝ) :
    medOf (fun x => c*x+b) v = c * medOf id v + b := by
  simp only [medOf, median, id_eq]
  simp [mul_min_of_nonneg, mul_max_of_nonneg, min_add_add_right, max_add_add_right, hc]

private theorem block_moments (P : Measure ℝ) [IsProbabilityMeasure P]
    (hi : Integrable (fun x : ℝ => x) P) (c m : ℝ) (hc : 0 ≤ c) (hne : c < 2)
    (hs : (P.prod P).map (fun x => x.1+x.2) = P.map (fun x => c*x+(2-c)*m)) :
    MemLp (block c) 2 (blockLaw P) ∧ (∫ x, block c x ∂blockLaw P) = m := by
  let A := medOf (fun x : ℝ × ℝ => x.1+x.2)
  let B := medOf (Prod.fst : ℝ × ℝ → ℝ)
  let Q := blockLaw P
  have ha : MemLp A 2 Q := med_L2 (P.prod P) (by fun_prop)
    ((hi.comp_fst P).add (hi.comp_snd P))
  have hb : MemLp B 2 Q := med_L2 (P.prod P) measurable_fst (hi.comp_fst P)
  have hk : MemLp (medOf id) 2 (tripleLaw P) := med_L2 P measurable_id hi
  have le2 : (1:ENNReal) ≤ 2 := by norm_num
  have firstLaw : (P.prod P).map Prod.fst = P := (measurePreserving_fst (μ := P) (ν := P)).map_eq
  have bmean : ∫ x, B x ∂Q = ∫ x, medOf id x ∂tripleLaw P := by
    change (∫ x, medOf Prod.fst x ∂tripleLaw (P.prod P)) = _
    rw [map_three (P.prod P) measurable_fst, firstLaw]
  have amean : ∫ x, A x ∂Q = c * (∫ x, B x ∂Q) + (2-c)*m := by
    change (∫ x, medOf (fun x : ℝ × ℝ => x.1+x.2) x ∂tripleLaw (P.prod P)) = _
    rw [map_three (P.prod P) (by fun_prop : Measurable (fun x : ℝ × ℝ => x.1+x.2)),
      hs, ← map_three P (by fun_prop : Measurable (fun x : ℝ => c*x+(2-c)*m)), bmean]
    simp_rw [med_affine c ((2-c)*m) hc]
    rw [integral_add ((hk.integrable le2).const_mul c) (integrable_const _),
      integral_const_mul, integral_const]; simp
  constructor
  · change MemLp (fun x => (A x - c*B x)/(2-c)) 2 Q
    simpa only [div_eq_inv_mul, Pi.sub_apply] using
      (ha.sub (hb.const_mul c)).const_mul (2-c)⁻¹
  · change (∫ x, (A x-c*B x)/(2-c) ∂Q) = _
    rw [integral_div, integral_sub (ha.integrable le2) ((hb.integrable le2).const_mul c),
      integral_const_mul, amean]
    field_simp [ne_of_gt (sub_pos.mpr hne)]; ring

private theorem abs_risk {E : Type} [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
    {f : E → ℝ} (h : MemLp f 2 P) :
    (∫ x, |f x - ∫ y, f y ∂P| ∂P)^2 ≤ variance f P := by
  let m := ∫ x, f x ∂P
  have z : MemLp (fun x => |f x-m|) 2 P := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (h.sub (memLp_const m)).norm
  have v := variance_nonneg (fun x => |f x-m|) P
  rw [variance_eq_sub z] at v
  rw [variance_eq_integral h.aemeasurable]
  change (∫ x, |f x-m| ∂P)^2 ≤ ∫ x, (f x-m)^2 ∂P
  simp only [Pi.pow_apply, sq_abs] at v
  linarith only [v]

private theorem risk (P : Measure ℝ) [IsProbabilityMeasure P] (c m : ℝ)
    (hB : MemLp (block c) 2 (blockLaw P))
    (hE : (∫ x, block c x ∂blockLaw P) = m) (k : ℕ) (hk : 0 < k) :
    let R := Measure.pi (fun _ : Fin k => blockLaw P)
    (∫ x, meanBlocks c x ∂ R) = m ∧
    (k:ℝ) * (∫ x, |meanBlocks c x-m| ∂ R)^2 ≤ variance (block c) (blockLaw P) := by
  let Q := blockLaw P
  let R := Measure.pi (fun _ : Fin k => Q)
  let S (x : Fin k → Block) := ∑ i, block c (x i)
  have hp (i : Fin k) := measurePreserving_eval (fun _ : Fin k => Q) i
  have hL (i : Fin k) : MemLp (fun x : Fin k → Block => block c (x i)) 2 R :=
    hB.comp_measurePreserving (hp i)
  have hS : MemLp S 2 R := memLp_finsetSum _ (fun i _ => hL i)
  have hA : MemLp (meanBlocks (k:=k) c) 2 R := by
    change MemLp (fun x => S x / (k:ℝ)) 2 R
    simpa only [div_eq_inv_mul] using hS.const_mul (k:ℝ)⁻¹
  have hmean (i : Fin k) : (∫ x, block c (x i) ∂ R) = m := by
    rw [← hE]
    change _ = ∫ y, block c y ∂Q
    rw [← (hp i).map_eq, integral_map (hp i).measurable.aemeasurable]
    rw [(hp i).map_eq]; exact hB.aestronglyMeasurable
  have hn : (0:ℝ) < k := by exact_mod_cast hk
  have mean : (∫ x, meanBlocks (k:=k) c x ∂ R) = m := by
    simp only [meanBlocks]
    rw [integral_div, integral_finsetSum _ (fun i _ => (hL i).integrable (by norm_num))]
    simp [hmean, hn.ne']
  refine ⟨mean, ?_⟩
  have v := variance_sum_pi (ι := Fin k) (μ := fun _ => Q) (X := fun _ => block c) (fun _ => hB)
  have es : (∑ i : Fin k, fun x : Fin k → Block => block c (x i)) = S := by
    funext x; simp [S, Finset.sum_apply]
  rw [es] at v
  have var : variance (meanBlocks (k:=k) c) R = ((k:ℝ)⁻¹)^2 * ((k:ℝ)*variance (block c) Q) := by
    change variance (fun x => S x / (k:ℝ)) R = _
    simp_rw [div_eq_inv_mul]
    rw [variance_const_mul, v]; simp
  have hr := abs_risk R hA
  rw [mean, var] at hr
  calc
    _ ≤ (k:ℝ) * (((k:ℝ)⁻¹)^2 * ((k:ℝ)*variance (block c) Q)) :=
      mul_le_mul_of_nonneg_left hr hn.le
    _ = _ := by change _ = variance (block c) Q; field_simp

end
end OMA.S_mo_395942

open OMA.S_mo_395942 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_395942.main := by
  intro P _ hP α hα h₂ m _ hs
  let c := (2:ℝ)^(1/α)
  have hα' : 0 < α := by linarith
  have hc : c < 2 := by
    simpa [c] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
      ((div_lt_one hα').mpr hα)
  have e := block_moments P hP c m (by dsimp [c]; positivity) hc hs
  refine ⟨?_,e.1,e.2, risk P c m e.1 e.2⟩
  have t : (1:ℝ)/2 < 1/α := (one_div_lt_one_div_of_lt hα' h₂)
  linarith
