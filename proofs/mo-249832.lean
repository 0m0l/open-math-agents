import OMAStatements.S_mo_249832
import Mathlib

-- Credit: @Oceanswave
-- Bounded estimates give uniform moment bounds and a probability-tail bound on
-- mean error. Under strong concavity, two directional derivatives along the
-- parameter segment control the distance to a maximizer by the empirical score.
-- Jensen gives the moment inequality, and independence cancels the off-diagonal
-- terms in the second moment of a centered score sum. A dense parameter search
-- constructs a measurable maximizer for every positive sample size.

open OMA.S_mo_249832 MeasureTheory Filter ProbabilityTheory TopologicalSpace
open scoped Topology RealInnerProductSpace

namespace OMA.S_mo_249832.Proof


theorem bounded_parameter {d : ℕ} {S : Type*} [MeasurableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] {f : Parameter d → S → ℝ} {θ : Parameter d}
    {Θ : Set (Parameter d)} {est : Estimator d S}
    (hθ : θ ∈ Θ) (hB : Bornology.IsBounded Θ) (hm : IsMLE Θ f est) :
    (∀ n : ℕ, 0 < n → ∀ p : ℝ, 0 < p →
      Integrable (fun xs => ‖est n xs‖ ^ p) (sampleLaw P n)) ∧
    ((∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ =>
      sampleLaw P n {xs | ε ≤ ‖est n xs - θ‖}) atTop (𝓝 0)) →
      Tendsto (meanError P θ est) atTop (𝓝 0)) := by
  obtain ⟨C,hC⟩ : ∃ C : ℝ, ∀ x ∈ Θ, ‖x‖ ≤ C := isBounded_iff_forall_norm_le.mp hB
  have h0 : 0 ≤ C := (norm_nonneg θ).trans (hC θ hθ)
  have norm_bound {n : ℕ} (hn : 0<n) (xs : Fin n → S) : ‖est n xs‖ ≤ C :=
    hC _ ((hm n hn).2 xs).1
  have diff_bound {n : ℕ} (hn : 0<n) (xs : Fin n → S) : ‖est n xs-θ‖ ≤ 2*C := by
    linarith [norm_sub_le (est n xs) θ, norm_bound hn xs,hC θ hθ]
  have law (n : ℕ) : IsProbabilityMeasure (sampleLaw P n) := by unfold sampleLaw; infer_instance
  constructor
  · intro n hn p hp
    have := law n
    refine (integrable_const (C^p : ℝ)).mono' (((hm n hn).1.norm.pow_const p).aestronglyMeasurable) ?_
    filter_upwards with xs
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (norm_bound hn xs) hp.le
  intro consistent
  have estimate (n : ℕ) (hn : 0<n) (ε : ℝ) (he : 0≤ε) :
      meanError P θ est n ≤ ε + (sampleLaw P n).real {xs | ε ≤ ‖est n xs-θ‖} * (2*C) := by
    have := law n
    let A : Set (Fin n → S) := {xs | ε ≤ ‖est n xs-θ‖}
    have mA : MeasurableSet A := measurableSet_le measurable_const (((hm n hn).1.sub measurable_const).norm)
    have hi : Integrable (A.indicator (fun _ => 2*C)) (sampleLaw P n) :=
      (integrable_const _).indicator mA
    calc
      meanError P θ est n ≤ ∫ x, (ε + A.indicator (fun _ => 2*C) x) ∂sampleLaw P n := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ((integrable_const _).add hi)
        filter_upwards with x
        change ‖est n x-θ‖ ≤ ε + A.indicator (fun _ => 2*C) x
        by_cases hx : x ∈ A
        · rw [Set.indicator_of_mem hx]
          linarith [diff_bound hn x]
        · rw [Set.indicator_of_notMem hx,add_zero]
          exact le_of_lt (lt_of_not_ge hx)
      _ = _ := by rw [integral_add (integrable_const _) hi,integral_const,integral_indicator_const _ mA]; simp [A,smul_eq_mul]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have half : 0 < ε/2 := by linarith
  let bad (n : ℕ) := (sampleLaw P n).real {xs | ε/2 ≤ ‖est n xs-θ‖}
  have small : Tendsto bad atTop (𝓝 0) := by
    simpa [bad,Measure.real,Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (consistent (ε/2) half)
  have scaled : Tendsto (fun n => bad n * (2*C)) atTop (𝓝 0) := by simpa using small.mul_const (2*C)
  filter_upwards [eventually_gt_atTop (0:ℕ),scaled.eventually_lt_const half] with n hn hs
  have hp : 0 ≤ meanError P θ est n := integral_nonneg fun _ => norm_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hp]
  have hb := estimate n hn (ε/2) half.le
  change meanError P θ est n ≤ ε/2 + bad n * (2*C) at hb
  linarith


private lemma slope_gap {d} {F : Parameter d → ℝ} {κ : ℝ}
    (sc : StrongConcaveOn Set.univ κ F) (x y gx gy : Parameter d)
    (hx : HasGradientAt F gx x) (hy : HasGradientAt F gy y) :
    κ * ‖y-x‖^2 ≤ ⟪gx,y-x⟫ - ⟪gy,y-x⟫ := by
  let L : ℝ →ᵃ[ℝ] Parameter d := AffineMap.lineMap x y
  let G := fun t : ℝ => F (L t) + κ/2 * ‖L t‖^2
  have conc : ConcaveOn ℝ Set.univ G := (strongConcaveOn_iff_convex.mp sc).comp_affineMap L
  have line (t : ℝ) : HasDerivAt L (y-x) t := AffineMap.hasDerivAt_lineMap
  have deriv (t : ℝ) (g : Parameter d) (hg : HasGradientAt F g (L t)) :
      HasDerivAt G (⟪g,y-x⟫ + (κ/2) * (2 * ⟪L t,y-x⟫)) t := by
    apply HasDerivAt.add
    · exact hg.hasFDerivAt.comp_hasDerivAt t (line t)
    · exact ((line t).norm_sq).const_mul _
  have hzero := deriv 0 gx (by simpa [L] using hx)
  have hone := deriv 1 gy (by simpa [L] using hy)
  have bound := (conc.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hone).trans
    (conc.slope_le_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hzero)
  simp only [L,AffineMap.lineMap_apply_one,AffineMap.lineMap_apply_zero] at bound
  have sq : ⟪y,y-x⟫ - ⟪x,y-x⟫ = ‖y-x‖^2 := by rw [← inner_sub_left, real_inner_self_eq_norm_sq]
  rw [← sq]
  linarith only [bound]

theorem empirical_bound {d n} {S : Type*} (xs : Fin n → S)
    (F : S → Parameter d → ℝ) (g : Parameter d → S → Parameter d)
    (x y : Parameter d) {κ : ℝ} (hk : 0<κ) (hn : 0<n)
    (sc : ∀ z, StrongConcaveOn Set.univ κ (F z))
    (grad : ∀ u z, HasGradientAt (F z) (g u z) u)
    (best : ∀ u, (∑ i, F (xs i) u) ≤ ∑ i, F (xs i) y) :
    ‖y-x‖ ≤ ‖∑ i, g x (xs i)‖ / ((n:ℝ)*κ) := by
  let L : ℝ →ᵃ[ℝ] Parameter d := AffineMap.lineMap x y
  have der : HasDerivAt (fun t : ℝ => ∑ i, F (xs i) (L t))
      (∑ i, ⟪g y (xs i), y-x⟫) 1 := by
    apply HasDerivAt.fun_sum
    intro i _
    have hy : L 1 = y := by simp [L]
    have hg : HasGradientAt (F (xs i)) (g y (xs i)) (L 1) := by simpa only [hy] using grad y (xs i)
    exact hg.hasFDerivAt.comp_hasDerivAt 1 (AffineMap.hasDerivAt_lineMap (a := x) (b := y))
  have mx : IsLocalMax (fun t : ℝ => ∑ i, F (xs i) (L t)) 1 := by
    exact Filter.Eventually.of_forall (fun t => by simpa [L] using best (L t))
  have zero := der.deriv.symm.trans mx.deriv_eq_zero
  have sumgap := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ =>
    slope_gap (sc (xs i)) x y _ _ (grad x (xs i)) (grad y (xs i)))
  rw [Finset.sum_sub_distrib,zero,sub_zero,← sum_inner] at sumgap
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sumgap
  have b := sumgap.trans (real_inner_le_norm _ _)
  apply (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hn) hk)).mpr
  by_cases hyx : 0 < ‖y-x‖
  · apply (le_of_mul_le_mul_right _ hyx)
    nlinarith only [b]
  · have z : ‖y-x‖ = 0 := le_antisymm (le_of_not_gt hyx) (norm_nonneg _)
    simp [z]


theorem sample_moments {d n : ℕ} {S : Type*} [MeasurableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] {x : Parameter d} {Y : (Fin n → S) → Parameter d}
    {g : S → Parameter d} (hY : Measurable Y) (_hg : Measurable g)
    {κ p : ℝ} (hk : 0<κ) (hp : 1≤p) (hn : 0<n)
    (hI : Integrable (fun z => ‖g z‖^p) P)
    (hbound : ∀ xs, ‖Y xs-x‖ ≤ ‖∑ i, g (xs i)‖ / ((n:ℝ)*κ)) :
    Integrable (fun xs => ‖Y xs‖^p) (sampleLaw P n) ∧
    (∫ xs, ‖Y xs-x‖^p ∂sampleLaw P n) ≤ (∫ z, ‖g z‖^p ∂P) / κ^p := by
  have law : IsProbabilityMeasure (sampleLaw P n) := by unfold sampleLaw; infer_instance
  have npos : 0<(n:ℝ) := by exact_mod_cast hn
  have ppos : 0 ≤ p := by linarith
  let A := fun (xs : Fin n → S) => (∑ i, ‖g (xs i)‖^p) / (n:ℝ) / κ^p
  have dominates (xs : Fin n → S) : ‖Y xs-x‖^p ≤ A xs := by
    have jensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
      (fun _ : Fin n => (n:ℝ)⁻¹) (fun i => ‖g (xs i)‖) (fun _ _ => by positivity)
      (by simp [npos.ne']) (fun _ _ => norm_nonneg _) hp
    simp only [← Finset.mul_sum] at jensen
    have avg : ‖Y xs-x‖ ≤ ((n:ℝ)⁻¹ * ∑ i, ‖g (xs i)‖)/κ := by
      calc
        _ ≤ ‖∑ i, g (xs i)‖ / ((n:ℝ)*κ) := hbound xs
        _ ≤ (∑ i, ‖g (xs i)‖) / ((n:ℝ)*κ) := div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
        _ = _ := by ring
    calc
      _ ≤ (((n:ℝ)⁻¹ * ∑ i, ‖g (xs i)‖)/κ)^p := Real.rpow_le_rpow (norm_nonneg _) avg ppos
      _ = _ := Real.div_rpow (by positivity) hk.le p
      _ ≤ ((n:ℝ)⁻¹ * ∑ i, ‖g (xs i)‖^p)/κ^p := div_le_div_of_nonneg_right jensen (by positivity)
      _ = _ := by unfold A; ring
  have coord (i : Fin n) : MeasurePreserving (Function.eval i) (sampleLaw P n) P :=
    measurePreserving_eval (fun _ => P) i
  have hi (i : Fin n) : Integrable (fun xs : Fin n → S => ‖g (xs i)‖^p) (sampleLaw P n) :=
    (coord i).integrable_comp_of_integrable hI
  have ai : Integrable A (sampleLaw P n) := ((integrable_finsetSum _ (fun i _ => hi i)).div_const _).div_const _
  have ei : Integrable (fun xs => ‖Y xs - x‖^p) (sampleLaw P n) := by
    refine ai.mono' (((hY.sub measurable_const).norm.pow_const p).aestronglyMeasurable) ?_
    filter_upwards with xs
    simpa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using dominates xs
  constructor
  · have dom := (ei.add (integrable_const (‖x‖^p))).const_mul ((2:ℝ)^p)
    refine dom.mono' ((hY.norm.pow_const p).aestronglyMeasurable) ?_
    filter_upwards with xs
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    change ‖Y xs‖^p ≤ (2:ℝ)^p * (‖Y xs-x‖^p + ‖x‖^p)
    have htriangle := norm_add_le (Y xs-x) x
    rw [sub_add_cancel] at htriangle
    rcases le_total ‖Y xs-x‖ ‖x‖ with h | h
    · have b : ‖Y xs‖ ≤ 2*‖x‖ := by linarith
      have z := Real.rpow_le_rpow (norm_nonneg _) b ppos
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at z
      nlinarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) p) (Real.rpow_nonneg (norm_nonneg (Y xs-x)) p)]
    · have b : ‖Y xs‖ ≤ 2*‖Y xs-x‖ := by linarith
      have z := Real.rpow_le_rpow (norm_nonneg _) b ppos
      rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at z
      nlinarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) p) (Real.rpow_nonneg (norm_nonneg x) p)]
  · apply (integral_mono ei ai dominates).trans_eq
    have ci (i : Fin n) : (∫ xs : Fin n → S, ‖g (xs i)‖^p ∂sampleLaw P n) = ∫ z, ‖g z‖^p ∂P := by
      have h := coord i
      rw [← h.map_eq] at hI
      calc
        _ = ∫ z, ‖g z‖^p ∂Measure.map (Function.eval i) (sampleLaw P n) :=
          (integral_map h.measurable.aemeasurable hI.aestronglyMeasurable).symm
        _ = _ := by rw [h.map_eq]
    simp only [A,integral_div,integral_finsetSum _ (fun i _ => hi i),ci,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp


theorem score_variance {d n : ℕ} {S : Type*} [MeasurableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] (g : S → Parameter d) (hg : Measurable g)
    (h2 : Integrable (fun z => ‖g z‖^2) P) (mean : ∫ z, g z ∂P = 0) :
    (∫ xs : Fin n → S, ‖∑ i, g (xs i)‖^2 ∂sampleLaw P n) =
      (n:ℝ) * ∫ z, ‖g z‖^2 ∂P := by
  let Q := sampleLaw P n
  have law : IsProbabilityMeasure Q := by unfold Q sampleLaw; infer_instance
  let X := fun (i : Fin n) (v : Fin n → S) => g (v i)
  have coord (i : Fin n) : MeasurePreserving (Function.eval i) Q P := measurePreserving_eval (fun _ => P) i
  have pull (i : Fin n) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (h : S → E) (hi : Integrable h P) : (∫ v : Fin n → S, h (v i) ∂Q) = ∫ z, h z ∂P := by
    have m := coord i
    rw [← m.map_eq] at hi
    calc _ = ∫ z, h z ∂Measure.map (Function.eval i) Q := (integral_map m.measurable.aemeasurable hi.aestronglyMeasurable).symm
         _ = _ := by rw [m.map_eq]
  have lp : MemLp g 2 P := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr h2
  have lpX (i : Fin n) : MemLp (X i) 2 Q := lp.comp_measurePreserving (coord i)
  have ind : iIndepFun X Q := iIndepFun_pi (fun (_ : Fin n) => hg.aemeasurable)
  have crossI (i j : Fin n) : Integrable (fun v => ⟪X i v,X j v⟫) Q :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (lpX i) (lpX j))
  have ev (i j : Fin n) : (∫ v, ⟪X i v,X j v⟫ ∂Q) =
      (if i=j then ∫ z, ‖g z‖^2 ∂P else 0) := by
    by_cases e : i=j
    · subst j
      simpa [X,real_inner_self_eq_norm_sq] using pull i (fun z => ‖g z‖^2) h2
    · have a := (ind.indepFun e).integral_bilin ((lpX i).integrable (by norm_num)) ((lpX j).integrable (by norm_num)) (innerSL ℝ)
      have zero (k : Fin n) : ∫ v, X k v ∂Q = 0 := (pull k g (lp.integrable (by norm_num))).trans mean
      change (∫ v, ⟪X i v,X j v⟫ ∂Q) = ⟪∫ v, X i v ∂Q, ∫ v, X j v ∂Q⟫ at a
      simpa [e,zero] using a
  change (∫ v, ‖∑ i, X i v‖^2 ∂Q) = _
  conv_lhs => simp only [← real_inner_self_eq_norm_sq, sum_inner,inner_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => crossI j i))]
  simp_rw [integral_finsetSum _ (fun j _ => crossI j _),ev]
  simp

theorem sample_mean {d n : ℕ} {S : Type*} [MeasurableSpace S] (P : Measure S)
    [IsProbabilityMeasure P] (g : S → Parameter d) (hg : Measurable g)
    {x : Parameter d} {Y : (Fin n → S) → Parameter d} {κ : ℝ} (hk : 0<κ) (hn : 0<n)
    (h2 : Integrable (fun z => ‖g z‖^2) P) (mean : ∫ z, g z ∂P = 0)
    (hbound : ∀ xs, ‖Y xs-x‖ ≤ ‖∑ i, g (xs i)‖ / ((n:ℝ)*κ)) :
    (∫ xs, ‖Y xs-x‖ ∂sampleLaw P n) ≤ Real.sqrt ((∫ z, ‖g z‖^2 ∂P) / n) / κ := by
  let Q := sampleLaw P n
  have law : IsProbabilityMeasure Q := by unfold Q sampleLaw; infer_instance
  let Z := fun v : Fin n → S => ‖∑ i, g (v i)‖
  have lp := (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr h2
  have each (i : Fin n) : MemLp (fun v : Fin n → S => g (v i)) 2 Q :=
    lp.comp_measurePreserving (measurePreserving_eval (fun _ => P) i)
  have lpZ : MemLp Z 2 Q := (memLp_finsetSum _ (fun i _ => each i)).norm
  have var := variance_nonneg Z Q
  rw [variance_eq_sub lpZ] at var
  have vv := score_variance (n := n) P g hg h2 mean
  change (∫ v, (Z v)^2 ∂Q) = _ at vv
  change 0 ≤ (∫ v, (Z v)^2 ∂Q) - (∫ v, Z v ∂Q)^2 at var
  have posI : 0 ≤ ∫ z, ‖g z‖^2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsqrt := Real.sq_sqrt (div_nonneg posI npos.le)
  have upper : (∫ v, Z v ∂Q) ≤ (n:ℝ) * Real.sqrt ((∫ z, ‖g z‖^2 ∂P)/n) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,hsqrt]
    calc _ ≤ (n:ℝ) * ∫ z, ‖g z‖^2 ∂P := by linarith only [var,vv]
         _ = _ := by field_simp
  calc
    _ ≤ ∫ v, Z v / ((n:ℝ)*κ) ∂Q := integral_mono_of_nonneg (Eventually.of_forall fun v => norm_nonneg _)
      ((lpZ.integrable (by norm_num)).div_const _) (Eventually.of_forall hbound)
    _ = (∫ v, Z v ∂Q) / ((n:ℝ)*κ) := integral_div _ _
    _ ≤ _ := by
      apply (div_le_iff₀ (mul_pos npos hk)).mpr
      exact upper.trans_eq (by field_simp)


-- Search a fixed dense sequence of parameters. Keeping the current best
-- point and value makes every finite search measurable in the observations.
private noncomputable def scan {d : ℕ} {A : Type*} (u : A → Parameter d → ℝ)
    (q : ℕ → Parameter d) : ℕ → A → Parameter d
  | 0, _ => q 0
  | n+1, a => if u a (scan u q n a) ≤ u a (q (n+1)) then q (n+1) else scan u q n a

private theorem measurable_max {d : ℕ} {A : Type*} [MeasurableSpace A]
    (u : A → Parameter d → ℝ) (meas : ∀ z, Measurable (fun a => u a z))
    (cont : ∀ a, Continuous (u a)) (bound : ∀ a, BddAbove (Set.range (u a)))
    {c : ℝ} (hc : 0<c) (mid : ∀ a x y, (u a x + u a y)/2 + c * ‖x-y‖^2 ≤
      u a ((1/2:ℝ) • x + (1/2:ℝ) • y)) :
    ∃ m : A → Parameter d, Measurable m ∧ ∀ a z, u a z ≤ u a (m a) := by
  classical
  let q := denseSeq (Parameter d)
  let B := scan u q
  have step (n) (a) : B (n+1) a =
      if u a (B n a) ≤ u a (q (n+1)) then q (n+1) else B n a := rfl
  have measB (n) : Measurable (B n) ∧ Measurable (fun a => u a (B n a)) := by
    induction n with
    | zero => exact ⟨measurable_const,meas _⟩
    | succ n ih =>
      have cond := measurableSet_le ih.2 (meas (q (n+1)))
      constructor
      · exact Measurable.ite cond measurable_const ih.1
      · simp only [step,apply_ite]
        exact Measurable.ite cond (meas _) ih.2
  have valstep (n) (a) : u a (B (n+1) a) = max (u a (B n a)) (u a (q (n+1))) := by
    rw [step]
    split
    · simp_all
    · rename_i h
      exact (max_eq_left (le_of_not_ge h)).symm
  let M := fun a => sSup (Set.range fun n => u a (B n a))
  have bd (a) : BddAbove (Set.range fun n => u a (B n a)) := (bound a).mono (by rintro _ ⟨n,rfl⟩; exact ⟨_,rfl⟩)
  have leM a n : u a (B n a) ≤ M a := le_csSup (bd a) ⟨n,rfl⟩
  have global a z : u a z ≤ M a := by
    refine (denseRange_denseSeq (Parameter d)).induction_on (p := fun v => u a v ≤ M a) z (isClosed_le (cont a) continuous_const) ?_
    intro i
    change u a (q i) ≤ M a
    cases i with
    | zero => exact leM a 0
    | succ n => exact (le_max_right _ _).trans ((valstep n a) ▸ leM a (n+1))
  have tend a : Tendsto (fun n => u a (B n a)) atTop (𝓝 (M a)) := by
    have mono : Monotone (fun n => u a (B n a)) := monotone_nat_of_le_succ fun n => by
      change u a (B n a) ≤ u a (B (n+1) a)
      rw [valstep]; exact le_max_left _ _
    exact tendsto_atTop_ciSup mono (bd a)
  have cv (a) : CauchySeq (fun n => B n a) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    have delta : 0 < c*ε^2 := by positivity
    have h := (tend a).eventually_const_lt (show M a - c*ε^2 < M a by linarith)
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    refine ⟨N,fun k hk j hj => ?_⟩
    have b := (mid a (B k a) (B j a)).trans (global a _)
    have hh := hN k hk
    have ht := hN j hj
    change u a (B k a) > M a-c*ε^2 at hh
    change u a (B j a) > M a-c*ε^2 at ht
    rw [dist_eq_norm]
    by_contra! e
    have p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le e 2) hc.le
    linarith
  choose m hm using fun a => cauchySeq_tendsto_of_complete (cv a)
  exact ⟨m,measurable_of_tendsto_metrizable (fun n => (measB n).1) (tendsto_pi_nhds.mpr hm),
    fun a z => (global a z).trans_eq (tendsto_nhds_unique (tend a) ((cont a).continuousAt.tendsto.comp (hm a)))⟩



private theorem log_upper {d} (F : Parameter d → ℝ) (g : Parameter d) {κ : ℝ} (hk : 0 < κ)
    (sc : StrongConcaveOn Set.univ κ F) (hg : HasGradientAt F g 0) :
    ∀ y, F y ≤ F 0 + ‖g‖^2 / (2*κ) := by
  intro y
  let L : ℝ →ᵃ[ℝ] Parameter d := AffineMap.lineMap 0 y
  let G := fun t : ℝ => F (L t) + κ/2 * ‖L t‖^2
  have conc : ConcaveOn ℝ Set.univ G := (strongConcaveOn_iff_convex.mp sc).comp_affineMap L
  have line : HasDerivAt L (y-0) 0 := AffineMap.hasDerivAt_lineMap
  have grad : HasGradientAt F g (L 0) := by simpa [L] using hg
  have D : HasDerivAt G (⟪g,y-0⟫ + (κ/2)*(2*⟪L 0,y-0⟫)) 0 :=
    (grad.hasFDerivAt.comp_hasDerivAt 0 line).add (line.norm_sq.const_mul _)
  have H := conc.slope_le_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one D
  simp [G,L,slope] at H
  have cs := real_inner_le_norm g y
  apply (sub_le_iff_le_add').mp
  apply (le_div_iff₀ (by positivity : 0 < 2*κ)).mpr
  nlinarith [sq_nonneg (κ*‖y‖-‖g‖),mul_le_mul_of_nonneg_left H hk.le,mul_le_mul_of_nonneg_left cs hk.le]

theorem mle_exists {d} {S : Type*} [MeasurableSpace S] {f : Parameter d → S → ℝ}
    (meas : ∀ η, Measurable (f η)) {κ : ℝ} (hk : 0<κ) (g : Parameter d → S → Parameter d)
    (sc : ∀ z, StrongConcaveOn Set.univ κ (fun u => Real.log (f u z)))
    (grad : ∀ u z, HasGradientAt (fun a => Real.log (f a z)) (g u z) u) :
    ∃ est : Estimator d S, IsMLE Set.univ f est := by
  classical
  have solve (n : ℕ) (hn : 0<n) : ∃ Y : (Fin n → S) → Parameter d,
      Measurable Y ∧ ∀ xs u, (∑ i, Real.log (f u (xs i))) ≤ ∑ i, Real.log (f (Y xs) (xs i)) := by
    let U := fun (xs : Fin n → S) (v : Parameter d) => ∑ i, Real.log (f v (xs i))
    apply measurable_max U (c := (n:ℝ)*κ/8)
    · intro z
      exact Finset.measurable_fun_sum _ (fun i _ => (meas z).log.comp (measurable_pi_apply i))
    · intro a
      exact continuous_finsetSum _ fun i _ => continuous_iff_continuousAt.mpr (fun x => (grad x (a i)).differentiableAt.continuousAt)
    · intro a
      refine ⟨∑ i, (Real.log (f 0 (a i)) + ‖g 0 (a i)‖^2 / (2*κ)),?_⟩
      rintro _ ⟨z,rfl⟩
      apply Finset.sum_le_sum
      intro i _
      exact log_upper _ _ hk (sc (a i)) (grad 0 (a i)) z
    · exact div_pos (mul_pos (Nat.cast_pos.mpr hn) hk) (by norm_num)
    · intro a x y
      have point (i : Fin n) := (sc (a i)).2 (Set.mem_univ x) (Set.mem_univ y)
        (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
      have h := Finset.sum_le_sum (s := Finset.univ) (fun (i : Fin n) _ => point i)
      simp only [smul_eq_mul,Finset.sum_add_distrib, ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul] at h
      unfold U
      linarith only [h]
  let est : Estimator d S := fun n => if h : 0<n then (solve n h).choose else fun _ => 0
  refine ⟨est,?_⟩
  intro n hn
  simpa [est,hn] using (solve n hn).choose_spec


theorem solve : type_of% @OMA.S_mo_249832.main := by
  intro d S _ base f θ _ meas prob
  let P := modelLaw base f θ
  have law : IsProbabilityMeasure P := prob θ
  constructor
  · intro Θ est hθ hB hm
    exact bounded_parameter P hθ hB hm
  intro κ score hk sc grad ms
  refine ⟨mle_exists meas hk score sc grad,?_⟩
  intro est hm
  have bound (n : ℕ) (hn : 0<n) (xs : Fin n → S) :
      ‖est n xs-θ‖ ≤ ‖∑ i, score θ (xs i)‖ / ((n:ℝ)*κ) := by
    exact empirical_bound xs (fun z u => Real.log (f u z)) score θ (est n xs) hk hn sc grad
      (fun u => ((hm n hn).2 xs).2 u (Set.mem_univ _))
  constructor
  · intro p hp hI n hn
    exact sample_moments P (hm n hn).1 ms hk hp hn hI (bound n hn)
  intro h2 hzero
  have estimate (n : ℕ) (hn : 0<n) := sample_mean P (score θ) ms hk hn h2 hzero (bound n hn)
  refine ⟨estimate,?_⟩
  have lim : Tendsto (fun n : ℕ => Real.sqrt ((∫ z, ‖score θ z‖^2 ∂P)/n) / κ) atTop (𝓝 0) := by
    have z := tendsto_const_div_atTop_nhds_zero_nat (∫ z, ‖score θ z‖^2 ∂P)
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp z).div_const κ
  exact squeeze_zero' (Eventually.of_forall (fun n => integral_nonneg (fun _ => norm_nonneg _)))
    ((eventually_gt_atTop (0:ℕ)).mono (fun n hn => estimate n hn)) lim

end OMA.S_mo_249832.Proof

theorem OMA.solution : type_of% @OMA.S_mo_249832.main := OMA.S_mo_249832.Proof.solve
