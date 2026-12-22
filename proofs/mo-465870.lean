/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @matteson (upstream commit 025fff065a83d42ba0a7b9f691a71b62bacc4aac).
Proof from @bufoproover (PR #226799, commit 4c9b1b201496237c8ae07e54b1cfd899a20ffa60).
Source: https://github.com/bufoproover/open-math-agents/blob/4c9b1b201496237c8ae07e54b1cfd899a20ffa60/proofs/mo-465870.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_465870

open MeasureTheory Set
open scoped Matrix.Norms.Elementwise

namespace OMA.S_mo_465870

lemma posSq_deriv (x : ℝ) : HasDerivAt (fun y : ℝ => (max 0 y)^2) (2*max 0 x) x := by
  have hd : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    simpa [id] using (hasDerivAt_id x).fun_pow 2
  by_cases hn : x < 0
  · rw [max_eq_left hn.le, mul_zero]
    apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with y hy
    simp [max_eq_left hy.le]
  by_cases hp : 0 < x
  · rw [max_eq_right hp.le]
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with y hy
    simp [max_eq_right hy.le]
  have hx : x = 0 := by linarith
  subst x
  simp only [max_self, mul_zero] at hd ⊢
  rw [← hasDerivWithinAt_univ, ← (Iic_union_Ici (a := (0:ℝ)))]
  apply HasDerivWithinAt.union
  · apply (hasDerivAt_const (0:ℝ) (0:ℝ)).hasDerivWithinAt.congr
    · intro y hy
      simp [max_eq_left (mem_Iic.mp hy)]
    · simp
  · apply hd.hasDerivWithinAt.congr
    · intro y hy
      simp [max_eq_right (mem_Ici.mp hy)]
    · simp

noncomputable def p (t : ℝ) : ℝ := max 0 (t*(1-t))
noncomputable def k (t : ℝ) : ℝ := p t ^ 2
noncomputable def dk (t : ℝ) : ℝ := 2*p t*(1-2*t)
noncomputable def f (t : ℝ) : ℝ := 1+(1+t)*k t
noncomputable def df (t : ℝ) : ℝ := k t+(1+t)*dk t

lemma k_deriv (t : ℝ) : HasDerivAt k (dk t) t := by
  have hd : HasDerivAt (fun t : ℝ => t*(1-t)) (1-2*t) t := by
    have hh : HasDerivAt (fun t : ℝ => t*(1-t)) (1*(1-t)+t*(0-1)) t :=
      (hasDerivAt_id t).fun_mul ((hasDerivAt_const t (1:ℝ)).fun_sub (hasDerivAt_id t))
    rw [show 1*(1-t)+t*(0-1) = 1-2*t by ring] at hh
    exact hh
  exact (posSq_deriv _).comp t hd

lemma f_deriv (t : ℝ) : HasDerivAt f (df t) t := by
  unfold f df
  have hh : HasDerivAt (fun x => 1+(1+x)*k x) (0+((0+1)*k t+(1+t)*dk t)) t :=
    (hasDerivAt_const t (1:ℝ)).fun_add (((hasDerivAt_const t (1:ℝ)).fun_add (hasDerivAt_id t)).fun_mul (k_deriv t))
  simpa only [zero_add, one_mul] using hh

lemma loop_flat {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) : k t = 0 ∧ dk t = 0 ∧ f t = 1 ∧ df t = 0 := by
  have hh : t*(1-t) ≤ 0 := ht.elim (fun h => mul_nonpos_of_nonpos_of_nonneg h (by linarith)) (fun h => mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
  simp [k, dk, f, df, p, max_eq_left hh]

lemma one_le_f (t : ℝ) : 1 ≤ f t := by
  by_cases ht : 0 ≤ t
  · unfold f k
    linarith [mul_nonneg (show 0 ≤ 1+t by linarith) (sq_nonneg (p t))]
  · rw [(loop_flat (Or.inl (le_of_not_ge ht))).2.2.1]

lemma f_ne (t : ℝ) : f t ≠ 0 := by linarith [one_le_f t]

lemma k_bounds (t : ℝ) : 0 ≤ k t ∧ k t ≤ 1 := by
  have hp : 0 ≤ p t := le_max_left _ _
  have hp' : p t ≤ 1 := max_le (by norm_num) (by nlinarith [sq_nonneg (t-1/2)])
  unfold k
  exact ⟨sq_nonneg _, by nlinarith [mul_nonneg hp (sub_nonneg.mpr hp')]⟩

lemma f_upper (t : ℝ) : f t ≤ 3 := by
  by_cases ht : 0 ≤ t ∧ t ≤ 1
  · unfold f
    linarith [mul_le_mul (show 1+t ≤ 2 by linarith [ht.2]) (k_bounds t).2 (k_bounds t).1 (by norm_num : (0:ℝ) ≤ 2)]
  · have he : t ≤ 0 ∨ 1 ≤ t := by
      by_cases h : 0 ≤ t
      · exact Or.inr (le_of_not_ge (fun h' => ht ⟨h,h'⟩))
      · exact Or.inl (le_of_not_ge h)
    rw [(loop_flat he).2.2.1]
    norm_num

noncomputable def den (t : ℝ) : ℝ := f t ^ 4 + 1 + k t ^ 2
noncomputable def q (t : ℝ) : ℝ := -dk t / den t
noncomputable def aa (t : ℝ) : ℝ := df t / f t + q t * k t
noncomputable def bb (t : ℝ) : ℝ := -q t * f t ^ 2

lemma den_pos (t : ℝ) : 0 < den t := by unfold den; positivity

lemma f_cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (f_deriv t).continuousAt
lemma k_cont : Continuous k := continuous_iff_continuousAt.mpr fun t => (k_deriv t).continuousAt
lemma dk_cont : Continuous dk := by unfold dk p; fun_prop
lemma q_cont : Continuous q := by
  have hf := f_cont
  have hk := k_cont
  unfold q
  apply dk_cont.neg.div
  · unfold den; fun_prop
  · exact fun t => (den_pos t).ne'

lemma aa_cont : Continuous aa := by
  have hk := k_cont
  have hd := dk_cont
  have hdf : Continuous df := by unfold df; fun_prop
  exact (hdf.div f_cont f_ne).add (q_cont.mul k_cont)

lemma bb_cont : Continuous bb := q_cont.neg.mul (f_cont.pow 2)

lemma bb_flat {t : ℝ} (ht : t ≤ 0 ∨ 1 ≤ t) : bb t = 0 := by
  simp [bb, q, (loop_flat ht).2.1]

lemma pos_pair {t : ℝ} (ht : t ∈ Ioo (0:ℝ) (1/2)) : 0 < bb t + bb (1-t) := by
  obtain ⟨ht, hu⟩ := ht
  have hp : 0 < p t := lt_of_lt_of_le (mul_pos ht (by linarith)) (le_max_right _ _)
  have hk : 0 < k t := by unfold k; positivity
  have hd : 0 < dk t := mul_pos (mul_pos (by norm_num) hp) (by linarith)
  have hp' : p (1-t) = p t := by unfold p; congr 1; ring
  have hk' : k (1-t) = k t := by simp [k, hp']
  have hd' : dk (1-t) = -dk t := by simp only [dk, hp']; ring
  have hf : 1 + k t ≤ f t := by unfold f; nlinarith [mul_nonneg ht.le hk.le]
  have hf' : f t < f (1-t) := by
    simp only [f, hk']
    nlinarith [mul_pos (show 0 < 1-2*t by linarith) hk]
  have hr : 1 + k t ≤ f t ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ f t - 1 by linarith) (show 0 ≤ f t by linarith)]
  have hr' : f t ^ 2 < f (1-t) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hf') (show 0 < f (1-t)+f t by linarith)]
  have hprod : 1 + k t ^ 2 < f t ^ 2 * f (1-t) ^ 2 := by
    calc
      1 + k t ^ 2 < (1 + k t) * (1 + k t) := by nlinarith
      _ ≤ f t ^ 2 * f (1-t) ^ 2 := mul_le_mul hr (hr.trans hr'.le) (by linarith) (sq_nonneg _)
  have hrat : f (1-t)^2 / den (1-t) < f t^2 / den t := by
    apply (div_lt_div_iff₀ (den_pos _) (den_pos _)).mpr
    simp only [den, hk']
    nlinarith only [mul_pos (sub_pos.mpr hr') (sub_pos.mpr hprod)]
  have hb (s : ℝ) : bb s = dk s * (f s^2 / den s) := by unfold bb q; ring
  rw [hb, hb, hd']
  nlinarith only [mul_pos hd (sub_pos.mpr hrat)]

lemma bb_integral_pos : 0 < ∫ t in (0:ℝ)..1, bb t := by
  have hcomp : Continuous (fun t : ℝ => bb (1-t)) := bb_cont.comp (continuous_const.sub continuous_id)
  have hp : 0 < ∫ t in (0:ℝ)..(1/2), bb t + bb (1-t) :=
    intervalIntegral.intervalIntegral_pos_of_pos_on ((bb_cont.add hcomp).intervalIntegrable 0 (1/2)) (fun t ht => pos_pair ht) (by norm_num)
  rw [intervalIntegral.integral_add (bb_cont.intervalIntegrable _ _) (hcomp.intervalIntegrable _ _)] at hp
  rw [intervalIntegral.integral_comp_sub_left] at hp
  norm_num at hp
  rw [← intervalIntegral.integral_add_adjacent_intervals (bb_cont.intervalIntegrable 0 (1/2)) (bb_cont.intervalIntegrable (1/2) 1)]
  exact hp

lemma m00 (a b c d : ℝ) : (!![a,b;c,d] : Mat) 0 0 = a := rfl
lemma m01 (a b c d : ℝ) : (!![a,b;c,d] : Mat) 0 1 = b := rfl
lemma m10 (a b c d : ℝ) : (!![a,b;c,d] : Mat) 1 0 = c := rfl
lemma m11 (a b c d : ℝ) : (!![a,b;c,d] : Mat) 1 1 = d := rfl

noncomputable def liftMat (F K C S : ℝ) : Mat := !![F*C, -(F*S); (K*C+S)/F, (C-K*S)/F]

lemma lift_deriv {f k θ : ℝ → ℝ} {x F' K' Q : ℝ}
    (hf : HasDerivAt f F' x) (hk : HasDerivAt k K' x) (hθ : HasDerivAt θ Q x)
    (hn : f x ≠ 0) (hlink : K' + Q*(f x^4+1+k x^2) = 0) : ∀ i j : Fin 2,
    HasDerivAt (fun t => liftMat (f t) (k t) (Real.cos (θ t)) (Real.sin (θ t)) i j)
      (((!![F'/f x+Q*k x, -Q*f x^2; -Q*f x^2, -(F'/f x+Q*k x)] : Mat) *
        liftMat (f x) (k x) (Real.cos (θ x)) (Real.sin (θ x))) i j) x := by
  have hc : HasDerivAt (fun t => Real.cos (θ t)) (-Real.sin (θ x)*Q) x := (Real.hasDerivAt_cos (θ x)).comp x hθ
  have hs : HasDerivAt (fun t => Real.sin (θ t)) (Real.cos (θ x)*Q) x := (Real.hasDerivAt_sin (θ x)).comp x hθ
  have hK : K' = -Q*(f x^4+1+k x^2) := by linarith
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [liftMat, Matrix.mul_apply, Fin.sum_univ_two, m00, m01, m10, m11]
  · convert hf.fun_mul hc using 1 <;> try rfl
    field_simp; ring
  · convert (hf.fun_mul hs).fun_neg using 1 <;> try rfl
    field_simp; ring
  · convert ((hk.fun_mul hc).fun_add hs).fun_div hf hn using 1 <;> try rfl
    rw [hK]
    field_simp; ring
  · convert (hc.fun_sub (hk.fun_mul hs)).fun_div hf hn using 1 <;> try rfl
    rw [hK]
    field_simp; ring

lemma lift_gram (F K θ : ℝ) (hF : F ≠ 0) :
    liftMat F K (Real.cos θ) (Real.sin θ) * (liftMat F K (Real.cos θ) (Real.sin θ)).transpose =
      !![F^2, K; K, (1+K^2)/F^2] := by
  apply Matrix.ext
  have hh := Real.sin_sq_add_cos_sq θ
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [liftMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, m00, m01, m10, m11]
  · linear_combination F^2 * hh
  · field_simp
    linear_combination K * hh
  · field_simp
    linear_combination K * hh
  · field_simp
    linear_combination (1+K^2) * hh

lemma integral_entry {G : ℝ → Mat} (hG : Continuous G) (i j : Fin 2) :
    (∫ t in (0:ℝ)..1, G t) i j = ∫ t in (0:ℝ)..1, G t i j := by
  let L : Mat →L[ℝ] ℝ := {
    toFun := fun A => A i j
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    cont := by
      change Continuous (fun A : Fin 2 → Fin 2 → ℝ => A i j)
      exact (continuous_apply j).comp (continuous_apply i) }
  exact (L.intervalIntegral_comp_comm (hG.intervalIntegrable 0 1)).symm

lemma cont_entry {G : ℝ → Mat} (hG : ∀ i j, Continuous (fun t => G t i j)) : Continuous G := by
  change Continuous (fun t => (G t : Fin 2 → Fin 2 → ℝ))
  exact continuous_pi (fun i => continuous_pi (hG i))

lemma int_deriv {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) : HasDerivAt (fun y => ∫ u in (0:ℝ)..y, g u) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 x) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

lemma integral_flat {g : ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) (hg : ∀ t ≤ 0, g t = 0) : (∫ t in (0:ℝ)..x, g t) = 0 := by
  calc
    _ = ∫ _ in (0:ℝ)..x, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_comm, uIcc_of_le hx]
      exact fun t ht => hg t ht.2
    _ = _ := by simp

noncomputable def angle (t : ℝ) : ℝ := ∫ u in (0:ℝ)..t, q u
noncomputable def baseX (t : ℝ) : Mat := liftMat (f t) (k t) (Real.cos (angle t)) (Real.sin (angle t))

lemma base_deriv (t : ℝ) (i j : Fin 2) : HasDerivAt (fun u => baseX u i j)
    ((coefficient aa bb t * baseX t) i j) t := by
  have hq : dk t + q t * (f t^4+1+k t^2) = 0 := by
    change dk t + (-dk t / den t) * den t = 0
    rw [div_mul_cancel₀ _ (den_pos _).ne', add_neg_cancel]
  exact lift_deriv (f_deriv t) (k_deriv t) (int_deriv q_cont t) (f_ne t) hq i j

lemma base_cont : Continuous baseX := cont_entry (fun i j => continuous_iff_continuousAt.mpr fun t => (base_deriv t i j).continuousAt)

lemma base_flat {t : ℝ} (ht : t ≤ 0) : baseX t = 1 := by
  have ha : angle t = 0 := integral_flat ht (fun u hu => by simp [q, (loop_flat (Or.inl hu)).2.1])
  rw [baseX, ha, (loop_flat (Or.inl ht)).1, (loop_flat (Or.inl ht)).2.2.1]
  apply Matrix.ext
  simp only [Fin.forall_fin_two]
  norm_num [liftMat, Matrix.one_apply, m00, m01, m10, m11]

noncomputable def T (δ t : ℝ) : ℝ := (t-1/4)/δ

lemma T_deriv (δ x : ℝ) : HasDerivAt (T δ) (1/δ) x := by
  unfold T
  have hh : HasDerivAt (fun t => t - 1/4) (1-0) x := (hasDerivAt_id x).fun_sub (hasDerivAt_const x (1/4:ℝ))
  simpa only [sub_zero] using hh.div_const δ

lemma T_cont (δ : ℝ) : Continuous (T δ) := continuous_iff_continuousAt.mpr fun t => (T_deriv δ t).continuousAt

noncomputable def scaled (δ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ := g (T δ t)*(1/δ)

lemma scaled_cont {g : ℝ → ℝ} (hg : Continuous g) (δ : ℝ) : Continuous (scaled δ g) :=
  (hg.comp (T_cont δ)).mul continuous_const

lemma ordered_scaled {δ : ℝ} (hδ : 0 < δ) : IsOrderedExponential (scaled δ aa) (scaled δ bb) (baseX ∘ T δ) := by
  refine ⟨(base_cont.comp (T_cont δ)).continuousOn, base_flat (div_nonpos_of_nonpos_of_nonneg (by norm_num) hδ.le), ?_⟩
  intro t _ i j
  have hd : HasDerivAt (fun u => baseX (T δ u) i j) (((coefficient aa bb (T δ t) * baseX (T δ t)) i j)*(1/δ)) t :=
    (base_deriv (T δ t) i j).comp t (T_deriv δ t)
  have he : coefficient (scaled δ aa) (scaled δ bb) t = (1/δ) • coefficient aa bb (T δ t) := by
    apply Matrix.ext
    simp only [Fin.forall_fin_two]
    simp [coefficient, scaled, Matrix.smul_apply, mul_comm]
  apply HasDerivAt.hasDerivWithinAt
  simpa only [he, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_comm, Function.comp_apply] using hd

lemma primitive_scale {b : ℝ → ℝ} (hb : Continuous b) (hflat : ∀ x ≤ 0, b x = 0) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    primitive (scaled δ b) t = primitive b (T δ t) := by
  have hzero : (∫ u in (0:ℝ)..T δ 0, b u) = 0 := integral_flat (div_nonpos_of_nonpos_of_nonneg (by norm_num) hδ.le) hflat
  have hd (x : ℝ) : HasDerivAt (fun y => ∫ u in (0:ℝ)..T δ y, b u) (scaled δ b x) x :=
    (int_deriv hb _).comp x (T_deriv δ x)
  rw [primitive, primitive, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) ((scaled_cont hb δ).intervalIntegrable 0 t), hzero, sub_zero]

lemma primitive_cont {g : ℝ → ℝ} (hg : Continuous g) : Continuous (primitive g) :=
  continuous_const.mul (continuous_iff_continuousAt.mpr fun t => (int_deriv hg t).continuousAt)

lemma primitive_bb_right {x : ℝ} (hx : 1 ≤ x) : primitive bb x = primitive bb 1 := by
  have he : (∫ t in (1:ℝ)..x, bb t) = 0 := by
    calc
      _ = ∫ _ in (1:ℝ)..x, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hx]
        exact fun t ht => bb_flat (Or.inr ht.1)
      _ = _ := by simp
  rw [primitive, primitive, ← intervalIntegral.integral_add_adjacent_intervals (bb_cont.intervalIntegrable 0 1) (bb_cont.intervalIntegrable 1 x), he, add_zero]

lemma var_repr {g : ℝ → ℝ} (hg : Continuous g) :
    unitVariance g = ∫ t in (0:ℝ)..1, (g t - (∫ s in (0:ℝ)..1, g s))^2 := by
  let m := ∫ s in (0:ℝ)..1, g s
  change _ = ∫ t in (0:ℝ)..1, (g t - m)^2
  have h₁ : Continuous (fun t => g t ^ 2) := hg.pow 2
  have h₂ : Continuous (fun t => (2*m)*g t) := continuous_const.mul hg
  have hc : Continuous (fun _ : ℝ => m^2) := continuous_const
  have hsub : Continuous (fun t => g t^2 - (2*m)*g t) := h₁.sub h₂
  have he : (fun t => (g t - m)^2) = (fun t => (g t^2 - (2*m)*g t) + m^2) := by
    funext t; ring
  rw [he, intervalIntegral.integral_add (hsub.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  simp only [unitVariance, intervalIntegral.integral_const, sub_zero, one_smul]
  change _ - m^2 = _ - 2*m*m + m^2
  ring

lemma var_nonneg {g : ℝ → ℝ} (hg : Continuous g) : 0 ≤ unitVariance g := by
  rw [var_repr hg]
  exact intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)

lemma var_lower {g : ℝ → ℝ} {c : ℝ} (hg : Continuous g)
    (hl : ∀ t ∈ Icc (0:ℝ) (1/4), g t = 0)
    (hr : ∀ t ∈ Icc (3/4:ℝ) 1, g t = c) : c^2/8 ≤ unitVariance g := by
  rw [var_repr hg]
  let m := ∫ s in (0:ℝ)..1, g s
  let w := fun t => (g t - m)^2
  change _ ≤ ∫ t in (0:ℝ)..1, w t
  have hw : Continuous w := (hg.sub continuous_const).pow 2
  have el : (∫ t in (0:ℝ)..(1/4), w t) = m^2/4 := by
    calc
      _ = ∫ _ in (0:ℝ)..(1/4), (0-m)^2 := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num)]
        intro t ht; simp [w, hl t ht]
      _ = _ := by simp; ring
  have er : (∫ t in (3/4:ℝ)..1, w t) = (c-m)^2/4 := by
    calc
      _ = ∫ _ in (3/4:ℝ)..1, (c-m)^2 := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num)]
        intro t ht; simp [w, hr t ht]
      _ = _ := by simp; ring
  have hm : 0 ≤ ∫ t in (1/4:ℝ)..(3/4), w t :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable 0 (3/4)) (hw.intervalIntegrable (3/4) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hw.intervalIntegrable 0 (1/4)) (hw.intervalIntegrable (1/4) (3/4)), el, er]
  nlinarith [sq_nonneg (2*m-c)]

lemma cap_integral {g : ℝ → ℝ} {l r M : ℝ} (hg : Continuous g) (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (h₀ : ∀ t ≤ l, g t = 1) (h₁ : ∀ t ≥ r, g t = 1) (hM : ∀ t, g t ≤ M) :
    (∫ t in (0:ℝ)..1, g t) ≤ 1 + (M-1)*(r-l) := by
  have e₀ : (∫ t in (0:ℝ)..l, g t) = l := by
    rw [show (∫ t in (0:ℝ)..l, g t) = ∫ _ in (0:ℝ)..l, (1:ℝ) from
      intervalIntegral.integral_congr (fun t ht => h₀ t ((uIcc_of_le hl ▸ ht).2))]
    simp
  have e₁ : (∫ t in r..(1:ℝ), g t) = 1-r := by
    rw [show (∫ t in r..(1:ℝ), g t) = ∫ _ in r..(1:ℝ), (1:ℝ) from
      intervalIntegral.integral_congr (fun t ht => h₁ t ((uIcc_of_le hr ▸ ht).1))]
    simp
  have eM : (∫ t in l..r, g t) ≤ (r-l)*M := by
    have hc : Continuous (fun _ : ℝ => M) := continuous_const
    have hh := intervalIntegral.integral_mono_on (μ := volume) hlr (hg.intervalIntegrable l r) (hc.intervalIntegrable l r) (fun t _ => hM t)
    simpa using hh
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 r) (hg.intervalIntegrable r 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable 0 l) (hg.intervalIntegrable l r), e₀, e₁]
  linarith

lemma T_left {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ 1/4) : T δ t ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le

lemma T_right {δ t : ℝ} (hδ : 0 < δ) (ht : 1/4+δ ≤ t) : 1 ≤ T δ t := by
  apply (le_div_iff₀ hδ).mpr
  linarith

lemma scaled_var {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/2) :
    (primitive bb 1)^2/8 ≤ secondCoefficient (scaled δ aa) (scaled δ bb) := by
  have hsc t := primitive_scale bb_cont (fun x hx => bb_flat (Or.inl hx)) hδ t
  have hb := var_lower (primitive_cont (scaled_cont bb_cont δ)) (c := primitive bb 1)
    (fun t ht => by rw [hsc, primitive, integral_flat (T_left hδ ht.2) (fun x hx => bb_flat (Or.inl hx)), mul_zero])
    (fun t ht => by rw [hsc, primitive_bb_right (T_right hδ (by linarith [ht.1]))])
  exact hb.trans (le_add_of_nonneg_left (var_nonneg (primitive_cont (scaled_cont aa_cont δ))))

lemma scaled_det {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/2) :
    determinantIntegral (baseX ∘ T δ) ≤ 1+17*δ := by
  let U := fun t => f (T δ t)^2
  let V := fun t => (1+k (T δ t)^2)/f (T δ t)^2
  let W := fun t => k (T δ t)
  let G : ℝ → Mat := fun t => !![U t, W t; W t, V t]
  have hU : Continuous U := (f_cont.comp (T_cont δ)).pow 2
  have hW : Continuous W := k_cont.comp (T_cont δ)
  have hV : Continuous V := (continuous_const.add (hW.pow 2)).div hU (fun t => pow_ne_zero _ (f_ne _))
  have hG : Continuous G := by
    apply cont_entry
    simp only [Fin.forall_fin_two, G, m00, m01, m10, m11]
    exact ⟨⟨hU,hW⟩,hW,hV⟩
  have hflat (t : ℝ) (ht : T δ t ≤ 0 ∨ 1 ≤ T δ t) : U t = 1 ∧ V t = 1 := by
    obtain ⟨hk, _, hf, _⟩ := loop_flat ht
    simp [U, V, hk, hf]
  have hUb : ∀ t, U t ≤ 9 := by
    intro t
    change f (T δ t)^2 ≤ 9
    nlinarith [mul_nonneg (show 0 ≤ 3-f (T δ t) by linarith [f_upper (T δ t)])
      (show 0 ≤ 3+f (T δ t) by linarith [one_le_f (T δ t)])]
  have hVb : ∀ t, V t ≤ 2 := by
    intro t
    have hF : 1 ≤ f (T δ t) := one_le_f _
    have hK := k_bounds (T δ t)
    apply (div_le_iff₀ (pow_pos (show 0 < f (T δ t) by linarith) 2)).mpr
    nlinarith [mul_nonneg hK.1 (sub_nonneg.mpr hK.2), sq_nonneg (f (T δ t)-1)]
  have cu := cap_integral hU (l := 1/4) (r := 1/4+δ) (by norm_num) (by linarith) (by linarith)
    (fun t ht => (hflat t (Or.inl (T_left hδ ht))).1) (fun t ht => (hflat t (Or.inr (T_right hδ ht))).1) hUb
  have cv := cap_integral hV (l := 1/4) (r := 1/4+δ) (by norm_num) (by linarith) (by linarith)
    (fun t ht => (hflat t (Or.inl (T_left hδ ht))).2) (fun t ht => (hflat t (Or.inr (T_right hδ ht))).2) hVb
  have nn : 0 ≤ ∫ t in (0:ℝ)..1, V t := intervalIntegral.integral_nonneg (by norm_num) (fun t _ => by dsimp [V]; positivity)
  have hEq : (fun t => (baseX ∘ T δ) t * ((baseX ∘ T δ) t).transpose) = G := by
    funext t
    exact lift_gram _ _ _ (f_ne _)
  simp only [determinantIntegral, hEq, Matrix.det_fin_two, integral_entry hG, G, m00, m01, m10, m11]
  have hp : (∫ t in (0:ℝ)..1, U t) * (∫ t in (0:ℝ)..1, V t) ≤ (1+8*δ)*(1+δ) := by
    exact mul_le_mul (by linarith) (by linarith) nn (by linarith)
  nlinarith [sq_nonneg (∫ t in (0:ℝ)..1, W t), mul_nonneg hδ.le (show 0 ≤ 1-δ by linarith)]

end OMA.S_mo_465870

open OMA.S_mo_465870

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_465870.main) := by
  intro h
  let c := primitive bb 1
  have hc : 0 < c := mul_pos (by norm_num) bb_integral_pos
  let δ := min (1/2) (c^2/272)
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hu : δ ≤ 1/2 := min_le_left _ _
  have hv : δ ≤ c^2/272 := min_le_right _ _
  have hb := h (scaled δ aa) (scaled δ bb) (scaled_cont aa_cont δ).continuousOn (scaled_cont bb_cont δ).continuousOn _ (ordered_scaled hd)
  have hvar : c^2/8 ≤ secondCoefficient (scaled δ aa) (scaled δ bb) := scaled_var hd hu
  have hdet := scaled_det hd hu
  linarith [sq_pos_of_pos hc]
