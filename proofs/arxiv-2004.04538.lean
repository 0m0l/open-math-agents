import OMAStatements.S_arxiv_2004_04538
import Mathlib

open OMA.S_arxiv_2004_04538
open Filter Set
open scoped Topology BigOperators

namespace OMA.Malkoun

private def pt (a b : ℝ) : Point 2 := WithLp.toLp 2 ![a,b]
private def east : Point 2 := pt 1 0
private def points (t : ℝ) : Fin 4 → Point 2 := ![pt 0 0, pt 0 3, pt (-4) 0, pt 1 (-t)]

private lemma norm_sq (x : Point 2) : ‖x‖^2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma pt_zero : pt 0 0 = 0 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

private lemma coordinate_factor (a b c d : ℝ) (h : 0 < (c-a)^2+(d-b)^2) :
    ‖east - ray (pt a b) (pt c d)‖^2 =
      2 - 2 * (c-a) / Real.sqrt ((c-a)^2+(d-b)^2) := by
  have hs : ‖pt c d - pt a b‖^2 = (c-a)^2+(d-b)^2 := by
    rw [norm_sq]
    simp [pt, PiLp.sub_apply]
  have hl : ‖pt c d - pt a b‖ = Real.sqrt ((c-a)^2+(d-b)^2) := by
    rw [← hs, Real.sqrt_sq (norm_nonneg _)]
  have hp := Real.sqrt_pos.2 h
  have he := Real.sq_sqrt h.le
  rw [norm_sq]
  simp only [east, ray, PiLp.sub_apply, PiLp.smul_apply, pt, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show ‖(!₂[c,d] : Point 2) - !₂[a,b]‖ = _ from hl]
  field_simp
  nlinarith only [he]

private lemma east_on_sphere : east ∈ Metric.sphere (0 : Point 2) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, ← Real.sqrt_sq (norm_nonneg east), norm_sq]
  norm_num [east, pt]

private lemma points_injective (t : ℝ) : Function.Injective (points t) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    have ha := congrArg (fun x : Point 2 => x 0) h
    have hb := congrArg (fun x : Point 2 => x 1) h
    norm_num [points, pt] at ha <;> norm_num [points, pt] at hb

private lemma weights_zero (t : ℝ) :
    weight (points t) east 0 = 8 * (2-2 / Real.sqrt (1+t^2)) := by
  rw [weight, show (Finset.univ.erase (0 : Fin 4)) = {1,2,3} by decide]
  simp only [Finset.prod_insert (show (1 : Fin 4) ∉ ({2,3} : Finset _) by decide),
    Finset.prod_insert (show (2 : Fin 4) ∉ ({3} : Finset _) by decide), Finset.prod_singleton]
  change ‖east - ray (pt 0 0) (pt 0 3)‖^2 *
    (‖east - ray (pt 0 0) (pt (-4) 0)‖^2 * ‖east - ray (pt 0 0) (pt 1 (-t))‖^2) = _
  rw [coordinate_factor _ _ _ _ (by norm_num), coordinate_factor _ _ _ _ (by norm_num),
    coordinate_factor _ _ _ _ (by nlinarith [sq_nonneg t])]
  norm_num <;> ring_nf

private lemma weights_one (t : ℝ) :
    weight (points t) east 1 = (36/5) * (2-2 / Real.sqrt (1+(t+3)^2)) := by
  rw [weight, show (Finset.univ.erase (1 : Fin 4)) = {0,2,3} by decide]
  simp only [Finset.prod_insert (show (0 : Fin 4) ∉ ({2,3} : Finset _) by decide),
    Finset.prod_insert (show (2 : Fin 4) ∉ ({3} : Finset _) by decide), Finset.prod_singleton]
  change ‖east - ray (pt 0 3) (pt 0 0)‖^2 *
    (‖east - ray (pt 0 3) (pt (-4) 0)‖^2 * ‖east - ray (pt 0 3) (pt 1 (-t))‖^2) = _
  rw [coordinate_factor _ _ _ _ (by norm_num), coordinate_factor _ _ _ _ (by norm_num),
    coordinate_factor _ _ _ _ (by nlinarith [sq_nonneg (-t-3)])]
  rw [show ((1 : ℝ)-0)^2+(-t-3)^2 = 1+(t+3)^2 by ring]
  norm_num <;> ring

private lemma weights_two (t : ℝ) : weight (points t) east 2 = 0 := by
  unfold weight
  apply Finset.prod_eq_zero (i := (0 : Fin 4)) (by decide)
  change ‖east - ray (pt (-4) 0) (pt 0 0)‖^2 = 0
  rw [coordinate_factor _ _ _ _ (by norm_num)]
  norm_num

private lemma weights_three (t : ℝ) :
    weight (points t) east 3 = (2+2 / Real.sqrt (1+t^2)) *
      ((2+2 / Real.sqrt (1+(t+3)^2)) * (2+10 / Real.sqrt (25+t^2))) := by
  rw [weight, show (Finset.univ.erase (3 : Fin 4)) = {0,1,2} by decide]
  simp only [Finset.prod_insert (show (0 : Fin 4) ∉ ({1,2} : Finset _) by decide),
    Finset.prod_insert (show (1 : Fin 4) ∉ ({2} : Finset _) by decide), Finset.prod_singleton]
  change ‖east - ray (pt 1 (-t)) (pt 0 0)‖^2 *
    (‖east - ray (pt 1 (-t)) (pt 0 3)‖^2 * ‖east - ray (pt 1 (-t)) (pt (-4) 0)‖^2) = _
  rw [coordinate_factor _ _ _ _ (by nlinarith [sq_nonneg (0+t)]),
    coordinate_factor _ _ _ _ (by nlinarith [sq_nonneg (3+t)]),
    coordinate_factor _ _ _ _ (by nlinarith [sq_nonneg (0+t)])]
  rw [show ((0 : ℝ)-1)^2+(3-(-t))^2 = 1+(t+3)^2 by ring]
  norm_num
  ring


private lemma strict_winner {t : ℝ} (ht : 12 ≤ t) :
    0 < weight (points t) east 0 ∧
    ∀ i : Fin 4, i ≠ 0 → weight (points t) east i < weight (points t) east 0 := by
  have ht2 : 12^2 ≤ t^2 := pow_le_pow_left₀ (by norm_num) ht 2
  have ht3 : 15^2 ≤ (t+3)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have h12 : 12 < Real.sqrt (1+t^2) := (Real.lt_sqrt (by norm_num)).2 (by linarith)
  have h15 : 15 < Real.sqrt (1+(t+3)^2) := (Real.lt_sqrt (by norm_num)).2 (by linarith)
  have h13 : 13 ≤ Real.sqrt (25+t^2) :=
    (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith)
  have hp : (72/5 : ℝ) < weight (points t) east 0 := by
    rw [weights_zero]
    have h := (div_lt_iff₀ (by linarith : 0 < Real.sqrt (1+t^2))).2
      (show (2 : ℝ) < (1/5) * Real.sqrt (1+t^2) by linarith)
    linarith
  refine ⟨by linarith, fun i hi => ?_⟩
  fin_cases i
  · exact (hi rfl).elim
  · change weight (points t) east 1 < weight (points t) east 0
    rw [weights_one]
    have hrs : 0 < 2 / Real.sqrt (1+(t+3)^2) := by positivity
    linarith
  · change weight (points t) east 2 < weight (points t) east 0
    rw [weights_two]
    linarith
  · change weight (points t) east 3 < weight (points t) east 0
    rw [weights_three]
    have h1 : 2 / Real.sqrt (1+t^2) ≤ 1/6 :=
      (div_le_iff₀ (by linarith)).2 (by linarith)
    have h2 : 2 / Real.sqrt (1+(t+3)^2) ≤ 2/15 :=
      (div_le_iff₀ (by linarith)).2 (by linarith)
    have h3 : 10 / Real.sqrt (25+t^2) ≤ 10/13 :=
      (div_le_iff₀ (by linarith)).2 (by linarith)
    calc
      _ ≤ (2+1/6 : ℝ)*((2+2/15)*(2+10/13)) := by gcongr
      _ < weight (points t) east 0 := by norm_num; linarith

private lemma approximation_limit {n d : ℕ} (x : Fin n → Point d)
    (y : Point d) (j : Fin n) (hj : 0 < weight x y j)
    (hmax : ∀ i, i ≠ j → weight x y i < weight x y j) :
    Tendsto (fun m => approximation x m y) atTop (𝓝 (x j)) := by
  classical
  let r : Fin n → ℝ := fun i => weight x y i / weight x y j
  let l : Fin n → ℝ := fun i => if i = j then 1 else 0
  have hrj : r j = 1 := div_self hj.ne'
  have hlo (i) : 0 ≤ weight x y i := Finset.prod_nonneg fun _ _ => sq_nonneg _
  have hp (i : Fin n) : Tendsto (fun m : ℕ => r i ^ m) atTop (𝓝 (l i)) := by
    by_cases h : i = j
    · subst i
      simpa [hrj, l] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    · have h0 := div_nonneg (hlo i) hj.le
      have h1 : r i < 1 := (div_lt_one hj).2 (hmax i h)
      simpa [l, h] using tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hden : Tendsto (fun m : ℕ => ∑ i, r i^m) atTop (𝓝 (1 : ℝ)) := by
    simpa [l] using tendsto_finsetSum Finset.univ (fun i _ => hp i)
  have hnum : Tendsto (fun m : ℕ => ∑ i, r i^m • x i) atTop (𝓝 (x j)) := by
    have h := tendsto_finsetSum Finset.univ
      (fun i _ => (hp i).smul (tendsto_const_nhds : Tendsto (fun _ : ℕ => x i) atTop (𝓝 (x i))))
    simpa [l, ite_smul, Finset.sum_ite_eq'] using h
  have heq (m : ℕ) : approximation x m y =
      (∑ i, r i^m)⁻¹ • ∑ i, r i^m • x i := by
    have hfactor (i) : weight x y i^m = (weight x y j)^m * r i^m := by
      rw [← mul_pow]
      have h : weight x y j * r i = weight x y i := by dsimp [r]; field_simp
      rw [h]
    have hdenom : ∑ i, weight x y i^m = (weight x y j)^m * ∑ i, r i^m := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hfactor i)
    have hnumer : ∑ i, weight x y i^m • x i = (weight x y j)^m • ∑ i, r i^m • x i := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [hfactor, mul_smul]
    rw [approximation, hdenom, hnumer, smul_smul, mul_inv_rev, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hj.ne'), mul_one]
  simpa [heq] using (hden.inv₀ one_ne_zero).smul hnum


private lemma origin_interior {t : ℝ} (ht : 12 ≤ t) :
    (0 : Point 2) ∈ interior (convexHull ℝ (Set.range (points t))) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  let D := 15+4*t
  let e := 1 / ((t+4)*D)
  have hD : 0 < D := by dsimp [D]; linarith
  have hT : 0 < t+4 := by linarith
  have he : 0 < e := by dsimp [e]; positivity
  have heD : e*D = 1/(t+4) := by dsimp [e]; field_simp
  have heT : e*(t+4) = 1/D := by dsimp [e]; field_simp
  refine ⟨e,he,?_⟩
  intro x hx
  have hn : ‖x‖ < e := by simpa using hx
  let u : ℝ := x 0
  let v : ℝ := x 1
  have hu : |u| < e := (by simpa [u, Real.norm_eq_abs] using PiLp.norm_apply_le x 0 :
    |u| ≤ ‖x‖).trans_lt hn
  have hv : |v| < e := (by simpa [v, Real.norm_eq_abs] using PiLp.norm_apply_le x 1 :
    |v| ≤ ‖x‖).trans_lt hn
  obtain ⟨hu1,hu2⟩ := abs_lt.mp hu
  obtain ⟨hv1,hv2⟩ := abs_lt.mp hv
  let b := (3-(t+3)*u-v)/D
  let c := u+4*b
  let a := (v+t*c)/3
  have hD1 : 1/D < 1 := (div_lt_one hD).2 (by dsimp [D]; linarith)
  have hT1 : 1/(t+4) < 1 := (div_lt_one hT).2 (by linarith)
  have hprod : (t+3)*u < (t+3)*e := mul_lt_mul_of_pos_left hu2 (by linarith)
  have hb : e < b := by
    dsimp [b]
    apply (lt_div_iff₀ hD).2
    nlinarith only [heD,heT,hD1,hT1,hprod,hv2]
  have hc : 0 < c := by dsimp [c]; linarith
  have hce : e < c := by dsimp [c]; linarith
  have ha : 0 < a := by
    dsimp [a]
    have htc : c < t*c := by nlinarith only [mul_pos (show 0 < t - 1 by linarith) hc]
    linarith
  have hsum : a+b+c = 1 := by
    have hbD : D*b = 3-(t+3)*u-v := by dsimp [b]; field_simp
    dsimp [D] at hbD
    dsimp [a,c]
    nlinarith only [hbD]
  let w : Fin 4 → ℝ := ![0,a,b,c]
  have hcomb : (∑ i, w i • points t i) = x := by
    apply PiLp.ext
    intro i
    fin_cases i
    · simp [Fin.sum_univ_succ, w, points, pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, c, u]
      ring
    · simp [Fin.sum_univ_succ, w, points, pt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, a, v]
      ring
  rw [← hcomb]
  apply (convex_convexHull ℝ (Set.range (points t))).sum_mem
  · intro i _
    fin_cases i <;> simp [w,ha.le,hb.le.trans' he.le,hc.le]
  · simpa [Fin.sum_univ_succ,w,add_assoc] using hsum
  · intro i _
    exact subset_convexHull ℝ _ (Set.mem_range_self i)

/-- Every parameter at least twelve yields a counterexample to the exact approximation map. -/
theorem family_disproof {t : ℝ} (ht : 12 ≤ t) :
    ¬ Tendsto (fun m : ℕ =>
      Metric.hausdorffEDist (approximation (points t) m '' Metric.sphere 0 1)
        (frontier (convexHull ℝ (Set.range (points t))))) atTop (𝓝 0) := by
  intro h
  obtain ⟨hp,hmax⟩ := strict_winner ht
  have hlim : Tendsto (fun m => approximation (points t) m east) atTop (𝓝 0) := by
    have h0 : points t 0 = 0 := pt_zero
    simpa only [h0] using approximation_limit (points t) east 0 hp hmax
  let S := frontier (convexHull ℝ (Set.range (points t)))
  have hdist : Tendsto (fun m => Metric.infEDist (approximation (points t) m east) S) atTop
      (𝓝 (Metric.infEDist (0 : Point 2) S)) :=
    (Metric.continuous_infEDist (s := S)).continuousAt.tendsto.comp hlim
  have he : Metric.infEDist (0 : Point 2) S ≤ 0 :=
    le_of_tendsto_of_tendsto' hdist h (fun m =>
      Metric.infEDist_le_hausdorffEDist_of_mem ⟨east,east_on_sphere,rfl⟩)
  have hf : (0 : Point 2) ∈ S :=
    (Metric.mem_iff_infEDist_zero_of_closed isClosed_frontier).2 (le_antisymm he bot_le)
  exact hf.2 (origin_interior ht)

end OMA.Malkoun

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2004_04538.main) := by
  intro h
  exact OMA.Malkoun.family_disproof (t := 12) (by norm_num)
    (h 4 2 (by decide) (by decide) _ (OMA.Malkoun.points_injective 12))
