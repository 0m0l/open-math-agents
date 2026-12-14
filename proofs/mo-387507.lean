import OMAStatements.S_mo_387507

open scoped BigOperators
open OMA.S_mo_387507

namespace OMA.Mo387507

private noncomputable def pt : Fin 4 → Plane :=
  fun i => if i.val = 0 then (0,0) else if i.val = 1 then (2,0) else if i.val = 2 then (0,3) else (1,-1)

private noncomputable def mix (w : Fin 4 → ℝ) : Plane :=
  (∑ i, w i * (pt i).1, ∑ i, w i * (pt i).2)

private def prob (w : Fin 4 → ℝ) : Prop := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1

private def body : Set Plane := convexHull ℝ (Set.range pt)

private theorem mix_mem (w : Fin 4 → ℝ) (hw : prob w) : mix w ∈ body := by
  have h := Finset.centerMass_mem_convexHull (s := Set.range pt) Finset.univ
    (w := w) (fun i _ => hw.1 i) (by rw [hw.2]; exact zero_lt_one)
    (z := pt) (fun i _ => Set.mem_range_self i)
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw.2] at h
  change mix w ∈ convexHull ℝ (Set.range pt)
  convert h using 1
  ext <;> simp [mix, Prod.fst_sum, Prod.snd_sum, smul_eq_mul]

private theorem vertex_mem (i : Fin 4) : pt i ∈ body := subset_convexHull ℝ _ (Set.mem_range_self i)

private theorem single_mix (w : Fin 4 → ℝ) (hw : prob w) (a : Fin 4)
    (hz : ∀ i, i ≠ a → w i = 0) : mix w = pt a := by
  have hm (f : Fin 4 → ℝ) : (∑ i, w i * f i) = f a := by
    have h1 : w a = 1 := by
      rw [← hw.2, Finset.sum_eq_single a (fun i _ hi => hz i hi) (by simp)]
    rw [Finset.sum_eq_single a (fun i _ hi => by rw [hz i hi, zero_mul]) (by simp), h1, one_mul]
  unfold mix
  rw [hm, hm]

private theorem mem_mix {p : Plane} (hp : p ∈ body) : ∃ w, prob w ∧ p = mix w := by
  apply (convexHull_min (𝕜 := ℝ) (t := {p : Plane | ∃ w, prob w ∧ p = mix w}) ?_ ?_) hp
  · rintro _ ⟨i, rfl⟩
    let w : Fin 4 → ℝ := fun j => if j = i then 1 else 0
    have hw : prob w := by
      constructor
      · intro j; simp only [w]; split_ifs <;> norm_num
      · simp [w]
    exact ⟨w, hw, (single_mix w hw i (by intro j hj; simp [w, hj])).symm⟩
  · rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩ a b ha hb hab
    refine ⟨fun i => a * u i + b * v i, ⟨fun i => add_nonneg (mul_nonneg ha (hu.1 i)) (mul_nonneg hb (hv.1 i)), ?_⟩, ?_⟩
    · simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, hu.2, hv.2, mul_one] using hab
    · ext <;> simp [mix, Fin.sum_univ_succ, smul_eq_mul] <;> ring

private theorem body_compact : IsCompact body := (Set.finite_range pt).isCompact_convexHull ℝ

private theorem bounds {p : Plane} (hp : p ∈ body) : 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ -1 ≤ p.2 := by
  obtain ⟨w, hw, rfl⟩ := mem_mix hp
  have hs := hw.2
  simp [Fin.sum_univ_succ] at hs
  have h0 := hw.1 0; have h1 := hw.1 1; have h2 := hw.1 2; have h3 := hw.1 3
  simp [mix, pt, Fin.sum_univ_succ]
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem vertex_frontier (i : Fin 4) : pt i ∈ frontier body := by
  refine ⟨subset_closure (vertex_mem i), ?_⟩
  intro hi
  obtain ⟨e, he, hs⟩ := Metric.isOpen_iff.mp isOpen_interior _ hi
  have mx (x y dx dy : ℝ) (hx : |dx| < e) (hy : |dy| < e)
      (h : (x,y) = pt i) : (x+dx,y+dy) ∈ body := by
    apply interior_subset (hs _)
    rw [Metric.mem_ball, ← h, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    simpa only [Prod.fst, Prod.snd, add_sub_cancel_left] using And.intro hx hy
  have hp : |e/2| < e := by rw [abs_of_pos (by linarith)]; linarith
  have hn : |-(e/2)| < e := by rwa [abs_neg]
  have hz : |(0:ℝ)| < e := by simpa
  fin_cases i
  · have h := (bounds (mx 0 0 (-(e/2)) 0 hn hz rfl)).1
    dsimp at h; linarith
  · have h := (bounds (mx 2 0 (e/2) 0 hp hz rfl)).2.1
    dsimp at h; linarith
  · have h := (bounds (mx 0 3 (-(e/2)) 0 hn hz rfl)).1
    dsimp at h; linarith
  · have h := (bounds (mx 1 (-1) 0 (-(e/2)) hz hn rfl)).2.2
    dsimp at h; linarith

private theorem inner : (interior body).Nonempty := by
  let s : Set Plane := {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 / 2 + p.2 / 3 < 1}
  have ho : IsOpen s := (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt ((continuous_fst.div_const 2).add (continuous_snd.div_const 3)) continuous_const))
  refine ⟨(1/2,1/2), ho.subset_interior_iff.mpr ?_ ?_⟩
  · intro p hp
    change 0 < p.1 ∧ 0 < p.2 ∧ p.1 / 2 + p.2 / 3 < 1 at hp
    let w : Fin 4 → ℝ := ![1-p.1/2-p.2/3,p.1/2,p.2/3,0]
    have hw : prob w := by
      constructor
      · intro i
        fin_cases i <;> simp [w] <;> linarith [hp.1,hp.2.1,hp.2.2]
      · simp [w,Fin.sum_univ_succ]
    have hm : mix w = p := by
      ext <;> simp [mix, w, pt, Fin.sum_univ_succ]
    rw [← hm]
    exact mix_mem w hw
  · norm_num [s]

private noncomputable def det (p q r : Plane) : ℝ :=
    p.1 * q.2 - p.2 * q.1 + (q.1 * r.2 - q.2 * r.1) + (r.1 * p.2 - r.2 * p.1)

private theorem area_det (p q r : Plane) : twiceArea p q r = |det p q r| := by
  unfold twiceArea det
  congr 1
  ring

private theorem expand (u v w : Fin 4 → ℝ) (hu : prob u) (hv : prob v) (hw : prob w) :
    det (mix u) (mix v) (mix w) =
      ∑ i, ∑ j, ∑ k, u i * v j * w k * det (pt i) (pt j) (pt k) := by
  have hu := hu.2; have hv := hv.2; have hw := hw.2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero] at hu hv hw
  simp [mix, det, pt, Fin.sum_univ_succ] at *
  linear_combination
    (-((v 1 * 2 + v 3) * (w 2 * 3 - w 3) - (v 2 * 3 - v 3) * (w 1 * 2 + w 3))) * hu +
    (-((w 1 * 2 + w 3) * (u 2 * 3 - u 3) - (w 2 * 3 - w 3) * (u 1 * 2 + u 3))) * hv +
    (-((u 1 * 2 + u 3) * (v 2 * 3 - v 3) - (u 2 * 3 - u 3) * (v 1 * 2 + v 3))) * hw

private def good (i j k : Fin 4) : Prop :=
  (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 2 ∧ k = 1) ∨
  (i = 1 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 2 ∧ k = 0) ∨
  (i = 2 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 1 ∧ k = 0)

private theorem dt_le (i j k : Fin 4) : |det (pt i) (pt j) (pt k)| ≤ 6 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [det, pt]

private theorem dt_eq (i j k : Fin 4) (h : |det (pt i) (pt j) (pt k)| = 6) : good i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num [det, pt, good, Fin.ext_iff] at *

private theorem triple_bound (u v w : Fin 4 → ℝ) (hu : prob u) (hv : prob v) (hw : prob w) :
    ∃ g : Fin 4 → Fin 4 → Fin 4 → ℝ,
      (∀ i j k, g i j k = u i * v j * w k * (6 - |det (pt i) (pt j) (pt k)|)) ∧
      (∀ i j k, 0 ≤ g i j k) ∧
      twiceArea (mix u) (mix v) (mix w) + (∑ i, ∑ j, ∑ k, g i j k) ≤ 6 := by
  let p := fun i j k : Fin 4 => u i * v j * w k
  let T := fun i j k => det (pt i) (pt j) (pt k)
  let g : Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j k => p i j k * (6 - |T i j k|)
  have hp : ∀ i j k, 0 ≤ p i j k := fun i j k => mul_nonneg (mul_nonneg (hu.1 i) (hv.1 j)) (hw.1 k)
  refine ⟨g, fun _ _ _ => rfl, fun i j k => mul_nonneg (hp i j k) (sub_nonneg.mpr (dt_le i j k)), ?_⟩
  rw [area_det, expand u v w hu hv hw]
  have h := Finset.abs_sum_le_sum_abs (fun i => ∑ j, ∑ k, p i j k * T i j k) Finset.univ
  have ha : (∑ i, |∑ j, ∑ k, p i j k * T i j k|) ≤ ∑ i, ∑ j, ∑ k, p i j k * |T i j k| := by
    apply Finset.sum_le_sum
    intro i _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul, abs_of_nonneg (hp i j k)]
  have hm : (∑ i, ∑ j, ∑ k, p i j k * |T i j k|) + (∑ i, ∑ j, ∑ k, g i j k) = 6 := by
    simp only [← Finset.sum_add_distrib]
    calc
      _ = ∑ i, ∑ j, ∑ k, p i j k * 6 := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro k _
        dsimp [g]; ring
      _ = 6 := by
        simp only [p, ← mul_assoc, mul_comm (_ * _ * _) (6:ℝ)]
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hu.2, hv.2, hw.2, one_mul, mul_one]
  exact (add_le_add_left (h.trans ha) _).trans_eq hm

private theorem good_perim (i j k : Fin 4) (h : good i j k) :
    perimeter (pt i) (pt j) (pt k) = 5 + Real.sqrt 13 := by
  rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    norm_num [perimeter, length, pt, Real.sqrt_sq_eq_abs] <;> ring

private theorem competitor : 5 + Real.sqrt 13 < perimeter (pt 1) (pt 2) (pt 3) := by
  norm_num [perimeter, length, pt, Real.sqrt_sq_eq_abs]
  have h1 := Real.sqrt_lt_sqrt (x := (6/5)^2) (y := 2) (by norm_num) (by norm_num)
  have h2 := Real.sqrt_lt_sqrt (x := 16) (y := 17) (by norm_num) (by norm_num)
  rw [Real.sqrt_sq (by norm_num)] at h1
  rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h2
  linarith

private theorem uniqU : ∀ a i j k : Fin 4, good a j k → good i j k → a = i := by
  intro a i j k h1 h2
  simp only [good, Fin.ext_iff] at h1 h2 ⊢
  omega

private theorem uniqV : ∀ a i j k : Fin 4, good i a k → good i j k → a = j := by
  intro a i j k h1 h2
  simp only [good, Fin.ext_iff] at h1 h2 ⊢
  omega

private theorem uniqW : ∀ a i j k : Fin 4, good i j a → good i j k → a = k := by
  intro a i j k h1 h2
  simp only [good, Fin.ext_iff] at h1 h2 ⊢
  omega

private theorem maximize {u v w : Fin 4 → ℝ} (hu : prob u) (hv : prob v) (hw : prob w)
    (hm : 6 ≤ twiceArea (mix u) (mix v) (mix w)) :
    perimeter (mix u) (mix v) (mix w) = 5 + Real.sqrt 13 := by
  obtain ⟨g, hg, hgn, hle⟩ := triple_bound u v w hu hv hw
  have hz : ∀ i j k, g i j k = 0 := by
    intro i j k
    have b : g i j k ≤ ∑ k, g i j k := Finset.single_le_sum (fun k _ => hgn i j k) (Finset.mem_univ k)
    have c : (∑ k, g i j k) ≤ ∑ j, ∑ k, g i j k := Finset.single_le_sum
      (fun j _ => Finset.sum_nonneg (fun k _ => hgn i j k)) (Finset.mem_univ j)
    have d : (∑ j, ∑ k, g i j k) ≤ ∑ i, ∑ j, ∑ k, g i j k := Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => hgn i j k))) (Finset.mem_univ i)
    have hh := b.trans (c.trans d)
    linarith [hgn i j k]
  have good_pos i j k (hi : 0 < u i) (hj : 0 < v j) (hk : 0 < w k) : good i j k := by
    have h := hz i j k
    rw [hg] at h
    exact dt_eq _ _ _ (by
      have hp := (mul_eq_zero.mp h).resolve_left (ne_of_gt (mul_pos (mul_pos hi hj) hk))
      linarith)
  have hasPos (x : Fin 4 → ℝ) (hx : prob x) : ∃ i, 0 < x i := by
    have h : 0 < ∑ i, x i := by rw [hx.2]; exact zero_lt_one
    obtain ⟨i, _, hi⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hx.1 i)).mp h
    exact ⟨i,hi⟩
  obtain ⟨i, hi⟩ := hasPos u hu
  obtain ⟨j, hj⟩ := hasPos v hv
  obtain ⟨k, hk⟩ := hasPos w hw
  have allU : ∀ a, a ≠ i → u a = 0 := by
    intro a ha
    by_contra hn
    have h := good_pos a j k (lt_of_le_of_ne (hu.1 a) (Ne.symm hn)) hj hk
    exact ha (uniqU a i j k h (good_pos i j k hi hj hk))
  have allV : ∀ a, a ≠ j → v a = 0 := by
    intro a ha
    by_contra hn
    have h := good_pos i a k hi (lt_of_le_of_ne (hv.1 a) (Ne.symm hn)) hk
    exact ha (uniqV a i j k h (good_pos i j k hi hj hk))
  have allW : ∀ a, a ≠ k → w a = 0 := by
    intro a ha
    by_contra hn
    have h := good_pos i j a hi hj (lt_of_le_of_ne (hw.1 a) (Ne.symm hn))
    exact ha (uniqW a i j k h (good_pos i j k hi hj hk))
  rw [single_mix u hu i allU, single_mix v hv j allV, single_mix w hw k allW]
  exact good_perim i j k (good_pos i j k hi hj hk)

private theorem csub : frontier body ⊆ body := frontier_subset_closure.trans (by rw [body_compact.isClosed.closure_eq])

end OMA.Mo387507

open OMA.Mo387507 in
/-- The area maximizing triangle is `(0,0), (2,0), (0,3)`, up to permutations;
replacing `(0,0)` by `(1,-1)` increases perimeter. -/
theorem OMA.solution : type_of% @OMA.S_mo_387507.main := by
  have vc (i j k : Fin 4) : OnCurve body (pt i) (pt j) (pt k) :=
    ⟨vertex_frontier i, vertex_frontier j, vertex_frontier k⟩
  have area6 : twiceArea (pt 0) (pt 1) (pt 2) = 6 := by norm_num [twiceArea, pt]
  refine ⟨body, body_compact, convex_convexHull ℝ _, inner, ⟨pt 0, pt 1, pt 2, vc 0 1 2, ?_⟩, ?_⟩
  · intro p q r h
    obtain ⟨u, hu, rfl⟩ := mem_mix (csub h.1)
    obtain ⟨v, hv, rfl⟩ := mem_mix (csub h.2.1)
    obtain ⟨w, hw, rfl⟩ := mem_mix (csub h.2.2)
    obtain ⟨g, _, hgn, hle⟩ := triple_bound u v w hu hv hw
    rw [area6]
    have h : (0:ℝ) ≤ ∑ i, ∑ j, ∑ k, g i j k :=
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun k _ => hgn i j k)))
    linarith
  · rintro ⟨p, q, r, ha, hp⟩
    obtain ⟨u, hu, rfl⟩ := mem_mix (csub ha.1.1)
    obtain ⟨v, hv, rfl⟩ := mem_mix (csub ha.1.2.1)
    obtain ⟨w, hw, rfl⟩ := mem_mix (csub ha.1.2.2)
    have harea := ha.2 _ _ _ (vc 0 1 2)
    rw [area6] at harea
    have hperim := hp.2 _ _ _ (vc 1 2 3)
    rw [maximize hu hv hw harea] at hperim
    exact (not_le_of_gt competitor) hperim
