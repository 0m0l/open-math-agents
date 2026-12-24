import OMAStatements.S_g_pl_gd_middle_stepsize_rate
import Mathlib

namespace OMA_Helpers

noncomputable section

def t (z : ℝ) := (z - 10 ^ 12) * (10 / 19) + 1
def T (z : ℝ) := min (max (t z) 0) 1
def S (z : ℝ) := 3 * T z ^ 2 - 2 * T z ^ 3
def D (z : ℝ) := 60 / 19 * T z * (1 - T z)

lemma tm (x : ℝ) : 0 ≤ T x ∧ T x ≤ 1 :=
  ⟨le_min (le_max_right _ _) (by norm_num), min_le_right _ _⟩

lemma tl (x y : ℝ) : |T x - T y| ≤ |x - y| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le
    ((abs_max_sub_max_le_abs _ _ _).trans ?_) (by simp))
  rw [show t x - t y = (x - y) * (10 / 19) by unfold t; ring, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 10 / 19)]
  linarith [abs_nonneg (x-y)]

lemma sm (x : ℝ) : 0 ≤ S x ∧ S x ≤ 1 := by
  obtain ⟨a,b⟩ := tm x
  unfold S
  constructor
  · linarith [mul_nonneg (sq_nonneg (T x)) (sub_nonneg.mpr b), sq_nonneg (T x)]
  · linarith [mul_nonneg (sq_nonneg (1 - T x)) a, sq_nonneg (1 - T x)]

lemma dm (x : ℝ) : 0 ≤ D x ∧ D x ≤ 0.79 := by
  obtain ⟨a,b⟩ := tm x
  unfold D
  constructor
  · exact mul_nonneg (by positivity) (sub_nonneg.mpr b)
  · linarith [sq_nonneg (2 * T x - 1)]

lemma sd (x : ℝ) : HasDerivAt S (D x) x := by
  by_cases h : 0 < t x ∧ t x < 1
  · have ht : HasDerivAt T (10 / 19) x := by
      have e : HasDerivAt t (10 / 19) x := by
        unfold t
        simpa only [one_mul] using (((hasDerivAt_id' x).sub_const (10 ^ 12)).mul_const (10 / 19 : ℝ)).add_const 1
      refine e.congr_of_eventuallyEq ?_
      filter_upwards [e.continuousAt.eventually (isOpen_Ioo.mem_nhds h)] with y hy
      exact (min_eq_left (max_le hy.2.le (by norm_num))).trans (max_eq_left hy.1.le)
    convert! ((ht.pow 2).const_mul 3).sub ((ht.pow 3).const_mul 2) using 1
    unfold D
    ring
  have he : T x = 0 ∨ T x = 1 := by
    unfold T
    by_cases h' : t x ≤ 0
    · left; rw [max_eq_right h']; norm_num
    · right; exact min_eq_right (le_max_of_le_left (by grind))
  have hd : D x = 0 := by unfold D; rcases he with e|e <;> rw [e] <;> ring
  rw [hd, hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_pow_sub_sub x (by norm_num : 1 < 2))
  refine Asymptotics.IsBigO.of_bound 3 (Filter.Eventually.of_forall fun y => ?_)
  simp only [smul_eq_mul, mul_zero, sub_zero, Real.norm_eq_abs, abs_pow, sq_abs]
  have hl := pow_le_pow_left₀ (abs_nonneg _) (tl y x) 2
  rw [sq_abs, sq_abs] at hl
  obtain ⟨a,b⟩ := tm y
  obtain ⟨c,d⟩ := sm y
  unfold S at *
  rw [abs_le]
  rcases he with e|e <;> rw [e] at hl ⊢ <;> constructor <;>
    linarith [pow_nonneg a 3, pow_nonneg (sub_nonneg.mpr b) 3, sq_nonneg (y-x)]

abbrev E := EuclideanSpace ℝ (Fin 2)
def F (z w : ℝ) := z ^ 2 / (2 * 10 ^ 12) + 0.45 * (w - 0.001) ^ 2 +
  0.0009 * S z * (Real.sin w + 0.0005 * S z - 0.00055)
def X (z w : ℝ) := z / 10 ^ 12 + 0.0009 * D z * (Real.sin w + 0.001 * S z - 0.00055)
def Y (z w : ℝ) := 0.9 * (w - 0.001) + 0.0009 * S z * Real.cos w
def f (v : E) := F (v 0) (v 1)

lemma grad (v : E) : HasGradientAt f !₂[X (v 0) (v 1), Y (v 0) (v 1)] v := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have p (i : Fin 2) : HasFDerivAt (fun v : E => v i) (EuclideanSpace.proj (𝕜 := ℝ) i) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have a := ((hasDerivAt_pow 2 (v 0)).div_const (2 * 10 ^ 12)).comp_hasFDerivAt v (p 0)
  have b := ((((hasDerivAt_id' (v 1)).sub_const 0.001).pow 2).const_mul 0.45).comp_hasFDerivAt v (p 1)
  have c := ((sd (v 0)).const_mul 0.0009).comp_hasFDerivAt v (p 0)
  have d := ((sd (v 0)).const_mul 0.0005).comp_hasFDerivAt v (p 0)
  have e := (Real.hasDerivAt_sin (v 1)).comp_hasFDerivAt v (p 1)
  have key := (a.add b).add (c.mul ((e.add d).sub_const 0.00055))
  refine HasFDerivAt.congr_fderiv (f := f) key ?_
  ext u
  simp [X, Y, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

lemma sl (z u : ℝ) : |S z - S u| ≤ |z - u| := by
  have h : LipschitzWith 1 S := by
    refine lipschitzWith_of_nnnorm_deriv_le (fun x => (sd x).differentiableAt) fun x => ?_
    rw [(sd x).deriv]
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs, abs_of_nonneg (dm x).1]
    linarith [(dm x).2]
  simpa [Real.dist_eq] using h.dist_le_mul z u

lemma dl (z u : ℝ) : |D z - D u| ≤ 4 * |z - u| := by
  rw [show D z - D u = (60 / 19 * (1 - T z - T u)) * (T z - T u) by unfold D; ring, abs_mul]
  refine mul_le_mul ?_ (tl z u) (abs_nonneg _) (by norm_num)
  rw [abs_le]
  constructor <;> linarith [(tm z).1, (tm z).2, (tm u).1, (tm u).2]

lemma prod (a b c d k : ℝ) (hb : |b| ≤ k) (hc : |c| ≤ 1) :
    |a * b - c * d| ≤ |a - c| * k + |b - d| := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) hc)

lemma lip (z w u v : ℝ) :
    (X z w - X u v) ^ 2 + (Y z w - Y u v) ^ 2 ≤ (z-u) ^ 2 + (w-v) ^ 2 := by
  have az := abs_nonneg (z-u)
  have aw := abs_nonneg (w-v)
  have hx : |X z w - X u v| ≤ 0.01 * |z-u| + 0.01 * |w-v| := by
    let B := fun z w => Real.sin w + 0.001 * S z - 0.00055
    have hb : |B z w| ≤ 2 := by
      unfold B
      rw [abs_le]
      constructor <;> linarith [(sm z).1, (sm z).2, Real.sin_le_one w, Real.neg_one_le_sin w]
    have hc : |B z w - B u v| ≤ |w-v| + 0.001 * |z-u| := by
      rw [show B z w - B u v = Real.sin w - Real.sin v + 0.001 * (S z - S u) by unfold B; ring]
      refine (abs_add_le _ _).trans (add_le_add (Real.abs_sin_sub_sin_le w v) ?_)
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 0.001)]
      exact mul_le_mul_of_nonneg_left (sl z u) (by norm_num)
    have h := prod (D z) _ (D u) (B u v) _ hb (by rw [abs_of_nonneg (dm u).1]; linarith [(dm u).2])
    rw [show X z w - X u v = (z-u) / 10 ^ 12 + 0.0009 * (D z * B z w - D u * B u v) by
      unfold B X; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 10 ^ 12),
      abs_of_pos (by norm_num : (0:ℝ) < 0.0009)]
    linarith [dl z u]
  have hy : |Y z w - Y u v| ≤ 0.01 * |z-u| + 0.91 * |w-v| := by
    have h := prod (S z) _ (S u) (Real.cos v) _ (Real.abs_cos_le_one w)
      (by rw [abs_of_nonneg (sm u).1]; exact (sm u).2)
    rw [show Y z w - Y u v = 0.9 * (w-v) + 0.0009 * (S z * Real.cos w - S u * Real.cos v) by
      unfold Y; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 0.9),
      abs_of_pos (by norm_num : (0:ℝ) < 0.0009)]
    linarith [sl z u, Real.abs_cos_sub_cos_le w v]
  have h := add_le_add (pow_le_pow_left₀ (abs_nonneg _) hx 2) (pow_le_pow_left₀ (abs_nonneg _) hy 2)
  rw [sq_abs, sq_abs] at h
  rw [← sq_abs (z-u), ← sq_abs (w-v)]
  linarith [sq_nonneg (|z-u| - |w-v|), sq_nonneg |z-u|, sq_nonneg |w-v|]

lemma sin_lower (w : ℝ) : w - w ^ 2 ≤ Real.sin w := by
  rcases le_or_gt w 0 with h|h
  · have hh := Real.sin_le (neg_nonneg.mpr h)
    rw [Real.sin_neg] at hh
    linarith [sq_nonneg w]
  rcases le_or_gt w 2 with k|k
  · linarith [Real.sin_gt_sub_cube h, mul_nonneg (sq_nonneg w) (sub_nonneg.mpr k), sq_nonneg w]
  · nlinarith [Real.neg_one_le_sin w]

lemma core (z w p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 0.79) :
    0.0001 * w ^ 2 - 0.000000013 ≤
      0.0018 * p * (Real.sin w + 0.001 * S z - 0.00055) + Y z w ^ 2 := by
  have hc : |S z * Real.cos w| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (sm z).1]
    exact mul_le_one₀ (sm z).2 (abs_nonneg _) (Real.abs_cos_le_one w)
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  have ha : 10 / 9 * Y z w + 0.00045 - w ^ 2 ≤ Real.sin w + 0.001 * S z - 0.00055 := by
    unfold Y
    linarith [sin_lower w, mul_le_of_le_one_right (sm z).1 (Real.cos_le_one w)]
  have hb : (0.9 * w - Y z w) ^ 2 ≤ 0.0018 ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (by norm_num : (0:ℝ) < 0.0018), abs_le]
    unfold Y
    constructor <;> linarith
  have hy : 0.405 * w ^ 2 - 0.0018 ^ 2 ≤ Y z w ^ 2 := by
    linarith [sq_nonneg (0.9 * w - 2 * Y z w)]
  linarith only [mul_le_mul_of_nonneg_left ha hp, mul_le_mul_of_nonneg_right hq (sq_nonneg w),
    mul_le_mul_of_nonneg_left hq hp, hp, sq_nonneg (Y z w + p / 990), hy, sq_nonneg w, sq_nonneg (Y z w)]

lemma zero_of_low {z : ℝ} (h : t z ≤ 0) : S z = 0 ∧ D z = 0 := by
  norm_num [S, D, T, max_eq_right h]

def m : ℝ := (1 - 2 / 10 ^ 8) / 10 ^ 12

lemma pl (z w : ℝ) : F z w ≤ (X z w ^ 2 + Y z w ^ 2) / (2 * m) := by
  unfold m
  rw [le_div_iff₀ (by norm_num)]
  rcases le_total (t z) 0 with h|h
  · obtain ⟨a,b⟩ := zero_of_low h
    unfold F X Y
    rw [a,b]
    linarith [sq_nonneg z, sq_nonneg (w - 0.001)]
  have hz : 0.99 ≤ z / 10 ^ 12 := by unfold t at h; linarith
  have hp : 0 ≤ z / 10 ^ 12 * D z := mul_nonneg (by linarith) (dm z).1
  have hq : z / 10 ^ 12 * D z ≤ 0.79 := by
    rcases le_total (z / 10 ^ 12) 1 with h1|h1
    · exact (mul_le_of_le_one_left (dm z).1 h1).trans (dm z).2
    have e : T z = 1 := min_eq_right (le_max_of_le_left (by unfold t; linarith))
    norm_num [D, e]
  have hc := core z w _ hp hq
  have ha : 0.0009 * S z * (Real.sin w + 0.0005 * S z - 0.00055) ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left
      (show Real.sin w + 0.0005 * S z - 0.00055 ≤ 2 by linarith [Real.sin_le_one w, (sm z).2]) (sm z).1
    linarith [(sm z).2]
  have hb := pow_le_pow_left₀ (by norm_num) hz 2
  unfold F X
  linarith only [ha, hb, hc, sq_nonneg w, sq_nonneg (w + 0.001),
    sq_nonneg (0.0009 * D z * (Real.sin w + 0.001 * S z - 0.00055))]

lemma nn (v : E) : 0 ≤ f v := by
  unfold f F
  rcases le_total (t (v 0)) 0 with h|h
  · rw [(zero_of_low h).1, mul_zero, zero_mul, add_zero]
    positivity
  have hz : 10 ^ 11 ≤ v 0 := by unfold t at h; linarith
  have ha := mul_le_mul_of_nonneg_left
    (show -2 ≤ Real.sin (v 1) + 0.0005 * S (v 0) - 0.00055 by
      linarith [Real.neg_one_le_sin (v 1), (sm (v 0)).1]) (sm (v 0)).1
  linarith [(sm (v 0)).2, sq_nonneg (v 1 - 0.001), pow_le_pow_left₀ (by norm_num) hz 2]

lemma gg (v : E) : gradient f v = !₂[X (v 0) (v 1), Y (v 0) (v 1)] := (grad v).gradient

lemma smooth (x y : E) : ‖gradient f x - gradient f y‖ ≤ 1 * ‖x - y‖ := by
  rw [one_mul, gg, gg]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  exact lip (x 0) (x 1) (y 0) (y 1)

end
end OMA_Helpers

open OMA_Helpers in
theorem OMA.disproof : ¬ (type_of% @OMA.S_g_pl_gd_middle_stepsize_rate.main) := by
  intro H
  have hb : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨v, rfl⟩; exact nn v⟩
  have hi : (⨅ v, f v) = 0 := by
    refine le_antisymm ((ciInf_le hb !₂[0, 0.001]).trans ?_) (le_ciInf nn)
    change F 0 0.001 ≤ 0
    norm_num [F, S, T, t]
  have hr := H 2 1 m (19/10) (by norm_num [m]) (by norm_num [m]) (by norm_num)
    (by norm_num [m]) f (fun v => (grad v).hasFDerivAt.differentiableAt) hb smooth
    (by
      intro v
      rw [hi, sub_zero, gg, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      exact pl (v 0) (v 1)) !₂[10 ^ 12, 0]
  have hg : gradient f !₂[10 ^ 12, 0] = !₂[1, 0] := by
    rw [gg]
    change (!₂[X (10 ^ 12) 0, Y (10 ^ 12) 0] : E) = _
    norm_num [X, Y, S, D, T, t]
  rw [hg, hi, sub_zero, sub_zero, max_eq_left (by norm_num [m])] at hr
  change F (10 ^ 12 - (19/10) * 1) (0 - (19/10) * 0) ≤ _ * F (10 ^ 12) 0 at hr
  norm_num [F, S, T, t, m] at hr
