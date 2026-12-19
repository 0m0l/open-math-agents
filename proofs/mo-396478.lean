import OMAStatements.S_mo_396478

namespace OMA.P_mo_396478

open Real Set
open scoped BigOperators

noncomputable section

private def a (x : ℝ) : ℝ := 1 + exp x * (x - 1)
private def b (x y : ℝ) : ℝ := 1 + exp x * (y - 1)
private def r (x : ℝ) : ℝ := exp (-x) + x - 1

private lemma a_zero : a 0 = 0 := by simp [a]
private lemma a_one : a 1 = 1 := by simp [a]
private lemma b_diag (x : ℝ) : b x x = a x := rfl
private lemma b_one (x : ℝ) : b x 1 = 1 := by simp [b]
private lemma b_compl (x y : ℝ) : 1 - b x y = exp x * (1 - y) := by
  unfold b
  ring

private lemma a_deriv (x : ℝ) : HasDerivAt a (x * exp x) x := by
  have h := ((hasDerivAt_exp x).mul ((hasDerivAt_id x).sub_const 1)).const_add 1
  change HasDerivAt a (exp x * (x - 1) + exp x * 1) x at h
  convert h using 1
  ring

private lemma a_cont : Continuous a := continuous_iff_continuousAt.mpr fun x =>
  (a_deriv x).continuousAt

private lemma a_strict : StrictMonoOn a (Icc (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) a_cont.continuousOn
  intro x hx
  rw [(a_deriv x).deriv, interior_Icc] at *
  exact mul_pos hx.1 (exp_pos x)

private lemma a_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : a x ∈ Icc (0 : ℝ) 1 := by
  constructor
  · rw [← a_zero]
    exact a_strict.monotoneOn (by simp) hx hx.1
  · rw [← a_one]
    exact a_strict.monotoneOn hx (by simp) hx.2

private lemma a_pos {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h : 0 < x) : 0 < a x := by
  rw [← a_zero]
  exact a_strict (by simp) hx h

private lemma r_eq (x : ℝ) : a x / exp x = r x := by
  rw [r, exp_neg, a]
  field_simp
  ring

private lemma r_mono : MonotoneOn r (Icc (0 : ℝ) 1) := by
  have hd (x : ℝ) : HasDerivAt r (1 - exp (-x)) x := by
    unfold r
    convert (((hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg).add
      (hasDerivAt_id x)).sub_const 1 using 1
    all_goals first | rfl | ring
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(hd x).deriv, interior_Icc] at *
  have : exp (-x) ≤ exp 0 := exp_le_exp.mpr (by linarith [hx.1])
  simpa using sub_nonneg.mpr (show exp (-x) ≤ 1 by simpa using this)

private lemma a_mul_exp_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : a x * exp 1 ≤ exp x := by
  have h := r_mono hx (show (1 : ℝ) ∈ Icc 0 1 by simp) hx.2
  rw [← r_eq, ← r_eq, a_one, div_le_div_iff₀ (exp_pos _) (exp_pos _), one_mul] at h
  exact h

private lemma a_sub_le {u v : ℝ} (hv : v ≤ 1) (huv : u < v) :
    a v - a u ≤ exp 1 * (v - u) := by
  obtain ⟨z, hz, he⟩ := exists_deriv_eq_slope a huv a_cont.continuousOn
    (fun x _ => (a_deriv x).differentiableAt.differentiableWithinAt)
  rw [(a_deriv z).deriv, eq_div_iff (sub_ne_zero.mpr huv.ne')] at he
  rw [← he]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (exp_pos _).le (hz.2.le.trans hv) |>.trans
      (exp_le_exp.mpr (hz.2.le.trans hv))) (sub_nonneg.mpr huv.le)

private lemma b_mono_y (x : ℝ) : StrictMono (b x) := by
  intro u v huv
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right huv 1) (exp_pos x)) 1

private lemma b_anti_x {x z y : ℝ} (hxz : x ≤ z) (hy : y ≤ 1) : b z y ≤ b x y := by
  unfold b
  exact add_le_add_right (mul_le_mul_of_nonpos_right (exp_le_exp.mpr hxz) (sub_nonpos.mpr hy)) 1

private lemma b_mem {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc x 1) :
    b x y ∈ Icc (0 : ℝ) 1 := by
  exact ⟨(a_mem hx).1.trans ((b_mono_y x).monotone hy.1),
    (b_mono_y x).monotone hy.2 |>.trans_eq (b_one x)⟩

private def gsum (j : ℕ) (t : ℝ) : ℝ := ∑ i ∈ Finset.range j, t ^ i
/-- The average of the first `k + 2` powers, starting with the constant term. -/
private def avg (k : ℕ) (t : ℝ) : ℝ := gsum (k + 2) t / ((k : ℝ) + 2)
/-- The polynomial quotient of `1 - avg k t` by `1 - t`. -/
private def loss (k : ℕ) (t : ℝ) : ℝ :=
  (∑ i ∈ Finset.range (k + 2), gsum i t) / ((k : ℝ) + 2)

private lemma gsum_cont (j : ℕ) : Continuous (gsum j) := by
  unfold gsum
  fun_prop

private lemma avg_cont (k : ℕ) : Continuous (avg k) :=
  (gsum_cont _).div_const _

private lemma loss_cont (k : ℕ) : Continuous (loss k) :=
  (continuous_finsetSum _ fun i _ => gsum_cont i).div_const _

private lemma gsum_nonneg (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gsum j t :=
  Finset.sum_nonneg fun _ _ => pow_nonneg ht _

private lemma avg_pos (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < avg k t := by
  apply div_pos _ (by positivity)
  have := Finset.single_le_sum (f := fun i : ℕ => t ^ i)
    (fun i (_ : i ∈ Finset.range (k + 2)) => pow_nonneg ht i)
    (show 0 ∈ Finset.range (k + 2) by simp)
  simp only [pow_zero] at this
  exact zero_lt_one.trans_le this

private lemma avg_le_one (k : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : avg k t ≤ 1 := by
  rw [avg, div_le_iff₀ (by positivity : 0 < (k : ℝ) + 2), one_mul]
  calc
    gsum (k + 2) t ≤ ∑ _ ∈ Finset.range (k + 2), (1 : ℝ) :=
      Finset.sum_le_sum fun i _ => pow_le_one₀ ht.1 ht.2
    _ = _ := by simp

private lemma avg_one (k : ℕ) : avg k 1 = 1 := by
  simp [avg, gsum, show (k : ℝ) + 2 ≠ 0 by positivity]

private lemma gsum_mono (j : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    gsum j u ≤ gsum j v :=
  Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ hu huv _

private lemma avg_mono (k : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    avg k u ≤ avg k v :=
  div_le_div_of_nonneg_right (gsum_mono _ hu huv) (by positivity)

private lemma loss_pos (k : ℕ) {t : ℝ} (ht : 0 ≤ t) : 0 < loss k t := by
  apply div_pos _ (by positivity)
  have := Finset.single_le_sum (f := fun i => gsum i t)
    (fun i (_ : i ∈ Finset.range (k + 2)) => gsum_nonneg i ht)
    (show 1 ∈ Finset.range (k + 2) by simp)
  simp only [gsum, Finset.range_one, Finset.sum_singleton, pow_zero] at this
  exact zero_lt_one.trans_le this

private lemma loss_mono (k : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    loss k u ≤ loss k v :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => gsum_mono i hu huv) (by positivity)

private lemma avg_mul_compl (k : ℕ) (t : ℝ) :
    avg k t * (1 - t) = (1 - t ^ (k + 2)) / ((k : ℝ) + 2) := by
  rw [avg, div_mul_eq_mul_div]
  exact congrArg (· / ((k : ℝ) + 2)) (geom_sum_mul_neg t (k + 2))

private lemma loss_mul_compl (k : ℕ) (t : ℝ) : loss k t * (1 - t) = 1 - avg k t := by
  have he : (k : ℝ) + 2 ≠ 0 := by positivity
  have h : 1 - gsum (k + 2) t / ((k : ℝ) + 2) =
      ((k : ℝ) + 2 - gsum (k + 2) t) / ((k : ℝ) + 2) := by
    rw [sub_div, div_self he]
  rw [loss, avg, div_mul_eq_mul_div, Finset.sum_mul, h]
  congr 1
  simp only [gsum, geom_sum_mul_neg, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, mul_one]

private def ratio (k : ℕ) (t : ℝ) : ℝ := t ^ (k + 1) / avg k t

private lemma ratio_mono (k : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    ratio k u ≤ ratio k v := by
  rw [ratio, ratio, div_le_div_iff₀ (avg_pos k hu) (avg_pos k (hu.trans huv)),
    avg, avg, ← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hv := hu.trans huv
  unfold gsum
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ k + 1 := by simp only [Finset.mem_range] at hi; omega
  have hp : k + 1 = i + (k + 1 - i) := by omega
  conv_lhs => rw [show u ^ (k + 1) = u ^ i * u ^ (k + 1 - i) by rw [← pow_add, ← hp]]
  conv_rhs => rw [show v ^ (k + 1) = v ^ i * v ^ (k + 1 - i) by rw [← pow_add, ← hp]]
  calc
    _ = (u ^ i * v ^ i) * u ^ (k + 1 - i) := by ring
    _ ≤ (u ^ i * v ^ i) * v ^ (k + 1 - i) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu huv _) (by positivity)
    _ = _ := by ring

private def second (k : ℕ) (x y : ℝ) : ℝ :=
  b x y ^ (k + 1) - a y * a x ^ (k + 1) - (1 - y) * avg k (b x y)

private lemma second_cont (k : ℕ) : Continuous (fun p : ℝ × ℝ => second k p.1 p.2) := by
  have ha := a_cont
  have hm := avg_cont k
  unfold second b
  fun_prop

private lemma second_geom (k : ℕ) (x y : ℝ) :
    (1 - y) * avg k (b x y) = (1 - b x y ^ (k + 2)) / (exp x * ((k : ℝ) + 2)) := by
  have h := avg_mul_compl k (b x y)
  rw [b_compl] at h
  rw [eq_div_iff (by positivity : 0 < (k : ℝ) + 2).ne'] at h
  rw [eq_div_iff (by positivity : 0 < exp x * ((k : ℝ) + 2)).ne']
  linear_combination h

private lemma second_strict_y (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    StrictMonoOn (second k x) (Icc x 1) := by
  intro u hu v hv huv
  have hbu := (b_mem hx hu).1
  have hbuv := b_mono_y x huv
  have hbv := hbu.trans hbuv.le
  have hab : a x ≤ b x u := (b_mono_y x).monotone hu.1
  have hax := (a_mem hx).1
  have hp : (b x v - b x u) * a x ^ k ≤ b x v ^ (k + 1) - b x u ^ (k + 1) := by
    calc
      _ ≤ (b x v - b x u) * b x u ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hax hab _) (sub_nonneg.mpr hbuv.le)
      _ = b x u ^ k * b x v - b x u ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ _ := sub_le_sub_right
        (by rw [pow_succ]; exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbu hbuv.le _) hbv) _
  have hbsub : b x v - b x u = exp x * (v - u) := by unfold b; ring
  have hC : (a v - a u) * a x ^ (k + 1) ≤ (b x v - b x u) * a x ^ k := by
    rw [hbsub]
    calc
      _ ≤ (exp 1 * (v - u)) * a x ^ (k + 1) :=
        mul_le_mul_of_nonneg_right (a_sub_le hv.2 huv) (pow_nonneg hax _)
      _ = (a x * exp 1) * (v - u) * a x ^ k := by rw [pow_succ]; ring
      _ ≤ _ := by
        gcongr
        exact a_mul_exp_le hx
  have hR : (1 - v) * avg k (b x v) < (1 - u) * avg k (b x u) := by
    rw [second_geom, second_geom]
    apply div_lt_div_of_pos_right _ (by positivity)
    exact sub_lt_sub_left (pow_lt_pow_left₀ hbuv hbu (by omega)) 1
  unfold second
  linarith only [hR, hC.trans hp, show
    (a v - a u) * a x ^ (k + 1) = a v * a x ^ (k + 1) - a u * a x ^ (k + 1) by ring]

/-- Dividing by the geometric average exhibits the dependence on the first coordinate. -/
private lemma second_norm_anti_x (k : ℕ) {x z y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) (hxz : x ≤ z) (hy : y ∈ Icc z 1) :
    second k z y / avg k (b z y) ≤ second k x y / avg k (b x y) := by
  have hyx : y ∈ Icc x 1 := ⟨hxz.trans hy.1, hy.2⟩
  have hby := (b_mem hz hy).1
  have hb := b_anti_x hxz hy.2
  have hposz := (avg_pos k hby).ne'
  have hposx := (avg_pos k (b_mem hx hyx).1).ne'
  have norm (w : ℝ) (hw : avg k (b w y) ≠ 0) :
      second k w y / avg k (b w y) =
        ratio k (b w y) - a y * a w ^ (k + 1) / avg k (b w y) - (1 - y) := by
    unfold second ratio
    field_simp
  rw [norm z hposz, norm x hposx]
  apply sub_le_sub_right
  apply sub_le_sub (ratio_mono k hby hb)
  have hy' := (a_mem (show y ∈ Icc (0 : ℝ) 1 from ⟨hz.1.trans hy.1, hy.2⟩)).1
  apply div_le_div₀
  · exact mul_nonneg hy' (pow_nonneg (a_mem hz).1 _)
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (a_mem hx).1 (a_strict.monotoneOn hx hz hxz) _) hy'
  · exact avg_pos k hby
  · exact avg_mono k hby hb

private lemma second_y_order (k : ℕ) {x z u v : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) (hxz : x ≤ z)
    (hu : u ∈ Icc x 1) (hv : v ∈ Icc z 1)
    (hsu : second k x u = 0) (hsv : second k z v = 0) : u ≤ v := by
  by_contra! h
  have hvm : v ∈ Icc x 1 := ⟨hxz.trans hv.1, hv.2⟩
  have hs := second_norm_anti_x k hx hz hxz hv
  rw [hsv, zero_div] at hs
  have hnon := (le_div_iff₀ (avg_pos k (b_mem hx hvm).1)).mp hs
  rw [zero_mul] at hnon
  have hlt := second_strict_y k hx hvm hu h
  linarith

private lemma second_diagonal (k : ℕ) (x : ℝ) :
    second k x x = (1 - x) * (exp x * a x ^ (k + 1) - avg k (a x)) := by
  simp only [second, b_diag]
  have h := b_compl x x
  rw [b_diag] at h
  linear_combination a x ^ (k + 1) * h

private def cutoffFun (k : ℕ) (x : ℝ) : ℝ := exp x * ratio k (a x)

private lemma cutoff_strict (k : ℕ) : StrictMonoOn (cutoffFun k) (Icc (0 : ℝ) 1) := by
  intro x hx z hz hxz
  have h := ratio_mono k (a_mem hx).1 (a_strict.monotoneOn hx hz hxz.le)
  have hp : 0 < ratio k (a z) :=
    div_pos (pow_pos (a_pos hz (hx.1.trans_lt hxz)) _) (avg_pos k (a_mem hz).1)
  exact (mul_le_mul_of_nonneg_left h (exp_pos x).le).trans_lt
    (mul_lt_mul_of_pos_right (exp_lt_exp.mpr hxz) hp)

private lemma cutoff_exists (k : ℕ) :
    ∃ c ∈ Ioo (0 : ℝ) 1, cutoffFun k c = 1 := by
  have hcont : ContinuousOn (cutoffFun k) (Icc (0 : ℝ) 1) := by
    have hc := (avg_cont k).comp a_cont
    have hd := a_cont.pow (k + 1)
    exact continuous_exp.continuousOn.mul
      (hd.continuousOn.div hc.continuousOn fun x hx => (avg_pos k (a_mem hx).1).ne')
  have h0 : cutoffFun k 0 = 0 := by simp [cutoffFun, ratio, a_zero]
  have h1 : cutoffFun k 1 = exp 1 := by simp [cutoffFun, ratio, a_one, avg_one]
  have hlt : 1 < exp 1 := by simp
  obtain ⟨c, hc, he⟩ := intermediate_value_Icc zero_le_one hcont
    (show (1 : ℝ) ∈ Icc (cutoffFun k 0) (cutoffFun k 1) by rw [h0, h1]; exact ⟨zero_le_one, hlt.le⟩)
  refine ⟨c, ⟨lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩, he⟩
  · rintro rfl
    linarith
  · rintro rfl
    linarith

private lemma diagonal_cutoff (k : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    second k x x = (1 - x) * (avg k (a x) * (cutoffFun k x - 1)) := by
  rw [second_diagonal]
  unfold cutoffFun ratio
  have h := (avg_pos k (a_mem hx).1).ne'
  field_simp

private def uTerm (k : ℕ) (x : ℝ) : ℝ :=
  a x ^ k * (a x + ((k : ℝ) + 1) * exp x)

private def vTerm (k : ℕ) (x : ℝ) : ℝ :=
  a x ^ k * (r x + ((k : ℝ) + 1)) - exp (-x)

private def first (k : ℕ) (x y : ℝ) : ℝ :=
  a y * vTerm k x - (1 - a y) * (1 - y) * loss k (b x y)

private lemma first_cont (k : ℕ) : Continuous (fun p : ℝ × ℝ => first k p.1 p.2) := by
  have ha := a_cont
  have hl := loss_cont k
  unfold first vTerm r b
  fun_prop

/-- The first residual after clearing the factor contributed by the geometric sum. -/
private lemma first_geom (k : ℕ) (x y : ℝ) :
    exp x * first k x y = a y * uTerm k x + (1 - a y) * avg k (b x y) - 1 := by
  have hl := loss_mul_compl k (b x y)
  rw [b_compl] at hl
  have hr : exp x * r x = a x := by
    rw [← r_eq]
    field_simp
  have hv : exp x * vTerm k x = uTerm k x - 1 := by
    unfold vTerm uTerm
    rw [exp_neg]
    calc
      _ = a x ^ k * (exp x * r x + ((k : ℝ) + 1) * exp x) - exp x * (exp x)⁻¹ := by ring
      _ = _ := by rw [hr, mul_inv_cancel₀ (exp_pos x).ne']
  unfold first
  linear_combination a y * hv - (1 - a y) * hl

private lemma v_strict (k : ℕ) : StrictMonoOn (vTerm k) (Icc (0 : ℝ) 1) := by
  intro x hx z hz hxz
  have hr : 0 ≤ r x := by rw [← r_eq]; exact div_nonneg (a_mem hx).1 (exp_pos x).le
  have hp := pow_le_pow_left₀ (a_mem hx).1 (a_strict.monotoneOn hx hz hxz.le) k
  have hm := r_mono hx hz hxz.le
  have he : exp (-z) < exp (-x) := exp_lt_exp.mpr (neg_lt_neg hxz)
  have hmul := mul_le_mul hp (add_le_add_right hm ((k : ℝ) + 1))
    (by positivity) (pow_nonneg (a_mem hz).1 _)
  unfold vTerm
  linarith only [hmul, he]

private def rhs (k : ℕ) (x y : ℝ) : ℝ :=
  (1 - a y) / a y * ((1 - y) * loss k (b x y))

private lemma first_eq_iff (k : ℕ) {x y : ℝ} (hy : 0 < a y) :
    first k x y = 0 ↔ vTerm k x = rhs k x y := by
  unfold first rhs
  rw [sub_eq_zero, div_mul_eq_mul_div, eq_div_iff hy.ne']
  ring_nf

private lemma rhs_anti_x (k : ℕ) {x z y : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) (hxz : x ≤ z) (hy : y ∈ Icc z 1) (hypos : 0 < y) :
    rhs k z y ≤ rhs k x y := by
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hypos.le, hy.2⟩
  unfold rhs
  apply mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (loss_mono k (b_mem hz hy).1 (b_anti_x hxz hy.2))
      (sub_nonneg.mpr hy.2))
  exact div_nonneg (sub_nonneg.mpr (a_mem hy').2) (a_pos hy' hypos).le

private lemma rhs_alt (k : ℕ) (x y : ℝ) :
    rhs k x y = (1 - a y) / a y * ((1 - avg k (b x y)) / exp x) := by
  have h := loss_mul_compl k (b x y)
  rw [b_compl] at h
  unfold rhs
  congr 1
  apply (eq_div_iff (exp_pos x).ne').mpr
  linear_combination h

private lemma rhs_anti_y (k : ℕ) {x u v : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc x 1) (hv : v ∈ Icc x 1) (huv : u ≤ v) (hupos : 0 < u) :
    rhs k x v ≤ rhs k x u := by
  have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hupos.le, hu.2⟩
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hupos.le.trans huv, hv.2⟩
  have hap := a_pos hu' hupos
  have hav := a_pos hv' (hupos.trans_le huv)
  have ha := a_strict.monotoneOn hu' hv' huv
  rw [rhs_alt, rhs_alt]
  apply mul_le_mul
  · rw [div_le_div_iff₀ hav hap]
    nlinarith only [ha]
  · exact div_le_div_of_nonneg_right
      (sub_le_sub_left (avg_mono k (b_mem hx hu).1 ((b_mono_y x).monotone huv)) _) (exp_pos x).le
  · exact div_nonneg (sub_nonneg.mpr (avg_le_one k (b_mem hx hv))) (exp_pos x).le
  · exact div_nonneg (sub_nonneg.mpr (a_mem hu').2) hap.le

private lemma first_at_zero (k : ℕ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    first k 0 y < 0 := by
  have hv : vTerm k 0 ≤ 0 := by
    cases k <;> simp [vTerm, r, a_zero]
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2.le⟩
  have ha : a y < 1 := by rw [← a_one]; exact a_strict hy' (by simp) hy.2
  have hl := loss_pos k (b_mem (show (0 : ℝ) ∈ Icc 0 1 by simp) hy').1
  have hprod := mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hy.2)) hl
  unfold first
  exact sub_neg_of_lt ((mul_nonpos_of_nonneg_of_nonpos (a_mem hy').1 hv).trans_lt hprod)

private lemma first_at_cutoff (k : ℕ) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1)
    (he : cutoffFun k c = 1) : 0 < first k c c := by
  have hc' : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le⟩
  have hac := a_mem hc'
  have hp := a_pos hc' hc.1
  have havg : exp c * a c ^ (k + 1) = avg k (a c) := by
    unfold cutoffFun ratio at he
    rw [← mul_div_assoc, div_eq_iff (avg_pos k hac.1).ne', one_mul] at he
    exact he
  have hsum : 1 + a c ≤ gsum (k + 2) (a c) := by
    have hh : gsum (k + 2) (a c) = 1 + a c + a c ^ 2 * gsum k (a c) := by
      unfold gsum
      rw [show k + 2 = 2 + k by omega, Finset.sum_range_add]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      rw [Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_add]
    rw [hh]
    have := mul_nonneg (pow_nonneg hac.1 2) (gsum_nonneg k hac.1)
    linarith
  have hgsum : ((k : ℝ) + 2) * avg k (a c) = gsum (k + 2) (a c) := by
    unfold avg
    field_simp
  have hre : exp c * first k c c =
      a c ^ (k + 2) + ((k : ℝ) + 2 - a c) * avg k (a c) - 1 := by
    rw [first_geom, b_diag, uTerm]
    rw [show a c ^ (k + 2) = a c ^ k * a c * a c by rw [pow_succ, pow_succ]]
    rw [pow_succ] at havg
    linear_combination (((k : ℝ) + 1) * havg)
  have hm := mul_le_of_le_one_right hac.1 (avg_le_one k hac)
  have hpow : 0 < a c ^ (k + 2) := pow_pos hp _
  apply pos_of_mul_pos_right _ (exp_pos c).le
  rw [hre]
  nlinarith only [hsum, hgsum, hm, hpow]

private lemma solution_iff (k : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hay : 0 < a y) :
    S_mo_396478.IsSol (k + 2) (x, y) ↔ first k x y = 0 ∧ second k x y = 0 := by
  have hn : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hE := exp_pos x
  have hd : 1 + exp x * (((k : ℝ) + 2) - 2 + x) = a x + ((k : ℝ) + 1) * exp x := by
    unfold a
    ring
  have hD : 0 < a x + ((k : ℝ) + 1) * exp x := by
    rw [← hd]
    have hn' : 0 ≤ ((k : ℝ) + 2) - 2 + x := by
      linarith only [hx, Nat.cast_nonneg (α := ℝ) k]
    linarith only [mul_nonneg hE.le hn']
  have hden := mul_pos (mul_pos hE hay) hn
  have hpow : b x y ^ (k + 2) - 1 = -(exp x * ((k : ℝ) + 2) * ((1 - y) * avg k (b x y))) := by
    have hg := second_geom k x y
    rw [eq_div_iff (mul_pos hE hn).ne'] at hg
    linear_combination hg
  have ha := b_compl y y
  rw [b_diag] at ha
  unfold S_mo_396478.IsSol
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat,
    show k + 2 - 1 = k + 1 by omega]
  change ((a x ^ k =
        (exp y * (b x y ^ (k + 2) - 1) + exp x * ((k : ℝ) + 2)) /
          (exp x * a y * ((k : ℝ) + 2) * (1 + exp x * (((k : ℝ) + 2) - 2 + x)))) ∧
      (a x ^ (k + 1) =
        (b x y ^ (k + 2) - 1 + exp x * b x y ^ (k + 1) * ((k : ℝ) + 2)) /
          (exp x * a y * ((k : ℝ) + 2)))) ↔ (first k x y = 0 ∧ second k x y = 0)
  rw [hd, eq_div_iff (mul_pos hden hD).ne', eq_div_iff hden.ne', hpow]
  apply and_congr
  · have hh :
        a x ^ k * (exp x * a y * ((k : ℝ) + 2) * (a x + ((k : ℝ) + 1) * exp x)) -
            (exp y * -(exp x * ((k : ℝ) + 2) * ((1 - y) * avg k (b x y))) + exp x * ((k : ℝ) + 2)) =
          exp x * ((k : ℝ) + 2) * (exp x * first k x y) := by
      rw [first_geom, uTerm]
      linear_combination -exp x * ((k : ℝ) + 2) * avg k (b x y) * ha
    rw [← sub_eq_zero, hh, mul_eq_zero, mul_eq_zero]
    simp [hn.ne', hE.ne']
  · have hh :
        a x ^ (k + 1) * (exp x * a y * ((k : ℝ) + 2)) -
            (-(exp x * ((k : ℝ) + 2) * ((1 - y) * avg k (b x y))) +
              exp x * b x y ^ (k + 1) * ((k : ℝ) + 2)) =
          -(exp x * ((k : ℝ) + 2)) * second k x y := by
      unfold second
      ring
    rw [← sub_eq_zero, hh, mul_eq_zero]
    simp [(mul_pos hE hn).ne']

/-- The unique ordinate varies continuously since its graph on the interval is compact. -/
private lemma branch_cont (k : ℕ) {c : ℝ} (hc : c ≤ 1) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) c, f x ∈ Icc x 1 ∧ second k x (f x) = 0) :
    ContinuousOn f (Icc 0 c) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  let graph : Set (ℝ × ℝ) :=
    (Icc 0 c ×ˢ Icc 0 1) ∩ {p | p.1 ≤ p.2} ∩ {p | second k p.1 p.2 = 0} ∩ Prod.snd ⁻¹' t
  have hclosed : IsCompact graph := by
    apply IsCompact.inter_right
    · apply IsCompact.inter_right
      · exact (isCompact_Icc.prod isCompact_Icc).inter_right
          (isClosed_le continuous_fst continuous_snd)
      · exact isClosed_eq (second_cont k) continuous_const
    · exact ht.preimage continuous_snd
  refine ⟨Prod.fst '' graph, (hclosed.image continuous_fst).isClosed, ?_⟩
  ext x
  constructor
  · rintro ⟨hxt, hx⟩
    obtain ⟨hm, he⟩ := hf x hx
    refine ⟨⟨(x, f x), ?_, rfl⟩, hx⟩
    exact ⟨⟨⟨⟨hx, ⟨hx.1.trans hm.1, hm.2⟩⟩, hm.1⟩, he⟩, hxt⟩
  · rintro ⟨⟨⟨z, y⟩, hzy, rfl⟩, hx⟩
    obtain ⟨⟨⟨⟨_, hy⟩, hxy⟩, hsec⟩, hyt⟩ := hzy
    obtain ⟨hm, he⟩ := hf z hx
    have h := (second_strict_y k (show z ∈ Icc (0 : ℝ) 1 from ⟨hx.1, hx.2.trans hc⟩)).injOn
      hm ⟨hxy, hy.2⟩ (he.trans hsec.symm)
    refine ⟨?_, hx⟩
    change f z ∈ t
    rw [h]
    exact hyt

private lemma first_roots_x_eq (k : ℕ) {x z u v : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc x 1) (hv : v ∈ Icc z 1)
    (hu' : 0 < u) (hv' : 0 < v) (hfu : first k x u = 0) (hfv : first k z v = 0)
    (hsu : second k x u = 0) (hsv : second k z v = 0) : x = z := by
  have hfu' := (first_eq_iff k (a_pos ⟨hu'.le, hu.2⟩ hu')).mp hfu
  have hfv' := (first_eq_iff k (a_pos ⟨hv'.le, hv.2⟩ hv')).mp hfv
  have ordered {x z u v : ℝ}
      (hx : x ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc x 1) (hv : v ∈ Icc z 1)
      (hu' : 0 < u) (hv' : 0 < v) (hfu : vTerm k x = rhs k x u) (hfv : vTerm k z = rhs k z v)
      (hsu : second k x u = 0) (hsv : second k z v = 0) (hlt : x < z) : False := by
    have huv := second_y_order k hx hz hlt.le hu hv hsu hsv
    have h := (rhs_anti_x k hz hlt.le hv hv').trans
      (rhs_anti_y k hx hu ⟨hlt.le.trans hv.1, hv.2⟩ huv hu')
    rw [← hfv, ← hfu] at h
    exact (v_strict k hx hz hlt).not_ge h
  rcases lt_trichotomy x z with h | h | h
  · exact (ordered hx hz hu hv hu' hv' hfu' hfv' hsu hsv h).elim
  · exact h
  · exact (ordered hz hx hv hu hv' hu' hfv' hfu' hsv hsu h).elim

private lemma second_at_one (k : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    0 < second k x 1 := by
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.le⟩
  have hax : a x < 1 := by rw [← a_one]; exact a_strict hx' (by simp) hx.2
  simp only [second, b_one, a_one, one_pow, one_mul, sub_self, zero_mul, sub_zero]
  exact sub_pos.mpr (by simpa using
    (pow_lt_pow_left₀ hax (a_mem hx').1 (show k + 1 ≠ 0 by omega)))

private lemma system_unique (k : ℕ) :
    ∃! p : ℝ × ℝ, p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 < p.2 ∧
      S_mo_396478.IsSol (k + 2) p := by
  classical
  obtain ⟨c, hc, hce⟩ := cutoff_exists k
  have hc' : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le⟩
  have hdiag_lt (x : ℝ) (hx : 0 ≤ x) (hxc : x < c) : second k x x < 0 := by
    have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx, hxc.le.trans hc.2.le⟩
    have hcut := cutoff_strict k hx' hc' hxc
    rw [hce] at hcut
    rw [diagonal_cutoff k hx']
    exact mul_neg_of_pos_of_neg (sub_pos.mpr (hxc.trans hc.2))
      (mul_neg_of_pos_of_neg (avg_pos k (a_mem hx').1) (sub_neg.mpr hcut))
  have hdiag_c : second k c c = 0 := by
    rw [diagonal_cutoff k hc', hce, sub_self, mul_zero, mul_zero]
  have hroot (x : ℝ) (hx : x ∈ Icc (0 : ℝ) c) : ∃ y ∈ Icc x 1, second k x y = 0 := by
    have hx1 : x < 1 := hx.2.trans_lt hc.2
    have hcont : Continuous (second k x) :=
      (second_cont k).comp (continuous_const.prodMk continuous_id)
    have hdiag : second k x x ≤ 0 := by
      rcases hx.2.lt_or_eq with h | rfl
      · exact (hdiag_lt x hx.1 h).le
      · exact hdiag_c.le
    exact intermediate_value_Icc hx1.le hcont.continuousOn
      (show (0 : ℝ) ∈ Icc (second k x x) (second k x 1) from
        ⟨hdiag, (second_at_one k ⟨hx.1, hx1⟩).le⟩)
  let f (x : ℝ) := if h : x ∈ Icc (0 : ℝ) c then Classical.choose (hroot x h) else 0
  have hf (x : ℝ) (hx : x ∈ Icc (0 : ℝ) c) : f x ∈ Icc x 1 ∧ second k x (f x) = 0 := by
    simpa only [f, dif_pos hx] using Classical.choose_spec (hroot x hx)
  have hc_mem : c ∈ Icc (0 : ℝ) c := ⟨hc.1.le, le_rfl⟩
  have h0_mem : (0 : ℝ) ∈ Icc 0 c := ⟨le_rfl, hc.1.le⟩
  have hfc : f c = c :=
    (second_strict_y k hc').injOn (hf c hc_mem).1 ⟨le_rfl, hc.2.le⟩
      ((hf c hc_mem).2.trans hdiag_c.symm)
  have hf0 : f 0 ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨hm, he⟩ := hf 0 h0_mem
    constructor
    · apply lt_of_le_of_ne hm.1
      intro h
      rw [← h] at he
      exact (hdiag_lt 0 le_rfl hc.1).ne he
    · apply lt_of_le_of_ne hm.2
      intro h
      rw [h] at he
      exact (second_at_one k ⟨le_rfl, zero_lt_one⟩).ne' he
  have hfirst_cont : ContinuousOn (fun x => first k x (f x)) (Icc 0 c) :=
    (first_cont k).comp_continuousOn (continuousOn_id.prodMk (branch_cont k hc.2.le hf))
  have h0 := first_at_zero k hf0
  have h1 : 0 < first k c (f c) := by rw [hfc]; exact first_at_cutoff k hc hce
  obtain ⟨x, hx, hfirst⟩ := intermediate_value_Icc hc.1.le hfirst_cont
    (show (0 : ℝ) ∈ Icc (first k 0 (f 0)) (first k c (f c)) from ⟨h0.le, h1.le⟩)
  change first k x (f x) = 0 at hfirst
  have hxc : x < c := by
    apply lt_of_le_of_ne hx.2
    intro he
    rw [he] at hfirst
    exact h1.ne' hfirst
  obtain ⟨hy, hsecond⟩ := hf x hx
  have hxy : x < f x := by
    apply lt_of_le_of_ne hy.1
    intro he
    rw [← he] at hsecond
    exact (hdiag_lt x hx.1 hxc).ne hsecond
  have hx' : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hxc.le.trans hc.2.le⟩
  have hy' : f x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.trans hy.1, hy.2⟩
  have hypos := hx.1.trans_lt hxy
  refine ⟨(x, f x), ⟨hx', hy', hxy, (solution_iff k hx.1 (a_pos hy' hypos)).mpr
    ⟨hfirst, hsecond⟩⟩, ?_⟩
  rintro ⟨z, v⟩ ⟨hz, hv, hzv, hsol⟩
  have hvpos := hz.1.trans_lt hzv
  obtain ⟨hF, hS⟩ := (solution_iff k hz.1 (a_pos hv hvpos)).mp hsol
  have hvm : v ∈ Icc z 1 := ⟨hzv.le, hv.2⟩
  have he : z = x := first_roots_x_eq k hz hx' hvm hy hvpos hypos hF hfirst hS hsecond
  subst z
  exact Prod.ext rfl ((second_strict_y k hx').injOn hvm hy (hS.trans hsecond.symm))

end
end OMA.P_mo_396478

open OMA.P_mo_396478 in
theorem OMA.solution : type_of% @OMA.S_mo_396478.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  exact system_unique k
