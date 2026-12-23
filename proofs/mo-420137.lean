import OMAStatements.S_mo_420137
import Mathlib
open OMA.S_mo_420137 Set Filter
open scoped Topology

private lemma chainEst {n} {U : Set (E n)} {f : E n → ℝ} {A : ℝ} (hd : ∀ x ∈ U, DifferentiableAt ℝ f x) (hb : ∀ x ∈ U, ‖fderiv ℝ f x‖ ≤ A) {x y l} (p : Chain U x y l) : |f y - f x| ≤ A*l := by
  induction p with
  | start => simp
  | @step y l p z hs ih =>
    have h := (convex_segment y z).norm_image_sub_le_of_norm_fderiv_le (fun w hw => hd w (hs hw)) (fun w hw => hb w (hs hw)) (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
    rw [Real.norm_eq_abs, ← dist_eq_norm] at h
    calc
      _ = |(f z - f y) + (f y - f x)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith

private lemma gradEst {n} {U : Set (E n)} {f : E n → ℝ} {c γ A B r R : ℝ} (hc : 1 ≤ c) (hγ : 0 < γ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r) (hr1 : r ≤ R) (ck : Cork U c R) (hf : ∀ x ∈ U, |f x| ≤ A) (hd : ∀ x ∈ U, DifferentiableAt ℝ f x) (hh : ∀ x ∈ U, ∀ y ∈ U, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ B * dist x y ^ γ) (x) (hx : x ∈ U) : ‖fderiv ℝ f x‖ ≤ 2*A/r + (c^γ+1)*B*r^γ := by
  obtain ⟨z,hz,hsub⟩ := ck x hx r hr hr1
  have hzU : z ∈ U := hsub (Metric.mem_closedBall_self hr.le)
  let D := fderiv ℝ f z
  have hD : ‖D‖ ≤ 2*A/r + B*r^γ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro v hv
    let w := z + r • v
    have hw : dist w z = r := by simp [w, dist_eq_norm, norm_smul, hv, abs_of_pos hr]
    have hwB : w ∈ Metric.closedBall z r := hw.le
    have hlin : ∀ u ∈ Metric.closedBall z r, DifferentiableAt ℝ (fun a => f a - D a) u := fun u hu => (hd u (hsub hu)).sub D.differentiableAt
    have hder : ∀ u ∈ Metric.closedBall z r, ‖fderiv ℝ (fun a => f a - D a) u‖ ≤ B*r^γ := by
      intro u hu
      rw [fderiv_fun_sub (hd u (hsub hu)) D.differentiableAt, D.fderiv]
      exact (hh u (hsub hu) z hzU).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hu hγ.le) hB)
    have h := (convex_closedBall z r).norm_image_sub_le_of_norm_fderiv_le hlin hder (Metric.mem_closedBall_self hr.le) hwB
    rw [Real.norm_eq_abs, ← dist_eq_norm w z, hw] at h
    have h1 := abs_le.mp (hf w (hsub hwB))
    have h2 := abs_le.mp (hf z hzU)
    have hwD : D w = D z + r * D v := by simp [w]
    rw [hwD] at h
    obtain ⟨ha,hb⟩ := abs_le.mp h
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · apply (le_of_mul_le_mul_right _ hr)
      field_simp [hr.ne']
      nlinarith [h1.1,h2.2]
    · apply (le_of_mul_le_mul_right _ hr)
      field_simp [hr.ne']
      nlinarith [h1.2,h2.1]
  have hdiff := hh x hx z hzU
  have hh' : dist x z ^ γ ≤ c^γ*r^γ := by rw [← Real.mul_rpow (by linarith : 0 ≤ c) hr.le]; exact Real.rpow_le_rpow dist_nonneg hz hγ.le
  have ht := norm_add_le (fderiv ℝ f x - D) D
  rw [sub_add_cancel] at ht
  change ‖fderiv ℝ f x - D‖ ≤ _ at hdiff
  nlinarith [mul_le_mul_of_nonneg_left hh' hB]

private lemma diffGrad {n} {U : Set (E n)} {f g h : E n → ℝ} {c γ A B r R : ℝ} (hc : 1 ≤ c) (hγ : 0 < γ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r) (hr1 : r ≤ R) (ck : Cork U c R) (hg : High U γ g B) (hh : High U γ h B) (eg : ∀ x ∈ U, |f x-g x| ≤ A) (eh : ∀ x ∈ U, |f x-h x| ≤ A) (x) (hx : x ∈ U) : ‖fderiv ℝ g x - fderiv ℝ h x‖ ≤ 2*(2*A)/r + (c^γ+1)*(2*B)*r^γ := by
  have hd := fun y hy => (hg.1 y hy).1.sub (hh.1 y hy).1
  rw [← fderiv_sub (hg.1 x hx).1 (hh.1 x hx).1]
  apply gradEst hc hγ (by positivity) (by positivity) hr hr1 ck _ hd _ x hx
  · intro y hy
    change |g y - h y| ≤ _
    calc
      _ = |(f y - h y) - (f y - g y)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
      _ ≤ _ := by linarith [eg y hy, eh y hy]
  · intro y hy z hz
    rw [fderiv_sub (hg.1 y hy).1 (hh.1 y hy).1, fderiv_sub (hg.1 z hz).1 (hh.1 z hz).1, sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith [hg.2 y hy z hz, hh.2 y hy z hz])

private lemma highMono {n} {U : Set (E n)} {f : E n → ℝ} {γ B D : ℝ} (h : High U γ f B) (hb : B ≤ D) : High U γ f D := by
  refine ⟨fun x hx => ⟨(h.1 x hx).1,(h.1 x hx).2.1.trans hb,(h.1 x hx).2.2.trans hb⟩,?_⟩
  intro x hx y hy
  exact (h.2 x hx y hy).trans (mul_le_mul_of_nonneg_right hb (by positivity))

private lemma scales {n} {U : Set (E n)} {f : E n → ℝ} {M α γ : ℝ} (hγ : 0 < γ) (k : ℕ) (hK : KBound U α γ ((2/γ+1)/(2/γ+2)) f M) : ∃ h, Low U α (f-h) (M*((1/2:ℝ)^(2/γ))^k*(1/2:ℝ)^k) ∧ High U γ h (M*2^k) := by
  let d := (1/2:ℝ)^k
  have hd : 0 < d := by dsimp [d]; positivity
  have hP : (2/γ+2 : ℝ) ≠ 0 := by positivity
  obtain ⟨h,ha,hb⟩ := hK (d^(2/γ+2)) (by positivity)
  rw [← Real.rpow_mul hd.le, show (2/γ+2)*((2/γ+1)/(2/γ+2)) = 2/γ+1 by field_simp, Real.rpow_add_one hd.ne'] at ha
  rw [← Real.rpow_mul hd.le, show (2/γ+2)*((2/γ+1)/(2/γ+2)-1) = -1 by field_simp; ring, Real.rpow_neg_one] at hb
  have he : d^(2/γ) = ((1/2:ℝ)^(2/γ))^k := by rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ (1/2:ℝ)), mul_comm, Real.rpow_mul (by norm_num : 0 ≤ (1/2:ℝ)), Real.rpow_natCast]
  refine ⟨h,?_,?_⟩
  · simpa only [he, mul_assoc, d] using ha
  · simpa [d] using hb

theorem OMA.solution : type_of% @OMA.S_mo_420137.main := by
  intro n hn U ho hbo hne c R hc hR ck hq α γ hγ hγα hα
  have hpos : 0 < 2/γ := by positivity
  refine ⟨(2/γ+1)/(2/γ+2),by positivity,(div_lt_one (by linarith)).mpr (by linarith),?_⟩
  let s := (1/2:ℝ)^(2/γ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs1 : s ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hpos.le
  have hsg : s^γ = 1/4 := by dsimp [s]; rw [← Real.rpow_mul (by norm_num : 0 ≤ (1/2:ℝ)), div_mul_cancel₀ _ hγ.ne']; norm_num
  let D := 4/R + (c^γ+1)*4*R^γ
  have hc0 : 0 < c := by linarith
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨(1+2*D)*c,by positivity,?_⟩
  intro f M hM hK
  choose u hu hH using fun k => scales hγ k hK
  have err (k : ℕ) (x) (hx : x ∈ U) : |f x-u k x| ≤ M*s^k*(1/2:ℝ)^k := (hu k).1 x hx
  have inc (k : ℕ) (x) (hx : x ∈ U) : ‖fderiv ℝ (u (k+1)) x - fderiv ℝ (u k) x‖ ≤ D*M*(1/2:ℝ)^k := by
    let A := M*s^k*(1/2:ℝ)^k
    let B := M*2^(k+1)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hb : M*2^k ≤ B := by dsimp [B]; rw [pow_succ]; nlinarith [show 0 ≤ M*2^k by positivity]
    have en (y) (hy : y ∈ U) : |f y - u (k+1) y| ≤ A := by
      apply (err _ _ hy).trans
      change _ ≤ M*s^k*(1/2:ℝ)^k
      rw [pow_succ, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left hs1 hA]
    have hh := diffGrad hc hγ hA hB (mul_pos hR (pow_pos hs k)) (mul_le_of_le_one_right hR.le (pow_le_one₀ hs.le hs1)) ck (hH (k+1)) (highMono (hH k) hb) en (err k) x hx
    have he : (s^k)^γ = (1/4:ℝ)^k := by rw [← hsg, ← Real.rpow_natCast_mul hs.le, mul_comm, Real.rpow_mul hs.le, Real.rpow_natCast]
    rw [Real.mul_rpow hR.le (pow_nonneg hs.le k),he] at hh
    apply hh.trans_eq
    dsimp only [A,B,D]
    rw [pow_succ, show (1/4:ℝ)^k = (1/2:ℝ)^k*(1/2:ℝ)^k by rw [← mul_pow]; norm_num]
    have hi : (2:ℝ)^k*(1/2:ℝ)^k=1 := by rw [← mul_pow]; norm_num
    field_simp [ne_of_gt (pow_pos hs k), hR.ne']
    grind
  have grad (k : ℕ) (x) (hx : x ∈ U) : ‖fderiv ℝ (u k) x‖ ≤ M + D*M*(∑ j ∈ Finset.range k, (1/2:ℝ)^j) := by
    induction k with
    | zero => simpa using (hH 0).1 x hx |>.2.2
    | succ k ih =>
      have hh := norm_add_le (fderiv ℝ (u (k+1)) x - fderiv ℝ (u k) x) (fderiv ℝ (u k) x)
      rw [sub_add_cancel] at hh
      rw [Finset.sum_range_succ]
      linarith [inc k x hx]
  intro x hx y hy
  obtain ⟨l,hl,p⟩ := hq x hx y hy
  have bound (k : ℕ) := chainEst (fun w hw => ((hH k).1 w hw).1) (fun w hw => (grad k w hw).trans (show _ ≤ (1+2*D)*M by nlinarith [mul_le_mul_of_nonneg_left (sum_geometric_two_le k) (show 0 ≤ D*M by positivity)])) p
  have lim (w) (hw : w ∈ U) : Tendsto (fun k => u k w) atTop (𝓝 (f w)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) (show Tendsto (fun k : ℕ => M*(1/2:ℝ)^k) atTop (𝓝 0) by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)).const_mul M)
    rw [dist_comm, Real.dist_eq]
    exact (err k w hw).trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left (pow_le_one₀ hs.le hs1 (n:=k)) hM]) (by positivity))
  apply (le_of_tendsto ((lim y hy).sub (lim x hx)).abs (Eventually.of_forall bound)).trans
  nlinarith [mul_le_mul_of_nonneg_left hl (show 0 ≤ (1+2*D)*M by positivity)]
