import OMAStatements.S_mo_396478

open Real Set
open Finset (range sum_nonneg sum_le_sum mul_sum sum_mul sum_sub_distrib mem_range)
open OMA.S_mo_396478

namespace ShowcaseShowdown

private noncomputable def b (x y : ℝ) := 1 + exp x * (y - 1)
private noncomputable def a (x : ℝ) := b x x
private noncomputable def S (n : ℕ) (z : ℝ) := ∑ j ∈ range n, z ^ j
private noncomputable def T (n : ℕ) (z : ℝ) := ∑ j ∈ range n, S j z
private noncomputable def H (k : ℕ) (x : ℝ) :=
  a x ^ k * (exp (-x) + k + x) - exp (-x)

-- The iterated geometric sum makes the first residual strictly increasing in x.
private noncomputable def P (k : ℕ) (x y : ℝ) :=
  a y * H k x - (1 - a y) * ((1 - y) * T (k + 2) (b x y) / ((k + 2 : ℕ) : ℝ))

private noncomputable def Q (k : ℕ) (x y : ℝ) :=
  b x y ^ (k + 1) - a y * a x ^ (k + 1) -
    (1 - y) * S (k + 2) (b x y) / ((k + 2 : ℕ) : ℝ)

private lemma a_deriv (x : ℝ) : HasDerivAt a (x * exp x) x := by
  have h := (hasDerivAt_exp x).mul ((hasDerivAt_id x).sub_const 1)
  change HasDerivAt (fun t : ℝ => 1 + exp t * (t - 1)) _ x
  convert h.const_add 1 using 1 <;> (first | rfl | simp only [id_eq]; ring)

private lemma a_mono : StrictMonoOn a (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc ..)
  · unfold a b
    fun_prop
  · intro x hx
    rw [interior_Icc] at hx
    rw [(a_deriv x).deriv]
    exact mul_pos hx.1 (exp_pos x)

private lemma a_zero : a 0 = 0 := by simp [a, b]
private lemma a_one : a 1 = 1 := by simp [a, b]

private lemma a_nonneg {x : ℝ} (hx : x ∈ Icc 0 1) : 0 ≤ a x := by
  simpa [a_zero] using a_mono.monotoneOn (left_mem_Icc.mpr zero_le_one) hx hx.1

private lemma a_pos {x : ℝ} (hx : x ∈ Icc 0 1) (hx0 : 0 < x) : 0 < a x := by
  simpa [a_zero] using a_mono (left_mem_Icc.mpr zero_le_one) hx hx0

private lemma a_le_x {x : ℝ} (hx : x ∈ Icc 0 1) : a x ≤ x := by
  dsimp [a, b]
  nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_exp hx.1)) (sub_nonneg.mpr hx.2)]

private lemma b_le_one {x y : ℝ} (hy : y ≤ 1) : b x y ≤ 1 := by
  dsimp [b]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (exp_pos x).le (sub_nonpos.mpr hy)]

private lemma b_mono_right (x : ℝ) : StrictMono (b x) := by
  intro y z hyz
  dsimp [b]
  nlinarith [mul_pos (exp_pos x) (sub_pos.mpr hyz)]

private lemma b_anti_left {x z y : ℝ} (hxz : x ≤ z) (hy : y ≤ 1) :
    b z y ≤ b x y := by
  unfold b
  exact add_le_add_right (mul_le_mul_of_nonpos_right (exp_le_exp.mpr hxz)
    (sub_nonpos.mpr hy)) 1

private lemma b_nonneg {x y : ℝ} (hx : x ∈ Icc 0 1) (hxy : x ≤ y) :
    0 ≤ b x y := (a_nonneg hx).trans ((b_mono_right x).monotone hxy)

private lemma S_nonneg (n : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ S n z :=
  sum_nonneg fun j _ => pow_nonneg hz j

private lemma S_mono (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    S n u ≤ S n v := sum_le_sum fun j _ => pow_le_pow_left₀ hu huv j

private lemma S_le (n : ℕ) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    S n z ≤ n := by
  calc
    S n z ≤ S n 1 := S_mono n hz hz'
    _ = n := by simp [S]

private lemma T_nonneg (n : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ T n z :=
  sum_nonneg fun j _ => S_nonneg j hz

private lemma T_mono (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    T n u ≤ T n v := sum_le_sum fun j _ => S_mono j hu huv

private lemma ST (n : ℕ) (z : ℝ) : (1 - z) * T n z = (n : ℝ) - S n z := by
  unfold T S
  rw [mul_sum]
  simp_rw [mul_comm (1 - z), geom_sum_mul_neg]
  simp [sum_sub_distrib]

private lemma b_geo (n : ℕ) (x y : ℝ) :
    exp x * ((1 - y) * S n (b x y)) = 1 - b x y ^ n := by
  rw [← geom_sum_mul_neg]
  change exp x * ((1 - y) * S n (b x y)) = S n (b x y) * (1 - b x y)
  rw [show 1 - b x y = exp x * (1 - y) by unfold b; ring]
  ring

private lemma b_geo_iter (n : ℕ) (x y : ℝ) :
    exp x * ((1 - y) * T n (b x y)) = (n : ℝ) - S n (b x y) := by
  rw [← ST, show 1 - b x y = exp x * (1 - y) by unfold b; ring]
  ring

private lemma H_mono (k : ℕ) : StrictMonoOn (H k) (Icc 0 1) := by
  have hm : StrictMonoOn (fun t : ℝ => exp (-t) + (k : ℝ) + t) (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
    · fun_prop
    · intro t ht
      rw [interior_Icc] at ht
      have hd := (((hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).add_const
        (k : ℝ)).add (hasDerivAt_id t)
      have hd' : HasDerivAt (fun u : ℝ => exp (-u) + (k : ℝ) + u) (1 - exp (-t)) t := by
        convert hd using 1 <;> (first | rfl | ring)
      rw [hd'.deriv]
      exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos ht.1))
  intro x hx z hz hxz
  have he := exp_lt_exp.mpr (neg_lt_neg hxz)
  have hp := pow_le_pow_left₀ (a_nonneg hx) (a_mono.monotoneOn hx hz hxz.le) k
  have ht := hm hx hz hxz
  have hn : 0 ≤ exp (-z) + (k : ℝ) + z :=
    add_nonneg (add_nonneg (exp_pos _).le (Nat.cast_nonneg _)) hz.1
  have hmul := mul_le_mul ht.le hp (pow_nonneg (a_nonneg hx) _) hn
  unfold H
  linarith

private lemma P_strict_x (k : ℕ) {y : ℝ} (hy : y ∈ Icc 0 1) (hy0 : 0 < y)
    {x z : ℝ} (hx : x ∈ Icc 0 y) (hz : z ∈ Icc 0 y) (hxz : x < z) :
    P k x y < P k z y := by
  have hm := H_mono k ⟨hx.1, hx.2.trans hy.2⟩ ⟨hz.1, hz.2.trans hy.2⟩ hxz
  have ha := a_pos hy hy0
  have ht := T_mono (k + 2) (b_nonneg ⟨hz.1, hz.2.trans hy.2⟩ hz.2)
    (b_anti_left hxz.le hy.2)
  have hw : 0 ≤ 1 - a y := sub_nonneg.mpr ((a_le_x hy).trans hy.2)
  have hny : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  unfold P
  refine (sub_lt_sub_right (mul_lt_mul_of_pos_left hm ha) _).trans_le ?_
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht hny) (by positivity)) hw) _

private lemma P_div (k : ℕ) (x y : ℝ) (hy : a y ≠ 0) :
    P k x y / a y =
      H k x - ((1 - a y) / a y) *
        ((((k + 2 : ℕ) : ℝ) - S (k + 2) (b x y)) / (exp x * ((k + 2 : ℕ) : ℝ))) := by
  have he := (exp_pos x).ne'
  have hn : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold P
  rw [← b_geo_iter]
  field_simp

private lemma P_ratio_mono_y (k : ℕ) {x y z : ℝ} (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1) (hxy : x ≤ y) (hy0 : 0 < y) (hyz : y ≤ z) :
    P k x y / a y ≤ P k x z / a z := by
  have hap := a_pos hy hy0
  have haz := a_pos hz (hy0.trans_le hyz)
  have ha := a_mono.monotoneOn hy hz hyz
  have hb := S_mono (k + 2) (b_nonneg hx hxy) ((b_mono_right x).monotone hyz)
  have hw : 0 ≤ 1 - a z := sub_nonneg.mpr ((a_le_x hz).trans hz.2)
  have ht : 0 ≤ ((k + 2 : ℕ) : ℝ) - S (k + 2) (b x z) :=
    sub_nonneg.mpr (S_le _ (b_nonneg hx (hxy.trans hyz)) (b_le_one hz.2))
  have hquot : (1 - a z) / a z ≤ (1 - a y) / a y := by
    apply (div_le_div_iff₀ haz hap).mpr
    nlinarith
  have hw' : 0 ≤ 1 - a y := sub_nonneg.mpr ((a_le_x hy).trans hy.2)
  have : 0 ≤ (1 - a y) / a y := div_nonneg hw' hap.le
  rw [P_div k x y hap.ne', P_div k x z haz.ne']
  gcongr

private lemma Q_geo (k : ℕ) (x y : ℝ) :
    exp x * ((k + 2 : ℕ) : ℝ) * Q k x y =
      exp x * ((k + 2 : ℕ) : ℝ) * (b x y ^ (k + 1) - a y * a x ^ (k + 1)) -
        (1 - b x y ^ (k + 2)) := by
  have hn : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  unfold Q
  rw [← b_geo]
  field_simp

private lemma Q_strict_y (k : ℕ) {x y z : ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hz : z ∈ Icc 0 1)
    (hxy : x ≤ y) (hyz : y < z) : Q k x y < Q k x z := by
  have hz' := hxy.trans hyz.le
  have hb := b_mono_right x hyz
  have hby := b_nonneg hx hxy
  have hax := a_nonneg hx
  have hab : a x ≤ b x y := (b_mono_right x).monotone hxy
  have hbound : a z - a y ≤ exp 1 * (z - y) := by
    apply (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le
      (f := a) (by unfold a b; fun_prop) (by unfold a b; fun_prop) _ y hy z hz hyz.le
    intro t ht
    rw [interior_Icc] at ht
    rw [(a_deriv t).deriv]
    calc
      t * exp t ≤ 1 * exp 1 :=
        mul_le_mul ht.2.le (exp_le_exp.mpr ht.2.le) (exp_pos t).le zero_le_one
      _ = _ := one_mul _
  have hea : exp 1 * a x ≤ exp x := by
    calc
      exp 1 * a x ≤ exp 1 * x := mul_le_mul_of_nonneg_left (a_le_x hx) (exp_pos _).le
      _ ≤ exp 1 * exp (x - 1) := by
        apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
        linarith [add_one_le_exp (x - 1)]
      _ = exp x := by rw [← exp_add, show 1 + (x - 1) = x by ring]
  have hpow := pow_le_pow_left₀ hax hab k
  have hpow' := pow_le_pow_left₀ hby hb.le k
  have hstep : (a z - a y) * a x ^ (k + 1) ≤
      b x z ^ (k + 1) - b x y ^ (k + 1) := by
    rw [pow_succ (a x), pow_succ (b x z), pow_succ (b x y)]
    have heq : b x z - b x y = exp x * (z - y) := by unfold b; ring
    calc
      (a z - a y) * (a x ^ k * a x) ≤ (exp 1 * (z - y)) * (a x ^ k * a x) :=
        mul_le_mul_of_nonneg_right hbound (mul_nonneg (pow_nonneg hax _) hax)
      _ = (exp 1 * a x) * ((z - y) * a x ^ k) := by ring
      _ ≤ exp x * ((z - y) * a x ^ k) :=
        mul_le_mul_of_nonneg_right hea (mul_nonneg (sub_nonneg.mpr hyz.le) (pow_nonneg hax _))
      _ = (b x z - b x y) * a x ^ k := by rw [heq]; ring
      _ ≤ (b x z - b x y) * b x y ^ k := mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hb.le)
      _ ≤ b x z ^ k * b x z - b x y ^ k * b x y := by
        nlinarith [mul_le_mul_of_nonneg_right hpow' (b_nonneg hx hz')]
  have hn : 0 < exp x * ((k + 2 : ℕ) : ℝ) := by positivity
  apply lt_of_mul_lt_mul_left _ hn.le
  rw [Q_geo, Q_geo]
  have hpow'' := pow_lt_pow_left₀ hb hby (show k + 2 ≠ 0 by omega)
  nlinarith [mul_nonneg hn.le (show
    0 ≤ (b x z ^ (k + 1) - b x y ^ (k + 1)) - (a z - a y) * a x ^ (k + 1) by linarith)]

private lemma Q_nonneg_x (k : ℕ) {x z y : ℝ} (hy : y ∈ Icc 0 1) (hy0 : 0 < y)
    (hx : x ∈ Icc 0 y) (hz : z ∈ Icc 0 y) (hxz : x ≤ z)
    (hq : 0 ≤ Q k z y) : 0 ≤ Q k x y := by
  have hxb : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hy.2⟩
  have hzb : z ∈ Icc (0 : ℝ) 1 := ⟨hz.1, hz.2.trans hy.2⟩
  have hb := b_anti_left hxz hy.2
  have hb0 := (a_pos hy hy0).trans_le (b_anti_left hz.2 hy.2)
  have hb0x := hb0.trans_le hb
  have hn : 0 < ((k + 2 : ℕ) : ℝ) := by positivity
  have hsum : S (k + 2) (b x y) * b z y ^ (k + 1) ≤
      S (k + 2) (b z y) * b x y ^ (k + 1) := by
    unfold S
    rw [sum_mul, sum_mul]
    apply sum_le_sum
    intro j hj
    have hji : j ≤ k + 1 := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    have hj' : k + 1 = j + (k + 1 - j) := by omega
    rw [show b z y ^ (k + 1) = b z y ^ j * b z y ^ (k + 1 - j) by rw [← pow_add, ← hj'],
      show b x y ^ (k + 1) = b x y ^ j * b x y ^ (k + 1 - j) by rw [← pow_add, ← hj']]
    calc
      b x y ^ j * (b z y ^ j * b z y ^ (k + 1 - j)) =
          (b x y ^ j * b z y ^ j) * b z y ^ (k + 1 - j) := by ring
      _ ≤ (b x y ^ j * b z y ^ j) * b x y ^ (k + 1 - j) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0.le hb _) (by positivity)
      _ = _ := by ring
  have ha := a_mono.monotoneOn hxb hzb hxz
  have hxp : 0 ≤ a x := a_nonneg hxb
  have hyp : 0 ≤ a y := a_nonneg hy
  have hzp : 0 ≤ a z := a_nonneg hzb
  have hbpow := pow_le_pow_left₀ hb0.le hb (k + 1)
  have hapow := pow_le_pow_left₀ hxp ha (k + 1)
  have ha' : (a y * a x ^ (k + 1)) * b z y ^ (k + 1) ≤
      (a y * a z ^ (k + 1)) * b x y ^ (k + 1) := by gcongr
  have hs' : (1 - y) * S (k + 2) (b x y) / ((k + 2 : ℕ) : ℝ) * b z y ^ (k + 1) ≤
      (1 - y) * S (k + 2) (b z y) / ((k + 2 : ℕ) : ℝ) * b x y ^ (k + 1) := by
    calc
      _ = ((1 - y) / ((k + 2 : ℕ) : ℝ)) * (S (k + 2) (b x y) * b z y ^ (k + 1)) := by ring
      _ ≤ ((1 - y) / ((k + 2 : ℕ) : ℝ)) * (S (k + 2) (b z y) * b x y ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg (sub_nonneg.mpr hy.2) hn.le)
      _ = _ := by ring
  have hcmp : Q k z y * b x y ^ (k + 1) ≤ Q k x y * b z y ^ (k + 1) := by
    unfold Q
    conv_lhs => rw [sub_mul, sub_mul]
    conv_rhs => rw [sub_mul, sub_mul]
    rw [mul_comm (b z y ^ (k + 1)) (b x y ^ (k + 1))]
    exact sub_le_sub (sub_le_sub_left ha' _) hs'
  exact nonneg_of_mul_nonneg_left
    ((mul_nonneg hq (pow_nonneg hb0x.le _)).trans hcmp) (pow_pos hb0 _)


private lemma P_geo (k : ℕ) (x y : ℝ) :
    exp x * ((k + 2 : ℕ) : ℝ) * P k x y =
      a y * a x ^ k * (1 + exp x * (k + x)) * ((k + 2 : ℕ) : ℝ) -
        ((k + 2 : ℕ) : ℝ) + exp y * ((1 - y) * S (k + 2) (b x y)) := by
  have he : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have hn : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hH : exp x * H k x = a x ^ k * (1 + exp x * (k + x)) - 1 := by
    unfold H
    linear_combination (a x ^ k - 1) * he
  calc
    exp x * ((k + 2 : ℕ) : ℝ) * P k x y =
        a y * (exp x * H k x) * ((k + 2 : ℕ) : ℝ) -
          (1 - a y) * (exp x * ((1 - y) * T (k + 2) (b x y))) := by
      unfold P
      field_simp
    _ = _ := by
      rw [hH, b_geo_iter]
      have ha : 1 - a y = exp y * (1 - y) := by unfold a b; ring
      linear_combination S (k + 2) (b x y) * ha

private lemma sol_iff (k : ℕ) {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (hxy : x < y) :
    IsSol (k + 2) (x, y) ↔ P k x y = 0 ∧ Q k x y = 0 := by
  have ha := a_pos hy (hx.1.trans_lt hxy)
  have he := exp_pos x
  have hn : 0 < ((k + 2 : ℕ) : ℝ) := by positivity
  have hx0 := hx.1
  have hf : 0 < 1 + exp x * ((k : ℝ) + x) := by positivity
  have hd := mul_pos (mul_pos he ha) hn
  have hd' := mul_pos hd hf
  have hcast : ((k + 2 : ℕ) : ℝ) - 2 + x = (k : ℝ) + x := by push_cast; ring
  simp only [IsSol, show k + 2 - 2 = k by omega,
    show k + 2 - 1 = k + 1 by omega, hcast]
  change ((a x ^ k = (exp y * (b x y ^ (k + 2) - 1) + exp x * ((k + 2 : ℕ) : ℝ)) /
    (exp x * a y * ((k + 2 : ℕ) : ℝ) * (1 + exp x * ((k : ℝ) + x)))) ∧
    (a x ^ (k + 1) = (b x y ^ (k + 2) - 1 + exp x * b x y ^ (k + 1) *
      ((k + 2 : ℕ) : ℝ)) / (exp x * a y * ((k + 2 : ℕ) : ℝ)))) ↔ (P k x y = 0 ∧ Q k x y = 0)
  rw [eq_div_iff hd'.ne', eq_div_iff hd.ne']
  have hP : exp x * (exp x * ((k + 2 : ℕ) : ℝ) * P k x y) =
      a x ^ k * (exp x * a y * ((k + 2 : ℕ) : ℝ) * (1 + exp x * ((k : ℝ) + x))) -
        (exp y * (b x y ^ (k + 2) - 1) + exp x * ((k + 2 : ℕ) : ℝ)) := by
    rw [P_geo]
    linear_combination exp y * b_geo (k + 2) x y
  have hQ : exp x * ((k + 2 : ℕ) : ℝ) * Q k x y =
      b x y ^ (k + 2) - 1 + exp x * b x y ^ (k + 1) * ((k + 2 : ℕ) : ℝ) -
        a x ^ (k + 1) * (exp x * a y * ((k + 2 : ℕ) : ℝ)) := by rw [Q_geo]; ring
  conv_lhs =>
    congr
    · rw [← sub_eq_zero, ← hP]
    · rw [eq_comm, ← sub_eq_zero, ← hQ]
  simp only [mul_eq_zero, he.ne', hn.ne', false_or]

private lemma diagonal (k : ℕ) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ P k d d = 0 ∧ Q k d d < 0 := by
  let F := fun d : ℝ => a d ^ (k + 2) + exp d * ((k + 2 : ℕ) : ℝ) * a d ^ (k + 1) - 1
  have hc : Continuous F := by unfold F a b; fun_prop
  have hn : 0 < ((k + 2 : ℕ) : ℝ) := by positivity
  have h0 : F 0 = -1 := by simp [F, a_zero]
  have h1 : 0 < F 1 := by simpa [F, a_one] using mul_pos (exp_pos 1) hn
  have hm : (0 : ℝ) ∈ Icc (F 0) (F 1) := ⟨by rw [h0]; norm_num, h1.le⟩
  obtain ⟨d, hd, hf⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hm
  have hd0 : 0 < d := lt_of_le_of_ne hd.1 (by intro h; rw [← h, h0] at hf; norm_num at hf)
  have hd1 : d < 1 := lt_of_le_of_ne hd.2 (by intro h; rw [h] at hf; exact h1.ne' hf)
  have ha := a_pos hd hd0
  have he := exp_pos d
  have hfun : a d ^ (k + 2) + exp d * ((k + 2 : ℕ) : ℝ) * a d ^ (k + 1) = 1 := by
    dsimp [F] at hf
    linarith
  have hdiag : 1 + exp d * ((k : ℝ) + d) = a d + exp d * ((k : ℝ) + 1) := by
    unfold a b
    ring
  refine ⟨d, hd0, hd1, ?_, ?_⟩
  · have hp : exp d * ((k + 2 : ℕ) : ℝ) * P k d d = 0 := by
      rw [P_geo, b_geo, hdiag]
      change a d * a d ^ k * (a d + exp d * ((k : ℝ) + 1)) * ((k + 2 : ℕ) : ℝ) -
        ((k + 2 : ℕ) : ℝ) + (1 - a d ^ (k + 2)) = 0
      push_cast
      push_cast at hfun
      simp only [pow_succ _ (k + 1), pow_succ _ k] at hfun ⊢
      linear_combination ((k : ℝ) + 1) * hfun
    exact (mul_eq_zero.mp hp).resolve_left (mul_pos he hn).ne'
  · have hq : exp d * ((k + 2 : ℕ) : ℝ) * Q k d d =
        -(exp d * ((k + 2 : ℕ) : ℝ) * a d ^ (k + 2)) := by
      rw [Q_geo]
      change exp d * ((k + 2 : ℕ) : ℝ) * (a d ^ (k + 1) - a d * a d ^ (k + 1)) -
        (1 - a d ^ (k + 2)) = _
      simp only [pow_succ _ (k + 1)] at hfun ⊢
      linear_combination hfun
    apply lt_of_mul_lt_mul_left _ (mul_pos he hn).le
    rw [hq, mul_zero]
    exact neg_neg_of_pos (mul_pos (mul_pos he hn) (pow_pos ha _))

private lemma P_continuous (k : ℕ) : Continuous (fun p : ℝ × ℝ => P k p.1 p.2) := by
  unfold P H T S a b
  fun_prop

private lemma Q_continuous (k : ℕ) : Continuous (fun p : ℝ × ℝ => Q k p.1 p.2) := by
  unfold Q S a b
  fun_prop

private lemma P_at_zero (k : ℕ) {y : ℝ} (hy : y ∈ Icc 0 1) : P k 0 y ≤ 0 := by
  have hH : H k 0 ≤ 0 := by cases k <;> simp [H, a_zero]
  have h1 : 0 ≤ a y := a_nonneg hy
  have h2 : 0 ≤ 1 - a y := sub_nonneg.mpr ((a_le_x hy).trans hy.2)
  have h3 : 0 ≤ 1 - y := sub_nonneg.mpr hy.2
  have h4 := T_nonneg (k + 2) (b_nonneg (left_mem_Icc.mpr zero_le_one) hy.1)
  unfold P
  exact sub_nonpos.mpr
    ((mul_nonpos_of_nonneg_of_nonpos h1 hH).trans (by positivity))

private lemma exists_pair (k : ℕ) {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1)
    (hp : P k d d = 0) (hq : Q k d d < 0) :
    ∃ p : ℝ × ℝ, p.1 ∈ Icc 0 d ∧ p.2 ∈ Icc d 1 ∧ d < p.2 ∧
      P k p.1 p.2 = 0 ∧ Q k p.1 p.2 = 0 := by
  have hd : d ∈ Icc (0 : ℝ) 1 := ⟨hd0.le, hd1.le⟩
  -- The first-equation roots project bijectively from a compact set to the y interval.
  let K : Set (ℝ × ℝ) := (Icc 0 d ×ˢ Icc d 1) ∩ {p | P k p.1 p.2 = 0}
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq (P_continuous k) continuous_const)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let proj : K → Icc d 1 := fun p => ⟨p.val.2, p.property.1.2⟩
  have hproj : Function.Bijective proj := by
    constructor
    · intro p q he
      have hy' : p.val.2 = q.val.2 := congrArg Subtype.val he
      have hi := p.property
      have hj := q.property
      have hy : p.val.2 ∈ Icc (0 : ℝ) 1 := ⟨hd0.le.trans hi.1.2.1, hi.1.2.2⟩
      have hpx : p.val.1 ∈ Icc 0 p.val.2 := ⟨hi.1.1.1, hi.1.1.2.trans hi.1.2.1⟩
      have hqx : q.val.1 ∈ Icc 0 p.val.2 :=
        ⟨hj.1.1.1, hj.1.1.2.trans hi.1.2.1⟩
      have hqp : P k q.val.1 p.val.2 = 0 := hy'.symm ▸ hj.2
      have hpxq := (show StrictMonoOn (fun x => P k x p.val.2) (Icc 0 p.val.2) from
        fun _ hx _ hz hlt => P_strict_x k hy (hd0.trans_le hi.1.2.1) hx hz hlt).injOn
          hpx hqx (hi.2.trans hqp.symm)
      exact Subtype.ext (Prod.ext hpxq hy')
    · intro y
      have hy0 := hd0.trans_le y.property.1
      have hy : y.val ∈ Icc (0 : ℝ) 1 := ⟨hy0.le, y.property.2⟩
      have htop : 0 ≤ P k d y := by
        have h := P_ratio_mono_y k hd hd hy le_rfl hd0 y.property.1
        rw [hp, zero_div] at h
        simpa only [zero_mul] using (le_div_iff₀ (a_pos hy hy0)).mp h
      have hc : Continuous (fun x : ℝ => P k x y) :=
        (P_continuous k).comp (continuous_id.prodMk continuous_const)
      obtain ⟨x, hx, he⟩ := intermediate_value_Icc hd0.le hc.continuousOn
        (show (0 : ℝ) ∈ Icc (P k 0 y) (P k d y) from ⟨P_at_zero k hy, htop⟩)
      exact ⟨⟨(x, y), ⟨⟨hx, y.property⟩, he⟩⟩, Subtype.ext rfl⟩
  have hcproj : Continuous proj := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  let e : K ≃ₜ Icc d 1 := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective proj hproj) hcproj
  have he (p : K) : (e p).val = p.val.2 := rfl
  let s : ℝ → ℝ := fun y => if hy : y ∈ Icc d 1 then
    Q k (e.symm ⟨y, hy⟩).val.1 (e.symm ⟨y, hy⟩).val.2 else 0
  have hsc : ContinuousOn s (Icc d 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hs : (Icc d 1).domRestrict s =
        (fun p : ℝ × ℝ => Q k p.1 p.2) ∘ Subtype.val ∘ e.symm := by
      funext y
      change (if hy : (y : ℝ) ∈ Icc d 1 then
        Q k (e.symm ⟨y, hy⟩).val.1 (e.symm ⟨y, hy⟩).val.2 else 0) = _
      rw [dif_pos y.property]
      rfl
    rw [hs]
    exact (Q_continuous k).comp (continuous_subtype_val.comp e.symm.continuous)
  let pd : K := ⟨(d, d), ⟨⟨⟨hd0.le, le_rfl⟩, ⟨le_rfl, hd1.le⟩⟩, hp⟩⟩
  have hsd : s d < 0 := by
    have hd' : d ∈ Icc d 1 := ⟨le_rfl, hd1.le⟩
    have hed : (⟨d, hd'⟩ : Icc d 1) = e pd := Subtype.ext rfl
    simp only [s, dif_pos hd', hed, e.symm_apply_apply]
    exact hq
  have hs1 : 0 ≤ s 1 := by
    have h1 : (1 : ℝ) ∈ Icc d 1 := ⟨hd1.le, le_rfl⟩
    let p := e.symm ⟨1, h1⟩
    have hy : p.val.2 = 1 := by rw [← he, e.apply_symm_apply]
    have hx := p.property.1.1
    have hx' : p.val.1 ∈ Icc (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hd1.le⟩
    have ha := a_nonneg hx'
    have ha1 := (a_le_x hx').trans hx'.2
    have hpow := pow_le_pow_left₀ ha ha1 (k + 1)
    simp only [one_pow] at hpow
    change 0 ≤ if h : (1 : ℝ) ∈ Icc d 1 then Q k (e.symm ⟨1, h⟩).val.1 (e.symm ⟨1, h⟩).val.2 else 0
    rw [dif_pos h1]
    change 0 ≤ Q k p.val.1 p.val.2
    rw [hy]
    simpa [Q, a_one, b] using sub_nonneg.mpr hpow
  obtain ⟨y, hy, hs⟩ := intermediate_value_Icc hd1.le hsc
    (show (0 : ℝ) ∈ Icc (s d) (s 1) from ⟨hsd.le, hs1⟩)
  have hdy : d < y := lt_of_le_of_ne hy.1 (by intro h; rw [← h] at hs; exact hsd.ne hs)
  let p := e.symm ⟨y, hy⟩
  have hy' : p.val.2 = y := by rw [← he, e.apply_symm_apply]
  exact ⟨p.val, p.property.1.1, p.property.1.2, by rw [hy']; exact hdy, p.property.2, by
    simpa only [s, dif_pos hy] using hs⟩

private lemma eq_of_roots (k : ℕ) {p q : ℝ × ℝ}
    (hp₁ : p.1 ∈ Icc 0 1) (hp₂ : p.2 ∈ Icc 0 1) (hpxy : p.1 < p.2)
    (hq₁ : q.1 ∈ Icc 0 1) (hq₂ : q.2 ∈ Icc 0 1) (hqxy : q.1 < q.2)
    (hp : P k p.1 p.2 = 0 ∧ Q k p.1 p.2 = 0)
    (hq : P k q.1 q.2 = 0 ∧ Q k q.1 q.2 = 0) : p = q := by
  have hp0 := hp₁.1.trans_lt hpxy
  have no_lt {r s : ℝ × ℝ}
      (hr₁ : r.1 ∈ Icc 0 1) (hr₂ : r.2 ∈ Icc 0 1) (hrxy : r.1 < r.2)
      (hs₁ : s.1 ∈ Icc 0 1) (hs₂ : s.2 ∈ Icc 0 1) (hsxy : s.1 < s.2)
      (hr : P k r.1 r.2 = 0 ∧ Q k r.1 r.2 = 0)
      (hs : P k s.1 s.2 = 0 ∧ Q k s.1 s.2 = 0) (hy : r.2 < s.2) : False := by
    have hr0 := hr₁.1.trans_lt hrxy
    have hs0 := hs₁.1.trans_lt hsxy
    have hx : s.1 ≤ r.1 := by
      by_contra! h
      have hm := P_ratio_mono_y k hr₁ hr₂ hs₂ hrxy.le hr0 hy.le
      rw [hr.1, zero_div] at hm
      have hpos := show 0 ≤ P k r.1 s.2 by
        simpa only [zero_mul] using (le_div_iff₀ (a_pos hs₂ hs0)).mp hm
      have hlt := P_strict_x k hs₂ hs0 ⟨hr₁.1, hrxy.le.trans hy.le⟩ ⟨hs₁.1, hsxy.le⟩ h
      linarith [hs.1]
    have hnonneg := Q_nonneg_x k hr₂ hr0 ⟨hs₁.1, hx.trans hrxy.le⟩ ⟨hr₁.1, hrxy.le⟩ hx
      (le_of_eq hr.2.symm)
    have hlt := Q_strict_y k hs₁ hr₂ hs₂ (hx.trans hrxy.le) hy
    linarith [hs.2]
  have he : p.2 = q.2 := le_antisymm
    (le_of_not_gt (no_lt hq₁ hq₂ hqxy hp₁ hp₂ hpxy hq hp))
    (le_of_not_gt (no_lt hp₁ hp₂ hpxy hq₁ hq₂ hqxy hp hq))
  refine Prod.ext ?_ he
  have hq' : P k q.1 p.2 = 0 := he.symm ▸ hq.1
  exact (show StrictMonoOn (fun x => P k x p.2) (Icc 0 p.2) from
    fun _ hx _ hz hlt => P_strict_x k hp₂ hp0 hx hz hlt).injOn
    ⟨hp₁.1, hpxy.le⟩ ⟨hq₁.1, by rw [he]; exact hqxy.le⟩ (hp.1.trans hq'.symm)

end ShowcaseShowdown

open ShowcaseShowdown in
theorem OMA.solution : type_of% @OMA.S_mo_396478.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨d, hd0, hd1, hdP, hdQ⟩ := diagonal k
  obtain ⟨p, hp, hpy, hdy, hP, hQ⟩ := exists_pair k hd0 hd1 hdP hdQ
  have hp₁ : p.1 ∈ Icc (0 : ℝ) 1 := ⟨hp.1, hp.2.trans hd1.le⟩
  have hp₂ : p.2 ∈ Icc (0 : ℝ) 1 := ⟨(hd0.trans hdy).le, hpy.2⟩
  have hpxy := hp.2.trans_lt hdy
  refine ⟨p, ⟨hp₁, hp₂, hpxy, (sol_iff k hp₁ hp₂ hpxy).mpr ⟨hP, hQ⟩⟩, ?_⟩
  rintro q ⟨hq₁, hq₂, hqxy, hqs⟩
  exact eq_of_roots k hq₁ hq₂ hqxy hp₁ hp₂ hpxy
    ((sol_iff k hq₁ hq₂ hqxy).mp hqs) ⟨hP, hQ⟩
