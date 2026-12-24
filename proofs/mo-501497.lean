import OMAStatements.S_mo_501497

/-!
Retain the ratio contraction of #9689. Compare a long path directly to the
last m updates started at 1. This yields a common center for each Cauchy tail.
The contracting error comes from the initial value and the remaining error
from the trapped comparison path at the start of the final m steps.
-/
open OMA.S_mo_501497 Filter
open scoped Topology

namespace TerminalLimit
noncomputable section

def f (a x : ℝ) := a * x + 1 / x
def A (c : ℝ) (m : ℕ) := c / Real.sqrt ((m : ℝ) + 1)
def U (a : ℝ) := 1 / (1 - a)
def near (e x y : ℝ) : Prop := x ≤ (1 + e) * y ∧ y ≤ (1 + e) * x

lemma apos {c : ℝ} (hc : 0 < c) (m : ℕ) : 0 < A c m := by
  unfold A
  positivity

lemma antiA {c : ℝ} (hc : 0 < c) {m n : ℕ} (hle : m ≤ n) : A c n ≤ A c m := by
  apply div_le_div_of_nonneg_left hc.le (by positivity)
  exact Real.sqrt_le_sqrt (by gcongr)

lemma fpos {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : 0 < f a x := by
  unfold f
  positivity

lemma monoU {a b : ℝ} (hab : a ≤ b) (hb : b < 1) : U a ≤ U b := by
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

lemma oneU {a : ℝ} (ha : 0 ≤ a) (hb : a < 1) : 1 ≤ U a := by
  simpa [U] using monoU ha hb

lemma trap {a y : ℝ} (ha : 0 ≤ a) (hb : a < 1) (hy : 1 ≤ y) (hy' : y ≤ U a) :
    1 ≤ f a y ∧ f a y ≤ U a := by
  have yp : 0 < y := by linarith
  have ap : 0 < 1 - a := by linarith
  have up := (le_div_iff₀ ap).mp hy'
  have one : 1 / y ≤ 1 := (div_le_iff₀ yp).mpr (by linarith)
  have low : 1 - a ≤ 1 / y := (le_div_iff₀ yp).mpr (by nlinarith)
  constructor
  · unfold f
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hy)]
  · apply (le_div_iff₀ ap).mpr
    unfold f
    nlinarith [mul_le_mul_of_nonneg_left up ha, mul_le_mul_of_nonneg_right one ap.le]

private lemma mix {w p q e b : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) (he : 0 ≤ e)
    (hb : b ≤ w) (hb' : b ≤ 1 - w) (hp : p ≤ 1 + e) (hq : q ≤ 1 + e) (h : p ≤ 1 ∨ q ≤ 1) :
    w * p + (1 - w) * q ≤ 1 + (1 - b) * e := by
  rcases h with h|h
  · nlinarith [mul_le_mul_of_nonneg_left h hw,
      mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hw'), mul_nonneg (sub_nonneg.mpr hb) he]
  · nlinarith [mul_le_mul_of_nonneg_left hp hw,
      mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hw'), mul_nonneg (sub_nonneg.mpr hb') he]

lemma contract {a x y e b : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (he : 0 ≤ e)
    (h : near e x y) (hl : b ≤ a * y^2 / (1 + a * y^2)) (hr : b ≤ 1 - a * y^2 / (1 + a * y^2)) :
    near ((1 - b) * e) (f a x) (f a y) := by
  set w := a * y^2 / (1 + a * y^2) with hw
  have den : 0 < 1 + a * y^2 := by positivity
  have wp : 0 ≤ w := by dsimp [w]; positivity
  have wle : w ≤ 1 := (div_le_iff₀ den).mpr (by linarith)
  have hp := (div_le_iff₀ hy).mpr h.1
  have hq := (div_le_iff₀ hx).mpr h.2
  have o : x / y ≤ 1 ∨ y / x ≤ 1 := by
    rw [div_le_one hy, div_le_one hx]
    exact le_total _ _
  have left := mix wp wle he hl hr hp hq o
  have right := mix wp wle he hl hr hq hp o.symm
  have fx := fpos ha hx
  have fy := fpos ha hy
  have eq : f a x / f a y = w * (x / y) + (1 - w) * (y / x) := by
    dsimp [f, w]; field_simp; ring
  have jensen : f a y / f a x ≤ w * (y / x) + (1 - w) * (x / y) := by
    apply (div_le_iff₀ fx).mpr
    dsimp [f, w]
    field_simp
    nlinarith [mul_nonneg ha.le (sq_nonneg (x^2 - y^2))]
  exact ⟨(div_le_iff₀ fy).mp (eq.trans_le left),
    (div_le_iff₀ fx).mp (jensen.trans right)⟩

lemma nonexpand {a x y e : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) (he : 0 ≤ e)
    (h : near e x y) : near e (f a x) (f a y) := by
  have D : 0 < 1 + a * y^2 := by positivity
  have upper : a * y^2 / (1 + a * y^2) ≤ 1 := (div_le_iff₀ D).mpr (by linarith)
  simpa using contract ha hx hy he h (b := 0) (by positivity) (by linarith)

lemma weight_bounds {a y : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 4) (hy : 1 ≤ y) (hy' : y ≤ U a) :
    a / 2 ≤ a * y^2 / (1 + a * y^2) ∧ a / 2 ≤ 1 - a * y^2 / (1 + a * y^2) := by
  have yp : 0 < y := by linarith
  have yp2 : 1 ≤ y^2 := by nlinarith [sq_nonneg (y - 1)]
  have ht : U a ≤ 2 := (div_le_iff₀ (by linarith : 0 < 1 - a)).mpr (by linarith)
  have y2 : y^2 ≤ 4 := by nlinarith [hy'.trans ht]
  have ay : a * y^2 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left y2 ha.le]
  have den : 0 < 1 + a * y^2 := by positivity
  constructor
  · apply (le_div_iff₀ den).mpr
    nlinarith [mul_le_mul_of_nonneg_left ay ha.le, mul_le_mul_of_nonneg_left yp2 ha.le]
  · have h : a * y^2 / (1 + a * y^2) ≤ 1 / 2 := (div_le_iff₀ den).mpr (by linarith)
    linarith

lemma finish_pos {c : ℝ} (hc : 0 < c) (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < finish c n x := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih => exact ih (fpos (apos hc _) hx)

lemma stable {c e : ℝ} (hc : 0 < c) (he : 0 ≤ e) (n : ℕ) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (h : near e x y) : near e (finish c n x) (finish c n y) := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih =>
    have ha : 0 < A c n := apos hc _
    exact ih (fpos ha hx) (fpos ha hy) (nonexpand ha hx hy he h)

lemma near_log {x y e : ℝ} (hx : 0 < x) (hy : 0 < y) (h : near e x y) :
    dist (Real.log x) (Real.log y) ≤ e := by
  have hp := (div_le_iff₀ hy).mpr h.1
  have hq := (div_le_iff₀ hx).mpr h.2
  have a := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have b := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at a
  rw [Real.log_div hy.ne' hx.ne'] at b
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

-- After k contracting updates, compare the last m steps with those starting at 1.
lemma decay {c r : ℝ} (hc : 0 < c) (m k : ℕ) (ha : A c m ≤ 1 / 4)
    (hr' : r ≤ A c (m + k) / 2)
    {x y e : ℝ} (hx : 0 < x) (hy : 1 ≤ y) (hy' : y ≤ U (A c (m + k)))
    (he : 0 ≤ e) (h : near e x y) :
    dist (Real.log (finish c (m + k) x)) (Real.log (finish c m 1)) ≤
      (1 - r)^k * e + 2 * A c m := by
  induction k generalizing x y e with
  | zero =>
    have p := apos hc m
    have yp : 0 < y := by linarith
    have bound : U (A c m) ≤ 1 + 2 * A c m := by
      apply (div_le_iff₀ (by linarith : 0 < 1 - A c m)).mpr
      nlinarith
    have start : near (2 * A c m) y 1 := by
      constructor
      · simpa using hy'.trans bound
      · nlinarith
    simp only [Nat.add_zero, pow_zero, one_mul]
    exact (dist_triangle _ (Real.log (finish c m y)) _).trans (add_le_add
      (near_log (finish_pos hc m hx) (finish_pos hc m yp) (stable hc he m hx yp h))
      (near_log (finish_pos hc m yp) (finish_pos hc m zero_lt_one)
        (stable hc (by positivity) m yp zero_lt_one start)))
  | succ k ih =>
    let a := A c (m + k)
    have p : 0 < a := apos hc _
    have le : a ≤ 1 / 4 := (antiA hc (Nat.le_add_right m k)).trans ha
    have step : A c (m + (k + 1)) ≤ a := antiA hc (Nat.le_succ _)
    have ra : r ≤ a / 2 := by linarith
    have yU : y ≤ U a := hy'.trans (monoU step (by linarith))
    have hz := trap p.le (by linarith) hy yU
    have w := weight_bounds p le hy yU
    have next := contract p hx (by linarith : 0 < y) he h (ra.trans w.1) (ra.trans w.2)
    rw [pow_succ, mul_assoc]
    exact ih ra (fpos p hx) hz.1 hz.2 (mul_nonneg (by linarith) he) next

lemma geometric (k : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1 - r)^k ≤ 1 / (1 + k * r) := by
  apply (le_div_iff₀ (by positivity : 0 < 1 + (k:ℝ) * r)).mpr
  have hb := one_add_mul_le_pow (by linarith : -2 ≤ r) k
  calc (1 - r)^k * (1 + k * r) ≤ (1 - r)^k * (1 + r)^k :=
         mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith) k)
       _ = ((1 - r) * (1 + r))^k := (mul_pow _ _ _).symm
       _ ≤ 1 := pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg r])

def root4 (n : ℕ) : ℝ := Real.sqrt (Real.sqrt (n + 1:ℕ))

lemma root_infty : Tendsto root4 atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))

lemma coef_zero (c : ℝ) : Tendsto (A c) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
    (tendsto_atTop_mono (fun (_ : ℕ) => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop))

lemma rate_bound (c d : ℝ) (hc : 0 < c) (hd : 0 < d) {m k : ℕ}
    (h : m + 1 ≤ 2 * k) :
    (d * root4 (m + k)) / (1 + (k:ℝ) * (A c (m + k) / 2)) ≤
      (6 * d / c) / root4 (m + k) := by
  let N : ℝ := (↑(m + k : ℕ) : ℝ) + 1
  let s := Real.sqrt N
  let t := Real.sqrt s
  have hN : 0 < N := by dsimp [N]; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr hN
  have ht : 0 < t := Real.sqrt_pos.mpr hs
  have hs2 : s^2=N := Real.sq_sqrt hN.le
  have ht2 : t^2=s := Real.sq_sqrt hs.le
  have hk : N ≤ 3 * (k:ℝ) := by
    dsimp [N]; push_cast; exact_mod_cast (by omega : m + k + 1 ≤ 3 * k)
  have hroot : root4 (m + k) = t := by simp only [root4, t, s, N, Nat.cast_add, Nat.cast_one]
  rw [hroot]
  change d * t / (1 + (k:ℝ) * (c / s / 2)) ≤ (6 * d / c) / t
  have den : 0 < 1 + (k:ℝ) * (c / s / 2) := by positivity
  apply (div_le_div_iff₀ den ht).mpr
  field_simp
  rw [ht2]
  have key : s * c * s = c * N := by rw [← hs2]; ring
  nlinarith only [key, mul_le_mul_of_nonneg_left hk hc.le, hs]


lemma converges {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∃ u, Tendsto (fun n => finish c n (d * root4 n)) atTop (𝓝 u) := by
  let v := fun n => Real.log (finish c n (d * root4 n))
  have cv : CauchySeq v := by
    refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
    obtain ⟨m, hm⟩ := ((coef_zero c).eventually_lt_const
      (show (0:ℝ) < min (1 / 4) (ε / 8) by positivity)).exists
    obtain ⟨hsmall, herr⟩ := lt_min_iff.mp hm
    have tail : ∀ᶠ n in atTop, dist (v n) (Real.log (finish c m 1)) < ε / 2 := by
      have rate : Tendsto (fun n => (6 * d / c) / root4 n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop root_infty
      filter_upwards [(root_infty.const_mul_atTop hd).eventually_ge_atTop 1,
        eventually_ge_atTop (3 * m + 3), rate.eventually_lt_const (by positivity : 0 < ε / 4)]
        with n hbig hn hr
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : m ≤ n)
      let a := A c (m + k)
      have ha : 0 < a := apos hc _
      have hu : a ≤ 1 / 4 := (antiA hc (Nat.le_add_right m k)).trans hsmall.le
      let x := d * root4 (m + k)
      have hx : 1 ≤ x := hbig
      have H : near x x 1 := by constructor <;> nlinarith [sq_nonneg x]
      refine (decay hc m k hsmall.le (r := a / 2) le_rfl
        (by linarith : 0 < x) le_rfl (oneU ha.le (by linarith)) (by linarith) H).trans_lt ?_
      have hb : (1 - a / 2)^k * x ≤ (6 * d / c) / root4 (m + k) := by
        refine (mul_le_mul_of_nonneg_right (geometric k (r := a / 2) (by positivity)
          (by linarith)) (show 0 ≤ x by linarith)).trans ?_
        simpa only [a, x, one_div, div_eq_inv_mul, mul_one] using rate_bound c d hc hd
          (m := m) (k := k) (by omega)
      linarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 tail
    refine ⟨N, fun i hi j hj => ?_⟩
    exact (dist_triangle_right _ _ (Real.log (finish c m 1))).trans_lt
      (by linarith [hN i hi, hN j hj])
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete cv
  refine ⟨Real.exp u, ?_⟩
  have hp (n : ℕ) : 0 < finish c n (d * root4 n) := finish_pos hc _ (by unfold root4; positivity)
  simpa only [v, Function.comp_def, Real.exp_log (hp _)] using (Real.continuous_exp.tendsto u).comp hu

private lemma lower {c : ℝ} (hc : 0 < c) (n : ℕ) (x : ℝ) (hx : 0 < x) :
    2 * Real.sqrt c ≤ finish c (n + 1) x := by
  induction n generalizing x with
  | zero =>
    change 2 * Real.sqrt c ≤ f (A c 0) x
    simp only [f, A, Nat.cast_zero, zero_add, Real.sqrt_one, div_one]
    have eq : (Real.sqrt c * x)^2 = c * x^2 := by rw [mul_pow, Real.sq_sqrt hc.le]
    apply (le_of_mul_le_mul_right (a := x) _ hx)
    field_simp
    nlinarith [sq_nonneg (Real.sqrt c * x - 1)]
  | succ n ih => exact ih _ (fpos (apos hc _) hx)

theorem result (R L : ℝ) (hR : 0 < R) (hL : 0 < L) :
    ∃ u : ℝ, 2 * Real.sqrt (R / L) ≤ u ∧ Tendsto (terminal R L) atTop (𝓝 u) := by
  let c := R / L
  let d := Real.sqrt (L / R) / 2
  have hc : 0 < c := div_pos hR hL
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨u, H⟩ := converges hc hd
  have shifted (n : ℕ) : terminal R L (n + 1) = finish c n (d * root4 n) := by
    simp only [terminal, Nat.add_sub_cancel, root4, c, d]
  have hu : Tendsto (terminal R L) atTop (𝓝 u) := (tendsto_add_atTop_iff_nat 1).mp (by
    simpa only [shifted] using H)
  refine ⟨u, ge_of_tendsto H ?_, hu⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  exact lower hc _ _ (by unfold root4; positivity)

end
end TerminalLimit

theorem OMA.solution : type_of% @OMA.S_mo_501497.main := TerminalLimit.result
