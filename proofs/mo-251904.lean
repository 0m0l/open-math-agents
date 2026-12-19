import OMAStatements.S_mo_251904

open Set MeasureTheory intervalIntegral Filter
open OMA.S_mo_251904
namespace OMA251904

lemma prim_deriv {g : ℝ → ℝ} (hg : Continuous g) (a x : ℝ) :
    HasDerivAt (fun y => ∫ t in a..y, g t) (g x) x :=
  integral_hasDerivAt_right (hg.intervalIntegrable a x) hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt

noncomputable def P (r b v : ℝ) := (b + Real.sqrt (b^2 + (r*v)^2))/2
noncomputable def pot (r b v : ℝ) := 1 - P r b v / max 1 v

lemma root_pos (r v : ℝ) {b : ℝ} (hb : 0 < b) :
    0 < Real.sqrt (b^2 + (r*v)^2) := Real.sqrt_pos.2 (by positivity)
lemma root_ge (r v : ℝ) {b : ℝ} (hb : 0 < b) :
    b ≤ Real.sqrt (b^2 + (r*v)^2) := by
  have h := Real.sq_sqrt (show 0 ≤ b^2 + (r*v)^2 by positivity)
  nlinarith [Real.sqrt_nonneg (b^2 + (r*v)^2), sq_nonneg (r*v)]
lemma P_pos (r v : ℝ) {b : ℝ} (hb : 0 < b) : 0 < P r b v := by
  unfold P
  positivity
lemma P_quad (r b v : ℝ) : 4 * P r b v * (P r b v - b) = (r*v)^2 := by
  have h := Real.sq_sqrt (show 0 ≤ b^2 + (r*v)^2 by positivity)
  unfold P
  nlinarith
lemma pot_cont (r b : ℝ) : Continuous (pot r b) := by
  unfold pot P
  fun_prop (disch := exact fun v => (zero_lt_one.trans_le (le_max_left 1 v)).ne')
lemma pot_factor (r v b : ℝ) (hb : 0 < b) (hv : 1 ≤ v) :
    ∃ d > 0, pot r b v * d = (1-r^2/4)*v - b := by
  have hvp : 0 < v := zero_lt_one.trans_le hv
  have hP : b ≤ P r b v := by unfold P; linarith [root_ge r v hb]
  refine ⟨v+P r b v-b, by linarith, ?_⟩
  rw [pot, max_eq_right hv]
  field_simp [hvp.ne']
  linear_combination -P_quad r b v

lemma gap (r b v a c : ℝ) (hb : 0 < b) (hv : 1 ≤ v) :
    a^2+c^2+r*(a*c) - (b*(a^2/v) + pot r b v*(a^2+c^2)) =
      P r b v / v * (c + r*v/(2*P r b v)*a)^2 := by
  have hp := P_pos r v hb
  have h := P_quad r b v
  rw [pot, max_eq_right hv]
  field_simp [hp.ne', (zero_lt_one.trans_le hv).ne']
  linear_combination a^2 * h

lemma share_bounds (r z : ℝ) {b : ℝ} (hb : 0 < b) :
    1/2 ≤ share r b z ∧ share r b z ≤ 1 := by
  unfold share
  have hp := root_pos r (Real.exp z) hb
  have hl := div_nonneg hb.le hp.le
  have hu := (div_le_one hp).2 (root_ge r (Real.exp z) hb)
  constructor <;> linarith

lemma share_cont (r : ℝ) {b : ℝ} (hb : 0 < b) : Continuous (share r b) := by
  unfold share
  fun_prop (disch := exact fun z => (root_pos r (Real.exp z) hb).ne')

lemma share_diff (r : ℝ) {b : ℝ} (hb : 0 < b) {a c : ℝ} (hac : a ≤ c) :
    (c-a)/2 ≤ (∫ t in 0..c, share r b t) - ∫ t in 0..a, share r b t := by
  have hi := (share_cont r hb).intervalIntegrable (μ := volume)
  have hh := integral_mono_on hac (intervalIntegrable_const (c := (1/2 : ℝ))) (hi a c)
    (fun x _ => (share_bounds r x hb).1)
  rw [intervalIntegral.integral_const] at hh
  have he := integral_add_adjacent_intervals (hi 0 a) (hi a c)
  simp only [smul_eq_mul] at hh
  linarith

noncomputable def shareIso (r : ℝ) {b : ℝ} (hb : 0 < b) : ℝ ≃o ℝ := by
  let S := fun x : ℝ => ∫ t in 0..x, share r b t
  have hm : StrictMono S := fun a c hac => by
    have h := share_diff r hb hac.le
    change (c-a)/2 ≤ S c - S a at h
    linarith
  have hzero : S 0 = 0 := integral_same
  have hcont : Continuous S := continuous_iff_continuousAt.2 fun z => (prim_deriv (share_cont r hb) 0 z).continuousAt
  have hs : Function.Surjective S := by
    intro y
    let d := 2 * |y|
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have h₁ := share_diff r hb (neg_nonpos.2 hd)
    have h₂ := share_diff r hb hd
    change (0 - -d)/2 ≤ S 0 - S (-d) at h₁
    change (d - 0)/2 ≤ S d - S 0 at h₂
    rw [hzero] at h₁ h₂
    have hy : y ∈ Icc (S (-d)) (S d) := ⟨by dsimp [d] at h₁; linarith [neg_abs_le y], by dsimp [d] at h₂; linarith [le_abs_self y]⟩
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -d ≤ d by linarith) hcont.continuousOn hy
    exact ⟨x, hx⟩
  exact hm.orderIsoOfSurjective S hs

lemma shift_share (r k Z t : ℝ) (hk : 0 < k) :
    share r (k * Real.exp Z) t = share r k (t-Z) := by
  unfold share
  rw [Real.exp_sub]
  have h : (k * Real.exp Z)^2 + (r * Real.exp t)^2 =
      Real.exp Z ^ 2 * (k^2 + (r * (Real.exp t / Real.exp Z))^2) := by
    field_simp [Real.exp_ne_zero]
  rw [h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos Z).le]
  have hn := (root_pos r (Real.exp t / Real.exp Z) hk).ne'
  field_simp [Real.exp_ne_zero, hn]

lemma choose_b (r k u : ℝ) (hk : 0 < k) (hu : 0 < u) :
    ∃ b > k, ∫ z in 0..Real.log (b/k), share r b z = u := by
  let E := shareIso r hk
  let w := E.symm (-u)
  have hw : (∫ t in 0..w, share r k t) = -u := E.apply_symm_apply _
  have he0 : E 0 = 0 := integral_same
  have hwlt : w < 0 := E.lt_iff_lt.mp (by rw [he0]; change (∫ t in 0..w, share r k t) < 0; linarith)
  refine ⟨k * Real.exp (-w), lt_mul_of_one_lt_right hk (Real.one_lt_exp_iff.2 (by linarith)), ?_⟩
  have hlog : Real.log (k * Real.exp (-w) / k) = -w := by
    rw [mul_div_cancel_left₀ _ hk.ne', Real.log_exp]
  rw [hlog]
  calc
    (∫ z in 0.. -w, share r (k * Real.exp (-w)) z) = ∫ z in 0.. -w, share r k (z + w) := by
      congr 1; funext z; rw [shift_share r k (-w) z hk, sub_neg_eq_add]
    _ = ∫ z in w..0, share r k z := by
      simp [integral_comp_add_right]
    _ = u := by rw [integral_symm, hw, neg_neg]

lemma share_ratio (r z : ℝ) {b : ℝ} (hb : 0 < b) :
    (1-share r b z) / share r b z = (r*Real.exp z/(2*P r b (Real.exp z)))^2 := by
  let v := Real.exp z
  let R := Real.sqrt (b^2+(r*v)^2)
  let p := P r b v
  have hR : 0 < R := root_pos r v hb
  have hp : 0 < p := P_pos r v hb
  have hRp : R = 2*p-b := by dsimp [p, P, R]; ring
  have hs : share r b z = p/R := by
    change (1 + b / R)/2 = p/R
    field_simp [hR.ne']
    linarith
  have he := P_quad r b v
  change 4*p*(p-b) = (r*v)^2 at he
  rw [hs]
  change (1-p/R)/(p/R) = (r*v/(2*p))^2
  field_simp [hR.ne', hp.ne']
  rw [hRp]
  linear_combination he

lemma share_cost (r z : ℝ) {b : ℝ} (hb : 0 < b) (hz : 0 ≤ z) :
    Real.exp z * (1 - |r| * Real.sqrt (share r b z*(1-share r b z))) =
      b*share r b z + pot r b (Real.exp z)*Real.exp z := by
  let v := Real.exp z
  let R := Real.sqrt (b^2+(r*v)^2)
  let p := P r b v
  have hv : 0 < v := Real.exp_pos _
  have hv' : 1 ≤ v := Real.one_le_exp_iff.2 hz
  have hR : 0 < R := root_pos r v hb
  have hRp : R = 2*p-b := by dsimp [p, P, R]; ring
  have hs : share r b z = p/R := by
    change (1 + b / R)/2 = p/R
    field_simp [hR.ne']
    linarith
  have he := P_quad r b v
  change 4*p*(p-b) = (r*v)^2 at he
  have hnum : p/R*(1-p/R) = (|r| * v/(2*R))^2 := by
    rw [div_pow, mul_pow, sq_abs]
    field_simp [hR.ne']
    rw [hRp]
    linear_combination he
  have hsqrt : Real.sqrt (p/R*(1-p/R)) = |r| * v/(2*R) := by
    rw [hnum, Real.sqrt_sq (div_nonneg (mul_nonneg (abs_nonneg _) hv.le) (by positivity : 0 ≤ 2*R))]
  rw [hs, hsqrt]
  change v * (1 - |r| * (|r| * v/(2*R))) = b*(p/R) + pot r b v*v
  rw [pot, max_eq_right hv']
  change v * (1 - |r| * (|r| * v/(2*R))) = b*(p/R) + (1-p/v)*v
  field_simp [hR.ne', hv.ne']
  rw [sq_abs, hRp]
  linear_combination he

noncomputable def tail (A : ℝ → ℝ) (x : ℝ) := 1 + ∫ t in x..1, A t

lemma subinterval {A : ℝ → ℝ} (hA : IntervalIntegrable A volume 0 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable A volume x 1 :=
  hA.mono_set (by rw [uIcc_of_le hx.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left hx.1)

lemma tail_eq {A : ℝ → ℝ} : tail A = fun x => 1 - ∫ t in 1..x, A t := by
  funext x
  simp [tail, ← integral_symm (a := (1 : ℝ)) (b := x), sub_eq_add_neg]

lemma ab_tail {A : ℝ → ℝ} (hA : IntervalIntegrable A volume 0 1) :
    AbsolutelyContinuousOnInterval (tail A) 0 1 := by
  have hh := hA.absolutelyContinuousOnInterval_intervalIntegral (c := 1) right_mem_uIcc
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => (1 : ℝ)) 0 1 :=
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => (1 : ℝ))).contDiffOn.absolutelyContinuousOnInterval
  rw [tail_eq]
  exact hc.fun_sub hh

lemma tail_range {A : ℝ → ℝ} (hA : IntervalIntegrable A volume 0 1)
    (hn : ∀ x, 0 ≤ A x) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 1 ≤ tail A x ∧ tail A x ≤ tail A 0 := by
  have hi := subinterval hA hx
  have hj := hA.mono_set (show uIcc 0 x ⊆ uIcc 0 1 by rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2)
  have hp := integral_nonneg (μ := volume) hx.2 (fun t _ => hn t)
  have hq := integral_nonneg (μ := volume) hx.1 (fun t _ => hn t)
  have he := integral_add_adjacent_intervals hj hi
  unfold tail
  constructor <;> linarith

lemma lip_ac {f g : ℝ → ℝ} {a b : ℝ} {s : Set ℝ} {K : NNReal} (hf : LipschitzOnWith K f s)
    (hm : MapsTo g (uIcc a b) s) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (f ∘ g) a b := by
  rw [absolutelyContinuousOnInterval_iff] at hg ⊢
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hg (ε / ((K : ℝ) + 1)) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro E hE hlen
  have h := hd E hE hlen
  have hs := hE.1
  calc
    _ ≤ ∑ i ∈ Finset.range E.1, (K : ℝ) * dist (g (E.2 i).1) (g (E.2 i).2) :=
      Finset.sum_le_sum fun i hi => hf.dist_le_mul _ (hm (hs i hi).1) _ (hm (hs i hi).2)
    _ ≤ ((K : ℝ) + 1) * ∑ i ∈ Finset.range E.1, dist (g (E.2 i).1) (g (E.2 i).2) := by
      rw [← Finset.mul_sum]
      gcongr
      linarith
    _ < ε := by nlinarith [(lt_div_iff₀ (show 0 < (K : ℝ) + 1 by positivity)).mp h]

lemma tail_subst {A g : ℝ → ℝ} (hA : IntervalIntegrable A volume 0 1)
    (hn : ∀ x, 0 ≤ A x) (hg : Continuous g) :
    (∫ x in 0..1, g (tail A x) * A x) = ∫ t in 1..tail A 0, g t := by
  let G := fun v : ℝ => ∫ t in 1..v, g t
  have hG (v : ℝ) : HasDerivAt G (g v) v := prim_deriv hg 1 v
  have hgc : ContDiff ℝ 1 G := contDiff_one_iff_deriv.2 ⟨fun v => (hG v).differentiableAt, by simpa only [funext fun v => (hG v).deriv] using hg⟩
  obtain ⟨K, hK⟩ := hgc.contDiffOn.exists_lipschitzOnWith (by simp) (convex_Icc (1 : ℝ) (tail A 0)) isCompact_Icc
  have hm : MapsTo (tail A) (uIcc (0 : ℝ) 1) (Icc 1 (tail A 0)) := by
    rw [uIcc_of_le zero_le_one]
    exact fun x hx => tail_range hA hn hx
  have hac := lip_ac hK hm (ab_tail hA)
  have hi : (∫ x in 0..1, deriv (G ∘ tail A) x) = ∫ x in 0..1, -(g (tail A x) * A x) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hA.ae_hasDerivAt_integral] with x hx hxu
    have h := hx (uIoc_subset_uIcc hxu) 1 right_mem_uIcc
    have ht : HasDerivAt (tail A) (-A x) x := by
      rw [tail_eq]
      exact h.const_sub (1 : ℝ)
    rw [((hG _).comp x ht).deriv, mul_neg]
  have h := hac.integral_deriv_eq_sub
  rw [hi, intervalIntegral.integral_neg] at h
  have hzero : (G ∘ tail A) 1 = 0 := by simp [tail, G]
  rw [hzero, zero_sub] at h
  exact neg_injective h

lemma interval_L2 {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    IntervalIntegrable (fun x => f x ^ 2) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  exact hf.integrable_sq

lemma interval_prod {f g : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)))
    (hg : MemLp g 2 (volume.restrict (Icc (0 : ℝ) 1))) :
    IntervalIntegrable (fun x => f x * g x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
  exact hf.integrable_mul hg

lemma rate_tail {f g : ℝ → ℝ} (h₁ : IntervalIntegrable (fun x => f x ^ 2) volume 0 1)
    (h₂ : IntervalIntegrable (fun x => g x ^ 2) volume 0 1) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    rate f g x = Real.log (1 + f x^2 / tail (fun t => f t^2 + g t^2) x) := by
  unfold rate tail
  rw [integral_add (subinterval h₁ hx) (subinterval h₂ hx), add_assoc]

lemma ratio_int {f A : ℝ → ℝ} (h₁ : IntervalIntegrable (fun x => f x ^ 2) volume 0 1)
    (hA : IntervalIntegrable A volume 0 1) (hn : ∀ x, 0 ≤ A x) :
    IntervalIntegrable (fun x => f x ^ 2 / tail A x) volume 0 1 := by
  simp only [div_eq_mul_inv]
  apply h₁.mul_continuousOn
  apply (ab_tail hA).continuousOn.inv₀
  rw [uIcc_of_le zero_le_one]
  exact fun x hx => (zero_lt_one.trans_le (tail_range hA hn hx).1).ne'

lemma rate_bound {C : ℝ} {f g : ℝ → ℝ} (hf : Feasible C f g) (hC : 0 < C) :
    Real.exp C - 1 ≤ ∫ x in 0..1, f x ^ 2 / tail (fun t => f t^2 + g t^2) x := by
  let A := fun t => f t^2 + g t^2
  let Q := fun x => f x^2 / tail A x
  have h₁ := interval_L2 hf.1
  have h₂ := interval_L2 hf.2.1
  have hA : IntervalIntegrable A volume 0 1 := h₁.add h₂
  have hn : ∀ x, 0 ≤ A x := by intro x; dsimp [A]; positivity
  have hQ : IntervalIntegrable Q volume 0 1 := ratio_int h₁ hA hn
  have hR : IntervalIntegrable (rate f g) volume 0 1 := by
    by_contra hh
    have := integral_undef hh
    rw [hf.2.2] at this
    linarith
  have hpt (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      Real.exp C * (rate f g x - C + 1) ≤ 1 + Q x := by
    have hp := zero_lt_one.trans_le (tail_range hA hn hx).1
    have hq : 0 ≤ Q x := div_nonneg (sq_nonneg _) hp.le
    have he : rate f g x = Real.log (1 + Q x) := rate_tail h₁ h₂ hx
    have h := Real.log_le_sub_one_of_pos (show 0 < (1 + Q x) / Real.exp C by positivity)
    rw [Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_exp, ← he] at h
    have hh := (le_div_iff₀ (Real.exp_pos C)).mp (show rate f g x - C + 1 ≤ (1+Q x)/Real.exp C by linarith)
    linarith
  have hc (r : ℝ) : (∫ x in (0:ℝ)..1, r) = r := by simp
  have hh := integral_mono_on zero_le_one (((hR.sub intervalIntegrable_const).add intervalIntegrable_const).const_mul (Real.exp C)) (intervalIntegrable_const.add hQ) hpt
  rw [intervalIntegral.integral_const_mul, integral_add (hR.sub intervalIntegrable_const) intervalIntegrable_const, integral_sub hR intervalIntegrable_const, hf.2.2, hc, hc, integral_add intervalIntegrable_const hQ, hc] at hh
  change Real.exp C - 1 ≤ ∫ x in 0..1, Q x
  linarith

lemma certificate {C r b : ℝ} {f g : ℝ → ℝ} (hb : 0 < b) (hf : Feasible C f g) :
    let A := fun x => f x ^ 2 + g x ^ 2
    let Q := fun x => f x ^ 2 / tail A x
    let L := b * (∫ x in 0..1, Q x) + ∫ v in 1..tail A 0, pot r b v
    2 * L ≤ objective r f g ∧
    ((∀ x ∈ Icc (0 : ℝ) 1, g x + r * tail A x / (2 * P r b (tail A x)) * f x = 0) →
      objective r f g = 2 * L) := by
  intro A Q L
  have h₁ := interval_L2 hf.1
  have h₂ := interval_L2 hf.2.1
  have hA : IntervalIntegrable A volume 0 1 := h₁.add h₂
  have hn : ∀ x, 0 ≤ A x := by intro x; dsimp [A]; positivity
  have hQ : IntervalIntegrable Q volume 0 1 := ratio_int h₁ hA hn
  let j := fun x => A x + r*(f x*g x)
  let l := fun x => b*Q x + pot r b (tail A x)*A x
  have hj : IntervalIntegrable j volume 0 1 := hA.add ((interval_prod hf.1 hf.2.1).const_mul r)
  have hp : IntervalIntegrable (fun x => pot r b (tail A x)*A x) volume 0 1 :=
    hA.continuousOn_mul ((pot_cont r b).comp_continuousOn (ab_tail hA).continuousOn)
  have hl : IntervalIntegrable l volume 0 1 := (hQ.const_mul b).add hp
  have hLj : objective r f g = 2*(∫ x in 0..1, j x) := by
    unfold objective j
    rw [integral_add hA ((interval_prod hf.1 hf.2.1).const_mul r), intervalIntegral.integral_const_mul]
  have hLl : (∫ x in 0..1, l x) = L := by
    dsimp [l,L]
    rw [integral_add (hQ.const_mul b) hp, intervalIntegral.integral_const_mul, tail_subst hA hn (pot_cont r b)]
  have hgap (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) := gap r b (tail A x) (f x) (g x) hb (tail_range hA hn hx).1
  constructor
  · have hh := integral_mono_on zero_le_one hl hj (fun x hx => by
      apply sub_nonneg.mp
      change 0 ≤ j x - l x
      rw [show j x - l x = _ from hgap x hx]
      exact mul_nonneg (div_nonneg (P_pos r _ hb).le (zero_le_one.trans (tail_range hA hn hx).1)) (sq_nonneg _))
    rw [hLl] at hh
    rw [hLj]
    linarith
  · intro he
    rw [hLj, ← hLl]
    congr 1
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro x hx
    have hh := hgap x hx
    rw [he x hx, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hh
    exact sub_eq_zero.mp hh

lemma pot_min {r b W : ℝ} (hb : 0 < b) (hk : 0 < 1-r^2/4) (hW : 1 ≤ W)
    (hV : 1 ≤ b/(1-r^2/4)) :
    (∫ v in 1..b/(1-r^2/4), pot r b v) ≤ ∫ v in 1..W, pot r b v := by
  let k := 1-r^2/4
  let V := b/k
  have he : k*V = b := by dsimp only [V]; rw [mul_div_cancel₀ _ (show k ≠ 0 from hk.ne')]
  have hi := (pot_cont r b).intervalIntegrable (μ := volume)
  change (∫ v in 1..V, pot r b v) ≤ ∫ v in 1..W, pot r b v
  rcases le_total V W with h | h
  · have hh := integral_nonneg (μ := volume) h (fun v hv => by
      obtain ⟨d, hd, heq⟩ := pot_factor r v b hb (hV.trans hv.1)
      apply (mul_nonneg_iff_of_pos_right hd).mp
      rw [heq, ← he, sub_nonneg]
      exact mul_le_mul_of_nonneg_left hv.1 hk.le)
    have ha := integral_add_adjacent_intervals (hi 1 V) (hi V W)
    linarith
  · have hh := integral_nonneg (μ := volume) h (f := fun v => -pot r b v) (fun v hv => by
      obtain ⟨d, hd, heq⟩ := pot_factor r v b hb (hW.trans hv.1)
      apply (mul_nonneg_iff_of_pos_right hd).mp
      rw [neg_mul, heq, neg_nonneg, sub_nonpos, ← he]
      exact mul_le_mul_of_nonneg_left hv.2 hk.le)
    rw [intervalIntegral.integral_neg] at hh
    have ha := integral_add_adjacent_intervals (hi 1 W) (hi W V)
    linarith

lemma quadrature {r b Z u : ℝ} (hb : 0 < b) (hZ : 0 ≤ Z)
    (hs : (∫ z in 0..Z, share r b z) = u) :
    (∫ z in 0..Z, Real.exp z * (1 - |r| * Real.sqrt (share r b z*(1-share r b z)))) =
      b*u + ∫ v in 1..Real.exp Z, pot r b v := by
  have he : Continuous (fun z => pot r b (Real.exp z)*Real.exp z) := ((pot_cont r b).comp Real.continuous_exp).mul Real.continuous_exp
  have hh (x : ℝ) (hx : x ∈ uIcc 0 Z) := share_cost r x hb (by rw [uIcc_of_le hZ] at hx; exact hx.1)
  rw [intervalIntegral.integral_congr hh,
    integral_add (((share_cont r hb).intervalIntegrable 0 Z).const_mul b) (he.intervalIntegrable 0 Z),
    intervalIntegral.integral_const_mul, hs]
  have h := integral_comp_mul_deriv (a := 0) (b := Z) (fun x _ => Real.hasDerivAt_exp x)
    Real.continuous_exp.continuousOn (pot_cont r b)
  simpa [Function.comp_def] using h

lemma cont_mem {f : ℝ → ℝ} (hf : Continuous f) : MemLp f 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 ((hf.pow 2).continuousOn.integrableOn_Icc)

lemma candidate (r b u Z C : ℝ) (hb : 0 < b) (hu : 0 < u) (huC : u = Real.exp C - 1)
    (hZS : (∫ t in 0..Z, share r b t) = u) :
    ∃ f g : ℝ → ℝ, Feasible C f g ∧
      tail (fun t => f t^2+g t^2) 0 = Real.exp Z ∧
      (∀ x ∈ Icc (0 : ℝ) 1,
        f x^2 / tail (fun t => f t^2+g t^2) x = u ∧
        g x + r * tail (fun t => f t^2+g t^2) x / (2 * P r b (tail (fun t => f t^2+g t^2) x)) * f x = 0) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∃ z ∈ Icc 0 Z,
        (∫ t in 0..z, share r b t) = u*(1-x) ∧ f x^2 = u*Real.exp z ∧
          g x^2 = u*Real.exp z*(1-share r b z)/share r b z ∧ r*f x*g x ≤ 0 := by
  let E := shareIso r hb
  have hE (y : ℝ) : E y = ∫ t in 0..y, share r b t := rfl
  have hder (y : ℝ) : HasDerivAt E (share r b y) y := prim_deriv (share_cont r hb) 0 y
  have hspos (y : ℝ) : 0 < share r b y := lt_of_lt_of_le (by norm_num) (share_bounds r y hb).1
  have hZ : E Z = u := hZS
  let z := fun x : ℝ => E.symm (u*(1-x))
  let V := fun x : ℝ => Real.exp (z x)
  let f := fun x : ℝ => Real.sqrt (u * V x)
  let g := fun x : ℝ => -(r * V x / (2 * P r b (V x))) * f x
  let A := fun x : ℝ => f x ^ 2 + g x ^ 2
  have hE0 : E 0 = 0 := by rw [hE, integral_same]
  have hz0 : z 0 = Z := by apply E.injective; simp [z, hZ]
  have hz1 : z 1 = 0 := by apply E.injective; simp [z, hE0]
  have hz (x : ℝ) : E (z x) = u*(1-x) := E.apply_symm_apply _
  have hzmem (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : z x ∈ Icc 0 Z := by
    constructor
    · apply E.le_iff_le.mp
      rw [hz, hE0]
      exact mul_nonneg hu.le (sub_nonneg.2 hx.2)
    · apply E.le_iff_le.mp
      rw [hz, hZ]
      nlinarith [mul_nonneg hu.le hx.1]
  have hp (x : ℝ) : 0 < V x := Real.exp_pos _
  have hzc : Continuous z := E.symm.continuous.comp (by fun_prop)
  have hVc : Continuous V := Real.continuous_exp.comp hzc
  have hfc : Continuous f := by dsimp [f]; fun_prop
  have hPc : Continuous (fun v => P r b v) := by unfold P; fun_prop
  have hgc : Continuous g := by
    dsimp [g]
    have hh := hPc.comp hVc
    fun_prop (disch := exact fun x => mul_ne_zero (by norm_num) (P_pos r (V x) hb).ne')
  have hf (x : ℝ) : f x^2 = u*V x := Real.sq_sqrt (mul_nonneg hu.le (hp x).le)
  have hg (x : ℝ) : g x^2 = u*V x*(1-share r b (z x))/share r b (z x) := by
    dsimp [g]
    rw [mul_pow, neg_sq, hf, ← show (1-share r b (z x))/share r b (z x) = (r*V x/(2*P r b (V x)))^2 from share_ratio r (z x) hb]
    ring
  have hA (x : ℝ) : A x = u*V x/share r b (z x) := by
    dsimp [A]
    rw [hf, hg]
    field_simp [(hspos (z x)).ne']
    ring
  have hVi (x : ℝ) : HasDerivAt V (-A x) x := by
    have hinv : HasDerivAt E.symm (share r b (z x))⁻¹ (u*(1-x)) :=
      HasDerivAt.of_local_left_inverse E.symm.continuous.continuousAt (hder (z x))
        (hspos _).ne' (Eventually.of_forall E.apply_symm_apply)
    have hl : HasDerivAt (fun y : ℝ => u*(1-y)) (-u) x := by
      simpa using ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).const_mul u
    have hd : HasDerivAt V (V x * ((share r b (z x))⁻¹ * -u)) x :=
      (Real.hasDerivAt_exp (z x)).comp x (hinv.comp x hl)
    rw [hA, show -(u * V x / share r b (z x)) = V x * ((share r b (z x))⁻¹ * -u) by ring]
    exact hd
  have hVtail (x : ℝ) : tail A x = V x := by
    have hi := integral_eq_sub_of_hasDerivAt (fun y _ => hVi y) (((hfc.pow 2).add (hgc.pow 2)).neg.intervalIntegrable x 1)
    rw [intervalIntegral.integral_neg] at hi
    have hh : V 1 = 1 := by simp [V, hz1]
    unfold tail
    linarith
  have hq (x : ℝ) : f x^2 / tail A x = u := by
    rw [hVtail, hf, mul_div_cancel_right₀ _ (hp x).ne']
  have hrel (x : ℝ) : g x + r * tail A x / (2 * P r b (tail A x)) * f x = 0 := by
    rw [hVtail]; dsimp [g]; ring
  have hrate (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) : rate f g x = C := by
    rw [uIcc_of_le zero_le_one] at hx
    rw [rate_tail (interval_L2 (cont_mem hfc)) (interval_L2 (cont_mem hgc)) hx]
    change Real.log (1 + f x^2 / tail A x) = C
    rw [hq, huC, show 1 + (Real.exp C - 1) = Real.exp C by ring, Real.log_exp]
  refine ⟨f,g,⟨cont_mem hfc,cont_mem hgc,?_⟩, ?_, fun x _ => ⟨hq x,hrel x⟩, ?_⟩
  · rw [intervalIntegral.integral_congr hrate]; simp
  · rw [hVtail]; simp [V,hz0]
  · intro x hx
    refine ⟨z x, hzmem x hx, ?_, hf x, hg x, ?_⟩
    · rw [← hE]; exact hz x
    · dsimp [g]
      have he : r*f x * (-(r * V x / (2 * P r b (V x))) * f x) = -(r^2 * V x * f x^2 / (2 * P r b (V x))) := by ring
      rw [he]
      exact neg_nonpos.2 (div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg r) (hp x).le) (sq_nonneg _)) (mul_nonneg (by norm_num) (P_pos r _ hb).le))

end OMA251904

open OMA251904

theorem OMA.solution : type_of% @OMA.S_mo_251904.main := by
  intro r C hr hC
  dsimp only
  let u := Real.exp C - 1
  let k := 1-r^2/4
  have hu : 0 < u := sub_pos.2 (Real.one_lt_exp_iff.2 hC)
  have hk : 0 < k := by
    have h := (abs_le.mp hr)
    dsimp [k]
    nlinarith [mul_nonneg (show 0 ≤ 1-r by linarith) (show 0 ≤ 1+r by linarith)]
  obtain ⟨b, hb, hS⟩ := choose_b r k u hk hu
  let Z := Real.log (b/k)
  have hb0 : 0 < b := hk.trans hb
  have hkV : 1 ≤ b/k := (le_div_iff₀ hk).2 (by simpa using hb.le)
  have hZ : 0 ≤ Z := Real.log_nonneg hkV
  have hEZ : Real.exp Z = b/k := Real.exp_log (by positivity)
  obtain ⟨f,g,hf,hV,hrel,hshape⟩ := candidate r b u Z C hb0 hu rfl hS
  have hQ : (∫ x in 0..1, f x^2 / tail (fun t => f t^2 + g t^2) x) = u := by
    rw [intervalIntegral.integral_congr (g := fun _ => u)]
    · simp
    · rw [uIcc_of_le zero_le_one]
      exact fun x hx => (hrel x hx).1
  have hval := (certificate hb0 hf (r := r)).2 (fun x hx => (hrel x hx).2)
  dsimp only at hval
  rw [hQ, hV] at hval
  refine ⟨b, hb, hS, f,g,hf,?_,?_,hshape⟩
  · rintro ⟨p,q⟩ hp
    change Feasible C p q at hp
    change objective r f g ≤ objective r p q
    have H := (certificate hb0 hp (r := r)).1
    have hA := (interval_L2 hp.1).add (interval_L2 hp.2.1)
    have hW := (tail_range hA (fun x => add_nonneg (sq_nonneg (p x)) (sq_nonneg (q x))) (left_mem_Icc.2 zero_le_one)).1
    have hm := pot_min hb0 hk hW hkV (r := r)
    have hq := mul_le_mul_of_nonneg_left (rate_bound hp hC) hb0.le
    change b*u ≤ _ at hq
    dsimp only at H
    rw [hval, hEZ]
    linarith
  · rw [hval, quadrature hb0 hZ hS]
