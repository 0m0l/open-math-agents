import OMAStatements.S_mo_219357

open OMA.S_mo_219357 Filter Set
open scoped ContDiff Pointwise Topology

namespace OMA.BM

noncomputable def w : ℝ := 10001 / 10000
noncomputable def e : ℝ := (w - 1) / (w - w^2/2)
noncomputable def d : ℝ := 3*e/4
noncomputable def o : ℝ := e*w^2/2
lemma norm_w : 1 < w := by norm_num [w]
lemma pe : 0 < e ∧ e < 1/1000 := by norm_num [e,w]
lemma pd : 0 < d ∧ d < 1/1000 := by norm_num [d,e,w]
noncomputable def H (δ z : ℝ) : ℝ := 4*δ^2*z^4/(δ^2+z^2)^2
noncomputable def H1 (δ z : ℝ) : ℝ := 16*δ^4*z^3/(δ^2+z^2)^3
noncomputable def H2 (δ z : ℝ) : ℝ := 48*δ^4*z^2*(δ^2-z^2)/(δ^2+z^2)^4
lemma den (δ z : ℝ) (h : 0 < δ) : 0 < δ^2+z^2 := by positivity
lemma derH (δ z : ℝ) (h : 0 < δ) : HasDerivAt (H δ) (H1 δ z) z := by
  have hd := (den δ z h).ne'
  have hh : HasDerivAt (H δ) _ z := (((hasDerivAt_id z).pow 4).const_mul (4*δ^2)).div
    ((((hasDerivAt_id z).pow 2).const_add (δ^2)).pow 2) (pow_ne_zero 2 hd)
  convert hh using 1
  norm_num [H1, Pi.pow_apply, id]
  field_simp <;> ring
lemma derH1 (δ z : ℝ) (h : 0 < δ) : HasDerivAt (H1 δ) (H2 δ z) z := by
  have hd := (den δ z h).ne'
  have hh : HasDerivAt (H1 δ) _ z := (((hasDerivAt_id z).pow 3).const_mul (16*δ^4)).div
    ((((hasDerivAt_id z).pow 2).const_add (δ^2)).pow 3) (pow_ne_zero 3 hd)
  convert hh using 1
  norm_num [H2, Pi.pow_apply, id]
  field_simp <;> ring
lemma Ha (δ z : ℝ) : 0 ≤ H δ z := by unfold H; positivity
lemma H_le (δ z : ℝ) (h : 0 < δ) : H δ z ≤ z^2 := by
  apply (div_le_iff₀ (pow_pos (den δ z h) 2)).mpr
  nlinarith [mul_nonneg (sq_nonneg z) (sq_nonneg (δ^2-z^2))]
lemma H_small (δ z : ℝ) (h : 0 < δ) : H δ z ≤ 4 * δ^2 := by
  apply (div_le_iff₀ (pow_pos (den δ z h) 2)).mpr
  have hv : (z^2)^2 ≤ (δ^2+z^2)^2 := by gcongr; linarith [sq_nonneg δ]
  nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.mpr hv)]
lemma H_at (δ : ℝ) (h : 0 < δ) : H δ δ = δ^2 := by
  have hd : δ ≠ 0 := h.ne'
  unfold H
  field_simp <;> ring
lemma H1_le (δ z : ℝ) (h : 0 < δ) : |H1 δ z| ≤ 4*|z| := by
  have hp := den δ z h
  have hh : 4*δ^2*z^2 ≤ (δ^2+z^2)^2 := by nlinarith [sq_nonneg (δ^2-z^2)]
  have hh' : 4*δ^4*z^2 ≤ (δ^2+z^2)^3 := by
    calc
      4*δ^4*z^2 = δ^2*(4*δ^2*z^2) := by ring
      _ ≤ (δ^2+z^2)*(δ^2+z^2)^2 := by gcongr; nlinarith [sq_nonneg z]
      _ = _ := by ring
  rw [H1, abs_div, abs_of_pos (pow_pos hp 3), abs_mul, abs_of_nonneg (by positivity : 0 ≤ 16*δ^4), abs_pow]
  apply (div_le_iff₀ (pow_pos hp 3)).mpr
  have hmul := mul_le_mul_of_nonneg_left hh' (abs_nonneg z)
  nth_rw 1 [← sq_abs z] at hmul
  nlinarith only [hmul]
lemma H2_le (δ z : ℝ) (h : 0 < δ) : |H2 δ z| ≤ 12 := by
  have hp := den δ z h
  have hh : 4*δ^2*z^2 ≤ (δ^2+z^2)^2 := by nlinarith [sq_nonneg (δ^2-z^2)]
  have hab : |δ^2-z^2| ≤ δ^2+z^2 := abs_le.mpr ⟨by nlinarith [sq_nonneg δ], by nlinarith [sq_nonneg z]⟩
  have hh' : (4*δ^2*z^2)*δ^2*|δ^2-z^2| ≤ (δ^2+z^2)^4 := by
    calc
      _ ≤ (δ^2+z^2)^2*(δ^2+z^2)*(δ^2+z^2) := by gcongr; nlinarith [sq_nonneg z]
      _ = _ := by ring
  rw [H2, abs_div, abs_of_pos (pow_pos hp 4), abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 48*δ^4*z^2)]
  apply (div_le_iff₀ (pow_pos hp 4)).mpr
  nlinarith only [hh']

noncomputable def B (t : ℝ) : ℝ := (1+d)*t+(-d)*t^2
noncomputable def φ (δ a b z : ℝ) : ℝ := (1+d)*z^2 - d*z^4 + (a+b*z^2)*H δ z
noncomputable def ap : ℝ := (1+o)/w - (1+d)
noncomputable def bp : ℝ := d-o/w^2
noncomputable def am : ℝ := (1+e)*w - (1+d)
noncomputable def bm : ℝ := d-e*w^2
lemma φB (δ a b z : ℝ) : φ δ a b z = B (z^2)+(a+b*z^2)*H δ z := by unfold φ B; ring
lemma smoothφ (δ a b : ℝ) (h : 0 < δ) : ContDiff ℝ ∞ (φ δ a b) := by
  unfold φ H
  have hi : ContDiff ℝ ∞ (id : ℝ → ℝ) := contDiff_id
  have hh : ContDiff ℝ ∞ (fun z : ℝ => δ^2+z^2) := contDiff_const.add (hi.pow 2)
  exact ((contDiff_const.mul (hi.pow 2)).sub (contDiff_const.mul (hi.pow 4))).add
    ((contDiff_const.add (contDiff_const.mul (hi.pow 2))).mul
      ((contDiff_const.mul (hi.pow 4)).div (hh.pow 2) (fun z => pow_ne_zero 2 (den δ z h).ne')))
noncomputable def φ1 (δ a b z : ℝ) : ℝ := (1+d)*(2*z) - d*(4*z^3) + ((a+b*z^2)*H1 δ z + (b*(2*z))*H δ z)
lemma derφ (δ a b z : ℝ) (h : 0 < δ) : HasDerivAt (φ δ a b) (φ1 δ a b z) z := by
  have hh : HasDerivAt (φ δ a b) _ z := ((((hasDerivAt_id z).pow 2).const_mul (1+d)).sub
    (((hasDerivAt_id z).pow 4).const_mul d)).add
      ((((hasDerivAt_id z).pow 2).const_mul b).const_add a |>.mul (derH δ z h))
  convert hh using 1
  norm_num [φ1, id, Pi.pow_apply] <;> ring
lemma derφ1 (δ a b z : ℝ) (h : 0 < δ) :
    HasDerivAt (φ1 δ a b) (2*(1+d)-12*d*z^2+(a+b*z^2)*H2 δ z+4*b*z*H1 δ z+2*b*H δ z) z := by
  have hh : HasDerivAt (φ1 δ a b) _ z := ((((hasDerivAt_id z).const_mul 2).const_mul (1+d)).sub
    ((((hasDerivAt_id z).pow 3).const_mul 4).const_mul d)).add
      (((((hasDerivAt_id z).pow 2).const_mul b).const_add a |>.mul (derH1 δ z h)).add
       ((((hasDerivAt_id z).const_mul 2).const_mul b).mul (derH δ z h)))
  convert hh using 1
  norm_num [φ1, id, Pi.pow_apply] <;> ring
lemma abs_prod {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x*y| ≤ a*b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
lemma zbound {z : ℝ} (hz : z ∈ Icc (-2:ℝ) 2) : z^2 ≤ 4 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hz.1)]
lemma coeff {a b z : ℝ} (ha : |a| ≤ 1/1000) (hb : |b| ≤ 1/1000) (hz : z^2 ≤ 4) : |a+b*z^2| ≤ 5/1000 := by
  have h := abs_prod hb (show |z^2| ≤ 4 by rwa [abs_of_nonneg (sq_nonneg z)])
  linarith [abs_add_le a (b*z^2)]
lemma strictφ (δ a b : ℝ) (h : 0 < δ) (ha : |a| ≤ 1/1000) (hb : |b| ≤ 1/1000) :
    StrictConvexOn ℝ (Icc (-2 : ℝ) 2) (φ δ a b) := by
  apply strictConvexOn_of_deriv2_pos' (convex_Icc ..) (smoothφ δ a b h).continuous.continuousOn
  intro z hz
  have hz' : |z| ≤ 2 := abs_le.mpr hz
  have hz2 := zbound hz
  have hD : ∀ x, deriv (φ δ a b) x = φ1 δ a b x := fun x => (derφ δ a b x h).deriv
  rw [Function.iterate_succ_apply', Function.iterate_one, funext hD, (derφ1 δ a b z h).deriv]
  have h₁ : |H1 δ z| ≤ 8 := by linarith [H1_le δ z h]
  have hc := neg_le_of_abs_le (abs_prod (coeff ha hb hz2) (H2_le δ z h))
  have he := neg_le_of_abs_le (abs_prod (abs_prod hb hz') h₁)
  have hf := neg_le_of_abs_le (abs_prod hb (show |H δ z| ≤ 4 by rw [abs_of_nonneg (Ha δ z)]; exact (H_le δ z h).trans hz2))
  nlinarith [pd.1, pd.2, mul_nonneg pd.1.le (sub_nonneg.mpr hz2)]

structure Good (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  strict : StrictConvexOn ℝ (Icc (-2:ℝ) 2) f
  zero : f 0 = 0
  even : Function.Even f
  lower : ∀ z, z ∈ Icc (-2:ℝ) 2 → (9/10)*z^2 ≤ f z
lemma goodφ (δ a b : ℝ) (h : 0 < δ) (ha : |a| ≤ 1/1000) (hb : |b| ≤ 1/1000) : Good (φ δ a b) := by
  refine ⟨smoothφ δ a b h, strictφ δ a b h ha hb, by simp [φ,H], ?_, ?_⟩
  · intro z
    simp [φ,H,neg_sq, show ∀ x : ℝ, (-x)^4=x^4 by intro; ring]
  · intro z hz
    have hz2 := zbound hz
    have hm := mul_le_mul_of_nonneg_right (neg_le_of_abs_le (coeff ha hb hz2)) (Ha δ z)
    have hn := H_le δ z h
    have hd : d*z^4 ≤ 4*d*z^2 := by
      nlinarith [mul_nonneg (mul_nonneg pd.1.le (sq_nonneg z)) (sub_nonneg.mpr hz2)]
    unfold φ
    nlinarith [mul_nonneg (show 0 ≤ 1/1000-d by linarith [pd.2]) (sq_nonneg z)]

noncomputable def L (c t : ℝ) : ℝ := (1+o)*(c/w)*t+(-o*(c/w)^2)*t^2
noncomputable def U (c t : ℝ) : ℝ := (1+e)*c*t+(-e*c^2)*t^2
lemma lowerφ {δ a b z A : ℝ} (hδ : 0 < δ) (h₁ : A ≤ B (z^2))
    (h₂ : A ≤ B (z^2)+(a+b*z^2)*z^2) : A ≤ φ δ a b z := by
  rw [φB]
  rcases le_total 0 (a+b*z^2) with h | h
  · linarith [mul_nonneg h (Ha δ z)]
  · linarith [mul_le_mul_of_nonpos_left (H_le δ z hδ) h]
lemma upperφ {δ a b z A : ℝ} (hδ : 0 < δ) (h₁ : B (z^2) ≤ A)
    (h₂ : B (z^2)+(a+b*z^2)*z^2 ≤ A) : φ δ a b z ≤ A := by
  rw [φB]
  rcases le_total 0 (a+b*z^2) with h | h
  · linarith [mul_le_mul_of_nonneg_left (H_le δ z hδ) h]
  · linarith [mul_nonpos_of_nonpos_of_nonneg h (Ha δ z)]
lemma quad_le {a b c f t T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) (h0 : a ≤ c)
    (h1 : a+b*T ≤ c+f*T) : a*t+b*t^2 ≤ c*t+f*t^2 := by
  rcases le_total b f with hb | hb
  · nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hb), mul_nonneg ht (sub_nonneg.mpr h0)]
  · have hh : a+b*t ≤ c+f*t := by nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hT)]
    nlinarith [mul_le_mul_of_nonneg_right hh ht]
lemma LpB {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ w) : L 1 t ≤ B t := by
  unfold L B
  apply quad_le ht ht' <;> norm_num [o,d,e,w]
lemma LmB {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : L w t ≤ B t := by
  unfold L B
  apply quad_le ht ht' <;> norm_num [o,d,e,w]
lemma BUplus {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : B t ≤ U 1 t := by
  unfold B U
  apply quad_le ht ht' <;> norm_num [d,e,w]
lemma BUminus {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/w) : B t ≤ U w t := by
  unfold B U
  apply quad_le ht ht' <;> norm_num [d,e,w]
lemma LUminus {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : L w t ≤ U w t := by
  unfold L U
  apply quad_le ht ht' <;> norm_num [o,e,w]
lemma pcalc (z : ℝ) : B (z^2)+(ap+bp*z^2)*z^2 = L 1 (z^2) := by
  unfold B ap bp L
  norm_num [o,d,e,w] <;> ring
lemma mcalc (z : ℝ) : B (z^2)+(am+bm*z^2)*z^2 = U w (z^2) := by unfold B am bm U; ring
lemma φLplus {δ z : ℝ} (hδ : 0 < δ) (hz : z^2 ≤ w) : L 1 (z^2) ≤ φ δ ap bp z :=
  lowerφ hδ (LpB (sq_nonneg z) hz) (pcalc z).ge
lemma φUplus {δ z : ℝ} (hδ : 0 < δ) (hz : z^2 ≤ 1) : φ δ ap bp z ≤ U 1 (z^2) := by
  apply upperφ hδ (BUplus (sq_nonneg z) hz)
  rw [pcalc]
  exact (LpB (sq_nonneg z) (hz.trans norm_w.le)).trans (BUplus (sq_nonneg z) hz)
lemma φLminus {δ z : ℝ} (hδ : 0 < δ) (hz : z^2 ≤ 1) : L w (z^2) ≤ φ δ am bm z := by
  apply lowerφ hδ (LmB (sq_nonneg z) hz)
  rw [mcalc]
  exact LUminus (sq_nonneg z) hz
lemma φUminus {δ z : ℝ} (hδ : 0 < δ) (hz : z^2 ≤ 1/w) : φ δ am bm z ≤ U w (z^2) :=
  upperφ hδ (BUminus (sq_nonneg z) hz) (mcalc z).le

noncomputable def X (i : Fin 3) : E 3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
noncomputable def v (x y z : ℝ) : E 3 := WithLp.toLp 2 ![x,y,z]
@[simp] lemma Xv0 (x y z : ℝ) : X 0 (v x y z) = x := rfl
@[simp] lemma Xv1 (x y z : ℝ) : X 1 (v x y z) = y := rfl
@[simp] lemma Xv2 (x y z : ℝ) : X 2 (v x y z) = z := rfl
lemma sqN (x : E 3) : ‖x‖^2 = (X 0 x)^2+(X 1 x)^2+(X 2 x)^2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  rfl
lemma Xnorm (a b c : ℝ) : ‖v a b c‖^2 = a^2+b^2+c^2 := by simp [sqN]
noncomputable def p (x : ℝ) : ℝ := (1-e)*x^2+e*x^4
noncomputable def F (f : ℝ → ℝ) (x : E 3) : ℝ := p (X 0 x) + p (X 1 x) + f (X 2 x)
noncomputable def S (f : ℝ → ℝ) : Set (E 3) := {x | ‖x‖ ≤ 2 ∧ F f x ≤ 1}
lemma smoothF {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (F f) := by
  have hp : ContDiff ℝ ∞ p := by
    let hi : ContDiff ℝ ∞ (id : ℝ → ℝ) := contDiff_id
    exact (contDiff_const.mul (hi.pow 2)).add (contDiff_const.mul (hi.pow 4))
  exact ((hp.comp (X 0).contDiff).add (hp.comp (X 1).contDiff)).add (hf.comp (X 2).contDiff)
lemma strictp : StrictConvexOn ℝ univ p := by
  apply strictConvexOn_of_deriv2_pos' convex_univ (by unfold p; fun_prop)
  intro x hx
  have one (z : ℝ) : HasDerivAt p ((1-e)*(2*z)+e*(4*z^3)) z := by
    have hh : HasDerivAt p _ z := (((hasDerivAt_id z).pow 2).const_mul (1-e)).add (((hasDerivAt_id z).pow 4).const_mul e)
    convert hh using 1
    norm_num [id] <;> ring
  have two : HasDerivAt (fun z : ℝ => (1-e)*(2*z)+e*(4*z^3)) ((1-e)*2+12*e*x^2) x := by
    have hh : HasDerivAt (fun z : ℝ => (1-e)*(2*z)+e*(4*z^3)) _ x :=
      (((hasDerivAt_id x).const_mul 2).const_mul (1-e)).add ((((hasDerivAt_id x).pow 3).const_mul 4).const_mul e)
    convert hh using 1
    norm_num [id] <;> ring
  rw [Function.iterate_succ_apply', Function.iterate_one, funext (fun z => (one z).deriv), two.deriv]
  have h : 0 ≤ 12*e*x^2 := mul_nonneg (by linarith [pe.1]) (sq_nonneg x)
  linarith [pe.2]
lemma mem_ball2 (x : E 3) : x ∈ Metric.closedBall (0 : E 3) 2 ↔ ‖x‖ ≤ 2 := by simp [Metric.mem_closedBall]
lemma coord_bound {x : E 3} (hx : ‖x‖ ≤ 2) (i : Fin 3) : X i x ∈ Icc (-2 : ℝ) 2 := by
  have hb : |X i x| ≤ ‖x‖ := PiLp.norm_apply_le x i
  exact abs_le.mp (hb.trans hx)
lemma lessTwo {f : ℝ → ℝ} (hf : Good f) (x : E 3) (hx : x ∈ S f) : ‖x‖ < 2 := by
  have h₀ := hf.lower (X 2 x) (coord_bound hx.1 2)
  have h₁ := hx.2
  unfold F p at h₁
  nlinarith [sqN x, mul_nonneg pe.1.le (pow_nonneg (sq_nonneg (X 0 x)) 2),
    mul_nonneg pe.1.le (pow_nonneg (sq_nonneg (X 1 x)) 2),
    mul_nonneg (show 0 ≤ 1/10-e by linarith [pe.2]) (sq_nonneg (X 0 x)),
    mul_nonneg (show 0 ≤ 1/10-e by linarith [pe.2]) (sq_nonneg (X 1 x)), norm_nonneg x]
lemma strictF {f : ℝ → ℝ} (hf : Good f) :
    StrictConvexOn ℝ (Metric.closedBall (0 : E 3) 2) (F f) := by
  refine ⟨convex_closedBall .., ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hz := coord_bound ((mem_ball2 x).mp hx) 2
  have hz' := coord_bound ((mem_ball2 y).mp hy) 2
  have ex : ∃ i, X i x ≠ X i y := by
    by_contra! H
    apply hxy
    ext i
    exact H i
  have P (i : Fin 3) : p (a*X i x+b*X i y) ≤ a*p (X i x)+b*p (X i y) :=
    strictp.convexOn.2 (mem_univ _) (mem_univ _) ha.le hb.le hab
  have Z := hf.strict.convexOn.2 hz hz' ha.le hb.le hab
  simp only [smul_eq_mul] at Z
  simp only [F, map_add, map_smul, smul_eq_mul, mul_add]
  obtain ⟨i, hi⟩ := ex
  fin_cases i
  · have h := strictp.2 (mem_univ (X 0 x)) (mem_univ (X 0 y)) hi ha hb hab
    simp only [smul_eq_mul] at h
    linarith [P 1]
  · have h := strictp.2 (mem_univ (X 1 x)) (mem_univ (X 1 y)) hi ha hb hab
    simp only [smul_eq_mul] at h
    linarith [P 0]
  · have h := hf.strict.2 hz hz' hi ha hb hab
    simp only [smul_eq_mul] at h
    linarith [P 0, P 1]
lemma F_zero {f : ℝ → ℝ} (hz : f 0 = 0) : F f 0 = 0 := by simp [F,p,hz]
lemma interiorS {f : ℝ → ℝ} (hc : Continuous (F f)) {x : E 3} (hx : ‖x‖ < 2) (hf : F f x < 1) : x ∈ interior (S f) := by
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx,
    (isOpen_lt hc continuous_const).mem_nhds hf] with y hy hy'
  exact ⟨le_of_lt hy, le_of_lt hy'⟩
lemma Sstrict {f : ℝ → ℝ} (hf : Good f) : StrictConvex ℝ (S f) := by
  intro x hx y hy hh a b ha hb hab
  apply interiorS (smoothF hf.smooth).continuous
  · rw [show (2:ℝ) = a*2+b*2 by linarith [hab]]
    calc
      ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le ..
      _ < _ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le];
                  exact add_lt_add (mul_lt_mul_of_pos_left (lessTwo hf x hx) ha) (mul_lt_mul_of_pos_left (lessTwo hf y hy) hb)
  · exact ((strictF hf).2 ((mem_ball2 x).mpr hx.1) ((mem_ball2 y).mpr hy.1) hh ha hb hab).trans_le
      (by simp only [smul_eq_mul]; nlinarith [mul_le_mul_of_nonneg_left hx.2 ha.le, mul_le_mul_of_nonneg_left hy.2 hb.le])
noncomputable def body (f : ℝ → ℝ) (hf : Good f) : ConvexBody (E 3) where
  carrier := S f
  convex' := (Sstrict hf).convex
  isCompact' := by
    have he : S f = Metric.closedBall (0 : E 3) 2 ∩ {x | F f x ≤ 1} := by
      ext x
      exact and_congr_left' ((mem_ball2 x).symm)
    rw [he]
    exact (isCompact_closedBall (0 : E 3) 2).inter_right (isClosed_le (smoothF hf.smooth).continuous continuous_const)
  nonempty' := ⟨0, by change ‖(0 : E 3)‖ ≤ 2 ∧ F f 0 ≤ 1; simp [F_zero hf.zero]⟩
lemma fderiv_ne {f : ℝ → ℝ} (hf : Good f) {x : E 3} (hx : ‖x‖ ≤ 2) (hfx : F f x = 1) : fderiv ℝ (F f) x ≠ 0 := by
  let R : ℝ →ₗ[ℝ] E 3 := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight x
  have hR : Icc (0:ℝ) 1 ⊆ R ⁻¹' Metric.closedBall (0 : E 3) 2 := by
    intro t ht
    change t • x ∈ Metric.closedBall (0 : E 3) 2
    rw [mem_ball2, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hx
  have hv := ((strictF hf).convexOn.comp_linearMap R).subset hR (convex_Icc ..)
  have hline : HasDerivAt (fun t : ℝ => t • x) x 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const x
  have hd : DifferentiableAt ℝ (F f) x := (smoothF hf.smooth).differentiable (by simp) x
  have hd' : HasFDerivAt (F f) (fderiv ℝ (F f) x) ((fun t : ℝ => t • x) 1) := by simpa using hd.hasFDerivAt
  have hcomp : HasDerivAt (F f ∘ R) ((fderiv ℝ (F f) x) x) 1 := hd'.comp_hasDerivAt 1 hline
  have h := hv.slope_le_of_hasDerivAt (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) (show (1:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) (by norm_num) hcomp
  intro hh
  norm_num [slope, R, F_zero hf.zero, hfx,hh] at h
lemma frontierS {f : ℝ → ℝ} (hf : Good f) : SmoothStrictBody (body f hf) := by
  have hF := (smoothF hf.smooth).continuous
  refine ⟨⟨0, interiorS hF (by simp) (by simp [F_zero hf.zero])⟩, Sstrict hf, ?_⟩
  intro x hx
  change x ∈ frontier (S f) at hx
  have hcl : IsClosed (S f) := (body f hf).isClosed
  have heq : ∀ y, ‖y‖ < 2 → (y ∈ frontier (S f) ↔ F f y = 1) := by
    intro y hy
    rw [frontier, hcl.closure_eq]
    constructor
    · intro ⟨hl, hn⟩
      exact hl.2.eq_of_not_lt (fun ht => hn (interiorS hF hy ht))
    · intro hl
      refine ⟨⟨hy.le, hl.le⟩, ?_⟩
      intro hi
      have hmax : IsLocalMax (F f) y := by
        filter_upwards [mem_interior_iff_mem_nhds.mp hi] with t ht
        exact ht.2.trans_eq hl.symm
      exact fderiv_ne hf hy.le hl hmax.fderiv_eq_zero
  have hxS : x ∈ S f := by have h := frontier_subset_closure hx; rwa [hcl.closure_eq] at h
  have hx' := lessTwo hf x hxS
  have hfx := (heq x hx').mp hx
  refine ⟨{y | ‖y‖ < 2}, fun y => F f y - 1, isOpen_lt continuous_norm continuous_const, hx',
    ((smoothF hf.smooth).sub contDiff_const).contDiffOn, ?_, ?_⟩
  · have hh := ((smoothF hf.smooth).differentiable (by simp) x).hasFDerivAt.sub_const (1:ℝ)
    rw [hh.fderiv]
    exact fderiv_ne hf hx'.le hfx
  · intro y hy
    change y ∈ frontier (S f) ↔ F f y - 1 = 0
    rw [heq y hy, sub_eq_zero]
lemma neg_mem {f : ℝ → ℝ} (hf : Good f) (x : E 3) (hx : x ∈ S f) : -x ∈ S f := by
  refine ⟨by simpa using hx.1,?_⟩
  have hh := hx.2
  simpa only [F, map_neg, p, neg_sq, show ∀ z : ℝ, (-z)^4=z^4 by intro; ring, hf.even (X 2 x)] using hh

lemma monoφ {f : ℝ → ℝ} (hf : Good f) {y z : ℝ} (hy : 0 ≤ y) (hyz : y < z) (hz : z ≤ 2) : f y < f z := by
  have hz₀ := hy.trans_lt hyz
  have hz' : z ∈ Icc (-2:ℝ) 2 := ⟨by linarith,hz⟩
  let t := y/z
  have ht : 0 ≤ t := div_nonneg hy hz₀.le
  have ht' : t < 1 := (div_lt_iff₀ hz₀).mpr (by linarith)
  have hc := hf.strict.convexOn.2 (show (0:ℝ) ∈ Icc (-2:ℝ) 2 by norm_num) hz' (sub_nonneg.mpr ht'.le) ht (show 1-t+t=1 by ring)
  have heq : t*z = y := div_mul_cancel₀ y hz₀.ne'
  simp only [smul_eq_mul, hf.zero, mul_zero, zero_add, heq] at hc
  have hp := hf.lower z hz'
  exact hc.trans_lt (mul_lt_of_lt_one_left (by nlinarith) ht')
noncomputable def po (s : ℝ) : ℝ := (1-e)*s+e/2*s^2
noncomputable def pi (s : ℝ) : ℝ := (1-e)*s+e*s^2
lemma px_bounds (x y : ℝ) : po (x^2+y^2) ≤ p x+p y ∧ p x+p y ≤ pi (x^2+y^2) := by
  unfold po pi p
  constructor
  · nlinarith [mul_nonneg pe.1.le (sq_nonneg (x^2-y^2))]
  · nlinarith [mul_nonneg pe.1.le (mul_nonneg (sq_nonneg x) (sq_nonneg y))]
lemma incPoly {k : ℝ} (hk : 0 ≤ k) : StrictMonoOn (fun s : ℝ => (1-e)*s+k*s^2) (Ici 0) := by
  intro a ha b hb hab
  have hp : 0 < (1-e)*(b-a) := mul_pos (by linarith [pe.2]) (sub_pos.mpr hab)
  have hq := mul_nonneg hk (mul_nonneg (sub_nonneg.mpr hab.le) (add_nonneg ha hb))
  dsimp
  nlinarith
lemma piU (c t : ℝ) : pi (1-c*t)+U c t = 1 := by unfold pi U; ring
lemma poL (c t : ℝ) : po (w-c*t) + L c t = 1 := by
  unfold po L o
  norm_num [w,e] <;> ring
lemma sandwich {f : ℝ → ℝ} (hf : Good f) {c : ℝ} (hc : 1 ≤ c)
    (hl : ∀ z, c*z^2 ≤ w → L c (z^2) ≤ f z)
    (hu : ∀ z, c*z^2 ≤ 1 → f z ≤ U c (z^2)) :
    (∀ x : E 3, (X 0 x)^2+(X 1 x)^2+c*(X 2 x)^2 ≤ 1 → x ∈ S f) ∧
    (∀ x ∈ S f, (X 0 x)^2+(X 1 x)^2+c*(X 2 x)^2 ≤ w) := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hp : StrictMonoOn po (Ici 0) := incPoly (by linarith [pe.1])
  have hi : StrictMonoOn pi (Ici 0) := incPoly pe.1.le
  have hnon (x : E 3) : (X 0 x)^2+(X 1 x)^2 ∈ Ici (0:ℝ) := mem_Ici.mpr (by positivity)
  refine ⟨?_,?_⟩
  · intro x hx
    have hz : c*(X 2 x)^2 ≤ 1 := by nlinarith [sq_nonneg (X 0 x), sq_nonneg (X 1 x)]
    refine ⟨?_,?_⟩
    · nlinarith [sqN x, mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg (X 2 x)), norm_nonneg x]
    · have hpi := hi.monotoneOn (hnon x) (mem_Ici.mpr (sub_nonneg.mpr hz))
        (by linarith : (X 0 x)^2+(X 1 x)^2 ≤ 1-c*(X 2 x)^2)
      change F f x ≤ 1
      unfold F
      linarith [(px_bounds (X 0 x) (X 1 x)).2, hu (X 2 x) hz, piU c ((X 2 x)^2)]
  · intro x hx
    have hz : c*(X 2 x)^2 ≤ w := by
      by_contra! hh
      let y := Real.sqrt (w/c)
      have hc'0 : 0 ≤ w/c := div_nonneg (zero_lt_one.trans norm_w).le hc0.le
      have hs : c*y^2 = w := by rw [Real.sq_sqrt hc'0]; field_simp
      have hyz : y < |X 2 x| := by
        have hsq : y^2 < |X 2 x|^2 := by
          rw [sq_abs]
          by_contra! hab
          exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hab hc0.le)) (hs.symm ▸ hh)
        nlinarith [Real.sqrt_nonneg (w/c), abs_nonneg (X 2 x)]
      have hfy : 1 ≤ f y := by
        have heq := poL c (y^2)
        have hv : L c (y^2) = 1 := by rw [hs, sub_self] at heq; simpa [po] using heq
        exact hv ▸ hl y hs.le
      have hza := monoφ hf (Real.sqrt_nonneg _) hyz (abs_le.mpr (coord_bound hx.1 2))
      have hze : f |X 2 x| = f (X 2 x) := by
        rcases le_total 0 (X 2 x) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_nonpos h, hf.even (X 2 x)]
      have hF := hx.2
      unfold F at hF
      have pp (t : ℝ) : 0 ≤ p t := by
        unfold p
        exact add_nonneg (mul_nonneg (by linarith [pe.2]) (sq_nonneg t)) (mul_nonneg pe.1.le (by positivity))
      change f y < f |X 2 x| at hza
      linarith [pp (X 0 x),pp (X 1 x)]
    by_contra! hbad
    have hpo := hp (mem_Ici.mpr (sub_nonneg.mpr hz)) (hnon x) (by linarith : w-c*(X 2 x)^2 < (X 0 x)^2+(X 1 x)^2)
    have hF := hx.2
    unfold F at hF
    linarith [(px_bounds (X 0 x) (X 1 x)).1, hl (X 2 x) hz,poL c ((X 2 x)^2)]

noncomputable def G (A : InvertibleMatrix 3) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.transpose (A : Matrix (Fin 3) (Fin 3) ℝ) * (A : Matrix (Fin 3) (Fin 3) ℝ)
noncomputable def Q (A : InvertibleMatrix 3) (x : E 3) : ℝ := ‖matrixAction A x‖^2
lemma Qexpand (A : InvertibleMatrix 3) (x : E 3) :
    Q A x = G A 0 0*(X 0 x)^2+G A 1 1*(X 1 x)^2+G A 2 2*(X 2 x)^2+
      2*G A 0 1*X 0 x*X 1 x+2*G A 0 2*X 0 x*X 2 x+2*G A 1 2*X 1 x*X 2 x := by
  rw [Q, sqN]
  have hh (i : Fin 3) : X i (matrixAction A x) = ∑ j, (A : Matrix (Fin 3) (Fin 3) ℝ) i j * X j x := rfl
  simp only [hh, G, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
  ring
lemma Qcont (A : InvertibleMatrix 3) : Continuous (Q A) := by
  rw [show Q A = _ from funext (Qexpand A)]
  fun_prop (disch := exact (X _).continuous)
lemma Gsymm (A : InvertibleMatrix 3) (i j : Fin 3) : G A i j = G A j i := by simp [G, Matrix.mul_apply, mul_comm]
lemma detG (A : InvertibleMatrix 3) : (G A).det = (A : Matrix (Fin 3) (Fin 3) ℝ).det^2 := by simp [G, Matrix.det_mul, pow_two]
lemma act_inv (A : InvertibleMatrix 3) (x : E 3) : matrixAction A⁻¹ (matrixAction A x) = x := by
  change WithLp.toLp 2 ((↑A⁻¹ : Matrix (Fin 3) (Fin 3) ℝ).mulVec ((↑A : Matrix (Fin 3) (Fin 3) ℝ).mulVec x.ofLp)) = x
  rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
lemma inclusion_iff (K : ConvexBody (E 3)) (A : InvertibleMatrix 3) {r : ℝ} (hr : 0 ≤ r) :
    BallInclusions K A r ↔ (∀ x, Q A x ≤ 1 → x ∈ K.carrier) ∧ (∀ x ∈ K.carrier, Q A x ≤ r^2) := by
  unfold BallInclusions unitBall
  rw [smul_closedBall r (0 : E 3) zero_le_one]
  simp only [smul_zero, Real.norm_of_nonneg hr, mul_one]
  have hs (x : E 3) {s : ℝ} (h : 0 ≤ s) : matrixAction A x ∈ Metric.closedBall 0 s ↔ Q A x ≤ s^2 := by
    simp only [Metric.mem_closedBall, dist_zero_right, Q]
    constructor <;> intro hh <;> nlinarith [norm_nonneg (matrixAction A x)]
  constructor
  · intro ⟨h₁,h₂⟩
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, heq⟩ := h₁ ((hs x zero_le_one).mpr (by simpa using hx))
      have hxy : y = x := Function.LeftInverse.injective (act_inv A) heq
      rwa [hxy] at hy
    · intro x hx
      exact (hs x hr).mp (h₂ (mem_image_of_mem _ hx))
  · intro ⟨h₁,h₂⟩
    refine ⟨?_, ?_⟩
    · intro y hy
      let x := matrixAction A⁻¹ y
      have hxy : matrixAction A x = y := by simpa only [inv_inv] using act_inv A⁻¹ y
      exact ⟨x,h₁ x (by simpa using (hs x zero_le_one).mp (hxy ▸ hy)),hxy⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact (hs x hr).mpr (h₂ x hx)
noncomputable def Ac (c : ℝ) (hc : 0 < c) : InvertibleMatrix 3 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal ![1,1,Real.sqrt c]) (by
    simp [Matrix.det_diagonal, Fin.prod_univ_three, (Real.sqrt_pos.2 hc).ne'])
lemma Qc (c : ℝ) (hc : 0 < c) (x : E 3) : Q (Ac c hc) x = (X 0 x)^2+(X 1 x)^2+c*(X 2 x)^2 := by
  rw [Q, sqN]
  have hh (i : Fin 3) : X i (matrixAction (Ac c hc) x) = ![1,1,Real.sqrt c] i * X i x := by
    change (Matrix.diagonal ![1,1,Real.sqrt c]).mulVec x.ofLp i = _
    simp [Matrix.mulVec_diagonal, X]
  rw [hh,hh,hh]
  change (1*X 0 x)^2+(1*X 1 x)^2+(Real.sqrt c*X 2 x)^2 = _
  rw [one_mul, one_mul, mul_pow, Real.sq_sqrt hc.le]
lemma level {f : ℝ → ℝ} (hf : Good f) (A : InvertibleMatrix 3) (hi : ∀ x, Q A x ≤ 1 → x ∈ S f)
    (x : E 3) (hx : ‖x‖ ≤ 2) (hfx : F f x = 1) : 1 ≤ Q A x := by
  by_contra! hbad
  have hmax : IsLocalMax (F f) x := by
    filter_upwards [(isOpen_lt (Qcont A) continuous_const).mem_nhds hbad] with y hy
    exact (hi y (le_of_lt hy)).2.trans_eq hfx.symm
  exact fderiv_ne hf hx hfx hmax.fderiv_eq_zero
lemma pow4 (x : ℝ) : x^4 = (x^2)^2 := by ring
lemma pairLevel {f : ℝ → ℝ} (u z s : ℝ) (hu : u^2=s/2) : F f (v u u z) = po s + f z := by
  simp only [F,Xv0,Xv1,Xv2,p,po,pow4,hu]
  ring
lemma axisLevel {f : ℝ → ℝ} (u z s : ℝ) (hu : u^2=s) : F f (v u 0 z) = pi s + f z := by
  simp only [F,Xv0,Xv1,Xv2,p,pi,pow4,hu]
  ring
lemma planar {f : ℝ → ℝ} (hf : Good f) (A : InvertibleMatrix 3) (hi : ∀ x, Q A x ≤ 1 → x ∈ S f)
    {r : ℝ} (ho : ∀ x ∈ S f, Q A x ≤ r) :
    1 ≤ G A 0 0 ∧ 1 ≤ G A 1 1 ∧
    G A 0 0*(w/2)+G A 1 1*(w/2)+2*G A 0 1*(w/2) ≤ r ∧
    G A 0 0*(w/2)+G A 1 1*(w/2)-2*G A 0 1*(w/2) ≤ r := by
  have h0 : F f (v 1 0 0) = 1 := by simp [F,p,hf.zero]
  have h1 : F f (v 0 1 0) = 1 := by simp [F,p,hf.zero]
  have a0 := level hf A hi (v 1 0 0) (by nlinarith [Xnorm 1 0 0, norm_nonneg (v 1 0 0)]) h0
  have a1 := level hf A hi (v 0 1 0) (by nlinarith [Xnorm 0 1 0, norm_nonneg (v 0 1 0)]) h1
  let u := Real.sqrt (w/2)
  have hs : u^2 = w/2 := Real.sq_sqrt (by norm_num [w])
  have he : po w = 1 := by norm_num [po,e,w]
  have v0 : v u u 0 ∈ S f := by
    refine ⟨?_,?_⟩
    · nlinarith [Xnorm u u 0, norm_nonneg (v u u 0), show w < 4 by norm_num [w]]
    · change F f (v u u 0) ≤ 1
      rw [pairLevel u 0 w hs, hf.zero,he,add_zero]
  have v1 : v u (-u) 0 ∈ S f := by
    refine ⟨?_,?_⟩
    · nlinarith [Xnorm u (-u) 0, norm_nonneg (v u (-u) 0), show w < 4 by norm_num [w]]
    · change F f (v u (-u) 0) ≤ 1
      have hh : F f (v u (-u) 0) = F f (v u u 0) := by simp only [F, Xv0,Xv1,Xv2,p,neg_sq,pow4]
      exact hh ▸ v0.2
  have o0 := ho _ v0
  have o1 := ho _ v1
  simp only [Qexpand, Xv0,Xv1,Xv2, one_pow, zero_pow (by decide : 2 ≠ 0), mul_one, mul_zero, zero_mul, add_zero, zero_add, neg_sq, hs] at a0 a1 o0 o1
  refine ⟨a0,a1,?_,?_⟩
  · nlinarith only [o0, congrArg (fun x => 2*G A 0 1*x) hs]
  · nlinarith only [o1, congrArg (fun x => 2*G A 0 1*x) hs]
lemma quadratic_min {g b : ℝ} (h : ∀ z : ℝ, z ∈ Ioo (-1:ℝ) 1 → 0 ≤ g*z^2+2*b*z) : b=0 := by
  let f : ℝ → ℝ := fun z => g*z^2+2*b*z
  have hl : IsLocalMin f 0 := by
    have hn := isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-1:ℝ) 1 by norm_num)
    filter_upwards [hn] with z hz
    simpa [f] using h z hz
  have hd : HasDerivAt f (2*b) 0 := by
    have hh : HasDerivAt f _ 0 := (((hasDerivAt_id (0:ℝ)).pow 2).const_mul g).add ((hasDerivAt_id (0:ℝ)).const_mul (2*b))
    convert hh using 1
    norm_num [id]
  have hh := hl.deriv_eq_zero
  rw [hd.deriv] at hh
  linarith
lemma gram_diag {f : ℝ → ℝ} (hf : Good f) (A : InvertibleMatrix 3) (hi : ∀ x, Q A x ≤ 1 → x ∈ S f)
    (ho : ∀ x ∈ S f, Q A x ≤ w) :
    G A 0 0 = 1 ∧ G A 1 1 = 1 ∧ G A 0 1 = 0 ∧ G A 0 2 = 0 ∧ G A 1 2 = 0 := by
  rcases planar hf A hi ho with ⟨a0,a1,o0,o1⟩
  have ht : w/2 * (G A 0 0+G A 1 1-2) ≤ 0 := by nlinarith
  have hs : G A 0 0+G A 1 1-2 ≤ 0 := by
    by_contra! hbad
    exact (not_lt_of_ge ht) (mul_pos (by norm_num [w]) hbad)
  have g0 : G A 0 0 = 1 := by linarith
  have g1 : G A 1 1 = 1 := by linarith
  have g01 : G A 0 1 = 0 := by
    have hh : G A 0 1*(w/2)=0 := by rw [g0,g1] at o0 o1; nlinarith
    exact (mul_eq_zero.mp hh).resolve_right (by norm_num [w])
  refine ⟨g0,g1,g01,quadratic_min (g := G A 2 2) ?_,quadratic_min (g := G A 2 2) ?_⟩
  · intro z hz
    have hz' : z ∈ Icc (-2:ℝ) 2 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hh : 1 ≤ Q A (v 1 0 z) := by
      by_cases hzero : z=0
      · simp [hzero,Qexpand,g0]
      · by_contra! hbad
        have hmem := (hi _ hbad.le).2
        simp [F,p] at hmem
        nlinarith [hf.lower z hz', sq_pos_of_ne_zero hzero]
    simp [Qexpand,g0] at hh
    nlinarith
  · intro z hz
    have hz' : z ∈ Icc (-2:ℝ) 2 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hh : 1 ≤ Q A (v 0 1 z) := by
      by_cases hzero : z=0
      · simp [hzero,Qexpand,g1]
      · by_contra! hbad
        have hmem := (hi _ hbad.le).2
        simp [F,p] at hmem
        nlinarith [hf.lower z hz', sq_pos_of_ne_zero hzero]
    simp [Qexpand,g1] at hh
    nlinarith
lemma det_eq_z (A : InvertibleMatrix 3) (h : G A 0 0 = 1 ∧ G A 1 1 = 1 ∧ G A 0 1 = 0 ∧ G A 0 2 = 0 ∧ G A 1 2 = 0) :
    (A : Matrix (Fin 3) (Fin 3) ℝ).det^2 = G A 2 2 := by
  rw [←detG, Matrix.det_fin_three]
  rcases h with ⟨h0,h1,h01,h02,h12⟩
  rw [Gsymm A 1 0,Gsymm A 2 0,Gsymm A 2 1]
  simp [h0,h1,h01,h02,h12]
lemma optimal {f : ℝ → ℝ} (hf : Good f) {c : ℝ} (hc : 1 ≤ c)
    (hl : ∀ z, c*z^2 ≤ w → L c (z^2) ≤ f z) (hu : ∀ z, c*z^2 ≤ 1 → f z ≤ U c (z^2)) :
    banachMazurToBall (body f hf) = Real.sqrt w := by
  have hw0 : 0 < w := zero_lt_one.trans norm_w
  let A := Ac c (zero_lt_one.trans_le hc)
  obtain ⟨h1,h2⟩ := sandwich hf hc hl hu
  have hm : Real.sqrt w ∈ {r | 0 ≤ r ∧ ∃ A, BallInclusions (body f hf) A r} := by
    refine ⟨Real.sqrt_nonneg _, A, (inclusion_iff _ _ (Real.sqrt_nonneg _)).mpr ⟨?_,?_⟩⟩
    · intro x hx
      apply h1
      exact (Qc c _ x) ▸ hx
    · intro x hx
      rw [Real.sq_sqrt hw0.le]
      exact (Qc c _ x).symm ▸ h2 x hx
  unfold banachMazurToBall
  refine le_antisymm (csInf_le ⟨0, fun r hr => hr.1⟩ hm) (le_csInf ⟨_,hm⟩ ?_)
  rintro r ⟨hr,A',hA⟩
  obtain ⟨hi,ho⟩ := (inclusion_iff _ _ hr).mp hA
  rcases planar hf A' hi ho with ⟨a0,a1,o0,o1⟩
  have hrs : w ≤ r^2 := by nlinarith [mul_nonneg hw0.le (show 0 ≤ G A' 0 0+G A' 1 1-2 by linarith)]
  nlinarith [Real.sq_sqrt hw0.le, Real.sqrt_pos.2 hw0]
lemma plusGap {δ : ℝ} (hδ : 0 < δ) (hδ' : δ^2 ≤ w) (hf : Good (φ δ ap bp)) (A : InvertibleMatrix 3)
    (hA : BallInclusions (body _ hf) A (Real.sqrt w)) : (A : Matrix (Fin 3) (Fin 3) ℝ).det^2 ≤ 1 := by
  have hw0 : 0 < w := zero_lt_one.trans norm_w
  obtain ⟨hi,ho⟩ := (inclusion_iff _ _ (Real.sqrt_nonneg w)).mp hA
  rw [Real.sq_sqrt hw0.le] at ho
  rcases gram_diag hf A hi ho with ⟨g0,g1,g01,g02,g12⟩
  let u := Real.sqrt ((w-δ^2)/2)
  have hs : u^2 = (w-δ^2)/2 := Real.sq_sqrt (by linarith)
  have hF := pairLevel (f := φ δ ap bp) u δ (w-δ^2) hs
  have he := poL 1 (δ^2)
  rw [one_mul] at he
  rw [φB, H_at δ hδ,pcalc,he] at hF
  have hx : v u u δ ∈ S (φ δ ap bp) := by
    refine ⟨?_, hF.le⟩
    nlinarith [Xnorm u u δ, norm_nonneg (v u u δ), show w < 4 by norm_num [w]]
  have hh := ho _ hx
  simp only [Qexpand,Xv0,Xv1,Xv2,g0,g1,g01,g02,g12,mul_zero,zero_mul,add_zero,one_mul,hs] at hh
  rw [det_eq_z A ⟨g0,g1,g01,g02,g12⟩]
  by_contra! hb
  nlinarith [mul_pos (sub_pos.mpr hb) (sq_pos_of_ne_zero hδ.ne')]
lemma minusGap {δ : ℝ} (hδ : 0 < δ) (hδ' : w*δ^2 ≤ 1) (hf : Good (φ δ am bm)) (A : InvertibleMatrix 3)
    (hA : BallInclusions (body _ hf) A (Real.sqrt w)) : w ≤ (A : Matrix (Fin 3) (Fin 3) ℝ).det^2 := by
  have hw0 : 0 < w := zero_lt_one.trans norm_w
  obtain ⟨hi,ho⟩ := (inclusion_iff _ _ (Real.sqrt_nonneg w)).mp hA
  rw [Real.sq_sqrt hw0.le] at ho
  rcases gram_diag hf A hi ho with ⟨g0,g1,g01,g02,g12⟩
  let u := Real.sqrt (1-w*δ^2)
  have hs : u^2 = 1-w*δ^2 := Real.sq_sqrt (by linarith)
  have hF := axisLevel (f := φ δ am bm) u δ (1-w*δ^2) hs
  rw [φB, H_at δ hδ,mcalc,piU] at hF
  have hx : ‖v u 0 δ‖ ≤ 2 := by
    nlinarith [Xnorm u 0 δ, norm_nonneg (v u 0 δ), mul_nonneg (sub_nonneg.mpr norm_w.le) (sq_nonneg δ)]
  have hh := level hf A hi (v u 0 δ) hx hF
  simp only [Qexpand,Xv0,Xv1,Xv2,g0,g1,g01,g02,g12,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul,add_zero,one_mul,hs] at hh
  rw [det_eq_z A ⟨g0,g1,g01,g02,g12⟩]
  by_contra! hb
  nlinarith [mul_pos (sub_pos.mpr hb) (sq_pos_of_ne_zero hδ.ne')]

lemma near {f g : ℝ → ℝ} {ε : ℝ} (hε : 0 ≤ ε) (hf : Good f) (hg : Good g)
    (hclos : ∀ x : E 3, ‖x‖ ≤ 2 → |F f x-F g x| ≤ ε) :
    Metric.hausdorffDist (S f) (S g) ≤ 2*ε := by
  let t := (1+ε)⁻¹
  have hpos : 0 < 1+ε := by linarith
  have ht : 0 ≤ t := inv_nonneg.mpr hpos.le
  have hto : t ≤ 1 := (inv_le_one₀ hpos).mpr (by linarith)
  have hte : t*(1+ε)=1 := inv_mul_cancel₀ hpos.ne'
  have ht' : 1-t ≤ ε := by nlinarith [mul_nonneg ht hε, mul_nonneg (sub_nonneg.mpr hto) hε]
  have aux (a b : ℝ → ℝ) (hb : Good b) (h : ∀ x : E 3, ‖x‖ ≤ 2 → F b x ≤ F a x+ε) :
      ∀ x ∈ S a, ∃ y ∈ S b, dist x y ≤ 2*ε := by
    intro x hx
    have hx0 : ‖x‖ ≤ 2 := hx.1
    have hx1 : F a x ≤ 1 := hx.2
    have hcx := (mem_ball2 x).mpr hx0
    have hc0 : (0 : E 3) ∈ Metric.closedBall (0 : E 3) 2 := by simp [Metric.mem_closedBall]
    refine ⟨t • x, ⟨?_,?_⟩, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg ht]
      exact (mul_le_of_le_one_left (norm_nonneg _) hto).trans hx0
    · have hh := (strictF hb).convexOn.2 hcx hc0 ht (sub_nonneg.mpr hto) (show t+(1-t)=1 by ring)
      simp only [smul_zero, add_zero, F_zero hb.zero, smul_eq_mul, mul_zero] at hh
      exact hh.trans ((mul_le_mul_of_nonneg_left (by linarith [h x hx0] : F b x ≤ 1+ε) ht).trans_eq hte)
    · rw [dist_eq_norm]
      nth_rw 1 [← one_smul ℝ x]
      rw [← sub_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hto)]
      nlinarith [mul_nonneg (sub_nonneg.mpr ht') (norm_nonneg x), mul_nonneg hε (sub_nonneg.mpr hx0)]
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
  · apply aux f g hg
    intro x hx
    linarith [neg_le_of_abs_le (hclos x hx)]
  · apply aux g f hf
    intro x hx
    linarith [le_of_abs_le (hclos x hx)]
lemma act_single (A : InvertibleMatrix 3) (i j : Fin 3) :
    X i (matrixAction A (EuclideanSpace.single j 1)) = (A : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  change ((A : Matrix (Fin 3) (Fin 3) ℝ).mulVec (Pi.single j 1)) i = _
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]
lemma det_tendsto {A : ℕ → InvertibleMatrix 3} {A' : InvertibleMatrix 3}
    (h : TendstoUniformlyOn (fun i => matrixAction (A i)) (matrixAction A') atTop (unitBall 3)) :
    Tendsto (fun i => (A i : Matrix (Fin 3) (Fin 3) ℝ).det) atTop (𝓝 (A' : Matrix (Fin 3) (Fin 3) ℝ).det) := by
  apply (continuous_id.matrix_det).continuousAt.tendsto.comp
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hm : EuclideanSpace.single j (1:ℝ) ∈ unitBall 3 := by simp [unitBall, Metric.mem_closedBall]
  have hg := (X i).continuous.continuousAt.tendsto.comp (h.tendsto_at hm)
  change Tendsto (fun n => X i (matrixAction (A n) (EuclideanSpace.single j 1))) atTop
    (𝓝 (X i (matrixAction A' (EuclideanSpace.single j 1)))) at hg
  simpa only [act_single] using hg
noncomputable def δ (i : ℕ) : ℝ := 1 / ((i:ℝ)+2)
lemma tendδ : Tendsto δ atTop (𝓝 0) := by
  have h : Tendsto (fun i : ℕ => (i:ℝ)+2) atTop atTop := by
    apply tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) (fun i => by linarith) tendsto_natCast_atTop_atTop
  exact h.const_div_atTop 1
lemma δpos (i : ℕ) : 0 < δ i := by unfold δ; positivity
lemma δsq (i : ℕ) : (δ i)^2 ≤ 1/4 := by
  have hi : 0 ≤ (i:ℝ) := by positivity
  have hh : δ i ≤ 1/2 := (div_le_iff₀ (by linarith : 0 < (i:ℝ)+2)).mpr (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 1/2+δ i by linarith [δpos i])]
noncomputable def aa (i : ℕ) : ℝ := if i%2=0 then ap else am
noncomputable def bb (i : ℕ) : ℝ := if i%2=0 then bp else bm
lemma aa_bound (i : ℕ) : |aa i| ≤ 1/1000 := by unfold aa; split <;> norm_num [ap,am,o,d,e,w]
lemma bb_bound (i : ℕ) : |bb i| ≤ 1/1000 := by unfold bb; split <;> norm_num [bp,bm,o,d,e,w]
noncomputable def seq (i : ℕ) : ConvexBody (E 3) := body _ (goodφ (δ i) (aa i) (bb i) (δpos i) (aa_bound i) (bb_bound i))
noncomputable def lim : ConvexBody (E 3) := body _ (goodφ 1 0 0 zero_lt_one (by norm_num) (by norm_num))
lemma seqTend : Tendsto (fun i => Metric.hausdorffDist (seq i).carrier lim.carrier) atTop (𝓝 0) := by
  have ht : Tendsto (fun i => 2*(δ i)^2) atTop (𝓝 0) := by simpa using (tendsto_const_nhds (x := (2:ℝ))).mul (tendδ.pow 2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => Metric.hausdorffDist_nonneg)
  intro i
  unfold seq lim
  apply near (sq_nonneg _) (goodφ _ _ _ (δpos i) (aa_bound i) (bb_bound i)) (goodφ 1 0 0 zero_lt_one (by norm_num) (by norm_num))
  intro x hx
  have hz := zbound (coord_bound hx 2)
  have hab := coeff (aa_bound i) (bb_bound i) hz
  have hon : |H (δ i) (X 2 x)| ≤ 4*(δ i)^2 := by
    rw [abs_of_nonneg (Ha _ _)]
    exact H_small _ _ (δpos i)
  have he : F (φ (δ i) (aa i) (bb i)) x - F (φ 1 0 0) x = (aa i+bb i*(X 2 x)^2)*H (δ i) (X 2 x) := by
    simp only [F,φB]
    ring
  rw [he]
  linarith [abs_prod hab hon, sq_nonneg (δ i)]
lemma plus_opt (i : ℕ) (ha : i%2=0) (A : InvertibleMatrix 3)
    (hA : BallInclusions (seq i) A (banachMazurToBall (seq i))) : (A : Matrix (Fin 3) (Fin 3) ℝ).det^2 ≤ 1 := by
  unfold seq at hA
  simp only [aa,bb,ha,if_true] at hA
  have hf : Good (φ (δ i) ap bp) := goodφ _ _ _ (δpos i) (by norm_num [ap,o,d,e,w]) (by norm_num [bp,o,d,e,w])
  change BallInclusions (body _ hf) A (banachMazurToBall (body _ hf)) at hA
  rw [optimal hf (c := 1) le_rfl (fun z hz => φLplus (δpos i) (by simpa using hz))
    (fun z hz => φUplus (δpos i) (by simpa using hz))] at hA
  exact plusGap (δpos i) (by linarith [δsq i,norm_w]) hf A hA
lemma minus_opt (i : ℕ) (ha : i%2≠0) (A : InvertibleMatrix 3)
    (hA : BallInclusions (seq i) A (banachMazurToBall (seq i))) : w ≤ (A : Matrix (Fin 3) (Fin 3) ℝ).det^2 := by
  unfold seq at hA
  simp only [aa,bb,ha,if_false] at hA
  have hf : Good (φ (δ i) am bm) := goodφ _ _ _ (δpos i) (by norm_num [am,o,d,e,w]) (by norm_num [bm,o,d,e,w])
  change BallInclusions (body _ hf) A (banachMazurToBall (body _ hf)) at hA
  have hw0 : 0 < w := zero_lt_one.trans norm_w
  rw [optimal hf (c := w) norm_w.le
    (fun z hz => φLminus (δpos i) ((le_div_iff₀ hw0).mpr (by simpa only [mul_comm] using hz) |>.trans (by norm_num [w])))
    (fun z hz => φUminus (δpos i) ((le_div_iff₀ hw0).mpr (by simpa only [mul_comm] using hz)))] at hA
  exact minusGap (δpos i) (by nlinarith [mul_le_mul_of_nonneg_left (δsq i) hw0.le, show w < 4 by norm_num [w]]) hf A hA
lemma teven : Tendsto (fun i : ℕ => 2*i) atTop atTop := by
  apply tendsto_atTop_mono (f := id) (fun i => by dsimp; omega) tendsto_id
lemma todd : Tendsto (fun i : ℕ => 2*i+1) atTop atTop := by
  apply tendsto_atTop_mono (f := id) (fun i => by dsimp; omega) tendsto_id
lemma contra_limit {f : ℕ → ℝ} {l : ℝ} (h : Tendsto f atTop (𝓝 l))
    (h0 : ∀ i, f (2*i) ≤ 1) (h1 : ∀ i, w ≤ f (2*i+1)) : False := by
  have hL0 := le_of_tendsto (h.comp teven) (Eventually.of_forall h0)
  have hL1 := ge_of_tendsto (h.comp todd) (Eventually.of_forall h1)
  linarith [norm_w]
end OMA.BM

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219357.main) := by
  intro hm
  have hs : ∀ i, SmoothStrictBody (OMA.BM.seq i) ∧ ∀ x ∈ (OMA.BM.seq i).carrier, -x ∈ (OMA.BM.seq i).carrier := by
    intro i
    have hg := OMA.BM.goodφ _ _ _ (OMA.BM.δpos i) (OMA.BM.aa_bound i) (OMA.BM.bb_bound i)
    exact ⟨OMA.BM.frontierS hg, OMA.BM.neg_mem hg⟩
  have hlim := OMA.BM.goodφ 1 0 0 zero_lt_one (by norm_num) (by norm_num)
  obtain ⟨A,A',hA,_,hc⟩ := hm 3 (by decide) OMA.BM.seq OMA.BM.lim hs (OMA.BM.frontierS hlim) (Or.inl OMA.BM.seqTend)
  have ht := (hc.elim OMA.BM.det_tendsto id).pow 2
  apply OMA.BM.contra_limit ht
  · intro i
    exact OMA.BM.plus_opt (2*i) (by omega) (A _) (hA _)
  · intro i
    exact OMA.BM.minus_opt (2*i+1) (by omega) (A _) (hA _)
