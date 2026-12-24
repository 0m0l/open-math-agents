import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H4
-- Credit: @para1lel

/-! Vertical boundary case of the quintic coefficient estimate in Zhang,
   arXiv:2611.12830, §13. Here both moving critical points have real part
   1/2, and collinearity leaves only two possible axes for their values. -/

open Metric

private lemma fifth {d : ℝ} (hd : 0 ≤ d) : (d ^ (1/5 : ℝ)) ^ 5 = d := by
  simpa using Real.rpow_inv_natCast_pow hd (by decide : (5 : ℕ) ≠ 0)

private lemma quadratic_bound {d f : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1/24) (hf : 1/10 ≤ f) :
    17/16 * (d/2) ^ (1/5 : ℝ) < 7/4 * Real.sqrt f := by
  have h : 0 ≤ f := by linarith
  apply lt_of_pow_lt_pow_left₀ 10 (by positivity)
  rw [mul_pow, mul_pow, show 10 = 5 * 2 from rfl, pow_mul ((d/2) ^ (1/5 : ℝ)),
    fifth (by positivity), show 5 * 2 = 2 * 5 from rfl, pow_mul (Real.sqrt f), Real.sq_sqrt h]
  linarith only [pow_le_pow_left₀ hd hd' 2, pow_le_pow_left₀ (by norm_num) hf 5]

private lemma cubic_bound {d g : ℝ} (hd : 0 ≤ d) (hg : 0 < g)
    (h : d ^ 3 ≤ 2621440 * g ^ 5) :
    17/16 * (d/2) ^ (1/5 : ℝ) < 5/2 * g ^ (1/3 : ℝ) := by
  have hc : (g ^ (1/3 : ℝ)) ^ 3 = g := by
    simpa using Real.rpow_inv_natCast_pow hg.le (by decide : (3 : ℕ) ≠ 0)
  apply lt_of_pow_lt_pow_left₀ 15 (by positivity)
  rw [mul_pow, mul_pow, pow_mul ((d/2) ^ (1/5 : ℝ)) 5 3, fifth (by positivity),
    pow_mul (g ^ (1/3 : ℝ)) 3 5, hc]
  linarith only [h, pow_pos hg 5]

private lemma diam_box {S : Set ℂ} {r i d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : ∀ z ∈ S, r ≤ z.re ∧ z.re ≤ r + d ∧ i ≤ z.im ∧ z.im ≤ i + e) :
    diam S ≤ d + e := by
  apply diam_le_of_forall_dist_le (add_nonneg hd he)
  intro x hx y hy
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h x hx
  obtain ⟨h₅,h₆,h₇,h₈⟩ := h y hy
  rw [dist_eq_norm]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re, Complex.sub_im]
  exact add_le_add (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma real_axis {A B C : ℂ} (hA : A.im = 0) (hA' : A.re ≠ 0)
    (hB : B.re = A.re / 2) (hC : C.re = A.re / 2)
    (hl : ∃ b a : ℂ, ({0, A, B, C} : Set ℂ) ⊆ Set.range (fun t : ℝ => b + a * t)) :
    diam ({0, A, B, C} : Set ℂ) ≤ |A.re| := by
  obtain ⟨b,a,h⟩ := hl
  obtain ⟨t,ht⟩ := h (show (0:ℂ) ∈ ({0, A, B, C} : Set ℂ) by simp)
  obtain ⟨s,hs⟩ := h (show A ∈ ({0, A, B, C} : Set ℂ) by simp)
  have hst : s ≠ t := by
    intro he
    rw [he, ht] at hs
    exact hA' (by rw [← hs]; rfl)
  have ha : a.im = 0 := by
    have h₁ := congrArg Complex.im ht
    have h₂ := congrArg Complex.im hs
    simp [hA] at h₁ h₂
    apply (mul_eq_zero.mp (show a.im * (s - t) = 0 by linarith)).resolve_right
    exact sub_ne_zero.mpr hst
  have hb : b.im = 0 := by simpa [ha] using congrArg Complex.im ht
  rw [← add_zero |A.re|]
  apply diam_box (r := (A.re - |A.re|)/2) (i := 0) (abs_nonneg _) le_rfl
  intro z hz
  have hi : z.im = 0 := by
    obtain ⟨u,hu⟩ := h hz
    rw [← hu]
    simp [ha, hb]
  have l := neg_le_abs A.re
  have r := le_abs_self A.re
  refine ⟨?_, ?_, hi.ge, by linarith⟩ <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz <;>
    rcases hz with rfl | rfl | rfl | rfl <;> linarith [Complex.zero_re]

-- In the degenerate case 5ab=1, the two nonzero values lie on the same ray.
private noncomputable def height (a b : ℝ) : ℝ :=
  (3*a^5 - 5*a^4*b + 10*a^3 - 30*a^2*b + 15*a + 15*b)/384

private lemma height_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 5*a*b = 1) :
    0 ≤ height a b ∧ height a b ≤ (a+b) * (4+(a-b)^2)^2 / 128 := by
  have he : height a b = (a^5 + 3*a^3 + 3*a + 5*b)/128 := by
    unfold height
    linear_combination -(a^3 + 6*a)/384 * h
  rw [he]
  refine ⟨by positivity, ?_⟩
  have hp : a^2 + 3 ≤ 4 + (a-b)^2 := by nlinarith [sq_nonneg b]
  have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp 2) (add_nonneg ha hb)
  linarith only [h', ha, hb, pow_nonneg ha 3, mul_nonneg hb (sq_nonneg a),
    mul_nonneg hb (pow_nonneg ha 4)]

private lemma vertical_bound {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 5*a*b = 1)
    {A B C : ℂ} (hA : A.im = 0) (hr : A.re = 0) (hB : B.re = A.re / 2) (hC : C.re = A.re / 2)
    (hi : B.im = -height a b) (hj : C.im = -height b a) :
    diam ({0, A, B, C} : Set ℂ) ≤ (a+b) * (4+(a-b)^2)^2 / 128 := by
  let D := (a+b) * (4+(a-b)^2)^2 / 128
  have hd : 0 ≤ D := by unfold D; positivity
  have h₁ := height_bounds ha hb hab
  have h₂ := height_bounds hb ha (by linarith : 5*b*a = 1)
  rw [add_comm b a, sub_sq_comm b a] at h₂
  change _ ≤ D
  rw [← zero_add D]
  apply diam_box (r := 0) (i := -D) le_rfl hd
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  change 0 ≤ height a b ∧ height a b ≤ D at h₁
  change 0 ≤ height b a ∧ height b a ≤ D at h₂
  rcases hz with rfl | rfl | rfl | rfl <;>
    simp only [Complex.zero_re, Complex.zero_im, hA, hB, hC, hr, hi, hj] <;>
    constructor <;> first | linarith | exact ⟨by linarith, by linarith, by linarith⟩

private lemma vertical_cube {s p d g : ℝ} (hs : 0 < s) (hp : 0 < p) (h : p ≤ 5*s^2)
    (hd : 0 ≤ d) (hD : d ≤ s*p^2/128) (hg : s*p/256 ≤ g) :
    d^3 ≤ 2621440 * g^5 := by
  calc
    d^3 ≤ (s*p^2/128)^3 := pow_le_pow_left₀ hd hD _
    _ ≤ 2621440 * (s*p/256)^5 := by
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ s^3*p^5 by positivity)]
    _ ≤ 2621440 * g^5 := by gcongr

private lemma horizontal_cube {s d g : ℝ} (hs : 1/2 ≤ s) (hs' : s ≤ 4)
    (hd : 0 ≤ d) (hD : d ≤ 1/24 ∨ d ≤ 5*s^2/96) (hg : s/64 ≤ g) :
    d^3 ≤ 2621440 * g^5 := by
  have hpos : 0 < s := by linarith
  rcases hD with hD | hD
  · have hg' : 1/128 ≤ g := by linarith
    linarith only [pow_le_pow_left₀ hd hD 3, pow_le_pow_left₀ (by norm_num) hg' 5]
  · linarith only [pow_le_pow_left₀ hd hD 3, pow_le_pow_left₀ (by positivity) hg 5,
      mul_le_mul_of_nonneg_right hs' (pow_nonneg hpos.le 5), pow_pos hpos 5]

private noncomputable def value (u v : ℂ) : ℂ := u^3*(-3*u^2+5*(u+u*v)-10*v)/12

private lemma coords {u v : ℂ} {a b : ℝ} (hu : u.re = 1/2) (hv : v.re = 1/2)
    (hi : u.im = a/2) (hj : v.im = b/2) :
    (value u v).re = (5*a*b-1)/48 ∧ (value u v).im = -height a b := by
  constructor <;> norm_num [value, height, pow_succ, hu, hv, hi, hj] <;> ring

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro u v h huv hsum hui hbox
  obtain ⟨hur, _, _, hui', _, _, hvi, hvi'⟩ := hbox
  have hu : u.re = 1/2 := by linarith
  have hv : v.re = 1/2 := by linarith
  let a := 2*u.im
  let b := 2*v.im
  have ha : 0 ≤ a := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have hi : u.im = a/2 := by unfold a; ring
  have hj : v.im = b/2 := by unfold b; ring
  let A := (-3+5*(u+v)-10*u*v)/12
  let S : Set ℂ := {0, A, value u v, value v u}
  let F := -(2+2*(v-u)^2+(u+v-1)^2)/16
  let G := (u+v-1)*(1-(v-u)^2)/32
  change 17/16 * (diam S / 2) ^ (1/5 : ℝ) < max (7/4 * Real.sqrt ‖F‖) (5/2 * ‖G‖ ^ (1/3 : ℝ))
  have hAr : A.re = (5*a*b-1)/24 := by norm_num [A, hu, hv, hi, hj]; ring
  have hAi : A.im = 0 := by norm_num [A, hu, hv, hi, hj]; ring
  obtain ⟨hBr,hBi⟩ := coords hu hv hi hj
  obtain ⟨hCr,hCi⟩ := coords hv hu hj hi
  have hB : (value u v).re = A.re/2 := by linarith
  have hC : (value v u).re = A.re/2 := by linarith
  have hg : (a+b)*(4+(a-b)^2)/256 ≤ ‖G‖ := by
    apply le_trans _ (Complex.im_le_norm G)
    norm_num [G, pow_succ, hu, hv, hi, hj]
    exact le_of_eq (by ring)
  have hg' : (a+b)/64 ≤ ‖G‖ := by nlinarith [mul_nonneg (add_nonneg ha hb) (sq_nonneg (a-b))]
  by_cases hr : A.re = 0
  · have hab : 5*a*b = 1 := by linarith
    have hs : 0 < a+b := by nlinarith
    have hp : 4+(a-b)^2 ≤ 5*(a+b)^2 := by nlinarith [sq_nonneg (a-b)]
    apply lt_max_of_lt_right
    apply cubic_bound diam_nonneg (by linarith : 0 < ‖G‖)
    exact vertical_cube hs (by positivity) hp diam_nonneg
      (vertical_bound ha hb hab hAi hr hB hC hBi hCi) hg
  · have hD : diam S ≤ |A.re| := real_axis hAi hr hB hC h.2.2.2.2.2.1
    have hab := mul_nonneg ha hb
    have hprod : 4*a*b ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
    by_cases hs : a+b ≤ 1/2
    · apply lt_max_of_lt_left
      apply quadratic_bound diam_nonneg
      · refine hD.trans (abs_le.mpr ⟨by linarith, ?_⟩)
        nlinarith [pow_le_pow_left₀ (add_nonneg ha hb) hs 2]
      · have hf : F.re = -(2 - (a-b)^2/2 - (a+b)^2/4)/16 := by
          norm_num [F, pow_succ, hu, hv, hi, hj]
          ring
        apply le_trans _ (Complex.abs_re_le_norm F)
        apply le_trans _ (neg_le_abs F.re)
        nlinarith [pow_le_pow_left₀ (add_nonneg ha hb) hs 2]
    · apply lt_max_of_lt_right
      apply cubic_bound diam_nonneg (by linarith : 0 < ‖G‖)
      apply horizontal_cube (not_le.mp hs).le (by unfold a b; linarith) diam_nonneg _ hg'
      rcases le_total A.re 0 with hr' | hr'
      · rw [abs_of_nonpos hr'] at hD
        left; linarith
      · rw [abs_of_nonneg hr'] at hD
        right; linarith
