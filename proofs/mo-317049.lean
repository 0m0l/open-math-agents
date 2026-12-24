import OMAStatements.S_mo_317049
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #186581 by xor2k.

namespace OMA.P317049

open UpperHalfPlane Real


lemma ptolemy (o x y z : ℍ) :
    Real.sinh (dist o y / 2) * Real.sinh (dist x z / 2) ≤
      Real.sinh (dist o x / 2) * Real.sinh (dist y z / 2) +
        Real.sinh (dist o z / 2) * Real.sinh (dist x y / 2) := by
  simp only [sinh_half_dist]
  have hpos : ∀ a b : ℍ, 0 < 2 * √(a.im * b.im) := fun a b => by
    have := a.im_pos; have := b.im_pos; positivity
  have key : ∀ a b c d : ℍ, (dist (a : ℂ) b / (2 * √(a.im * b.im))) *
      (dist (c : ℂ) d / (2 * √(c.im * d.im))) =
      dist (a : ℂ) b * dist (c : ℂ) d / (4 * √(o.im * x.im * y.im * z.im)) →  True := by
    intros; trivial
  have hD : 0 < √(o.im * x.im * y.im * z.im) := by
    have := o.im_pos; have := x.im_pos; have := y.im_pos; have := z.im_pos; positivity
  have e : ∀ a b c d : ℍ, √(a.im * b.im) * √(c.im * d.im) = √(a.im * b.im * (c.im * d.im)) :=
    fun a b c d => (Real.sqrt_mul (by have := a.im_pos; have := b.im_pos; positivity) _).symm
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm]
  have h1 : 2 * √(o.im * y.im) * (2 * √(x.im * z.im)) = 4 * √(o.im * x.im * y.im * z.im) := by
    rw [mul_mul_mul_comm, e]; ring_nf
  have h2 : 2 * √(o.im * x.im) * (2 * √(y.im * z.im)) = 4 * √(o.im * x.im * y.im * z.im) := by
    rw [mul_mul_mul_comm, e]; ring_nf
  have h3 : 2 * √(o.im * z.im) * (2 * √(x.im * y.im)) = 4 * √(o.im * x.im * y.im * z.im) := by
    rw [mul_mul_mul_comm, e]; ring_nf
  rw [h1, h2, h3, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [Complex.dist_eq]
  have : ((o : ℂ) - y) * (x - z) = (o - x) * (y - z) + (o - z) * (x - y) := by ring
  rw [← norm_mul, ← norm_mul, ← norm_mul, this]
  exact norm_add_le _ _

lemma sinh_le_exp (t : ℝ) : Real.sinh t ≤ Real.exp t / 2 := by
  rw [Real.sinh_eq]; have := Real.exp_pos (-t); linarith

lemma exp_le_sinh (t : ℝ) (h : 2 ≤ Real.exp t) : Real.exp t / 4 ≤ Real.sinh t := by
  rw [Real.sinh_eq, Real.exp_neg]
  have hp := Real.exp_pos t
  have : (Real.exp t)⁻¹ ≤ Real.exp t / 4 := by
    rw [inv_le_iff_one_le_mul₀ hp]; nlinarith
  linarith

lemma four_point (o x y z : ℍ) :
    dist o y + dist x z ≤ max (dist o x + dist y z) (dist o z + dist x y) + 2 * Real.log 8 := by
  have hl : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hl4 : Real.log 4 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
  by_cases ha : 2 ≤ Real.exp (dist o y / 2)
  · by_cases hb : 2 ≤ Real.exp (dist x z / 2)
    · have hp := ptolemy o x y z
      have h1 := exp_le_sinh _ ha
      have h2 := exp_le_sinh _ hb
      have h3 := sinh_le_exp (dist o x / 2)
      have h4 := sinh_le_exp (dist y z / 2)
      have h5 := sinh_le_exp (dist o z / 2)
      have h6 := sinh_le_exp (dist x y / 2)
      have hs : ∀ a b : ℍ, 0 ≤ Real.sinh (dist a b / 2) := fun a b =>
        Real.sinh_nonneg_iff.2 (by have := dist_nonneg (x := a) (y := b); linarith)
      set M := max (dist o x + dist y z) (dist o z + dist x y)
      have hM1 : Real.exp (dist o x / 2) * Real.exp (dist y z / 2) ≤ Real.exp (M / 2) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.2; have := le_max_left (dist o x + dist y z) (dist o z + dist x y); linarith
      have hM2 : Real.exp (dist o z / 2) * Real.exp (dist x y / 2) ≤ Real.exp (M / 2) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.2; have := le_max_right (dist o x + dist y z) (dist o z + dist x y); linarith
      have hA : Real.exp (dist o y / 2) * Real.exp (dist x z / 2) ≤ 8 * Real.exp (M / 2) := by
        have e1 : Real.exp (dist o y / 2) / 4 * (Real.exp (dist x z / 2) / 4) ≤
            Real.sinh (dist o y / 2) * Real.sinh (dist x z / 2) :=
          mul_le_mul h1 h2 (by positivity) (hs _ _)
        have e2 : Real.sinh (dist o x / 2) * Real.sinh (dist y z / 2) ≤
            Real.exp (dist o x / 2) / 2 * (Real.exp (dist y z / 2) / 2) :=
          mul_le_mul h3 h4 (hs _ _) (by positivity)
        have e3 : Real.sinh (dist o z / 2) * Real.sinh (dist x y / 2) ≤
            Real.exp (dist o z / 2) / 2 * (Real.exp (dist x y / 2) / 2) :=
          mul_le_mul h5 h6 (hs _ _) (by positivity)
        nlinarith
      rw [← Real.exp_add, show (8 : ℝ) = Real.exp (Real.log 8) by rw [Real.exp_log (by norm_num)],
        ← Real.exp_add] at hA
      have := Real.exp_le_exp.1 hA
      linarith
    · push_neg at hb
      have hb' : dist x z / 2 < Real.log 2 := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact hb
      have hl2 : Real.log 2 * 2 = Real.log 4 := by
        rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
      have t1 := dist_triangle o x y
      have t2 := dist_triangle x z y
      have := le_max_left (dist o x + dist y z) (dist o z + dist x y)
      have := dist_comm z y
      linarith
  · push_neg at ha
    have ha' : dist o y / 2 < Real.log 2 := by
      rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]; exact ha
    have hl2 : Real.log 2 * 2 = Real.log 4 := by
      rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
    have t1 := dist_triangle x o z
    have t2 := dist_triangle o y z
    have := le_max_left (dist o x + dist y z) (dist o z + dist x y)
    have := dist_comm x o
    linarith

/-- unit speed parametrisation of the semicircle with centre c and radius r -/
noncomputable def semi (c r : ℝ) (hr : 0 < r) (t : ℝ) : ℍ :=
  UpperHalfPlane.mk ⟨c + r * Real.tanh t, r / Real.cosh t⟩ (by
    show 0 < r / Real.cosh t
    exact div_pos hr (Real.cosh_pos t))

lemma cosh_eq_imp (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Real.cosh a = Real.cosh b) : a = b := by
  rcases lt_trichotomy a b with h1 | h1 | h1
  · exact absurd h (ne_of_lt (Real.cosh_lt_cosh.2 (by rw [abs_of_nonneg ha, abs_of_nonneg hb]; exact h1)))
  · exact h1
  · exact absurd h (ne_of_gt (Real.cosh_lt_cosh.2 (by rw [abs_of_nonneg ha, abs_of_nonneg hb]; exact h1)))

lemma dist_semi (c r : ℝ) (hr : 0 < r) (a b : ℝ) :
    dist (semi c r hr a) (semi c r hr b) = |a - b| := by
  apply cosh_eq_imp _ _ dist_nonneg (abs_nonneg _)
  rw [Real.cosh_abs, cosh_dist, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  have ca := Real.cosh_pos a
  have cb := Real.cosh_pos b
  have hsa := Real.cosh_sq a
  have hsb := Real.cosh_sq b
  simp only [semi, UpperHalfPlane.coe_mk, UpperHalfPlane.im, Complex.sub_re, Complex.sub_im,
    Real.tanh_eq_sinh_div_cosh, Real.cosh_sub]
  field_simp
  linear_combination (-(r ^ 2 * Real.cosh b ^ 2)) * hsa + (-(r ^ 2 * Real.cosh a ^ 2)) * hsb

lemma semi_eq (c r : ℝ) (hr : 0 < r) (z : ℍ) (hz : (z.re - c) ^ 2 + z.im ^ 2 = r ^ 2) :
    semi c r hr (Real.arsinh ((z.re - c) / z.im)) = z := by
  have hy := z.im_pos
  have hc : Real.cosh (Real.arsinh ((z.re - c) / z.im)) = r / z.im := by
    rw [Real.cosh_arsinh]
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp
    linear_combination hz
  apply UpperHalfPlane.ext
  apply Complex.ext
  · show c + r * Real.tanh _ = z.re
    rw [Real.tanh_eq_sinh_div_cosh, hc, Real.sinh_arsinh]
    field_simp
    ring
  · show r / Real.cosh _ = z.im
    rw [hc]
    field_simp

lemma geod (z w : ℍ) : ∃ p : ℝ → ℍ, p 0 = z ∧ p (dist z w) = w ∧
    ∀ a b : ℝ, dist (p a) (p b) = |a - b| := by
  by_cases hre : z.re = w.re
  · set u := Real.log z.im
    set v := Real.log w.im
    have hd : dist z w = |u - v| := by
      rw [UpperHalfPlane.dist_of_re_eq hre, Real.dist_eq]
    set σ : ℝ := if u ≤ v then 1 else -1
    refine ⟨fun t => UpperHalfPlane.mk ⟨z.re, Real.exp (u + σ * t)⟩ (Real.exp_pos _), ?_, ?_, ?_⟩
    · apply UpperHalfPlane.ext; apply Complex.ext
      · rfl
      · show Real.exp (u + σ * 0) = z.im
        rw [mul_zero, add_zero, Real.exp_log z.im_pos]
    · apply UpperHalfPlane.ext; apply Complex.ext
      · exact hre
      · show Real.exp (u + σ * dist z w) = w.im
        rw [hd]
        have : u + σ * |u - v| = v := by
          by_cases h : u ≤ v
          · simp only [σ, if_pos h]; rw [abs_of_nonpos (by linarith)]; ring
          · simp only [σ, if_neg h]; rw [abs_of_pos (by linarith)]; ring
        rw [this, Real.exp_log w.im_pos]
    · intro a b
      have := (UpperHalfPlane.isometry_vertical_line z.re).dist_eq (u + σ * a) (u + σ * b)
      rw [this, Real.dist_eq]
      have hσ : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
      rw [show u + σ * a - (u + σ * b) = σ * (a - b) by ring, abs_mul, hσ, one_mul]
  · set c := (z.re ^ 2 + z.im ^ 2 - w.re ^ 2 - w.im ^ 2) / (2 * (z.re - w.re))
    have hne : z.re - w.re ≠ 0 := sub_ne_zero.2 hre
    have hzw : (z.re - c) ^ 2 + z.im ^ 2 = (w.re - c) ^ 2 + w.im ^ 2 := by
      simp only [c]; field_simp; ring
    set r := Real.sqrt ((z.re - c) ^ 2 + z.im ^ 2)
    have hr : 0 < r := Real.sqrt_pos.2 (by have := z.im_pos; positivity)
    have hz : (z.re - c) ^ 2 + z.im ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hw : (w.re - c) ^ 2 + w.im ^ 2 = r ^ 2 := hzw ▸ hz
    set a0 := Real.arsinh ((z.re - c) / z.im)
    set b0 := Real.arsinh ((w.re - c) / w.im)
    have ez := semi_eq c r hr z hz
    have ew := semi_eq c r hr w hw
    have hd : dist z w = |a0 - b0| := by
      rw [← ez, ← ew, dist_semi]
    set σ : ℝ := if a0 ≤ b0 then 1 else -1
    refine ⟨fun t => semi c r hr (a0 + σ * t), ?_, ?_, ?_⟩
    · simp only [mul_zero, add_zero]; exact ez
    · show semi c r hr (a0 + σ * dist z w) = w
      have : a0 + σ * dist z w = b0 := by
        rw [hd]
        by_cases h : a0 ≤ b0
        · simp only [σ, if_pos h]; rw [abs_of_nonpos (by linarith)]; ring
        · simp only [σ, if_neg h]; rw [abs_of_pos (by linarith)]; ring
      rw [this]; exact ew
    · intro a b
      rw [dist_semi]
      have hσ : |σ| = 1 := by simp only [σ]; split_ifs <;> simp
      rw [show a0 + σ * a - (a0 + σ * b) = σ * (a - b) by ring, abs_mul, hσ, one_mul]

def HS : Type := ℍ

noncomputable instance : MetricSpace HS where
  dist a b := 2 * dist (show ℍ from a) (show ℍ from b)
  dist_self a := by
    exact mul_eq_zero_of_right 2 (dist_self (show ℍ from a))
  dist_comm a b := by rw [dist_comm]
  dist_triangle a b c := by
    have := dist_triangle (show ℍ from a) (show ℍ from b) (show ℍ from c)
    linarith
  eq_of_dist_eq_zero {a b} h := by
    change 2 * @dist ℍ _ a b = 0 at h
    exact (@dist_eq_zero ℍ _ a b).1 (by linarith)

lemma hs_dist (a b : HS) : dist a b = 2 * dist (show ℍ from a) (show ℍ from b) := rfl

def toHS (z : ℍ) : HS := z

lemma hs_dist' (a b : ℍ) : dist (toHS a) (toHS b) = 2 * dist a b := rfl

noncomputable def ray (n : ℕ) (v : ℝ) : ℍ :=
  UpperHalfPlane.mk ⟨Real.sqrt ((n : ℝ) ^ 2 - 1) * Real.exp v, Real.exp v⟩ (Real.exp_pos v)

lemma sinh_nat_mul (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : (n : ℝ) * Real.sinh x ≤ Real.sinh (n * x) := by
  induction n with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [show ((m : ℝ) + 1) * x = m * x + x by ring, Real.sinh_add]
    have h1 : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.2 hx
    have h2 : 1 ≤ Real.cosh x := Real.one_le_cosh x
    have h3 : 1 ≤ Real.cosh (m * x) := Real.one_le_cosh _
    have h4 : 0 ≤ Real.sinh (m * x) := Real.sinh_nonneg_iff.2 (by positivity)
    nlinarith

lemma ray_sinh (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) :
    Real.sinh (dist (ray n a) (ray n b) / 2) = n * Real.sinh (|a - b| / 2) := by
  rw [sinh_half_dist]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk : Real.sqrt ((n : ℝ) ^ 2 - 1) ^ 2 = (n : ℝ) ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hd : dist ((ray n a : ℍ) : ℂ) (ray n b) = n * |Real.exp a - Real.exp b| := by
    rw [Complex.dist_eq]
    rw [show ((n : ℝ) * |Real.exp a - Real.exp b|) = Real.sqrt (((n : ℝ) * |Real.exp a - Real.exp b|) ^ 2)
      from (Real.sqrt_sq (by positivity)).symm]
    rw [Complex.norm_def]
    congr 1
    rw [Complex.normSq_apply]
    simp only [ray, UpperHalfPlane.coe_mk, Complex.sub_re, Complex.sub_im]
    rw [mul_pow, sq_abs]
    linear_combination (Real.exp a - Real.exp b) ^ 2 * hk
  rw [hd]
  simp only [ray, UpperHalfPlane.im, UpperHalfPlane.coe_mk]
  have he : √(Real.exp a * Real.exp b) = Real.exp ((a + b) / 2) := by
    rw [← Real.exp_add, show a + b = (a + b) / 2 + (a + b) / 2 by ring, Real.exp_add,
      Real.sqrt_mul_self (le_of_lt (Real.exp_pos _))]
    ring_nf
  rw [he]
  have hp := Real.exp_pos ((a + b) / 2)
  rcases le_total a b with h | h
  · have e1 : Real.exp b = Real.exp ((a + b) / 2) * Real.exp ((b - a) / 2) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp a = Real.exp ((a + b) / 2) * Real.exp (-((b - a) / 2)) := by
      rw [← Real.exp_add]; ring_nf
    rw [abs_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 h)), abs_of_nonpos (by linarith : a - b ≤ 0),
      neg_sub, Real.sinh_eq, e1, e2]
    field_simp
    ring
  · have e1 : Real.exp a = Real.exp ((a + b) / 2) * Real.exp ((a - b) / 2) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp b = Real.exp ((a + b) / 2) * Real.exp (-((a - b) / 2)) := by
      rw [← Real.exp_add]; ring_nf
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 h)), abs_of_nonneg (by linarith : 0 ≤ a - b),
      Real.sinh_eq, e1, e2]
    field_simp

lemma ray_le (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) : dist (ray n a) (ray n b) ≤ n * |a - b| := by
  have h := ray_sinh n hn a b
  have h2 := sinh_nat_mul n (|a - b| / 2) (by positivity)
  have : dist (ray n a) (ray n b) / 2 ≤ n * (|a - b| / 2) := by
    rw [← Real.sinh_le_sinh, h]; exact h2
  linarith

lemma ray_ge (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) : |a - b| ≤ dist (ray n a) (ray n b) := by
  have h := ray_sinh n hn a b
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ Real.sinh (|a - b| / 2) := Real.sinh_nonneg_iff.2 (by positivity)
  have : |a - b| / 2 ≤ dist (ray n a) (ray n b) / 2 := by
    rw [← Real.sinh_le_sinh, h]; nlinarith
  linarith

lemma ray_lower (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) (hab : 2 ≤ Real.exp (|a - b| / 2)) :
    Real.log n + |a - b| / 2 - Real.log 2 ≤ dist (ray n a) (ray n b) / 2 := by
  have h := ray_sinh n hn a b
  have h1 := exp_le_sinh _ hab
  have h2 := sinh_le_exp (dist (ray n a) (ray n b) / 2)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.exp_le_exp, Real.exp_sub, Real.exp_add, Real.exp_log hn', Real.exp_log (by norm_num)]
  rw [h] at h2
  have := mul_le_mul_of_nonneg_left h1 hn'.le
  rw [div_le_iff₀ (by norm_num)]
  nlinarith

lemma ray_upper (n : ℕ) (hn : 1 ≤ n) (a b : ℝ) :
    dist (ray n a) (ray n b) / 2 ≤ Real.log 2 + Real.log n + |a - b| / 2 := by
  have h := ray_sinh n hn a b
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set D := dist (ray n a) (ray n b) / 2
  have hD : 0 ≤ D := by have := dist_nonneg (x := ray n a) (y := ray n b); simp only [D]; linarith
  have e1 : Real.exp D ≤ 2 * Real.sinh D + 1 := by
    rw [Real.sinh_eq]
    have : Real.exp (-D) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    linarith
  have e2 := sinh_le_exp (|a - b| / 2)
  have e3 : 1 ≤ Real.exp (|a - b| / 2) := Real.one_le_exp (by positivity)
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num),
    Real.exp_log (by linarith)]
  rw [h] at e1
  nlinarith

end OMA.P317049

namespace OMA.P317049
lemma gp_aux (ox oy oz xy yz xz δ : ℝ) (h : oy + xz ≤ max (ox + yz) (oz + xy) + 2 * δ) :
    min ((2 * ox + 2 * oy - 2 * xy) / 2) ((2 * oy + 2 * oz - 2 * yz) / 2) - 2 * δ ≤
      (2 * ox + 2 * oz - 2 * xz) / 2 := by
  rcases le_total (ox + yz) (oz + xy) with hm | hm
  · rw [max_eq_right hm] at h
    have := min_le_left ((2 * ox + 2 * oy - 2 * xy) / 2) ((2 * oy + 2 * oz - 2 * yz) / 2)
    linarith
  · rw [max_eq_left hm] at h
    have := min_le_right ((2 * ox + 2 * oy - 2 * xy) / 2) ((2 * oy + 2 * oz - 2 * yz) / 2)
    linarith
end OMA.P317049

theorem OMA.solution : type_of% @OMA.S_mo_317049.main := by
  open OMA.P317049 OMA.S_mo_317049 UpperHalfPlane in
  intro h
  have hdX : ∀ a b : ℍ, dist (ULift.up (toHS a) : ULift HS) (ULift.up (toHS b)) = 2 * dist a b :=
    fun a b => rfl
  have geoX : IsGeodesic (ULift HS) := by
    intro x y
    obtain ⟨q, hq0, hq1, hq⟩ := geod x.down y.down
    refine ⟨fun t => ULift.up (toHS (q (t / 2))), ?_, ?_, ?_⟩
    · simp only [zero_div, hq0]; rfl
    · show ULift.up (toHS (q (2 * dist (show ℍ from x.down) (show ℍ from y.down) / 2))) = y
      rw [mul_div_cancel_left₀ _ two_ne_zero, hq1]; rfl
    · intro a _ b _
      rw [hdX, hq]
      rw [show a / 2 - b / 2 = (a - b) / 2 by ring, abs_div, abs_two]
      ring
  have hypX : IsGromovHyperbolic (ULift HS) := by
    refine ⟨2 * Real.log 8, by positivity, ?_⟩
    intro o x y z
    have h4 := four_point o.down x.down y.down z.down
    have e : ∀ a b : ULift HS, dist a b = 2 * dist (show ℍ from a.down) (show ℍ from b.down) :=
      fun a b => rfl
    have := gp_aux _ _ _ _ _ _ _ h4
    simp only [gromovProduct]
    rw [e o x, e o y, e x y, e o z, e y z, e x z]
    exact this
  obtain ⟨A, B, hA, hB, hAB⟩ := h (ULift HS) geoX hypX
  obtain ⟨n, hn⟩ := exists_nat_gt (max 2 ((134 + B) / (2 * A)))
  have hn2 : (2 : ℝ) < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hnB : (134 + B) / (2 * A) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ n)
  have hnpos : (0 : ℝ) < n := by linarith
  set L : ℝ := (n : ℝ) ^ 2 with hL
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; ring
  let x : ULift HS := ULift.up (toHS (ray n 0))
  let y : ULift HS := ULift.up (toHS (ray n L))
  have hxy := hAB x y
  have hdxy : 2 * L ≤ dist x y := by
    show 2 * L ≤ 2 * dist (ray n 0) (ray n L)
    have := ray_ge n hn1 0 L
    rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)] at this
    linarith
  let p : ℝ → ULift HS := fun t => ULift.up (toHS (ray n (t / (2 * n))))
  set T : ℝ := 2 * n * L with hT
  have hTpos : 0 ≤ T := by positivity
  have hpL : LipschitzWith 1 p := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    show 2 * dist (ray n (a / (2 * n))) (ray n (b / (2 * n))) ≤ (1 : NNReal) * dist a b
    have := ray_le n hn1 (a / (2 * n)) (b / (2 * n))
    rw [show a / (2 * n) - b / (2 * n) = (a - b) / (2 * n) by ring, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * n)] at this
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have e : (n : ℝ) * (|a - b| / (2 * n)) = |a - b| / 2 := by field_simp
    linarith
  have hpc : Continuous p := hpL.continuous
  set f : ℝ → ℝ := fun t => Real.exp (-gromovProduct (p t) x y) with hf
  have hfc : Continuous f := by
    simp only [hf, gromovProduct]
    exact Real.continuous_exp.comp ((((hpc.dist continuous_const).add
      (hpc.dist continuous_const)).sub continuous_const).div_const 2).neg
  have hfi : ∀ a b, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b => hfc.intervalIntegrable a b
  have hgp : ∀ t, gromovProduct (p t) x y = dist (ray n (t / (2 * n))) (ray n 0) +
      dist (ray n (t / (2 * n))) (ray n L) - dist (ray n 0) (ray n L) := by
    intro t
    show (2 * dist (ray n (t / (2 * n))) (ray n 0) + 2 * dist (ray n (t / (2 * n))) (ray n L)
      - 2 * dist (ray n 0) (ray n L)) / 2 = _
    ring
  have hf1 : ∀ t, f t ≤ 1 := by
    intro t
    simp only [hf]
    rw [Real.exp_le_one_iff, neg_nonpos, hgp]
    have := dist_triangle (ray n 0) (ray n (t / (2 * n))) (ray n L)
    rw [dist_comm (ray n 0) (ray n (t / (2 * n)))] at this
    linarith
  set t1 : ℝ := 2 * n * Real.log 4 with ht1
  have ht1pos : 0 ≤ t1 := by rw [ht1, hlog4]; positivity
  have ht1T : t1 ≤ T - t1 := by
    rw [ht1, hT, hL, hlog4]
    nlinarith
  have hmid : ∀ t ∈ Set.Icc t1 (T - t1), f t ≤ 64 / (n : ℝ) ^ 2 := by
    rintro t ⟨ha, hb⟩
    set v := t / (2 * n) with hv
    have hv1 : Real.log 4 ≤ v := by rw [hv, le_div_iff₀ (by positivity)]; linarith
    have hv2 : v ≤ L - Real.log 4 := by
      rw [hv, div_le_iff₀ (by positivity)]
      have : T - t1 = 2 * n * (L - Real.log 4) := by rw [hT, ht1]; ring
      linarith
    have e2 : ∀ w : ℝ, Real.log 4 ≤ w → 2 ≤ Real.exp (w / 2) := by
      intro w hw
      have : Real.log 2 ≤ w / 2 := by linarith
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (w / 2) := Real.exp_le_exp.2 this
    have l1 := ray_lower n hn1 v 0 (by rw [sub_zero, abs_of_nonneg (by linarith)]; exact e2 v hv1)
    have l2 := ray_lower n hn1 v L (by
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; exact e2 _ (by linarith))
    have u1 := ray_upper n hn1 0 L
    rw [sub_zero, abs_of_nonneg (by linarith)] at l1
    rw [abs_sub_comm, abs_of_nonneg (by linarith)] at l2
    rw [zero_sub, abs_neg, abs_of_nonneg (by positivity)] at u1
    have hprod : 2 * Real.log n - 6 * Real.log 2 ≤ gromovProduct (p t) x y := by
      rw [hgp]; linarith
    simp only [hf]
    calc Real.exp (-gromovProduct (p t) x y) ≤ Real.exp (-(2 * Real.log n - 6 * Real.log 2)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 64 / (n : ℝ) ^ 2 := by
          rw [show -(2 * Real.log n - 6 * Real.log 2) = 6 * Real.log 2 - 2 * Real.log n by ring,
            Real.exp_sub, ← Real.log_rpow (by norm_num), ← Real.log_rpow hnpos,
            Real.exp_log (by positivity), Real.exp_log (by positivity)]
          norm_num
  have hint : ∫ t in (0 : ℝ)..T, f t ≤ 134 * n := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hfi 0 t1) (hfi t1 T),
      ← intervalIntegral.integral_add_adjacent_intervals (hfi t1 (T - t1)) (hfi (T - t1) T)]
    have i1 : ∫ t in (0 : ℝ)..t1, f t ≤ t1 := by
      have := intervalIntegral.integral_mono_on (g := fun _ : ℝ => (1 : ℝ)) ht1pos (hfi 0 t1)
        intervalIntegrable_const (fun t _ => hf1 t)
      simpa using this
    have i3 : ∫ t in (T - t1)..T, f t ≤ t1 := by
      have := intervalIntegral.integral_mono_on (g := fun _ : ℝ => (1 : ℝ)) (by linarith) (hfi (T - t1) T)
        intervalIntegrable_const (fun t _ => hf1 t)
      simp at this
      linarith
    have i2 : ∫ t in t1..(T - t1), f t ≤ (T - t1 - t1) * (64 / (n : ℝ) ^ 2) := by
      have := intervalIntegral.integral_mono_on (g := fun _ : ℝ => 64 / (n : ℝ) ^ 2) ht1T (hfi t1 (T - t1))
        intervalIntegrable_const hmid
      simp at this
      rw [mul_div_assoc] at this
      exact this
    have hb2 : (T - t1 - t1) * (64 / (n : ℝ) ^ 2) ≤ 128 * n := by
      have : T * (64 / (n : ℝ) ^ 2) = 128 * n := by rw [hT, hL]; field_simp; ring
      have h64 : 0 ≤ 64 / (n : ℝ) ^ 2 := by positivity
      nlinarith
    have hb1 : t1 ≤ 3 * n := by rw [ht1, hlog4]; nlinarith
    linarith
  have hinf : weightedPathInf x y ≤ 134 * n := by
    have hmem : (∫ t in (0 : ℝ)..T, Real.exp (-gromovProduct (p t) x y)) ∈
        {r | ∃ (T : ℝ) (p : ℝ → ULift HS), 0 ≤ T ∧ p 0 = x ∧ p T = y ∧
          LipschitzOnWith 1 p (Set.Icc 0 T) ∧
          r = ∫ t in (0 : ℝ)..T, Real.exp (-gromovProduct (p t) x y)} := by
      refine ⟨T, p, hTpos, ?_, ?_, hpL.lipschitzOnWith, rfl⟩
      · show ULift.up (toHS (ray n (0 / (2 * n)))) = x
        rw [zero_div]
      · show ULift.up (toHS (ray n (T / (2 * n)))) = y
        rw [hT, mul_div_cancel_left₀ _ (by positivity)]
    have hbdd : BddBelow {r | ∃ (T : ℝ) (p : ℝ → ULift HS), 0 ≤ T ∧ p 0 = x ∧ p T = y ∧
          LipschitzOnWith 1 p (Set.Icc 0 T) ∧
          r = ∫ t in (0 : ℝ)..T, Real.exp (-gromovProduct (p t) x y)} := by
      refine ⟨0, ?_⟩
      rintro r ⟨T', p', hT', -, -, -, rfl⟩
      exact intervalIntegral.integral_nonneg hT' (fun _ _ => (Real.exp_pos _).le)
    exact (csInf_le hbdd hmem).trans hint
  have hfin : 134 * (n : ℝ) + B < A * (2 * L) := by
    rw [div_lt_iff₀ (by positivity)] at hnB
    rw [hL]
    nlinarith
  have := hxy.trans hinf
  nlinarith
