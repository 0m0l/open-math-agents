import OMAStatements.S_croft_optimal_axis

/-!
# Croft common-axis conjecture for nested regular polygons

The argument uses projections on the outer side normals. Coprimality allows the
normal directions to be indexed by the ordered deviations of the nearest inner
vertices. At each of the two boundary orientations a secant bound gives a
feasible polygon, and a common three-normal certificate rules out all strictly
interior orientations by strict concavity of cosine. Equality at a boundary
orientation pins the centre to its common reflection axis.
-/

section

open Real Set
namespace Croft

private theorem sin_pos_freq {a x : ℝ} (ha : 0 < a) (hx : 0 < x) (hax : a*x < π) :
    0 < sin (a*x) := sin_pos_of_pos_of_lt_pi (mul_pos ha hx) hax

private theorem deriv_sin_freq (a x : ℝ) :
    HasDerivAt (fun t : ℝ => sin (a*t)) (a*cos (a*x)) x := by
  have h := (Real.hasDerivAt_sin (a*x)).comp x ((hasDerivAt_id x).const_mul a)
  simpa [Function.comp_def, mul_comm] using h

private theorem deriv_cos_freq (a x : ℝ) :
    HasDerivAt (fun t : ℝ => cos (a*t)) (-a*sin (a*x)) x := by
  have h := (Real.hasDerivAt_cos (a*x)).comp x ((hasDerivAt_id x).const_mul a)
  simpa [Function.comp_def, mul_comm, neg_mul, mul_neg] using h

private theorem sin_ratio_mono {a b x y : ℝ} (hb : 0 < b) (hba : b < a)
    (hx : 0 < x) (hxy : x < y) (hay : a*y < π) :
    sin (b*x) / sin (a*x) < sin (b*y) / sin (a*y) := by
  have ha : 0 < a := hb.trans hba
  have hpos : ∀ t ∈ Icc x y, 0 < sin (a*t) := by
    intro t ht
    apply sin_pos_freq ha (hx.trans_le ht.1)
    nlinarith [mul_le_mul_of_nonneg_left ht.2 ha.le]
  have hH : ∀ t > 0, a*t < π →
      0 < b*cos (b*t)*sin (a*t) - a*cos (a*t)*sin (b*t) := by
    intro t ht hat
    let H (z : ℝ) := b*cos (b*z)*sin (a*z) - a*cos (a*z)*sin (b*z)
    have Hd (z : ℝ) : HasDerivAt H ((a^2-b^2)*sin (b*z)*sin (a*z)) z := by
      have h := (((deriv_cos_freq b z).const_mul b).mul (deriv_sin_freq a z)).sub
        (((deriv_cos_freq a z).const_mul a).mul (deriv_sin_freq b z))
      change HasDerivAt (fun z : ℝ => b*cos (b*z)*sin (a*z)-a*cos (a*z)*sin (b*z)) _ z at h
      convert h using 1
      ring
    have Hc : Continuous H := by fun_prop
    obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope H
      (fun z => (a^2-b^2)*sin (b*z)*sin (a*z)) ht Hc.continuousOn
      (fun z _ => Hd z)
    have h0 : H 0 = 0 := by simp [H]
    rw [h0, sub_zero, sub_zero] at hz'
    have hza : a*z < π := by nlinarith [mul_lt_mul_of_pos_left hz.2 ha]
    have hzb : b*z < π := by nlinarith [mul_lt_mul_of_pos_right hba hz.1]
    have hsq : 0 < a^2-b^2 := by nlinarith [mul_pos (sub_pos.mpr hba) (add_pos ha hb)]
    have hh := mul_pos (mul_pos hsq (sin_pos_freq hb hz.1 hzb)) (sin_pos_freq ha hz.1 hza)
    have hh' : 0 < H t / t := hz' ▸ hh
    exact (div_pos_iff_of_pos_right ht).mp hh'
  let f (t : ℝ) := sin (b*t) / sin (a*t)
  have fc : ContinuousOn f (Icc x y) := by
    apply ContinuousOn.div <;> try fun_prop
    exact fun t ht => (hpos t ht).ne'
  have fd (t : ℝ) (ht : t ∈ Ioo x y) :
      HasDerivAt f ((b*cos (b*t)*sin (a*t) - a*cos (a*t)*sin (b*t)) / sin (a*t)^2) t := by
    have hh := (deriv_sin_freq b t).div (deriv_sin_freq a t) (hpos t ⟨ht.1.le,ht.2.le⟩).ne'
    change HasDerivAt f _ t at hh
    convert hh using 1
    ring
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f
    (fun t => (b*cos (b*t)*sin (a*t) - a*cos (a*t)*sin (b*t)) / sin (a*t)^2)
    hxy fc fd
  have hh := hH t (hx.trans ht.1) (by nlinarith [mul_lt_mul_of_pos_left ht.2 ha])
  have hq := div_pos hh (sq_pos_of_pos (hpos t ⟨ht.1.le,ht.2.le⟩))
  rw [he] at hq
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr hxy)).mp hq)

/-- A secant to the cosine graph with respect to another cosine majorizes all
 points outside its endpoints in the first half period, and also the later
 points until the slower cosine completes its half period. -/
theorem secant_bound {a b l u r s c : ℝ}
    (hb : 0 < b) (hba : b < a) (hl : 0 ≤ l) (hlu : l < u)
    (hau : a*u ≤ π) (hr : 0 ≤ r) (hbr : b*r ≤ π)
    (hs : 0 < s) (hL : cos (b*l) = c+s*cos (a*l))
    (hU : cos (b*u) = c+s*cos (a*u)) (hout : r ≤ l ∨ u ≤ r) :
    cos (b*r) ≤ c+s*cos (a*r) := by
  have ha : 0 < a := hb.trans hba
  let f (z : ℝ) := cos (b*z)-s*cos (a*z)-c
  let D (z : ℝ) := -b*sin (b*z)+s*a*sin (a*z)
  have hfd (z : ℝ) : HasDerivAt f (D z) z := by
    have h := ((deriv_cos_freq b z).sub ((deriv_cos_freq a z).const_mul s)).sub_const c
    change HasDerivAt f _ z at h
    convert h using 1
    dsimp [D]; ring
  have hfc : Continuous f := by fun_prop
  have hfl : f l = 0 := by dsimp [f]; linarith
  have hfu : f u = 0 := by dsimp [f]; linarith
  obtain ⟨w,hw,hwD⟩ := exists_hasDerivAt_eq_slope f D hlu hfc.continuousOn (fun z _ => hfd z)
  rw [hfl,hfu,sub_self,zero_div] at hwD
  have hw0 : 0 < w := hl.trans_lt hw.1
  have hwa : a*w < π := (mul_lt_mul_of_pos_left hw.2 ha).trans_le hau
  have hsaw := sin_pos_freq ha hw0 hwa
  have hratio (z : ℝ) (hz : 0 < z) (haz : a*z < π) :
      D z = a*sin (a*z)*(s-(b/a)*(sin (b*z)/sin (a*z))) := by
    dsimp [D]; have hs := (sin_pos_freq ha hz haz).ne'
    calc
      _ = -b*sin (b*z)+s*a*sin (a*z) := rfl
      _ = a*sin (a*z)*(s-(b/a)*(sin (b*z)/sin (a*z))) := by
        symm
        calc
          _ = a*sin (a*z)*s - (b/a*a)*(sin (b*z)/sin (a*z)*sin (a*z)) := by ring
          _ = _ := by rw [div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ hs]; ring
  have hwb : s = (b/a)*(sin (b*w)/sin (a*w)) := by
    rw [hratio w hw0 hwa] at hwD
    exact sub_eq_zero.mp ((mul_eq_zero.mp hwD).resolve_left (mul_ne_zero ha.ne' hsaw.ne'))
  have hsignL (z : ℝ) (hz : 0 < z) (hzw : z < w) : 0 < D z := by
    rw [hratio z hz ((mul_lt_mul_of_pos_left hzw ha).trans hwa)]
    have hh := mul_lt_mul_of_pos_left (sin_ratio_mono hb hba hz hzw hwa) (div_pos hb ha)
    exact mul_pos (mul_pos ha (sin_pos_freq ha hz ((mul_lt_mul_of_pos_left hzw ha).trans hwa))) (by linarith)
  have hsignU (z : ℝ) (hwz : w < z) (haz : a*z < π) : D z < 0 := by
    rw [hratio z (hw0.trans hwz) haz]
    have hh := mul_lt_mul_of_pos_left (sin_ratio_mono hb hba hw0 hwz haz) (div_pos hb ha)
    exact mul_neg_of_pos_of_neg (mul_pos ha (sin_pos_freq ha (hw0.trans hwz) haz)) (by linarith)
  have hafter (v : ℝ) (huv : u ≤ v) (hav : a*v ≤ π) : f v ≤ 0 := by
    rcases huv.eq_or_lt with he|he
    · simpa [← he] using le_of_eq hfu
    obtain ⟨z,hz,heq⟩ := exists_hasDerivAt_eq_slope f D he hfc.continuousOn (fun z _ => hfd z)
    have hd := hsignU z (hw.2.trans hz.1) ((mul_lt_mul_of_pos_left hz.2 ha).trans_le hav)
    rw [heq,hfu,sub_zero] at hd
    have hh := (div_lt_iff₀ (sub_pos.mpr he)).mp hd
    simpa using hh.le
  rcases hout with hrl|hur
  · rcases hrl.eq_or_lt with he|he
    · rw [he,hL]
    obtain ⟨z,hz,heq⟩ := exists_hasDerivAt_eq_slope f D he hfc.continuousOn (fun z _ => hfd z)
    have hd := hsignL z (hr.trans_lt hz.1) (hz.2.trans hw.1)
    rw [heq,hfl,zero_sub] at hd
    have hh := (div_pos_iff_of_pos_right (sub_pos.mpr he)).mp hd
    dsimp [f] at hh
    linarith
  · by_cases har : a*r ≤ π
    · have h := hafter r hur har
      dsimp [f] at h; linarith
    · let v := π/a
      have hav : a*v = π := by dsimp [v]; field_simp
      have huv : u ≤ v := by
        apply (le_div_iff₀ ha).2
        nlinarith
      have h := hafter v huv hav.le
      dsimp [f] at h
      rw [hav,cos_pi] at h
      have hv0 : 0 ≤ v := by dsimp [v]; positivity
      have hvr : v ≤ r := by
        dsimp [v]; apply (div_le_iff₀ ha).2; nlinarith
      have hcos := cos_le_cos_of_nonneg_of_le_pi (mul_nonneg hb.le hv0) hbr (mul_le_mul_of_nonneg_left hvr hb.le)
      have hmin := mul_le_mul_of_nonneg_left (neg_one_le_cos (a*r)) hs.le
      linarith

end Croft
end
section

open Real Set
namespace Croft

private theorem abs_sin_nat_multiple (x : ℝ) (k : ℕ) : |sin ((k:ℝ)*x)| ≤ k*|sin x| := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul,one_mul,sin_add]
    calc
      |sin ((k:ℝ)*x)*cos x+cos ((k:ℝ)*x)*sin x| ≤
          |sin ((k:ℝ)*x)*cos x|+|cos ((k:ℝ)*x)*sin x| := abs_add_le ..
      _ ≤ |sin ((k:ℝ)*x)|+|sin x| := by
        simp_rw [abs_mul]
        have h1 := mul_le_mul_of_nonneg_left (abs_cos_le_one x) (abs_nonneg (sin ((k:ℝ)*x)))
        have h2 := mul_le_mul_of_nonneg_right (abs_cos_le_one ((k:ℝ)*x)) (abs_nonneg (sin x))
        linarith
      _ ≤ ((k:ℝ)+1)*|sin x| := by nlinarith

private theorem sin_lower_small {x : ℝ} (hx : 0 ≤ x) (hxx : x ≤ π/5) : (9/10:ℝ)*x ≤ sin x := by
  have hp := Real.pi_lt_d2
  have hx2 : x^2 ≤ (3/5:ℝ) := by
    have hh : x ≤ (16/25:ℝ) := by linarith
    nlinarith [sq_nonneg x, mul_nonneg (sub_nonneg.mpr hh) (add_nonneg hx (by norm_num : (0:ℝ) ≤ 16/25))]
  nlinarith [sin_ge_sub_cube hx, mul_nonneg hx (sub_nonneg.mpr hx2)]

private theorem cos_odd_bound {h : ℝ} (hh0 : 0 ≤ π/2-h) (hh1 : π/2-h ≤ π)
    (k : ℕ) : -((2*k+1:ℕ):ℝ)*cos h ≤ cos (((2*k+1:ℕ):ℝ)*h) := by
  let z := π/2-h
  have hz : sin z = cos h := by simp [z, sin_pi_div_two_sub]
  have hs : 0 ≤ sin z := sin_nonneg_of_nonneg_of_le_pi hh0 hh1
  have ha := abs_sin_nat_multiple z (2*k+1)
  rw [abs_of_nonneg hs,hz] at ha
  have hc : |cos (((2*k+1:ℕ):ℝ)*h)| = |sin (((2*k+1:ℕ):ℝ)*z)| := by
    have he : (((2*k+1:ℕ):ℝ)*h) = π/2 - (((2*k+1:ℕ):ℝ)*z) + (k:ℝ)*π := by
      dsimp [z]; push_cast; ring
    rw [he, Real.cos_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, cos_pi_div_two_sub]
  rw [←hc] at ha
  linarith [neg_abs_le (cos (((2*k+1:ℕ):ℝ)*h))]

/-- Majorizing secant for the exceptional half-grid, when the second point is
 past the first half-period of the faster cosine. -/
theorem halfgrid_exception {h v s c : ℝ} (hh : π/3 < h) (hh' : h < π/2)
    (hv : 0 < v) (hs : 0 < s) (hc₁ : cos v = c+s*cos h)
    (hc₃ : cos (3*v) = c+s*cos (3*h))
    (k : ℕ) (hk : 2 ≤ k) (hkv : ((2*k+1:ℕ):ℝ)*v ≤ π/3) :
    cos (((2*k+1:ℕ):ℝ)*v) ≤ c+s*cos (((2*k+1:ℕ):ℝ)*h) := by
  have hπ := Real.pi_pos
  have hkh : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith,hh'⟩
  have hcos : cos h < 1/2 := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith) hh
  have hsin : 3/4 < sin h ^ 2 := by nlinarith [sin_sq_add_cos_sq h]
  have hdiff : cos h - cos (3*h) = 4*cos h*sin h^2 := by
    rw [cos_three_mul]; nlinarith [congrArg (fun x : ℝ => 4*cos h*x) (sin_sq_add_cos_sq h)]
  have hdiffv : cos v - cos (3*v) = 2*sin (2*v)*sin v := by
    rw [Real.cos_sub_cos]; ring_nf; simp [sin_neg]
  have hv2 : 2*v ≤ π/5 := by push_cast at hkv; nlinarith
  have hkv1 : (k:ℝ)*v ≤ π/5 := by push_cast at hkv; nlinarith
  have hkv2 : ((k:ℝ)+1)*v ≤ π/5 := by
    push_cast at hkv
    have hh := mul_nonneg (sub_nonneg.mpr hkh) hv.le
    nlinarith
  have hsin1 := sin_lower_small (show 0 ≤ (k:ℝ)*v by positivity) hkv1
  have hsin2 := sin_lower_small (show 0 ≤ ((k:ℝ)+1)*v by positivity) hkv2
  have hsinv1 := sin_le hv.le
  have hsinv2 := sin_le (show 0 ≤ 2*v by positivity)
  have hsinvpos := sin_pos_of_pos_of_lt_pi hv (by linarith)
  have hsin2vpos := sin_pos_of_pos_of_lt_pi (by positivity : 0 < 2*v) (by linarith)
  have hdiffkv : cos v - cos (((2*k+1:ℕ):ℝ)*v) =
      2*sin (((k:ℝ)+1)*v)*sin ((k:ℝ)*v) := by
    rw [Real.cos_sub_cos]
    push_cast
    rw [show (v + (2*(k:ℝ)+1)*v)/2 = ((k:ℝ)+1)*v by ring,
        show (v - (2*(k:ℝ)+1)*v)/2 = -((k:ℝ)*v) by ring, sin_neg]
    ring
  have hprod1 := mul_le_mul hsinv1 hsinv2 hsin2vpos.le hv.le
  have hprod2 := mul_le_mul hsin2 hsin1 (by positivity : 0 ≤ (9/10:ℝ)*((k:ℝ)*v))
    ((show 0 ≤ (9/10:ℝ)*(((k:ℝ)+1)*v) by positivity).trans hsin2)
  have hD : s*(4*cos h*sin h^2) = 2*sin (2*v)*sin v := by
    rw [← hdiff, ← hdiffv, hc₁, hc₃]; ring
  have hsc : 3*s*cos h ≤ 4*v^2 := by
    have hp' : 0 ≤ s*cos h := (mul_pos hs hp).le
    have hh0 := mul_le_mul_of_nonneg_left hsin.le hp'
    nlinarith [hD,hh0,hprod1]
  have hright := cos_odd_bound (by linarith : 0 ≤ π/2-h) (by linarith : π/2-h ≤ π) k
  have hsc2 : s*(cos h-cos (((2*k+1:ℕ):ℝ)*h)) ≤ (2*(k:ℝ)+2)*s*cos h := by
    push_cast at hright ⊢
    have hh := mul_le_mul_of_nonneg_left hright hs.le
    nlinarith
  have hbnd := mul_le_mul_of_nonneg_left hsc (show 0 ≤ (2*(k:ℝ)+2)/3 by positivity)
  have hvk : (2*(k:ℝ)+2)*s*cos h ≤ 2*sin (((k:ℝ)+1)*v)*sin ((k:ℝ)*v) := by
    have hh := mul_nonneg (sub_nonneg.mpr hkh) (show 0 ≤ ((k:ℝ)+1)*v^2 by positivity)
    nlinarith [hprod2]
  rw [← hdiffkv] at hvk
  linarith [hsc2.trans hvk]
end Croft
end
section

open Real Set
namespace Croft

/-- Existence of the interpolating secant, strictly positive intercept and slope. -/
theorem endpoint_secant {a b l u : ℝ} (hb : 0 < b) (hlu : l < u)
    (hl : 0 ≤ l) (hbu : b*u < π/2) (hx : 0 ≤ cos (a*l))
    (hy : cos (a*u) ≤ 0) (hxy : cos (a*u) < cos (a*l)) :
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧
      cos (b*l) = c+s*cos (a*l) ∧ cos (b*u) = c+s*cos (a*u) := by
  let s := (cos (b*l)-cos (b*u))/(cos (a*l)-cos (a*u))
  let c := cos (b*u)-s*cos (a*u)
  have h1 : 0 < cos (b*l)-cos (b*u) := by
    apply sub_pos.mpr
    exact cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg hb.le hl) (by linarith [Real.pi_pos]) (mul_lt_mul_of_pos_left hlu hb)
  have h2 : 0 < cos (a*l)-cos (a*u) := sub_pos.mpr hxy
  have hs : 0 < s := div_pos h1 h2
  have h3 : 0 < cos (b*u) := cos_pos_of_mem_Ioo
    ⟨by nlinarith [mul_nonneg hb.le (hl.trans hlu.le),Real.pi_pos], hbu⟩
  have hc : 0 < c := by dsimp [c]; nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le hy]
  have he : s*(cos (a*l)-cos (a*u)) = cos (b*l)-cos (b*u) := by
    dsimp [s]; exact div_mul_cancel₀ _ h2.ne'
  refine ⟨c,s,hc,hs,?_,?_⟩ <;> dsimp [c] <;> linarith [he]

/-- Dual weights cancel any two-dimensional translation. -/
theorem triangle_dual {x y z : ℝ} (hxy : 0 ≤ y-x) (hxy' : y-x ≤ π)
    (hyz : 0 ≤ z-y) (hyz' : z-y ≤ π) (hxz : π ≤ z-x) (hxz' : z-x ≤ 2*π)
    (hstrict : (0 < y-x ∧ y-x < π) ∨ (0 < z-y ∧ z-y < π)) :
    ∃ wx wy wz : ℝ, 0 ≤ wx ∧ 0 ≤ wy ∧ 0 ≤ wz ∧ wx+wy+wz=1 ∧
      wx*cos x+wy*cos y+wz*cos z=0 ∧ wx*sin x+wy*sin y+wz*sin z=0 := by
  let u := sin (z-y)
  let v := sin (x-z)
  let w := sin (y-x)
  have hu : 0 ≤ u := sin_nonneg_of_nonneg_of_le_pi hyz hyz'
  have hw : 0 ≤ w := sin_nonneg_of_nonneg_of_le_pi hxy hxy'
  have hv : 0 ≤ v := by
    dsimp [v]
    rw [show x-z = (x-z+2*π)-2*π by ring, Real.sin_sub_two_pi]
    exact sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have ht : 0 < u+v+w := by
    rcases hstrict with h|h
    · have : 0 < w := sin_pos_of_pos_of_lt_pi h.1 h.2
      linarith
    · have : 0 < u := sin_pos_of_pos_of_lt_pi h.1 h.2
      linarith
  have hc : u*cos x+v*cos y+w*cos z=0 := by dsimp [u,v,w]; simp_rw [sin_sub]; ring
  have hs : u*sin x+v*sin y+w*sin z=0 := by dsimp [u,v,w]; simp_rw [sin_sub]; ring
  refine ⟨u/(u+v+w),v/(u+v+w),w/(u+v+w),div_nonneg hu ht.le,div_nonneg hv ht.le,
    div_nonneg hw ht.le,?_,?_,?_⟩
  · field_simp [ht.ne']
  · field_simp [ht.ne'] <;> linarith
  · field_simp [ht.ne'] <;> linarith

/-- Strictly larger weighted support at every interior interpolation point. -/
theorem weighted_cos_interior {wx wy wz x y z d t : ℝ}
    (hwx : 0 ≤ wx) (hwy : 0 ≤ wy) (hwz : 0 ≤ wz) (hw : wx+wy+wz=1)
    (hd : 0 < d) (ht : 0 < t) (ht' : t < 1)
    (hx0 : x ∈ Icc (-(π/2)) (π/2)) (hx1 : x-d ∈ Icc (-(π/2)) (π/2))
    (hy0 : y ∈ Icc (-(π/2)) (π/2)) (hy1 : y-d ∈ Icc (-(π/2)) (π/2))
    (hz0 : z ∈ Icc (-(π/2)) (π/2)) (hz1 : z-d ∈ Icc (-(π/2)) (π/2)) :
    (1-t)*(wx*cos x+wy*cos y+wz*cos z)+
       t*(wx*cos (x-d)+wy*cos (y-d)+wz*cos (z-d)) <
    wx*cos (x-t*d)+wy*cos (y-t*d)+wz*cos (z-t*d) := by
  have hcos (v : ℝ) (hv0 : v ∈ Icc (-(π/2)) (π/2))
      (hv1 : v-d ∈ Icc (-(π/2)) (π/2)) :
      (1-t)*cos v+t*cos (v-d) < cos (v-t*d) := by
    have hh := strictConcaveOn_cos_Icc.2 hv0 hv1 (show v ≠ v-d by linarith)
      (sub_pos.mpr ht') ht (show 1-t+t=1 by ring)
    simp only [smul_eq_mul] at hh
    rw [show (1-t)*v+t*(v-d)=v-t*d by ring] at hh
    exact hh
  have hx := hcos x hx0 hx1
  have hy := hcos y hy0 hy1
  have hz := hcos z hz0 hz1
  have hx' := mul_le_mul_of_nonneg_left hx.le hwx
  have hy' := mul_le_mul_of_nonneg_left hy.le hwy
  have hz' := mul_le_mul_of_nonneg_left hz.le hwz
  by_cases hxpos : 0 < wx
  · nlinarith [mul_lt_mul_of_pos_left hx hxpos]
  by_cases hypos : 0 < wy
  · nlinarith [mul_lt_mul_of_pos_left hy hypos]
  have hzpos : 0 < wz := by linarith
  nlinarith [mul_lt_mul_of_pos_left hz hzpos]

end Croft
end
section

open Real Set
namespace Croft

/-- Majorizer for an endpoint on the integer grid. -/
theorem integer_endpoint {a b N : ℝ} (ha : 0 < a) (ha' : a < π) (hb : 0 < b) (hba : b < a)
    (hmul : b*N ≤ π/3) (μ : ℕ) (hl : a*μ ≤ π/2) (hu : π/2 ≤ a*((μ:ℝ)+1))
    (hN : (μ:ℝ)+1 ≤ N) (haU : a*((μ:ℝ)+1) ≤ π) :
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧
      cos (b*μ) = c+s*cos (a*μ) ∧ cos (b*((μ:ℝ)+1)) = c+s*cos (a*((μ:ℝ)+1)) ∧
      ∀ k : ℤ, |(k:ℝ)| ≤ N → cos (b*k) ≤ c+s*cos (a*k) := by
  have hbU : b*((μ:ℝ)+1) < π/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hN hb.le,Real.pi_pos]
  have hx : 0 ≤ cos (a*μ) := cos_nonneg_of_mem_Icc ⟨by have := mul_nonneg ha.le (Nat.cast_nonneg μ); linarith [Real.pi_pos],hl⟩
  have hy : cos (a*((μ:ℝ)+1)) ≤ 0 := by
    rw [←cos_pi_div_two]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) haU hu
  have hxy : cos (a*((μ:ℝ)+1)) < cos (a*μ) := by
    exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) haU (by nlinarith)
  obtain ⟨c,s,hc,hs,hL,hU⟩ := endpoint_secant hb (by linarith : (μ:ℝ)<(μ:ℝ)+1)
    (Nat.cast_nonneg μ) hbU hx hy hxy
  refine ⟨c,s,hc,hs,hL,hU,?_⟩
  intro k hk
  let d := |(k:ℝ)|
  have hgrid : d ≤ μ ∨ (μ:ℝ)+1 ≤ d := by
    have h : |k| ≤ (μ:ℤ) ∨ (μ:ℤ)+1 ≤ |k| := by omega
    dsimp [d]
    exact_mod_cast h
  have hd := abs_nonneg (k:ℝ)
  have hbd : b*d ≤ π := by nlinarith [mul_le_mul_of_nonneg_left hk hb.le,Real.pi_pos]
  have he := secant_bound hb hba (Nat.cast_nonneg μ) (by linarith : (μ:ℝ)<(μ:ℝ)+1)
    haU hd hbd hs hL hU hgrid
  have hcabs (f x : ℝ) (hf : 0 < f) : cos (f*|x|)=cos (f*x) := by
    rcases abs_cases x with ⟨hh,_⟩|⟨hh,_⟩
    · rw [hh]
    · rw [hh,mul_neg,cos_neg]
  simpa only [hcabs b _ hb,hcabs a _ ha] using he

/-- Majorizer for a half-integer grid, including the exceptional large a case. -/
theorem halfinteger_endpoint {a b N : ℝ} (ha : 0 < a) (ha' : a < π) (hb : 0 < b) (hba : b < a)
    (hmul : b*N ≤ π/3) (ν : ℕ) (hν : 1 ≤ ν)
    (hl : a*((ν:ℝ)-1/2) ≤ π/2) (hu : π/2 ≤ a*((ν:ℝ)+1/2))
    (hN : (ν:ℝ)+1/2 ≤ N) :
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧
      cos (b*((ν:ℝ)-1/2)) = c+s*cos (a*((ν:ℝ)-1/2)) ∧
      cos (b*((ν:ℝ)+1/2)) = c+s*cos (a*((ν:ℝ)+1/2)) ∧
      ∀ k : ℤ, |(k:ℝ)-1/2| ≤ N → cos (b*((k:ℝ)-1/2)) ≤ c+s*cos (a*((k:ℝ)-1/2)) := by
  have hνr : (1:ℝ) ≤ ν := by exact_mod_cast hν
  have hlo : 0 ≤ (ν:ℝ)-1/2 := by linarith
  have hbu : b*((ν:ℝ)+1/2) < π/2 := by
    nlinarith [mul_le_mul_of_nonneg_left hN hb.le,Real.pi_pos]
  have hx : 0 ≤ cos (a*((ν:ℝ)-1/2)) := cos_nonneg_of_mem_Icc ⟨by nlinarith [mul_nonneg ha.le hlo,Real.pi_pos],hl⟩
  have hu' : a*((ν:ℝ)+1/2) ≤ 3*π/2 := by nlinarith
  have hy : cos (a*((ν:ℝ)+1/2)) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hu (by linarith)
  by_cases hnormal : a*((ν:ℝ)+1/2) ≤ π
  · have hxy : cos (a*((ν:ℝ)+1/2)) < cos (a*((ν:ℝ)-1/2)) :=
      cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg ha.le hlo) hnormal (by nlinarith)
    obtain ⟨c,s,hc,hs,hL,hU⟩ := endpoint_secant hb (by linarith : (ν:ℝ)-1/2<(ν:ℝ)+1/2)
      hlo hbu hx hy hxy
    refine ⟨c,s,hc,hs,hL,hU,?_⟩
    intro k hk
    let d := |(k:ℝ)-1/2|
    have hgrid : d ≤ (ν:ℝ)-1/2 ∨ (ν:ℝ)+1/2 ≤ d := by
      by_cases hk0 : 1 ≤ k
      · have hk0r : (1:ℝ)≤k := by exact_mod_cast hk0
        dsimp [d]
        rw [abs_of_nonneg (by linarith : 0≤(k:ℝ)-1/2)]
        have hh : k ≤ ν ∨ (ν:ℤ)+1 ≤ k := by omega
        rcases hh with hh|hh
        · left; exact sub_le_sub_right (by exact_mod_cast hh) _
        · right; have hh' : (ν:ℝ)+1 ≤ k := by exact_mod_cast hh
          linarith
      · dsimp [d]
        have hk0r : (k:ℝ)≤0 := by exact_mod_cast (show k≤0 by omega)
        rw [abs_of_nonpos (by linarith : (k:ℝ)-1/2≤0)]
        have hh : 1-k ≤ ν ∨ (ν:ℤ)+1≤1-k := by omega
        rcases hh with hh|hh
        · left; have hh' : 1-(k:ℝ)≤ν := by exact_mod_cast hh
          linarith
        · right; have hh' : (ν:ℝ)+1≤1-(k:ℝ) := by exact_mod_cast hh
          linarith
    have hd := abs_nonneg ((k:ℝ)-1/2)
    have hbd : b*d ≤ π := by nlinarith [mul_le_mul_of_nonneg_left hk hb.le,Real.pi_pos]
    have he := secant_bound hb hba hlo (by linarith : (ν:ℝ)-1/2<(ν:ℝ)+1/2)
      hnormal hd hbd hs hL hU hgrid
    have hcabs (f x : ℝ) (hf : 0 < f) : cos (f*|x|)=cos (f*x) := by
      rcases abs_cases x with ⟨hh,_⟩|⟨hh,_⟩
      · rw [hh]
      · rw [hh,mul_neg,cos_neg]
    simpa only [hcabs b _ hb,hcabs a _ ha] using he
  · have hνeq : ν=1 := by
      by_contra h
      have hn : (2:ℝ) ≤ ν := by exact_mod_cast (show 2 ≤ ν by omega)
      have hA : a ≤ π/3 := by nlinarith [mul_le_mul_of_nonneg_left (show (3/2:ℝ) ≤ (ν:ℝ)-1/2 by linarith) ha.le]
      exact hnormal (by nlinarith)
    subst ν
    push_cast at *
    have hh : π/3<a/2 := by norm_num at hnormal; nlinarith
    have hx' : 0 < cos (a/2) := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩
    have hxy : cos (a*((1:ℝ)+1/2)) < cos (a*(1-1/2)) := by
      norm_num at *
      have hy' : cos (a*(3/2)) ≤ 0 := by convert hy using 2 <;> ring
      have hx'' : cos (a*(1/2))>0 := by convert hx' using 2 <;> ring
      linarith
    obtain ⟨c,s,hc,hs,hL,hU⟩ := endpoint_secant hb (by norm_num : (1:ℝ)-1/2<1+1/2)
      (by norm_num) hbu hx hy hxy
    refine ⟨c,s,hc,hs,hL,hU,?_⟩
    intro k hk
    let j := if 1≤k then (k-1).toNat else (-k).toNat
    have hj : |(k:ℝ)-1/2|=(j:ℝ)+1/2 := by
      by_cases h : 1≤k
      · have h' : (1:ℝ)≤k := by exact_mod_cast h
        dsimp [j]; rw [if_pos h,abs_of_nonneg (by linarith)]
        have h'' : ((k-1).toNat:ℤ)=k-1 := by omega
        have h''' : ((k-1).toNat:ℝ)=(k:ℝ)-1 := by exact_mod_cast h''
        linarith
      · have hk0r : (k:ℝ)≤0 := by exact_mod_cast (show k≤0 by omega)
        dsimp [j]; rw [if_neg h,abs_of_nonpos (by linarith : (k:ℝ)-1/2≤0)]
        have h'' : ((-k).toNat:ℤ)= -k := by omega
        have h''' : ((-k).toNat:ℝ)=-(k:ℝ) := by exact_mod_cast h''
        linarith
    have hq (f : ℝ) (hf : 0 < f) : cos (f*((k:ℝ)-1/2))=cos (f*((j:ℝ)+1/2)) := by
      rw [←cos_abs,abs_mul,abs_of_pos hf,hj]
    rw [hq b hb,hq a ha]
    rcases Nat.eq_zero_or_pos j with h|h
    · rw [h]; norm_num at hL ⊢; exact hL.le
    by_cases h1 : j=1
    · rw [h1]; norm_num at hU ⊢; exact hU.le
    have hj2 : 2 ≤ j := by omega
    have hp1 : cos (b/2)=c+s*cos (a/2) := by convert hL using 2 <;> ring
    have hp2 : cos (3*(b/2))=c+s*cos (3*(a/2)) := by convert hU using 2 <;> ring
    have hkv : ((2*j+1:ℕ):ℝ)*(b/2)≤π/3 := by push_cast; rw [hj] at hk; nlinarith [mul_le_mul_of_nonneg_left hk hb.le]
    have hh' := halfgrid_exception hh (by linarith : a/2<π/2) (by positivity : 0<b/2) hs hp1 hp2 j hj2 hkv
    push_cast at hh'
    rw [show (2*(j:ℝ)+1)*(b/2)=b*((j:ℝ)+1/2) by ring,
      show (2*(j:ℝ)+1)*(a/2)=a*((j:ℝ)+1/2) by ring] at hh'
    exact hh'

end Croft
end
section

open Real Set
namespace Croft

/-- A common three-contact certificate at both endpoint angles. -/
theorem common_triple {a b N : ℝ} (ha : 0  <  a) (ha' : a  <  π) (hb : 0  <  b)
    (hba : b  <  a) (hbn : b*N  ≤  π/3) (μ ν : ℕ) (hν : 1  ≤  ν)
    (hνμ : ν=μ ∨ ν=μ+1) (h0l : a*μ ≤ π/2) (h0u : π/2 ≤ a*((μ:ℝ)+1))
    (h1l : a*((ν:ℝ)-1/2) ≤ π/2) (h1u : π/2 ≤ a*((ν:ℝ)+1/2))
    (hN0 : (μ:ℝ)+1 ≤ N) (hN1 : (ν:ℝ)+1/2 ≤ N) (haU : a*((μ:ℝ)+1) ≤ π) :
    ∃ (c0 s0 c1 s1 : ℝ), 0 < c0 ∧ 0 < s0 ∧ 0 < c1 ∧ 0 < s1 ∧
      cos (b*μ)=c0+s0*cos (a*μ) ∧ cos (b*((μ:ℝ)+1))=c0+s0*cos (a*((μ:ℝ)+1)) ∧
      cos (b*((ν:ℝ)-1/2))=c1+s1*cos (a*((ν:ℝ)-1/2)) ∧
      cos (b*((ν:ℝ)+1/2))=c1+s1*cos (a*((ν:ℝ)+1/2)) ∧
      (∀ k:ℤ, |(k:ℝ)| ≤ N → cos (b*k) ≤ c0+s0*cos (a*k)) ∧
      (∀ k:ℤ, |(k:ℝ)-1/2| ≤ N → cos (b*((k:ℝ)-1/2)) ≤ c1+s1*cos (a*((k:ℝ)-1/2))) ∧
      ∃ (i j k : ℤ) (u v w : ℝ),
        0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u+v+w=1 ∧
        |(i:ℝ)| ≤ N ∧ |(j:ℝ)| ≤ N ∧ |(k:ℝ)| ≤ N ∧
        |(i:ℝ)-1/2| ≤ N ∧ |(j:ℝ)-1/2| ≤ N ∧ |(k:ℝ)-1/2| ≤ N ∧
        u*cos (a*i)+v*cos (a*j)+w*cos (a*k)=0 ∧
        u*sin (a*i)+v*sin (a*j)+w*sin (a*k)=0 ∧
        u*cos (b*i)+v*cos (b*j)+w*cos (b*k)=c0 ∧
        u*cos (b*((i:ℝ)-1/2))+v*cos (b*((j:ℝ)-1/2))+w*cos (b*((k:ℝ)-1/2))=c1 := by
  obtain ⟨c0,s0,hc0,hs0,hL0,hU0,hgrid0⟩ :=
    integer_endpoint ha ha' hb hba hbn μ h0l h0u hN0 haU
  obtain ⟨c1,s1,hc1,hs1,hL1,hU1,hgrid1⟩ :=
    halfinteger_endpoint ha ha' hb hba hbn ν hν h1l h1u hN1
  refine ⟨c0,s0,c1,s1,hc0,hs0,hc1,hs1,hL0,hU0,hL1,hU1,hgrid0,hgrid1,?_⟩
  have hcalc (i j k : ℤ) (u v w : ℝ) (hw:u+v+w=1) (hco:u*cos (a*i)+v*cos (a*j)+w*cos (a*k)=0)
    (hsi:u*sin (a*i)+v*sin (a*j)+w*sin (a*k)=0)
    (h0i:cos (b*i)=c0+s0*cos (a*i)) (h0j:cos (b*j)=c0+s0*cos (a*j)) (h0k:cos (b*k)=c0+s0*cos (a*k))
    (h1i:cos (b*((i:ℝ)-1/2))=c1+s1*cos (a*((i:ℝ)-1/2)))
    (h1j:cos (b*((j:ℝ)-1/2))=c1+s1*cos (a*((j:ℝ)-1/2)))
    (h1k:cos (b*((k:ℝ)-1/2))=c1+s1*cos (a*((k:ℝ)-1/2))) :
    u*cos (b*i)+v*cos (b*j)+w*cos (b*k)=c0 ∧
    u*cos (b*((i:ℝ)-1/2))+v*cos (b*((j:ℝ)-1/2))+w*cos (b*((k:ℝ)-1/2))=c1 := by
    constructor
    · rw [h0i,h0j,h0k]
      linear_combination c0*hw+s0*hco
    · rw [h1i,h1j,h1k]
      simp_rw [mul_sub,cos_sub]
      linear_combination c1*hw+s1*cos (a*(1/2))*hco+s1*sin (a*(1/2))*hsi
  rcases hνμ with h|h
  · subst ν
    have hμ : (1:ℝ) ≤ μ := by exact_mod_cast hν
    let i : ℤ := -(μ:ℤ)
    let j : ℤ := μ
    let k : ℤ := (μ:ℤ)+1
    have hab : a*j-a*i=2*a*μ := by dsimp [i,j]; push_cast; ring
    have hbc : a*k-a*j=a := by dsimp [j,k]; push_cast; ring
    have hac : a*k-a*i=a*(2*(μ:ℝ)+1) := by dsimp [i,k]; push_cast; ring
    obtain ⟨u,v,w,hu,hv,hw,hsum,hco,hsi⟩ := triangle_dual (x:=a*i) (y:=a*j) (z:=a*k)
      (by rw [hab]; positivity) (by rw [hab]; linarith) (by rw [hbc]; positivity)
      (by rw [hbc]; linarith) (by rw [hac]; nlinarith) (by rw [hac]; nlinarith)
      (Or.inr (by rw [hbc]; exact ⟨ha,ha'⟩))
    have h0i:cos (b*i)=c0+s0*cos (a*i) := by dsimp [i]; push_cast; simpa [mul_neg,cos_neg] using hL0
    have h0j:cos (b*j)=c0+s0*cos (a*j) := by simpa [j] using hL0
    have h0k:cos (b*k)=c0+s0*cos (a*k) := by simpa [k] using hU0
    have h1i:cos (b*((i:ℝ)-1/2))=c1+s1*cos (a*((i:ℝ)-1/2)) := by
      dsimp [i]; push_cast
      rw [show -(μ:ℝ)-1/2= -((μ:ℝ)+1/2) by ring,mul_neg,cos_neg,mul_neg,cos_neg]
      exact hU1
    have h1j:cos (b*((j:ℝ)-1/2))=c1+s1*cos (a*((j:ℝ)-1/2)) := by simpa [j] using hL1
    have h1k:cos (b*((k:ℝ)-1/2))=c1+s1*cos (a*((k:ℝ)-1/2)) := by
      dsimp [k]; push_cast
      rw [show (μ:ℝ)+1-1/2=(μ:ℝ)+1/2 by ring]; exact hU1
    obtain ⟨hh0,hh1⟩:=hcalc i j k u v w hsum hco hsi h0i h0j h0k h1i h1j h1k
    refine ⟨i,j,k,u,v,w,hu,hv,hw,hsum,?_,?_,?_,?_,?_,?_,hco,hsi,hh0,hh1⟩   <;>  
      dsimp [i,j,k]   <;>   push_cast   <;>   apply abs_le.mpr   <;>   constructor   <;>   linarith
  · subst ν
    let i : ℤ := -(μ:ℤ)-1
    let j : ℤ := -(μ:ℤ)
    let k : ℤ := (μ:ℤ)+1
    have hab : a*j-a*i=a := by dsimp [i,j]; push_cast; ring
    have hbc : a*k-a*j=a*(2*(μ:ℝ)+1) := by dsimp [j,k]; push_cast; ring
    have hac : a*k-a*i=2*a*((μ:ℝ)+1) := by dsimp [i,k]; push_cast; ring
    obtain ⟨u,v,w,hu,hv,hw,hsum,hco,hsi⟩ := triangle_dual (x:=a*i) (y:=a*j) (z:=a*k)
      (by rw [hab]; positivity) (by rw [hab]; linarith) (by rw [hbc]; positivity)
      (by rw [hbc]; push_cast at h1l; nlinarith) (by rw [hac]; linarith) (by rw [hac]; linarith)
      (Or.inl (by rw [hab]; exact ⟨ha,ha'⟩))
    have h0i:cos (b*i)=c0+s0*cos (a*i) := by
      dsimp [i]; push_cast
      rw [show -(μ:ℝ)-1=-((μ:ℝ)+1) by ring,mul_neg,cos_neg,mul_neg,cos_neg]; exact hU0
    have h0j:cos (b*j)=c0+s0*cos (a*j) := by dsimp [j]; push_cast; simpa [mul_neg,cos_neg] using hL0
    have h0k:cos (b*k)=c0+s0*cos (a*k) := by simpa [k] using hU0
    have h1i:cos (b*((i:ℝ)-1/2))=c1+s1*cos (a*((i:ℝ)-1/2)) := by
      dsimp [i]; push_cast
      rw [show -(μ:ℝ)-1-1/2= -((μ:ℝ)+1+1/2) by ring,mul_neg,cos_neg,mul_neg,cos_neg]
      simpa using hU1
    have h1j:cos (b*((j:ℝ)-1/2))=c1+s1*cos (a*((j:ℝ)-1/2)) := by
      dsimp [j]; push_cast
      rw [show -(μ:ℝ)-1/2= -((μ:ℝ)+1-1/2) by ring,mul_neg,cos_neg,mul_neg,cos_neg]
      simpa using hL1
    have h1k:cos (b*((k:ℝ)-1/2))=c1+s1*cos (a*((k:ℝ)-1/2)) := by simpa [k] using hL1
    obtain ⟨hh0,hh1⟩:=hcalc i j k u v w hsum hco hsi h0i h0j h0k h1i h1j h1k
    push_cast at hN1
    refine ⟨i,j,k,u,v,w,hu,hv,hw,hsum,?_,?_,?_,?_,?_,?_,hco,hsi,hh0,hh1⟩   <;>  
      dsimp [i,j,k]   <;>   push_cast   <;>   apply abs_le.mpr   <;>   constructor   <;>   linarith

end Croft
end
section

open Real
namespace Croft

theorem grid_indices (n : ℕ) (hn : 3≤n) (a : ℝ) (ha : 0<a) (ha' : a<π)
    (han : 2*π≤a*n) :
    ∃ μ ν : ℕ, 1≤ν ∧ (ν=μ ∨ ν=μ+1) ∧
      a*μ≤π/2 ∧ π/2≤a*((μ:ℝ)+1) ∧
      a*((ν:ℝ)-1/2)≤π/2 ∧ π/2≤a*((ν:ℝ)+1/2) ∧
      (μ:ℝ)+1≤(n:ℝ)/2 ∧ (ν:ℝ)+1/2≤(n:ℝ)/2 ∧ a*((μ:ℝ)+1)≤π := by
  let x := π/(2*a)
  let μ := ⌊x⌋₊
  let ν := ⌊x+1/2⌋₊
  have hx : 0 < x := by dsimp [x]; positivity
  have hμ0 : (μ:ℝ)≤x := Nat.floor_le hx.le
  have hμ1 : x<(μ:ℝ)+1 := Nat.lt_floor_add_one x
  have hν0 : (ν:ℝ)≤x+1/2 := Nat.floor_le (by positivity)
  have hν1 : x+1/2<(ν:ℝ)+1 := Nat.lt_floor_add_one _
  have he : a*x=π/2 := by dsimp [x]; field_simp
  have hx1 : 1/2<x := by
    dsimp [x]; apply (lt_div_iff₀ (show 0<2*a by positivity)).2
    linarith
  have hν : 1≤ν := by
    by_contra h
    have h0 : ν=0 := by omega
    rw [h0] at hν1; push_cast at hν1; linarith
  have hνμ : ν=μ ∨ ν=μ+1 := by
    have h0 : (μ:ℝ)<(ν:ℝ)+1 := by linarith
    have h1 : (ν:ℝ)<(μ:ℝ)+2 := by linarith
    have h0' : μ<ν+1 := by exact_mod_cast h0
    have h1' : ν<μ+2 := by exact_mod_cast h1
    omega
  have h0l : a*(μ:ℝ)≤π/2 := by nlinarith [mul_le_mul_of_nonneg_left hμ0 ha.le]
  have h0u : π/2≤a*((μ:ℝ)+1) := by nlinarith [mul_lt_mul_of_pos_left hμ1 ha]
  have h1l : a*((ν:ℝ)-1/2)≤π/2 := by nlinarith [mul_le_mul_of_nonneg_left (show (ν:ℝ)-1/2≤x by linarith) ha.le]
  have h1u : π/2≤a*((ν:ℝ)+1/2) := by nlinarith [mul_lt_mul_of_pos_left (show x<(ν:ℝ)+1/2 by linarith) ha]
  have hxn : x≤(n:ℝ)/4 := by
    dsimp [x]; apply (div_le_iff₀ (show 0<2*a by positivity)).2
    nlinarith
  have hN0 : (μ:ℝ)+1≤(n:ℝ)/2 := by
    by_cases h4 : 4≤n
    · have h4r : (4:ℝ)≤n := by exact_mod_cast h4
      linarith
    · have h3 : n=3 := by omega
      rw [h3] at hxn ⊢
      have hm : μ=0 := by
        have hm' : (μ:ℝ)<1 := by norm_num at hxn; linarith
        exact Nat.lt_one_iff.mp (by exact_mod_cast hm')
      norm_num [hm]
  have hN1 : (ν:ℝ)+1/2≤(n:ℝ)/2 := by
    by_cases h4 : 4≤n
    · have h4r : (4:ℝ)≤n := by exact_mod_cast h4
      linarith
    · have h3 : n=3 := by omega
      rw [h3] at hxn ⊢
      have hνlt : (ν:ℝ)<2 := by norm_num at hxn; linarith
      have hνlt' : ν<2 := by exact_mod_cast hνlt
      have hνeq : ν=1 := by omega
      norm_num [hνeq]
  have hau : a*((μ:ℝ)+1)≤π := by
    by_cases hsmall : a≤π/2
    · nlinarith
    · have hxlt : x<1 := by dsimp [x]; apply (div_lt_iff₀ (show 0<2*a by positivity)).2; linarith
      have hm : (μ:ℝ)<1 := hμ0.trans_lt hxlt
      have he : μ=0 := Nat.lt_one_iff.mp (by exact_mod_cast hm)
      simp [he,ha'.le]
  exact ⟨μ,ν,hν,hνμ,h0l,h0u,h1l,h1u,hN0,hN1,hau⟩

end Croft
end
section

open Real Set
namespace Croft

/-- A weighted common triple excludes every interior relative orientation. -/
theorem exclude_interior {a b N c0 c1 A r X Y t : ℝ}
    (hb : 0<b) (hbn : b*N≤π/3) (hr : 0<r) (hA : 0<A)
    (hc0 : 0<c0) (hc1 : 0<c1) (ht : 0<t) (ht' : t<1/2)
    (i j k : ℤ) (u v w : ℝ)
    (hu : 0≤u) (hv : 0≤v) (hw : 0≤w) (hsum : u+v+w=1)
    (hi0 : |(i:ℝ)|≤N) (hj0 : |(j:ℝ)|≤N) (hk0 : |(k:ℝ)|≤N)
    (hi1 : |(i:ℝ)-1/2|≤N) (hj1 : |(j:ℝ)-1/2|≤N) (hk1 : |(k:ℝ)-1/2|≤N)
    (hco : u*cos (a*i)+v*cos (a*j)+w*cos (a*k)=0)
    (hsi : u*sin (a*i)+v*sin (a*j)+w*sin (a*k)=0)
    (h0 : u*cos (b*i)+v*cos (b*j)+w*cos (b*k)=c0)
    (h1 : u*cos (b*((i:ℝ)-1/2))+v*cos (b*((j:ℝ)-1/2))+w*cos (b*((k:ℝ)-1/2))=c1)
    (hI : X*cos (a*i)+Y*sin (a*i)+r*cos (b*((i:ℝ)-t))≤A)
    (hJ : X*cos (a*j)+Y*sin (a*j)+r*cos (b*((j:ℝ)-t))≤A)
    (hK : X*cos (a*k)+Y*sin (a*k)+r*cos (b*((k:ℝ)-t))≤A) :
    r < A / min c0 c1 := by
  have hmem (z:ℝ) (hz : |z|≤N) : b*z ∈ Icc (-(π/2)) (π/2) := by
    obtain ⟨hlo,hhi⟩:=abs_le.mp hz
    have h1:=mul_le_mul_of_nonneg_left hlo hb.le
    have h2:=mul_le_mul_of_nonneg_left hhi hb.le
    exact ⟨by nlinarith [Real.pi_pos],by nlinarith [Real.pi_pos]⟩
  have H := weighted_cos_interior hu hv hw hsum (d:=b/2) (t:=2*t) (x:=b*i) (y:=b*j) (z:=b*k)
    (by positivity) (by positivity) (by linarith) (hmem _ hi0)
    (by convert hmem _ hi1 using 1; ring)
    (hmem _ hj0) (by convert hmem _ hj1 using 1; ring)
    (hmem _ hk0) (by convert hmem _ hk1 using 1; ring)
  rw [show b*(i:ℝ)-b/2=b*((i:ℝ)-1/2) by ring,
      show b*(j:ℝ)-b/2=b*((j:ℝ)-1/2) by ring,
      show b*(k:ℝ)-b/2=b*((k:ℝ)-1/2) by ring,
      show b*(i:ℝ)-2*t*(b/2)=b*((i:ℝ)-t) by ring,
      show b*(j:ℝ)-2*t*(b/2)=b*((j:ℝ)-t) by ring,
      show b*(k:ℝ)-2*t*(b/2)=b*((k:ℝ)-t) by ring,h0,h1] at H
  have hm : min c0 c1≤(1-2*t)*c0+2*t*c1 := by
    have hh:=mul_le_mul_of_nonneg_left (min_le_left c0 c1) (show 0≤1-2*t by linarith)
    have hh':=mul_le_mul_of_nonneg_left (min_le_right c0 c1) (show 0≤2*t by positivity)
    linarith
  have hUpper : r*(u*cos (b*((i:ℝ)-t))+v*cos (b*((j:ℝ)-t))+w*cos (b*((k:ℝ)-t)))≤A := by
    have hhI:=mul_le_mul_of_nonneg_left hI hu
    have hhJ:=mul_le_mul_of_nonneg_left hJ hv
    have hhK:=mul_le_mul_of_nonneg_left hK hw
    linear_combination hhI+hhJ+hhK+A*hsum-X*hco-Y*hsi
  apply (lt_div_iff₀ (lt_min hc0 hc1)).2
  nlinarith [mul_lt_mul_of_pos_left (hm.trans_lt H) hr]

end Croft
end
section

open Real
namespace Croft

/-- Equality at an endpoint pins the perpendicular center coordinate to zero. -/
theorem center_axis {x y l u : ℝ}
    (hcL : 0 ≤ cos l) (hcU : cos u ≤ 0) (hcs : cos u < cos l)
    (hsl : sin l ≠ 0 ∨ sin u ≠ 0)
    (hL1 : x*cos l+y*sin l≤0) (hL2 : x*cos l-y*sin l≤0)
    (hU1 : x*cos u+y*sin u≤0) (hU2 : x*cos u-y*sin u≤0) :
    y=0 := by
  have hL : x*cos l≤0 := by linarith
  have hU : x*cos u≤0 := by linarith
  by_cases hL0 : cos l=0
  · rw [hL0,mul_zero,zero_add] at hL1
    rw [hL0,mul_zero,zero_sub] at hL2
    have hy : y*sin l=0 := by linarith
    have hs : sin l ≠ 0 := by intro h; have hh := sin_sq_add_cos_sq l; rw [h,hL0] at hh; norm_num at hh
    exact (mul_eq_zero.mp hy).resolve_right hs
  by_cases hU0 : cos u=0
  · rw [hU0,mul_zero,zero_add] at hU1
    rw [hU0,mul_zero,zero_sub] at hU2
    have hy : y*sin u=0 := by linarith
    have hs : sin u ≠ 0 := by intro h; have hh := sin_sq_add_cos_sq u; rw [h,hU0] at hh; norm_num at hh
    exact (mul_eq_zero.mp hy).resolve_right hs
  have hLp : 0<cos l := lt_of_le_of_ne hcL (Ne.symm hL0)
  have hUn : cos u<0 := lt_of_le_of_ne hcU hU0
  have hx : x=0 := by
    have h0 := nonpos_of_mul_nonpos_left hL hLp
    have h1 := nonneg_of_mul_nonpos_left hU hUn
    linarith
  subst x
  simp only [zero_mul,zero_add,zero_sub] at hL1 hL2 hU1 hU2
  have hyL : y*sin l=0 := by linarith
  have hyU : y*sin u=0 := by linarith
  rcases hsl with hh|hh
  · exact (mul_eq_zero.mp hyL).resolve_right hh
  · exact (mul_eq_zero.mp hyU).resolve_right hh

end Croft
end
section

open Real Set
open Complex (I)
open scoped ComplexConjugate
namespace Croft
open OMA.S_croft_optimal_axis

noncomputable def cis (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*I)

theorem cis_re (t : ℝ) : (cis t).re = cos t := by
  simp [cis,Complex.exp_re, Complex.mul_re, Complex.mul_im]

theorem cis_im (t : ℝ) : (cis t).im = sin t := by
  simp [cis,Complex.exp_im, Complex.mul_re, Complex.mul_im]

theorem cis_add (a b : ℝ) : cis (a+b) = cis a * cis b := by
  unfold cis
  push_cast
  rw [add_mul, Complex.exp_add]

theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem norm_cis (a : ℝ) : ‖cis a‖ = 1 := by simp [cis, Complex.norm_exp, Complex.mul_re]

theorem cis_ne_zero (a : ℝ) : cis a ≠ 0 := by
  intro h; simpa [h] using norm_cis a

theorem cis_neg (a : ℝ) : cis (-a) = (cis a)⁻¹ := by
  unfold cis
  push_cast
  rw [neg_mul, Complex.exp_neg]

theorem cis_add_int_period (a : ℝ) (k : ℤ) : cis (a + 2*π*k) = cis a := by
  apply Complex.ext
  · rw [cis_re,cis_re,show a + 2*π*k = a + k*(2*π) by ring]
    exact Real.cos_add_int_mul_two_pi a k
  · rw [cis_im,cis_im,show a + 2*π*k = a + k*(2*π) by ring]
    exact Real.sin_add_int_mul_two_pi a k

theorem cis_arg_mul_norm (z : ℂ) : (‖z‖:ℂ)*cis z.arg = z := by
  simpa [cis, mul_comm] using Complex.norm_mul_exp_arg_mul_I z

noncomputable def proj (a : ℝ) (z : ℂ) : ℝ := (cis (-a)*z).re

theorem proj_add (a : ℝ) (x y : ℂ) : proj a (x+y) = proj a x+proj a y := by
  simp [proj,mul_add,Complex.add_re]

theorem proj_sub (a : ℝ) (x y : ℂ) : proj a (x-y) = proj a x-proj a y := by
  simp [proj,mul_sub,Complex.sub_re]

theorem proj_cis (a b r : ℝ) : proj a ((r:ℂ)*cis b) = r*cos (b-a) := by
  unfold proj
  rw [show cis (-a)*((r:ℂ)*cis b) = (r:ℂ)*(cis (-a)*cis b) by ring,←cis_add]
  rw [show -a+b=b-a by ring]
  simp [Complex.mul_re,cis_re]

theorem proj_formula (a : ℝ) (z : ℂ) :
    proj a z = cos a * z.re + sin a * z.im := by
  simp [proj,Complex.mul_re,cis_re,cis_im,cos_neg,sin_neg]

noncomputable def angleVertex (n : ℕ) (c : ℂ) (r γ : ℝ) (k : ℤ) :=
  c+(r:ℂ)*cis (γ+2*π*k/n)

theorem angleVertex_period (n : ℕ) (hn : n ≠ 0) (c : ℂ) (r γ : ℝ) (k j : ℤ) :
    angleVertex n c r γ (k+j*n) = angleVertex n c r γ k := by
  unfold angleVertex
  push_cast
  congr 2
  rw [show γ + 2*π*((k:ℝ)+(j:ℝ)*n)/n = (γ+2*π*k/n)+2*π*j by
      have h : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp; ring]
  exact cis_add_int_period _ _

theorem angleVertex_eq_vertex (n : ℕ) (c : ℂ) (r γ : ℝ) (k : ℕ) :
    angleVertex n c r γ (k:ℤ) = vertex n c ((r:ℂ)*cis γ) k := by
  unfold angleVertex vertex
  rw [cis_add]
  push_cast
  unfold cis
  have he : ((2*π*(k:ℝ)/n:ℝ):ℂ)*I = 2*(π:ℂ)*I*k/n := by push_cast; ring
  rw [he]
  ring

theorem angleVertex_mem (n : ℕ) (hn : 0 < n) (c : ℂ) (r γ : ℝ) (k : ℤ) :
    angleVertex n c r γ k ∈ regularPolygon n c ((r:ℂ)*cis γ) := by
  have hnz : (n:ℤ) ≠ 0 := by omega
  let j : ℕ := (k % n).toNat
  have hj0 : 0 ≤ k % (n:ℤ) := Int.emod_nonneg _ hnz
  have hjn : j < n := by
    have h := Int.emod_lt_of_pos k (show 0 < (n:ℤ) by exact_mod_cast hn)
    dsimp [j]; omega
  have hje : (j:ℤ) = k % n := by dsimp [j]; omega
  have hk : k = (j:ℤ)+(k/n)*n := by
    rw [hje, mul_comm (k/n)]
    exact (Int.emod_add_mul_ediv k n).symm
  rw [hk, angleVertex_period n hn.ne' c r γ,angleVertex_eq_vertex]
  apply subset_convexHull ℝ
  exact ⟨⟨j,hjn⟩,rfl⟩

theorem poly_hull_int (n : ℕ) (hn : 0 < n) (c : ℂ) (r γ : ℝ) :
    regularPolygon n c ((r:ℂ)*cis γ) = convexHull ℝ (range (angleVertex n c r γ)) := by
  apply le_antisymm
  · apply convexHull_min _ (convex_convexHull _ _)
    rintro _ ⟨k,rfl⟩
    apply subset_convexHull ℝ
    exact ⟨(k.val:ℤ), angleVertex_eq_vertex n c r γ k.val⟩
  · apply convexHull_min _ (convex_convexHull _ _)
    rintro _ ⟨k,rfl⟩
    exact angleVertex_mem n hn c r γ k

end Croft
end
section

open Real Set Finset
namespace Croft
open OMA.S_croft_optimal_axis

/-- Center an angle by removing integral full turns. -/
theorem reduce_angle (x : ℝ) : ∃ k : ℤ, |x+2*π*k| ≤ π := by
  let j : ℤ := ⌊(x+π)/(2*π)⌋
  have h0 := Int.floor_le ((x+π)/(2*π))
  have h1 := Int.lt_floor_add_one ((x+π)/(2*π))
  have hp : 0 < 2*π := by positivity
  have hh0 := (le_div_iff₀ hp).mp h0
  have hh1 := (div_lt_iff₀ hp).mp h1
  refine ⟨-j,abs_le.mpr ⟨?_,?_⟩⟩ <;> push_cast <;> dsimp [j] at * <;> nlinarith

/-- The nearest member of a regularly spaced angular lattice maximizes cosine. -/
theorem cosine_nearest {n : ℕ} {δ : ℝ} (hn : 2 ≤ n) (hδ : |δ| ≤ π/n) (k : ℤ) :
    cos (δ+2*π*k/n) ≤ cos δ := by
  have hN : 0 < (n:ℝ) := by positivity
  have hp : 0 < π := Real.pi_pos
  obtain ⟨j,hj⟩ := reduce_angle (δ+2*π*k/n)
  let l : ℤ := k+j*n
  have he : δ+2*π*k/n+2*π*j = δ+2*π*l/n := by dsimp [l]; push_cast; field_simp; ring
  rw [he] at hj
  have hcos : cos (δ+2*π*k/n) = cos (δ+2*π*l/n) := by
    rw [←he,show δ+2*π*k/n+2*π*j = (δ+2*π*k/n)+(j:ℝ)*(2*π) by ring,cos_add_int_mul_two_pi]
  rw [hcos, ← cos_abs, ← cos_abs δ]
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg δ) hj
  by_cases hz : l=0
  · simp [hz]
  have hla : 1 ≤ |(l:ℝ)| := by
    have hl : (1:ℤ) ≤ |l| := by have hp := abs_pos.mpr hz; omega
    exact_mod_cast hl
  have hmul : 2*π/n ≤ |2*π*l/n| := by
    rw [abs_div,abs_mul,abs_of_pos (show 0 < 2*π by positivity),abs_of_pos hN]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hla hp.le]) hN.le
  have ht := abs_add_le (δ+2*π*l/n) (-δ)
  rw [show δ+2*π*l/n+ -δ = 2*π*l/n by ring,abs_neg] at ht
  rw [show 2*π/(n:ℝ)=2*(π/n) by ring] at hmul
  linarith

theorem center_index {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ∃ k : ℤ, |x - (k:ℝ)*n| ≤ n/2 := by
  let j : ℤ := ⌊(x+(n:ℝ)/2)/n⌋
  have h0 := Int.floor_le ((x+(n:ℝ)/2)/n)
  have h1 := Int.lt_floor_add_one ((x+(n:ℝ)/2)/n)
  have hp : 0 < (n:ℝ) := by positivity
  have hh0 := (le_div_iff₀ hp).mp h0
  have hh1 := (div_lt_iff₀ hp).mp h1
  refine ⟨j,abs_le.mpr ⟨?_,?_⟩⟩ <;> dsimp [j] at * <;> nlinarith

theorem proj_angleVertex (n : ℕ) (c : ℂ) (r γ a : ℝ) (k : ℤ) :
    proj a (angleVertex n c r γ k-c) = r*cos (γ+2*π*k/n-a) := by
  unfold angleVertex
  rw [show c+(r:ℂ)*cis (γ+2*π*k/n)-c=(r:ℂ)*cis (γ+2*π*k/n) by ring,proj_cis]

theorem polygon_side_bound (n : ℕ) (hn : 3 ≤ n) (c : ℂ) (r γ : ℝ) (hr : 0 ≤ r)
    (z : ℂ) (hz : z ∈ regularPolygon n c ((r:ℂ)*cis γ)) (j : ℤ) :
    proj (γ+π/n+2*π*j/n) (z-c) ≤ r*cos (π/n) := by
  rw [poly_hull_int n (by omega)] at hz
  let p (v : ℂ) := proj (γ+π/n+2*π*j/n) (v-c)
  have hp : Convex ℝ {v : ℂ | p v ≤ r*cos (π/n)} := by
    intro x hx y hy a b ha hb hab
    change p (a • x+b • y) ≤ _
    change p x ≤ _ at hx
    change p y ≤ _ at hy
    dsimp [p] at *
    simp only [proj_formula,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im, zero_mul, sub_zero, zero_add] at *
    have h1 := mul_le_mul_of_nonneg_left hx ha
    have h2 := mul_le_mul_of_nonneg_left hy hb
    nlinarith [congrArg (fun q : ℝ => q*(r*cos (π/n))) hab,
      congrArg (fun q : ℝ => q*(cos (γ+π/n+2*π*j/n)*c.re+sin (γ+π/n+2*π*j/n)*c.im)) hab]
  have hsubset : range (angleVertex n c r γ) ⊆ {v : ℂ | p v ≤ r*cos (π/n)} := by
    rintro _ ⟨k,rfl⟩
    change proj (γ+π/n+2*π*j/n) (angleVertex n c r γ k-c) ≤ _
    rw [proj_angleVertex]
    have he : γ+2*π*k/n-(γ+π/n+2*π*j/n) = -(π/n)+2*π*((k-j:ℤ):ℝ)/n := by push_cast; ring
    rw [he]
    apply mul_le_mul_of_nonneg_left _ hr
    have hh := cosine_nearest (by omega : 2 ≤ n) (δ := -(π/n))
      (by rw [abs_neg,abs_of_nonneg]; positivity) (k-j)
    simpa using hh
  exact convexHull_min hsubset hp hz
end Croft
end
section

open Real Set Finset
open Complex (I)
namespace Croft
open OMA.S_croft_optimal_axis

theorem cis_nat_mul (x : ℝ) (n : ℕ) : cis ((n:ℝ)*x) = cis x^n := by
  induction n with
  | zero => simp [cis_zero]
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, cis_add, ih, pow_succ]

theorem center_mem_polygon (n : ℕ) (hn : 3 ≤ n) (c : ℂ) (r γ : ℝ) :
    c ∈ regularPolygon n c ((r:ℂ)*cis γ) := by
  have hn0 : 0 < (n:ℝ) := by positivity
  let z := cis (2*π/n)
  have hzpow : z^n=1 := by
    rw [←cis_nat_mul]
    rw [show (n:ℝ)*(2*π/n)=0+2*π*(1:ℤ) by push_cast; field_simp; ring, cis_add_int_period,cis_zero]
  have hz : z ≠ 1 := by
    intro he
    have h := congrArg Complex.im he
    dsimp [z] at h
    rw [cis_im] at h
    have hp := sin_pos_of_pos_of_lt_pi (show 0 < 2*π/n by positivity)
      (show 2*π/n < π by
        apply (div_lt_iff₀ hn0).2
        have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.pi_pos])
    linarith
  have hsum : (∑ k ∈ range n,z^k)=0 := by
    have hh := geom_sum_mul z n
    rw [hzpow,sub_self] at hh
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hz)
  have hv (k : ℕ) : angleVertex n c r γ (k:ℤ) = c+(r:ℂ)*cis γ*z^k := by
    unfold angleVertex z
    rw [cis_add]
    push_cast
    rw [show 2*π*(k:ℝ)/n = (k:ℝ)*(2*π/n) by ring,cis_nat_mul]
    ring
  have hcomb : (∑ k ∈ range n, (1/(n:ℝ)) • angleVertex n c r γ (k:ℤ)) = c := by
    rw [← Finset.smul_sum]
    simp_rw [hv]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,←Finset.mul_sum,hsum,mul_zero,add_zero]
    rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul,one_div_mul_cancel hn0.ne',one_smul]

  have hh : (∑ k ∈ range n, (1/(n:ℝ)) • angleVertex n c r γ (k:ℤ)) ∈ regularPolygon n c ((r:ℂ)*cis γ) := by
    refine (convex_convexHull ℝ _).sum_mem (t:=range n) (w:=fun _ => 1/(n:ℝ)) ?_ ?_ ?_
    · intro k hk; positivity
    · simp [Finset.sum_const, hn0.ne']
    · intro k hk; exact angleVertex_mem n (by omega) c r γ k
  rwa [hcomb] at hh

theorem cis_linear_combo {d θ : ℝ} (hd : sin (2*d) ≠ 0) :
    cis θ = ((Real.sin (2*d-θ)/Real.sin (2*d):ℝ):ℂ)*cis 0+
      ((Real.sin θ/Real.sin (2*d):ℝ):ℂ)*cis (2*d) := by
  apply Complex.ext
  · simp only [cis_re,Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,cos_zero,mul_one]
    rw [sin_sub]
    field_simp [hd]; ring
  · simp only [cis_im,Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sin_zero,mul_zero,zero_add]
    field_simp [hd]

/-- Reverse halfspace description of the closed regular polygon. -/
theorem mem_polygon_of_side_bounds (n : ℕ) (hn : 3 ≤ n) (c z : ℂ) (r γ : ℝ)
    (hr : 0 < r)
    (hb : ∀ j : ℤ, proj (γ+π/n+2*π*j/n) (z-c) ≤ r*cos (π/n)) :
    z ∈ regularPolygon n c ((r:ℂ)*cis γ) := by
  have hn0 : 0 < (n:ℝ) := by positivity
  let d := π/(n:ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have hd' : 2*d < π := by
    dsimp [d]
    have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ hn0).2
    nlinarith [Real.pi_pos]
  let ρ := ‖z-c‖
  let q := (z-c).arg
  let j : ℤ := ⌊(q-γ)/(2*d)⌋
  let θ := q-γ-2*d*j
  have hj0 := Int.floor_le ((q-γ)/(2*d))
  have hj1 := Int.lt_floor_add_one ((q-γ)/(2*d))
  have ht0 : 0 ≤ θ := by dsimp [θ,j]; nlinarith [(le_div_iff₀ (show 0<2*d by positivity)).mp hj0]
  have ht1 : θ ≤ 2*d := by dsimp [θ,j]; nlinarith [(div_lt_iff₀ (show 0<2*d by positivity)).mp hj1]
  let a := ρ*sin (2*d-θ)/(r*sin (2*d))
  let b := ρ*sin θ/(r*sin (2*d))
  have hsd := sin_pos_of_pos_of_lt_pi (show 0<2*d by positivity) hd'
  have ha : 0 ≤ a := by
    dsimp [a]
    exact div_nonneg (mul_nonneg (norm_nonneg _) (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))) (mul_nonneg hr.le hsd.le)
  have hb' : 0 ≤ b := by
    dsimp [b]
    exact div_nonneg (mul_nonneg (norm_nonneg _) (sin_nonneg_of_nonneg_of_le_pi ht0 (by linarith))) (mul_nonneg hr.le hsd.le)
  have hcos : 0 < cos d := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],by linarith⟩
  have hproj := hb j
  have he : z-c = (ρ:ℂ)*cis q := (cis_arg_mul_norm _).symm
  rw [he,proj_cis] at hproj
  change ρ*cos (q-(γ+d+2*π*j/n)) ≤ r*cos d at hproj
  have hproj' : ρ*cos (θ-d) ≤ r*cos d := by
    convert hproj using 1
    congr 2
    dsimp [θ,d]; ring
  have hsum : a+b ≤ 1 := by
    dsimp [a,b]
    rw [←add_div]
    apply (div_le_iff₀ (mul_pos hr hsd)).2
    have hsumSin : sin (2*d-θ)+sin θ = 2*sin d*cos (θ-d) := by
      rw [Real.sin_add_sin]
      rw [show (2*d-θ+θ)/2=d by ring,show (2*d-θ-θ)/2=-(θ-d) by ring,cos_neg]
    have hdouble := sin_two_mul d
    rw [←mul_add,hsumSin,hdouble,one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hproj' (show 0 ≤ 2*sin d by
      have h := sin_pos_of_pos_of_lt_pi hd (by linarith); positivity)]
  let v₀ := angleVertex n c r γ j
  let v₁ := angleVertex n c r γ (j+1)
  have hv0 := angleVertex_mem n (by omega) c r γ j
  have hv1 := angleVertex_mem n (by omega) c r γ (j+1)
  have hc := center_mem_polygon n hn c r γ
  have hez : z = (1-a-b) • c + a • v₀ + b • v₁ := by
    have hh := cis_linear_combo (θ:=θ) hsd.ne'
    have hθ : q = γ+2*π*j/n+θ := by dsimp [θ,d]; ring
    have hθ1 : γ+2*π*((j+1:ℤ):ℝ)/n = (γ+2*π*j/n)+2*d := by push_cast; dsimp [d]; ring
    have hzz : z = c+(ρ:ℂ)*cis q := by linear_combination he
    rw [hzz,hθ,cis_add,hh,cis_zero]
    dsimp [v₀,v₁,angleVertex,a,b]
    rw [hθ1,cis_add (γ+2*π*j/n) (2*d)]
    have hnz : (r:ℂ)≠0 := by exact_mod_cast hr.ne'
    have hsz : (sin (2*d):ℂ)≠0 := by exact_mod_cast hsd.ne'
    -- use only algebraic casts, not trigonometric cast rewrites
    push_cast only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div]
    field_simp [hnz,hsz] <;> norm_num <;> ring
  nth_rw 1 [hez]
  let weights : Fin 3 → ℝ := ![1-a-b,a,b]
  let points : Fin 3 → ℂ := ![c,v₀,v₁]
  have hh : (∑ i : Fin 3, weights i • points i) ∈ regularPolygon n c ((r:ℂ)*cis γ) := by
    refine (convex_convexHull ℝ _).sum_mem (t:=Finset.univ) ?_ ?_ ?_
    · intro i hi; fin_cases i <;> simp [weights] <;> linarith
    · simp [Fin.sum_univ_three,weights]; ring
    · intro i hi; fin_cases i <;> simp [points] <;> assumption
  simpa [Fin.sum_univ_three,weights,points,add_assoc] using hh
end Croft
end
section

open Real Set MeasureTheory
open scoped Pointwise
namespace Croft
open OMA.S_croft_optimal_axis

noncomputable def unitPoly (n : ℕ) := regularPolygon n 0 1

noncomputable def rot (γ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ :=
  rotation ⟨cis γ, by simpa [Submonoid.unitSphere] using norm_cis γ⟩

theorem rot_apply (γ : ℝ) (x : ℂ) : rot γ x = cis γ*x := rfl

theorem polygon_translate (n : ℕ) (c w : ℂ) :
    regularPolygon n c w = (fun x => c+x) '' regularPolygon n 0 w := by
  unfold regularPolygon
  change convexHull ℝ _ = (AffineEquiv.constVAdd ℝ ℂ c).toAffineMap '' convexHull ℝ _
  rw [AffineMap.image_convexHull]
  congr 1
  ext z
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨vertex n 0 w k,⟨k,rfl⟩,by simp [vertex]⟩
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k,by simp [vertex]⟩

theorem polygon_scale (n : ℕ) (r : ℝ) (w : ℂ) :
    regularPolygon n 0 ((r:ℂ)*w) = r • regularPolygon n 0 w := by
  unfold regularPolygon
  rw [←convexHull_smul]
  congr 1
  ext z
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨vertex n 0 w k,⟨k,rfl⟩,by simp [vertex,Complex.real_smul,mul_assoc]⟩
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k,by simp [vertex,Complex.real_smul,mul_assoc]⟩

theorem polygon_rotate (n : ℕ) (γ : ℝ) :
    regularPolygon n 0 (cis γ) = rot γ '' unitPoly n := by
  unfold unitPoly regularPolygon
  change convexHull ℝ _ = (rot γ).toLinearEquiv.toLinearMap '' convexHull ℝ _
  rw [LinearMap.image_convexHull]
  congr 1
  ext z
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨vertex n 0 1 k,⟨k,rfl⟩,by simp [vertex,rot_apply]⟩
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k,by simp [vertex,rot_apply]⟩

theorem polygon_area (n : ℕ) (r γ : ℝ) (hr : 0 ≤ r) (c : ℂ) :
    volume (regularPolygon n c ((r:ℂ)*cis γ)) =
      ENNReal.ofReal (r^2)*volume (unitPoly n) := by
  rw [polygon_translate,Set.image_add_left,measure_preimage_add,polygon_scale,
    Measure.addHaar_smul_of_nonneg volume hr,Complex.finrank_real_complex,polygon_rotate]
  have he : (rot γ) '' unitPoly n = (rot γ).symm ⁻¹' unitPoly n := by
    ext z; simp only [Set.mem_image,Set.mem_preimage]
    constructor
    · rintro ⟨x,hx,rfl⟩; simpa using hx
    · intro hz; exact ⟨(rot γ).symm z,hz,(rot γ).apply_symm_apply z⟩
  rw [he, (rot γ).symm.measurePreserving.measure_preimage_emb
      (rot γ).symm.toMeasurableEquiv.measurableEmbedding]

theorem unitPoly_volume_pos (n : ℕ) (hn : 3 ≤ n) : 0 < volume (unitPoly n) := by
  have hn0 : 0 < (n:ℝ) := by positivity
  have hcos : 0 < cos (π/n) := cos_pos_of_mem_Ioo ⟨by have h := Real.pi_pos; have hh : 0 < π/(n:ℝ) := div_pos h hn0; linarith,by
    have hn3 : (3:ℝ)≤n := by exact_mod_cast hn
    apply (div_lt_iff₀ hn0).2
    nlinarith [Real.pi_pos]⟩
  have hsub : Metric.ball (0:ℂ) (cos (π/n)) ⊆ unitPoly n := by
    intro z hz
    unfold unitPoly
    rw [show (1:ℂ) = ((1:ℝ):ℂ)*cis 0 by simp [cis_zero]]
    apply mem_polygon_of_side_bounds n hn 0 z 1 0 (by norm_num)
    intro j
    have hnorm : ‖z‖ < cos (π/n) := by simpa [Metric.mem_ball,dist_eq_norm] using hz
    simp only [sub_zero,one_mul]
    have h := Complex.re_le_norm (cis (-(0+π/n+2*π*j/n))*z)
    rw [norm_mul,norm_cis,one_mul] at h
    exact h.trans hnorm.le
  exact (Metric.measure_ball_pos volume _ hcos).trans_le (measure_mono hsub)

theorem unitPoly_volume_finite (n : ℕ) : volume (unitPoly n) ≠ ⊤ := by
  have hsub : unitPoly n ⊆ Metric.closedBall (0:ℂ) 1 := by
    apply convexHull_min _ (convex_closedBall (0:ℂ) 1)
    rintro _ ⟨k,rfl⟩
    simp only [vertex,zero_add,one_mul,Metric.mem_closedBall,dist_zero_right]
    rw [←show cis (2*π*(k.val:ℝ)/n)=Complex.exp (2*(π:ℂ)*Complex.I*k.val/n) by unfold cis; push_cast; congr 1; ring]
    rw [norm_cis]
  exact ((measure_mono hsub).trans_lt measure_closedBall_lt_top).ne

theorem area_strict_radius (n : ℕ) (hn : 3 ≤ n) (r r' γ γ' : ℝ) (hr : 0 ≤ r)
    (hrr : r < r') (c c' : ℂ) :
    volume (regularPolygon n c ((r:ℂ)*cis γ)) <
      volume (regularPolygon n c' ((r':ℂ)*cis γ')) := by
  rw [polygon_area n r γ hr,polygon_area n r' γ' (hr.trans hrr.le)]
  apply (ENNReal.mul_lt_mul_iff_left (unitPoly_volume_pos n hn).ne' (unitPoly_volume_finite n)).2
  apply (ENNReal.ofReal_lt_ofReal_iff (sq_pos_of_pos (hr.trans_lt hrr))).2
  nlinarith [mul_pos (sub_pos.mpr hrr) (show 0 < r'+r by linarith)]

end Croft
end
section

open Real Set
open scoped RealInnerProductSpace ComplexConjugate
namespace Croft
open OMA.S_croft_optimal_axis

theorem cis_conj (a : ℝ) : conj (cis a) = cis (-a) := by
  apply Complex.ext <;> simp [cis_re,cis_im,cos_neg,sin_neg]

theorem reflect_cis (a θ r : ℝ) :
    (Submodule.span ℝ {cis a}).reflection ((r:ℂ)*cis θ) = (r:ℂ)*cis (2*a-θ) := by
  rw [Submodule.reflection_singleton_apply,norm_cis,Complex.inner,cis_conj]
  have he : (((r:ℂ)*cis θ)*cis (-a)).re = r*cos (θ-a) := by
    rw [show (r:ℂ)*cis θ*cis (-a)=cis (-a)*((r:ℂ)*cis θ) by ring]
    exact proj_cis a θ r
  rw [he]
  norm_num
  rw [←Complex.ofReal_sub,←Complex.ofReal_cos]
  have hh : cis (θ-a)+cis (-(θ-a))=2*((Real.cos (θ-a):ℝ):ℂ) := by
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,cis_re,cis_im,cos_neg,sin_neg,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat] <;> ring
  have hc : 2*((Real.cos (θ-a):ℝ):ℂ)*cis a = cis θ+cis (2*a-θ) := by
    calc
      _ = cis a*(cis (θ-a)+cis (-(θ-a))) := by rw [hh]; ring
      _ = _ := by rw [mul_add,←cis_add,←cis_add,
        show a+(θ-a)=θ by ring,show a+(-(θ-a))=2*a-θ by ring]
  linear_combination (r:ℂ)*hc

theorem line_direction (p : ℂ) (a : ℝ) :
    (affineSpan ℝ ({p,p+cis a} : Set ℂ)).direction = Submodule.span ℝ {cis a} := by
  rw [direction_affineSpan, vectorSpan_pair_rev]
  congr 2
  change p+cis a-p=cis a
  ring

theorem on_line (p : ℂ) (a t : ℝ) :
    p+(t:ℂ)*cis a ∈ affineSpan ℝ ({p,p+cis a} : Set ℂ) := by
  have hp : p ∈ affineSpan ℝ ({p,p+cis a} : Set ℂ) := subset_affineSpan ℝ _ (by simp)
  have hv : (t:ℂ)*cis a ∈ (affineSpan ℝ ({p,p+cis a} : Set ℂ)).direction := by
    rw [line_direction]
    exact Submodule.smul_mem _ t (Submodule.subset_span (by simp))
  simpa [vadd_eq_add,add_comm] using (affineSpan ℝ ({p,p+cis a} : Set ℂ)).vadd_mem_of_mem_direction hv hp

theorem reflect_vertex (p c : ℂ) (a θ r : ℝ)
    (hc : c ∈ affineSpan ℝ ({p,p+cis a} : Set ℂ)) :
    EuclideanGeometry.reflection (affineSpan ℝ ({p,p+cis a} : Set ℂ)) (c+(r:ℂ)*cis θ)
      = c+(r:ℂ)*cis (2*a-θ) := by
  rw [EuclideanGeometry.reflection_apply_of_mem _ _ hc]
  simp only [line_direction]
  change (Submodule.span ℝ {cis a}).reflection (c+(r:ℂ)*cis θ-c)+c=_
  rw [show c+(r:ℂ)*cis θ-c=(r:ℂ)*cis θ by ring,reflect_cis]
  ring

theorem reflection_polygon (n : ℕ) (hn : 0 < n) (p c : ℂ) (a γ r : ℝ) (h : ℤ)
    (hangle : 2*a-2*γ=2*π*h/n)
    (hc : c ∈ affineSpan ℝ ({p,p+cis a} : Set ℂ)) :
    EuclideanGeometry.reflection (affineSpan ℝ ({p,p+cis a} : Set ℂ)) ''
      regularPolygon n c ((r:ℂ)*cis γ) = regularPolygon n c ((r:ℂ)*cis γ) := by
  rw [poly_hull_int n hn]
  let R := EuclideanGeometry.reflection (affineSpan ℝ ({p,p+cis a} : Set ℂ))
  have he (k : ℤ) : R (angleVertex n c r γ k) = angleVertex n c r γ (h-k) := by
    dsimp [R,angleVertex]
    rw [reflect_vertex p c a _ r hc]
    rw [show 2*a-(γ+2*π*k/n)=γ+2*π*((h-k:ℤ):ℝ)/n by push_cast; linear_combination hangle]
  change R '' convexHull ℝ (range (angleVertex n c r γ)) = _
  change R.toAffineEquiv.toAffineMap '' convexHull ℝ (range (angleVertex n c r γ)) = _
  rw [R.toAffineEquiv.toAffineMap.image_convexHull]
  congr 1
  ext z
  constructor
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨h-k, (he k).symm⟩
  · rintro ⟨k,rfl⟩
    refine ⟨angleVertex n c r γ (h-k),⟨h-k,rfl⟩,?_⟩
    change R (angleVertex n c r γ (h-k))=_
    rw [he,show h-(h-k)=k by omega]

end Croft
end
section

open Real Set
open OMA.S_croft_optimal_axis
namespace Croft

theorem signed_inverse (m n : ℕ) (hn : 3  ≤  n) (hc : Nat.Coprime m n) :
    ∃ q v : ℤ, q*(m:ℤ)=1+(n:ℤ)*v ∧ q ≠ 0 ∧ 2*|q| < (n:ℤ) := by
  have hn0 : 0  <  (n:ℤ) := by omega
  have hb := Nat.gcd_eq_gcd_ab m n
  rw [hc.gcd_eq_one] at hb
  let j := Nat.gcdA m n
  let k := (j+(n:ℤ)/2)/(n:ℤ)
  let q := j-k*n
  let v := -Nat.gcdB m n-k*m
  have he : q*(m:ℤ)=1+(n:ℤ)*v := by
    dsimp [q,v,j]
    push_cast at hb
    linear_combination -hb
  have hq : q ≠ 0 := by
    intro h
    rw [h,zero_mul] at he
    have hd : (n:ℤ) ∣ 1 := ⟨-v,by nlinarith⟩
    have h := Int.eq_one_of_dvd_one (by omega : 0  ≤  (n:ℤ)) hd
    omega
  have hmod0 := Int.emod_nonneg (j+(n:ℤ)/2) (by omega : (n:ℤ)  ≠  0)
  have hmod1 := Int.emod_lt_of_pos (j+(n:ℤ)/2) hn0
  have hdiv := Int.emod_add_mul_ediv (j+(n:ℤ)/2) (n:ℤ)
  have hqmod : q=(j+(n:ℤ)/2)%(n:ℤ)-(n:ℤ)/2 := by
    dsimp [q,k]; nlinarith
  have hqbounds : -(n:ℤ) ≤ 2*q ∧ 2*q ≤ n := by
    rw [hqmod]; omega
  have hd2 : ¬ (n:ℤ) ∣ 2 := by
    intro hdr
    have hh := Int.le_of_dvd (by norm_num : (0:ℤ) < 2) hdr
    omega
  have hqlo : -(n:ℤ) < 2*q := by
    rcases hqbounds.1.lt_or_eq with h|h
    · exact h
    exfalso
    apply hd2
    refine ⟨-(m:ℤ)-2*v,?_⟩
    nlinarith [congrArg (fun z:ℤ=>z*(m:ℤ)) h]
  have hqhi : 2*q < (n:ℤ) := by
    rcases hqbounds.2.lt_or_eq with h|h
    · exact h
    exfalso
    apply hd2
    refine ⟨(m:ℤ)-2*v,?_⟩
    nlinarith [congrArg (fun z:ℤ=>z*(m:ℤ)) h]
  refine ⟨q,v,he,hq,?_⟩
  rcases le_or_gt 0 q with h|h
  · rw [abs_of_nonneg h]; exact hqhi
  · rw [abs_of_neg h]; omega

theorem polygon_angle_shift (m : ℕ) (hm : 0 < m) (c : ℂ) (r γ : ℝ) (k : ℤ) :
    regularPolygon m c ((r:ℂ)*cis (γ+2*π*k/m)) =
    regularPolygon m c ((r:ℂ)*cis γ) := by
  rw [poly_hull_int m hm,poly_hull_int m hm]
  congr 1
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨k+j,?_⟩
    unfold angleVertex
    push_cast
    rw [show γ+2*π*(↑k+↑j)/m=γ+2*π*k/m+2*π*j/m by ring]
  · rintro ⟨j,rfl⟩
    refine ⟨j-k,?_⟩
    unfold angleVertex
    push_cast
    rw [show γ+2*π*k/m+2*π*(↑j-↑k)/m=γ+2*π*j/m by ring]

theorem proj_period (a : ℝ) (j : ℤ) (z : ℂ) :
    proj (a+2*π*j) z=proj a z := by
  unfold proj
  rw [show -(a+2*π*j)= -a+2*π*((-j:ℤ):ℝ) by push_cast; ring,cis_add_int_period]

theorem proj_relative (φ θ : ℝ) (z : ℂ) :
    proj (φ+θ) z = cos θ * (cis (-φ)*z).re + sin θ * (cis (-φ)*z).im := by
  rw [show proj (φ+θ) z=proj θ (cis (-φ)*z) by
    unfold proj
    rw [show -(φ+θ)= -θ + -φ by ring,cis_add]
    ring]
  exact proj_formula θ (cis (-φ)*z)

theorem cos_signed (D x : ℝ) : cos (D*x)=cos (|D| *x) := by
  rcases le_or_gt 0 D with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h,neg_mul,cos_neg]

theorem sin_signed (D x : ℝ) :
    sin (D*x)=(if 0 ≤ D then 1 else -1)*sin (|D| *x) := by
  rcases le_or_gt 0 D with h|h
  · simp [h,abs_of_nonneg h]
  · simp [not_le.mpr h,abs_of_neg h,neg_mul,sin_neg]

theorem proj_coords (φ D x : ℝ) (z : ℂ) :
    proj (φ+D*x) z =
      cos (|D| *x)*(cis (-φ)*z).re +
      sin (|D| *x)*((if 0 ≤ D then 1 else -1)*(cis (-φ)*z).im) := by
  rw [proj_relative,cos_signed,sin_signed]
  ring

theorem angle_line_of_im_zero (p c : ℂ) (a : ℝ)
    (h : (cis (-a)*(c-p)).im=0) :
    c ∈ affineSpan ℝ ({p,p+cis a}:Set ℂ) := by
  have he : cis (-a)*(c-p)=((cis (-a)*(c-p)).re:ℂ) := by
    apply Complex.ext   <;>   simp [h]
  have hm : cis a*cis (-a)=1 := by rw [←cis_add,add_neg_cancel,cis_zero]
  have hc : c=p+((cis (-a)*(c-p)).re:ℂ)*cis a := by
    calc
      c = p+(cis a*cis (-a))*(c-p) := by rw [hm,one_mul]; ring
      _ = _ := by rw [mul_assoc]; nth_rw 1 [he]; ring
  nth_rw 1 [hc]
  exact on_line _ _ _

theorem orientation_choice (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (hc : Nat.Coprime m n)
    (γ0 γ : ℝ) :
    ∃ (q v e H J : ℤ) (φ t b D : ℝ),
      q*(m:ℤ)=e+n*v ∧ (e=1 ∨ e=-1) ∧ q ≠ 0 ∧ 2*|q| < n ∧
      φ=γ0+π/n+2*π*H/n ∧ 0 ≤ t ∧ t ≤ 1/2 ∧
      b=2*π/(m*n) ∧ D=2*π*q/n ∧ γ+2*π*J/m=φ+(e:ℝ)*b*t := by
  obtain ⟨q,v,hq,hq0,hqbound⟩:=signed_inverse m n hn hc
  have hm0 : 0 < (m:ℝ):=by positivity
  have hn0 : 0 < (n:ℝ):=by positivity
  let b := 2*π/((m:ℝ)*n)
  have hb : 0 < b:=by dsimp [b]; positivity
  let d := (γ-(γ0+π/n))/b
  let h : ℤ := ⌊d+1/2⌋
  let s := d-h
  have hslo : -1/2 ≤ s := by
    have hh:=Int.floor_le (d+1/2)
    dsimp [s,h]
    linarith
  have hshi : s ≤ 1/2 := by
    have hh:=Int.lt_floor_add_one (d+1/2)
    dsimp [s,h]
    linarith
  let φ := γ0+π/n+2*π*((q*h:ℤ):ℝ)/n
  have hqr : (q:ℝ)*m=1+(n:ℝ)*v:=by exact_mod_cast hq
  have heq : γ+2*π*((v*h:ℤ):ℝ)/m=φ+b*s := by
    have hd : b*d=γ-(γ0+π/n) := by dsimp [d]; field_simp
    have hbs : b*s=γ-(γ0+π/n)-b*h := by dsimp [s]; linarith [hd]
    rw [hbs]
    dsimp [φ,b]; push_cast
    field_simp
    linear_combination -(2*π*h)*hqr
  rcases le_or_gt 0 s with hs|hs
  · exact ⟨q,v,1,q*h,v*h,φ,s,b,2*π*q/n,by simpa using hq,Or.inl rfl,hq0,hqbound,rfl,hs,hshi,rfl,rfl,by simpa using heq⟩
  · refine ⟨-q,-v,-1,q*h,v*h,φ,-s,b,2*π*((-q:ℤ):ℝ)/n,?_,Or.inr rfl,by omega,?_,rfl,by linarith,by linarith,rfl,rfl,?_⟩
    · push_cast; nlinarith
    · simpa using hqbound
    · push_cast; simpa using heq

end Croft
end
section

open Real Set
open OMA.S_croft_optimal_axis
namespace Croft

theorem side_coordinates (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (q v e H : ℤ) (hbez : q*(m:ℤ)=e+n*v) (he : e=1∨e=-1)
    (γ0 φ b D t : ℝ) (hφ : φ=γ0+π/n+2*π*H/n)
    (hb : b=2*π/(m*n)) (hD : D=2*π*q/n)
    (c0 c : ℂ) (R r : ℝ) (hR : 0 < R) (hr : 0 < r) :
    regularPolygon m c ((r:ℂ)*cis (φ+(e:ℝ)*b*t)) ⊆
      regularPolygon n c0 ((R:ℂ)*cis γ0) ↔
    ∀ k : ℤ, |(k:ℝ)-t| ≤ (n:ℝ)/2 →
      proj (φ+D*k) (c-c0)+r*cos (b*((k:ℝ)-t)) ≤ R*cos (π/n) := by
  have hm0 : 0 < (m:ℝ):=by positivity
  have hn0 : 0 < (n:ℝ):=by positivity
  have hbpos : 0 < b := by rw [hb]; positivity
  have hbezr : (q:ℝ)*m=(e:ℝ)+n*v:=by exact_mod_cast hbez
  have hDrel : D=(e:ℝ)*b+2*π*v/m := by
    rw [hD,hb]; field_simp
    linear_combination hbezr
  have hecos (x:ℝ) : cos ((e:ℝ)*x)=cos x := by
    rcases he with h|h   <;>   simp [h,cos_neg]
  have hcenter (k:ℤ) (hk:|(k:ℝ)-t| ≤ (n:ℝ)/2) :
      |(e:ℝ)*b*(t-k)| ≤ π/m := by
    have hh: |(e:ℝ)*b*(t-k)|=b*|(k:ℝ)-t| := by
      rcases he with h|h   <;>   simp [h,abs_mul,abs_of_pos hbpos,abs_sub_comm]
    rw [hh]
    calc
      _  ≤  b*((n:ℝ)/2) := mul_le_mul_of_nonneg_left hk hbpos.le
      _ = _ := by rw [hb]; field_simp <;> ring
  have hproj (k j : ℤ) :
      proj (φ+D*k) (angleVertex m c r (φ+(e:ℝ)*b*t) j-c0) =
        proj (φ+D*k) (c-c0)+r*cos ((e:ℝ)*b*(t-k)+2*π*((j-v*k:ℤ):ℝ)/m) := by
    rw [show angleVertex m c r (φ+(e:ℝ)*b*t) j-c0=
      (c-c0)+(angleVertex m c r (φ+(e:ℝ)*b*t) j-c) by ring,proj_add,proj_angleVertex]
    rw [show φ+(e:ℝ)*b*t+2*π*j/m-(φ+D*k) =
      (e:ℝ)*b*(t-k)+2*π*((j-v*k:ℤ):ℝ)/m by rw [hDrel]; push_cast; ring]
  have hsame (k:ℤ) : cos ((e:ℝ)*b*(t-k))=cos (b*((k:ℝ)-t)) := by
    rw [show (e:ℝ)*b*(t-k)=(e:ℝ)*(b*(t-k)) by ring,hecos,
      show b*(t-k)= -(b*((k:ℝ)-t)) by ring,cos_neg]
  constructor
  · intro hsub k hk
    have hmem := angleVertex_mem m (by omega) c r (φ+(e:ℝ)*b*t) (v*k)
    have hout := polygon_side_bound n hn c0 R γ0 hR.le _ (hsub hmem) (H+q*k)
    have hnorm : γ0+π/n+2*π*((H+q*k:ℤ):ℝ)/n=φ+D*k := by rw [hφ,hD]; push_cast; ring
    rw [hnorm,hproj] at hout
    simpa only [sub_self,Int.cast_zero,mul_zero,zero_div,add_zero,hsame] using hout
  · intro hside
    rw [poly_hull_int m (by omega)]
    apply convexHull_min _ (convex_convexHull ℝ _)
    rintro _ ⟨j,rfl⟩
    apply mem_polygon_of_side_bounds n hn c0 _ R γ0 hR
    intro l
    let k0 : ℤ := e*m*(l-H)
    obtain ⟨p,hp⟩ := center_index (n:=n) (by omega) ((k0:ℝ)-t)
    let k : ℤ := k0-p*n
    have hk : |(k:ℝ)-t| ≤ (n:ℝ)/2 := by
      dsimp [k]; push_cast; convert hp using 1   <;>   ring
    have hnorm : φ+D*k=γ0+π/n+2*π*l/n+2*π*((e*v*(l-H)-q*p:ℤ):ℝ) := by
      rw [hφ,hD]
      dsimp [k,k0]; push_cast
      have hsq : (e:ℝ)^2=1 := by rcases he with h|h   <;>   norm_num [h]
      have hqem : (q:ℝ)*e*m=1+(n:ℝ)*e*v := by
        linear_combination (e:ℝ)*hbezr+hsq
      field_simp
      linear_combination (2*π*((l:ℝ)-H))*hqem
    have hbound := cosine_nearest (n:=m) (by omega) (hcenter k hk) (j-v*k)
    rw [hsame] at hbound
    have hs := hside k hk
    have hineq := (mul_le_mul_of_nonneg_left hbound hr.le)
    have hgoal := hproj k j
    rw [hnorm] at hgoal hs
    simp only [proj_period] at hgoal hs
    linarith

theorem endpoint_feasible (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n)
    (q v e H : ℤ) (hbez : q*(m:ℤ)=e+n*v) (he : e=1∨e=-1)
    (γ0 φ b D t α s : ℝ) (hφ : φ=γ0+π/n+2*π*H/n)
    (hb : b=2*π/(m*n)) (hD : D=2*π*q/n)
    (c0 : ℂ) (R : ℝ) (hR : 0 < R) (hα : 0 < α)
    (Hgrid : ∀ k:ℤ, |(k:ℝ)-t| ≤ (n:ℝ)/2 → cos (b*((k:ℝ)-t)) ≤ α+s*cos (|D| *((k:ℝ)-t))) :
    let A := R*cos (π/n)
    let r := A/α
    regularPolygon m (c0-((r*s:ℝ):ℂ)*cis (φ+D*t)) ((r:ℂ)*cis (φ+(e:ℝ)*b*t))
      ⊆ regularPolygon n c0 ((R:ℂ)*cis γ0) := by
  dsimp
  let A := R*cos (π/n)
  have hn0 : 0 < (n:ℝ):=by positivity
  have hcos : 0 < cos (π/n) := by
    apply cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos,show 0 ≤ π/(n:ℝ) by positivity]
    · apply (div_lt_iff₀ hn0).2
      have hn3 : (3:ℝ) ≤ n:=by exact_mod_cast hn
      nlinarith [Real.pi_pos]
  have hA : 0 < A:=mul_pos hR hcos
  have hr : 0 < A/α:=div_pos hA hα
  apply (side_coordinates m n hm hn q v e H hbez he γ0 φ b D t hφ hb hD c0 _ R _ hR hr).2
  intro k hk
  rw [show c0-(((R*cos (π/n)/α)*s:ℝ):ℂ)*cis (φ+D*t)-c0=
      ((-(R*cos (π/n)/α)*s:ℝ):ℂ)*cis (φ+D*t) by push_cast; ring,proj_cis]
  rw [show φ+D*t-(φ+D*k)= -(D*((k:ℝ)-t)) by ring,cos_neg,cos_signed]
  have hh := mul_le_mul_of_nonneg_left (Hgrid k hk) hr.le
  have hcancel : A/α*α=A := div_mul_cancel₀ _ hα.ne'
  change -(A/α)*s*cos (|D| *((k:ℝ)-t))+(A/α)*cos (b*((k:ℝ)-t)) ≤ A
  nlinarith

end Croft
end
section

open Real Set
namespace Croft

theorem pin_center {φ D b t α s A r L U N : ℝ} (z : ℂ)
    (hr : 0  <  r) (ha : A=r*α) (hD : D ≠ 0)
    (hL : 0 ≤ L) (hLU : L < U) (hN : U ≤ N)
    (hLcos : 0 ≤ cos (|D| * L)) (hUcos : cos (|D| * U) ≤ 0)
    (hcos : cos (|D| * U) < cos (|D| * L))
    (hsin : sin (|D| * L) ≠ 0 ∨ sin (|D| * U) ≠ 0)
    (hmL : cos (b*L)=α+s*cos (|D| * L))
    (hmU : cos (b*U)=α+s*cos (|D| * U))
    (l₁ l₂ u₁ u₂ : ℤ) (hl₁ : (l₁:ℝ)-t=L) (hl₂ : (l₂:ℝ)-t= -L)
    (hu₁ : (u₁:ℝ)-t=U) (hu₂ : (u₂:ℝ)-t= -U)
    (hside : ∀ k:ℤ, |(k:ℝ)-t| ≤ N → proj (φ+D*k) z+r*cos (b*((k:ℝ)-t)) ≤ A) :
    (cis (-(φ+D*t))*z).im=0 := by
  let X := (cis (-(φ+D*t))*z).re
  let Y := (if 0 ≤ D then 1 else -1)*(cis (-(φ+D*t))*z).im
  have hside' (k:ℤ) (hk:|(k:ℝ)-t| ≤ N) :
      X*cos (|D| * ((k:ℝ)-t))+Y*sin (|D| * ((k:ℝ)-t))+r*cos (b*((k:ℝ)-t)) ≤ A := by
    have h := hside k hk
    rw [show φ+D*(k:ℝ)=(φ+D*t)+D*((k:ℝ)-t) by ring,proj_coords] at h
    dsimp [X,Y]
    linarith
  have hU : 0 ≤ U := hL.trans hLU.le
  have hL1 := hside' l₁ (by rw [hl₁,abs_of_nonneg hL]; linarith)
  have hL2 := hside' l₂ (by rw [hl₂,abs_neg,abs_of_nonneg hL]; linarith)
  have hU1 := hside' u₁ (by rw [hu₁,abs_of_nonneg hU]; exact hN)
  have hU2 := hside' u₂ (by rw [hu₂,abs_neg,abs_of_nonneg hU]; exact hN)
  rw [hl₁,hmL] at hL1
  rw [hl₂,mul_neg,cos_neg,mul_neg,sin_neg,mul_neg,cos_neg,hmL] at hL2
  rw [hu₁,hmU] at hU1
  rw [hu₂,mul_neg,cos_neg,mul_neg,sin_neg,mul_neg,cos_neg,hmU] at hU2
  have hY : Y=0 := center_axis (x:=X+r*s) (y:=Y) hLcos hUcos hcos hsin
    (by nlinarith [ha]) (by nlinarith [ha]) (by nlinarith [ha]) (by nlinarith [ha])
  dsimp [Y] at hY
  by_cases hd : 0 ≤ D
  · simpa only [if_pos hd,one_mul] using hY
  · simpa only [if_neg hd,neg_one_mul,neg_eq_zero] using hY

theorem integer_pin {φ D b α s A r N : ℝ} (z : ℂ)
    (hr : 0 < r) (ha : A=r*α) (hD : 0 < |D|) (hD' : |D| < π)
    (μ : ℕ) (h0l : |D| * μ ≤ π/2) (h0u : π/2 ≤ |D| * ((μ:ℝ)+1))
    (hN : (μ:ℝ)+1 ≤ N) (huπ : |D| * ((μ:ℝ)+1) ≤ π)
    (hmL : cos (b*μ)=α+s*cos (|D| * μ))
    (hmU : cos (b*((μ:ℝ)+1))=α+s*cos (|D| * ((μ:ℝ)+1)))
    (hside : ∀ k:ℤ, |(k:ℝ)| ≤ N → proj (φ+D*k) z+r*cos (b*k) ≤ A) :
    (cis (-φ)*z).im=0 := by
  have hcl : 0 ≤ cos (|D| * μ) := cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos,show 0≤|D| * μ by positivity], h0l⟩
  have hcu : cos (|D| * ((μ:ℝ)+1)) ≤ 0 := by
    rw [←cos_pi_div_two]
    exact cos_le_cos_of_nonneg_of_le_pi (by positivity) huπ h0u
  have hcs : cos (|D| * ((μ:ℝ)+1)) < cos (|D| * μ) :=
    cos_lt_cos_of_nonneg_of_le_pi (by positivity) huπ (by nlinarith)
  have hsin : sin (|D| * μ) ≠ 0 ∨ sin (|D| * ((μ:ℝ)+1)) ≠ 0 := by
    by_cases hμ : μ=0
    · right; simp [hμ]; exact ne_of_gt (sin_pos_of_pos_of_lt_pi hD hD')
    · left; apply ne_of_gt; apply sin_pos_of_pos_of_lt_pi
      · exact mul_pos hD (by exact_mod_cast Nat.pos_of_ne_zero hμ)
      · linarith [Real.pi_pos]
  have hh := pin_center (φ:=φ) (D:=D) (b:=b) (t:=0) (α:=α) (s:=s) (A:=A) (r:=r)
    (L:=(μ:ℝ)) (U:=((μ:ℝ)+1)) (N:=N) z hr ha (by intro h; simp [h] at hD)
    (by positivity) (by linarith) hN hcl hcu hcs hsin hmL hmU
    (μ:ℤ) (-(μ:ℤ)) ((μ:ℤ)+1) (-(μ:ℤ)-1)
    (by simp) (by simp) (by push_cast; ring) (by push_cast; ring)
    (by simpa using hside)
  simpa using hh

theorem halfinteger_pin {φ D b α s A r N : ℝ} (z : ℂ)
    (hr : 0 < r) (ha : A=r*α) (hD : 0 < |D|) (hD' : |D| < π)
    (ν : ℕ) (hν : 1 ≤ ν) (h1l : |D| * ((ν:ℝ)-1/2) ≤ π/2)
    (h1u : π/2 ≤ |D| * ((ν:ℝ)+1/2)) (hN : (ν:ℝ)+1/2 ≤ N)
    (hmL : cos (b*((ν:ℝ)-1/2))=α+s*cos (|D| * ((ν:ℝ)-1/2)))
    (hmU : cos (b*((ν:ℝ)+1/2))=α+s*cos (|D| * ((ν:ℝ)+1/2)))
    (hside : ∀ k:ℤ, |(k:ℝ)-1/2| ≤ N → proj (φ+D*k) z+r*cos (b*((k:ℝ)-1/2)) ≤ A) :
    (cis (-(φ+D/2))*z).im=0 := by
  have hνr : (1:ℝ) ≤ ν:=by exact_mod_cast hν
  have hlo : 0 < (ν:ℝ)-1/2 := by linarith
  have hcl : 0 ≤ cos (|D| * ((ν:ℝ)-1/2)) := cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos,show 0≤|D| * ((ν:ℝ)-1/2) by positivity],h1l⟩
  have hup : |D| * ((ν:ℝ)+1/2) < π+π/2 := by nlinarith
  have hcu : cos (|D| * ((ν:ℝ)+1/2)) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le h1u hup.le
  have hcs : cos (|D| * ((ν:ℝ)+1/2)) < cos (|D| * ((ν:ℝ)-1/2)) := by
    by_cases hπ : |D| * ((ν:ℝ)+1/2) ≤ π
    · exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) hπ (by nlinarith)
    · exact (cos_neg_of_pi_div_two_lt_of_lt (by linarith [Real.pi_pos]) hup).trans_le hcl
  have hsin : sin (|D| * ((ν:ℝ)-1/2)) ≠ 0 := by
    exact ne_of_gt (sin_pos_of_pos_of_lt_pi (mul_pos hD hlo) (by linarith [Real.pi_pos]))
  have hh := pin_center (φ:=φ) (D:=D) (b:=b) (t:=1/2) (α:=α) (s:=s) (A:=A) (r:=r)
    (L:=((ν:ℝ)-1/2)) (U:=((ν:ℝ)+1/2)) (N:=N) z hr ha (by intro h; simp [h] at hD)
    hlo.le (by linarith) hN hcl hcu hcs (Or.inl hsin) hmL hmU
    (ν:ℤ) (1-(ν:ℤ)) ((ν:ℤ)+1) (-(ν:ℤ))
    (by simp) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) hside
  convert hh using 2 <;>  ring
end Croft
end
section

open Real Set MeasureTheory
open OMA.S_croft_optimal_axis
namespace Croft

theorem scalar_bounds (m n : ℕ) (hm : 3  ≤  m) (hn : 3  ≤  n)
    (q : ℤ) (hq : q ≠ 0) (hq' : 2*|q| < n) (b D : ℝ)
    (hb : b=2*π/(m*n)) (hD : D=2*π*q/n) :
    0 < |D| ∧ |D| < π ∧ 0 < b ∧ b < |D| ∧ b*((n:ℝ)/2) ≤ π/3 ∧ 2*π ≤ |D| *n := by
  have hm0 : 0 < (m:ℝ):=by positivity
  have hn0 : 0 < (n:ℝ):=by positivity
  have hm3 : (3:ℝ) ≤ m:=by exact_mod_cast hm
  have hqr : (2:ℝ)*|(q:ℝ)| < n := by exact_mod_cast hq'
  have hq1 : (1:ℝ) ≤ |(q:ℝ)| := by
    have hh : (1:ℤ) ≤ |q| := by have := abs_pos.mpr hq; omega
    exact_mod_cast hh
  have hDa : |D|=2*π*|(q:ℝ)|/n := by rw [hD,abs_div,abs_mul,abs_of_pos hn0,abs_of_pos (by positivity:0 < 2*π)]
  have ha : 0 < |D| := by rw [hDa]; positivity
  have ha' : |D| < π := by
    rw [hDa]
    apply (div_lt_iff₀ hn0).2
    nlinarith [mul_lt_mul_of_pos_left hqr Real.pi_pos]
  have hb0 : 0 < b := by rw [hb]; positivity
  have haN : 2*π ≤ |D| *n := by
    rw [hDa,div_mul_cancel₀ _ hn0.ne']
    nlinarith [mul_le_mul_of_nonneg_left hq1 Real.pi_pos.le]
  have hbm : b*((m:ℝ)*n)=2*π := by rw [hb]; field_simp
  have hba : b < |D| := by
    by_contra! h
    have hh:=mul_le_mul_of_nonneg_right h hn0.le
    have hbN : b*n > 0:=by positivity
    have hbextra : b*n  <  b*((m:ℝ)*n) := by
      have hh' := mul_lt_mul_of_pos_right (show (1:ℝ) < m by linarith) hbN
      nlinarith
    -- instead use n*a ≥ 2π=b*m*n and m > 1
    have hbNa : b*n < |D| *n := by linarith
    exact (not_lt_of_ge (by nlinarith : |D| *n ≤ b*n)) hbNa
  have hbN : b*((n:ℝ)/2)=π/m := by rw [hb]; field_simp <;> ring
  have hbn : b*((n:ℝ)/2) ≤ π/3 := by
    rw [hbN]
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm3
  exact ⟨ha,ha',hb0,hba,hbn,haN⟩

theorem solve_geometry (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) (hc : Nat.Coprime m n)
    (c0 c : ℂ) (R r γ0 γ : ℝ) (hR : 0 < R) (hr : 0 < r)
    (hsub : regularPolygon m c ((r:ℂ)*cis γ) ⊆ regularPolygon n c0 ((R:ℂ)*cis γ0))
    (hmax : ∀ (c' : ℂ) (r' γ' : ℝ), 0 < r' →
      regularPolygon m c' ((r':ℂ)*cis γ') ⊆ regularPolygon n c0 ((R:ℂ)*cis γ0) → r' ≤ r) :
    ∃ p q : ℂ, p ≠ q ∧
      EuclideanGeometry.reflection (affineSpan ℝ {p,q}) '' regularPolygon m c ((r:ℂ)*cis γ) =
        regularPolygon m c ((r:ℂ)*cis γ) ∧
      EuclideanGeometry.reflection (affineSpan ℝ {p,q}) '' regularPolygon n c0 ((R:ℂ)*cis γ0) =
        regularPolygon n c0 ((R:ℂ)*cis γ0) ∧ c∈affineSpan ℝ {p,q} := by
  obtain ⟨q,v,e,H,J,φ,t,b,D,hbez,he,hq0,hqbound,hφ,ht,ht',hb,hD,hγ⟩ :=
    orientation_choice m n hm hn hc γ0 γ
  have hpoly : regularPolygon m c ((r:ℂ)*cis (φ+(e:ℝ)*b*t)) =
      regularPolygon m c ((r:ℂ)*cis γ) := by rw [←hγ,polygon_angle_shift m (by omega)]
  have hsub' : regularPolygon m c ((r:ℂ)*cis (φ+(e:ℝ)*b*t)) ⊆
      regularPolygon n c0 ((R:ℂ)*cis γ0) := by simpa only [hpoly] using hsub
  let A := R*cos (π/n)
  have hn0 : 0 < (n:ℝ):=by positivity
  have hm0 : 0 < (m:ℝ):=by positivity
  have hA : 0 < A := by
    apply mul_pos hR
    apply cos_pos_of_mem_Ioo
    constructor
    · linarith [Real.pi_pos,show 0 ≤ π/(n:ℝ) by positivity]
    · apply (div_lt_iff₀ hn0).2
      have hn3 : (3:ℝ) ≤ n:=by exact_mod_cast hn
      nlinarith [Real.pi_pos]
  have hside := (side_coordinates m n hm hn q v e H hbez he γ0 φ b D t hφ hb hD c0 c R r hR hr).1 hsub'
  obtain ⟨ha,ha',hb0,hba,hbn,han⟩ := scalar_bounds m n hm hn q hq0 hqbound b D hb hD
  obtain ⟨μ,ν,hν,hνμ,h0l,h0u,h1l,h1u,hN0,hN1,haU⟩ := grid_indices n hn |D| ha ha' han
  obtain ⟨c0',s0,c1',s1,hc0,hs0,hc1,hs1,hL0,hU0,hL1,hU1,hgrid0,hgrid1,
    i,j,k,u,v',w,hu,hv,hw,hsum,hi0,hj0,hk0,hi1,hj1,hk1,hco,hsi,h0,h1⟩ :=
    common_triple ha ha' hb0 hba hbn μ ν hν hνμ h0l h0u h1l h1u hN0 hN1 haU
  have hE0 := endpoint_feasible m n hm hn q v e H hbez he γ0 φ b D 0 c0' s0 hφ hb hD c0 R hR hc0
    (by simpa using hgrid0)
  have hE1 := endpoint_feasible m n hm hn q v e H hbez he γ0 φ b D (1/2) c1' s1 hφ hb hD c0 R hR hc1 hgrid1
  have hR0 : A/c0' ≤ r := hmax _ _ _ (div_pos hA hc0) hE0
  have hR1 : A/c1' ≤ r := hmax _ _ _ (div_pos hA hc1) hE1
  let X := (cis (-φ)*(c-c0)).re
  let Y := (if 0 ≤ D then 1 else -1)*(cis (-φ)*(c-c0)).im
  have hscalar (l:ℤ) (hl : |(l:ℝ)-t| ≤ (n:ℝ)/2) :
      X*cos (|D| * l)+Y*sin (|D| * l)+r*cos (b*((l:ℝ)-t)) ≤ A := by
    have hh := hside l hl
    rw [proj_coords] at hh
    dsimp [X,Y,A]
    linarith
  have hmid (l:ℤ) (hL : |(l:ℝ)| ≤ (n:ℝ)/2) (hU : |(l:ℝ)-1/2| ≤ (n:ℝ)/2) :
      |(l:ℝ)-t| ≤ (n:ℝ)/2 := by
    obtain ⟨ha,hb⟩ := abs_le.mp hL
    obtain ⟨hc,hd⟩ := abs_le.mp hU
    apply abs_le.mpr
    constructor <;>  linarith
  have hI := hscalar i (hmid i hi0 hi1)
  have hJ := hscalar j (hmid j hj0 hj1)
  have hK := hscalar k (hmid k hk0 hk1)
  have hT : t=0 ∨ t=1/2 := by
    by_contra! h
    have hh := exclude_interior hb0 hbn hr hA hc0 hc1 (lt_of_le_of_ne ht (Ne.symm h.1))
      (lt_of_le_of_ne ht' h.2) i j k u v' w hu hv hw hsum hi0 hj0 hk0 hi1 hj1 hk1 hco hsi h0 h1 hI hJ hK
    rcases le_or_gt c0' c1' with hle|hle
    · rw [min_eq_left hle] at hh; linarith
    · rw [min_eq_right hle.le] at hh; linarith
  have hweighted : r*(u*cos (b*((i:ℝ)-t))+v'*cos (b*((j:ℝ)-t))+w*cos (b*((k:ℝ)-t))) ≤ A := by
    have hhI:=mul_le_mul_of_nonneg_left hI hu
    have hhJ:=mul_le_mul_of_nonneg_left hJ hv
    have hhK:=mul_le_mul_of_nonneg_left hK hw
    linear_combination hhI+hhJ+hhK+A*hsum-X*hco-Y*hsi
  have hline : c∈affineSpan ℝ ({c0,c0+cis (φ+D*t)}:Set ℂ) := by
    apply angle_line_of_im_zero
    rcases hT with ht0|ht1
    · have hAeq : A=r*c0' := by
        rw [ht0] at hweighted
        simp only [sub_zero] at hweighted
        rw [h0] at hweighted
        have hh := (div_le_iff₀ hc0).1 hR0
        linarith
      have hside0 : ∀ l:ℤ, |(l:ℝ)| ≤ (n:ℝ)/2→
          proj (φ+D*l) (c-c0)+r*cos (b*l) ≤ A := by simpa [ht0] using hside
      have hh := integer_pin (c-c0) hr hAeq ha ha' μ h0l h0u hN0 haU hL0 hU0 hside0
      simpa [ht0] using hh
    · have hAeq : A=r*c1' := by
        rw [ht1,h1] at hweighted
        have hh := (div_le_iff₀ hc1).1 hR1
        linarith
      have hside1 : ∀ l:ℤ, |(l:ℝ)-1/2| ≤ (n:ℝ)/2→
          proj (φ+D*l) (c-c0)+r*cos (b*((l:ℝ)-1/2)) ≤ A := by simpa [ht1] using hside
      have hh := halfinteger_pin (c-c0) hr hAeq ha ha' ν hν h1l h1u hN1 hL1 hU1 hside1
      rw [ht1,show D*(1/2)=D/2 by ring]; exact hh
  have hbezr : (q:ℝ)*m=(e:ℝ)+n*v := by exact_mod_cast hbez
  have hDrel : D=(e:ℝ)*b+2*π*v/m := by rw [hD,hb]; field_simp; linear_combination hbezr
  refine ⟨c0,c0+cis (φ+D*t),?_,?_,?_,hline⟩
  · intro hh
    have hz : cis (φ+D*t)=0 := by linear_combination -hh
    exact cis_ne_zero _ hz
  · rw [←hpoly]
    rcases hT with ht0|ht1
    · apply reflection_polygon m (by omega) c0 c (φ+D*t) (φ+(e:ℝ)*b*t) r 0 _ hline
      simp [ht0]
    · apply reflection_polygon m (by omega) c0 c (φ+D*t) (φ+(e:ℝ)*b*t) r v _ hline
      rw [ht1,hDrel]; ring
  · have hc0mem : c0∈affineSpan ℝ ({c0,c0+cis (φ+D*t)}:Set ℂ) := subset_affineSpan ℝ _ (by simp)
    rcases hT with ht0|ht1
    · apply reflection_polygon n (by omega) c0 c0 (φ+D*t) γ0 R (1+2*H) _ hc0mem
      rw [ht0,hφ]; push_cast; ring
    · apply reflection_polygon n (by omega) c0 c0 (φ+D*t) γ0 R (1+2*H+q) _ hc0mem
      rw [ht1,hφ,hD]; push_cast; ring

end Croft

theorem OMA.solution : type_of% @OMA.S_croft_optimal_axis.main := by
  intro m n hm hn hc c0 w0 hw0 c w hw
  obtain ⟨hw,hsub,hmax⟩ := hw
  have hR : 0 < ‖w0‖ := norm_pos_iff.mpr hw0
  have hr : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have he0 := Croft.cis_arg_mul_norm w0
  have he := Croft.cis_arg_mul_norm w
  have hsub' : regularPolygon m c ((‖w‖:ℂ)*Croft.cis w.arg) ⊆
      regularPolygon n c0 ((‖w0‖:ℂ)*Croft.cis w0.arg) := by simpa only [he,he0] using hsub
  have hmax' (c':ℂ) (r' γ':ℝ) (hr':0 < r')
      (hsub'' : regularPolygon m c' ((r':ℂ)*Croft.cis γ') ⊆ regularPolygon n c0 ((‖w0‖:ℂ)*Croft.cis w0.arg)) :
      r' ≤ ‖w‖ := by
    by_contra! h
    have hnz : (r':ℂ)*Croft.cis γ' ≠ 0 := mul_ne_zero (by exact_mod_cast hr'.ne') (Croft.cis_ne_zero _)
    have hh:=hmax c' ((r':ℂ)*Croft.cis γ') hnz (by simpa only [he0] using hsub'')
    have hlt := Croft.area_strict_radius m hm ‖w‖ r' w.arg γ' (norm_nonneg _) h c c'
    rw [he] at hlt
    exact (not_lt_of_ge hh) hlt
  simpa only [he,he0] using Croft.solve_geometry m n hm hn hc c0 c ‖w0‖ ‖w‖ w0.arg w.arg hR hr hsub' hmax'
end
