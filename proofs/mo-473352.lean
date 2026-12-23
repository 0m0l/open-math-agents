import OMAStatements.S_mo_473352

namespace Mo473352

open Real Set
open scoped RealInnerProductSpace

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def mk2 (a b : ℝ) : Plane := WithLp.toLp 2 ![a, b]

@[simp] lemma mk2_zero (a b : ℝ) : mk2 a b 0 = a := rfl
@[simp] lemma mk2_one (a b : ℝ) : mk2 a b 1 = b := rfl

noncomputable def rot90 (v : Plane) := mk2 (-(v 1)) (v 0)

noncomputable def cross (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

noncomputable def g (t : ℝ) := mk2 (cos t) (sin t)

-- Opposite boundary points have the same midpoint h t.
noncomputable def h (t : ℝ) :=
  mk2 ((sin (4*t) + 2*sin (2*t))/160) ((-cos (4*t) + 2*cos (2*t))/160)

noncomputable def z (t : ℝ) := g t + h t

noncomputable def vel (t : ℝ) := rot90 (g t) + (cos (3*t)/20) • g t

lemma plane_ext {u v : Plane} (h₀ : u 0 = v 0) (h₁ : u 1 = v 1) : u = v := by
  ext i
  fin_cases i <;> assumption

lemma deriv_mk2 {a b : ℝ → ℝ} {a' b' t : ℝ}
    (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun x => mk2 (a x) (b x)) (mk2 a' b') t := by
  have H : HasDerivAt (fun x => ![a x, b x]) ![a', b'] t := by
    apply hasDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact ha
    · exact hb
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t H

lemma deriv_g (t : ℝ) : HasDerivAt g (rot90 (g t)) t :=
  deriv_mk2 (hasDerivAt_cos t) (hasDerivAt_sin t)

lemma deriv_h (t : ℝ) : HasDerivAt h ((cos (3*t)/20) • g t) t := by
  have four := (hasDerivAt_id t).const_mul 4
  have two := (hasDerivAt_id t).const_mul 2
  have d := deriv_mk2 ((four.sin.add (two.sin.const_mul 2)).div_const 160)
    ((four.cos.neg.add (two.cos.const_mul 2)).div_const 160)
  convert d using 1 <;> first | rfl | skip
  apply plane_ext <;>
    simp [g, show 4*t = 3*t+t by ring, show 2*t = 3*t-t by ring,
      sin_add, cos_add, sin_sub, cos_sub] <;> ring

lemma deriv_z (t : ℝ) : HasDerivAt z (vel t) t := (deriv_g t).add (deriv_h t)

lemma continuous_z : Continuous z := continuous_iff_continuousAt.mpr fun t =>
  (deriv_z t).continuousAt

lemma continuous_vel : Continuous vel := by
  have H : Continuous (fun t => rot90 (g t)) := continuous_iff_continuousAt.mpr fun t =>
    (deriv_mk2 (hasDerivAt_sin t).neg (hasDerivAt_cos t)).continuousAt
  have G : Continuous g := continuous_iff_continuousAt.mpr fun t => (deriv_g t).continuousAt
  exact H.add ((continuous_cos.comp (continuous_const.mul continuous_id) |>.div_const _).smul G)

lemma g_add_pi (t : ℝ) : g (t + π) = -g t := by
  apply plane_ext <;> simp [g]

lemma h_add_pi (t : ℝ) : h (t + π) = h t := by
  apply plane_ext <;>
    simp [h, show 4*(t+π) = (4*t+2*π)+2*π by ring, show 2*(t+π) = 2*t+2*π by ring]

lemma z_periodic : Function.Periodic z (2*π) := by
  intro t
  simp [z, show t+2*π = t+π+π by ring, g_add_pi, h_add_pi]

lemma inner_plane (u v : Plane) : ⟪u,v⟫ = u 0*v 0 + u 1*v 1 := by
  change (∑ i : Fin 2, inner ℝ (u i) (v i)) = _
  simp [Fin.sum_univ_two, mul_comm]

lemma norm_vel_sq (t : ℝ) : ‖vel t‖^2 = 1 + (cos (3*t)/20)^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [vel, rot90, g]
  nlinarith only [sin_sq_add_cos_sq t,
    congrArg (fun w : ℝ => w * (cos (3*t)/20)^2) (sin_sq_add_cos_sq t)]

lemma norm_vel_add_pi (t : ℝ) : ‖vel (t+π)‖ = ‖vel t‖ := by
  have H := norm_vel_sq (t+π)
  rw [show 3*(t+π) = (3*t+π)+2*π by ring] at H
  simp at H
  nlinarith [norm_vel_sq t, norm_nonneg (vel t), norm_nonneg (vel (t+π))]

lemma norm_vel_lower (t : ℝ) : 1 ≤ ‖vel t‖ := by
  nlinarith [norm_vel_sq t, sq_nonneg (cos (3*t)/20), norm_nonneg (vel t)]

lemma norm_g (t : ℝ) : ‖g t‖ = 1 := by
  have H := EuclideanSpace.real_norm_sq_eq (g t)
  change ‖g t‖^2 = _ at H
  rw [Fin.sum_univ_two] at H
  change ‖g t‖^2 = cos t^2 + sin t^2 at H
  nlinarith [sin_sq_add_cos_sq t, norm_nonneg (g t)]

lemma norm_h (t : ℝ) : ‖h t‖ ≤ 1/20 := by
  have H := EuclideanSpace.real_norm_sq_eq (h t)
  rw [Fin.sum_univ_two] at H
  change ‖h t‖^2 = ((sin (4*t)+2*sin (2*t))/160)^2 + ((-cos (4*t)+2*cos (2*t))/160)^2 at H
  have hs : |sin (4*t) + 2*sin (2*t)| ≤ 3 := abs_le.mpr
    ⟨by linarith [neg_one_le_sin (4*t), neg_one_le_sin (2*t)],
     by linarith [sin_le_one (4*t), sin_le_one (2*t)]⟩
  have hc : |-cos (4*t) + 2*cos (2*t)| ≤ 3 := abs_le.mpr
    ⟨by linarith [cos_le_one (4*t), neg_one_le_cos (2*t)],
     by linarith [neg_one_le_cos (4*t), cos_le_one (2*t)]⟩
  nlinarith [sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2,
    sq_le_sq' (abs_le.mp hc).1 (abs_le.mp hc).2]

lemma cross_as_inner (u v : Plane) : cross u v = ⟪v, rot90 u⟫ := by
  simp [inner_plane, cross, rot90]
  ring

lemma norm_rot (v : Plane) : ‖rot90 v‖ = ‖v‖ := by
  have H := EuclideanSpace.real_norm_sq_eq (rot90 v)
  have J := EuclideanSpace.real_norm_sq_eq v
  rw [Fin.sum_univ_two] at H J
  change ‖rot90 v‖^2 = (-v 1)^2 + (v 0)^2 at H
  nlinarith [norm_nonneg v, norm_nonneg (rot90 v)]

lemma norm_vel_upper (t : ℝ) : ‖vel t‖ ≤ 21/20 := by
  have H := norm_vel_sq t
  nlinarith [sq_le_sq' (neg_one_le_cos (3*t)) (cos_le_one (3*t))]

lemma cross_vel_g (t : ℝ) : cross (vel t) (g t) = -1 := by
  simp [vel, rot90, g, cross]
  nlinarith only [sin_sq_add_cos_sq t]

lemma cross_sub_right (u v w : Plane) : cross u (v-w) = cross u v - cross u w := by
  simp [cross]
  ring

lemma support_ball {p : Plane} (hp : ‖p‖ < 1/3) (t : ℝ) :
    0 < cross (vel t) (p-z t) := by
  rw [show p-z t = (p-h t)-g t by unfold z; abel, cross_sub_right, cross_vel_g, cross_as_inner]
  have H := abs_real_inner_le_norm (p-h t) (rot90 (vel t))
  rw [norm_rot] at H
  have J := norm_sub_le p (h t)
  have B : ‖p-h t‖ < 1/2 := by linarith [norm_h t]
  have L := mul_le_mul_of_nonneg_left (norm_vel_upper t) (norm_nonneg (p-h t))
  linarith [(abs_le.mp H).1]

-- Factoring out the sine fixes the sign on each open half-period.
lemma cross_cut (s t : ℝ) :
    cross (g s) (z t-h s) = sin (t-s) *
      (1 + (sin (2*t+s)*cos (t-s) - sin (t+2*s))/40) := by
  have A : cos (4*t-s) - cos (3*s) = -2*sin (2*t+s)*sin (2*(t-s)) := by
    rw [cos_sub_cos]
    congr 2 <;> congr 1 <;> ring
  have B : cos (2*t+s) - cos (3*s) = -2*sin (t+2*s)*sin (t-s) := by
    rw [cos_sub_cos]
    congr 2 <;> congr 1 <;> ring
  rw [sin_two_mul] at A
  rw [cos_sub] at A
  rw [cos_add] at B
  simp [cross, z, g, h, sin_sub]
  simp only [sin_sub] at A B
  have C := cos_sub (4*s) s
  rw [show 4*s-s = 3*s by ring] at C
  have E := cos_add (2*s) s
  rw [show 2*s+s = 3*s by ring] at E
  linarith only [A, B, C, E]

lemma cut_factor_pos (s t : ℝ) :
    0 < 1 + (sin (2*t+s)*cos (t-s) - sin (t+2*s))/40 := by
  have H := abs_mul (sin (2*t+s)) (cos (t-s))
  have J := mul_le_mul (abs_sin_le_one (2*t+s)) (abs_cos_le_one (t-s))
    (abs_nonneg _) zero_le_one
  rw [← H] at J
  linarith [(abs_le.mp (J.trans_eq (one_mul _))).1, sin_le_one (t+2*s)]

lemma cross_cut_pos {s t : ℝ} (ht : t ∈ Ioo s (s+π)) : 0 < cross (g s) (z t-h s) := by
  rw [cross_cut]
  exact mul_pos (sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2]))
    (cut_factor_pos s t)

lemma cross_add_right (u v w : Plane) : cross u (v+w) = cross u v + cross u w := by
  simp [cross]
  ring

lemma cross_smul_right (u v : Plane) (r : ℝ) : cross u (r • v) = r * cross u v := by
  simp [cross]
  ring

lemma cross_g_g (a t : ℝ) : cross (g a) (g t) = sin (t-a) := by
  simp [cross, g, sin_sub]
  ring

lemma dot_g_g (a t : ℝ) : ⟪g a, g t⟫ = cos (t-a) := by
  simp [inner_plane, g, cos_sub]
  ring

-- On a semicircle the transverse coordinate changes sign. Its zero lies on the forward ray.
lemma ray_rep (s a : ℝ) : ∃ t k : ℝ, 0 < k ∧ z t-h s = k • g a := by
  let D (t : ℝ) := cross (g a) (z t-h s)
  have hc : Continuous D := by
    simp only [D, cross_as_inner]
    exact (continuous_z.sub continuous_const).inner continuous_const
  have E (t : ℝ) : |D t - sin (t-a)| ≤ 1/10 := by
    rw [show D t = cross (g a) (g t + (h t-h s)) by dsimp [D,z]; rw [add_sub_assoc],
      cross_add_right, cross_g_g, add_sub_cancel_left, cross_as_inner]
    have H := abs_real_inner_le_norm (h t-h s) (rot90 (g a))
    rw [norm_rot, norm_g, mul_one] at H
    linarith [norm_sub_le (h t) (h s), norm_h t, norm_h s]
  have L := (abs_le.mp (E (a-π/2))).2
  have R := (abs_le.mp (E (a+π/2))).1
  rw [show a-π/2-a = -(π/2) by ring, sin_neg, sin_pi_div_two] at L
  rw [add_sub_cancel_left, sin_pi_div_two] at R
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (f := D) (by linarith [pi_pos] : a-π/2 ≤ a+π/2)
    hc.continuousOn (show 0 ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  let w := z t-h s
  have hD : cross (g a) w = 0 := ht0
  have hw : w = ⟪w, g a⟫ • g a := by
    apply plane_ext <;> simp [inner_plane, g] <;> simp [cross, g] at hD
    · linear_combination -(w 0) * (sin_sq_add_cos_sq a) - sin a * hD
    · linear_combination -(w 1) * (sin_sq_add_cos_sq a) + cos a * hD
  have dw : 0 < ⟪w, g t⟫ := by
    change 0 < ⟪g t+h t-h s,g t⟫
    rw [add_sub_assoc, inner_add_left, dot_g_g, sub_self, cos_zero]
    have H := abs_real_inner_le_norm (h t-h s) (g t)
    rw [norm_g,mul_one] at H
    linarith [(abs_le.mp H).1, norm_sub_le (h t) (h s), norm_h t, norm_h s]
  rw [hw, real_inner_smul_left, dot_g_g] at dw
  have htcos := cos_nonneg_of_mem_Icc (show t-a ∈ Icc (-(π/2)) (π/2) from
    ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  exact ⟨t, _, (pos_of_mul_pos_left dw htcos), hw⟩

lemma ray_cover (s b : ℝ) (p : Plane) (hp : p ≠ h s) :
    ∃ r : ℝ, 0 < r ∧ ∃ t ∈ Ico b (b+2*π), p = h s + r • (z t-h s) := by
  let d := p - h s
  let c : ℂ := ⟨d 0, d 1⟩
  have hd : d ≠ 0 := sub_ne_zero.mpr hp
  have hc : c ≠ 0 := by
    intro he
    exact hd (plane_ext (congrArg Complex.re he) (congrArg Complex.im he))
  have hv : d = ‖c‖ • g c.arg := by
    apply plane_ext
    · exact (Complex.norm_mul_cos_arg c).symm
    · exact (Complex.norm_mul_sin_arg c).symm
  obtain ⟨u,k,hk,hu⟩ := ray_rep s c.arg
  have hπ : 0 < 2*π := by positivity
  let t := toIcoMod hπ b u
  have htu : z t = z u := (z_periodic.zsmul (toIcoDiv hπ b u) t).symm.trans
    (congrArg z (toIcoMod_add_toIcoDiv_zsmul hπ b u))
  refine ⟨‖c‖/k, div_pos (norm_pos_iff.mpr hc) hk, t, toIcoMod_mem_Ico hπ b u, ?_⟩
  rw [htu,hu,smul_smul,div_mul_cancel₀ _ hk.ne',← hv]
  dsimp [d]
  abel

open Real Set

noncomputable def β (t : ℝ) := arctan (cos (3*t)/20)

noncomputable def α (t : ℝ) := t - β t

lemma α_strictMono : StrictMono α := by
  apply strictMono_of_deriv_pos
  intro t
  have hc : HasDerivAt (fun u : ℝ => cos (3*u)/20) (-sin (3*t)*3/20) t := by
    exact (hasDerivAt_const_mul (x := t) (3 : ℝ)).cos.div_const 20
  have hdα : HasDerivAt α _ t := (hasDerivAt_id t).sub hc.arctan
  rw [hdα.deriv]
  have hs := neg_one_le_sin (3*t)
  have hd : 0 < 1+(cos (3*t)/20)^2 := by positivity
  field_simp [hd.ne']
  nlinarith [sq_nonneg (cos (3*t))]

lemma α_add_period (t : ℝ) : α (t+2*π) = α t+2*π := by
  unfold α β
  rw [show 3*(t+2*π) = ((3*t+2*π)+2*π)+2*π by ring, cos_add_two_pi, cos_add_two_pi,
    cos_add_two_pi]
  ring

lemma vel_scaled (t : ℝ) : cos (β t) • vel t = rot90 (g (α t)) := by
  have hc : cos (β t) ≠ 0 := (cos_arctan_pos _).ne'
  have ht : sin (β t) = (cos (3*t)/20) * cos (β t) := by
    apply (div_eq_iff hc).mp
    rw [← tan_eq_sin_div_cos, β, tan_arctan]
  ext i
  fin_cases i <;> simp [vel, rot90, g, α, sin_sub, cos_sub, ht] <;> ring

lemma support_vel_identity (t u : ℝ) :
    (cos (β t) * cos (β u)) * cross (vel t) (vel u) = sin (α u-α t) := by
  calc
    _ = cross (cos (β t) • vel t) (cos (β u) • vel u) := by simp [cross]; ring
    _ = _ := by simp [vel_scaled, cross, rot90, g, sin_sub]; ring

lemma support_deriv (dz : ∀ t, HasDerivAt z (vel t) t) (t u : ℝ) :
    HasDerivAt (fun s => cross (vel t) (z s - z t)) (cross (vel t) (vel u)) u := by
  have hc (i : Fin 2) : HasDerivAt (fun s => z s i) (vel u i) u :=
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (z u) i).comp_hasDerivAt u (dz u)
  exact (((hc 1).sub_const (z t 1)).const_mul _).sub (((hc 0).sub_const (z t 0)).const_mul _)

-- The increasing tangent angle makes each tangent line touch the curve at just one point.
lemma support_positive (dz : ∀ t, HasDerivAt z (vel t) t) (per : Function.Periodic z (2*π))
    {t u : ℝ} (htu : t < u) (hut : u < t+2*π) : 0 < cross (vel t) (z u-z t) := by
  let f (s : ℝ) := cross (vel t) (z s-z t)
  have hf (s : ℝ) : HasDerivAt f (cross (vel t) (vel s)) s := support_deriv dz t s
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun s => (hf s).continuousAt
  have hzero : f t = 0 := by simp [f, cross]
  have hend : f (t+2*π) = 0 := by simp [f, per t, cross]
  have hcos (v : ℝ) : 0 < cos (β t) * cos (β v) :=
    mul_pos (cos_arctan_pos _) (cos_arctan_pos _)
  by_cases hu : α u ≤ α t + π
  · have hm : StrictMonoOn f (Icc t u) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hfc.continuousOn
      intro v hv
      rw [interior_Icc] at hv
      rw [(hf v).deriv, ← mul_pos_iff_of_pos_left (hcos v), support_vel_identity]
      exact sin_pos_of_pos_of_lt_pi (sub_pos.mpr (α_strictMono hv.1))
        (by linarith [α_strictMono hv.2])
    simpa only [hzero] using hm (left_mem_Icc.mpr htu.le) (right_mem_Icc.mpr htu.le) htu
  · have hm : StrictAntiOn f (Icc u (t+2*π)) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hfc.continuousOn
      intro v hv
      rw [interior_Icc] at hv
      rw [(hf v).deriv]
      apply (Left.neg_of_mul_neg_right (a := cos (β t) * cos (β v)) · (hcos v).le)
      rw [support_vel_identity,
        ← sin_sub_two_pi (α v - α t)]
      have hr := α_strictMono hv.2
      rw [α_add_period] at hr
      apply sin_neg_of_neg_of_neg_pi_lt <;> linarith [α_strictMono hv.1]
    simpa only [hend] using hm (left_mem_Icc.mpr hut.le) (right_mem_Icc.mpr hut.le) hut

lemma period_representative {F : Type*} {f : ℝ → F} (per : Function.Periodic f (2*π))
    (t u : ℝ) : ∃ v ∈ Ico t (t+2*π), f v = f u := by
  have hp : 0 < 2*π := by positivity
  let v := toIcoMod hp t u
  obtain ⟨hv, k, hk⟩ := (toIcoMod_eq_iff hp (a := t) (b := u) (c := v)).mp rfl
  exact ⟨v, hv, by rw [hk, (per.zsmul k) v]⟩

lemma support_nonnegative (dz : ∀ t, HasDerivAt z (vel t) t) (per : Function.Periodic z (2*π))
    (t u : ℝ) : 0 ≤ cross (vel t) (z u-z t) := by
  obtain ⟨v, hv, heq⟩ := period_representative per t u
  rw [← heq]
  rcases hv.1.eq_or_lt with h | h
  · simp [← h, cross]
  · exact (support_positive dz per h hv.2).le

lemma z_injOn_period (dz : ∀ t, HasDerivAt z (vel t) t) (per : Function.Periodic z (2*π))
    (s : ℝ) : InjOn z (Ico s (s+2*π)) := by
  have hn {t u : ℝ} (ht : t ∈ Ico s (s+2*π)) (hu : u ∈ Ico s (s+2*π)) (hlt : t < u) :
      z t ≠ z u := by
    intro heq
    have hh := support_positive dz per hlt (by linarith [ht.1, hu.2])
    simp [heq, cross] at hh
  intro t ht u hu heq
  exact le_antisymm (le_of_not_gt fun h => hn hu ht h heq.symm)
    (le_of_not_gt fun h => hn ht hu h heq)

def K : Set Plane := {p | ∀ t : ℝ, 0 ≤ cross (vel t) (p-z t)}

lemma z_mem (t : ℝ) : z t ∈ K := fun u => support_nonnegative deriv_z z_periodic u t

lemma closed_K : IsClosed K := by
  rw [K, ofPred_forall]
  apply isClosed_iInter
  intro t
  simp only [cross_as_inner]
  exact isClosed_le continuous_const ((continuous_id.sub continuous_const).inner continuous_const)

lemma convex_K : Convex ℝ K := by
  intro x hx y hy a b ha hb hab t
  have H := add_nonneg (mul_nonneg ha (hx t)) (mul_nonneg hb (hy t))
  rw [cross_sub_right, cross_add_right, cross_smul_right, cross_smul_right]
  rw [cross_sub_right, cross_sub_right] at H
  linarith only [H, congrArg (fun q : ℝ => q * cross (vel t) (z t)) hab]

lemma ball_interior : Metric.ball (0 : Plane) (1/3) ⊆ interior K := by
  apply Metric.isOpen_ball.subset_interior_iff.mpr
  intro p hp t
  exact (support_ball (by simpa using hp) t).le

lemma h_interior (s : ℝ) : h s ∈ interior K :=
  ball_interior (by rw [Metric.mem_ball, dist_zero_right]; linarith [norm_h s])

lemma support_interior_pos {p : Plane} (hp : p ∈ interior K) (t : ℝ) :
    0 < cross (vel t) (p-z t) := by
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  have he : 0 < ε/2 := by positivity
  have hb : p + (ε/2) • g t ∈ Metric.ball p ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_g, mul_one,
      Real.norm_eq_abs, abs_of_pos he]
    linarith
  have H := hB hb t
  rw [show p + (ε/2) • g t - z t = (p-z t)+(ε/2) • g t by abel,
      cross_add_right, cross_smul_right, cross_vel_g] at H
  linarith

noncomputable def fan (s : ℝ) (p : ℝ × ℝ) : Plane := h s + p.1 • (z p.2-h s)

lemma fan_combo (s r t : ℝ) : fan s (r,t) = (1-r) • h s + r • z t := by
  simp [fan, sub_smul, smul_sub]
  abel

lemma fan_bound (s r t : ℝ) (hp : fan s (r,t) ∈ K) : r ≤ 1 := by
  have H := hp t
  rw [show fan s (r,t)-z t = (1-r) • (h s-z t) by
    rw [fan_combo]; simp only [smul_sub,sub_smul,one_smul]; abel, cross_smul_right] at H
  have J := support_interior_pos (h_interior s) t
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left H J)

lemma fan_mem (s r t : ℝ) (hr : r ∈ Icc 0 1) : fan s (r,t) ∈ K := by
  rw [fan_combo]
  exact convex_K (interior_subset (h_interior s)) (z_mem t) (sub_nonneg.mpr hr.2) hr.1 (by ring)

lemma fan_interior (s r t : ℝ) (hr : r ∈ Ioo 0 1) : fan s (r,t) ∈ interior K :=
  convex_K.openSegment_interior_self_subset_interior (h_interior s) (z_mem t)
    ⟨1-r, r, sub_pos.mpr hr.2, hr.1, by ring, (fan_combo s r t).symm⟩

lemma frontier_K : frontier K = range z := by
  ext p
  rw [frontier, closed_K.closure_eq]
  constructor
  · intro hp
    have hne : p ≠ h 0 := fun he => hp.2 (he ▸ h_interior 0)
    obtain ⟨r, hr, t, _, he⟩ := ray_cover 0 0 p hne
    change p = fan 0 (r,t) at he
    rw [he] at hp
    have hr1 := fan_bound 0 r t hp.1
    have h1 : r = 1 := hr1.eq_of_not_lt fun hh => hp.2 (fan_interior 0 r t ⟨hr,hh⟩)
    exact ⟨t, by simp [he, fan, h1]⟩
  · rintro ⟨t,rfl⟩
    refine ⟨z_mem t, fun hi => ?_⟩
    simpa [cross] using support_interior_pos hi t

lemma compact_K : IsCompact K := by
  have he : K = fan 0 '' (Icc 0 1 ×ˢ Icc 0 (2*π)) := by
    ext p
    constructor
    · intro hp
      by_cases he : p = h 0
      · exact ⟨(0,0), ⟨⟨le_rfl,zero_le_one⟩,⟨le_rfl,by positivity⟩⟩, by simp [he,fan]⟩
      obtain ⟨r,hr,t,ht,he⟩ := ray_cover 0 0 p he
      change p = fan 0 (r,t) at he
      exact ⟨(r,t), ⟨⟨hr.le,fan_bound 0 r t (he ▸ hp)⟩,⟨ht.1, by linarith [ht.2]⟩⟩,he.symm⟩
    · rintro ⟨⟨r,t⟩,hp,rfl⟩
      exact fan_mem 0 r t hp.1
  rw [he]
  exact (isCompact_Icc.prod isCompact_Icc).image
    (continuous_const.add (continuous_fst.smul ((continuous_z.comp continuous_snd).sub continuous_const)))

lemma fan_injective (s a : ℝ) : InjOn (fan s) (Ioo 0 1 ×ˢ Ioo a (a+π)) := by
  rintro ⟨r,t⟩ hr ⟨q,u⟩ hq he
  have order (r t q u : ℝ) (hq : 0 < q) (he : fan s (r,t) = fan s (q,u)) : r ≤ q := by
    have hi := congrArg (fun v => cross (vel t) (v-z t)) he
    have ex (r v : ℝ) : cross (vel t) (fan s (r,v)-z t) =
        (1-r)*cross (vel t) (h s-z t) + r*cross (vel t) (z v-z t) := by
      rw [fan_combo, cross_sub_right, cross_add_right, cross_smul_right, cross_smul_right,
        cross_sub_right, cross_sub_right]
      ring
    change cross (vel t) (fan s (r,t)-z t) = cross (vel t) (fan s (q,u)-z t) at hi
    rw [ex,ex,sub_self] at hi
    have hh := support_interior_pos (h_interior s) t
    have hz := mul_nonneg hq.le (z_mem u t)
    have h0 : cross (vel t) 0 = 0 := by simp [cross]
    rw [h0,mul_zero,add_zero] at hi
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (show 0 ≤ (q-r)*cross (vel t) (h s-z t) by
      linarith only [hi,hz]) hh)
  have eq := le_antisymm (order r t q u hq.1.1 he) (order q u r t hr.1.1 he.symm)
  subst q
  have hh : z t = z u := by
    simpa [fan, hr.1.1.ne'] using he
  have hi := z_injOn_period deriv_z z_periodic a
  exact Prod.ext rfl (hi ⟨hr.2.1.le, by linarith [hr.2.2, pi_pos]⟩
    ⟨hq.2.1.le, by linarith [hq.2.2, pi_pos]⟩ hh)

lemma K_subset_closedBall : K ⊆ Metric.closedBall 0 2 := by
  intro p hp
  by_cases he : p = h 0
  · rw [he, Metric.mem_closedBall, dist_zero_right]
    linarith [norm_h 0]
  obtain ⟨r,hr,t,_,he⟩ := ray_cover 0 0 p he
  change p = fan 0 (r,t) at he
  have hr1 := fan_bound 0 r t (he ▸ hp)
  rw [Metric.mem_closedBall, dist_zero_right, he, fan_combo]
  have hz : ‖z t‖ ≤ 1 + 1/20 := by
    exact (norm_add_le (g t) (h t)).trans (add_le_add (norm_g t).le (norm_h t))
  calc
    _ ≤ ‖(1-r) • h 0‖ + ‖r • z t‖ := norm_add_le _ _
    _ = (1-r)*‖h 0‖ + r*‖z t‖ := by
      rw [norm_smul,norm_smul,Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr hr1), abs_of_pos hr]
    _ ≤ (1-r)*(1/20) + r*(1+1/20) := add_le_add
      (mul_le_mul_of_nonneg_left (norm_h 0) (sub_nonneg.mpr hr1))
      (mul_le_mul_of_nonneg_left hz hr.le)
    _ ≤ 2 := by linarith

open Real Set

noncomputable def planarRotation (a : ℝ) (p : Plane) : Plane :=
  mk2 (cos a*p 0-sin a*p 1) (sin a*p 0+cos a*p 1)

noncomputable def thirdTurn : ℝ := 2*π/3

lemma planarRotation_add (a : ℝ) (p q : Plane) :
    planarRotation a (p+q) = planarRotation a p + planarRotation a q := by
  ext i
  fin_cases i <;> simp [planarRotation] <;> ring

lemma planarRotation_sub (a : ℝ) (p q : Plane) :
    planarRotation a (p-q) = planarRotation a p - planarRotation a q := by
  ext i
  fin_cases i <;> simp [planarRotation] <;> ring

lemma cross_rotation (a : ℝ) (p q : Plane) :
    cross (planarRotation a p) (planarRotation a q) = cross p q := by
  simp [cross, planarRotation]
  linear_combination (p 0*q 1-p 1*q 0) * sin_sq_add_cos_sq a

lemma g_turn (t : ℝ) : g (t+thirdTurn) = planarRotation thirdTurn (g t) := by
  ext i
  fin_cases i <;> simp [g, planarRotation, sin_add, cos_add] <;> ring

lemma h_turn (t : ℝ) : h (t+thirdTurn) = planarRotation thirdTurn (h t) := by
  have h4 : 4*(t+thirdTurn) = (4*t+thirdTurn)+2*π := by unfold thirdTurn; ring
  have h2 : 2*(t+thirdTurn) = (2*t-thirdTurn)+2*π := by unfold thirdTurn; ring
  ext i
  fin_cases i <;> simp [h, planarRotation, h4, h2, sin_add, cos_add, sin_sub, cos_sub] <;> ring

lemma z_turn (t : ℝ) : z (t+thirdTurn) = planarRotation thirdTurn (z t) := by
  simp only [z, g_turn, h_turn, planarRotation_add]

lemma vel_turn (t : ℝ) : vel (t+thirdTurn) = planarRotation thirdTurn (vel t) := by
  have h3 : 3*(t+thirdTurn) = 3*t+2*π := by unfold thirdTurn; ring
  ext i
  fin_cases i <;> simp [vel, g, rot90, planarRotation, h3, sin_add, cos_add] <;> ring

lemma thirdTurn_body {D : Set Plane}
    (memD : ∀ p, p ∈ D ↔ ∀ t, 0 ≤ cross (vel t) (p-z t)) :
    planarRotation thirdTurn '' D = D := by
  have move (p : Plane) : planarRotation thirdTurn p ∈ D ↔ p ∈ D := by
    rw [memD, memD]
    constructor
    · intro he t
      simpa only [vel_turn, z_turn, ← planarRotation_sub, cross_rotation] using he (t+thirdTurn)
    · intro he t
      obtain ⟨s, rfl⟩ : ∃ s, t = s+thirdTurn := ⟨t-thirdTurn, by ring⟩
      simpa only [vel_turn, z_turn, ← planarRotation_sub, cross_rotation] using he s
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (move q).mpr hq
  · intro hp
    let q := planarRotation (-thirdTurn) p
    have hq : planarRotation thirdTurn q = p := by
      ext i
      fin_cases i <;> simp [q, planarRotation] <;>
        first | linear_combination p 0 * sin_sq_add_cos_sq thirdTurn
              | linear_combination p 1 * sin_sq_add_cos_sq thirdTurn
    exact ⟨q, (move q).mp (hq ▸ hp), hq⟩

lemma support_strict_of_ne (dz : ∀ t, HasDerivAt z (vel t) t) (per : Function.Periodic z (2*π))
    {t u : ℝ} (hne : z t ≠ z u) : 0 < cross (vel t) (z u-z t) := by
  obtain ⟨v, hv, heq⟩ := period_representative per t u
  rw [← heq]
  exact support_positive dz per (lt_of_le_of_ne hv.1 fun h => hne (h ▸ heq)) hv.2

lemma strictConvex_K : StrictConvex ℝ K := by
  have contact {p : Plane} (hp : p ∈ K) {t : ℝ} (heq : cross (vel t) (p-z t) = 0) :
      p = z t := by
    have hn : p ∉ interior K := fun hi => (support_interior_pos hi t).ne' heq
    have hpf : p ∈ frontier K := ⟨subset_closure hp, hn⟩
    rw [frontier_K] at hpf
    obtain ⟨u, rfl⟩ := hpf
    by_contra hne
    exact (support_strict_of_ne deriv_z z_periodic (Ne.symm hne)).ne' heq
  intro x hx y hy hxy a b ha hb hab
  by_contra hn
  have hfxy : a • x+b • y ∈ frontier K := ⟨subset_closure (convex_K hx hy ha.le hb.le hab), hn⟩
  rw [frontier_K] at hfxy
  obtain ⟨t, ht⟩ := hfxy
  have hx0 := hx t
  have hy0 := hy t
  have hsum : a * cross (vel t) (x-z t) + b * cross (vel t) (y-z t) = 0 := by
    calc
      _ = cross (vel t) ((a • x+b • y)-z t) := by
        simp [cross]
        linear_combination (vel t 1*z t 0-vel t 0*z t 1) * hab
      _ = 0 := by simp [← ht, cross]
  have hx1 : cross (vel t) (x-z t) = 0 := by
    by_contra! hne
    exact (add_pos_of_pos_of_nonneg (mul_pos ha (lt_of_le_of_ne hx0 (Ne.symm hne)))
      (mul_nonneg hb.le hy0)).ne' hsum
  have hy1 : cross (vel t) (y-z t) = 0 := by
    rw [hx1, mul_zero, zero_add] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hb.ne'
  exact hxy ((contact hx hx1).trans (contact hy hy1).symm)

lemma thirdTurn_K : planarRotation thirdTurn '' K = K := thirdTurn_body (fun _ => Iff.rfl)

lemma mid_projection (t : ℝ) :
    h t 0 * g t 0 + h t 1 * g t 1 = 3 * sin (3*t) / 160 := by
  have H := sin_sub (4*t) t
  have J := sin_add (2*t) t
  rw [show 4*t-t = 3*t by ring] at H
  rw [show 2*t+t = 3*t by ring] at J
  simp [h, g]
  linarith only [H, J]

-- Three unit directions sum to zero. A center would have the same positive projection on each.
lemma not_central_of_support (K : Set Plane) (hz : ∀ t, z t ∈ K)
    (hs : ∀ p ∈ K, ∀ t : ℝ, 0 ≤ cross (vel t) (p-z t)) :
    ¬ OMA.S_mo_473352.IsCentrallySymmetric K := by
  rintro ⟨c, hc⟩
  have bound (t : ℝ) (ht : cos (3*t) = 0) :
      c 0 * g t 0 + c 1 * g t 1 = 3 * sin (3*t) / 160 := by
    have H := hs _ (hc _ (hz t)) (t+π)
    have J := hs _ (hc _ (hz (t+π))) t
    simp [cross, vel, z, rot90, g_add_pi, h_add_pi, ht,
      show 3*(t+π) = (3*t+π)+2*π by ring] at H J
    rw [← mid_projection]
    linarith only [H, J]
  have A := bound (π/6) (by rw [show 3*(π/6) = π/2 by ring, cos_pi_div_two])
  have B := bound (π-π/6) (by rw [show 3*(π-π/6) = π/2+2*π by ring]; simp)
  have C := bound (- (π/2)) (by rw [show 3*(-(π/2)) = π/2-2*π by ring]; simp)
  simp [g, show 3*(π/6) = π/2 by ring] at A
  simp [g, show 3*(π-π/6) = π/2+2*π by ring] at B
  simp [g, show 3*(-(π/2)) = π/2-2*π by ring] at C
  linarith only [A, B, C]

open MeasureTheory Set

-- The radial Jacobian is r times the oriented area of the radius and velocity vectors.
theorem sector_area {z v : ℝ → EuclideanSpace ℝ (Fin 2)} (m : EuclideanSpace ℝ (Fin 2))
    {a b : ℝ} (hab : a ≤ b) (hz : ∀ t, HasDerivAt z (v t) t)
    (hinj : InjOn (fun p : ℝ × ℝ => m + p.1 • (z p.2 - m)) (Ioo 0 1 ×ˢ Ioo a b))
    (hpos : ∀ t ∈ Icc a b, 0 ≤ (z t - m) 0 * v t 1 - (z t - m) 1 * v t 0) :
    (volume ((fun p : ℝ × ℝ => m + p.1 • (z p.2 - m)) '' (Icc 0 1 ×ˢ Icc a b))).toReal =
      (1 / 2) * ∫ t in a..b, ((z t - m) 0 * v t 1 - (z t - m) 1 * v t 0) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  let F (p : ℝ × ℝ) := e (m + p.1 • (z p.2 - m))
  let J (p : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ := (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ)
    !![(z p.2 - m) 0, p.1 * v p.2 0; (z p.2 - m) 1, p.1 * v p.2 1]).toContinuousLinearMap
  let c (t : ℝ) := (z t - m) 0 * v t 1 - (z t - m) 1 * v t 0
  have hdet (p : ℝ × ℝ) : (J p).det = p.1 * c p.2 := by
    simp only [J, c, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
    ring
  have hcoord (i : Fin 2) (t : ℝ) : HasDerivAt (fun x => (z x - m) i) (v t i) t :=
    ((PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).hasFDerivAt.comp_hasDerivAt t ((hz t).sub_const m))
  have hJ (p : ℝ × ℝ) : HasFDerivAt F (J p) p := by
    dsimp only [J]
    rw [Matrix.toLin_finTwoProd_toContinuousLinearMap]
    have h (i : Fin 2) := (hasFDerivAt_fst (𝕜 := ℝ)).mul
      ((hcoord i p.2).comp_hasFDerivAt p hasFDerivAt_snd)
    convert! ((h 0).const_add (m 0)).prodMk ((h 1).const_add (m 1)) using 2 <;>
      simp [add_comm, smul_smul]
  let S : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo a b
  let T : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc a b
  have hST : S =ᵐ[volume] T := Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hdiff : volume (F '' (T \ S)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun p _ => (hJ p).differentiableAt.differentiableWithinAt) (ae_eq_set.mp hST).2
  have himg : volume (F '' T) = volume (F '' S) := by
    apply le_antisymm
    · calc
        volume (F '' T) ≤ volume ((F '' S) ∪ (F '' (T \ S))) := by
          apply measure_mono
          rintro _ ⟨p, hp, rfl⟩
          by_cases h : p ∈ S
          · exact Or.inl ⟨p, h, rfl⟩
          · exact Or.inr ⟨p, ⟨hp, h⟩, rfl⟩
        _ ≤ _ := (measure_union_le _ _).trans (by rw [hdiff, add_zero])
    · exact measure_mono (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  have hpre : e ⁻¹' (F '' T) = (fun p : ℝ × ℝ => m + p.1 • (z p.2 - m)) '' T := by
    ext x
    constructor
    · rintro ⟨p, hp, h⟩
      exact ⟨p, hp, e.injective h⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  have hi : InjOn F S := fun _ hx _ hy h => hinj hx hy (e.injective h)
  have harea := integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun p _ => (hJ p).hasFDerivWithinAt) hi (fun _ => (1 : ℝ))
  have hone : (∫ x in Ioo (0 : ℝ) 1, x) = 1 / 2 := by
    rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    norm_num
  change (volume ((fun p : ℝ × ℝ => m + p.1 • (z p.2 - m)) '' T)).toReal = _
  rw [← hpre, he.measure_preimage_equiv, himg]
  simp only [setIntegral_const, smul_eq_mul, mul_one, Measure.real] at harea
  rw [harea]
  calc
    _ = ∫ p in S, p.1 * c p.2 := by
      apply setIntegral_congr_fun hS
      intro p hp
      change |(J p).det| = p.1 * c p.2
      rw [hdet, abs_of_nonneg (mul_nonneg hp.1.1.le (hpos _ ⟨hp.2.1.le, hp.2.2.le⟩))]
    _ = (∫ x in Ioo (0 : ℝ) 1, x) * ∫ t in Ioo a b, c t :=
      setIntegral_prod_mul (fun x : ℝ => x) c _ _
    _ = _ := by
      rw [hone, setIntegral_congr_set Ioo_ae_eq_Ioc, intervalIntegral.integral_of_le hab]

-- The difference between opposite area densities has a primitive vanishing at both ends.
lemma area_integrals_eq (s : ℝ) :
    (∫ t in s..s+π, cross (z t - h s) (vel t)) =
      ∫ t in s+π..s+2*π, cross (z t - h s) (vel t) := by
  let f (t : ℝ) := cross (z t - h s) (vel t)
  let A (t : ℝ) := 2 * cross (h t - h s) (g t)
  have hc : Continuous f := by
    let P (i : Fin 2) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i
    have hu (i : Fin 2) := (P i).continuous.comp (continuous_z.sub (continuous_const (y := h s)))
    have hw (i : Fin 2) := (P i).continuous.comp continuous_vel
    exact ((hu 0).mul (hw 1)).sub ((hu 1).mul (hw 0))
  have hj (t : ℝ) : HasDerivAt A (f t - f (t+π)) t := by
    have hc₁ (i : Fin 2) : HasDerivAt (fun x => (h x - h s) i)
        (((cos (3*t)/20) • g t) i) t :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).hasFDerivAt.comp_hasDerivAt t
        ((deriv_h t).sub_const (h s))
    have hc₂ (i : Fin 2) : HasDerivAt (fun x => g x i) (rot90 (g t) i) t :=
      (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).hasFDerivAt.comp_hasDerivAt t (deriv_g t)
    convert! (((hc₁ 0).mul (hc₂ 1)).sub ((hc₁ 1).mul (hc₂ 0))).const_mul 2 using 1
    simp [f, z, vel, cross, rot90, g_add_pi, h_add_pi, show 3*(t+π) = (3*t+π)+2*π by ring]
    ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := s) (b := s+π)
    (fun t _ => hj t) ((hc.sub (hc.comp (continuous_id.add_const π))).intervalIntegrable ..)
  have hcshift : Continuous (fun t => f (t + π)) := hc.comp (continuous_id.add_const π)
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable ..) (hcshift.intervalIntegrable ..),
    intervalIntegral.integral_comp_add_right] at H
  have hA₁ : A (s+π) = 0 := by simp [A, h_add_pi, cross]
  have hA₂ : A s = 0 := by simp [A, cross]
  rw [hA₁, hA₂, sub_self, sub_eq_zero, show s + π + π = s + 2*π by ring] at H
  exact H

section ArcLength

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E]

-- Equal nonzero speeds make the correspondence between short arcs arbitrarily close to an isometry.
lemma arc_local_comparison [NormedSpace ℝ E] {f g : ℝ → E} {u v : E} {t : ℝ}
    (hf : HasStrictDerivAt f u t) (hg : HasStrictDerivAt g v t)
    (huv : ‖u‖ = ‖v‖) (hpos : 0 < ‖v‖) {K : ℝ} (hK : 1 < K) :
    ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧ ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) ≤ K * dist (g x) (g y) := by
  let e := (K - 1) * ‖v‖ / (K + 1)
  have he : 0 < e := div_pos (mul_pos (sub_pos.mpr hK) hpos) (by linarith)
  have her : e * (K + 1) = (K - 1) * ‖v‖ := by dsimp [e]; field_simp
  have h₁ := (hasDerivAtFilter_iff_isLittleO.mp hf).bound he
  have h₂ := (hasDerivAtFilter_iff_isLittleO.mp hg).bound he
  have hc : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,t), dist (f p.1) (f p.2) ≤ K * dist (g p.1) (g p.2) := by
    filter_upwards [h₁, h₂] with p hp hq
    rcases p with ⟨x,y⟩
    dsimp only at hp hq ⊢
    rw [dist_eq_norm, dist_eq_norm]
    have hfu := norm_sub_norm_le (f x - f y) ((x-y) • u)
    have hgv := norm_sub_norm_le ((x-y) • v) (g x - g y)
    rw [norm_sub_rev ((x-y) • v) (g x - g y)] at hgv
    rw [norm_smul, huv] at hfu
    rw [norm_smul] at hgv
    have hupp : ‖f x - f y‖ ≤ (‖v‖ + e) * ‖x - y‖ := by nlinarith
    have hlow : (‖v‖ - e) * ‖x - y‖ ≤ ‖g x - g y‖ := by nlinarith
    calc
      _ ≤ _ := hupp
      _ = K * ((‖v‖ - e) * ‖x - y‖) := by
        have h : ‖v‖ + e = K * (‖v‖ - e) := by nlinarith
        rw [h, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by linarith)
  obtain ⟨U, hU, ht, hs⟩ := exists_nhds_square hc
  exact ⟨U, hU, ht, fun x hx y hy => hs (mk_mem_prod hx hy)⟩

variable [MeasurableSpace E] [BorelSpace E]

lemma arc_measure_le_of_dist {f g : ℝ → E} {s : Set ℝ} (hg : InjOn g s)
    {K : ℝ≥0} (hK : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * dist (g x) (g y)) :
    μH[1] (f '' s) ≤ K * μH[1] (g '' s) := by
  let F := f ∘ Function.invFunOn g s
  have hF {x} (hx : x ∈ s) : F (g x) = f x := congrArg f (hg.leftInvOn_invFunOn hx)
  have hLip : LipschitzOnWith K F (g '' s) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    simpa only [hF hx, hF hy] using hK x hx y hy
  have hIm : F '' (g '' s) = f '' s := by
    rw [image_image]
    exact image_congr fun _ hx => hF hx
  simpa only [hIm, ENNReal.rpow_one] using hLip.hausdorffMeasure_image_le (d := 1) zero_le_one

lemma arc_measure_split {f : ℝ → E} (hf : Continuous f) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hi : InjOn f (Icc a c)) :
    μH[1] (f '' Icc a c) = μH[1] (f '' Icc a b) + μH[1] (f '' Icc b c) := by
  let := Measure.nullSingletonClass_hausdorff E (d := 1) zero_lt_one
  have hU : Icc a b ∪ Icc b c = Icc a c := by ext x; simp only [mem_union, mem_Icc]; grind
  rw [← hU, image_union, measure_union₀ ((isCompact_Icc.image hf).isClosed.measurableSet.nullMeasurableSet)]
  apply measure_mono_null (t := {f b}) _ (measure_singleton _)
  rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,hyx⟩⟩
  have : y = x := hi ⟨hab.trans hy.1, hy.2⟩ ⟨hx.1, hx.2.trans hbc⟩ hyx
  have : x = b := le_antisymm hx.2 (this ▸ hy.1)
  simp [this]

lemma arc_measure_le_of_local_comparison {f g : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hg : Continuous g) (hfi : InjOn f (Icc a b)) (hgi : InjOn g (Icc a b))
    {K : ℝ≥0}
    (hloc : ∀ t ∈ Icc a b, ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, dist (f x) (f y) ≤ K * dist (g x) (g y)) :
    μH[1] (f '' Icc a b) ≤ K * μH[1] (g '' Icc a b) := by
  classical
  choose U hU hmem hUxy using fun t : Icc a b => hloc t t.2
  obtain ⟨p,hp₀,hp,⟨N,hN⟩,hstep⟩ :=
    exists_monotone_Icc_subset_open_cover_Icc hab
      (c := fun i : Icc a b => Subtype.val ⁻¹' U i)
      (fun i => (hU i).preimage continuous_subtype_val)
      (fun i _ => mem_iUnion.mpr ⟨i, hmem i⟩)
  have := Measure.nullSingletonClass_hausdorff E (d := 1) zero_lt_one
  have H (n : ℕ) : μH[1] (f '' Icc a (p n : ℝ)) ≤ K * μH[1] (g '' Icc a (p n : ℝ)) := by
    induction n with
    | zero => simp [hp₀]
    | succ n ih =>
      have hmn : (p n : ℝ) ≤ p (n+1) := hp (Nat.le_succ n)
      have hs : Icc a (p (n+1) : ℝ) ⊆ Icc a b := Icc_subset_Icc_right (p (n+1)).2.2
      have hs' : Icc (p n : ℝ) (p (n+1) : ℝ) ⊆ Icc a b :=
        Icc_subset_Icc (p n).2.1 (p (n+1)).2.2
      obtain ⟨i, hi⟩ := hstep n
      have ht {x : ℝ} (hx : x ∈ Icc (p n : ℝ) (p (n+1) : ℝ)) : x ∈ U i :=
        hi (show (⟨x, hs' hx⟩ : Icc a b) ∈ Icc (p n) (p (n+1)) from hx)
      rw [arc_measure_split hf (p n).2.1 hmn (hfi.mono hs),
        arc_measure_split hg (p n).2.1 hmn (hgi.mono hs), mul_add]
      exact add_le_add ih (arc_measure_le_of_dist (hgi.mono hs')
        (fun x hx y hy => hUxy i x (ht hx) y (ht hy)))
  simpa only [hN N le_rfl] using H N

lemma arc_measure_eq_of_speed [NormedSpace ℝ E] {f g u v : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ t, HasDerivAt f (u t) t) (hg : ∀ t, HasDerivAt g (v t) t)
    (hu : Continuous u) (hv : Continuous v) (hfi : InjOn f (Icc a b)) (hgi : InjOn g (Icc a b))
    (hsp : ∀ t ∈ Icc a b, ‖u t‖ = ‖v t‖) (hpos : ∀ t ∈ Icc a b, 0 < ‖v t‖) :
    μH[1] (f '' Icc a b) = μH[1] (g '' Icc a b) := by
  have fcont : Continuous f := continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt
  have gcont : Continuous g := continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt
  have sf (t) := hasStrictDerivAt_of_hasDerivAt_of_continuousAt (.of_forall hf) (hu.continuousAt (x := t))
  have sg (t) := hasStrictDerivAt_of_hasDerivAt_of_continuousAt (.of_forall hg) (hv.continuousAt (x := t))
  have close {x y : ℝ≥0∞} (h : ∀ K : ℝ≥0, 1 < K → x ≤ K * y) : x ≤ y := by
    have H : Tendsto (fun K : ℝ≥0 => (K : ℝ≥0∞) * y) (𝓝[>] (1 : ℝ≥0)) (𝓝 (1 * y)) :=
      ENNReal.Tendsto.mul_const ((ENNReal.continuous_coe.tendsto 1).mono_left nhdsWithin_le_nhds) (by simp)
    simpa using ge_of_tendsto H (eventually_mem_nhdsWithin.mono fun K hK => h K hK)
  apply le_antisymm <;> apply close <;> intro K hK
  · exact arc_measure_le_of_local_comparison hab fcont gcont hfi hgi
      (fun t ht => arc_local_comparison (sf t) (sg t) (hsp t ht) (hpos t ht) (show (1 : ℝ) < K from hK))
  · exact arc_measure_le_of_local_comparison hab gcont fcont hgi hfi
      (fun t ht => arc_local_comparison (sg t) (sf t) (hsp t ht).symm (hsp t ht ▸ hpos t ht)
        (show (1 : ℝ) < K from hK))

lemma arc_measure_eq_of_periodic_speed [NormedSpace ℝ E] {z v : ℝ → E} {T : ℝ}
    (hT : 0 ≤ T) (hz : ∀ t, HasDerivAt z (v t) t) (hv : Continuous v)
    (hi : ∀ t, InjOn z (Icc t (t + T))) (hp : ∀ t, ‖v (t + T)‖ = ‖v t‖)
    (hpos : ∀ t, 0 < ‖v t‖) (t : ℝ) :
    μH[1] (z '' Icc t (t + T)) = μH[1] (z '' Icc (t + T) (t + 2*T)) := by
  have H (x : ℝ) (hx : x ∈ Icc t (t + T)) : x + T ∈ Icc (t + T) (t + T + T) :=
    ⟨add_le_add_left hx.1 T, add_le_add_left hx.2 T⟩
  have Hi : InjOn (fun x => z (x + T)) (Icc t (t + T)) := by
    intro x hx y hy he
    exact add_right_cancel (hi (t + T) (H x hx) (H y hy) he)
  have heq := arc_measure_eq_of_speed (show t ≤ t + T by linarith) hz
    (fun x => (hz (x+T)).comp_add_const x T) hv (hv.comp (continuous_id.add_const T))
    (hi t) Hi (fun x _ => (hp x).symm) (fun x _ => hpos (x+T))
  rw [show t + 2*T = t + T + T by ring, ← image_add_const_Icc, image_image]
  exact heq

end ArcLength

open Set MeasureTheory Real OMA.S_mo_473352
open scoped ENNReal RealInnerProductSpace

-- Both pieces contain the same part of the cutting line in their frontier.
lemma sector_frontier_positive {E : Type*} [TopologicalSpace E] {K A B : Set E} {F : E → ℝ}
    (hk : IsClosed K) (hfront : frontier K = A ∪ B) (hf : Continuous F) (ho : IsOpenMap F)
    (hA : ∀ x ∈ A, 0 ≤ F x) (hB : ∀ x ∈ B, F x ≤ 0) :
    frontier (K ∩ F ⁻¹' Ici 0) = A ∪ (K ∩ F ⁻¹' {0}) := by
  ext x
  have hb : (x ∈ K ∧ x ∉ interior K) ↔ x ∈ A ∨ x ∈ B := by
    simpa only [frontier, hk.closure_eq, mem_sdiff, mem_union] using Set.ext_iff.mp hfront x
  have hi : x ∈ interior K → x ∈ K := fun h => interior_subset h
  rw [frontier, (hk.inter (isClosed_Ici.preimage hf)).closure_eq, interior_inter,
    ← ho.preimage_interior_eq_interior_preimage hf, interior_Ici]
  simp only [mem_sdiff, mem_inter_iff, mem_preimage, mem_Ici, mem_Ioi, mem_union, mem_singleton_iff]
  specialize hA x
  specialize hB x
  grind

lemma perimeter_two_arcs {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {z : ℝ → E} {K : Set E} {F : E → ℝ} {a b c : ℝ}
    (hfront : frontier K = z '' Icc a b ∪ z '' Icc b c)
    (hk : IsClosed K) (hf : Continuous F) (ho : IsOpenMap F)
    (h₁ : F (z a) = 0) (h₂ : F (z b) = 0) (h₃ : F (z c) = 0)
    (hp : ∀ t ∈ Ioo a b, 0 < F (z t)) (hn : ∀ t ∈ Ioo b c, F (z t) < 0)
    (hArc : μH[1] (z '' Icc a b) = μH[1] (z '' Icc b c)) :
    μH[1] (frontier (K ∩ F ⁻¹' Ici 0)) = μH[1] (frontier (K ∩ F ⁻¹' Iic 0)) := by
  have pos' {A B : ℝ} {q : E → ℝ} (hA : q (z A) = 0) (hB : q (z B) = 0)
      (h : ∀ t ∈ Ioo A B, 0 < q (z t)) :
      (∀ x ∈ z '' Icc A B, 0 ≤ q x) ∧
      (z '' Icc A B ∩ (K ∩ q ⁻¹' {0})) ⊆ {z A, z B} := by
    constructor
    · rintro _ ⟨t, ⟨hl,hr⟩, rfl⟩
      rcases hl.eq_or_lt with rfl | hl
      · exact hA.ge
      rcases hr.eq_or_lt with rfl | hr
      · exact hB.ge
      exact (h t ⟨hl,hr⟩).le
    · rintro _ ⟨⟨t,⟨hl,hr⟩,rfl⟩,_,ht⟩
      change q (z t) = 0 at ht
      rcases hl.eq_or_lt with rfl | hl
      · simp
      rcases hr.eq_or_lt with rfl | hr
      · simp
      exact ((h t ⟨hl,hr⟩).ne' ht).elim
  have p := pos' h₁ h₂ hp
  have n := pos' (q := fun x => -F x) (by simp [h₂]) (by simp [h₃])
    (fun t ht => neg_pos.mpr (hn t ht))
  have negI : (fun x => -F x) ⁻¹' Ici 0 = F ⁻¹' Iic 0 := by ext; simp
  have neg0 : (fun x => -F x) ⁻¹' {0} = F ⁻¹' {0} := by ext; simp
  rw [sector_frontier_positive hk hfront hf ho p.1 (fun x hx => neg_nonneg.mp (n.1 x hx)),
    ← negI, sector_frontier_positive (F := fun x => -F x) hk (hfront.trans (union_comm _ _)) hf.neg
      (IsOpenMap.comp (Homeomorph.neg ℝ).isOpenMap ho) n.1 (fun x hx => neg_nonpos.mpr (p.1 x hx)), neg0]
  have hline := (hk.inter (isClosed_singleton.preimage hf : IsClosed (F ⁻¹' {0}))).measurableSet
  have := Measure.nullSingletonClass_hausdorff E (d := 1) zero_lt_one
  have n' := n.2
  rw [neg0] at n'
  have hz (x y : E) : μH[1] ({x,y} : Set E) = 0 :=
    ((finite_singleton y).insert x).countable.measure_zero _
  rw [measure_union₀ hline.nullMeasurableSet (measure_mono_null p.2 (hz _ _)),
    measure_union₀ hline.nullMeasurableSet (measure_mono_null n' (hz _ _)), hArc]

open OMA.S_mo_473352 MeasureTheory

noncomputable def cut (s : ℝ) (p : Plane) := cross (g s) (p - h s)

lemma cut_add_pi (s : ℝ) (p : Plane) : cut (s+π) p = -cut s p := by
  simp [cut, g_add_pi, h_add_pi, cross]
  ring

lemma cut_inner (s : ℝ) (p : Plane) : cut s p = ⟪p - z s, rot90 (g s)⟫ := by
  rw [← cross_as_inner]
  simp [cut, cross, z]
  ring

lemma halfPlane_cut (s : ℝ) : halfPlane (z s) (rot90 (g s)) = (cut s) ⁻¹' Ici 0 := by
  ext p
  exact iff_of_eq (congrArg (0 ≤ ·) (cut_inner s p).symm)

lemma halfPlane_neg_cut (s : ℝ) : halfPlane (z s) (-(rot90 (g s))) = (cut s) ⁻¹' Iic 0 := by
  ext p
  change 0 ≤ ⟪p-z s, -(rot90 (g s))⟫ ↔ cut s p ≤ 0
  rw [inner_neg_right, neg_nonneg, cut_inner]

lemma cut_sector (s : ℝ) : K ∩ ((cut s) ⁻¹' Ici 0) = fan s '' (Icc 0 1 ×ˢ Icc s (s+π)) := by
  have C (r t : ℝ) : cut s (fan s (r,t)) = r * cut s (z t) := by
    simp [cut, fan, cross_smul_right]
  ext p
  constructor
  · intro ⟨hp, hd⟩
    change 0 ≤ cut s p at hd
    by_cases he : p = h s
    · exact ⟨(0,s), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by linarith [pi_pos]⟩⟩, by simp [he,fan]⟩
    obtain ⟨r, hr, t, ht, he⟩ := ray_cover s s p he
    change p = fan s (r,t) at he
    have hu : t ≤ s+π := by
      by_contra! hgt
      have hn : 0 < cut (s+π) (z t) := cross_cut_pos ⟨hgt, by linarith [ht.2]⟩
      rw [cut_add_pi] at hn
      rw [he, C] at hd
      exact (mul_neg_of_pos_of_neg hr (neg_pos.mp hn)).not_ge hd
    exact ⟨(r,t), ⟨⟨hr.le,fan_bound s r t (he ▸ hp)⟩,⟨ht.1,hu⟩⟩, he.symm⟩
  · rintro ⟨⟨r,t⟩, ⟨hr,ht⟩, rfl⟩
    refine ⟨fan_mem s r t hr, ?_⟩
    change 0 ≤ cut s (fan s (r,t))
    rw [C, cut, cross_cut]
    exact mul_nonneg hr.1 (mul_nonneg (sin_nonneg_of_mem_Icc
      ⟨by linarith [ht.1], by linarith [ht.2]⟩) (cut_factor_pos s t).le)

lemma cut_volume_eq (s : ℝ) :
    volume (K ∩ halfPlane (z s) (rot90 (g s))) =
      volume (K ∩ halfPlane (z s) (-(rot90 (g s)))) := by
  have finK : volume K ≠ ⊤ := compact_K.measure_lt_top.ne
  apply (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top_of_subset inter_subset_left finK)
    (measure_ne_top_of_subset inter_subset_left finK)).mp
  have hand (a : ℝ) : (volume (K ∩ ((cut a) ⁻¹' Ici 0))).toReal =
      1/2 * ∫ t in a..a+π, cross (z t-h a) (vel t) := by
    rw [cut_sector]
    apply sector_area (h a) (by linarith [pi_pos]) deriv_z (fan_injective a a)
    intro t _
    have H := support_interior_pos (h_interior a) t
    unfold cross at H
    simp at H ⊢
    linarith only [H]
  have negI : (cut s) ⁻¹' Iic 0 = (cut (s+π)) ⁻¹' Ici 0 := by
    ext p
    change cut s p ≤ 0 ↔ 0 ≤ cut (s+π) p
    rw [cut_add_pi, neg_nonneg]
  rw [halfPlane_cut, halfPlane_neg_cut, negI, hand, hand, h_add_pi,
    show s+π+π = s+2*π by ring, area_integrals_eq]

lemma cut_perimeter_eq (s : ℝ) :
    μH[1] (frontier (K ∩ halfPlane (z s) (rot90 (g s)))) =
      μH[1] (frontier (K ∩ halfPlane (z s) (-(rot90 (g s))))) := by
  have harc := arc_measure_eq_of_periodic_speed pi_pos.le deriv_z continuous_vel
    (fun t => (z_injOn_period deriv_z z_periodic t).mono
      (show Icc t (t+π) ⊆ Ico t (t+2*π) from fun _ hx =>
        ⟨hx.1, by linarith [hx.2,pi_pos]⟩))
    norm_vel_add_pi (fun t => lt_of_lt_of_le zero_lt_one (norm_vel_lower t)) s
  let n := rot90 (g s)
  have hn : ⟪n,n⟫ = 1 := by rw [real_inner_self_eq_norm_sq, norm_rot, norm_g, one_pow]
  have F : cut s = (innerSL ℝ n) ∘ (fun p => p-z s) := by
    funext p
    rw [cut_inner]
    exact real_inner_comm _ _
  have hcont : Continuous (cut s) := F ▸
    (innerSL ℝ n).continuous.comp (continuous_id.sub continuous_const)
  have hopen : IsOpenMap (cut s) := by
    rw [F]
    apply IsOpenMap.comp ((innerSL ℝ n).isOpenMap _) (isOpenMap_sub_right _)
    intro r
    refine ⟨r • n, ?_⟩
    rw [innerSL_apply_apply, real_inner_smul_right, hn, mul_one]
  have hfront : frontier K = z '' Icc s (s+π) ∪ z '' Icc (s+π) (s+2*π) := by
    rw [frontier_K, ← image_union]
    apply Subset.antisymm _ (image_subset_range _ _)
    rintro _ ⟨t,rfl⟩
    obtain ⟨u,hu,he⟩ := period_representative z_periodic s t
    exact ⟨u, by simp only [mem_union,mem_Icc]; grind [hu.1,hu.2], he⟩
  have h₁ : cut s (z s) = 0 := by simp [cut,cross_cut]
  have h₂ : cut s (z (s+π)) = 0 := by simp [cut,cross_cut]
  have h₃ : cut s (z (s+2*π)) = 0 := by rw [z_periodic s,h₁]
  rw [halfPlane_cut, halfPlane_neg_cut]
  apply perimeter_two_arcs hfront closed_K hcont hopen h₁ h₂ h₃ (fun _ ht => cross_cut_pos ht) _ harc
  intro t ht
  have H : 0 < cut (s+π) (z t) := cross_cut_pos ⟨ht.1, by linarith [ht.2]⟩
  simpa only [cut_add_pi, neg_pos] using H

end Mo473352

open Mo473352

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_473352.main) := by
  intro hall
  apply not_central_of_support K z_mem (fun _ hp => hp)
  apply hall K compact_K convex_K ⟨h 0, h_interior 0⟩
  intro x hx
  rw [frontier_K] at hx
  obtain ⟨s,rfl⟩ := hx
  refine ⟨rot90 (g s), ?_, cut_volume_eq s, cut_perimeter_eq s⟩
  intro H
  have E := congrArg norm H
  rw [norm_rot, norm_g, norm_zero] at E
  exact one_ne_zero E
