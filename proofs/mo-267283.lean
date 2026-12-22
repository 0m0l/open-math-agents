import OMAStatements.S_mo_267283
import Mathlib
-- Credit: @pankajarm

open Real Set MeasureTheory intervalIntegral

namespace X345w3

open OMA.S_mo_267283

lemma hasDerivAt_Fc (α β γ u : ℝ) :
    HasDerivAt (fun u => (α + β*u + γ*u^2 - 2*γ) * sin u + (β + 2*γ*u) * cos u)
      ((α + β*u + γ*u^2) * cos u) u := by
  have h1 : HasDerivAt (fun u => α + β*u + γ*u^2 - 2*γ) (β + 2*γ*u) u :=
    (((((hasDerivAt_id' u).const_mul β).const_add α).add
      ((hasDerivAt_pow 2 u).const_mul γ)).sub_const (2*γ)).congr_deriv (by norm_num; ring)
  have h2 : HasDerivAt (fun u => β + 2*γ*u) (2*γ) u :=
    (((hasDerivAt_id' u).const_mul (2*γ)).const_add β).congr_deriv (by ring)
  exact ((h1.mul (hasDerivAt_sin u)).add (h2.mul (hasDerivAt_cos u))).congr_deriv (by ring)

lemma hasDerivAt_Fs (α β γ u : ℝ) :
    HasDerivAt (fun u => -(α + β*u + γ*u^2 - 2*γ) * cos u + (β + 2*γ*u) * sin u)
      ((α + β*u + γ*u^2) * sin u) u := by
  have h1 : HasDerivAt (fun u => -(α + β*u + γ*u^2 - 2*γ)) (-(β + 2*γ*u)) u :=
    (((((hasDerivAt_id' u).const_mul β).const_add α).add
      ((hasDerivAt_pow 2 u).const_mul γ)).sub_const (2*γ)).neg.congr_deriv (by norm_num; ring)
  have h2 : HasDerivAt (fun u => β + 2*γ*u) (2*γ) u :=
    (((hasDerivAt_id' u).const_mul (2*γ)).const_add β).congr_deriv (by ring)
  exact ((h1.mul (hasDerivAt_cos u)).add (h2.mul (hasDerivAt_sin u))).congr_deriv (by ring)

lemma int_cos (α β γ l h : ℝ) : ∫ u in l..h, (α + β*u + γ*u^2) * cos u =
    ((α + β*h + γ*h^2 - 2*γ) * sin h + (β + 2*γ*h) * cos h)
      - ((α + β*l + γ*l^2 - 2*γ) * sin l + (β + 2*γ*l) * cos l) :=
  integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_Fc α β γ u)
    (by apply Continuous.intervalIntegrable; fun_prop)

lemma int_sin (α β γ l h : ℝ) : ∫ u in l..h, (α + β*u + γ*u^2) * sin u =
    (-(α + β*h + γ*h^2 - 2*γ) * cos h + (β + 2*γ*h) * sin h)
      - (-(α + β*l + γ*l^2 - 2*γ) * cos l + (β + 2*γ*l) * sin l) :=
  integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_Fs α β γ u)
    (by apply Continuous.intervalIntegrable; fun_prop)

lemma piece {f F : ℝ → ℝ} {l h : ℝ} (hlh : l ≤ h) (hF : Continuous F)
    (e : ∀ u ∈ Ioc l h, f u = F u) :
    IntervalIntegrable f volume l h ∧ ∫ u in l..h, f u = ∫ u in l..h, F u := by
  have hae : ∀ᵐ u ∂volume, u ∈ uIoc l h → f u = F u :=
    ae_of_all _ (fun u hu => e u (by rwa [uIoc_of_le hlh] at hu))
  refine ⟨?_, integral_congr_ae hae⟩
  have H := hF.intervalIntegrable (μ := volume) l h
  rw [intervalIntegrable_iff, uIoc_of_le hlh] at H ⊢
  exact H.congr_fun (fun u hu => (e u hu).symm) measurableSet_Ioc

lemma T_eq : T = π / 2 := rfl

lemma rad_split (p : Params) (hp : IsGerver p) (g : ℝ → ℝ) (hg : Continuous g) :
    IntervalIntegrable (fun u => radius p u * g u) volume 0 T ∧
    ∫ u in (0:ℝ)..T, radius p u * g u =
      (∫ u in (0:ℝ)..p.φ, (1/2) * g u) + (∫ u in p.φ..p.θ, ((1 + p.a + u - p.φ)/2) * g u)
      + (∫ u in p.θ..(T - p.θ), (p.a + u - p.φ) * g u)
      + (∫ u in (T - p.θ)..(T - p.φ),
          (p.b - (T - u - p.φ) * (1 + p.a) / 2 - (T - u - p.φ)^2 / 4) * g u) := by
  obtain ⟨h1, h2, h3, -⟩ := hp
  have hT : T = π / 2 := rfl
  have hpi := pi_pos
  have o3 : p.θ ≤ T - p.θ := by rw [hT]; linarith
  have o4 : T - p.θ ≤ T - p.φ := by linarith
  have o5 : T - p.φ ≤ T := by linarith
  obtain ⟨I1, E1⟩ := piece (f := fun u => radius p u * g u) (F := fun u => (1/2) * g u)
    h1.le (by fun_prop) (fun u hu => by simp only [radius, if_pos hu.2])
  obtain ⟨I2, E2⟩ := piece (f := fun u => radius p u * g u)
    (F := fun u => ((1 + p.a + u - p.φ)/2) * g u)
    h2 (by fun_prop) (fun u hu => by
      simp only [radius, if_neg (not_le.mpr hu.1), if_pos hu.2])
  obtain ⟨I3, E3⟩ := piece (f := fun u => radius p u * g u)
    (F := fun u => (p.a + u - p.φ) * g u)
    o3 (by fun_prop) (fun u hu => by
      simp only [radius, if_neg (not_le.mpr (lt_of_le_of_lt h2 hu.1)),
        if_neg (not_le.mpr hu.1), if_pos hu.2])
  obtain ⟨I4, E4⟩ := piece (f := fun u => radius p u * g u)
    (F := fun u => (p.b - (T - u - p.φ) * (1 + p.a) / 2 - (T - u - p.φ)^2 / 4) * g u)
    o4 (by fun_prop) (fun u hu => by
      simp only [radius, if_neg (not_le.mpr (lt_of_le_of_lt (h2.trans o3) hu.1)),
        if_neg (not_le.mpr (lt_of_le_of_lt o3 hu.1)),
        if_neg (not_le.mpr hu.1), if_pos hu.2])
  obtain ⟨I5, E5⟩ := piece (f := fun u => radius p u * g u)
    (F := fun _ => 0)
    o5 (by fun_prop) (fun u hu => by
      simp only [radius, if_neg (not_le.mpr (lt_of_le_of_lt ((h2.trans o3).trans o4) hu.1)),
        if_neg (not_le.mpr (lt_of_le_of_lt (o3.trans o4) hu.1)),
        if_neg (not_le.mpr (lt_of_le_of_lt o4 hu.1)),
        if_neg (not_le.mpr hu.1), zero_mul])
  refine ⟨I1.trans (I2.trans (I3.trans (I4.trans I5))), ?_⟩
  rw [← integral_add_adjacent_intervals I1 (I2.trans (I3.trans (I4.trans I5))),
    ← integral_add_adjacent_intervals I2 (I3.trans (I4.trans I5)),
    ← integral_add_adjacent_intervals I3 (I4.trans I5),
    ← integral_add_adjacent_intervals I4 I5, E1, E2, E3, E4, E5]
  rw [intervalIntegral.integral_zero]
  ring

lemma Ic_val (p : Params) (hp : IsGerver p) :
    4 * (1 - x p 0) = (2 / 3 : ℝ) * ((2 * p.a + 1) * sin p.φ + 2 * (p.b + 1) * cos p.φ) := by
  have hs := (rad_split p hp cos continuous_cos).2
  have hx : 1 - x p 0 = ∫ u in (0:ℝ)..T, radius p u * cos u := by simp only [x]; ring
  obtain ⟨-, -, -, -, -, -, e2, -, e4⟩ := hp
  rw [hx, hs]
  have q1 : ∫ u in (0:ℝ)..p.φ, (1/2) * cos u = ∫ u in (0:ℝ)..p.φ, (1/2 + 0*u + 0*u^2) * cos u := by
    congr 1; funext u; ring
  have q2 : ∫ u in p.φ..p.θ, ((1 + p.a + u - p.φ)/2) * cos u
      = ∫ u in p.φ..p.θ, ((1 + p.a - p.φ)/2 + (1/2)*u + 0*u^2) * cos u := by
    congr 1; funext u; ring
  have q3 : ∫ u in p.θ..(T - p.θ), (p.a + u - p.φ) * cos u
      = ∫ u in p.θ..(T - p.θ), ((p.a - p.φ) + 1*u + 0*u^2) * cos u := by
    congr 1; funext u; ring
  have q4 : ∫ u in (T - p.θ)..(T - p.φ),
          (p.b - (T - u - p.φ) * (1 + p.a) / 2 - (T - u - p.φ)^2 / 4) * cos u
      = ∫ u in (T - p.θ)..(T - p.φ), ((p.b - (T - p.φ) * (1 + p.a) / 2 - (T - p.φ)^2 / 4)
          + ((1 + p.a)/2 + (T - p.φ)/2)*u + (-1/4)*u^2) * cos u := by
    congr 1; funext u; ring
  rw [q1, q2, q3, q4, int_cos, int_cos, int_cos, int_cos]
  rw [T_eq] at e4 ⊢
  simp only [sin_pi_div_two_sub, cos_pi_div_two_sub, sin_zero, cos_zero]
  linear_combination (-4/3 : ℝ) * e2 + 4 * cos p.θ * e4

lemma Is_val (p : Params) (hp : IsGerver p) : y p 0 = 1 := by
  have hs := (rad_split p hp sin continuous_sin).2
  obtain ⟨-, -, -, -, -, -, -, e3, e4⟩ := hp
  rw [y, hs]
  have q1 : ∫ u in (0:ℝ)..p.φ, (1/2) * sin u = ∫ u in (0:ℝ)..p.φ, (1/2 + 0*u + 0*u^2) * sin u := by
    congr 1; funext u; ring
  have q2 : ∫ u in p.φ..p.θ, ((1 + p.a + u - p.φ)/2) * sin u
      = ∫ u in p.φ..p.θ, ((1 + p.a - p.φ)/2 + (1/2)*u + 0*u^2) * sin u := by
    congr 1; funext u; ring
  have q3 : ∫ u in p.θ..(T - p.θ), (p.a + u - p.φ) * sin u
      = ∫ u in p.θ..(T - p.θ), ((p.a - p.φ) + 1*u + 0*u^2) * sin u := by
    congr 1; funext u; ring
  have q4 : ∫ u in (T - p.θ)..(T - p.φ),
          (p.b - (T - u - p.φ) * (1 + p.a) / 2 - (T - u - p.φ)^2 / 4) * sin u
      = ∫ u in (T - p.θ)..(T - p.φ), ((p.b - (T - p.φ) * (1 + p.a) / 2 - (T - p.φ)^2 / 4)
          + ((1 + p.a)/2 + (T - p.φ)/2)*u + (-1/4)*u^2) * sin u := by
    congr 1; funext u; ring
  rw [q1, q2, q3, q4, int_sin, int_sin, int_sin, int_sin]
  rw [T_eq] at e4 ⊢
  simp only [sin_pi_div_two_sub, cos_pi_div_two_sub, sin_zero, cos_zero]
  linear_combination e3 - sin p.θ * e4

lemma rad_nonneg (p : Params) (hp : IsGerver p) (u : ℝ) : 0 ≤ radius p u := by
  obtain ⟨h1, h2, h3, ha, hb, -, -, -, e4⟩ := hp
  have hT : T = π / 2 := rfl
  have hpi := pi_pos
  unfold radius
  split_ifs with c1 c2 c3 c4
  · norm_num
  · push Not at c1; linarith
  · push Not at c1 c2; linarith
  · push Not at c1 c2 c3
    have w0 : 0 ≤ T - u - p.φ := by linarith
    have w1 : T - u - p.φ ≤ p.θ - p.φ := by linarith
    have key : 0 ≤ p.a + T - p.φ - p.θ := by rw [hT]; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr w1) (by linarith : (0:ℝ) ≤ 1 + p.a),
      mul_nonneg (sub_nonneg.mpr w1) (by linarith : (0:ℝ) ≤ p.θ - p.φ + (T - u - p.φ))]
  · norm_num

lemma bounds (p : Params) (hp : IsGerver p) (s : ℝ) (hs0 : 0 ≤ s) (hsT : s ≤ T) :
    0 ≤ y p s ∧ y p s ≤ 1 ∧ x p 0 ≤ x p s ∧ x p s ≤ 1 ∧
    0 ≤ y p s * cos s + (x p s - 1) * sin s ∧ y p s * cos s + (x p s - 1) * sin s ≤ 1 := by
  have hT : T = π / 2 := rfl
  have hpi := pi_pos
  have hT0 : 0 ≤ T := hs0.trans hsT
  have Ic := (rad_split p hp cos continuous_cos).1
  have Is := (rad_split p hp sin continuous_sin).1
  have Ik := (rad_split p hp (fun u => sin (u - s)) (by fun_prop)).1
  have sub1 : uIcc s T ⊆ uIcc 0 T := by
    rw [uIcc_of_le hsT, uIcc_of_le hT0]; exact Icc_subset_Icc hs0 le_rfl
  have sub2 : uIcc 0 s ⊆ uIcc 0 T := by
    rw [uIcc_of_le hs0, uIcc_of_le hT0]; exact Icc_subset_Icc le_rfl hsT
  have Ic1 := Ic.mono_set sub1
  have Ic2 := Ic.mono_set sub2
  have Is1 := Is.mono_set sub1
  have Is2 := Is.mono_set sub2
  have Ik1 := Ik.mono_set sub1
  have sinnn : ∀ u, 0 ≤ u → u ≤ T → 0 ≤ sin u := fun u h1 h2 =>
    sin_nonneg_of_nonneg_of_le_pi h1 (by linarith)
  have cosnn : ∀ u, 0 ≤ u → u ≤ T → 0 ≤ cos u := fun u h1 h2 =>
    cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have ys : 0 ≤ ∫ u in s..T, radius p u * sin u := integral_nonneg hsT
    (fun u hu => mul_nonneg (rad_nonneg p hp u) (sinnn u (hs0.trans hu.1) hu.2))
  have ys2 : 0 ≤ ∫ u in (0:ℝ)..s, radius p u * sin u := integral_nonneg hs0
    (fun u hu => mul_nonneg (rad_nonneg p hp u) (sinnn u hu.1 (hu.2.trans hsT)))
  have xs : 0 ≤ ∫ u in s..T, radius p u * cos u := integral_nonneg hsT
    (fun u hu => mul_nonneg (rad_nonneg p hp u) (cosnn u (hs0.trans hu.1) hu.2))
  have xs2 : 0 ≤ ∫ u in (0:ℝ)..s, radius p u * cos u := integral_nonneg hs0
    (fun u hu => mul_nonneg (rad_nonneg p hp u) (cosnn u hu.1 (hu.2.trans hsT)))
  have ks : 0 ≤ ∫ u in s..T, radius p u * sin (u - s) := integral_nonneg hsT
    (fun u hu => mul_nonneg (rad_nonneg p hp u)
      (sin_nonneg_of_nonneg_of_le_pi (by linarith [hu.1]) (by linarith [hu.2])))
  have ysplit := integral_add_adjacent_intervals Is2 Is1
  have xsplit := integral_add_adjacent_intervals Ic2 Ic1
  have y0 := Is_val p hp
  have kid : ∫ u in s..T, radius p u * sin (u - s) =
      (∫ u in s..T, radius p u * sin u) * cos s - (∫ u in s..T, radius p u * cos u) * sin s := by
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_sub (Is1.mul_const _) (Ic1.mul_const _)]
    congr 1; funext u; rw [sin_sub]; ring
  unfold y at y0 ⊢
  unfold x
  have ss := sinnn s hs0 hsT
  have cs := cosnn s hs0 hsT
  have c1 := cos_le_one s
  refine ⟨ys, by linarith, by linarith, by linarith, by linarith, ?_⟩
  nlinarith [mul_nonneg xs ss, mul_nonneg ys (sub_nonneg.mpr c1)]

lemma trig_pos (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 < sin t ∧ 0 < cos t := by
  have hT : T = π / 2 := rfl
  obtain ⟨h1, h2⟩ := ht
  rw [hT] at h2
  exact ⟨sin_pos_of_pos_of_lt_pi h1 (by linarith [pi_pos]),
    cos_pos_of_mem_Ioo ⟨by linarith, h2⟩⟩

lemma mem_right (p : Params) (hp : IsGerver p) : ((1:ℝ), (0:ℝ)) ∈ sofa p := by
  have hT : T = π / 2 := rfl
  have hpi := pi_pos
  obtain ⟨-, -, -, hx01, -, -⟩ := bounds p hp 0 le_rfl (by rw [hT]; linarith)
  have hle : leftEnd p ≤ 1 := by unfold leftEnd; linarith
  refine ⟨⟨hle, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, fun t ht => ?_⟩
  obtain ⟨st, ct⟩ := trig_pos t ht
  obtain ⟨y0, y1, x0, x1, k0, k1⟩ := bounds p hp (T - t) (by linarith [ht.2]) (by linarith [ht.1])
  obtain ⟨y0', y1', x0', x1', k0', k1'⟩ := bounds p hp t ht.1.le ht.2.le
  have hc : cos t = sin (T - t) := by rw [hT, sin_pi_div_two_sub]
  have hs : sin t = cos (T - t) := by rw [hT, cos_pi_div_two_sub]
  have hlx : leftEnd p ≤ x p t := by unfold leftEnd; linarith
  simp only [firstWall, secondWall]
  refine ⟨?_, ?_, Or.inl ?_⟩
  · rw [hc, hs]; nlinarith
  · nlinarith [mul_nonneg y0' ct.le, mul_nonneg (sub_nonneg.mpr hlx) st.le]
  · rw [hc, hs]; nlinarith

lemma mem_left (p : Params) (hp : IsGerver p) : (leftEnd p, (0:ℝ)) ∈ sofa p := by
  have hT : T = π / 2 := rfl
  have hpi := pi_pos
  obtain ⟨-, -, -, hx01, -, -⟩ := bounds p hp 0 le_rfl (by rw [hT]; linarith)
  have hle : leftEnd p ≤ 1 := by unfold leftEnd; linarith
  refine ⟨⟨le_rfl, hle⟩, ⟨le_rfl, zero_le_one⟩, fun t ht => ?_⟩
  obtain ⟨st, ct⟩ := trig_pos t ht
  obtain ⟨y0, y1, x0, x1, k0, k1⟩ := bounds p hp (T - t) (by linarith [ht.2]) (by linarith [ht.1])
  obtain ⟨y0', y1', x0', x1', k0', k1'⟩ := bounds p hp t ht.1.le ht.2.le
  have hlx : leftEnd p ≤ x p (T - t) := by unfold leftEnd; linarith
  simp only [firstWall, secondWall]
  refine ⟨?_, ?_, Or.inr ?_⟩
  · nlinarith [mul_nonneg y0 st.le, mul_nonneg (sub_nonneg.mpr hlx) ct.le]
  · nlinarith
  · nlinarith

lemma hlen (p : Params) (hp : IsGerver p) : horizontalLength (sofa p) = 1 - leftEnd p := by
  have sub : Prod.fst '' sofa p ⊆ Icc (leftEnd p) 1 := by
    rintro _ ⟨q, hq, rfl⟩; exact hq.1
  have m1 : (1:ℝ) ∈ Prod.fst '' sofa p := ⟨_, mem_right p hp, rfl⟩
  have m2 : leftEnd p ∈ Prod.fst '' sofa p := ⟨_, mem_left p hp, rfl⟩
  unfold horizontalLength
  rw [IsGreatest.csSup_eq ⟨m1, fun z hz => (sub hz).2⟩, IsLeast.csInf_eq ⟨m2, fun z hz => (sub hz).1⟩]

lemma clip_nonneg (v : ℝ) : 0 ≤ clip v := le_max_left _ _

lemma clip_le_one (v : ℝ) : clip v ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma lt_of_lt_clip (v m : ℝ) (hv : 0 ≤ v) (h : v < clip m) : v < m := by
  unfold clip at h
  rcases lt_max_iff.mp h with h | h
  · linarith
  · exact lt_of_lt_of_le h (min_le_right _ _)

lemma lt_of_clip_lt (v m : ℝ) (hv : v < 1) (h : clip m < v) : m < v := by
  unfold clip at h
  rcases min_lt_iff.mp (max_lt_iff.mp h).2 with h | h
  · linarith
  · exact h

lemma vol_slice (p : Params) (u : ℝ) (hu : u ∈ Icc (leftEnd p) 1) :
    (volume (slice (sofa p) u)).toReal = max 0 (upper p u - lower p u) := by
  have hT : T = π / 2 := rfl
  have hpi := pi_pos
  have hmid : π / 4 ∈ Ioo 0 T := ⟨by positivity, by rw [hT]; linarith⟩
  set fU := (fun t => clip (min ((firstWall p t - u * cos t) / sin t)
    ((secondWall p t + u * sin t) / cos t))) with hfU
  set fL := (fun t => clip (min ((firstWall p t - 1 - u * cos t) / sin t)
    ((secondWall p t - 1 + u * sin t) / cos t))) with hfL
  have hUdef : upper p u = sInf (fU '' Ioo 0 T) := rfl
  have hLdef : lower p u = sSup (fL '' Ioo 0 T) := rfl
  have neU : (fU '' Ioo 0 T).Nonempty := ⟨_, mem_image_of_mem _ hmid⟩
  have neL : (fL '' Ioo 0 T).Nonempty := ⟨_, mem_image_of_mem _ hmid⟩
  have bbU : BddBelow (fU '' Ioo 0 T) := ⟨0, by rintro _ ⟨t, -, rfl⟩; exact clip_nonneg _⟩
  have baL : BddAbove (fL '' Ioo 0 T) := ⟨1, by rintro _ ⟨t, -, rfl⟩; exact clip_le_one _⟩
  have sub1 : slice (sofa p) u ⊆ Icc (lower p u) (upper p u) := by
    intro v hv
    obtain ⟨-, ⟨hv0, hv1⟩, hall⟩ := hv
    constructor
    · rw [hLdef]
      apply csSup_le neL
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨st, ct⟩ := trig_pos t ht
      obtain ⟨-, -, h3⟩ := hall t ht
      apply max_le hv0
      apply min_le_of_right_le
      rcases h3 with h | h
      · apply min_le_of_left_le; rw [div_le_iff₀ st]; linarith
      · apply min_le_of_right_le; rw [div_le_iff₀ ct]; linarith
    · rw [hUdef]
      apply le_csInf neU
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨st, ct⟩ := trig_pos t ht
      obtain ⟨h1, h2, -⟩ := hall t ht
      apply le_max_of_le_right
      apply le_min hv1
      apply le_min
      · rw [le_div_iff₀ st]; linarith
      · rw [le_div_iff₀ ct]; linarith
  have sub2 : Ioo (lower p u) (upper p u) ⊆ slice (sofa p) u := by
    rintro v ⟨hlo, hup⟩
    have Lo0 : 0 ≤ lower p u := by
      rw [hLdef]; exact le_csSup_of_le baL (mem_image_of_mem _ hmid) (clip_nonneg _)
    have U1 : upper p u ≤ 1 := by
      rw [hUdef]; exact csInf_le_of_le bbU (mem_image_of_mem _ hmid) (clip_le_one _)
    refine ⟨hu, ⟨by linarith, by linarith⟩, fun t ht => ?_⟩
    obtain ⟨st, ct⟩ := trig_pos t ht
    have hU : upper p u ≤ fU t := by rw [hUdef]; exact csInf_le bbU (mem_image_of_mem _ ht)
    have hL : fL t ≤ lower p u := by rw [hLdef]; exact le_csSup baL (mem_image_of_mem _ ht)
    have a1 := lt_of_lt_clip v _ (by linarith) (lt_of_lt_of_le hup hU)
    have a2 := lt_of_clip_lt v _ (by linarith) (lt_of_le_of_lt hL hlo)
    refine ⟨?_, ?_, ?_⟩
    · have := (lt_min_iff.mp a1).1; rw [lt_div_iff₀ st] at this; linarith
    · have := (lt_min_iff.mp a1).2; rw [lt_div_iff₀ ct] at this; linarith
    · rcases min_lt_iff.mp a2 with h | h
      · left; rw [div_lt_iff₀ st] at h; linarith
      · right; rw [div_lt_iff₀ ct] at h; linarith
  have hvol : volume (slice (sofa p) u) = ENNReal.ofReal (upper p u - lower p u) :=
    le_antisymm ((measure_mono sub1).trans (Real.volume_Icc).le)
      (by rw [← Real.volume_Ioo]; exact measure_mono sub2)
  rw [hvol, ENNReal.toReal_ofReal', max_comm]

theorem solved : ∀ (p : Params), IsGerver p →
    let L := (2 / 3 : ℝ) * ((2 * p.a + 1) * sin p.φ + 2 * (p.b + 1) * cos p.φ)
    0 < L ∧ horizontalLength (sofa p) = L ∧
    averageHeight (sofa p) =
      (∫ u in Icc (leftEnd p) 1, max 0 (upper p u - lower p u)) / L := by
  intro p hp L
  have hLdef : L = (2 / 3 : ℝ) * ((2 * p.a + 1) * sin p.φ + 2 * (p.b + 1) * cos p.φ) := rfl
  have hHL : horizontalLength (sofa p) = L := by
    rw [hlen p hp, hLdef, ← Ic_val p hp]; unfold leftEnd; ring
  have hpi := pi_pos
  obtain ⟨h1, h2, h3, ha, hb, -⟩ := hp
  have sp : 0 < sin p.φ := sin_pos_of_pos_of_lt_pi h1 (by linarith)
  have cp : 0 < cos p.φ := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  refine ⟨?_, hHL, ?_⟩
  · rw [hLdef]; nlinarith [mul_nonneg ha sp.le, mul_nonneg hb cp.le]
  · unfold averageHeight
    rw [hHL]
    congr 1
    rw [← MeasureTheory.integral_indicator measurableSet_Icc]
    congr 1
    funext u
    by_cases hu : u ∈ Icc (leftEnd p) 1
    · rw [indicator_of_mem hu, vol_slice p u hu]
    · rw [indicator_of_notMem hu]
      have : slice (sofa p) u = ∅ := by
        ext v; simp only [mem_empty_iff_false, iff_false]
        intro hv; exact hu hv.1
      rw [this]; simp

end X345w3

theorem OMA.solution : type_of% @OMA.S_mo_267283.main := X345w3.solved
