import OMAStatements.S_mo_202487

open Real Set MeasureTheory OMA.S_mo_202487
open scoped Interval

namespace MO202487

-- The trefoil is parametrized by inverse stereographic projection.
noncomputable def den (s : ℝ) : ℝ := 5 - 4 * cos (3*s)
noncomputable def rad (s : ℝ) : ℝ := 3 / den s
noncomputable def height (s : ℝ) : ℝ := 4 * sin (3*s) / den s
noncomputable def A (s : ℝ) : Fin 3 → ℝ :=
  ![rad s * cos (2*s), rad s * sin (2*s), height s]
noncomputable def B (t : ℝ) : Fin 3 → ℝ := ![3 + cos t, 0, sin t]

lemma den_pos (s : ℝ) : 0 < den s := by
  unfold den
  linarith [cos_le_one (3*s)]

lemma rad_pos (s : ℝ) : 0 < rad s := div_pos (by norm_num) (den_pos s)

lemma rad_smooth : ContDiff ℝ ⊤ rad := by
  unfold rad
  apply ContDiff.div (by fun_prop)
  · unfold den
    fun_prop
  · intro s
    exact (den_pos s).ne'

lemma height_smooth : ContDiff ℝ ⊤ height := by
  unfold height
  apply ContDiff.div (by fun_prop)
  · unfold den
    fun_prop
  · intro s
    exact (den_pos s).ne'

lemma A_smooth : ContDiff ℝ ⊤ A := by
  rw [contDiff_pi]
  intro i
  have := rad_smooth
  have := height_smooth
  fin_cases i <;> simp [A] <;> fun_prop

lemma B_smooth : ContDiff ℝ ⊤ B := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [B] <;> fun_prop

lemma A_per : Function.Periodic A (2 * π) := by
  intro s
  have h2 : 2 * (s + 2 * π) = 2*s + (2:ℕ) * (2*π) := by push_cast; ring
  have h3 : 3 * (s + 2 * π) = 3*s + (3:ℕ) * (2*π) := by push_cast; ring
  simp only [A, rad, height, den, h2, h3, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

lemma B_per : Function.Periodic B (2 * π) := by
  intro t
  simp [B]

noncomputable def A' (s : ℝ) : Fin 3 → ℝ :=
  ![deriv rad s * cos (2*s) - rad s * (2 * sin (2*s)),
    deriv rad s * sin (2*s) + rad s * (2 * cos (2*s)),
    deriv height s]

noncomputable def B' (t : ℝ) : Fin 3 → ℝ := ![-sin t, 0, cos t]

lemma A_HasDerivAt (s : ℝ) : HasDerivAt A (A' s) s := by
  rw [hasDerivAt_pi]
  intro i
  have hr := (rad_smooth.differentiable (by simp) s).hasDerivAt
  have hz := (height_smooth.differentiable (by simp) s).hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => 2*s) 2 s := by
    simpa using (hasDerivAt_id s).const_mul 2
  fin_cases i
  · simp [A, A']
    exact (hr.mul h2.cos).congr_deriv (by ring)
  · simp [A, A']
    exact (hr.mul h2.sin).congr_deriv (by ring)
  · simpa [A, A'] using hz

lemma B_HasDerivAt (t : ℝ) : HasDerivAt B (B' t) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa [B, B'] using (hasDerivAt_cos t).const_add 3
  · simpa [B, B'] using hasDerivAt_const t (0:ℝ)
  · simpa [B, B'] using hasDerivAt_sin t

lemma A'_cont : Continuous A' := by
  simp only [← funext (fun s => (A_HasDerivAt s).deriv)]
  exact A_smooth.continuous_deriv (by simp)

lemma A_deriv_ne (s : ℝ) : deriv A s ≠ 0 := by
  rw [(A_HasDerivAt s).deriv]
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [A'] at h0 h1
  have e : 2 * rad s = 0 := by
    linear_combination cos (2*s) * h1 - sin (2*s) * h0 -
      2 * rad s * sin_sq_add_cos_sq (2*s)
  linarith [rad_pos s]

lemma B_deriv_ne (t : ℝ) : deriv B t ≠ 0 := by
  rw [(B_HasDerivAt t).deriv]
  intro h
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  simp [B'] at h0 h2
  simpa [h0, h2] using sin_sq_add_cos_sq t

lemma angles_eq {s t : ℝ} (hs : s ∈ Ico 0 (2*π)) (ht : t ∈ Ico 0 (2*π))
    (hc : cos s = cos t) (hn : sin s = sin t) : s = t := by
  have hd : cos (s-t) = 1 := by rw [cos_sub, hc, hn]; linarith [sin_sq_add_cos_sq t]
  have h := (cos_eq_one_iff_of_lt_of_lt (by linarith [hs.1, ht.2]) (by linarith [hs.2, ht.1])).mp hd
  linarith

lemma B_inj : InjOn B (Ico 0 (2*π)) := by
  intro s hs t ht h
  apply angles_eq hs ht
  · simpa [B] using congrFun h 0
  · simpa [B] using congrFun h 2

lemma A_inj : InjOn A (Ico 0 (2*π)) := by
  intro s hs t ht h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [A] at h0 h1 h2
  have hr (u : ℝ) : (rad u * cos (2*u))^2 + (rad u * sin (2*u))^2 = (rad u)^2 := by
    linear_combination (rad u)^2 * sin_sq_add_cos_sq (2*u)
  have he : (rad s)^2 = (rad t)^2 := by rw [← hr s, ← hr t, h0, h1]
  have hrad : rad s = rad t := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp he) with hst | hst
    · exact hst
    · linarith [rad_pos s, rad_pos t]
  have hd : den s = den t := by
    unfold rad at hrad
    field_simp [(den_pos s).ne', (den_pos t).ne'] at hrad
    linarith
  have hc3 : cos (3*s) = cos (3*t) := by unfold den at hd; linarith
  have hs3 : sin (3*s) = sin (3*t) := by
    unfold height at h2
    rw [hd] at h2
    field_simp [(den_pos t).ne'] at h2
    linarith
  have hc2 : cos (2*s) = cos (2*t) :=
    mul_left_cancel₀ (rad_pos t).ne' (by rwa [hrad] at h0)
  have hs2 : sin (2*s) = sin (2*t) :=
    mul_left_cancel₀ (rad_pos t).ne' (by rwa [hrad] at h1)
  apply angles_eq hs ht
  · calc
      cos s = cos (3*s - 2*s) := by ring_nf
      _ = cos (3*t - 2*t) := by rw [cos_sub, cos_sub, hc3, hs3, hc2, hs2]
      _ = cos t := by ring_nf
  · calc
      sin s = sin (3*s - 2*s) := by ring_nf
      _ = sin (3*t - 2*t) := by rw [sin_sub, sin_sub, hc3, hs3, hc2, hs2]
      _ = sin t := by ring_nf

lemma disj : Disjoint (range A) (range B) := by
  rw [Set.disjoint_left]
  rintro p ⟨s, rfl⟩ ⟨t, h⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [A, B] at h0 h1 h2
  have hs2 : sin (2*s) = 0 := h1.resolve_left (rad_pos s).ne'
  have hc2 : cos (2*s) = 1 := by
    have hc : cos (2*s)^2 = 1 := by simpa [hs2] using sin_sq_add_cos_sq (2*s)
    rcases sq_eq_one_iff.mp hc with he | he
    · exact he
    · rw [he] at h0
      linarith [neg_one_le_cos t, rad_pos s]
  have hc3sq : cos (3*s)^2 = 1 := by
    have h := cos_three_mul (2*s)
    rw [hc2] at h
    norm_num at h
    have e : 3*(2*s) = 2*(3*s) := by ring
    rw [e, cos_two_mul] at h
    linarith
  have hz : sin (3*s) = 0 := by nlinarith [sin_sq_add_cos_sq (3*s)]
  have hs : sin t = 0 := by simpa [height, hz] using h2
  have hc : cos t ^ 2 = 1 := by simpa [hs] using sin_sq_add_cos_sq t
  rcases sq_eq_one_iff.mp hc3sq with hA | hA <;>
    rcases sq_eq_one_iff.mp hc with hB | hB <;>
    norm_num [hc2, rad, den, hA, hB] at h0

noncomputable def X (s t : ℝ) : ℝ := A s 0 - B t 0
noncomputable def Y (s : ℝ) : ℝ := A s 1
noncomputable def Z (s t : ℝ) : ℝ := A s 2 - B t 2
noncomputable def radius (s t : ℝ) : ℝ := √(X s t^2 + Y s^2 + Z s t^2)

lemma radius_pos (s t : ℝ) : 0 < radius s t := by
  apply sqrt_pos.2
  by_contra! h
  have hx : X s t = 0 := by nlinarith [sq_nonneg (Y s), sq_nonneg (Z s t)]
  have hy : Y s = 0 := by nlinarith [sq_nonneg (X s t), sq_nonneg (Z s t)]
  have hz : Z s t = 0 := by nlinarith [sq_nonneg (Y s), sq_nonneg (X s t)]
  have e : A s = B t := by
    ext i
    fin_cases i
    · exact sub_eq_zero.mp hx
    · simpa [Y, B] using hy
    · exact sub_eq_zero.mp hz
  exact Set.disjoint_left.mp disj (mem_range_self s) ⟨t, e.symm⟩

lemma radius_sq (s t : ℝ) : radius s t ^ 2 = X s t^2 + Y s^2 + Z s t^2 :=
  sq_sqrt (by positivity)

noncomputable def J (s t : ℝ) : ℝ :=
  let d := A' s 0 * (-B' t 2) - A' s 2 * (-B' t 0)
  let n := X s t * (-B' t 2) - Z s t * (-B' t 0)
  (Y s * d - A' s 1 * n) / radius s t ^ 3

lemma lk_J :
    lk A B = (1 / (4*π)) * ∫ s in (0:ℝ)..(2*π), ∫ t in (0:ℝ)..(2*π), J s t := by
  unfold lk
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [(A_HasDerivAt s).deriv, (B_HasDerivAt t).deriv]
  have hb : B t 1 = 0 := by simp [B]
  have hbt : B' t 1 = 0 := by simp [B']
  rw [Fin.sum_univ_three]
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]
  change ((A s 0 - B t 0) * (crossProduct (A' s) (B' t) 0) +
    (A s 1 - B t 1) * (crossProduct (A' s) (B' t) 1) +
    (A s 2 - B t 2) * (crossProduct (A' s) (B' t) 2)) / _ = _
  unfold J radius X Y Z
  rw [hb, sub_zero]
  congr 1
  simp [crossProduct, hbt]
  ring

-- The sign q chooses a nonsingular potential on the corresponding hemisphere.
noncomputable def L (q s t : ℝ) : ℝ := radius s t * (radius s t + q * Y s)

noncomputable def nt (s t : ℝ) : ℝ :=
  X s t * (-B' t 2) - Z s t * (-B' t 0)
noncomputable def ns (s t : ℝ) : ℝ :=
  X s t * A' s 2 - Z s t * A' s 0
noncomputable def wedge (s t : ℝ) : ℝ :=
  A' s 0 * (-B' t 2) - A' s 2 * (-B' t 0)
noncomputable def rs (s t : ℝ) : ℝ :=
  (X s t * A' s 0 + Y s * A' s 1 + Z s t * A' s 2) / radius s t
noncomputable def rt (s t : ℝ) : ℝ :=
  (X s t * (-B' t 0) + Z s t * (-B' t 2)) / radius s t

noncomputable def Ps (q s t : ℝ) : ℝ :=
  (wedge s t * L q s t - nt s t *
    ((2 * radius s t + q * Y s) * rs s t + q * radius s t * A' s 1)) / L q s t ^ 2
noncomputable def Qt (q s t : ℝ) : ℝ :=
  (-wedge s t * L q s t - ns s t *
    ((2 * radius s t + q * Y s) * rt s t)) / L q s t ^ 2

noncomputable def P (q s t : ℝ) : ℝ := nt s t / L q s t
noncomputable def Q (q s t : ℝ) : ℝ := ns s t / L q s t

lemma L_pos (q s t : ℝ) (hy : 0 ≤ q * Y s) : 0 < L q s t := by
  unfold L
  exact mul_pos (radius_pos s t) (add_pos_of_pos_of_nonneg (radius_pos s t) hy)

lemma deriv_s (q s t : ℝ) (hy : 0 ≤ q * Y s) :
    HasDerivAt (fun s => P q s t) (Ps q s t) s := by
  have ha := hasDerivAt_pi.mp (A_HasDerivAt s)
  have hx : HasDerivAt (fun s => X s t) (A' s 0) s := (ha 0).sub_const _
  have hz : HasDerivAt (fun s => Z s t) (A' s 2) s := (ha 2).sub_const _
  have hy' : HasDerivAt Y (A' s 1) s := ha 1
  have hr : HasDerivAt (fun s => radius s t) (rs s t) s := by
    have hne : X s t^2 + Y s^2 + Z s t^2 ≠ 0 := by
      rw [← radius_sq]
      exact pow_ne_zero _ (radius_pos s t).ne'
    have h := (hasDerivAt_sqrt hne).comp s (((hx.pow 2).add (hy'.pow 2)).add (hz.pow 2))
    unfold rs
    apply h.congr_deriv
    change (1 / (2 * radius s t)) * _ = _
    norm_num
    field_simp [(radius_pos s t).ne']
    <;> ring
  have hn : HasDerivAt (fun s => nt s t) (wedge s t) s :=
    (hx.mul_const _).sub (hz.mul_const _)
  have hl : HasDerivAt (fun s => L q s t)
      ((2 * radius s t + q * Y s) * rs s t + q * radius s t * A' s 1) s := by
    exact (hr.mul (hr.add (hy'.const_mul q))).congr_deriv (by dsimp; ring)
  exact hn.div hl (L_pos q s t hy).ne'

lemma deriv_t (q s t : ℝ) (hy : 0 ≤ q * Y s) :
    HasDerivAt (fun t => Q q s t) (Qt q s t) t := by
  have hb := hasDerivAt_pi.mp (B_HasDerivAt t)
  have hx : HasDerivAt (X s) (-B' t 0) t := (hb 0).const_sub _
  have hz : HasDerivAt (Z s) (-B' t 2) t := (hb 2).const_sub _
  have hy' := hasDerivAt_const t (Y s^2)
  have hr : HasDerivAt (radius s) (rt s t) t := by
    have hne : X s t^2 + Y s^2 + Z s t^2 ≠ 0 := by
      rw [← radius_sq]
      exact pow_ne_zero _ (radius_pos s t).ne'
    have h := (hasDerivAt_sqrt hne).comp t (((hx.pow 2).add hy').add (hz.pow 2))
    unfold rt
    apply h.congr_deriv
    change (1 / (2 * radius s t)) * _ = _
    norm_num
    field_simp [(radius_pos s t).ne']
    <;> ring
  have hn : HasDerivAt (ns s) (-wedge s t) t := by
    exact ((hx.mul_const (A' s 2)).sub (hz.mul_const (A' s 0))).congr_deriv
      (by unfold wedge; ring)
  have hl : HasDerivAt (L q s) ((2 * radius s t + q * Y s) * rt s t) t := by
    exact (hr.mul (hr.add_const (q * Y s))).congr_deriv (by ring)
  exact hn.div hl (L_pos q s t hy).ne'

lemma gauge_algebra (q x y z u v w a b r : ℝ)
    (hq : q = 1 ∨ q = -1) (hr : r^2 = x^2 + y^2 + z^2)
    (hr0 : r ≠ 0) (hh : r + q*y ≠ 0) :
    let l := r*(r+q*y)
    let d := u*b - w*a
    let n := x*b - z*a
    let m := x*w - z*u
    let l₁ := (2*r+q*y)*((x*u+y*v+z*w)/r) + q*r*v
    let l₂ := (2*r+q*y)*((x*a+z*b)/r)
    (d*l-n*l₁)/l^2 - (-d*l-m*l₂)/l^2 = q*((y*d-v*n)/r^3) := by
  dsimp only
  have hpoly :
      2*(u*b-w*a)*r*(r*(r+q*y)) -
        (x*b-z*a)*((2*r+q*y)*(x*u+y*v+z*w)+q*r^2*v) +
        (x*w-z*u)*(2*r+q*y)*(x*a+z*b) =
      q*(y*(u*b-w*a)-v*(x*b-z*a))*(r+q*y)^2 := by
    rcases hq with rfl | rfl
    · linear_combination (2*r+y)*(u*b-w*a)*hr
    · linear_combination (2*r-y)*(u*b-w*a)*hr
  calc
    _ = (2*(u*b-w*a)*r*(r*(r+q*y)) -
        (x*b-z*a)*((2*r+q*y)*(x*u+y*v+z*w)+q*r^2*v) +
        (x*w-z*u)*(2*r+q*y)*(x*a+z*b)) / (r*(r*(r+q*y))^2) := by
      field_simp [hr0, hh]
      <;> ring
    _ = _ := by
      rw [hpoly]
      field_simp [hr0, hh]
      <;> ring

lemma gauge_identity (q s t : ℝ) (hq : q = 1 ∨ q = -1) (hy : 0 ≤ q * Y s) :
    Ps q s t - Qt q s t = q * J s t := by
  have hp := radius_pos s t
  exact gauge_algebra q (X s t) (Y s) (Z s t) (A' s 0) (A' s 1) (A' s 2)
    (-B' t 0) (-B' t 2) (radius s t) hq (radius_sq s t) hp.ne'
    (add_pos_of_pos_of_nonneg hp hy).ne'

lemma coordinates_cont :
    Continuous (fun p : ℝ × ℝ => X p.1 p.2) ∧ Continuous Y ∧
      Continuous (fun p : ℝ × ℝ => Z p.1 p.2) := by
  have ha (i : Fin 3) : Continuous (fun s => A s i) := (continuous_apply i).comp A_smooth.continuous
  have hb (i : Fin 3) : Continuous (fun t => B t i) := (continuous_apply i).comp B_smooth.continuous
  refine ⟨?_, ha 1, ?_⟩
  · exact ((ha 0).comp continuous_fst).sub ((hb 0).comp continuous_snd)
  · exact ((ha 2).comp continuous_fst).sub ((hb 2).comp continuous_snd)

lemma radius_cont : Continuous (fun p : ℝ × ℝ => radius p.1 p.2) := by
  rcases coordinates_cont with ⟨hx, hy, hz⟩
  exact continuous_sqrt.comp (((hx.pow 2).add ((hy.comp continuous_fst).pow 2)).add (hz.pow 2))

lemma quantity_cont : Continuous (fun p : ℝ × ℝ => J p.1 p.2) := by
  rcases coordinates_cont with ⟨hx, hy, hz⟩
  have ha (i : Fin 3) : Continuous (fun s => A' s i) := (continuous_apply i).comp A'_cont
  have hb : ∀ i, Continuous fun t => B' t i := by
    intro i
    fin_cases i <;> simp [B'] <;> fun_prop
  have hr := radius_cont
  unfold J
  dsimp
  apply Continuous.div
  · fun_prop
  · fun_prop
  · intro p
    exact pow_ne_zero 3 (radius_pos p.1 p.2).ne'

lemma gauge_cont (q a b : ℝ) (hy : ∀ s ∈ uIcc a b, 0 ≤ q * Y s) :
    ContinuousOn (fun p : ℝ × ℝ => Ps q p.1 p.2) (uIcc a b ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ => Qt q p.1 p.2) (uIcc a b ×ˢ univ) := by
  rcases coordinates_cont with ⟨hx, hy', hz⟩
  have ha (i : Fin 3) : Continuous (fun s => A' s i) := (continuous_apply i).comp A'_cont
  have hb : ∀ i, Continuous fun t => B' t i := by
    intro i
    fin_cases i <;> simp [B'] <;> fun_prop
  have hr := radius_cont
  have hL : Continuous (fun p : ℝ × ℝ => L q p.1 p.2) := by
    unfold L
    fun_prop
  have hrs : Continuous (fun p : ℝ × ℝ => rs p.1 p.2) := by
    unfold rs
    exact Continuous.div (by fun_prop) hr (fun p => (radius_pos p.1 p.2).ne')
  have hrt : Continuous (fun p : ℝ × ℝ => rt p.1 p.2) := by
    unfold rt
    exact Continuous.div (by fun_prop) hr (fun p => (radius_pos p.1 p.2).ne')
  constructor
  · unfold Ps wedge nt
    apply ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (hL.pow 2).continuousOn
    intro p hp
    exact pow_ne_zero 2 (L_pos q p.1 p.2 (hy _ hp.1)).ne'
  · unfold Qt wedge ns
    apply ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (hL.pow 2).continuousOn
    intro p hp
    exact pow_ne_zero 2 (L_pos q p.1 p.2 (hy _ hp.1)).ne'


lemma int_rect {f : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (h : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ Icc c d)) :
    Integrable (Function.uncurry f) ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
  rw [Measure.prod_restrict]
  exact (h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

lemma flux (q a b : ℝ) (hab : a ≤ b) (hq : q = 1 ∨ q = -1)
    (hy : ∀ s ∈ uIcc a b, 0 ≤ q * Y s) :
    q * (∫ s in a..b, ∫ t in (0:ℝ)..(2*π), J s t) =
      (∫ t in (0:ℝ)..(2*π), P q b t) - (∫ t in (0:ℝ)..(2*π), P q a t) := by
  have hp : (0:ℝ) ≤ 2*π := by positivity
  rcases gauge_cont q a b hy with ⟨hcP, hcQ⟩
  have htu (t : ℝ) (ht : t ∈ Icc 0 (2*π)) :
      ContinuousOn (fun s => Ps q s t) (uIcc a b) := by
    exact hcP.comp (f := fun s => (s,t)) (by fun_prop) (fun s hs => ⟨hs, mem_univ t⟩)
  have hsu (s : ℝ) (hs : s ∈ Icc a b) :
      ContinuousOn (Qt q s) (uIcc 0 (2*π)) := by
    rw [← uIcc_of_le hab] at hs
    exact hcQ.comp (f := fun t => (s,t)) (by fun_prop) (fun t _ => ⟨hs, mem_univ t⟩)
  have hsp (s : ℝ) (hs : s ∈ Icc a b) :
      ContinuousOn (Ps q s) (uIcc 0 (2*π)) := by
    rw [← uIcc_of_le hab] at hs
    exact hcP.comp (f := fun t => (s,t)) (by fun_prop) (fun t _ => ⟨hs, mem_univ t⟩)
  have hP : Integrable (Function.uncurry (Ps q))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 (2*π)))) :=
    int_rect (hcP.mono (by rw [uIcc_of_le hab]; exact Set.prod_mono Subset.rfl (subset_univ _)))
  have hQ : Integrable (Function.uncurry (Qt q))
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 (2*π)))) :=
    int_rect (hcQ.mono (by rw [uIcc_of_le hab]; exact Set.prod_mono Subset.rfl (subset_univ _)))
  have hsftc (t : ℝ) (ht : t ∈ Ioc 0 (2*π)) :
      (∫ s in a..b, Ps q s t) = P q b t - P q a t := by
    have hc := htu t (Ioc_subset_Icc_self ht)
    have hd (s : ℝ) (hs : s ∈ uIcc a b) := deriv_s q s t (hy s hs)
    calc
      _ = ∫ s in a..b, deriv (P q · t) s :=
        intervalIntegral.integral_congr (fun s hs => (hd s hs).deriv.symm)
      _ = _ := by
        apply intervalIntegral.integral_deriv_eq_sub (fun s hs => (hd s hs).differentiableAt)
        exact hc.intervalIntegrable.congr (fun s hs => (hd s (uIoc_subset_uIcc hs)).deriv.symm)
  have htftc (s : ℝ) (hs : s ∈ Icc a b) :
      (∫ t in (0:ℝ)..(2*π), Qt q s t) = 0 := by
    have hys := hy s (by simpa only [uIcc_of_le hab] using hs)
    have hd (t : ℝ) := deriv_t q s t hys
    rw [← intervalIntegral.integral_congr (fun t _ => (hd t).deriv)]
    rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => (hd t).differentiableAt)]
    · have hB : B (2*π) = B 0 := by simpa only [zero_add] using B_per 0
      unfold Q ns L radius X Z
      rw [hB, sub_self]
    · rw [funext fun t => (hd t).deriv]
      exact (hsu s hs).intervalIntegrable
  have hPint (s : ℝ) (hs : s ∈ uIcc a b) :
      ContinuousOn (P q s) (uIcc 0 (2*π)) := by
    rcases coordinates_cont with ⟨hx, hy', hz⟩
    have hxs := hx.comp (f := fun t => (s,t)) (by fun_prop)
    have hzs := hz.comp (f := fun t => (s,t)) (by fun_prop)
    have hr := radius_cont.comp (f := fun t => (s,t)) (by fun_prop)
    change Continuous (X s) at hxs
    change Continuous (Z s) at hzs
    change Continuous (radius s) at hr
    have hn : Continuous (nt s) := by unfold nt; simp [B']; fun_prop
    have hl : Continuous (L q s) := by unfold L; fun_prop
    exact (hn.div hl (fun t => (L_pos q s t (hy s hs)).ne')).continuousOn
  have ha : a ∈ uIcc a b := left_mem_uIcc
  have hb : b ∈ uIcc a b := right_mem_uIcc
  rw [← intervalIntegral.integral_const_mul]
  have hinner (s : ℝ) (hs : s ∈ Icc a b) :
      q * (∫ t in (0:ℝ)..(2*π), J s t) = ∫ t in (0:ℝ)..(2*π), Ps q s t := by
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ = ∫ t in (0:ℝ)..(2*π), (Ps q s t - Qt q s t) := by
        apply intervalIntegral.integral_congr
        intro t _
        exact (gauge_identity q s t hq (hy s (by simpa only [uIcc_of_le hab] using hs))).symm
      _ = _ := by
        rw [intervalIntegral.integral_sub (hsp s hs).intervalIntegrable (hsu s hs).intervalIntegrable,
          htftc s hs, sub_zero]
  rw [intervalIntegral.integral_congr (fun s hs => hinner s (by simpa only [uIcc_of_le hab] using hs))]
  simp only [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hp]
  rw [integral_integral_swap hP]
  have he (t : ℝ) (ht : t ∈ Ioc 0 (2*π)) :
      (∫ s in Ioc a b, Ps q s t) = P q b t - P q a t := by
    rw [← intervalIntegral.integral_of_le hab]
    exact hsftc t ht
  rw [setIntegral_congr_fun measurableSet_Ioc he,
    integral_sub ((hPint b hb).intervalIntegrable.1) ((hPint a ha).intervalIntegrable.1)]

lemma P_equator (q s t : ℝ) (hy : Y s = 0) :
    P q s t = nt s t / (X s t^2 + Z s t^2) := by
  unfold P L
  simp only [hy, mul_zero, add_zero, ← pow_two]
  rw [radius_sq, hy]
  ring_nf

lemma P_center (q s : ℝ) (hx : A s 0 = 3) (hy : Y s = 0) (hz : A s 2 = 0) :
    (∫ t in (0:ℝ)..(2*π), P q s t) = 2*π := by
  have h (t : ℝ) : P q s t = 1 := by
    rw [P_equator q s t hy]
    simp only [nt, X, Z, hx, hz, B, B', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have hn := sin_sq_add_cos_sq t
    have e : 3 - (3+cos t) = -cos t := by ring
    rw [e]
    have hpow : (-cos t)^2 + (0-sin t)^2 = 1 := by nlinarith
    rw [hpow, div_one]
    nlinarith
  simp [h]

lemma P_outside (q s : ℝ) (hx : A s 0 < 2) (hy : Y s = 0) :
    (∫ t in (0:ℝ)..(2*π), P q s t) = 0 := by
  have hnx (t : ℝ) : X s t ≠ 0 := by
    simp [X, B]
    linarith [neg_one_le_cos t]
  let f : ℝ → ℝ := fun t => arctan (Z s t / X s t)
  have hd (t : ℝ) : HasDerivAt f (P q s t) t := by
    have hb := hasDerivAt_pi.mp (B_HasDerivAt t)
    have hX : HasDerivAt (X s) (-B' t 0) t := (hb 0).const_sub _
    have hZ : HasDerivAt (Z s) (-B' t 2) t := (hb 2).const_sub _
    have e := (hasDerivAt_arctan (Z s t / X s t)).comp t (hZ.div hX (hnx t))
    apply e.congr_deriv
    rw [P_equator q s t hy]
    unfold nt
    have hsq : X s t^2 + Z s t^2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hnx t)) (sq_nonneg _)).ne'
    have haux : 1 + (Z s t / X s t)^2 ≠ 0 := by positivity
    field_simp [hnx t, hsq, haux]
    <;> ring
  rw [← intervalIntegral.integral_congr (fun t _ => (hd t).deriv)]
  rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => (hd t).differentiableAt)]
  · have hB : B (2*π) = B 0 := by simpa only [zero_add] using B_per 0
    simp only [f, X, Z, hB, sub_self]
  · rw [funext fun t => (hd t).deriv]
    rcases coordinates_cont with ⟨hcX, _, hcZ⟩
    have hX : Continuous (X s) := hcX.comp (f := fun t => (s,t)) (by fun_prop)
    have hZ : Continuous (Z s) := hcZ.comp (f := fun t => (s,t)) (by fun_prop)
    have hB' : ∀ i, Continuous fun t => B' t i := by
      intro i
      fin_cases i <;> simp [B'] <;> fun_prop
    apply Continuous.intervalIntegrable
    rw [funext fun t => P_equator q s t hy]
    unfold nt
    exact Continuous.div (by fun_prop) (by fun_prop) (fun t =>
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (hnx t)) (sq_nonneg _)).ne')

lemma slab_sign (k : ℕ) (s : ℝ) (hs : s ∈ uIcc ((k:ℝ)*π/2) ((k+1:ℝ)*π/2)) :
    0 ≤ (-1:ℝ)^k * Y s := by
  rw [uIcc_of_le (by nlinarith [pi_pos])] at hs
  have hx : 2*s - (k:ℝ)*π ∈ Icc 0 π := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h := sin_nonneg_of_mem_Icc hx
  rw [sin_sub, cos_nat_mul_pi, sin_nat_mul_pi, mul_zero, sub_zero] at h
  change 0 ≤ (-1:ℝ)^k * (rad s * sin (2*s))
  rw [show (-1:ℝ)^k * (rad s * sin (2*s)) = rad s * (sin (2*s) * (-1)^k) by ring]
  exact mul_nonneg (rad_pos s).le h

lemma equator (k : ℕ) : Y ((k:ℝ)*π/2) = 0 := by
  have e : 2*((k:ℝ)*π/2) = (k:ℝ)*π := by ring
  simp [Y, A, e, sin_nat_mul_pi]

lemma outside_mid (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    A ((k:ℝ)*π/2) 0 < 2 := by
  have e : 2*((k:ℝ)*π/2) = (k:ℝ)*π := by ring
  change rad ((k:ℝ)*π/2) * cos (2*((k:ℝ)*π/2)) < 2
  rw [e, cos_nat_mul_pi]
  rcases hk with rfl | rfl | rfl
  · norm_num
    linarith [rad_pos (π/2)]
  · have h₁ : (↑(2:ℕ):ℝ)*π/2 = π := by push_cast; ring
    have h₂ : cos (3*π) = -1 := by
      have h := cos_nat_mul_pi 3
      norm_num at h
      exact h
    norm_num [h₁, rad, den, h₂]
  · norm_num
    linarith [rad_pos ((3:ℝ)*π/2)]


abbrev R3 := Fin 3 → ℝ
abbrev S3 := {z : ℂ × ℂ // Complex.normSq z.1 + Complex.normSq z.2 = 1}

lemma sphere_eq (z : S3) :
    z.1.1.re^2 + z.1.1.im^2 + z.1.2.re^2 + z.1.2.im^2 = 1 := by
  have h := z.2
  simp only [Complex.normSq_apply] at h
  nlinarith only [h]

noncomputable def north : S3 := ⟨(0, 1), by simp⟩

lemma compact_s3 : CompactSpace S3 := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : ℂ × ℂ) 1).of_isClosed_subset
  · exact isClosed_eq (by fun_prop) continuous_const
  · rintro ⟨u, v⟩ h
    change Complex.normSq u + Complex.normSq v = 1 at h
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    exact ⟨by nlinarith [norm_nonneg u, sq_nonneg ‖v‖],
      by nlinarith [norm_nonneg v, sq_nonneg ‖u‖]⟩

instance : CompactSpace S3 := compact_s3

noncomputable def ssum (p : R3) : ℝ := p 0^2 + p 1^2 + p 2^2

lemma sden_pos (p : R3) : 0 < ssum p + 1 := by unfold ssum; positivity

noncomputable def stereo (p : R3) : S3 :=
  ⟨(⟨2*p 0/(ssum p+1), 2*p 1/(ssum p+1)⟩,
    ⟨(ssum p-1)/(ssum p+1), 2*p 2/(ssum p+1)⟩), by
    simp only [Complex.normSq_apply]
    field_simp [(sden_pos p).ne']
    unfold ssum
    ring⟩

lemma stereo_ne_north (p : R3) : stereo p ≠ north := by
  intro h
  have e := congrArg (fun z : S3 => z.1.2.re) h
  change (ssum p-1)/(ssum p+1) = 1 at e
  field_simp [(sden_pos p).ne'] at e
  linarith

lemma stereo_cont : Continuous stereo := by
  apply Continuous.subtype_mk
  have hc : Continuous ssum := by unfold ssum; fun_prop
  have hh (f : R3 → ℝ) (hf : Continuous f) : Continuous (fun p => f p / (ssum p+1)) :=
    hf.div (by fun_prop) (fun p => (sden_pos p).ne')
  have hmk (f g : R3 → ℝ) (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun p => (⟨f p, g p⟩ : ℂ)) := by
    have e : (fun p => (⟨f p, g p⟩ : ℂ)) = fun p => (f p : ℂ) + (g p : ℂ) * Complex.I := by
      funext p
      exact (Complex.re_add_im (⟨f p,g p⟩ : ℂ)).symm
    rw [e]
    fun_prop
  exact (hmk _ _ (hh _ (by fun_prop)) (hh _ (by fun_prop))).prodMk
    (hmk _ _ (hh _ (by fun_prop)) (hh _ (by fun_prop)))

noncomputable def back (z : S3) : R3 :=
  ![z.1.1.re / (1-z.1.2.re), z.1.1.im / (1-z.1.2.re), z.1.2.im / (1-z.1.2.re)]

lemma sden_back {z : S3} (hz : z ≠ north) : 1 - z.1.2.re ≠ 0 := by
  intro h
  have hr : z.1.2.re = 1 := by linarith
  have e := sphere_eq z
  rw [hr] at e
  have e₁ : z.1.1.re = 0 := by nlinarith [sq_nonneg z.1.1.im, sq_nonneg z.1.2.im]
  have e₂ : z.1.1.im = 0 := by nlinarith [sq_nonneg z.1.1.re, sq_nonneg z.1.2.im]
  have e₃ : z.1.2.im = 0 := by nlinarith [sq_nonneg z.1.1.re, sq_nonneg z.1.1.im]
  apply hz
  apply Subtype.ext
  exact Prod.ext (Complex.ext e₁ e₂) (Complex.ext hr e₃)

lemma back_stereo (p : R3) : back (stereo p) = p := by
  have hd : 1 - (ssum p - 1)/(ssum p+1) = 2/(ssum p+1) := by
    field_simp [(sden_pos p).ne']
    <;> ring
  funext i
  fin_cases i <;> simp [stereo, back, hd] <;> field_simp [(sden_pos p).ne'] <;> ring

lemma stereo_back {z : S3} (hz : z ≠ north) : stereo (back z) = z := by
  have hd := sden_back hz
  have eq := sphere_eq z
  have hss : ssum (back z) = (1 + z.1.2.re)/(1-z.1.2.re) := by
    simp [ssum, back]
    field_simp [hd]
    linear_combination eq
  have hsum : ssum (back z)+1 = 2/(1-z.1.2.re) := by
    rw [hss]
    field_simp [hd]
    <;> ring
  apply Subtype.ext
  apply Prod.ext <;> apply Complex.ext
  · change 2 * back z 0 / (ssum (back z)+1) = _
    rw [hsum]
    simp [back, hd]
    field_simp [hd]
  · change 2 * back z 1 / (ssum (back z)+1) = _
    rw [hsum]
    simp [back, hd]
    field_simp [hd]
  · change (ssum (back z)-1)/(ssum (back z)+1) = _
    rw [hsum, hss]
    field_simp [hd]
    <;> ring
  · change 2 * back z 2 / (ssum (back z)+1) = _
    rw [hsum]
    simp [back, hd]
    field_simp [hd]

noncomputable def stereoOpen : R3 ≃ₜ {z : S3 // z ≠ north} where
  toFun p := ⟨stereo p, stereo_ne_north p⟩
  invFun z := back z.1
  left_inv := back_stereo
  right_inv z := Subtype.ext (stereo_back z.2)
  continuous_toFun := stereo_cont.subtype_mk _
  continuous_invFun := by
    apply continuous_pi_iff.mpr
    intro i
    have hc : Continuous (fun z : {z : S3 // z ≠ north} => (z.1 : ℂ × ℂ)) :=
      continuous_subtype_val.comp continuous_subtype_val
    fin_cases i <;> simp [back] <;>
      exact Continuous.div (by fun_prop) (by fun_prop) (fun z => sden_back z.2)

noncomputable def stereoAll : OnePoint R3 ≃ₜ S3 := by
  apply OnePoint.equivOfIsEmbeddingOfRangeEq north stereo
  · exact Topology.IsEmbedding.subtypeVal.comp stereoOpen.isEmbedding
  · ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact stereo_ne_north p
    · intro hz
      exact ⟨back z, stereo_back hz⟩

lemma stereoAll_some (p : R3) : stereoAll (p : OnePoint R3) = stereo p := by
  apply OnePoint.equivOfIsEmbeddingOfRangeEq_apply_coe

lemma stereoAll_infty : stereoAll OnePoint.infty = north := by
  apply OnePoint.equivOfIsEmbeddingOfRangeEq_apply_infty

noncomputable def phase (s : ℝ) : ℂ := Complex.exp ((s:ℂ)*Complex.I)

lemma phase_re (s : ℝ) : (phase s).re = cos s := by
  simp [phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma phase_im (s : ℝ) : (phase s).im = sin s := by
  simp [phase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma phase_norm (s : ℝ) : Complex.normSq (phase s) = 1 := by
  rw [Complex.normSq_apply, phase_re, phase_im]
  nlinarith [sin_sq_add_cos_sq s]

lemma phase_pow (s : ℝ) (n : ℕ) : phase s ^ n = phase ((n:ℝ)*s) := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  push_cast
  ring_nf

noncomputable def trefoil (s : ℝ) : S3 := ⟨((3/5:ℂ)*phase (2*s), (4/5:ℂ)*phase (3*s)), by
  rw [Complex.normSq_mul, Complex.normSq_mul, phase_norm, phase_norm]
  norm_num [Complex.normSq_div, Complex.normSq_ofNat]⟩

lemma trefoil_ne_north (s : ℝ) : trefoil s ≠ north := by
  intro h
  have e := congrArg (fun z : S3 => Complex.normSq z.1.1) h
  change Complex.normSq ((3/5:ℂ)*phase (2*s)) = Complex.normSq 0 at e
  rw [Complex.normSq_mul, phase_norm] at e
  norm_num [Complex.normSq_div, Complex.normSq_ofNat] at e

lemma stereo_trefoil (s : ℝ) : stereo (A s) = trefoil s := by
  have h3r : (3/5:ℂ).re = 3/5 := by norm_num [Complex.div_re]
  have h3i : (3/5:ℂ).im = 0 := by norm_num [Complex.div_im]
  have h4r : (4/5:ℂ).re = 4/5 := by norm_num [Complex.div_re]
  have h4i : (4/5:ℂ).im = 0 := by norm_num [Complex.div_im]
  have h : back (trefoil s) = A s := by
    funext i
    fin_cases i <;> simp [back, trefoil, h3r, h3i, h4r, h4i, A, den, rad, height,
      phase_re, phase_im, Complex.mul_re, Complex.mul_im] <;>
      have hd : 5 - 4*cos (3*s) ≠ 0 := (den_pos s).ne' <;>
      field_simp [hd] <;> ring
  rw [← h, stereo_back (trefoil_ne_north s)]

noncomputable def discFree : Set (ℂ × ℂ) :=
  {z | ((5/3:ℂ)*z.1)^3 ≠ ((5/4:ℂ)*z.2)^2}
noncomputable def knotBase : Set (ℂ × ℂ) :=
  {z | Complex.normSq z.1 + Complex.normSq z.2 = 1} ∩ discFree

lemma trefoil_range :
    range trefoil = {z : S3 | z.1 ∉ discFree} := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    change ¬ ((5/3:ℂ)*((3/5:ℂ)*phase (2*s)))^3 ≠
      ((5/4:ℂ)*((4/5:ℂ)*phase (3*s)))^2
    push_neg
    have e₁ (x : ℂ) : (5/3:ℂ)*((3/5:ℂ)*x) = x := by ring
    have e₂ (x : ℂ) : (5/4:ℂ)*((4/5:ℂ)*x) = x := by ring
    rw [e₁, e₂, phase_pow, phase_pow]
    congr 1
    push_cast
    ring
  · intro hz
    let u : ℂ := (5/3:ℂ)*z.1.1
    let v : ℂ := (5/4:ℂ)*z.1.2
    have hu : (3/5:ℂ)*u = z.1.1 := by dsimp [u]; ring
    have hv : (4/5:ℂ)*v = z.1.2 := by dsimp [v]; ring
    have hpow : u^3 = v^2 := not_ne_iff.mp hz
    have hab := congrArg norm hpow
    simp only [norm_pow] at hab
    have hsp := z.2
    rw [← hu, ← hv, Complex.normSq_mul (3/5:ℂ) u, Complex.normSq_mul (4/5:ℂ) v,
      Complex.normSq_eq_norm_sq u, Complex.normSq_eq_norm_sq v] at hsp
    norm_num [Complex.normSq_div, Complex.normSq_ofNat] at hsp
    have hn : ‖u‖ = 1 := by
      rcases lt_trichotomy ‖u‖ 1 with h | h | h
      · have hsq : ‖u‖^2 < 1 := by nlinarith [mul_pos (sub_pos.mpr h) (by positivity : 0 < 1+‖u‖)]
        have hle : ‖u‖^3 ≤ ‖u‖^2 := by nlinarith [mul_nonneg (sq_nonneg ‖u‖) (sub_nonneg.mpr h.le)]
        linarith
      · exact h
      · have hsq : 1 < ‖u‖^2 := by nlinarith [mul_pos (sub_pos.mpr h) (by positivity : 0 < 1+‖u‖)]
        have hle : ‖u‖^2 ≤ ‖u‖^3 := by nlinarith [mul_nonneg (sq_nonneg ‖u‖) (sub_nonneg.mpr h.le)]
        linarith
    have hnv : ‖v‖ = 1 := by
      rw [hn] at hab
      norm_num at hab
      rcases sq_eq_one_iff.mp hab.symm with h | h
      · exact h
      · linarith [norm_nonneg v]
    have hne : u ≠ 0 := by
      intro h
      simp [h] at hn
    let w : Circle := ⟨v/u, by
      change v/u ∈ Metric.sphere (0:ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right, norm_div, hn, hnv, div_one]⟩
    obtain ⟨s, hs⟩ := Circle.exp_surjective w
    have hw : phase s = v/u := by simpa [phase, Circle.coe_exp] using congrArg (fun z : Circle => (z:ℂ)) hs
    have h2 : phase (2*s) = u := by
      rw [← show phase s ^ 2 = phase (2*s) from by simpa using phase_pow s 2, hw]
      field_simp [hne]
      linear_combination -hpow
    have h3 : phase (3*s) = v := by
      rw [← show phase s ^ 3 = phase (3*s) from by simpa using phase_pow s 3, hw]
      field_simp [hne]
      linear_combination -v*hpow
    exact ⟨s, Subtype.ext (Prod.ext (by simpa only [trefoil, h2] using hu)
      (by simpa only [trefoil, h3] using hv))⟩

-- The fibres of this map are the roots of a cubic determined by the two coordinates.
noncomputable def cubic (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1, (2/5:ℂ) * (5*p.1*p.2 - p.2^3))

lemma cubic_cont : Continuous cubic := by unfold cubic; fun_prop

lemma cubic_proper : IsProperMap cubic := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨cubic_cont, ?_⟩
  intro K hK
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  apply (isCompact_closedBall (0 : ℂ × ℂ) (1+8*max R 0)).of_isClosed_subset
    (hK.isClosed.preimage cubic_cont)
  rintro ⟨u,w⟩ hp
  have hb := hR hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hb
  have hu : ‖u‖ ≤ R := hb.1
  have hv := hb.2
  change ‖(2/5:ℂ)*(5*u*w - w^3)‖ ≤ R at hv
  have hnorm (x : ℝ) : ‖(x : ℂ)‖ = |x| := by simp
  have h25 : ‖(2/5:ℂ)‖ = 2/5 := by
    rw [show (2/5:ℂ) = ((2/5:ℝ):ℂ) by norm_num, hnorm]
    norm_num
  have h5 : ‖(5:ℂ)‖ = 5 := by norm_num
  rw [norm_mul, h25] at hv
  have hi := norm_sub_le (5*u*w) (5*u*w - w^3)
  rw [sub_sub_cancel, norm_pow, norm_mul, norm_mul, h5] at hi
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  have hR0 : R ≤ max R 0 := le_max_left _ _
  have hn : 0 ≤ max R 0 := le_max_right _ _
  refine ⟨by dsimp; linarith, ?_⟩
  by_contra! h
  change 1 + 8*max R 0 < ‖w‖ at h
  have he : ‖u‖ ≤ max R 0 := hu.trans hR0
  have hge : 1 ≤ ‖w‖ := by linarith
  have hs : ‖w‖^2 ≥ ‖w‖ := by nlinarith [mul_nonneg (norm_nonneg w) (sub_nonneg.mpr hge)]
  have hstep : ‖w‖^3 ≥ ‖w‖^2 := by
    nlinarith [mul_nonneg (sq_nonneg ‖w‖) (sub_nonneg.mpr hge)]
  have hmul := mul_lt_mul_of_pos_right h (lt_of_lt_of_le zero_lt_one hge)
  have hmul' := mul_nonneg (sub_nonneg.mpr he) (norm_nonneg w)
  have hv' := mul_nonneg hn (sub_nonneg.mpr hge)
  nlinarith

lemma cubic_finite (z : ℂ × ℂ) : (cubic ⁻¹' {z}).Finite := by
  classical
  let p : Polynomial ℂ := Polynomial.X ^ 3 -
    Polynomial.C (5*z.1)*Polynomial.X + Polynomial.C ((5/2:ℂ)*z.2)
  have hc : p.coeff 3 = 1 := by
    simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  have hp : p ≠ 0 := by
    intro h
    simp [h] at hc
  apply ((Polynomial.finite_setOf_isRoot hp).image (fun w => (z.1,w))).subset
  rintro ⟨u,w⟩ hz
  change cubic (u,w) = z at hz
  have h₁ : u = z.1 := congrArg Prod.fst hz
  subst u
  refine ⟨w, ?_, rfl⟩
  change p.eval w = 0
  simp [p]
  have h₂ : (2/5:ℂ)*(5*z.1*w - w^3) = z.2 := congrArg Prod.snd hz
  linear_combination -(5/2:ℂ)*h₂

lemma cubic_local : IsLocalHomeomorphOn cubic (cubic ⁻¹' discFree) := by
  intro p hp
  let a := (2:ℂ)*p.2
  let b := (2/5:ℂ)*(5*p.1 - 3*p.2^2)
  have hb : b ≠ 0 := by
    intro h
    have hu : p.1 = (3/5:ℂ)*p.2^2 := by
      dsimp [b] at h
      linear_combination (1/2:ℂ)*h
    apply hp
    change ((5/3:ℂ)*p.1)^3 = ((5/4:ℂ)*((2/5:ℂ)*(5*p.1*p.2 - p.2^3)))^2
    rw [hu]
    ring
  let d : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun q => (q.1, a*q.1 + b*q.2)
      invFun := fun q => (q.1, (q.2-a*q.1)/b)
      left_inv := fun q => Prod.ext rfl (by dsimp; field_simp [hb]; ring)
      right_inv := fun q => Prod.ext rfl (by dsimp; field_simp [hb]; ring)
      map_add' := fun q r => Prod.ext rfl (by simp; ring)
      map_smul' := fun c q => Prod.ext rfl (by simp; ring) }
  let e := d.toContinuousLinearEquiv
  have h₁ := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasStrictFDerivAt (x := p)
  have h₂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).hasStrictFDerivAt (x := p)
  have hd : HasStrictFDerivAt cubic (e : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)) p := by
    apply (h₁.prodMk ((((h₁.const_mul 5).mul h₂).sub (h₂.pow 3)).const_mul (2/5))).congr_fderiv
    apply ContinuousLinearMap.ext
    intro q
    apply Prod.ext
    · rfl
    · change _ = a*q.1 + b*q.2
      simp [a, b, smul_eq_mul]
      ring
  exact ⟨hd.toOpenPartialHomeomorph cubic, hd.mem_toOpenPartialHomeomorph_source,
    hd.toOpenPartialHomeomorph_coe.symm⟩

abbrev Knot := knotBase
abbrev Roots := cubic ⁻¹' knotBase
noncomputable def rootCover : Roots → Knot := knotBase.restrictPreimage cubic

lemma root_covering : IsCoveringMap rootCover := by
  apply IsCoveringMapOn.isCoveringMap_restrictPreimage
  apply (cubic_proper.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (fun z _ => cubic_finite z) cubic_local).mono
  exact inter_subset_right

open scoped unitInterval

lemma phase_add (s t : ℝ) : phase (s+t) = phase s * phase t := by
  unfold phase
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

lemma phase_cont : Continuous phase := by unfold phase; fun_prop

lemma phase_zero : phase 0 = 1 := by simp [phase]

lemma phase_pi : phase π = -1 := by
  apply Complex.ext <;> simp [phase_re, phase_im]

lemma phase_two_pi : phase (2*π) = 1 := by
  apply Complex.ext <;> simp [phase_re, phase_im]

noncomputable def axisA (s : ℝ) : Knot :=
  ⟨(phase s, 0), by
    refine ⟨by simp [phase_norm], ?_⟩
    change ((5/3:ℂ)*phase s)^3 ≠ ((5/4:ℂ)*0)^2
    simpa [phase]⟩

noncomputable def axisB (s : ℝ) : Knot :=
  ⟨(0, Complex.I * phase s), by
    refine ⟨by simp [Complex.normSq_mul, phase_norm], ?_⟩
    change ((5/3:ℂ)*0)^3 ≠ ((5/4:ℂ)*(Complex.I*phase s))^2
    simp only [mul_zero, zero_pow (by decide : 3 ≠ 0)]
    exact (pow_ne_zero _ (mul_ne_zero (by norm_num) (mul_ne_zero Complex.I_ne_zero
      (Complex.exp_ne_zero _)))).symm⟩

noncomputable def loopA : Path (axisA 0) (axisA 0) where
  toFun t := axisA (2*π*(t:ℝ))
  continuous_toFun := by
    apply Continuous.subtype_mk
    have := phase_cont
    fun_prop
  source' := by simp
  target' := by apply Subtype.ext; simp [axisA, phase_zero, phase_two_pi]

noncomputable def loopB : Path (axisB 0) (axisB 0) where
  toFun t := axisB (2*π*(t:ℝ))
  continuous_toFun := by
    apply Continuous.subtype_mk
    have := phase_cont
    fun_prop
  source' := by simp
  target' := by apply Subtype.ext; simp [axisB, phase_zero, phase_two_pi]

noncomputable def connector : Path (axisB 0) (axisA 0) where
  toFun t :=
    let x := π/2*(t:ℝ)
    ⟨((sin x : ℂ), Complex.I*(cos x : ℂ)), by
      have hx : x ∈ Icc 0 (π/2) := ⟨mul_nonneg (by positivity) t.2.1,
        mul_le_of_le_one_right (by positivity) t.2.2⟩
      have hs := sin_nonneg_of_mem_Icc (show x ∈ Icc 0 π from ⟨hx.1, by linarith [hx.2, pi_pos]⟩)
      have hcircle := sin_sq_add_cos_sq x
      set s := sin x
      set c := cos x
      refine ⟨?_, ?_⟩
      · change Complex.normSq (s : ℂ) + Complex.normSq (Complex.I*(c:ℂ)) = 1
        rw [Complex.normSq_mul]
        simpa [Complex.normSq_ofReal, pow_two] using hcircle
      · intro h
        have hr := congrArg Complex.re h
        change (((5/3:ℂ)*(s:ℂ))^3).re = (((5/4:ℂ)*(Complex.I*(c:ℂ)))^2).re at hr
        have h₁ : (((5/3:ℂ)*(s:ℂ))^3).re = (5/3*s)^3 := by
          norm_num [pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
          <;> ring
        have h₂ : (((5/4:ℂ)*(Complex.I*(c:ℂ)))^2).re = -(5/4*c)^2 := by
          norm_num [pow_succ, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
          <;> ring
        rw [h₁, h₂] at hr
        have hnon := pow_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 5/3) hs) 3
        have hzero : (5/4*c)^2 = 0 := by nlinarith [sq_nonneg (5/4*c)]
        have hcos : c = 0 := by
          by_contra hn
          exact (pow_ne_zero 2 (mul_ne_zero (by norm_num) hn)) hzero
        have hsin : s = 0 := by
          by_contra hn
          have he : (5/3*s)^3 = 0 := by simpa [hcos] using hr
          exact (pow_ne_zero 3 (mul_ne_zero (by norm_num) hn)) he
        simp [hsin, hcos] at hcircle⟩
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  source' := by apply Subtype.ext; simp [axisB, phase_zero]
  target' := by apply Subtype.ext; simp [axisA, phase_zero]

abbrev Fib (x : Knot) := rootCover ⁻¹' {x}

noncomputable def monoPath {x y : Knot} (p : Path x y) : Fib x → Fib y :=
  root_covering.monodromy (Path.Homotopic.Quotient.mk p)

lemma fibres_eq {x : Knot} (e f : Fib x) (h : e.1.1.2 = f.1.1.2) : e = f := by
  have he : cubic e.1.1 = x.1 := congrArg Subtype.val e.2
  have hf : cubic f.1.1 = x.1 := congrArg Subtype.val f.2
  have hfst := congrArg (fun z : ℂ × ℂ => z.1) (he.trans hf.symm)
  change e.1.1.1 = f.1.1.1 at hfst
  exact Subtype.ext (Subtype.ext (Prod.ext hfst h))

lemma mono_formula {x y : Knot} (p : Path x y) (e : Fib x)
    (w : ↑unitInterval → ℂ) (hc : Continuous w)
    (hw : ∀ t, cubic ((p t).1.1, w t) = (p t).1)
    (h0 : w 0 = e.1.1.2) : (monoPath p e).1.1.2 = w 1 := by
  have hp : Continuous (fun t => (p t).1.1) :=
    (continuous_fst.comp continuous_subtype_val).comp p.continuous
  have hmem (t : ↑unitInterval) : ((p t).1.1, w t) ∈ Roots := by
    change cubic ((p t).1.1, w t) ∈ knotBase
    rw [hw]
    exact (p t).2
  let G : C(↑unitInterval, Roots) := ⟨fun t => ⟨((p t).1.1, w t), hmem t⟩,
    Continuous.subtype_mk (hp.prodMk hc) hmem⟩
  have hg (t : ↑unitInterval) : rootCover (G t) = p t := Subtype.ext (hw t)
  have he : rootCover e.1 = x := e.2
  have hg0 : G 0 = e.1 := by
    apply Subtype.ext
    apply Prod.ext
    · have h := congrArg (fun z : Knot => z.1.1) he
      change e.1.1.1 = x.1.1 at h
      change (p 0).1.1 = e.1.1.1
      rw [p.source]
      exact h.symm
    · exact h0
  have hpath : G = root_covering.liftPath p.toContinuousMap e.1
      (p.source.trans he.symm) := (root_covering.eq_liftPath_iff' _).mpr
    ⟨funext hg, hg0⟩
  change (root_covering.liftPath p.toContinuousMap e.1 (p.source.trans he.symm) 1).1.2 = w 1
  rw [← hpath]
  rfl

lemma loopA_mono (e : Fib (axisA 0)) :
    (monoPath loopA e).1.1.2 = -e.1.1.2 := by
  let w := e.1.1.2
  have he : cubic e.1.1 = (axisA 0).1 := congrArg Subtype.val e.2
  have hx : e.1.1.1 = 1 := by simpa [axisA, phase_zero, cubic] using congrArg Prod.fst he
  have hw : w^3 = 5*w := by
    have h := congrArg Prod.snd he
    change (2/5:ℂ)*(5*e.1.1.1*w-w^3)=0 at h
    rw [hx] at h
    linear_combination -(5/2:ℂ)*h
  have f := mono_formula loopA e (fun t => w*phase (π*(t:ℝ))) (by have := phase_cont; fun_prop)
    (by
      intro t
      change cubic (phase (2*π*(t:ℝ)), w*phase (π*(t:ℝ))) = (phase (2*π*(t:ℝ)), 0)
      apply Prod.ext
      · rfl
      dsimp [cubic]
      have h : phase (π*(t:ℝ))^3 = phase (2*π*(t:ℝ))*phase (π*(t:ℝ)) := by
        rw [phase_pow, ← phase_add]
        congr 1
        push_cast
        ring
      rw [mul_pow, hw, h]
      ring)
    (by simp [phase_zero, w])
  simpa [phase_pi, w] using f

lemma loopB_mono_ne (e : Fib (axisB 0)) : monoPath loopB e ≠ e := by
  let w := e.1.1.2
  have he : cubic e.1.1 = (axisB 0).1 := congrArg Subtype.val e.2
  have hx : e.1.1.1 = 0 := congrArg Prod.fst he
  have hw : w^3 = -(5/2:ℂ)*Complex.I := by
    have h := congrArg Prod.snd he
    change (2/5:ℂ)*(5*e.1.1.1*w-w^3)=Complex.I * phase 0 at h
    rw [hx, phase_zero] at h
    linear_combination -(5/2:ℂ)*h
  have hne : w ≠ 0 := by
    intro h
    simp [h, Complex.I_ne_zero] at hw
  have f := mono_formula loopB e (fun t => w*phase ((2*π/3)*(t:ℝ))) (by have := phase_cont; fun_prop)
    (by
      intro t
      change cubic (0, w*phase ((2*π/3)*(t:ℝ))) = (0, Complex.I*phase (2*π*(t:ℝ)))
      apply Prod.ext
      · rfl
      dsimp [cubic]
      have h : phase ((2*π/3)*(t:ℝ))^3 = phase (2*π*(t:ℝ)) := by
        rw [phase_pow]
        congr 1
        push_cast
        ring
      rw [mul_pow, hw, h]
      ring)
    (by simp [phase_zero, w])
  intro h
  rw [h] at f
  rw [show ((1 : ↑unitInterval) : ℝ) = 1 from rfl, mul_one] at f
  have hphase : phase (2*π/3) = 1 := mul_left_cancel₀ hne (by simpa only [mul_one] using f.symm)
  have hc : cos (2*π/3) = 1 := by simpa [phase_re] using congrArg Complex.re hphase
  have h0 := (cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).mp hc
  linarith [pi_pos]

abbrev StdComp := {z : S3 // z.1.2 ≠ 0}

noncomputable def stdCoords (z : StdComp) : ℂ × Circle :=
  (z.1.1.1 / (‖z.1.1.2‖ : ℝ), ⟨z.1.1.2 / (‖z.1.1.2‖ : ℝ), by
    change z.1.1.2 / (‖z.1.1.2‖ : ℝ) ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr z.2)]⟩)

noncomputable def stdSize (u : ℂ) : ℝ := √(1+‖u‖^2)

lemma stdSize_pos (u : ℂ) : 0 < stdSize u := sqrt_pos.2 (by positivity)

noncomputable def stdBack (z : ℂ × Circle) : StdComp :=
  ⟨⟨(z.1 / (stdSize z.1 : ℝ), (z.2:ℂ) / (stdSize z.1 : ℝ)), by
    rw [Complex.normSq_div, Complex.normSq_div,
      Complex.normSq_eq_norm_sq z.1, Complex.normSq_eq_norm_sq (z.2:ℂ), Circle.norm_coe]
    have h : Complex.normSq (stdSize z.1 : ℂ) = 1+‖z.1‖^2 := by
      rw [Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_of_nonneg (stdSize_pos _).le]
      exact sq_sqrt (by positivity)
    rw [h]
    field_simp
    <;> ring⟩, div_ne_zero (by
      intro h
      simpa [h] using Circle.norm_coe z.2) (by exact_mod_cast (stdSize_pos _).ne')⟩

lemma stdCoords_cont : Continuous stdCoords := by
  have hc : Continuous (fun z : StdComp => (z.1 : ℂ × ℂ)) :=
    continuous_subtype_val.comp continuous_subtype_val
  apply Continuous.prodMk
  · exact Continuous.div (hc.fst) (by fun_prop) (fun z => by
      exact_mod_cast norm_ne_zero_iff.mpr z.2)
  · apply Continuous.subtype_mk
    exact Continuous.div (hc.snd) (by fun_prop) (fun z => by
      exact_mod_cast norm_ne_zero_iff.mpr z.2)

lemma stdBack_cont : Continuous stdBack := by
  have hs : Continuous stdSize := by unfold stdSize; fun_prop
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact Continuous.div continuous_fst (by fun_prop) (fun z => by exact_mod_cast (stdSize_pos z.1).ne')
  · exact Continuous.div (continuous_subtype_val.comp continuous_snd) (by fun_prop) (fun z =>
      by exact_mod_cast (stdSize_pos z.1).ne')

lemma stdBack_coords (z : StdComp) : stdBack (stdCoords z) = z := by
  let u := z.1.1.1
  let v := z.1.1.2
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr z.2
  have h : ‖u‖^2+‖v‖^2=1 := by simpa only [Complex.normSq_eq_norm_sq] using z.1.2
  have e : stdSize (u / (‖v‖:ℝ)) = 1 / ‖v‖ := by
    unfold stdSize
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v)]
    have he : 1 + (‖u‖/‖v‖)^2 = (1/‖v‖)^2 := by
      field_simp [hnv]
      linarith
    rw [he, sqrt_sq (by positivity)]
  have he (w : ℂ) : (w / (‖v‖:ℝ)) / (stdSize (u / (‖v‖:ℝ)) : ℝ) = w := by
    rw [e]
    push_cast
    field_simp [show (‖v‖:ℂ) ≠ 0 by exact_mod_cast hnv]
  exact Subtype.ext (Subtype.ext (Prod.ext (he u) (he v)))

noncomputable def stdCombine (b p q : StdComp) : StdComp :=
  stdBack ((stdCoords p).1 + (stdCoords q).1 - (stdCoords b).1,
    (stdCoords p).2 * (stdCoords q).2 / (stdCoords b).2)

lemma stdCombine_comm (b p q : StdComp) : stdCombine b p q = stdCombine b q p := by
  unfold stdCombine
  rw [add_comm (stdCoords p).1, mul_comm (stdCoords p).2]

lemma stdCombine_left (b q : StdComp) : stdCombine b b q = q := by
  unfold stdCombine
  rw [add_comm (stdCoords b).1, add_sub_cancel_right,
    mul_comm (stdCoords b).2, mul_div_cancel_right]
  exact stdBack_coords q

lemma stdCombine_right (b p : StdComp) : stdCombine b p b = p := by
  rw [stdCombine_comm, stdCombine_left]

lemma stdCombine_cont (b : StdComp) :
    Continuous (fun p : StdComp × StdComp => stdCombine b p.1 p.2) := by
  unfold stdCombine
  have hp : Continuous (fun p : StdComp × StdComp => stdCoords p.1) :=
    stdCoords_cont.comp continuous_fst
  have hq : Continuous (fun p : StdComp × StdComp => stdCoords p.2) :=
    stdCoords_cont.comp continuous_snd
  simp only [div_eq_mul_inv]
  exact stdBack_cont.comp (((hp.fst.add hq.fst).sub continuous_const).prodMk
    ((hp.snd.mul hq.snd).mul continuous_const))

section
variable {W : Type} [TopologicalSpace W] {b : W}
variable (op : W → W → W)
variable (hc : Continuous (Function.uncurry op))
variable (hl : ∀ x, op b x = x) (hr : ∀ x, op x b = x)

noncomputable def combinedPath (p q : Path b b) : Path b b where
  toFun t := op (p t) (q t)
  continuous_toFun := hc.comp (p.continuous.prodMk q.continuous)
  source' := by simp [hl]
  target' := by simp [hl]

noncomputable def delayedHomotopy (p q : Path b b) :
    (p.trans q).Homotopy (combinedPath op hc hl p q) where
  toFun z := op ((p.delayReflRight z.1) z.2) ((q.delayReflLeft z.1) z.2)
  continuous_toFun := by
    have hR : Continuous (fun z : ↑unitInterval × ↑unitInterval => p.delayReflRight z.1) :=
      Path.continuous_delayReflRight.comp (continuous_fst.prodMk continuous_const)
    have hL : Continuous (fun z : ↑unitInterval × ↑unitInterval => q.delayReflLeft z.1) :=
      Path.continuous_delayReflLeft.comp (continuous_fst.prodMk continuous_const)
    exact hc.comp ((hR.eval continuous_snd).prodMk (hL.eval continuous_snd))
  map_zero_left t := by
    change op ((p.delayReflRight 0) t) ((q.delayReflLeft 0) t) = (p.trans q) t
    rw [Path.delayReflRight_zero, Path.delayReflLeft_zero]
    simp only [Path.trans_apply]
    split <;> rename_i ht <;> simp [ht, hl, hr]
  map_one_left t := by
    change op ((p.delayReflRight 1) t) ((q.delayReflLeft 1) t) = combinedPath op hc hl p q t
    rw [Path.delayReflRight_one, Path.delayReflLeft_one]
    rfl
  prop' t s hs := by
    change s ∈ ({0, 1} : Set ↑unitInterval) at hs
    simp only [mem_insert_iff, mem_singleton_iff] at hs
    rcases hs with rfl | rfl <;> simp [hl]

include hc hl hr in
lemma paths_commute (hcomm : ∀ x y, op x y = op y x) (p q : Path b b) :
    Path.Homotopic (p.trans q) (q.trans p) := by
  have e : combinedPath op hc hl p q = combinedPath op hc hl q p :=
    Path.ext (funext fun t => hcomm (p t) (q t))
  exact ⟨(delayedHomotopy op hc hl hr p q).trans
    ((delayedHomotopy op hc hl hr q p).cast rfl e.symm).symm⟩

end

lemma std_commuting {b : StdComp} (p q : Path b b) :
    Path.Homotopic (p.trans q) (q.trans p) :=
  paths_commute (stdCombine b) (stdCombine_cont b) (stdCombine_left b) (stdCombine_right b)
    (stdCombine_comm b) p q

lemma commuting_of_homeo {W Z : Type} [TopologicalSpace W] [TopologicalSpace Z]
    (h : W ≃ₜ Z) (hc : ∀ {b : Z} (p q : Path b b), Path.Homotopic (p.trans q) (q.trans p))
    {b : W} (p q : Path b b) : Path.Homotopic (p.trans q) (q.trans p) := by
  obtain ⟨H⟩ := hc (p.map h.continuous) (q.map h.continuous)
  rw [← Path.map_trans, ← Path.map_trans] at H
  let f : C(Z, W) := ⟨h.symm, h.continuous_symm⟩
  have he : b = h.symm (h b) := (h.symm_apply_apply b).symm
  have hp (r : Path b b) :
      ((r.map h.continuous).map f.continuous).cast he he = r := by
    apply Path.ext
    funext t
    exact h.symm_apply_apply (r t)
  exact ⟨((H.map f).pathCast he he).cast (hp (p.trans q)) (hp (q.trans p))⟩

lemma mono_concat {x y z : Knot} (p : Path x y) (q : Path y z) (e : Fib x) :
    monoPath (p.trans q) e = monoPath q (monoPath p e) := by
  unfold monoPath
  rw [Path.Homotopic.Quotient.mk_trans, IsCoveringMap.monodromy_trans_apply]

lemma mono_back {x y : Knot} (p : Path x y) (e : Fib x) :
    monoPath p.symm (monoPath p e) = e := by
  rw [← mono_concat]
  unfold monoPath
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_symm, IsCoveringMap.monodromy_refl]
  rfl

lemma knot_noncommuting :
    ∃ (p q : Path (axisB 0) (axisB 0)), ¬ Path.Homotopic (p.trans q) (q.trans p) := by
  let p := connector.trans (loopA.trans connector.symm)
  refine ⟨p, loopB, ?_⟩
  let eA : Fib (axisA 0) :=
    ⟨⟨(1,0), by
      have h : cubic (1,0) = (axisA 0).1 := by simp [cubic, axisA, phase_zero]
      change cubic (1,0) ∈ knotBase
      rw [h]
      exact (axisA 0).2⟩, by apply Subtype.ext; simp [rootCover, cubic, axisA, phase_zero]⟩
  have heA : eA.1.1.2 = 0 := rfl
  have hbij := root_covering.monodromy_bijective (Path.Homotopic.Quotient.mk connector)
  obtain ⟨e, he⟩ := hbij.2 eA
  change monoPath connector e = eA at he
  have hfix (f : Fib (axisB 0)) : monoPath p f = f ↔ (monoPath connector f).1.1.2 = 0 := by
    have hi := root_covering.monodromy_bijective (Path.Homotopic.Quotient.mk connector.symm)
    have hback := mono_back connector f
    change monoPath connector.symm (monoPath connector f) = f at hback
    have hpre :
        monoPath loopA (monoPath connector f) = monoPath connector f ↔
          (monoPath connector f).1.1.2 = 0 := by
      constructor
      · intro h
        have eq := loopA_mono (monoPath connector f)
        rw [h] at eq
        linear_combination (1/2:ℂ)*eq
      · intro h
        apply fibres_eq
        rw [loopA_mono, h, neg_zero]
    unfold p
    rw [mono_concat, mono_concat]
    exact ⟨fun h => hpre.mp (hi.1 (h.trans hback.symm)),
      fun h => (congrArg (monoPath connector.symm) (hpre.mpr h)).trans hback⟩
  have hefix : monoPath p e = e := (hfix e).mpr (by rw [he, heA])
  have hunique (f : Fib (axisB 0)) (hf : monoPath p f = f) : f = e := by
    apply hbij.1
    change monoPath connector f = monoPath connector e
    apply fibres_eq
    rw [(hfix f).mp hf, he, heA]
  intro h
  have hq : Path.Homotopic.Quotient.mk (p.trans loopB) =
      Path.Homotopic.Quotient.mk (loopB.trans p) := Quotient.sound h
  have hmono : monoPath (p.trans loopB) e = monoPath (loopB.trans p) e :=
    congrArg (fun q => root_covering.monodromy q e) hq
  rw [mono_concat p loopB e, mono_concat loopB p e, hefix] at hmono
  exact loopB_mono_ne e (hunique _ hmono.symm)

lemma stereo_hopf (p : R3) : (stereo p).1.2 = 0 ↔ p ∈ hopf₁ := by
  constructor
  · intro h
    have hr := congrArg Complex.re h
    have hi := congrArg Complex.im h
    change (ssum p - 1)/(ssum p+1) = 0 at hr
    change 2*p 2/(ssum p+1) = 0 at hi
    have he := (div_eq_zero_iff.mp hr).resolve_right (sden_pos p).ne'
    have hz := (div_eq_zero_iff.mp hi).resolve_right (sden_pos p).ne'
    have hez : p 2 = 0 := by linarith
    change p 0^2+p 1^2=1 ∧ p 2=0
    exact ⟨by simpa [ssum, hez, sub_eq_zero] using he, hez⟩
  · rintro ⟨h, hz⟩
    have hs : ssum p = 1 := by simp [ssum, hz, h]
    apply Complex.ext
    · change (ssum p - 1)/(ssum p+1) = 0
      rw [hs, sub_self, zero_div]
    · change 2*p 2/(ssum p+1) = 0
      simp [hz]

lemma knot_to_mem (z : Knot) : (⟨z.1, z.2.1⟩ : S3) ∈ (range trefoil)ᶜ := by
  rw [trefoil_range]
  exact not_not_intro z.2.2

lemma knot_from_mem (z : ↑((range trefoil)ᶜ : Set S3)) : z.1.1 ∈ knotBase := by
  refine ⟨z.1.2, ?_⟩
  by_contra hn
  apply z.2
  have hh (w : S3) : w ∈ range trefoil ↔ w.1 ∉ discFree := by rw [trefoil_range]; rfl
  exact (hh z.1).mpr hn

noncomputable def knotToComp : Knot ≃ₜ ↑((range trefoil)ᶜ : Set S3) where
  toFun z := ⟨⟨z.1, z.2.1⟩, knot_to_mem z⟩
  invFun z := ⟨z.1.1, knot_from_mem z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.subtype_mk (fun z : Knot => z.2.1)).subtype_mk knot_to_mem
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk knot_from_mem

theorem not_homeomorphic_knot :
    ¬ ∃ e : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ), e '' range A = hopf₁ := by
  rintro ⟨e, he⟩
  let H := (stereoAll.symm.trans (Homeomorph.onePointCongr e)).trans stereoAll
  have hst (p : R3) : H (stereo p) = stereo (e p) := by
    change stereoAll (Homeomorph.onePointCongr e (stereoAll.symm (stereo p))) = _
    rw [← stereoAll_some p, Homeomorph.symm_apply_apply]
    change stereoAll (OnePoint.map e (p : OnePoint R3)) = _
    rw [OnePoint.map_some, stereoAll_some]
  have himg : H '' range trefoil = {z : S3 | z.1.2 = 0} := by
    ext z
    constructor
    · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
      rw [← stereo_trefoil, hst]
      change (stereo (e (A s))).1.2 = 0
      exact (stereo_hopf _).mpr (he ▸ mem_image_of_mem e (mem_range_self s))
    · intro hz
      have hzn : z ≠ north := by
        intro h
        change z.1.2 = 0 at hz
        rw [h] at hz
        simpa [north] using hz
      have hp : back z ∈ hopf₁ := (stereo_hopf _).mp (by rwa [stereo_back hzn])
      obtain ⟨_, ⟨s, rfl⟩, hs⟩ := he.symm ▸ hp
      exact ⟨trefoil s, mem_range_self s, by
        rw [← stereo_trefoil, hst, hs, stereo_back hzn]⟩
  have hsets : (range trefoil)ᶜ = H ⁻¹' {z : S3 | z.1.2 ≠ 0} := by
    ext z
    change z ∉ range trefoil ↔ (H z).1.2 ≠ 0
    rw [← show H z ∈ H '' range trefoil ↔ z ∈ range trefoil from
      H.injective.mem_set_image]
    rw [himg]
    rfl
  let eqv : Knot ≃ₜ StdComp := knotToComp.trans (H.sets hsets)
  obtain ⟨p, q, hn⟩ := knot_noncommuting
  exact hn (commuting_of_homeo eqv std_commuting p q)


theorem gauss_integral : lk A B = -1 := by
  let T (k : ℕ) := (k:ℝ)*π/2
  have ht0 : T 0 = 0 := by simp [T]
  have ht4 : T 4 = 2*π := by norm_num [T]; ring
  have hT (k : ℕ) : T k ≤ T (k+1) := by
    unfold T
    push_cast
    linarith [pi_pos]
  have hP0 (q : ℝ) : (∫ t in (0:ℝ)..(2*π), P q (T 0) t) = 2*π := by
    apply P_center q _ _ (equator 0) _
    · norm_num [ht0, A, rad, den]
    · simp [ht0, A, height]
  have hP4 (q : ℝ) : (∫ t in (0:ℝ)..(2*π), P q (T 4) t) = 2*π := by
    have e : A (T 4) = A 0 := by rw [ht4]; simpa only [zero_add] using A_per 0
    apply P_center q _ _ (equator 4) _
    · change A (T 4) 0 = 3
      rw [e]
      norm_num [A, rad, den]
    · change A (T 4) 2 = 0
      rw [e]
      simp [A, height]
  have hPm (q : ℝ) (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
      (∫ t in (0:ℝ)..(2*π), P q (T k) t) = 0 :=
    P_outside q (T k) (outside_mid k hk) (equator k)
  have hF (k : ℕ) :
      (-1:ℝ)^k * (∫ s in T k..T (k+1), ∫ t in (0:ℝ)..(2*π), J s t) =
        (∫ t in (0:ℝ)..(2*π), P ((-1)^k) (T (k+1)) t) -
        (∫ t in (0:ℝ)..(2*π), P ((-1)^k) (T k) t) := by
    apply flux _ _ _ (hT k)
    · rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · left
        rw [hm, ← two_mul, pow_mul]
        norm_num
      · right
        rw [hm, pow_add, pow_mul]
        norm_num
    · intro s hs
      apply slab_sign k s
      simpa only [T, Nat.cast_add, Nat.cast_one] using hs
  have h0 := hF 0
  have h1 := hF 1
  have h2 := hF 2
  have h3 := hF 3
  change _ = _ at h0 h1 h2 h3
  rw [hP0, hPm _ 1 (by decide)] at h0
  rw [hPm _ 1 (by decide), hPm _ 2 (by decide)] at h1
  rw [hPm _ 2 (by decide), hPm _ 3 (by decide)] at h2
  rw [hPm _ 3 (by decide), hP4] at h3
  norm_num only [pow_zero, one_mul, zero_sub, pow_one, neg_one_mul, neg_sq, one_pow, sub_self] at h0 h1 h2 h3
  let F (s : ℝ) := ∫ t in (0:ℝ)..(2*π), J s t
  have hI (a b : ℝ) (hab : a ≤ b) : IntervalIntegrable F volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    have hi := int_rect (f := J) (a := a) (b := b) (c := 0) (d := 2*π) quantity_cont.continuousOn
    simpa only [F, IntegrableOn, Function.uncurry, intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π)] using
      hi.integral_prod_left
  have h01 := hI (T 0) (T 1) (hT 0)
  have h12 := hI (T 1) (T 2) (hT 1)
  have h23 := hI (T 2) (T 3) (hT 2)
  have h34 := hI (T 3) (T 4) (hT 3)
  have htotal :
      (∫ s in T 0..T 4, F s) =
      (∫ s in T 0..T 1, F s) + (∫ s in T 1..T 2, F s) +
        (∫ s in T 2..T 3, F s) + (∫ s in T 3..T 4, F s) := by
    rw [intervalIntegral.integral_add_adjacent_intervals h01 h12,
      intervalIntegral.integral_add_adjacent_intervals (h01.trans h12) h23,
      intervalIntegral.integral_add_adjacent_intervals ((h01.trans h12).trans h23) h34]
  have hv : (∫ s in T 0..T 4, F s) = -4*π := by
    unfold F at htotal ⊢
    norm_num at h3
    linarith
  have hv' : (∫ s in (0:ℝ)..(2*π), F s) = -4*π := by simpa only [ht0, ht4] using hv
  rw [lk_J]
  change (1 / (4*π)) * (∫ s in (0:ℝ)..(2*π), F s) = -1
  rw [hv']
  field_simp [pi_ne_zero]

end MO202487

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_202487.main) := by
  intro main
  open MO202487 in
  obtain ⟨H, _, _, _, hA, _⟩ :=
    main A B A_smooth B_smooth A_per B_per A_inj B_inj A_deriv_ne B_deriv_ne
      disj (Or.inr gauss_integral)
  exact MO202487.not_homeomorphic_knot ⟨H 1, hA⟩
