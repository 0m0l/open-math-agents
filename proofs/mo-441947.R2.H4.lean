import OMAReductions.R_mo_441947_R2

/-
MathOverflow 441947. Statement credited to @strickvl and reduction to
@bigdegenenergy. Proof by Astra 6.3 Medium.

Set q = A⁻² and t = 1-q. The family of degree n lies below the cap
with damping nq, and after contracting x by t it lies above that cap.
Conversely take n = floor(c/q)+1. The family lies below the cap of
damping c, and after the same contraction lies above t times the cap.
Thus contraction of the base and height gives the lower estimate on
suprema, and contraction of the integration domain gives the upper one.
-/
open Set MeasureTheory Filter
open scoped Topology
open OMA.S_mo_441947 (family familyRatios)

private noncomputable def cap (c x : ℝ) := (1 - x^2) * Real.exp (-c*x^2)
private noncomputable def total (f : ℝ → ℝ) := ∫ x in (-1:ℝ)..1, f x

private lemma box_sq {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : x^2 ≤ 1 := by
  nlinarith [hx.1,hx.2]

private lemma power_bounds {A q t x : ℝ} (hq : q = 1/A^2) (hp : 0 < q) (hu : q < 1)
    (ht : t = 1-q) (hx : x ∈ Icc (-1:ℝ) 1) :
    t ≤ 1 - (t*x/A)^2 ∧ 0 ≤ 1 - (x/A)^2 ∧
    1 - (x/A)^2 ≤ Real.exp (-q*x^2) ∧ Real.exp (-q*x^2) ≤ 1 - (t*x/A)^2 := by
  have ex : (x/A)^2 = q*x^2 := by rw [div_pow,hq];ring
  have ey : (t*x/A)^2 = t^2*(q*x^2) := by rw [div_pow,mul_pow,hq];ring
  have h0 : 0 ≤ q*x^2 := by positivity
  have h1 : q*x^2 ≤ q := mul_le_of_le_one_right hp.le (box_sq hx)
  have ht' : t^2 ≤ t := by nlinarith
  have small : t^2 * (q*x^2) ≤ q := by nlinarith [mul_le_mul_of_nonneg_right (show t^2 ≤ 1 by linarith) h0]
  rw [ex,ey]
  refine ⟨by linarith,by linarith,by linarith [Real.add_one_le_exp (-q*x^2)],?_⟩
  rw [neg_mul,Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  have hm : t^2*(q*x^2+1) ≤ 1 := by
    calc
      _ ≤ t*(q+1) := mul_le_mul ht' (by linarith) (by linarith) (by linarith)
      _ ≤ 1 := by rw [ht]; nlinarith
  calc
    _ ≤ (1-t^2*(q*x^2))*(q*x^2+1) := by
      linarith [mul_le_mul_of_nonneg_right hm h0]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)

private lemma sandwich {A q t : ℝ} (hq : q = 1/A^2) (hp : 0 < q) (hu : q < 1)
    (ht : t = 1-q) (n : ℕ) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    family A n x ≤ cap (n*q) x ∧ cap (n*q) x ≤ family A n (t*x) := by
  obtain ⟨_,p,u,l⟩ := power_bounds hq hp hu ht hx
  have b := box_sq hx
  unfold family cap
  rw [show -((n:ℝ)*q)*x^2 = n*(-q*x^2) by ring,Real.exp_nat_mul]
  refine ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p u n) (by linarith),?_⟩
  have htx : (t*x)^2 ≤ x^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg x) (by nlinarith)
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ (Real.exp_pos _).le l n)
    (by positivity) (by linarith)

private lemma cap_order {c d x : ℝ} (h : c ≤ d) (hx : x ∈ Icc (-1:ℝ) 1) :
    cap d x ≤ cap c x :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg h) (sq_nonneg x))) (sub_nonneg.mpr (box_sq hx))

private lemma approximate {A q t : ℝ} (hq : q = 1/A^2) (hp : 0 < q) (hu : q < 1)
    (ht : t = 1-q) (c : ℝ) (hc : 0 ≤ c) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ Icc (-1:ℝ) 1,
      family A n x ≤ cap c x ∧ t * cap c x ≤ family A n (t*x) := by
  let k := ⌊c/q⌋₊
  have lo : (k:ℝ)*q ≤ c := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hi : c ≤ ((k+1:ℕ):ℝ)*q := by
    rw [Nat.cast_add,Nat.cast_one]
    exact ((div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)).le
  refine ⟨k+1, Nat.succ_pos _, ?_⟩
  intro x hx
  have h := (sandwich hq hp hu ht k x hx).2
  refine ⟨(sandwich hq hp hu ht (k+1) x hx).1.trans (cap_order hi hx),?_⟩
  have htpos : 0 ≤ t := by linarith
  have h0 : 0 ≤ cap c x := mul_nonneg (sub_nonneg.mpr (box_sq hx)) (Real.exp_pos _).le
  have hl := (power_bounds hq hp hu ht hx).1
  rw [show family A (k+1) (t*x) = (1-(t*x/A)^2) * family A k (t*x) by
    unfold family;rw [pow_succ];ring]
  exact mul_le_mul hl ((cap_order lo hx).trans h) h0 (htpos.trans hl)

private lemma contracted_area {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) (nn : ∀ x ∈ Icc (-1:ℝ) 1, 0 ≤ g x)
    (bound : ∀ x ∈ Icc (-1:ℝ) 1, f x ≤ g (t*x)) : t * total f ≤ total g := by
  have c' : Continuous (fun x => g (t*x)) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := volume) (show (-1:ℝ) ≤ 1 by norm_num)
    (cf.intervalIntegrable _ _) (c'.intervalIntegrable _ _) bound
  rw [intervalIntegral.integral_comp_mul_left _ ht.ne', mul_neg_one, mul_one,
    smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ ht,mul_comm] at h
  exact h.trans (intervalIntegral.integral_mono_interval (by linarith : (-1:ℝ) ≤ -t)
    (by linarith) hu (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact nn _ ⟨hx.1.le,hx.2⟩) (cg.intervalIntegrable _ _))

private def below (f : ℝ → ℝ) (b a h : ℝ) :=
  ∀ t ∈ Icc (0:ℝ) 1, t*h ≤ f ((1-t)*b+t*a)

private noncomputable def G : Set ℝ :=
  {r | ∃ c l u a h : ℝ, 0 ≤ c ∧ -1 ≤ l ∧ l < u ∧ u ≤ 1 ∧ a ∈ Icc l u ∧ 0 < h ∧
    below (cap c) l a h ∧ below (cap c) u a h ∧ r = ((u-l)*h/2)/total (cap c)}

private lemma cap_segment {a b s : ℝ} (ha : a ∈ Icc (-1:ℝ) 1) (hb : b ∈ Icc (-1:ℝ) 1)
    (hs : s ∈ Icc (0:ℝ) 1) : (1-s)*b+s*a ∈ Icc (-1:ℝ) 1 := by
  constructor
  · nlinarith [mul_nonneg hs.1 (show 0 ≤ a+1 by linarith [ha.1]),
      mul_nonneg (sub_nonneg.mpr hs.2) (show 0 ≤ b+1 by linarith [hb.1])]
  · nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr ha.2),
      mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hb.2)]

private lemma cap_positive (c : ℝ) : 0 < total (cap c) := by
  apply intervalIntegral.integral_pos (by norm_num : (-1:ℝ) < 1)
    (by unfold cap;fun_prop)
  · exact fun x hx => mul_nonneg (sub_nonneg.mpr (box_sq ⟨hx.1.le,hx.2⟩)) (Real.exp_pos _).le
  · exact ⟨0,by norm_num,by norm_num [cap]⟩

private lemma G_nonempty : G.Nonempty := by
  refine ⟨_,0,-1,1,0,1,le_rfl,le_rfl,by norm_num,le_rfl,by norm_num,by norm_num,?_,?_,rfl⟩
  all_goals
    intro t ht
    norm_num [cap]
    nlinarith [ht.1,ht.2]
private lemma cap_mono {c x y : ℝ} (hc : 0 ≤ c) (hx : x^2 ≤ y^2) (hy : y^2 ≤ 1) :
    cap c y ≤ cap c x := by
  unfold cap
  exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by nlinarith))
    (Real.exp_pos _).le (by linarith)

private lemma centered_tent {c l u a h : ℝ}
    (hc : 0 ≤ c) (hl : -1 ≤ l) (hu : u ≤ 1) (ha : a ∈ Icc l u)
    (left : ∀ t ∈ Icc (0:ℝ) 1, t*h ≤ cap c ((1-t)*l+t*a))
    (right : ∀ t ∈ Icc (0:ℝ) 1, t*h ≤ cap c ((1-t)*u+t*a))
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (1-x)*h ≤ cap c ((u-l)/2*x) := by
  have htx : 1-x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  let y := x*l+(1-x)*a
  let z := x*u+(1-x)*a
  have ys : (1-x)*h ≤ cap c y := by simpa [y] using left _ htx
  have zs : (1-x)*h ≤ cap c z := by simpa [z] using right _ htx
  have bounds (t : ℝ) (ht : l ≤ t) (ht' : t ≤ u) : (x*t+(1-x)*a)^2 ≤ 1 := by
    have lo : -1 ≤ x*t+(1-x)*a := by
      nlinarith [mul_nonneg hx.1 (show 0 ≤ t+1 by linarith),
        mul_nonneg htx.1 (show 0 ≤ a+1 by linarith [ha.1])]
    have up : x*t+(1-x)*a ≤ 1 := by
      nlinarith [mul_nonneg hx.1 (show 0 ≤ 1-t by linarith),
        mul_nonneg htx.1 (show 0 ≤ 1-a by linarith [ha.2])]
    nlinarith
  have wz : (u-l)/2*x = (z-y)/2 := by dsimp [y,z];ring
  rw [wz]
  have lu := le_trans ha.1 ha.2
  rcases le_total (y^2) (z^2) with hy|hz
  · exact zs.trans (cap_mono hc (by nlinarith [sq_nonneg (y+z)]) (bounds _ lu le_rfl))
  · exact ys.trans (cap_mono hc (by nlinarith [sq_nonneg (y+z)]) (bounds _ le_rfl lu))


private lemma G_bounded : BddAbove G := by
  refine ⟨2,?_⟩
  rintro r ⟨c,l,u,a,h,hc,hl,hlu,hu,ha,hh,L,R,rfl⟩
  let w := (u-l)/4
  have hw : 0 < w := by dsimp [w];linarith
  have hw' : w ≤ 1 := by dsimp [w];linarith
  have high : h/2 ≤ cap c w := by
    have := centered_tent hc hl hu ha L R (1/2) (by norm_num)
    rw [show (u-l)/2*(1/2)=w by dsimp [w];ring] at this
    linarith
  have cf : Continuous (cap c) := by unfold cap;fun_prop
  have mid := intervalIntegral.integral_mono_on (μ := volume) (show -w ≤ w by linarith)
    ((show Continuous (fun _ : ℝ => h/2) by fun_prop).intervalIntegrable _ _)
    (cf.intervalIntegrable _ _) (fun x hx => high.trans (cap_mono hc
      (by nlinarith [hx.1,hx.2]) (by nlinarith)))
  rw [intervalIntegral.integral_const, smul_eq_mul] at mid
  have wide : (∫ x in -w..w, cap c x) ≤ total (cap c) :=
    intervalIntegral.integral_mono_interval (by linarith : (-1:ℝ) ≤ -w)
      (by linarith) hw' (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact mul_nonneg (sub_nonneg.mpr (box_sq ⟨hx.1.le,hx.2⟩)) (Real.exp_pos _).le)
      (cf.intervalIntegrable _ _)
  rw [div_le_iff₀ (cap_positive c)]
  dsimp [w] at mid wide
  linarith

private lemma family_nonneg {A q t : ℝ} (hq : q = 1/A^2) (hp : 0 < q) (hu : q < 1)
    (ht : t = 1-q) (n : ℕ) (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) :
    0 ≤ family A n x :=
  mul_nonneg (sub_nonneg.mpr (box_sq hx))
    (pow_nonneg (power_bounds hq hp hu ht hx).2.1 n)

private lemma upper {A q t : ℝ} (hq : q = 1/A^2) (hp : 0 < q) (hu : q < 1)
    (ht : t = 1-q) : sSup G / t ∈ upperBounds (familyRatios A) := by
  rintro z ⟨n,l,u,a,h,hn,hl,hlu,hu',ha,hh,L,R,rfl⟩
  have tp : 0 < t := by linarith
  have ha' : a ∈ Icc (-1:ℝ) 1 := ⟨hl.trans ha.1, ha.2.trans hu'⟩
  have lift (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1)
      (le : below (family A n) b a h) : below (cap (n*q)) b a h := by
    intro s hs
    exact (le s hs).trans (sandwich hq hp hu ht n _ (cap_segment ha' hb hs)).1
  have mem : ((u-l)*h/2) / total (cap (n*q)) ∈ G :=
    ⟨n*q,l,u,a,h,by positivity,hl,hlu,hu',ha,hh,
      lift l ⟨hl,hlu.le.trans hu'⟩ L, lift u ⟨hl.trans hlu.le,hu'⟩ R,rfl⟩
  have cmp : t * total (cap (n*q)) ≤ total (family A n) :=
    contracted_area (by unfold cap;fun_prop) (by unfold family;fun_prop) tp (by linarith)
      (family_nonneg hq hp hu ht n) (fun x hx => (sandwich hq hp hu ht n x hx).2)
  have hc := cap_positive (n*q)
  change ((u-l)*h/2) / total (family A n) ≤ _
  calc
    _ ≤ ((u-l)*h/2)/(t * total (cap (n*q))) :=
      div_le_div_of_nonneg_left (by have := sub_pos.mpr hlu; positivity) (by positivity) cmp
    _ = (((u-l)*h/2) / total (cap (n*q))) / t := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_csSup G_bounded mem) tp.le

private lemma lower {A q t : ℝ} (hq : q = 1/A^2) (hp : 0 < q) (hu : q < 1)
    (ht : t = 1-q) (z : ℝ) (hz : z ∈ G) :
    ∃ r ∈ familyRatios A, t^2 * z ≤ r := by
  obtain ⟨c,l,u,a,h,hc,hl,hlu,hu',ha,hh,L,R,rfl⟩ := hz
  obtain ⟨n,hn,cmp⟩ := approximate hq hp hu ht c hc
  have tp : 0 < t := by linarith
  have ha' : a ∈ Icc (-1:ℝ) 1 := ⟨hl.trans ha.1, ha.2.trans hu'⟩
  have shrink (b : ℝ) (hb : b ∈ Icc (-1:ℝ) 1)
      (le : below (cap c) b a h) : below (family A n) (t*b) (t*a) (t*h) := by
    intro s hs
    rw [show s*(t*h)=t*(s*h) by ring, show (1-s)*(t*b)+s*(t*a)=t*((1-s)*b+s*a) by ring]
    exact (mul_le_mul_of_nonneg_left (le s hs) tp.le).trans (cmp _ (cap_segment ha' hb hs)).2
  refine ⟨((t*u-t*l)*(t*h)/2) / total (family A n),
    ⟨n,t*l,t*u,t*a,t*h,hn,by nlinarith,by nlinarith,by nlinarith,
      ⟨mul_le_mul_of_nonneg_left ha.1 tp.le,mul_le_mul_of_nonneg_left ha.2 tp.le⟩,
      by positivity,shrink l ⟨hl,hlu.le.trans hu'⟩ L,
      shrink u ⟨hl.trans hlu.le,hu'⟩ R,rfl⟩,?_⟩
  have cf : Continuous (family A n) := by unfold family;fun_prop
  have cg : Continuous (cap c) := by unfold cap;fun_prop
  have smaller : total (family A n) ≤ total (cap c) :=
    intervalIntegral.integral_mono_on (by norm_num) (cf.intervalIntegrable _ _)
      (cg.intervalIntegrable _ _) (fun x hx => (cmp x hx).1)
  have pf : 0 < total (family A n) := by
    apply intervalIntegral.integral_pos (by norm_num : (-1:ℝ) < 1) cf.continuousOn
      (fun x hx => family_nonneg hq hp hu ht n x ⟨hx.1.le,hx.2⟩)
    exact ⟨0,by norm_num,by simp [family]⟩
  calc
    _ = ((t*u-t*l)*(t*h)/2) / total (cap c) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left
      (by have : 0 < t*u-t*l := by nlinarith
          positivity) pf smaller

private lemma squeeze {A : ℝ} (ha : 1 < A) :
    (1-1/A^2)^2 * sSup G ≤ sSup (familyRatios A) ∧
      sSup (familyRatios A) ≤ sSup G / (1-1/A^2) := by
  let q := 1/A^2
  have hp : 0 < q := by dsimp [q]; positivity
  have hu : q < 1 := by
    dsimp [q]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have ht := sub_pos.mpr hu
  have b := upper (A := A) rfl hp hu rfl
  have lift := lower (A := A) rfl hp hu rfl
  obtain ⟨z,hz⟩ := G_nonempty
  obtain ⟨r,hr,_⟩ := lift z hz
  refine ⟨?_, csSup_le ⟨r,hr⟩ b⟩
  rw [mul_comm,← le_div_iff₀ (pow_pos ht 2)]
  apply csSup_le G_nonempty
  intro x hx
  obtain ⟨y,hy,le⟩ := lift x hx
  rw [le_div_iff₀ (pow_pos ht 2),mul_comm]
  exact le.trans (le_csSup ⟨_,b⟩ hy)

theorem OMA.solution : OMA.R_mo_441947_R2.H4 := by
  change Tendsto (fun A => sSup (familyRatios A)) atTop (𝓝 (sSup G))
  have ht : Tendsto (fun A : ℝ => 1-1/A^2) atTop (𝓝 1) := by
    have hi : Tendsto (fun A : ℝ => 1/A^2) atTop (𝓝 0) := by
      simpa [one_div] using
        ((tendsto_inv_atTop_zero : Tendsto (fun A : ℝ => A⁻¹) atTop (𝓝 0)).pow 2)
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hi
  have lb : Tendsto (fun A : ℝ => (1-1/A^2)^2 * sSup G) atTop (𝓝 (sSup G)) := by
    simpa using (ht.pow 2).mul_const (sSup G)
  have ub : Tendsto (fun A : ℝ => sSup G / (1-1/A^2)) atTop (𝓝 (sSup G)) := by
    simpa using! (tendsto_const_nhds (x := sSup G)).div ht one_ne_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lb ub
    ((eventually_gt_atTop (1:ℝ)).mono (fun _ h => (squeeze h).1))
    ((eventually_gt_atTop (1:ℝ)).mono (fun _ h => (squeeze h).2))
