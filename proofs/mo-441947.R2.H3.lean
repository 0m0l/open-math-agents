import OMAReductions.R_mo_441947_R2

/-
MathOverflow 441947. Statement credited to @strickvl, reduction to
@bigdegenenergy. Proof by Astra 6.3 Medium.

Each horizontal slice of the tent has an endpoint at least its half-width
from zero. The Gaussian cap is therefore above the centered tent.
On the first 1/34 of its half-base the tent can even be given half its
usual slope. For weak damping use Taylor's linear lower bound on exp.
For strong damping compare instead with the height at half the radius.
-/
open Set MeasureTheory

private noncomputable def cap (c x : ℝ) := (1 - x^2) * Real.exp (-c*x^2)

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

private lemma center_improvement {c w h : ℝ}
    (hc : 0 ≤ c) (hw : 0 < w) (hw' : w ≤ 1) (hh : 0 < h)
    (tent : ∀ x ∈ Icc (0:ℝ) 1, (1-x)*h ≤ cap c (w*x))
    (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/34)) :
    h - x*(h/2) ≤ cap c (w*x) := by
  have h1 : h ≤ 1 := by simpa [cap] using tent 0 (by constructor <;> norm_num)
  have w2 : w^2 ≤ 1 := by nlinarith
  have x2 : x^2 ≤ 1/16 := by nlinarith [hx.1,hx.2]
  have wx : (w*x)^2 ≤ x^2 := by rw [mul_pow]; nlinarith [sq_nonneg x]
  by_cases small : c*w^2 ≤ 16
  · have wx' : c*(w*x)^2 ≤ 16*x^2 := by
      rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right small (sq_nonneg x)
    have exp := Real.add_one_le_exp (-c*(w*x)^2)
    have core := mul_le_mul_of_nonneg_left exp (show 0 ≤ 1-(w*x)^2 by linarith)
    have bonus : 0 ≤ c*(w*x)^2*(w*x)^2 := by positivity
    have mid : 1 - 17*x^2 ≤ cap c (w*x) := by
      unfold cap
      linarith
    apply le_trans _ mid
    nlinarith [hx.1,hx.2,mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-x/2 by linarith [hx.2]),
      mul_le_mul_of_nonneg_left hx.2 hx.1]
  · have half := tent (1/2) (by constructor <;> norm_num)
    let y := w*(1/2)
    have hy : (w*x)^2 ≤ y^2 := by dsimp [y]; nlinarith [mul_le_mul_of_nonneg_left x2 (sq_nonneg w)]
    have jump : 1 ≤ -c*(w*x)^2 - -c*y^2 := by
      have h' := mul_le_mul_of_nonneg_left x2 (show 0 ≤ c*w^2 by positivity)
      dsimp [y]
      linarith
    have exp : 2 * Real.exp (-c*y^2) ≤ Real.exp (-c*(w*x)^2) := by
      rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
      linarith [Real.add_one_le_exp (-c*(w*x)^2 - -c*y^2)]
    have jump' : 2 * cap c y ≤ cap c (w*x) := by
      unfold cap
      rw [mul_left_comm]
      exact mul_le_mul (by linarith) exp (by positivity) (by linarith)
    change (1-1/2)*h ≤ cap c y at half
    linarith [mul_nonneg hx.1 hh.le]

private lemma integrated_line {a b h m : ℝ} {g : ℝ → ℝ} (cg : Continuous g)
    (hab : a ≤ b) (le : ∀ t ∈ Icc a b, h - t*m ≤ g t) :
    (b-a)*h - ((b^2-a^2)/2)*m ≤ ∫ t in a..b, g t := by
  have hi : IntervalIntegrable (fun t : ℝ => h - t*m) volume a b :=
    (by fun_prop : Continuous (fun t : ℝ => h - t*m)).intervalIntegrable _ _
  have e := intervalIntegral.integral_mono_on hab hi (cg.intervalIntegrable _ _) le
  rw [intervalIntegral.integral_sub ((show Continuous (fun _ : ℝ => h) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ => t*m) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const,integral_id,intervalIntegral.integral_const,smul_eq_mul] at e
  exact e

private lemma area {c w h : ℝ} (hc : 0 ≤ c) (hw : 0 < w) (hw' : w ≤ 1) (hh : 0 < h)
    (tent : ∀ x ∈ Icc (0:ℝ) 1, (1-x)*h ≤ cap c (w*x)) :
    (2313/2312) * (w*h) ≤ ∫ t in (-1 : ℝ)..1, cap c t := by
  have cf : Continuous (cap c) := by unfold cap;fun_prop
  have cg : Continuous (fun t => cap c (w*t)) := by fun_prop
  have L := integrated_line cg (show (0:ℝ) ≤ 1/34 by norm_num)
    (center_improvement hc hw hw' hh tent)
  have R := integrated_line (h := h) (m := h) cg (show (1:ℝ)/34 ≤ 1 by norm_num)
    (fun t ht => by simpa [sub_mul] using tent t ⟨by linarith [ht.1],ht.2⟩)
  have bound := add_le_add L R
  rw [intervalIntegral.integral_add_adjacent_intervals (cg.intervalIntegrable _ _)
    (cg.intervalIntegrable _ _),intervalIntegral.integral_comp_mul_left _ hw.ne',
    mul_zero,mul_one,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ hw] at bound
  have pos : 0 ≤ᵐ[volume.restrict (Ioc (0:ℝ) 1)] cap c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact mul_nonneg (by nlinarith [ht.1,ht.2]) (Real.exp_pos _).le
  have large := intervalIntegral.integral_mono_interval (le_refl (0:ℝ)) hw.le hw'
    pos (cf.intervalIntegrable _ _)
  have sym : (∫ t in (-1:ℝ)..0, cap c t) = ∫ t in (0:ℝ)..1, cap c t := by
    have e := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1) (cap c)
    simpa [cap] using e.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable (-1:ℝ) 0)
    (cf.intervalIntegrable 0 1),sym]
  linarith

theorem OMA.solution : OMA.R_mo_441947_R2.H3 := by
  refine ⟨2312/2313, by norm_num, ?_⟩
  rintro r ⟨c,l,u,a,h,hc,hl,hlu,hu,ha,hh,le,ri,rfl⟩
  have hw : 0 < (u-l)/2 := by linarith
  have ar := area hc hw (by linarith) hh (centered_tent hc hl hu ha le ri)
  change ((u-l)*h/2)/(∫ t in (-1:ℝ)..1, cap c t) ≤ 2312/2313
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) ar)]
  linarith
