import OMAStatements.S_arxiv_2309_05808
import Mathlib
open OMA.S_arxiv_2309_05808

private lemma term_bound {x y z u v w m : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) (hxy : |x*y| ≤ m) (hxz : |x*z| ≤ m) : |traceTerm x y z u v w| ≤ 2000*m := by
  have xy : |x*y| ≤ 1 := by rw [abs_mul]; simpa using mul_le_mul hx hy (abs_nonneg _) zero_le_one
  have xz : |x*z| ≤ 1 := by rw [abs_mul]; simpa using mul_le_mul hx hz (abs_nonneg _) zero_le_one
  have hh : traceTerm x y z u v w = (24-216*x^2)*(x*y)*(y^2-3*z^2)*u + (12-54*x^2)*(3*(x*y)*(x*y)*v - 3*(x*z)*(x*z)*v - 6*(x*y)*(x*z)*w) := by unfold traceTerm harmonicCubic cubicD; ring
  have xs : x^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx 2
  have ys : y^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hy 2
  have zs : z^2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have a : |24-216*x^2| ≤ 240 := abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg x]⟩
  have b : |y^2-3*z^2| ≤ 4 := abs_le.mpr ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg z]⟩
  have c : |12-54*x^2| ≤ 66 := abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg x]⟩
  have hm : 0 ≤ m := (abs_nonneg _).trans hxy
  have d : |3*(x*y)*(x*y)*v - 3*(x*z)*(x*z)*v - 6*(x*y)*(x*z)*w| ≤ 3*m*1*1 + 3*m*1*1 + 6*m*1*1 := by
    calc
      _ ≤ |3*(x*y)*(x*y)*v - 3*(x*z)*(x*z)*v| + |6*(x*y)*(x*z)*w| := abs_sub _ _
      _ ≤ |3*(x*y)*(x*y)*v| + |3*(x*z)*(x*z)*v| + |6*(x*y)*(x*z)*w| := add_le_add_left (abs_sub _ _) _
      _ ≤ _ := by simp only [abs_mul, Nat.abs_ofNat] at *; gcongr <;> positivity <;> positivity
  rw [hh]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ 240*m*4*1 + 66*(3*m*1*1+3*m*1*1+6*m*1*1) := by simp only [abs_mul] at *; gcongr
    _ ≤ _ := by linarith [abs_nonneg (x*y)]

private lemma corr_bound {x y z u v w m : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) (hxy : |x*y| ≤ m) (hyz : |y*z| ≤ m) (hzx : |z*x| ≤ m) : |traceCorrection x y z u v w| ≤ 6000*m := by
  unfold traceCorrection
  calc
    _ ≤ |traceTerm x y z u v w + traceTerm y z x v w u| + |traceTerm z x y w u v| := abs_add_le _ _
    _ ≤ |traceTerm x y z u v w| + |traceTerm y z x v w u| + |traceTerm z x y w u v| := add_le_add_left (abs_add_le _ _) _
    _ ≤ 2000*m + 2000*m + 2000*m := by
      gcongr <;> apply term_bound <;> first | assumption | simpa only [mul_comm] using hxy | simpa only [mul_comm] using hyz | simpa only [mul_comm] using hzx
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
private lemma no_vanish {x y z : ℝ} (hn : x^2+y^2+z^2=1) (h : vanishingShapeDerivative 1 2 3 x y z) : False := by
  have small (a : ℝ) (ha : a^2 ≤ 1) : |a| ≤ 1 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hx := small x (by nlinarith [sq_nonneg y,sq_nonneg z])
  have hy := small y (by nlinarith [sq_nonneg x,sq_nonneg z])
  have hz := small z (by nlinarith [sq_nonneg x,sq_nonneg y])
  let m := max |x*y| (max |y*z| |z*x|)
  have hxy : |x*y| ≤ m := le_max_left ..
  have hyz : |y*z| ≤ m := le_trans (le_max_left ..) (le_max_right ..)
  have hzx : |z*x| ≤ m := le_trans (le_max_right ..) (le_max_right ..)
  have bound := @corr_bound x y z
  have test (u v w : ℝ) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hw : |w| ≤ 1) (ht : x*u+y*v+z*w=0) : |8*(x*u+2*y*v+3*z*w)| ≤ 6000*m/10000 := by
    have he := (h u v w ht).1
    unfold traceDerivative perturbationSize at he
    have e : 8*(x*u+2*y*v+3*z*w) = traceCorrection x y z u v w /10000 := by linarith
    rw [e,abs_div,Nat.abs_ofNat]; gcongr; exact bound hx hy hz hu hv hw hxy hyz hzx
  have t1 := test (-y) x 0 (by simpa using hy) hx (by norm_num) (by ring)
  have t2 := test 0 (-z) y (by norm_num) (by simpa using hz) hy (by ring)
  have t3 := test z 0 (-x) hz (by norm_num) (by simpa using hx) (by ring)
  rw [show 8*(x*(-y)+2*y*x+3*z*0)=8*(x*y) by ring, abs_mul,Nat.abs_ofNat] at t1
  rw [show 8*(x*0+2*y*(-z)+3*z*y)=8*(y*z) by ring, abs_mul,Nat.abs_ofNat] at t2
  rw [show 8*(x*z+2*y*0+3*z*(-x))=(-16)*(z*x) by ring, abs_mul,abs_neg,Nat.abs_ofNat] at t3
  have hm : m ≤ 0 := by
    rcases max_choice |x*y| (max |y*z| |z*x|) with h1|h1 <;> rcases max_choice |y*z| |z*x| with h2|h2 <;> change _ at h2 <;> change m = _ at h1 <;> linarith
  have zero (a : ℝ) (ha : |a| ≤ m) : a=0 := abs_nonpos_iff.mp (ha.trans hm)
  have e1 := mul_eq_zero.mp (zero _ hxy)
  have e2 := mul_eq_zero.mp (zero _ hyz)
  have e3 := mul_eq_zero.mp (zero _ hzx)
  clear * - hn h e1 e2 e3
  rcases e1 with X|Y <;> rcases e2 with Y|Z <;> rcases e3 with Z|X <;> subst_vars <;> norm_num at hn
  all_goals rcases hn with rfl|rfl
  all_goals
    first
    | guard_hyp h : vanishingShapeDerivative 1 2 3 0 0 _; have H := (h 1 0 0 (by norm_num)).2 (by norm_num); norm_num [cubicDerivative,radiusTerm,harmonicCubic,cubicD,cubicDD,perturbationSize] at H
    | guard_hyp h : vanishingShapeDerivative 1 2 3 0 _ 0; have H := (h 0 0 1 (by norm_num)).2 (by norm_num); norm_num [cubicDerivative,radiusTerm,harmonicCubic,cubicD,cubicDD,perturbationSize] at H
    | have H := (h 0 1 0 (by norm_num)).2 (by norm_num); norm_num [cubicDerivative,radiusTerm,harmonicCubic,cubicD,cubicDD,perturbationSize] at H

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_05808.main) := by
  rintro ⟨r,hr,H⟩
  haveI : Nonempty UnitSphere := ⟨⟨WithLp.toLp 2 ![1,0,0], by norm_num [Metric.mem_sphere,EuclideanSpace.norm_eq,Fin.sum_univ_three]; rfl⟩⟩
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hr.continuousOn
  obtain ⟨s,t,A,B,C,D,hs,ht,P,V⟩ := H p hp
  have b := P 1 0
  have c := P 0 1
  simp [hs.ne',ht.ne'] at b c
  subst B; subst C
  have e := P 1 1
  have f := P 1 (-1)
  norm_num at e f
  have a : t*A=0 := by linarith
  have d : s*D=0 := by linarith
  have v := V ⟨(mul_eq_zero.mp a).resolve_left ht.ne',rfl,rfl,(mul_eq_zero.mp d).resolve_left hs.ne'⟩
  apply no_vanish _ v
  have n : ‖p.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using p.property
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three] at n
  simpa using (Real.sq_sqrt (show 0 ≤ _ by positivity)).symm.trans (congrArg (fun a : ℝ => a^2) n)
