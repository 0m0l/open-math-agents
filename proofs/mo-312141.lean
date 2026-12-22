import OMAStatements.S_mo_312141
import Mathlib
open OMA.S_mo_312141 Real MeasureTheory Filter Topology
open scoped ContDiff
private noncomputable def rho (p : Pt) := √(p.1^2+(p.2+1)^2)
private noncomputable def U (p : Pt) := exp (-rho p)
private lemma rp (p : Pt) (h : 0 ≤ p.2) : 0 < rho p := by unfold rho; apply sqrt_pos.2; nlinarith [sq_nonneg p.1]
private lemma rsm (p : Pt) (h : 0 ≤ p.2) : ContDiffAt ℝ ∞ rho p := by
  unfold rho
  apply ContDiffAt.sqrt
  · fun_prop
  · have := rp p h; unfold rho at this; exact ne_of_gt (sqrt_pos.mp this)
private lemma second (a b t : ℝ) (h : 0 < (t+a)^2+b) :
    let r := √((t+a)^2+b); deriv (deriv (fun s => exp (-√((s+a)^2+b)))) t = exp (-r)*((t+a)^2/r^2-1/r+(t+a)^2/r^3) := by
  dsimp only
  let r := fun s : ℝ => √((s+a)^2+b)
  have dr (s : ℝ) (hs : 0 < (s+a)^2+b) : HasDerivAt r ((s+a)/r s) s := by
    have d := ((((hasDerivAt_id s).add_const a).pow 2).add_const b).sqrt hs.ne'
    convert d using 1 <;> dsimp [r] <;> ring
  have de (s : ℝ) (hs : 0 < (s+a)^2+b) := ((dr s hs).neg.exp)
  have eq : deriv (fun s => exp (-r s)) =ᶠ[nhds t] fun s => exp (-r s)* (-((s+a)/r s)) := by
    filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous (fun s : ℝ => (s+a)^2+b))).mem_nhds h] with s hs
    exact (de s hs).deriv
  rw [show deriv (deriv (fun s => exp (-√((s+a)^2+b)))) t = _ from eq.deriv_eq]
  have nz : r t ≠ 0 := (sqrt_pos.2 h).ne'
  apply Eq.trans ((de t h).mul ((((hasDerivAt_id t).add_const a).div (dr t h) nz).neg)).deriv
  change _ = exp (-r t)*((t+a)^2/r t^2-1/r t+(t+a)^2/r t^3)
  dsimp only [id_eq, Pi.div_apply, Pi.neg_apply, Pi.mul_apply]
  field_simp; ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_312141.main) := by
  intro H
  have us (p : Pt) (hp : 0 ≤ p.2) : ContDiffAt ℝ ∞ U p := (rsm p hp).neg.exp
  have trace : ContDiff ℝ ∞ (fun x : ℝ => U (x,0)) := by
    apply contDiff_iff_contDiffAt.mpr; intro x; change ContDiffAt ℝ ∞ (U ∘ (fun t : ℝ => (t,0))) x; exact (us (x,0) le_rfl).comp x (by fun_prop : ContDiffAt ℝ ∞ (fun t : ℝ => (t, (0:ℝ))) x)
  have hi : Integrable (fun x : ℝ => U (x,0)) := by
    have i : Integrable (fun x : ℝ => exp (- |x|)) := by
      rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ))]
      apply IntegrableOn.union
      · apply (integrableOn_congr_fun _ measurableSet_Iic).mpr (integrableOn_exp_Iic 0)
        intro x hx; simp [abs_of_nonpos (show x ≤ 0 from hx)]
      · apply (integrableOn_congr_fun _ measurableSet_Ioi).mpr (integrableOn_exp_neg_Ioi 0)
        intro x hx; simp [abs_of_pos (show 0 < x from hx)]
    apply i.mono' trace.continuous.aestronglyMeasurable
    filter_upwards with x
    simp only [U, Real.norm_eq_abs, abs_exp, rho]; apply exp_le_exp.mpr; apply neg_le_neg
    rw [← sqrt_sq_eq_abs]; apply sqrt_le_sqrt; linarith [sq_nonneg ((0:ℝ)+1)]
  have pde (p : Pt) (hp : 0 < p.2) : lap U p - 1^2*U p = -(U p/rho p) := by
    rcases p with ⟨x,y⟩; change 0 < y at hp
    have h : 0 < x^2+(y+1)^2 := by nlinarith [sq_nonneg x]
    have dx := second 0 ((y+1)^2) x (by simpa using h)
    have dy := second 1 (x^2) y (by linarith)
    simp only [add_zero] at dx
    simp only [add_comm ((y+1)^2) (x^2)] at dy
    unfold lap U rho; dsimp only; rw [dx]; simp_rw [add_comm (x^2)]; rw [← add_comm ((y+1)^2) (x^2)] at dy
    rw [dy]; have hr := sqrt_pos.mpr h; have hs := Real.sq_sqrt h.le
    simp only [add_comm ((y+1)^2) (x^2)]; field_simp; nlinarith
  have hg : decay 1 (fun p => U p/rho p) := by
    refine ⟨1,1,one_pos,?_⟩; intro p hp hr
    have hl : rad p ≤ rho p := by unfold rad rho; apply sqrt_le_sqrt; nlinarith
    have hs : √(rad p) ≤ rad p := by nlinarith [sq_sqrt (by linarith : 0 ≤ rad p), sqrt_nonneg (rad p), sq_nonneg (rad p-1)]
    simp only [abs_of_pos (div_pos (exp_pos _) (rp p hp.le)), neg_mul, one_mul,U]; apply div_le_div₀ (exp_pos _).le (exp_le_exp.mpr (neg_le_neg hl)) (by positivity) (hs.trans hl)
  obtain ⟨C,R,hC,hh⟩ := H 1 one_pos U _ (fun p hp => (us p hp).contDiffWithinAt) (fun p hp => ((us p hp).div (rsm p hp) (rp p hp).ne').contDiffWithinAt) trace hi (fun p hp => ⟨div_pos (exp_pos _) (rp p hp.le), pde p hp⟩) hg
  let t := max (max R 1) ((C*exp 1+1)^2)
  have ht : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right R 1).trans (le_max_left ..))
  have hr : rad (0,t) = t := by simp [rad, Real.sqrt_sq ht.le,abs_of_pos ht]
  have hρ : rho (0,t) = t+1 := by simp [rho, Real.sqrt_sq (by linarith : 0 ≤ t+1), abs_of_pos (by linarith : 0 < t+1)]
  have hh' := hh (0,t) ht (by rw [hr]; exact (le_max_left R 1).trans (le_max_left ..))
  simp only [hr,U,hρ,abs_exp,neg_mul,one_mul,neg_add_rev,exp_add] at hh'
  have hs := (le_div_iff₀ (sqrt_pos.mpr ht)).mp hh'
  rw [abs_of_pos (mul_pos (exp_pos _) (exp_pos _))] at hs
  have small : exp (-1)*√t ≤ C := by
    apply (mul_le_mul_iff_left₀ (exp_pos (-t))).mp
    convert hs using 1 <;> ring
  have hbound : C*exp 1+1 ≤ √t := by rw [← sqrt_sq (by positivity : 0 ≤ C*exp 1+1)]; exact sqrt_le_sqrt (le_max_right ..)
  rw [exp_neg] at small; field_simp at small; linarith
