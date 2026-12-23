import OMAStatements.S_mo_401674
import Mathlib

-- Problem: mo-401674
-- Upstream: https://mathoverflow.net/questions/401674
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_401674
open OMA.S_mo_401674 Set Filter Metric
open scoped Topology ContDiff

lemma second {f : ℝ → ℝ} (hm : IsLocalMax f 0) (hc : ContinuousAt f 0) :
    deriv (deriv f) 0 ≤ 0 := by
  by_contra! h
  have hn := isLocalMin_of_deriv_deriv_pos h hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 0] fun _ => f 0 := by
    filter_upwards [hm, hn] with t ht hu
    exact le_antisymm ht hu
  rw [he.deriv.deriv_eq] at h
  simp at h

lemma line {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (s a b c : ℝ)
    (hm : IsLocalMax (fun t => s * f t - a * (b + 2 * (t * c) + t ^ 2)) 0) :
    s * deriv (deriv f) 0 ≤ 2 * a := by
  have hh := hf.continuousAt
  have h := second hm (by fun_prop)
  have he : deriv (fun t => s * f t - a * (b + 2 * (t * c) + t ^ 2)) =ᶠ[𝓝 0]
      fun t => s * deriv f t - a * (2 * c + 2 * t) := by
    filter_upwards [hf.eventually (by norm_num)] with t ht
    have d := ht.differentiableAt (by norm_num)
    have H := (d.hasDerivAt.const_mul s).sub
      (((((hasDerivAt_id' t).mul_const c).const_mul 2).const_add b |>.add
        ((hasDerivAt_id' t).pow 2)).const_mul a)
    simpa [Pi.sub_def] using H.deriv
  have hd := (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have H := (hd.hasDerivAt.const_mul s).sub
    ((((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add (2 * c)).const_mul a)
  simp only [Pi.sub_def] at H
  rw [he.deriv_eq, H.deriv] at h
  linarith

lemma barrier {h g u : Point → ℝ} (hu : Solves h g u) (x z : Point)
    (hx : x ∈ interior) (s a : ℝ)
    (hm : IsLocalMax (fun y => s * u y - a * ‖y - z‖ ^ 2) x) :
    s * lap u x ≤ 6 * a := by
  have ho : IsOpen interior := isOpen_lt continuous_const continuous_norm
  have hd := hu.1.contDiffAt (ho.mem_nhds hx)
  unfold lap
  rw [Finset.mul_sum]
  suffices H : ∀ i : Fin 3, s * deriv (deriv (fun t : ℝ =>
      u (x + t • EuclideanSpace.basisFun (Fin 3) ℝ i))) 0 ≤ 2 * a by
    rw [Fin.sum_univ_three]
    linarith [H 0, H 1, H 2]
  intro i
  let e := EuclideanSpace.basisFun (Fin 3) ℝ i
  have ne : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i
  have ht : Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • e) by fun_prop).tendsto 0
  apply line _ s a (‖x - z‖ ^ 2) (inner ℝ (x - z) e)
  · change ∀ᶠ t : ℝ in 𝓝 0, _ ≤ _
    filter_upwards [ht.eventually hm] with t ht'
    change s * u (x + t • e) - a * ‖x + t • e - z‖ ^ 2 ≤ _ at ht'
    rw [add_sub_right_comm, norm_add_sq_real, real_inner_smul_right,
      norm_smul, ne, mul_one, Real.norm_eq_abs, sq_abs] at ht'
    simpa [e] using ht'
  · exact ContDiffAt.comp 0 (g := u) (f := fun t : ℝ => x + t • e)
      (by simpa using hd) (by fun_prop)

lemma vanishes {h g u : Point → ℝ} (hu : Solves h g u)
    (hg : ContinuousOn g boundary) : EqOn g 0 boundary := by
  intro p hp
  change ‖p‖ = 1 at hp
  change g p = 0
  by_contra hn
  let s := -g p
  let a := s ^ 2 / 20
  have ha : 0 < a := div_pos (sq_pos_of_ne_zero (neg_ne_zero.mpr hn)) (by norm_num)
  have hs : 0 < |s| := abs_pos.mpr (neg_ne_zero.mpr hn)
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp
    ((continuousWithinAt_const (b := s)).mul (hg p hp)) (5 * a) (by positivity)
  obtain ⟨R, hR⟩ := hu.2.2.1 (a / 4 / |s|) (by positivity)
  let r := max R (2 / δ) + 3
  have hr : R + 2 < r := by unfold r; linarith [le_max_left R (2 / δ)]
  have hr' : 2 / δ + 2 < r := by unfold r; linarith [le_max_right R (2 / δ)]
  have hr0 : 0 < r := by have : 0 < 2 / δ := by positivity
                         linarith
  let z := r • p
  have hz : ‖z‖ = r := by simp [z, norm_smul, hp, abs_of_pos hr0]
  have far (x : Point) (hx : x ∈ closedBall z 1) : r - 1 ≤ ‖x‖ := by
    rw [mem_closedBall, dist_comm, dist_eq_norm] at hx
    linarith [norm_sub_norm_le z x]
  have ext (x : Point) (hx : x ∈ closedBall z 1) : 1 < ‖x‖ := by
    linarith [far x hx, show 0 < 2 / δ by positivity]
  have small (x : Point) (hx : x ∈ closedBall z 1) : |s * u x| < a / 4 := by
    rw [abs_mul, mul_comm]
    exact (lt_div_iff₀ hs).mp (hR x (by linarith [far x hx]))
  have hc : ContinuousOn u (closedBall z 1) :=
    hu.2.1.mono fun x hx => (ext x hx).le
  have hz' : z ∈ closedBall z 1 := mem_closedBall_self (by norm_num)
  obtain ⟨x, hx, hm⟩ := (isCompact_closedBall z 1).exists_isMaxOn ⟨z, hz'⟩
    (show ContinuousOn (fun y => s * u y - a * ‖y - z‖ ^ 2) (closedBall z 1) by fun_prop)
  have hxu := abs_lt.mp (small x hx)
  have hi : x ∈ ball z 1 := by
    rw [mem_ball, dist_eq_norm]
    by_contra! h
    have H : s * u z - a * ‖z - z‖ ^ 2 ≤ s * u x - a * ‖x - z‖ ^ 2 := hm hz'
    simp at H
    have H' : 1 ≤ ‖x - z‖ ^ 2 := by nlinarith
    nlinarith [(abs_lt.mp (small z hz')).1]
  have hxx := ext x hx
  have hx0 : 0 < ‖x‖ := by linarith
  have hb := barrier hu x z hxx s a (hm.isLocalMax
    (mem_of_superset (isOpen_ball.mem_nhds hi) ball_subset_closedBall))
  have hdir : direction x ∈ boundary := by
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hx0.ne']
  have close : dist (direction x) p < δ := by
    rw [dist_eq_norm, ← mul_lt_mul_iff_right₀ hx0, ← Real.norm_of_nonneg hx0.le,
      ← norm_smul, smul_sub]
    simp only [Real.norm_of_nonneg hx0.le, direction, smul_inv_smul₀ hx0.ne']
    have H : ‖z - ‖x‖ • p‖ ≤ 1 := by
      unfold z
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, hp, mul_one, ← hz]
      exact (abs_norm_sub_norm_le z x).trans (by
        rw [← dist_eq_norm, dist_comm]; exact hx)
    have H' : 2 / δ < ‖x‖ := by linarith [far x hx]
    have H'' : ‖x - z‖ ≤ 1 := by rw [← dist_eq_norm]; exact hx
    have tri := dist_triangle x z (‖x‖ • p)
    simp only [dist_eq_norm] at tri
    linarith [tri, (div_lt_iff₀ hδ).mp H']
  have H := hd hdir close
  change dist (s * g (direction x)) (s * g p) < 5 * a at H
  rw [Real.dist_eq, abs_lt] at H
  have low : s * g (direction x) < -(10 * a) := by
    have : s * g p = -(20 * a) := by unfold a s; ring
    linarith
  rw [← hu.2.2.2.1 x hxx, mul_add, mul_neg, ← mul_div_assoc s (u x)] at low
  have H' : -(a / 4) ≤ s * u x / ‖x‖ ^ 2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg ha.le (show 0 ≤ ‖x‖ ^ 2 - 1 by nlinarith)]
  linarith

end OMA.Aux_mo_401674

open OMA.S_mo_401674 OMA.Aux_mo_401674 Set

theorem OMA.solution : type_of% @OMA.S_mo_401674.main := by
  intro h _ u C hC hu uniq
  have sub : boundary ⊆ exterior := fun _ hx => le_of_eq (Eq.symm hx)
  have hc (n : ℕ) : ContinuousOn (forcing u C n) boundary := by
    match n with
    | 0 => exact continuousOn_const
    | 1 => exact ((hu 0).2.1.mono sub).sub continuousOn_const
    | n + 2 => exact (hu (n + 1)).2.1.mono sub
  have hg (n : ℕ) := vanishes (hu n) (hc n)
  have he (n : ℕ) : EqOn (u n) (u 0) exterior := by
    apply uniq
    obtain ⟨hd, ht, hr, hp, hb⟩ := hu n
    refine ⟨hd, ht, hr, fun x hx => (hp x hx).trans (hg n ?_), hb⟩
    change 1 < ‖x‖ at hx
    have hpos : 0 < ‖x‖ := by linarith
    change ‖‖x‖⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hpos.ne']
  let p := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hp : p ∈ boundary := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  have hz : C = 0 := by
    have h1 : u 0 p - C = 0 := hg 1 hp
    have h2 : u 1 p = 0 := hg 2 hp
    linarith [show u 1 p = u 0 p from he 1 (sub hp)]
  have zero (n : ℕ) : EqOn (u n) 0 exterior := by
    intro x hx
    have H : |u 0 x| ≤ C := hC.1 ⟨x, hx, rfl⟩
    exact (he n hx).trans (abs_nonpos_iff.mp (hz ▸ H))
  refine ⟨?_, zero⟩
  intro q hq
  rw [← ((hu 0).2.2.2.2 q hq).2, robin, zero 0 (sub hq)]
  have hr : EqOn (fun r : ℝ => u 0 (r • q)) (fun _ => 0) (Ici 1) := by
    intro r hr
    apply zero 0
    change 1 ≤ r at hr
    change ‖q‖ = 1 at hq
    change 1 ≤ ‖r • q‖
    rw [norm_smul, Real.norm_eq_abs, hq, mul_one]
    exact hr.trans (le_abs_self r)
  rw [derivWithin_congr hr (hr (show (1 : ℝ) ∈ Ici 1 by simp))]
  simp
